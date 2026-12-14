###########################################################################################
# Symplectic reflection groups: Cohen's classification of the finite quaternionic reflection
# groups and the `:unitary` models.
#
# The types mirror `SymplecticReflectionGroup.QRType` of the Lean formalization
# (`Ulthiel/SymplecticReflectionGroup/Classification/CohenList.lean`), and the generating
# matrices are those of the Lean theorems `model_*_eq_closure(_refl)` in the files
# `CohenGenerators.lean`, `CohenGeneratorsE.lean`, `CohenGeneratorsP.lean` and
# `CohenGeneratorsPrimitive.lean` of the same folder. The Lean theorem
# `QRType.isCohenOf_model` proves that the model of a valid type is a group of the
# corresponding type of Cohen's list [Coh80].
#
# A group of rank `n` acts on `ℍⁿ = ℂ²ⁿ`. The coordinates are ordered `x₁, …, xₙ, y₁, …, yₙ`
# (Lean: `Fin n ⊕ Fin n`), the quaternionic structure is `J(x, y) = (-ȳ, x̄)`, and the
# `i`-th standard frame vector is `eᵢ = (δᵢ, 0)`, so that `J eᵢ = (0, δᵢ)`. A quaternion
# `q = a + b i + c j + d k` is stored as the pair `(z, w) = (a + b i, c + d i)` of complex
# numbers, `q = z + w j` (Lean: `fst q`, `snd q`).
#
# Lean matrices act on column vectors, OSCAR matrices on row vectors; every matrix returned
# here is the transpose of the corresponding Lean matrix.
###########################################################################################

###########################################################################################
# Types
###########################################################################################

const _COHEN_PRIMITIVE_NAMES = Dict(
  :O1 => (:four, 0), :O2 => (:four, 1), :O3 => (:four, 2), :P3 => (:four, 3),
  :P2 => (:four, 4), :P1 => (:four, 5), :Q => (:six, 0), :R => (:six, 1),
  :S1 => (:eight, 0), :S2 => (:eight, 1), :S3 => (:eight, 2), :T => (:eight, 3), :U => (:ten, 0),
)

"""
    SymplecticReflectionGroupType

    QuaternionicReflectionGroupType

A type of irreducible finite quaternionic reflection group [Coh80], viewed as a symplectic
reflection group on `ℂ²ⁿ`, in the form of the list
`SymplecticReflectionGroup.QRType` of the Lean formalization. Construct it with
[`symplectic_reflection_group_type`](@ref). `QuaternionicReflectionGroupType` is an alias.
"""
struct SymplecticReflectionGroupType
  family::Symbol
  params::Tuple
end

function Base.:(==)(a::SymplecticReflectionGroupType, b::SymplecticReflectionGroupType)
  return a.family == b.family && a.params == b.params
end
Base.hash(a::SymplecticReflectionGroupType, h::UInt) = hash((a.family, a.params), h)

function Base.show(io::IO, T::SymplecticReflectionGroupType)
  print(io, "SymplecticReflectionGroupType(:", T.family)
  for p in T.params
    print(io, ", ", repr(p))
  end
  print(io, ")")
end

# Validity of a pair `(K, H)`: `QPair.Valid`.
function _qpair_valid(kappa::Tuple)
  kind = kappa[1]
  if kind == :cyc
    length(kappa) == 3 || return false
    m, p = kappa[2], kappa[3]
    return m >= 1 && p >= 1 && mod(m, p) == 0
  elseif kind == :dic
    length(kappa) == 3 || return false
    m, h = kappa[2], kappa[3]
    h in (:cm, :c2m, :half, :full) || return false
    return m >= 2 && (h != :half || iseven(m)) && (h != :c2m || m != 2)
  elseif kind in (:tet, :oct)
    return length(kappa) == 2 && kappa[2] isa Bool
  elseif kind == :ico
    return length(kappa) == 1
  end
  return false
end

function _qpair_is_full(kappa::Tuple)
  kind = kappa[1]
  kind == :cyc && return kappa[3] == 1
  kind == :dic && return kappa[3] == :full
  kind in (:tet, :oct) && return kappa[2]
  return true
end

# A finite group of unit quaternions in Cohen's notation: `(:C, m)` (complex `m`-th roots of
# unity), `(:D, m)` (binary dihedral of order `4m`), `:T`, `:O`, `:I`.
function _is_qgroup_name(X)
  X in (:T, :O, :I) && return true
  return X isa Tuple{Symbol, Int} && ((X[1] == :C && X[2] >= 1) || (X[1] == :D && X[2] >= 1))
end

# The pair `(K, H)` with `[K, K] ≤ H ≤ K` up to conjugacy, as the Lean `QPair`
# (`(:cyc, m, p)`, `(:dic, m, h)`, `(:tet, b)`, `(:oct, b)`, `(:ico,)`), or `nothing` if the
# pair is not in Lean's list.
function _qpair_from_names(K, H)
  (_is_qgroup_name(K) && _is_qgroup_name(H)) || return nothing
  if K isa Tuple && K[1] == :C
    H isa Tuple && H[1] == :C && mod(K[2], H[2]) == 0 || return nothing
    return (:cyc, K[2], div(K[2], H[2]))
  elseif K isa Tuple && K[1] == :D
    m = K[2]
    H == (:C, m) && return (:dic, m, :cm)
    H == (:C, 2*m) && m != 2 && return (:dic, m, :c2m)
    iseven(m) && H == (:D, div(m, 2)) && return (:dic, m, :half)
    H == (:D, m) && return (:dic, m, :full)
    return nothing
  elseif K == :T
    H == (:D, 2) && return (:tet, false)
    H == :T && return (:tet, true)
  elseif K == :O
    H == :T && return (:oct, false)
    H == :O && return (:oct, true)
  elseif K == :I
    H == :I && return (:ico,)
  end
  return nothing
end

# `DicCanon m a b r` [Lean: `CohenConjugacyRankTwoCanon.lean`].
function _dic_canon(m::Int, a::Int, b::Int, r::Int)
  return m >= 2 && a > 0 && a <= b && mod(m, a) == 0 && mod(m, b) == 0 && gcd(a, b) == 1 &&
    (r == 2*a*b || (r == a*b && isodd(a*b))) && !(b == m && r == 2*m) &&
    !(m == 2 && r == 1) && !(a == 2 && m == 2*b && r == 2*m)
end

# `IsCohenParam t d tw ∧ ¬ IsCohenExcluded d tw` (Lean names the parameter `n`) [Lean: `ComplexImprimitiveGroups.lean`].
function _cohen_E_valid(t::Int, d::Int, tw::Bool)
  param = d > 0 && ((t == 3 && mod(d, 3) == 0 && !tw) || (t == 4 && iseven(d) && !tw) ||
    (t == 4 && mod(d, 4) != 0 && tw) ||
    (t == 5 && (iseven(d) || mod(d, 3) == 0 || mod(d, 5) == 0) && !tw))
  return param && !(d == 1 || (d == 2 && !tw))
end

# The exceptional Shephard--Todd types admitted in `QRType.complex`: `G₄, …, G₃₇` and the
# symmetric groups `G(1, 1, m)`, `m ≥ 5` (Lean: `STClass.prim .A` in dimension `m - 1 ≥ 4`).
function _cohen_complex_valid(c)
  c isa Int && return 4 <= c <= 37
  c isa Tuple{Int, Int, Int} && return c[1] == 1 && c[2] == 1 && c[3] >= 5
  return false
end

_st_rank(c::Int) = c <= 22 ? 2 : (c <= 27 ? 3 : (c <= 32 ? 4 : (5, 6, 6, 7, 8)[c - 32]))
_st_rank(c::Tuple{Int, Int, Int}) = c[3] - 1

"""
    symplectic_reflection_group_type(:mono, n, K, H)
    symplectic_reflection_group_type(:waldron, m, a, b, r)
    symplectic_reflection_group_type(:pairs, i)
    symplectic_reflection_group_type(:E, t, d, tw)
    symplectic_reflection_group_type(:complex, c)
    symplectic_reflection_group_type(:primitive, name)

Return the type of symplectic reflection group with the given parameters, as in
the Lean list `SymplecticReflectionGroup.QRType`. An error is raised if the parameters are not
admissible (`QRType.Valid`).

- `:mono, n, K, H`: the monomial group `G_n(K, H)` of rank `n` [Coh80, 2.8]. `K` and `H` are
  finite groups of unit quaternions, written `(:C, m)` (complex `m`-th roots of unity),
  `(:D, m)` (binary dihedral of order `4m`), `:T`, `:O`, `:I`. Admissible are the pairs with
  `[K, K] ≤ H ≤ K` of Lean's list: `((:C, m), (:C, k))` with `k | m`; `((:D, m), H)` with
  `H = (:C, m)`, `(:C, 2m)` (`m ≠ 2`), `(:D, m/2)` (`m` even; `(:D, 1)` is the group
  generated by `k`) or `(:D, m)`;
  `(:T, (:D, 2))`, `(:T, :T)`, `(:O, :T)`, `(:O, :O)`, `(:I, :I)`.
- `:waldron, m, a, b, r`: Waldron's group `G_m(a, b, r)` of rank two (Lean `dic m a b r`).
- `:pairs, i`, `0 ≤ i ≤ 5`: the six sporadic groups `G(A)` of rank two.
- `:E, t, d, tw`: Cohen's group `E(H)` of rank two (Lean `groupE t d tw`), with
  `H = μ_m K` for `K = T, O, I` (`t = 3, 4, 5`) and `m = 2d` [Coh80, Lemma 3.3];
  `tw = true` gives `H = (μ_{2m} | μ_m; O | T)`. The parameter `d` is not the rank.
- `:complex, c`: the scalar extension of the primitive complex reflection group of
  Shephard--Todd type `c` (`4 ≤ c ≤ 37`, or `(1, 1, m)` with `m ≥ 5`).
- `:primitive, name`: the thirteen groups of [Coh80, Table II] that are primitive over `ℂ`,
  `name ∈ (:O1, :O2, :O3, :P1, :P2, :P3, :Q, :R, :S1, :S2, :S3, :T, :U)`.
"""
function symplectic_reflection_group_type(family::Symbol, params...)
  if family == :mono
    @req length(params) == 3 "Expected parameters n, K, H"
    n, K, H = params
    kappa = _qpair_from_names(K, H)
    @req kappa !== nothing && _qpair_valid(kappa) "Inadmissible pair (K, H) = ($K, $H)"
    @req n >= 1 "The rank must be positive"
    @req n != 1 || _qpair_is_full(kappa) "In rank one, H must equal K"
    @req n < 2 || kappa != (:cyc, 1, 1) "C₁ is not admissible in rank at least two"
    @req !(n == 2 && kappa in ((:cyc, 2, 2), (:cyc, 4, 4))) "Excluded parameter: G_2(C_2, C_1) is reducible and G_2(C_4, C_1) is conjugate to G_2(C_2, C_2)"
  elseif family == :waldron
    @req length(params) == 4 "Expected parameters m, a, b, r"
    m, a, b, r = params
    @req _dic_canon(m, a, b, r) && !(a == 1 && b == 1) "Invalid parameters for G_m(a, b, r)"
  elseif family == :pairs
    @req length(params) == 1 && params[1] in 0:5 "Expected an index 0 ≤ i ≤ 5"
  elseif family == :E
    @req length(params) == 3 "Expected parameters t, d, tw"
    t, d, tw = params
    @req _cohen_E_valid(t, d, tw) "Invalid parameters for E(H)"
  elseif family == :complex
    @req length(params) == 1 && _cohen_complex_valid(params[1]) "Invalid Shephard--Todd type"
  elseif family == :primitive
    @req length(params) == 1 && haskey(_COHEN_PRIMITIVE_NAMES, params[1]) "Unknown name"
  else
    throw(ArgumentError("Unknown family $family"))
  end
  return SymplecticReflectionGroupType(family, Tuple(params))
end

"""
    rank(T::SymplecticReflectionGroupType)

The quaternionic rank `n`; the groups of type `T` act on `ℍⁿ = ℂ²ⁿ`.
"""
function rank(T::SymplecticReflectionGroupType)
  T.family == :mono && return T.params[1]
  T.family in (:waldron, :pairs, :E) && return 2
  T.family == :complex && return _st_rank(T.params[1])
  kind = _COHEN_PRIMITIVE_NAMES[T.params[1]][1]
  return kind == :four ? 2 : (kind == :six ? 3 : (kind == :eight ? 4 : 5))
end

degree(T::SymplecticReflectionGroupType) = 2*rank(T)

###########################################################################################
# Quaternion arithmetic over a cyclotomic field with complex conjugation.
###########################################################################################

_qmul(C, p, q) = (p[1]*q[1] - p[2]*C.conj(q[2]), p[1]*q[2] + p[2]*C.conj(q[1]))
_qstar(C, q) = (C.conj(q[1]), -q[2])
_qnorm2(C, q) = q[1]*C.conj(q[1]) + q[2]*C.conj(q[2])
_qadd(p, q) = (p[1] + q[1], p[2] + q[2])
_qneg(q) = (-q[1], -q[2])
_qscale(x, q) = (x*q[1], x*q[2])
_qinv(C, q) = _qscale(inv(_qnorm2(C, q)), _qstar(C, q))
_qzero(C) = (zero(C.K), zero(C.K))
_qone(C) = (one(C.K), zero(C.K))
_quat(C, a, b, c, d) = (C.K(a) + C.K(b)*_cyc_i(C), C.K(c) + C.K(d)*_cyc_i(C))
_qbasis(C) = [_quat(C, 1, 0, 0, 0), _quat(C, 0, 1, 0, 0), _quat(C, 0, 0, 1, 0), _quat(C, 0, 0, 0, 1)]

# `ωD m = exp(πi/m)`.
_q_omegaD(C, m) = (_root_of_unity(C, 2*m), zero(C.K))

###########################################################################################
# The Lean matrix constructions (column action).
###########################################################################################

# Lean `monoMatrix π d`: `e_i ↦ d_i e_{π(i)}`; `pi` is the vector of images.
function _mono_matrix(C, pi::Vector{Int}, d::Vector)
  n = length(pi)
  M = zero_matrix(C.K, 2*n, 2*n)
  for i in 1:n
    a = pi[i]
    z, w = d[i]
    M[a, i] = z
    M[n + a, i] = w
    M[a, n + i] = -C.conj(w)
    M[n + a, n + i] = C.conj(z)
  end
  return M
end

# Lean `qToC M` of a quaternionic `2 × 2` matrix.
function _q_to_c(C, M)
  n = 2
  R = zero_matrix(C.K, 2*n, 2*n)
  for a in 1:n, i in 1:n
    z, w = M[i][a]
    R[a, i] = z
    R[n + a, i] = w
    R[a, n + i] = -C.conj(w)
    R[n + a, n + i] = C.conj(z)
  end
  return R
end

function _stdJ(C, u)
  n = div(length(u), 2)
  return vcat([-C.conj(u[n + i]) for i in 1:n], [C.conj(u[i]) for i in 1:n])
end

_root_coords(w) = vcat([q[1] for q in w], [q[2] for q in w])

function _outer(C, u)
  K = C.K
  return matrix(K, length(u), 1, u)*matrix(K, 1, length(u), [C.conj(x) for x in u])
end

# Lean `zreflMatrix ζ u = 1 + (ζ - 1) u u* + (ζ̄ - 1) (Ju)(Ju)*` for a unit vector `u`.
function _zrefl_matrix(C, zeta, u)
  K = C.K
  @assert sum(x*C.conj(x) for x in u) == one(K)
  return identity_matrix(K, length(u)) + (zeta - 1)*_outer(C, u) +
    (C.conj(zeta) - 1)*_outer(C, _stdJ(C, u))
end

# Lean `reflMatrix u = 1 - 2 (u u* + (Ju)(Ju)*)` for a unit vector `u`.
_refl_matrix(C, u) = _zrefl_matrix(C, C.K(-1), u)

function _lean_swap(n, i, j)
  p = collect(1:n)
  p[i], p[j] = j, i
  return p
end

###########################################################################################
# Generators of the quaternion groups (`QGroup.gens`, `QPair.gensH`).
###########################################################################################

function _qgroup_gens(C, kappa)
  kind = kappa[1]
  I = _cyc_i(C)
  qi = (I, zero(C.K))
  qj = (zero(C.K), one(C.K))
  qomega = _quat(C, -1//2, 1//2, 1//2, 1//2)
  if kind == :cyc
    m = kappa[2]
    return [(_root_of_unity(C, m), zero(C.K))]
  elseif kind == :dic
    return [_q_omegaD(C, kappa[2]), (zero(C.K), I)]
  elseif kind == :tet
    return [qi, qj, qomega]
  elseif kind == :oct
    return [qi, qj, qomega, ((I - 1)*inv(_cyc_sqrt2(C)), zero(C.K))]
  else
    return [qi, qj, _cohen_sigma(C)]
  end
end

function _cohen_sigma(C)
  gr = _cyc_tau(C)
  return (gr//2 + (1 - gr)//2*_cyc_i(C), C.K(-1//2))
end

function _qpair_gensH(C, kappa)
  kind = kappa[1]
  I = _cyc_i(C)
  qi = (I, zero(C.K))
  qj = (zero(C.K), one(C.K))
  qk = (zero(C.K), I)
  qomega = _quat(C, -1//2, 1//2, 1//2, 1//2)
  if kind == :cyc
    m, p = kappa[2], kappa[3]
    return [(_root_of_unity(C, div(m, p)), zero(C.K))]
  elseif kind == :dic
    m, h = kappa[2], kappa[3]
    h == :cm && return [(_root_of_unity(C, m), zero(C.K))]
    h == :c2m && return [_q_omegaD(C, m)]
    h == :half && return [_q_omegaD(C, div(m, 2)), qk]
    return [_q_omegaD(C, m), qk]
  elseif kind == :tet
    return kappa[2] ? [qi, qj, qomega] : [qi, qj]
  elseif kind == :oct
    eta = ((I - 1)*inv(_cyc_sqrt2(C)), zero(C.K))
    return kappa[2] ? [qi, qj, qomega, eta] : [qi, qj, qomega]
  else
    return [qi, qj, _cohen_sigma(C)]
  end
end

function _qpair_conductor(kappa)
  kind = kappa[1]
  kind == :cyc && return lcm(4, kappa[2])
  kind == :dic && return lcm(4, 2*kappa[2])
  kind == :tet && return 4
  kind == :oct && return 8
  return 20
end

###########################################################################################
# The models.
###########################################################################################

# `monoSimpleMats 0 (1 % n) (K.gens) (gensH)` [Lean: `model_mono_eq_closure_refl`].
function _cohen_mono_mats(n::Int, kappa)
  C = _cyc_field(_qpair_conductor(kappa))
  one_q = _qone(C)
  mats = [_mono_matrix(C, _lean_swap(n, i, i + 1), fill(one_q, n)) for i in 1:(n - 1)]
  if n >= 2
    for k in _qgroup_gens(C, kappa)
      d = fill(one_q, n)
      d[1] = k
      d[2] = _qinv(C, k)
      push!(mats, _mono_matrix(C, _lean_swap(n, 1, 2), d))
    end
  end
  for h in _qpair_gensH(C, kappa)
    d = fill(one_q, n)
    d[1] = h
    push!(mats, _mono_matrix(C, collect(1:n), d))
  end
  return C, mats
end

# `pairReflMats X Y` [Lean: `CohenGenerators.lean`].
function _pair_refl_mats(C, X, Y)
  one_q = _qone(C)
  mats = [_mono_matrix(C, [2, 1], [one_q, one_q])]
  for x in X
    push!(mats, _mono_matrix(C, [2, 1], [_qinv(C, x), x]))
  end
  for h in Y
    push!(mats, _mono_matrix(C, [1, 2], [h, one_q]))
  end
  return mats
end

# Waldron's `G_m(a, b, r)`: `pairReflMats {ω^a, k, ω^b k} {ω^r}`, `ω = exp(πi/m)`
# [Lean: `model_dic_eq_closure_refl`].
function _cohen_dic_mats(m, a, b, r)
  C = _cyc_field(lcm(4, 2*m))
  om = _q_omegaD(C, m)
  qk = (zero(C.K), _cyc_i(C))
  X = [(om[1]^a, zero(C.K)), qk, _qmul(C, (om[1]^b, zero(C.K)), qk)]
  return C, _pair_refl_mats(C, X, [(om[1]^r, zero(C.K))])
end

# The six sporadic groups of pairs: `pairReflMats (sporadicReflX i) (sporadicReflY i)`
# [Lean: `model_pairs_eq_closure_refl`].
function _cohen_pairs_mats(i::Int)
  C = _cyc_field(40)
  s2 = inv(_cyc_sqrt2(C))
  gr = _cyc_tau(C)
  K = C.K
  q(a, b, c, d) = _quat(C, a, b, c, d)
  qi = q(0, 1, 0, 0)
  qj = q(0, 0, 1, 0)
  rtA = q(1//2, -1//2, 1//2, 1//2)
  rtB = q(1//2, -1//2, 1//2, -1//2)
  roF1 = q(0, -s2, s2, 0)
  roF2 = q(0, 0, s2, -s2)
  roE1 = q(s2, s2, 0, 0)
  roE2 = q(s2, 0, s2, 0)
  riC = q(-1//2, 1//2, 1//2, -1//2)
  riD = q(1//2, 0, -gr//2, (1 - gr)//2)
  riG = q(0, 1//2, (1 - gr)//2, gr//2)
  X = [[rtA, rtB], [qj, roF1, roF2], [roE1, roE2], [qi, riC, riD], [qi, qj, riG], [qi, riC, riD]][i + 1]
  Y = [[q(-1, 0, 0, 0)], [q(-1, 0, 0, 0)], [qi, qj], typeof(qi)[], [q(-1, 0, 0, 0)],
       [q(-1, 0, 0, 0)]][i + 1]
  return C, _pair_refl_mats(C, X, Y)
end

_block_conj(C, A) = block_diagonal_matrix([A, map_entries(C.conj, A)])

# Cohen's `E(H)`: `eReflMats t d tw`, `H = μ_{2d} K` [Lean: `CohenGeneratorsE.lean`].
function _cohen_E_mats(t::Int, d::Int, tw::Bool)
  base = t == 3 ? 24 : (t == 4 ? 8 : 60)
  C = _cyc_field(lcm(base, 2*d))
  K = C.K
  zeta = _root_of_unity(C, t)
  c, s = if t == 3
    K(1//3), _cyc_sqrt2(C)//3
  elseif t == 4
    K(1//2), K(1//2)
  else
    sqrt5 = _cyc_sqrt5(C)
    (5 + sqrt5)//10, sqrt5//5
  end
  mA = matrix(K, 2, 2, [zeta, 0, 0, 1])
  mB = matrix(K, 2, 2, [1 + (zeta - 1)*c, (zeta - 1)*s, (zeta - 1)*s, 1 + (zeta - 1)*(1 - c)])
  A, B = mA, mB
  gens2 = if t == 4 && (!tw || isodd(d))
    [_root_of_unity(C, 8)^3 .* M for M in (A*A*B, A*B*A, A*B*B)]
  elseif t == 5 && mod(d, 5) != 0 && iseven(d)
    [(_cyc_i(C)*_root_of_unity(C, 5)) .* M for M in (A*A*B, A*B*A, A*B*B)]
  elseif t == 5 && mod(d, 5) != 0
    [(-(_root_of_unity(C, 3)*_root_of_unity(C, 5)^4)) .* M for M in (A*B, B*A)]
  else
    [A, B]
  end
  mats = [_block_conj(C, M) for M in gens2]
  swapM = zero_matrix(K, 4, 4)
  # fromBlocks 0 [[0, 1], [-1, 0]] [[0, -1], [1, 0]] 0
  swapM[1, 4] = 1
  swapM[2, 3] = -1
  swapM[3, 2] = -1
  swapM[4, 1] = 1
  z2n = _root_of_unity(C, 2*d)
  scal = diagonal_matrix(K, [z2n, z2n, C.conj(z2n), C.conj(z2n)])
  push!(mats, swapM, scal*swapM)
  return C, mats
end

# The scalar extension `diag(A, Ā)`, `A ∈ stMats c n` [Lean: `model_complex_eq_closure`].
# The matrices of `complex_reflection_group_unitary` are already transposed, so this function
# returns transposed matrices.
function _cohen_complex_mats_transposed(c)
  G = complex_reflection_group_unitary(c)
  K = base_ring(G)
  conj = if K isa QQField || degree(K) == 1
    id_hom(K)
  else
    flag, N = Hecke.is_cyclotomic_type(K)
    flag ? hom(K, K, gen(K)^-1) : id_hom(K)
  end
  C = _CycField(K, one(K), 1, conj)
  return C, [_block_conj(C, matrix(g)) for g in gens(G)]
end

# --- Root systems of the primitive types of rank 3, 4 and 5 ---------------------------------

_cbasis(C, k, i) = [j == i ? _qone(C) : _qzero(C) for j in 1:k]

# `w (e_l + u e_m)` with `w = (1 + i)/2` (Lean `pw3`, `pw`).
function _pw(C, k, l, m, u)
  wq = _quat(C, 1//2, 1//2, 0, 0)
  v = [_qzero(C) for _ in 1:k]
  v[l] = wq
  v[m] = _qmul(C, wq, u)
  return v
end

# `dv β = β/2` (Lean `dv`).
_dv(C, beta) = [_qscale(C.K(1//2), x) for x in beta]

# The first two vectors `sType 0`, `sType 1` of `S` and the vector `uD 0 0` of `U`
# [Lean: `ThreeSystemsS.lean`, `ThreeSystemsU.lean`], as real coordinates
# `(re, imI, imJ, imK)`.
const _S_TYPE = [
  [(-1//2, 0, 0, 0), (-1//2, 0, 0, 0), (0, 0, 1//2, 0), (0, 0, 0, 1//2)],
  [(-1//2, 0, 0, 0), (0, -1//2, 0, 0), (0, -1//2, 0, 0), (0, 1//2, 0, 0)],
]
const _U_D00 = [(0, 0, 0, 0), (1//2, 0, 0, 0), (-1//4, -1//4, 1//4, 1//4), (1//4, -1//4, 1//4, 1//4)]

_quat_vec(C, v) = [_quat(C, x...) for x in v]

# The roots `qRoots`, `rRoots`, `s1Roots`, `s2Roots`, `s3Roots`, `tRoots`, `uRoots`
# [Lean: `model_six_eq_closure_refl`, `model_eight_eq_closure_refl`,
# `model_ten_eq_closure_refl` in `CohenGeneratorsPrimitive.lean`].
function _cohen_root_mats(name::Symbol)
  C = _cyc_field(name == :Q ? 24 : (name in (:R, :T) ? 20 : 4))
  half = C.K(1//2)
  qhalf = (half, zero(C.K))
  qi, qj, qk = _qbasis(C)[2:4]
  one_q = _qone(C)
  roots = if name == :Q || name == :R
    y = name == :Q ? _quat(C, 1//4, 1//4, _cyc_sqrt2(C)*_cyc_sqrt3(C)//4, 0) :
      _quat(C, _cyc_sqrt5(C)//4, 1//4, 1//4, 1//4)
    [_cbasis(C, 3, 1), _pw(C, 3, 1, 2, qi), _pw(C, 3, 2, 3, _qneg(one_q)), [qhalf, qhalf, y]]
  elseif name == :S1
    [_cbasis(C, 4, 1), _cbasis(C, 4, 2), _quat_vec(C, _S_TYPE[1]), _quat_vec(C, _S_TYPE[2])]
  elseif name == :S2
    [_cbasis(C, 4, 1), _pw(C, 4, 1, 2, one_q), _dv(C, fill(one_q, 4)),
     _dv(C, [one_q, qi, qj, qk])]
  elseif name == :S3
    [_cbasis(C, 4, 1), _pw(C, 4, 1, 2, one_q), _pw(C, 4, 1, 2, qi), _dv(C, fill(one_q, 4)),
     _dv(C, [one_q, qi, qj, qk])]
  elseif name == :T
    # `rv τσ` with `τσ = (φ + (φ - 1) i + k)/2`, and `pvec 1 = (1, i, j, k)/2`.
    phi = _cyc_tau(C)
    rv = [(x, zero(C.K)) for x in (phi//2, (phi - 1)//2, zero(C.K), half)]
    [_cbasis(C, 4, 1), _cbasis(C, 4, 2), rv, _dv(C, [one_q, qi, qj, qk])]
  else
    [_cbasis(C, 5, 1), _cbasis(C, 5, 2), [_quat_vec(C, _S_TYPE[1]); [_qzero(C)]],
     [_quat_vec(C, _S_TYPE[2]); [_qzero(C)]], [_quat_vec(C, _U_D00); [qhalf]]]
  end
  return C, [_refl_matrix(C, _root_coords(w)) for w in roots]
end

# --- The six primitive types of rank two ----------------------------------------------------

# `axisRefl z = [[-z₀, -q], [-q̄, z₀]]`, `q = z₁ + z₂ i + z₃ j + z₄ k`, as rows of quaternions.
function _axis_refl(C, z)
  q = _quat(C, z[2], z[3], z[4], z[5])
  z0 = (C.K(z[1]), zero(C.K))
  return [[_qneg(z0), _qneg(q)], [_qneg(_qstar(C, q)), z0]]
end

# `cmat u η = 1 - lmat u (1 - η̄)`, `lmat u c = (ū_j c u_k / |u|²)`.
function _cmat(C, u, eta)
  c = _qadd(_qone(C), _qneg(_qstar(C, eta)))
  s = inv(_qnorm2(C, u[1]) + _qnorm2(C, u[2]))
  entry(j, k) = _qadd(j == k ? _qone(C) : _qzero(C),
                     _qneg(_qscale(s, _qmul(C, _qmul(C, _qstar(C, u[j]), c), u[k]))))
  return [[entry(j, k) for k in 1:2] for j in 1:2]
end

function _cohen_four_mats(name::Symbol)
  if name == :O1 || name == :O2
    C = _cyc_field(3)
    K = C.K
    omega = _root_of_unity(C, 3)
    theta = 1 + 2*omega
    line = [[omega - omega^2, 0, 0, 0], [0, 1, -omega^2, -omega], [0, 1, -omega, -omega^2],
            [0, 1, -1, -omega^2], [0, 1, -omega, -1], [0, 1, -omega^2, -1], [0, 1, -1, -omega],
            [1, omega^2, omega, 0], [1, omega, omega^2, 0], [1, 1, 1, 0]]
    eline = [[0, 0, -theta, 0], [1 + omega, 1 + omega, -omega, 0], [omega, omega, -1 - omega, 0],
             [-1, -omega, -omega, 0], [-omega, -1, -omega, 0], [-1 - omega, 1, -1 - omega, 0],
             [1, -1 - omega, -1 - omega, 0], [1 + omega, 0, 1, -1], [-omega, 0, 1, -1],
             [-1, 0, 1, -1]]
    # `o1Gens`, `o2Gens`: the reflections in the vectors `J z` are redundant (`zreflMatrix_sq`).
    lines = name == :O1 ? line : vcat(line, eline)
    roots = [[theta//3*K(x) for x in l] for l in lines]
    @assert all(z -> sum(x*C.conj(x) for x in z) == one(K), roots)
    # qcoords z = (z₀, z₂ | z₁, z₃)
    return C, [_zrefl_matrix(C, omega, [z[1], z[3], z[2], z[4]]) for z in roots]
  elseif name == :O3 || name == :P3
    C = _cyc_field(24)
    K = C.K
    r2 = _cyc_sqrt2(C)//2
    short(m) = [k == 1 ? r2 : (k == m ? -r2 : zero(K)) for k in 1:5]
    first_axis = if name == :O3
      c = (2*_cyc_sqrt3(C) - _cyc_sqrt2(C))//10
      [k == 1 ? r2 + c : c for k in 1:5]
    else
      [k == 1 ? one(K) : zero(K) for k in 1:5]
    end
    axes = [first_axis, short(2), short(3), short(4), short(5)]
    return C, [_q_to_c(C, _axis_refl(C, z)) for z in axes]
  else
    C = _cyc_field(4)
    qroot = [[_qone(C), _qzero(C)], [_qone(C), _qone(C)]]
    qi, qj, qk = _qbasis(C)[2:4]
    Ms = name == :P2 ? [_cmat(C, qroot[1], qi), _cmat(C, qroot[1], qj), _cmat(C, qroot[2], qi)] :
      [_cmat(C, qroot[1], qk), _cmat(C, qroot[2], qi)]
    return C, [_q_to_c(C, M) for M in Ms]
  end
end

"""
    symplectic_reflection_group(T::SymplecticReflectionGroupType, model::Symbol=:unitary)
    symplectic_reflection_group(family::Symbol, params...; model::Symbol=:unitary)
    symplectic_reflection_group(name::Symbol; model::Symbol=:unitary)

Return a model of the symplectic reflection group type `T` as a matrix group on `ℂ²ⁿ`,
`n = rank(T)`, together with its invariant symplectic form (see [`symplectic_form`](@ref)). The second form constructs the type with
[`symplectic_reflection_group_type`](@ref)`(family, params...)`; the third is short for
`symplectic_reflection_group(:primitive, name)`, for the thirteen names `:O1`, …, `:U`.

The only model is `:unitary`: the group generated by the transposes of the matrices of the
Lean theorems `model_*_eq_closure(_refl)`. Its generators are unitary and commute with the
quaternionic structure `J(x, y) = (-ȳ, x̄)` (see [`quaternionic_structure_matrix`](@ref)).
Hence they preserve the symplectic form with Gram matrix `S` of
[`quaternionic_structure_matrix`](@ref), that is, `g * S * transpose(g) == S`.

The names `quaternionic_reflection_group`, `quaternionic_reflection_group_type` and
`quaternionic_reflection_group_model` are aliases.

# Examples
```jldoctest
julia> G = symplectic_reflection_group(:S1);

julia> degree(G), order(G)
(8, 6912)

julia> symplectic_reflection_group_type(G)
SymplecticReflectionGroupType(:primitive, :S1)

julia> order(symplectic_reflection_group(:mono, 2, :T, (:D, 2)))
384
```
"""
function symplectic_reflection_group(T::SymplecticReflectionGroupType,
                                       model::Symbol=:unitary)
  @req model == :unitary "The only model of symplectic reflection groups is :unitary"
  p = T.params
  if T.family == :complex
    C, mats = _cohen_complex_mats_transposed(p[1])
  else
    C, mats = if T.family == :mono
      _cohen_mono_mats(p[1], _qpair_from_names(p[2], p[3]))
    elseif T.family == :waldron
      _cohen_dic_mats(p...)
    elseif T.family == :pairs
      _cohen_pairs_mats(p[1])
    elseif T.family == :E
      _cohen_E_mats(p...)
    else
      kind = _COHEN_PRIMITIVE_NAMES[p[1]][1]
      kind == :four ? _cohen_four_mats(p[1]) : _cohen_root_mats(p[1])
    end
    mats = [transpose(M) for M in mats]
  end
  mats = unique(mats)
  G = matrix_group(mats)
  set_attribute!(G, :symplectic_reflection_group_type, T)
  set_attribute!(G, :symplectic_reflection_group_model, model)
  set_attribute!(G, :is_symplectic_reflection_group, true)
  set_attribute!(G, :symplectic_form, alternating_form(quaternionic_structure_matrix(C.K, rank(T))))
  return G
end

symplectic_reflection_group(family::Symbol, param, params...; model::Symbol=:unitary) =
  symplectic_reflection_group(symplectic_reflection_group_type(family, param, params...),
                                model)

function symplectic_reflection_group(name::Symbol; model::Symbol=:unitary)
  @req haskey(_COHEN_PRIMITIVE_NAMES, name) "Unknown primitive type $name; use (family, params...)"
  return symplectic_reflection_group(symplectic_reflection_group_type(:primitive, name),
                                       model)
end

"""
    symplectic_reflection_group_type(G::MatGroup)

Return the symplectic reflection group type of a group constructed by
[`symplectic_reflection_group`](@ref), or `nothing`.
"""
function symplectic_reflection_group_type(G::MatGroup)
  return get_attribute(G, :symplectic_reflection_group_type, nothing)
end

"""
    symplectic_reflection_group_model(G::MatGroup)

Return the model of a group constructed by [`symplectic_reflection_group`](@ref), or
`nothing`.
"""
function symplectic_reflection_group_model(G::MatGroup)
  return get_attribute(G, :symplectic_reflection_group_model, nothing)
end

const QuaternionicReflectionGroupType = SymplecticReflectionGroupType
const quaternionic_reflection_group = symplectic_reflection_group
const quaternionic_reflection_group_type = symplectic_reflection_group_type
const quaternionic_reflection_group_model = symplectic_reflection_group_model

"""
    quaternionic_structure_matrix(K, n)

The quaternionic structure `J(x, y) = (-ȳ, x̄)` of `ℂ²ⁿ` is `v ↦ conj(v) * S` for row vectors
`v`, with the matrix `S` returned here. A matrix `g` commutes with `J` if and only if
`conj(g) * S == S * g`. If `g` is moreover unitary, then `g * S * transpose(g) == S`: `g`
preserves the alternating form with Gram matrix `S`.
"""
function quaternionic_structure_matrix(K::Field, n::Int)
  S = zero_matrix(K, 2*n, 2*n)
  for i in 1:n
    # (x, y) ↦ (-ȳ, x̄): row vector conj(v) times S
    S[n + i, i] = -1
    S[i, n + i] = 1
  end
  return S
end

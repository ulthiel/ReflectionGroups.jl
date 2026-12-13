###########################################################################################
# The `:unitary` models of the irreducible Shephard--Todd types.
#
# The generating matrices are those of the Lean formalization of the Shephard--Todd
# classification (repository `lean-formalizations`, library `Ulthiel`): the sets
# `ComplexReflectionGroup.stMats c n` of
# `Ulthiel/ComplexReflectionGroup/Classification/MatrixModels.lean`. The Lean theorem
# `ComplexReflectionGroup.isOfClass_stMats` proves that `stMats c n` generates a group of
# class `c` on `ℂⁿ`.
#
# Lean matrices act on column vectors, OSCAR matrices on row vectors. Every matrix below
# is therefore the transpose of the corresponding Lean matrix. For a reflection with root
# `a` and eigenvalue `ζ`, Lean's `reflMat a ζ = 1 - (1-ζ)/|a|² a a*` becomes
# `1 - (1-ζ)/|a|² conj(a)ᵀ a` for the row vector `a`.
#
# The coefficient fields are cyclotomic fields `ℚ(ζ_N)` with `ζ_N = exp(2πi/N)` (or `ℚ`
# and `ℚ(√n)` where nothing else is needed). No attempt is made to minimize them.
###########################################################################################

# A cyclotomic field `ℚ(ζ_N)` with its generator and complex conjugation.
struct _CycField
  K::Field
  z::FieldElem
  N::Int
  conj::Map
end

function _cyc_field(N::Int)
  if N <= 2
    return _CycField(QQ, QQ(-1), 2, id_hom(QQ))
  end
  K, z = cyclotomic_field(N)
  return _CycField(K, z, N, hom(K, K, z^-1))
end

# `exp(2πi/k)`; requires `k | N`.
function _root_of_unity(C::_CycField, k::Int)
  @assert mod(C.N, k) == 0
  return C.z^div(C.N, k)
end

_cyc_i(C::_CycField) = _root_of_unity(C, 4)

function _cyc_sqrt2(C::_CycField)
  r = _root_of_unity(C, 8)
  return r + inv(r)
end

function _cyc_sqrt3(C::_CycField)
  r = _root_of_unity(C, 12)
  return r + inv(r)
end

# `√5 = 1 + 2 (ζ₅ + ζ₅⁴)`.
function _cyc_sqrt5(C::_CycField)
  r = _root_of_unity(C, 5)
  return 1 + 2*(r + r^4)
end

# The golden ratio `τ = (1 + √5)/2 = 1 + ζ₅ + ζ₅⁴`.
function _cyc_tau(C::_CycField)
  r = _root_of_unity(C, 5)
  return 1 + r + r^4
end

# The reflection with row root `a` and eigenvalue `zeta`, acting from the right.
function _unitary_reflection_matrix(C::_CycField, a::Vector, zeta)
  K = C.K
  n = length(a)
  A = matrix(K, 1, n, a)
  Ac = matrix(K, 1, n, [C.conj(x) for x in a])
  norm2 = (A*transpose(Ac))[1, 1]
  return identity_matrix(K, n) - (1 - zeta)//norm2*transpose(Ac)*A
end

_unit_vector(K, d::Int, i::Int) = [j == i ? one(K) : zero(K) for j in 1:d]

# The transpose of Lean's `monoMat t σ` (`e_i ↦ t_i e_{σ(i)}`) for a permutation given as
# a vector of images.
function _monomial_matrix(K, t::Vector, sigma::Vector{Int})
  n = length(t)
  M = zero_matrix(K, n, n)
  for i in 1:n
    M[i, sigma[i]] = t[i]
  end
  return M
end

###########################################################################################
# Imprimitive types: `monoGens m p n` [Lean: `MonomialGenerators.lean`].
###########################################################################################

# `G(m,1,1)`: `diag(ζ_m)`. `G(m,p,n)`, `n ≥ 2`, `m ≥ 2`: the transpositions `(k, k+1)`, the
# twisted transposition `s' = monoMat (swT 0 1 ζ) (swap 0 1)` if `p ≠ 1`, and `diag(ζ^p, 1, …)`
# if `p ≠ m`.
function _unitary_monomial_model(m::Int, p::Int, n::Int)
  C = _cyc_field(m)
  K = C.K
  zeta = m <= 2 ? K(m == 1 ? 1 : -1) : _root_of_unity(C, m)
  if n == 1
    return C, [matrix(K, 1, 1, [zeta])]
  end
  gens = dense_matrix_type(K)[]
  for k in 1:(n - 1)
    sigma = collect(1:n)
    sigma[k], sigma[k + 1] = k + 1, k
    push!(gens, _monomial_matrix(K, fill(one(K), n), sigma))
  end
  if p != 1
    t = fill(one(K), n)
    t[1] = zeta
    t[2] = inv(zeta)
    sigma = collect(1:n)
    sigma[1], sigma[2] = 2, 1
    push!(gens, _monomial_matrix(K, t, sigma))
  end
  if p != m
    t = fill(one(K), n)
    t[1] = zeta^p
    push!(gens, _monomial_matrix(K, t, collect(1:n)))
  end
  return C, gens
end

###########################################################################################
# The symmetric group `G(1,1,n) = A_{n-1}` on `ℂ^{n-1}`: `aMats` [Lean: `AGenerators.lean`]:
# the roots `e_i - e_{i+1}` and `(1, …, 1, 2 - √n)`.
###########################################################################################

function _unitary_symmetric_model(n::Int)
  d = n - 1
  square, r = is_square_with_sqrt(ZZ(n))
  if square
    K = QQ
    sqrt_n = QQ(r)
  else
    R, x = polynomial_ring(QQ, :x; cached=false)
    K, sqrt_n = number_field(x^2 - n, "sqrt$n")
  end
  C = _CycField(K, one(K), 1, id_hom(K))
  roots = [_unit_vector(K, d, i) - _unit_vector(K, d, i + 1) for i in 1:(d - 1)]
  last_root = fill(one(K), d)
  last_root[d] = 2 - sqrt_n
  push!(roots, last_root)
  return C, [_unitary_reflection_matrix(C, a, K(-1)) for a in roots]
end

###########################################################################################
# Rank two: `rk2Mats k`, `4 ≤ k ≤ 22` [Lean: `RankTwoGenerators.lean`].
###########################################################################################

# The transposes of Lean's `rk2R₁ t = diag(ζ_t, 1)`, `rk2R₂ t` (root `rk2Root t`,
# eigenvalue `ζ_t`) and `rk2Q = diag(1, ω)`.
function _rank_two_building_blocks(C::_CycField, t::Int)
  K = C.K
  zeta = _root_of_unity(C, t)
  root = if t == 3
    [one(K), _cyc_sqrt2(C)]
  elseif t == 4
    [one(K), one(K)]
  else
    [_cyc_tau(C), one(K)]
  end
  R1 = _unitary_reflection_matrix(C, [one(K), zero(K)], zeta)
  R2 = _unitary_reflection_matrix(C, root, zeta)
  Q = _unitary_reflection_matrix(C, [zero(K), one(K)], _root_of_unity(C, 3))
  return R1, R2, Q
end

# Since transposition reverses products, the Lean word `A * B` becomes `Bᵀ * Aᵀ`; the
# helper `w(A, B, ...)` takes the Lean factors in Lean order and returns the transpose.
_lean_word(factors...) = prod(reverse(collect(factors)))

function _unitary_rank_two_model(k::Int)
  t = k <= 7 ? 3 : (k <= 15 ? 4 : 5)
  C = _cyc_field(t == 5 ? 60 : 24)
  K = C.K
  R1, R2, Q = _rank_two_building_blocks(C, t)
  w = _lean_word
  I = _cyc_i(C)
  z3 = _root_of_unity(C, 3)
  z5 = t == 5 ? _root_of_unity(C, 5) : zero(K)
  # oC = (1 - i)/√2 = exp(-2πi/8)
  oC = t == 4 ? inv(_root_of_unity(C, 8)) : zero(K)
  inv1 = inv(R1)
  gens = if k == 4
    [R1, R2]
  elseif k == 5
    [Q, R2]
  elseif k == 6
    [I*w(R1, R2, R2), R1]
  elseif k == 7
    [I*w(R1, R2, R2), R1, Q]
  elseif k == 8
    [R1, R2]
  elseif k == 9
    [oC*w(R1, R1, R2), R1]
  elseif k == 10
    [(I*z3^2)*w(R1, R2), R1]
  elseif k == 11
    [(I*z3^2)*w(R1, R2), oC*w(R1, R1, R2), R1]
  elseif k == 12
    S = oC*w(R1, R1, R2)
    [S, w(inv1, S, R1), w(R1, S, inv1)]
  elseif k == 13
    S = oC*w(R1, R1, R2)
    [w(R1, R1), S, w(inv1, S, R1)]
  elseif k == 14
    [(I*z3^2)*w(R1, R2), oC*w(R1, R1, R2)]
  elseif k == 15
    [w(R1, R1), (I*z3^2)*w(R1, R2), oC*w(R1, R1, R2)]
  elseif k == 16
    [R1, R2]
  elseif k == 17
    [R1, (I*z5)*w(R1, R1, R2)]
  elseif k == 18
    [R1, (-(z3^2*z5^4))*w(R1, R2)]
  elseif k == 19
    [(I*z5)*w(R1, R1, R2), (-(z3^2*z5^4))*w(R1, R2), R1]
  elseif k == 20
    S = (-(z3^2*z5^4))*w(R1, R2)
    [S, w(inv1, S, R1)]
  elseif k == 21
    [(-(z3^2*z5^4))*w(R1, R2), (I*z5)*w(R1, R1, R2)]
  elseif k == 22
    S = (I*z5)*w(R1, R1, R2)
    [S, w(R1, S, inv1), w(R2, S, inv(R2))]
  end
  return C, gens
end

###########################################################################################
# Primitive groups of rank at least three: `primMats` [Lean: `MatrixModels.lean` and the
# root sets in `EGenerators.lean`, `KGenerators.lean`, `FourGenerators.lean`,
# `StarGenerators.lean`, `TernaryGenerators.lean`]. All line systems are those of
# Lehrer--Taylor (2009), §7.6 and §8.5.
###########################################################################################

function _unitary_exceptional_higher_rank_model(k::Int)
  e(C, d, i) = _unit_vector(C.K, d, i)
  if k == 23 || k == 27 || k == 30
    # H3 = G23: e₁, h₁ = (1, τ, τ⁻¹), e₀. J₃⁽⁵⁾ = G27: h₃, h₁, e₀ with
    # h₃ = (τ + ω, τ⁻¹ω - 1, 0). H4 = G30: e₁, (1, τ, τ⁻¹, 0), e₀, (1, 1, 1, 1).
    C = _cyc_field(k == 27 ? 15 : 5)
    K = C.K
    tau = _cyc_tau(C)
    if k == 23
      roots = [e(C, 3, 2), [one(K), tau, tau - 1], e(C, 3, 1)]
    elseif k == 27
      omega = _root_of_unity(C, 3)
      roots = [[tau + omega, (tau - 1)*omega - 1, zero(K)], [one(K), tau, tau - 1], e(C, 3, 1)]
    else
      roots = [e(C, 4, 2), [one(K), tau, tau - 1, zero(K)], e(C, 4, 1), fill(one(K), 4)]
    end
    return C, [_unitary_reflection_matrix(C, a, K(-1)) for a in roots]
  elseif k == 24
    # J₃⁽⁴⁾: e₁ - e₂, e₂, (λ, λ, 2) with λ = -(1 + i√7)/2 = ζ₇³ + ζ₇⁵ + ζ₇⁶.
    C = _cyc_field(7)
    K = C.K
    z = C.z
    lambda = z^3 + z^5 + z^6
    roots = [e(C, 3, 2) - e(C, 3, 3), e(C, 3, 3), [lambda, lambda, K(2)]]
    return C, [_unitary_reflection_matrix(C, a, K(-1)) for a in roots]
  elseif k in (25, 26, 32)
    # L₃ = G25: e₀, e₁, (1, 1, 1); M₃ = G26: e₁, (1, 1, 1) and the involution in
    # (1, -1, 0); L₄ = G32: e₀, e₁, (1, 1, 1, 0), (0, 1, -1, -1). Order-three reflections
    # have eigenvalue ω.
    C = _cyc_field(3)
    K = C.K
    omega = _root_of_unity(C, 3)
    if k == 25
      gens = [_unitary_reflection_matrix(C, a, omega)
              for a in [e(C, 3, 1), e(C, 3, 2), K.([1, 1, 1])]]
    elseif k == 26
      gens = [_unitary_reflection_matrix(C, a, omega) for a in [e(C, 3, 2), K.([1, 1, 1])]]
      push!(gens, _unitary_reflection_matrix(C, K.([1, -1, 0]), K(-1)))
    else
      gens = [_unitary_reflection_matrix(C, a, omega)
              for a in [e(C, 4, 1), e(C, 4, 2), K.([1, 1, 1, 0]), K.([0, 1, -1, -1])]]
    end
    return C, gens
  elseif k == 28
    # F₄: e₁ - e₂, e₂ - e₃, e₃, (1, -1, -1, -1).
    C = _cyc_field(1)
    K = C.K
    roots = [e(C, 4, 2) - e(C, 4, 3), e(C, 4, 3) - e(C, 4, 4), e(C, 4, 4), K.([1, -1, -1, -1])]
    return C, [_unitary_reflection_matrix(C, a, K(-1)) for a in roots]
  elseif k == 29 || k == 31
    # N₄ = G29: e₀ - e₁, e₁ - e₂, e₀ - i e₁, (1, 1, 1, 1). O₄ = G31: additionally e₀.
    C = _cyc_field(4)
    K = C.K
    i = _cyc_i(C)
    roots = [e(C, 4, 1) - e(C, 4, 2), e(C, 4, 2) - e(C, 4, 3), e(C, 4, 1) - i .* e(C, 4, 2),
             fill(one(K), 4)]
    k == 31 && pushfirst!(roots, e(C, 4, 1))
    return C, [_unitary_reflection_matrix(C, a, K(-1)) for a in roots]
  elseif k == 33
    # K₅: e₀ - e₁, e₁ - e₂, e₂ - e₃, e₂ - ω e₃, (1, 1, 1, 1, i√2).
    C = _cyc_field(24)
    K = C.K
    omega = _root_of_unity(C, 3)
    roots = [e(C, 5, 1) - e(C, 5, 2), e(C, 5, 2) - e(C, 5, 3), e(C, 5, 3) - e(C, 5, 4),
             e(C, 5, 3) - omega .* e(C, 5, 4),
             [one(K), one(K), one(K), one(K), _cyc_i(C)*_cyc_sqrt2(C)]]
    return C, [_unitary_reflection_matrix(C, a, K(-1)) for a in roots]
  elseif k == 34
    # K₆: e₁ - e₂, e₂ - e₃, e₃ - e₄, e₄ - e₅, e₄ - ω e₅, (1, …, 1).
    C = _cyc_field(3)
    K = C.K
    omega = _root_of_unity(C, 3)
    roots = [e(C, 6, 2) - e(C, 6, 3), e(C, 6, 3) - e(C, 6, 4), e(C, 6, 4) - e(C, 6, 5),
             e(C, 6, 5) - e(C, 6, 6), e(C, 6, 5) - omega .* e(C, 6, 6), fill(one(K), 6)]
    return C, [_unitary_reflection_matrix(C, a, K(-1)) for a in roots]
  elseif k == 35
    # E₆: e₀ - e₁, …, e₃ - e₄, e₃ + e₄, (1, 1, 1, 1, 1, √3).
    C = _cyc_field(12)
    K = C.K
    roots = [e(C, 6, j) - e(C, 6, j + 1) for j in 1:4]
    push!(roots, e(C, 6, 4) + e(C, 6, 5), vcat(fill(one(K), 5), [_cyc_sqrt3(C)]))
    return C, [_unitary_reflection_matrix(C, a, K(-1)) for a in roots]
  elseif k == 36
    # E₇: e₀ - e₁, …, e₄ - e₅, e₄ + e₅, (1, 1, 1, 1, 1, 1, √2).
    C = _cyc_field(8)
    K = C.K
    roots = [e(C, 7, j) - e(C, 7, j + 1) for j in 1:5]
    push!(roots, e(C, 7, 5) + e(C, 7, 6), vcat(fill(one(K), 6), [_cyc_sqrt2(C)]))
    return C, [_unitary_reflection_matrix(C, a, K(-1)) for a in roots]
  elseif k == 37
    # E₈: e₁ - e₂, …, e₆ - e₇, e₆ + e₇, (1, …, 1).
    C = _cyc_field(1)
    K = C.K
    roots = [e(C, 8, j) - e(C, 8, j + 1) for j in 2:7]
    push!(roots, e(C, 8, 7) + e(C, 8, 8), fill(one(K), 8))
    return C, [_unitary_reflection_matrix(C, a, K(-1)) for a in roots]
  end
  error("Invalid exceptional Shephard--Todd number")
end

"""
    complex_reflection_group_unitary(t::Union{Int, Tuple{Int, Int, Int}})

Return the `:unitary` model of the irreducible Shephard--Todd type `t`: the matrix group
generated by the transposes of the matrices `ComplexReflectionGroup.stMats c n` of the Lean
formalization (see the manual for the dictionary between `t` and the Lean class `c`). The
generators are unitary for the standard Hermitian form.
"""
function complex_reflection_group_unitary(t::Union{Int, Tuple{Int, Int, Int}})
  if t isa Int
    @req 4 <= t <= 37 "Exceptional Shephard--Todd numbers range from 4 to 37"
    C, gens = t <= 22 ? _unitary_rank_two_model(t) : _unitary_exceptional_higher_rank_model(t)
  else
    m, p, n = t
    if m == 1 && p == 1
      C, gens = _unitary_symmetric_model(n)
    else
      C, gens = _unitary_monomial_model(m, p, n)
    end
  end
  return matrix_group(gens)
end

###########################################################################################
# Marking of the `:unitary` models of exceptional types.
#
# For every reference hyperplane orbit we record a generator whose hyperplane lies in the
# orbit and the power of it that is the distinguished reflection (nontrivial eigenvalue
# `exp(2πi/e_H)` under the standard embedding of the cyclotomic coefficient field). The
# orbit is determined by the pointwise stabilizer order and the number of hyperplanes,
# except for G5, G7 and G28. There the two orbits with equal invariants are exchanged by an
# automorphism that preserves the reflection character: for both assignments there is a
# basis change carrying the CHEVIE generators to distinguished reflections of the
# respective orbits (checked by computation, see the tests). We assign the orbits in the
# order of the generators.
###########################################################################################

# `exp(2πi/e)` in the coefficient field of a `:unitary` model.
function _unitary_exp(K::Field, e::Int)
  e == 1 && return one(K)
  e == 2 && return K(-1)
  flag, N = Hecke.is_cyclotomic_type(K)
  @assert flag
  z = gen(K)
  if mod(N, e) == 0
    return z^div(N, e)
  end
  # N odd: exp(2πi/2N) = -z^((N+1)/2)
  @assert isodd(N) && mod(2*N, e) == 0
  return (-z^div(N + 1, 2))^div(2*N, e)
end

function _unitary_orbit_marking(W::MatGroup, C::ComplexReflectionGroupType)
  t = C.type[1]
  t isa Int || return nothing
  K = base_ring(W)
  candidates = _reflection_hyperplane_orbit_candidates(W)
  orbit_types = reflection_hyperplane_orbits(C)
  unused = trues(length(candidates))
  marking = Tuple{Int, Int}[]
  for orbit_type in orbit_types
    e = pointwise_stabilizer_order(orbit_type)
    h = number_of_hyperplanes(orbit_type)
    position = findfirst(eachindex(candidates)) do i
      unused[i] && candidates[i].order == e && length(candidates[i].hyperplanes) == h
    end
    @assert position !== nothing
    unused[position] = false
    seed = candidates[position].seed
    index = findfirst(==(seed), gens(W))
    target = _unitary_exp(K, e)
    power = findfirst(1:(e - 1)) do p
      gcd(p, e) == 1 || return false
      _, data = is_complex_reflection_with_data(seed^p)
      eigenvalue(data) == target
    end
    @assert power !== nothing
    push!(marking, (index, power))
  end
  return marking
end

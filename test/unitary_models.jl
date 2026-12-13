_st_rank_for_test(k) = k <= 27 ? 3 : (k <= 32 ? 4 : (5, 6, 6, 7, 8)[k - 32])
# The `:unitary` models of the Shephard--Todd types (Lean `stMats`).
#
# Proved in Lean: `stMats c n` generates a group of class `c` (`isOfClass_stMats`), so the
# orders below follow from Lean together with the order formulas of the types. Computed here:
# the orders themselves, unitarity, the number of reflections, and the orbit marking.

@testset ":unitary models of Shephard--Todd types" begin
  function is_unitary_model(W)
    K = base_ring(W)
    flag, N = K isa QQField ? (true, 1) : Hecke.is_cyclotomic_type(K)
    conj = (K isa QQField || !flag) ? identity : (x -> hom(K, K, gen(K)^-1)(x))
    n = degree(W)
    return all(g -> matrix(g)*transpose(map_entries(conj, matrix(g))) == identity_matrix(K, n),
               gens(W))
  end

  types = Any[collect(4:37)...]
  append!(types, [(1, 1, n) for n in 2:6])
  append!(types, [(m, 1, 1) for m in 2:5])
  append!(types, [(2, 1, 2), (3, 3, 2), (4, 2, 2), (6, 3, 2), (5, 5, 2), (2, 1, 3), (2, 2, 3),
                  (3, 3, 3), (4, 2, 3), (2, 2, 4), (3, 1, 4), (6, 3, 4)])
  for t in types
    T = t isa Int ? complex_reflection_group_type(t) : complex_reflection_group_type(t...)
    W = complex_reflection_group_unitary(t)
    @test order(W) == order(T)
    @test is_unitary_model(W)
    @test all(g -> rank(matrix(g) - identity_matrix(base_ring(W), degree(W))) == 1, gens(W))
  end

  # Number of generators: rank many, except for the badly generated G31 (Lean commit
  # removing redundant roots).
  for k in 23:37
    @test length(gens(complex_reflection_group_unitary(k))) == (k == 31 ? 5 : _st_rank_for_test(k))
  end

  # `:unitary` is the default model, and its orbit marking reproduces the reflection classes.
  for t in [5, 7, 11, 26, 28, (4, 2, 2), (6, 3, 4)]
    W = t isa Int ? complex_reflection_group(t) : complex_reflection_group(t...)
    T = complex_reflection_group_type(W)
    @test complex_reflection_group_model(W) == [:unitary]
    @test sum(length, reflection_classes(W)) == number_of_reflections(T)
    @test reflection_class_type.(reflection_classes(W)) == reflection_classes(T)
  end
end

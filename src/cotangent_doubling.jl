# The cotangent doubling of a matrix group.

@doc raw"""
    cotangent_doubling(G::MatGroup{T}) where T <: QQAlgFieldElem

Return the cotangent doubling of the matrix group `G`.

If `G` acts on ``\mathfrak h`` by matrices ``g``, the returned group acts on
``\mathfrak h \oplus \mathfrak h^*`` by

```math
g^\star = \begin{pmatrix}g&0\\0&g^{-\mathsf T}\end{pmatrix}.
```

The result retains `G` as its source, together with the two block embeddings
and the standard alternating form

```math
\Omega = \begin{pmatrix}0&I\\-I&0\end{pmatrix}.
```

If `G` already has a complex reflection group type, that type and the chosen
model are retained as *source* metadata.  They are deliberately not assigned
as the complex reflection group type and model of the doubled representation.
"""
function cotangent_doubling(G::MatGroup{T}) where {T <: QQAlgFieldElem}
  K = base_ring(G)
  n = degree(G)
  matspace = matrix_space(K, 2*n, 2*n)
  generators = elem_type(matspace)[]

  for g in gens(G)
    doubled_generator =
      matspace(block_diagonal_matrix([matrix(g), transpose(matrix(g^-1))]))
    push!(generators, doubled_generator)
  end

  # Supplying the base field and degree is essential when `G` is trivial and
  # consequently has no generators (including in ambient dimension zero).
  doubled_group = matrix_group(K, 2*n, generators)

  identity_block = identity_matrix(K, n)
  primal_embedding = zero_matrix(K, n, 2*n)
  primal_embedding[1:n, 1:n] = identity_block
  dual_embedding = zero_matrix(K, n, 2*n)
  dual_embedding[1:n, n + 1:2*n] = identity_block

  omega = zero_matrix(K, 2*n, 2*n)
  omega[1:n, n + 1:2*n] = identity_block
  omega[n + 1:2*n, 1:n] = -identity_block

  source_type = complex_reflection_group_type(G)
  source_model = complex_reflection_group_model(G)
  set_attribute!(
    doubled_group,
    :order,
    source_type === nothing ? order(G) : order(source_type),
  )
  set_attribute!(doubled_group, :cotangent_doubling_source, G)
  set_attribute!(
    doubled_group,
    :cotangent_doubling_block_embeddings,
    (primal_embedding, dual_embedding),
  )
  set_attribute!(doubled_group, :symplectic_form, alternating_form(omega))

  if source_type !== nothing
    set_attribute!(doubled_group, :cotangent_doubling_source_type, source_type)
  end
  if source_model !== nothing
    set_attribute!(doubled_group, :cotangent_doubling_source_model, source_model)
  end

  source_is_known_reflection_group =
    source_type !== nothing ||
    (has_attribute(G, :is_complex_reflection_group) &&
     get_attribute(G, :is_complex_reflection_group))
  if source_is_known_reflection_group
    set_attribute!(doubled_group, :is_symplectic_reflection_group, true)
  end

  return doubled_group
end

"""
    cotangent_doubling_source(G::MatGroup)

Return the matrix group whose cotangent representation produced `G`, or
`nothing` if `G` is not a marked symplectic doubling.
"""
function cotangent_doubling_source(G::MatGroup)
  if has_attribute(G, :cotangent_doubling_source)
    return get_attribute(G, :cotangent_doubling_source)
  end
  return nothing
end

@doc raw"""
    cotangent_doubling_block_embeddings(G::MatGroup)

Return the row-space inclusions of ``\mathfrak h`` and ``\mathfrak h^*`` into
the marked decomposition ``\mathfrak h \oplus \mathfrak h^*`` of `G`, or
`nothing` if no such decomposition is supplied.
"""
function cotangent_doubling_block_embeddings(G::MatGroup)
  if has_attribute(G, :cotangent_doubling_block_embeddings)
    return get_attribute(G, :cotangent_doubling_block_embeddings)
  end
  return nothing
end

"""
    symplectic_form(G::MatGroup)

Return the alternating form supplied with the symplectic matrix group `G`, or
`nothing` if no form is supplied.
"""
function symplectic_form(G::MatGroup)
  if has_attribute(G, :symplectic_form)
    return get_attribute(G, :symplectic_form)
  end
  return nothing
end

"""
    cotangent_doubling_source_type(G::MatGroup)

Return the complex reflection group type assigned to the source of the marked
symplectic doubling `G`, or `nothing` if no source type is supplied.
"""
function cotangent_doubling_source_type(G::MatGroup)
  if has_attribute(G, :cotangent_doubling_source_type)
    return get_attribute(G, :cotangent_doubling_source_type)
  end
  source = cotangent_doubling_source(G)
  return source === nothing ? nothing : complex_reflection_group_type(source)
end

"""
    cotangent_doubling_source_model(G::MatGroup)

Return the model assigned to the source of the marked symplectic doubling `G`,
or `nothing` if no source model is supplied.
"""
function cotangent_doubling_source_model(G::MatGroup)
  if has_attribute(G, :cotangent_doubling_source_model)
    return get_attribute(G, :cotangent_doubling_source_model)
  end
  source = cotangent_doubling_source(G)
  return source === nothing ? nothing : complex_reflection_group_model(source)
end

"""
    is_symplectic_reflection_group(G::MatGroup)

Return whether `G` is known to be a symplectic reflection group.

Recognition of an unmarked matrix group is not implemented.
"""
function is_symplectic_reflection_group(G::MatGroup)
  if has_attribute(G, :is_symplectic_reflection_group)
    return get_attribute(G, :is_symplectic_reflection_group)
  end
  error("recognition of an unmarked symplectic reflection group is not implemented")
end

using Documenter, DocumenterCitations
using ReflectionGroups, Oscar

DocMeta.setdocmeta!(ReflectionGroups, :DocTestSetup,
                    :(using ReflectionGroups, Oscar); recursive=true)

# The start page of the manual is the README of the repository.
write(joinpath(@__DIR__, "src", "index.md"),
      """
      ```@meta
      EditURL = "../../README.md"
      ```

      """ * read(joinpath(@__DIR__, "..", "README.md"), String))

bib = CitationBibliography(joinpath(@__DIR__, "src", "references.bib"); style=:alpha)

makedocs(;
  sitename="ReflectionGroups.jl",
  modules=[ReflectionGroups],
  format=Documenter.HTML(; prettyurls=get(ENV, "CI", "false") == "true", edit_link="master"),
  plugins=[bib],
  repo=Remotes.GitHub("ulthiel", "ReflectionGroups.jl"),
  checkdocs=:none,
  warnonly=[:missing_docs, :cross_references],
  pages=[
    "Introduction" => "index.md",
    "Models and sources" => "models.md",
    "Complex reflection groups" => "complex_reflection_groups.md",
    "Quaternionic reflection groups" => "quaternionic_reflection_groups.md",
    "Cotangent doubling" => "cotangent_doubling.md",
    "References" => "references.md",
  ],
)

deploydocs(;
  repo="github.com/ulthiel/ReflectionGroups.jl.git",
  devbranch="master",
  push_preview=false,
)

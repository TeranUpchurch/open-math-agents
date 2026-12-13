import Mathlib

/-!
# Graph product of multifuncoids

Source: https://www.openproblemgarden.org/op/graph_product_of_multifuncoids
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* The Open Problem Garden conjecture (Porton, 2012) says, in the language
  of Algebraic General Topology: let $\\mathcal{F}$ be a family of
  multifuncoids such that each $\\mathcal{F}_i$ is of the form
  $\\lambda j \\in N(i) : \\mathfrak{F}(U_j)$, where $N(i)$ is an index set
  for every $i$ and $U_j$ is a set for every $j$; let every
  $\\mathcal{F}_i = E^* f_i$ for some multifuncoid $f_i$ of the form
  $\\lambda j \\in N(i) : \\mathfrak{P}(U_j)$, regarding the filtrator
  $(\\prod_{j \\in N(i)} \\mathfrak{F}(U_j); \\prod_{j \\in N(i)}
  \\mathfrak{P}(U_j))$; let $H$ be a graph-composition of $\\mathcal{F}$
  (regarding some partition $G$ and external set $Z$). Then there exists a
  multifuncoid $h$ of the form $\\lambda j \\in Z : \\mathfrak{P}(U_j)$ such
  that $H = E^* h$ regarding the filtrator
  $(\\prod_{j \\in Z} \\mathfrak{F}(U_j); \\prod_{j \\in Z}
  \\mathfrak{P}(U_j))$. Here $\\mathfrak{P}(U)$ is the powerset filtrator
  (subsets of $U$) and $\\mathfrak{F}(U)$ the Frechet filter filtrator
  (filters on $U$).
* Encoding: Mathlib has filters and sets, but no multifuncoids,
  filtrators, $E^*$ extensions or graph compositions (these are Porton's
  Algebraic General Topology, not in Mathlib). A multifuncoid on the sets
  $U_j$ is therefore recorded here as a downward-closed relation on
  families of subsets (the set-level shadow of a multifuncoid), its $E^*$
  extension to filters by quantification over all filter sets, and a
  graph composition as a multifuncoid together with restriction maps to
  the blocks and the defining equation that it holds exactly when every
  block multifuncoid holds of the restrictions. These are schema
  recordings of the AGT notions, with the full AGT definitions (filtrators
  as lattice pairs with generating families, multifuncoids as relations
  between filtrators preserving the relevant infima) not formalized; that
  is the concrete limitation of this statement, recorded here rather than
  hidden. The index sets $N(i)$ are recorded as subsets of a global index
  type, and the graph composition by its partition and external set as in
  the source.
-/

namespace OMA.S_opg_graph_product_of_multifuncoids

/-- A set-level multifuncoid on the sets $U_j$: a downward-closed relation
on families of subsets. -/
structure MultifuncoidData (ι : Type*) (U : ι → Type*) where
  rel : (∀ i, Set (U i)) → Prop
  down : ∀ {A B : ∀ i, Set (U i)}, (∀ i, B i ⊆ A i) → rel A → rel B

/-- The $E^*$ extension of a set-level multifuncoid to filters: it holds of
a family of filters when it holds of every choice of member sets. -/
def EStar {ι : Type*} {U : ι → Type*} (f : MultifuncoidData ι U)
    (Fs : ∀ i, Filter (U i)) : Prop :=
  ∀ A : ∀ i, Set (U i), (∀ i, A i ∈ Fs i) → f.rel A

/-- A filter-level multifuncoid that is the $E^*$ extension of a set-level
multifuncoid. -/
def IsEStar {ι : Type*} {U : ι → Type*}
    (F : (∀ i, Filter (U i)) → Prop) : Prop :=
  ∃ f : MultifuncoidData ι U, ∀ Fs, F Fs ↔ EStar f Fs

/-- Graph-composition data: a family of multifuncoids over index sets
$N(i)$, block restriction maps, and the composed multifuncoid over an
external set $Z$, defined by holding on every block. -/
structure GraphCompData (ι J Z : Type*) (U : J → Type*)
    (N : ι → Set J) (hZ : Z → J) where
  F : ∀ i, (∀ j : N i, Filter (U j.1)) → Prop
  F_isEStar : ∀ i, IsEStar (F i)
  H : MultifuncoidData Z (fun z => U (hZ z))
  restrict : ∀ i, (∀ z, Set (U (hZ z))) → ∀ j : N i, Set (U j.1)
  graphcomp : ∀ A : ∀ z, Set (U (hZ z)),
    H.rel A ↔ ∀ i, ∃ f : MultifuncoidData (N i) (fun j : N i => U j.1),
      EStar f (fun j => Filter.principal (restrict i A j)) ∧
      (∀ Fs, F i Fs ↔ EStar f Fs)

/-- Equality of the $E^*$ extensions of two set-level multifuncoids, on
filter families. -/
def EqEStar {ι : Type*} {U : ι → Type*} (H : MultifuncoidData ι U)
    (h : MultifuncoidData ι U) : Prop :=
  ∀ Fs, EStar H Fs ↔ EStar h Fs

theorem main : ∀ (ι J Z : Type*) (U : J → Type*) (N : ι → Set J)
    (hZ : Z → J) (D : GraphCompData ι J Z U N hZ),
    ∃ h : MultifuncoidData Z (fun z => U (hZ z)), EqEStar D.H h := by
  sorry

end OMA.S_opg_graph_product_of_multifuncoids

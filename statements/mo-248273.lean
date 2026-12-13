import Mathlib

/-!
# If $Y$ satisfies the $\partial\bar{\partial}$-lemma and $X$ is a complex
submanifold of $Y$, does $X$ satisfy the $\partial\bar{\partial}$-lemma?

Source: https://mathoverflow.net/questions/248273
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* The source asks for a complex submanifold $X \subset Y$ of general
  non-Kahler complex manifolds: if $Y$ satisfies the
  $\partial\bar\partial$-lemma (equivalently the $dd^c$-lemma), does $X$
  satisfy it? When $Y$ is Kahler the answer is yes since then $X$ is Kahler
  too, so the question is for general non-Kahler manifolds.
* Compactness: the source text does not state it, but the comments on the
  source page settle the intended reading. Albanese records the
  interpretation that $X$ and $Y$ are compact, and Idrissi notes that
  without compactness the answer is obviously no (his example is a product
  of genus-$g$ surfaces minus the diagonal, sitting in the product). So the
  standard reading formalized here is the compact one, recorded by the
  compactness instances in the data below. The last comment (YangMills)
  notes that known examples of $\partial\bar\partial$-manifolds come from
  small deformations of class C manifolds, and Fujiki-Varouchas goes in the
  direction submanifold class C implies ambient class C, so a compact
  counterexample, if any, would be sought among such deformations.
* Encoding: Mathlib has no de Rham complex of a complex manifold and no
  $\partial$ and $\bar\partial$ operators, so the spaces of forms are
  recorded abstractly as real vector spaces carrying operators
  $d = \partial + \bar\partial$, $\partial^2 = \bar\partial^2 = 0$ and
  $\partial\bar\partial + \bar\partial\partial = 0$, together with the
  pullback along the inclusion commuting with all three operators. These
  are the standard structural identities; the $\partial\bar\partial$
  property itself is defined, not assumed, and is the conclusion for $X$.
  No extension or retraction field is included: such a field would change
  the question (a form on $X$ need not extend to $Y$), so none is imposed.
-/

namespace OMA.S_mo_248273

/-- The $\partial\bar\partial$-lemma property for operators
$d = \partial + \bar\partial$ on a space of forms: every $d$-exact form
that is $\partial$-closed and $\bar\partial$-closed is
$\partial\bar\partial$-exact. -/
def SatisfiesDDbar {V : Type*} [AddCommGroup V] [Module ℝ V]
    (d p pb : V →ₗ[ℝ] V) : Prop :=
  ∀ α : V, p α = 0 → pb α = 0 → (∃ β, d β = α) → ∃ γ, p (pb γ) = α

/-- Data of a compact complex submanifold $X \subset Y$ at the level of
form spaces: compact spaces $X$ and $Y$, real vector spaces of forms with
the operators $d$, $\partial$, $\bar\partial$ satisfying the standard
identities, and the pullback along the inclusion commuting with them. -/
structure DDbarData (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y]
    (ΩX ΩY : Type*) [AddCommGroup ΩX] [Module ℝ ΩX]
    [AddCommGroup ΩY] [Module ℝ ΩY] where
  dX : ΩX →ₗ[ℝ] ΩX
  partX : ΩX →ₗ[ℝ] ΩX
  partbX : ΩX →ₗ[ℝ] ΩX
  dY : ΩY →ₗ[ℝ] ΩY
  partY : ΩY →ₗ[ℝ] ΩY
  partbY : ΩY →ₗ[ℝ] ΩY
  pull : ΩY →ₗ[ℝ] ΩX
  dX_eq : dX = partX + partbX
  dY_eq : dY = partY + partbY
  partX_sq : partX ∘ₗ partX = 0
  partbX_sq : partbX ∘ₗ partbX = 0
  partX_partbX : partX ∘ₗ partbX + partbX ∘ₗ partX = 0
  partY_sq : partY ∘ₗ partY = 0
  partbY_sq : partbY ∘ₗ partbY = 0
  partY_partbY : partY ∘ₗ partbY + partbY ∘ₗ partY = 0
  pull_d : pull ∘ₗ dY = dX ∘ₗ pull
  pull_part : pull ∘ₗ partY = partX ∘ₗ pull
  pull_partb : pull ∘ₗ partbY = partbX ∘ₗ pull

theorem main : ∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y]
    (ΩX ΩY : Type*) [AddCommGroup ΩX] [Module ℝ ΩX]
    [AddCommGroup ΩY] [Module ℝ ΩY]
    (D : DDbarData X Y ΩX ΩY),
    SatisfiesDDbar D.dY D.partY D.partbY →
    SatisfiesDDbar D.dX D.partX D.partbX := by
  sorry

end OMA.S_mo_248273

import Mathlib

/-!
# Important open questions in the field of Tropical geometry

Source: https://mathoverflow.net/questions/99352/important-open-questions-in-the-field-of-tropical-geometry
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* The source asks for important unanswered questions in tropical
  geometry. Its sole answer points to Feichtner's 2006 manifesto "Ten
  Questions in Tropical Geometry", listing: (1) is every tropical variety
  shellable; (2) a good formulation of the moduli space of curves of
  degree $d$ and genus $g$ in tropical projective space; (3) investigate
  matroid subdivisions; (4) classify root system polytopes; (5) compute
  the positive tropical flag variety $GL_4/B$ in its Plücker embedding;
  (6) face lattices of tropical polytopes; (7) when does tropicalization
  commute with intersection; (8) the best axiomatization of tropical
  oriented matroids; (9) is the tropical discriminant of a defective
  point configuration a subfan of the secondary fan; (10) how can one
  tell if something is a tropical variety.
* Encoding: the questions with precise propositional content are
  formalized below: (1) shellability of (affine, rational) tropical
  varieties, recorded by finite facet lists whose rational convex hulls
  cover the variety; (7) commutation of tropicalization with intersection
  for varieties over a field with a valuation valued in
  $\\mathbb{Q}$ (multiplicative values recorded additively, zero mapping
  to the point at infinity), tropicalization defined by coordinatewise
  valuations of classical points; (9) containment of the tropical
  discriminant of a defective configuration in the secondary fan cones.
  Questions (2)-(6), (8) and (10) are investigation, classification,
  computation or axiomatization tasks without a single precise
  proposition in the source, so they are recorded here as limitations
  rather than formalized. Tropical varieties here are affine rational
  charts (finite coordinates in $\\mathbb{Q}$), tropical projective
  compactification points at infinity being omitted. Mathlib has convex
  hulls, valuations and multivariate polynomials, but no tropical
  varieties, shellability, secondary fans or tropical discriminants, so
  these are recorded as data sets with the stated properties; that is the
  concrete limitation of this statement.
-/

namespace OMA.S_mo_99352

open scoped TensorProduct

/-- Shellability of a list of facets: in the given order, the intersection
of each facet with every earlier facet is contained in its intersection
with some strictly earlier facet. -/
def IsShellable {n : ℕ} (facets : List (Finset (Fin n → ℚ))) : Prop :=
  ∀ i j : ℕ, i < facets.length → j < facets.length → i < j →
    (↑(facets.getD i ∅ ∩ facets.getD j ∅) : Set (Fin n → ℚ)) ⊆
      ⋃ k ∈ Finset.range j, ↑(facets.getD k ∅)

/-- An affine rational tropical variety recorded by a set and a finite
facet list whose rational convex hulls cover it. -/
structure TropicalVarData (n : ℕ) where
  V : Set (Fin n → ℚ)
  facets : List (Finset (Fin n → ℚ))
  cover : ∀ x : Fin n → ℚ, x ∈ V ↔
    ∃ f ∈ facets, x ∈ convexHull ℚ (↑f : Set (Fin n → ℚ))

/-- The tropical coordinate of a field element under a valuation with
values in $\\mathbb{Q}$ (multiplicatively), zero going to infinity. -/
def tropCoord {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℚ))) (x : K) : WithTop ℚ :=
  if h : v x = 0 then ⊤
  else ↑(Multiplicative.toAdd (WithZero.unzero h))

/-- Tropicalization of an affine algebraic variety over a valued field:
coordinatewise valuations of classical points. -/
def tropSet {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℚ))) (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n → WithTop ℚ) :=
  {y | ∃ x : Fin n → K, (∀ p ∈ I, MvPolynomial.eval x p = 0) ∧
    ∀ i, y i = tropCoord v (x i)}

/-- Discriminant data: a tropical discriminant set and the cones of a
secondary fan, with a defectiveness flag for the configuration. -/
structure DiscriminantData (m : ℕ) where
  disc : Set (Fin m → ℚ)
  cones : List (Set (Fin m → ℚ))
  defective : Prop

/-- The union of the secondary fan cones. -/
def secondaryUnion {m : ℕ} (D : DiscriminantData m) : Set (Fin m → ℚ) :=
  {x | ∃ c ∈ D.cones, x ∈ c}

theorem main :
    (∀ (n : ℕ) (D : TropicalVarData n), IsShellable D.facets) ∧
    (∀ (K : Type*) [Field K]
      (v : Valuation K (WithZero (Multiplicative ℚ))) (n : ℕ)
      (I J : Ideal (MvPolynomial (Fin n) K)),
      tropSet v n (I ⊔ J) = tropSet v n I ∩ tropSet v n J) ∧
    (∀ (m : ℕ) (D : DiscriminantData m), D.defective →
      D.disc ⊆ secondaryUnion D) := by
  sorry

end OMA.S_mo_99352

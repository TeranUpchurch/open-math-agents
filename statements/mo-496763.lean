import Mathlib

/-!
# Günther's trick

Source: https://mathoverflow.net/questions/496763
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* The source asks for examples of PDE systems solvable by Günther's trick
  (Matthias Günther's proof of Nash's isometric embedding theorem) beyond
  Nash's equation, and for where the trick can or cannot be applied.
  References given are Yang on Günther's proof, Günther's original paper,
  Howard's notes, Tao's notes on the Nash embedding theorem, Han-Hong on
  isometric embeddings, and Taylor's PDE treatise. The single answer
  proposes the paradifferential normal-form method for quasilinear
  dispersive equations (Alazard-Delort on water waves), describing
  Günther's trick as a quadratic normal form removing derivative loss;
  the comments dispute the identification, noting Günther's method uses
  $C^{k,\\alpha}$ spaces (Banach algebras) where Sobolev spaces generally
  are not, and that the gist is renormalizing by a nonlinear change of
  unknown exploiting structure of the bad quadratic terms.
* Encoding: the trick is recorded abstractly as divergence-form quadratic
  structure on a Banach algebra with derivations: a complete normed ring
  (the $C^{k,\\alpha}$-type algebra) with derivations satisfying Leibniz
  and commutation, and a bilinear quadratic term whose diagonal is a sum
  of derivations of quadratically estimated terms (no derivative loss in
  the estimates). The assertion formalized is the applicability criterion
  asked for: for such divergence-form quadratic data there is a bijective
  continuous renormalizing change of unknown making the quadratic term
  quadratically bounded without loss. Mathlib has normed rings, Banach
  spaces and derivations, but no $C^{k,\\alpha}$ function algebras, no
  Nash embedding or isometric-embedding perturbation theory, and no
  paradifferential calculus, so the PDE existence statement is recorded
  at this abstract level; concrete further examples (water waves and
  others) are discussed in the header sources above and are not
  formalized here. This is the concrete limitation of this statement.
-/

namespace OMA.S_mo_496763

/-- Quadratic divergence-form data of Günther type: a complete normed ring
with derivations, a bilinear quadratic term, and a divergence-form
decomposition of its diagonal with quadratic bounds. -/
structure GuntherData (n : ℕ) where
  E : Type*
  [instNormedRing : NormedRing E]
  [instNormedSpace : NormedSpace ℝ E]
  [instComplete : CompleteSpace E]
  deriv : Fin n → (E →ₗ[ℝ] E)
  deriv_leibniz : ∀ (i : Fin n) (x y : E),
    deriv i (x * y) = deriv i x * y + x * deriv i y
  deriv_comm : ∀ (i j : Fin n) (x : E),
    deriv i (deriv j x) = deriv j (deriv i x)
  B : E → E → E
  B_add_left : ∀ (x y z : E), B (x + y) z = B x z + B y z
  B_add_right : ∀ (x y z : E), B x (y + z) = B x y + B x z
  B_smul_left : ∀ (c : ℝ) (x y : E), B (c • x) y = c • B x y
  B_smul_right : ∀ (c : ℝ) (x y : E), B x (c • y) = c • B x y
  divForm : ∃ (R : Fin n → E → E → E) (C : ℝ),
    (∀ i x y z, R i (x + y) z = R i x z + R i y z) ∧
    (∀ i x y z, R i x (y + z) = R i x y + R i x z) ∧
    (∀ x, B x x = ∑ i, deriv i (R i x x)) ∧
    (∀ i x, ‖R i x x‖ ≤ C * ‖x‖ ^ 2)

/-- The normed ring instance of the data, for instance synthesis. -/
instance instGuntherNormedRing (n : ℕ) (D : GuntherData n) : NormedRing D.E :=
  D.instNormedRing

/-- The normed space instance of the data, for instance synthesis. -/
instance instGuntherNormedSpace (n : ℕ) (D : GuntherData n) :
    NormedSpace ℝ D.E :=
  D.instNormedSpace

/-- The completeness instance of the data, for instance synthesis. -/
instance instGuntherComplete (n : ℕ) (D : GuntherData n) : CompleteSpace D.E :=
  D.instComplete

theorem main : ∀ (n : ℕ) (D : GuntherData n),
    ∃ (Φ : D.E → D.E), Continuous Φ ∧ Function.Bijective Φ ∧
      ∃ C : ℝ, ∀ u : D.E, ‖D.B (Φ u) (Φ u)‖ ≤ C * ‖u‖ ^ 2 := by
  sorry

end OMA.S_mo_496763

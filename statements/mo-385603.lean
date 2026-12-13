import Mathlib

/-!
# Spectral sequences as deformation theory

Source: https://mathoverflow.net/questions/385603
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* The source views a filtration $\\cdots \\to F_n \\to F_{n+1} \\to \\cdots$
  geometrically: $F = \\bigoplus_n F_n$ is a module over the polynomial ring
  (over the sphere spectrum in the source; over a commutative ring in this
  algebraic encoding), where $t$ shifts along the filtration, hence a
  quasicoherent sheaf over the affine line; the grading is the
  $\\mathbb{G}_m$-equivariant structure; the fibre over $t = 0$ is the
  associated graded (the $E_1$ page), the restrictions to the infinitesimal
  neighbourhoods $t^r = 0$ are the later pages, and inverting or evaluating
  away from $0$ recovers the filtered object itself, e.g. the fibre at
  $t = 1$ is $\\varinjlim F_n$. Comments on the source page supply the
  algebraic form: Balderrama's $t$-Bockstein spectral sequence deforms the
  filtration spectral sequence after inverting $t$, and Lawson's extended
  Rees algebra $R[It, t^{-1}]$ with $t = 0$ giving the associated graded and
  $t$ inverted recovering $R[t^{\\pm 1}]$ (deformation to the normal cone).
* The questions asked are: (1) is this perspective developed anywhere in
  more detail; (2) what can be said about convergence of the spectral
  sequence from this perspective, in particular relating information over
  an infinitesimal neighbourhood such as $\\mathrm{Spec}\\,k[[t]]$ to the
  nearby point $t = 1$ (flatness is suggested); (3) for other groups $G$
  and $G$-spaces $X$, are there similar algebraic interpretations of
  $G$-equivariant sheaves and their spectral sequences.
* Encoding: the precise algebraic assertions behind (1) and (2) are
  formalized as the existence of a Rees deformation module for every
  exhaustive filtration: a module over $k[t]$ whose underlying module is
  the direct sum of the filtration pieces, whose fibre at $t = 0$ is the
  associated graded, and whose fibre at $t = 1$ is the original module.
  Question (3) poses no precise assertion (the source itself says the
  generalized filtrations are not clear), so it is recorded here as
  a limitation rather than formalized. Mathlib has no spectral sequences
  of filtered complexes and no $E_r$-page convergence API, so the pages
  and differentials themselves are not formalized; the base ring replaces
  the sphere spectrum, the algebraic core of the picture. This is the
  concrete blocker for the $E_\\infty$ convergence statement.
-/

namespace OMA.S_mo_385603

universe uR uM

/-- An exhaustive filtration of a module by submodules indexed by the
integers, with successive inclusions. -/
structure FiltrationData (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] where
  F : ℤ → Submodule R M
  mono : ∀ n : ℤ, F n ≤ F (n + 1)
  exhaustive : ∀ x : M, ∃ n : ℤ, x ∈ F n

/-- The associated graded piece $F_{n+1}/F_n$ of a filtration. -/
abbrev grPiece {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (Fil : FiltrationData R M) (n : ℤ) : Type _ :=
  (Fil.F (n + 1)) ⧸ (Fil.F n).comap (Fil.F (n + 1)).subtype

/-- Rees deformation data for a filtration: a module over the polynomial
ring whose underlying module is the direct sum of the filtration pieces,
with fibre at $t = 0$ the associated graded and fibre at $t = 1$ the
original module. -/
structure ReesData (R : Type uR) [CommRing R] (M : Type uM) [AddCommGroup M]
    [Module R M] (Fil : FiltrationData R M) where
  RM : Type uM
  [addRM : AddCommGroup RM]
  [modRM : Module (Polynomial R) RM]
  [modRMR : Module R RM]
  [towerRM : IsScalarTower R (Polynomial R) RM]
  [smulCommRM : SMulCommClass (Polynomial R) R RM]
  underIso : Nonempty (RM ≃ₗ[R] DirectSum ℤ (fun n => Fil.F n))
  fiber0Iso : Nonempty
    ((RM ⧸ LinearMap.range
      (Algebra.lsmul R R RM (Polynomial.X : Polynomial R))) ≃ₗ[R]
      DirectSum ℤ (fun n => grPiece Fil n))
  fiber1Iso : Nonempty
    ((RM ⧸ LinearMap.range
      (Algebra.lsmul R R RM ((Polynomial.X : Polynomial R) - 1))) ≃ₗ[R] M)

theorem main : ∀ (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (Fil : FiltrationData R M), Nonempty (ReesData R M Fil) := by
  sorry

end OMA.S_mo_385603

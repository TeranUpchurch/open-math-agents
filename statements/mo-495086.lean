import Mathlib

/-!
# Substitutes for Hecke operators for noncongruence subgroups and
nonarithmetic Fuchsian groups

Source: https://mathoverflow.net/questions/495086
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* Serre and Berger proved that for noncongruence subgroups of
  $\mathrm{SL}(2,\mathbb{Z})$, Hecke operators defined by double cosets act
  trivially on genuine noncongruence forms; the Atkin-Swinnerton-Dyer
  recursions serve as a substitute only in the sense of three-term
  congruences modulo $p$ for $p$ not dividing the level. The source asks
  whether interesting Hecke-like operators can be found as correspondences
  on systems of noncongruence modular curves and/or as endomorphisms of
  their Jacobians, for example by mimicking the Hecke correspondence
  $T_p$ on $X_0(N)$ (degree $p$ subgroups of the $N$-torsion) using a
  modular interpretation of noncongruence curves as moduli of elliptic
  curves with nonabelian $G$-structures (Chen), giving nontrivial actions
  on spaces of weight-$k$ cusp forms. The comments add the case of
  nonarithmetic Fuchsian groups with modular embeddings, where Hecke
  correspondences in the classical sense are tied to a nondiscrete
  commensurator, which forces arithmeticity.
* Converted to the precise existence assertion asked about, the statement
  is: there exist a finite-index noncongruence subgroup
  $\Gamma \le \mathrm{SL}(2,\mathbb{Z})$, a correspondence span of curves
  over its modular curve (finite surjective maps, as for a Hecke
  correspondence), and the induced pull-push operator on functions on the
  curve, preserving the cusp forms (identified with Mathlib cusp forms of
  weight $2$ for $\Gamma$, via the coercion of subgroups of
  $\mathrm{SL}(2,\mathbb{Z})$ to subgroups of $\mathrm{GL}(2,\mathbb{R})$
  and the `CuspForm` API), and acting nontrivially on some cusp form
  (neither $0$ nor the identity on that form).
* Limitations, recorded honestly: Mathlib has modular and cusp forms, but
  no modular curves as schemes, no Jacobians of modular curves, no Chen
  moduli interpretation, and no Hecke correspondences; the curve and its
  correspondence are therefore recorded as topological spaces with finite
  surjective maps, finiteness being the correspondence property used in the
  pull-push definition. Weight $2$ is fixed as a concrete instance of the
  weight-$k$ spaces in the source. No operator, correspondence or form is
  assumed nontrivial in the data: nontriviality is the conclusion.
-/

namespace OMA.S_mo_495086

/-- An element of $\mathrm{SL}(2,\mathbb{Z})$ is congruent to $1$ modulo
$N$ when every entry is. -/
def CongruentOne (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (N : ℕ) : Prop :=
  ∀ i j, γ.1 i j ≡ (if i = j then (1 : ℤ) else 0) [ZMOD (N : ℤ)]

/-- A subgroup of $\mathrm{SL}(2,\mathbb{Z})$ is a noncongruence subgroup
when it contains no principal congruence subgroup: for every $N > 0$ some
element of the subgroup is not congruent to $1$ modulo $N$. -/
def Noncongruence (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ γ ∈ Γ, ¬ CongruentOne γ N

/-- The pull-push operator on functions induced by a correspondence span
$C \to Q$ with finite fibres over the second map: pull back along the
first map and sum over the fibre of the second. -/
noncomputable def corrOp {Q C : Type*} (π₁ π₂ : C → Q)
    (hfin : ∀ q : Q, (π₂ ⁻¹' {q}).Finite) (f : Q → ℂ) : Q → ℂ :=
  fun q => ∑ x ∈ (hfin q).toFinset, f (π₁ x)

/-- Data of a Hecke substitute at a noncongruence subgroup: the subgroup
(finite index, noncongruence), its modular curve as a topological space,
a correspondence span with finite surjective legs preserving the cusp
forms (a submodule of functions on the curve identified with the weight
$2$ cusp forms for the subgroup). -/
structure HeckeSubstituteData where
  Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)
  finiteIndex : Γ.FiniteIndex
  noncong : Noncongruence Γ
  Q : Type
  [topQ : TopologicalSpace Q]
  C : Type
  [topC : TopologicalSpace C]
  pi1 : C → Q
  pi2 : C → Q
  pi1_surj : Function.Surjective pi1
  pi2_surj : Function.Surjective pi2
  pi1_finite : ∀ q : Q, (pi1 ⁻¹' {q}).Finite
  pi2_finite : ∀ q : Q, (pi2 ⁻¹' {q}).Finite
  cuspSub : Submodule ℂ (Q → ℂ)
  cuspEquiv : cuspSub ≃ₗ[ℂ] CuspForm Γ 2
  corr_preserves : ∀ f ∈ cuspSub, corrOp pi1 pi2 pi2_finite f ∈ cuspSub

theorem main : ∃ D : HeckeSubstituteData,
    ∃ f ∈ D.cuspSub,
      corrOp D.pi1 D.pi2 D.pi2_finite f ≠ 0 ∧
      corrOp D.pi1 D.pi2 D.pi2_finite f ≠ f := by
  sorry

end OMA.S_mo_495086

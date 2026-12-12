import Mathlib

/-!
# Goncharov conjecture on the cohomology of certain motivic complexes.

Source: https://en.wikipedia.org/wiki/Goncharov_conjecture
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* Goncharov's conjecture (extending Zagier's) says: for a field $F$, the
  complex $\\Gamma(F,n)$ placed in degrees $[1,n]$,
  $\\mathcal{B}_n(F) \\to \\mathcal{B}_{n-1}(F) \\otimes F^\\times_{\\mathbb{Q}}
  \\to \\cdots \\to \\bigwedge^n F^\\times_{\\mathbb{Q}}$, with
  $\\mathcal{B}_k(F)$ Bloch groups and $F^\\times_{\\mathbb{Q}} =
  \\mathbb{Q} \\otimes F^\\times$, has $i$-th cohomology isomorphic to the
  motivic cohomology group $H^i_{\\mathrm{mot}}(F, \\mathbb{Q}(n))$ for
  every $i$.
* Encoding limitations, recorded honestly: Mathlib has no Bloch groups,
  no motivic cohomology, no Milnor or algebraic K-theory of fields beyond
  low degrees, and (in this version) no exterior-power quotient
  construction. The Bloch groups are therefore recorded abstractly as a
  family of rational vector spaces `B` (including the degree-one
  convention, where the last term is the exterior power), the exterior
  power $\\bigwedge^n$ of $F^\\times_{\\mathbb{Q}}$ is recorded dually by
  alternating multilinear forms (`altPow` below), and motivic cohomology
  is recorded as a family `Hmot` constrained by the standard properties
  that anchor the intended reading: vanishing outside degrees $[1,n]$ in
  the shown range and $H^1_{\\mathrm{mot}}(F, \\mathbb{Q}(1))$ isomorphic
  to $F^\\times_{\\mathbb{Q}}$. The complex terms are
  $B_k(F) \\otimes \\bigwedge^{n-k} F^\\times_{\\mathbb{Q}}$ in degree $k$.
  The assertion is the conjectured isomorphism of every cohomology group
  of this complex with the corresponding motivic group. These recordings
  are schemas for the standard objects, not definitions of them in
  Mathlib; that is the concrete limitation of this statement.
-/

namespace OMA.S_wp_goncharov_conjecture_on_the_cohomology_of_certain_motivic_complexes

open scoped TensorProduct

universe uF

/-- $F^\\times_{\\mathbb{Q}} = \\mathbb{Q} \\otimes_{\\mathbb{Z}} F^\\times$,
the rationalization of the multiplicative group of a field. -/
abbrev fTensor (F : Type uF) [Field F] : Type uF :=
  ℚ ⊗[ℤ] Additive Fˣ

/-- The exterior power $\\bigwedge^n V$, recorded dually by alternating
multilinear forms. -/
abbrev altPow (V : Type uF) [AddCommGroup V] [Module ℚ V] (n : ℕ) : Type uF :=
  AlternatingMap ℚ V ℚ (Fin n)

/-- The degree $k$ term of the Goncharov complex $\\Gamma(F,n)$:
$B_k(F) \\otimes \\bigwedge^{n-k} F^\\times_{\\mathbb{Q}}$. -/
abbrev gonchTerm (F : Type uF) [Field F] (B : ℕ → Type uF)
    [∀ n, AddCommGroup (B n)] [∀ n, Module ℚ (B n)] (n : ℕ) (k : ℤ) :
    Type uF :=
  B k.toNat ⊗[ℚ] altPow (fTensor F) (n - k.toNat)

/-- Goncharov data over a field: Bloch group spaces, a complex with those
terms and square-zero differentials, and motivic cohomology groups
constrained by the standard anchoring properties. -/
structure GoncharovData (F : Type uF) [Field F] where
  B : ℕ → Type uF
  Hmot : ℕ → ℤ → Type uF
  [instBadd : ∀ n, AddCommGroup (B n)]
  [instBmod : ∀ n, Module ℚ (B n)]
  [instHadd : ∀ n i, AddCommGroup (Hmot n i)]
  [instHmod : ∀ n i, Module ℚ (Hmot n i)]
  d : ∀ (n : ℕ) (k : ℤ), gonchTerm F B n (k + 1) →ₗ[ℚ] gonchTerm F B n k
  d_sq : ∀ (n : ℕ) (k : ℤ) (x : gonchTerm F B n (k + 1 + 1)),
    d n k (d n (k + 1) x) = 0
  hmot_anchor : Nonempty (Hmot 1 1 ≃ₗ[ℚ] fTensor F)
  hmot_vanish_low : ∀ (n : ℕ) (i : ℤ), i < 1 → ∀ x : Hmot n i, x = 0
  hmot_vanish_high : ∀ (n : ℕ) (i : ℤ), (n : ℤ) < i → ∀ x : Hmot n i, x = 0

/-- Bloch group spaces are additive groups, for instance synthesis. -/
instance instGonchBadd {F : Type uF} [Field F] (D : GoncharovData F) (n : ℕ) :
    AddCommGroup (D.B n) :=
  D.instBadd n

/-- Bloch group spaces are rational vector spaces, for instance synthesis. -/
instance instGonchBmod {F : Type uF} [Field F] (D : GoncharovData F) (n : ℕ) :
    Module ℚ (D.B n) :=
  D.instBmod n

/-- Motivic groups are additive groups, for instance synthesis. -/
instance instGonchHadd {F : Type uF} [Field F] (D : GoncharovData F) (n : ℕ)
    (i : ℤ) : AddCommGroup (D.Hmot n i) :=
  D.instHadd n i

/-- Motivic groups are rational vector spaces, for instance synthesis. -/
instance instGonchHmod {F : Type uF} [Field F] (D : GoncharovData F) (n : ℕ)
    (i : ℤ) : Module ℚ (D.Hmot n i) :=
  D.instHmod n i

/-- Cohomology of the Goncharov complex at degree $i$: kernel of the
outgoing differential modulo the image of the incoming differential. -/
abbrev homologyAt {F : Type uF} [Field F] (D : GoncharovData F) (n : ℕ)
    (i : ℤ) : Type _ :=
  (LinearMap.ker (D.d n i)) ⧸
    (LinearMap.range (D.d n (i + 1))).comap (LinearMap.ker (D.d n i)).subtype

theorem main : ∀ (F : Type uF) [Field F] (D : GoncharovData F) (n : ℕ)
    (i : ℤ), Nonempty (homologyAt D n i ≃ₗ[ℚ] D.Hmot n i) := by
  sorry

end OMA.S_wp_goncharov_conjecture_on_the_cohomology_of_certain_motivic_complexes

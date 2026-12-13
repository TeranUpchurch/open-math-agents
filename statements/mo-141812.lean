import Mathlib

/-!
# Existence of a Kac algebra for a given fusion ring in a particular class

Source: https://mathoverflow.net/questions/141812
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* A Kac algebra (a Hopf C*-algebra) of dimension $n$ has finitely many
  irreducible representations; their number $r$ is its rank, the increasing
  sequence $(d_1,\dots,d_r)$ of their dimensions is its type, and the ring
  they generate under direct sum and tensor product is its integral fusion
  ring. Here $d_1 = 1$ and $n = \sum_i d_i^2$.
* The Frobenius-type hypothesis, supposed in the source (it is conjectured
  to always hold), is $d_i \mid n$ for all $i$.
* The four conditions listed in the source for a maximal Kac algebra other
  than $\mathbb{C}\mathbb{Z}_n$ are: $n$ is not of the form $p^a q^b$ or
  $pqr$ with $p,q,r$ prime (read with positive exponents); $d_2 \ge 3$;
  at least three distinct dimensions occur (so $r \ge 3$); and
  $\gcd(d_2,\dots,d_r) = 1$, which the source notes is a consequence of
  the Frobenius-type hypothesis. In the encoding, dimensions are indexed
  in nondecreasing order with $d_0 = 1$, so $d_2 \ge 3$ is encoded as every
  non-unit dimension being at least $3$, and the gcd condition as every
  common divisor of the non-unit dimensions dividing $1$.
* The question asked is: is every integral fusion ring satisfying these
  four conditions (and the Frobenius-type hypothesis) related to a Kac
  algebra, or at least categorifiable? The source reports a computer check
  for dimension $< 210$ and rank $< 9$, and notes even the first
  undetermined example (dimension $210$, rank $7$) is hard to resolve.
* Encoding: a fusion ring is encoded by its structure constants
  $N_{ij}^k \in \mathbb{N}$ with associativity, unit and duality
  (Frobenius reciprocity) axioms, and integral dimensions $d_i$ satisfying
  the dimension homomorphism identity $\sum_k N_{ij}^k d_k = d_i d_j$
  (integrality is that the Frobenius-Perron dimensions are the given
  naturals). Relatedness to a Kac algebra is encoded by a
  `KacRealization`: a finite-dimensional Hopf $*$-algebra over $\mathbb{C}$
  (the Hopf $C^*$-algebra; positivity of the $C^*$-structure is the one
  part not recorded, since Mathlib has no $C^*$-positivity for finite
  dimensional Hopf algebras), simple modules of the prescribed dimensions,
  and tensor-product decompositions via the coproduct action with the
  prescribed multiplicities $N_{ij}^k$. Mathlib has `HopfAlgebra` but no
  fusion categories, no Kac algebras, and no Grothendieck ring of
  representations, so the realization is recorded in this concrete form.
-/

namespace OMA.S_mo_141812

open scoped TensorProduct

/-- An integral fusion ring: structure constants `N`, integral dimensions
`d` (nondecreasing, `d 0 = 1`, positive), a duality involution `star` with
Frobenius reciprocity, and the dimension homomorphism identity. -/
structure FusionRingData (r : ℕ) [NeZero r] where
  N : Fin r → Fin r → Fin r → ℕ
  d : Fin r → ℕ
  dunit : d 0 = 1
  dpos : ∀ i, 0 < d i
  dmono : Monotone d
  dim_mul : ∀ i j, ∑ k, N i j k * d k = d i * d j
  assoc : ∀ i j k l, ∑ m, N i j m * N m k l = ∑ m, N j k m * N i m l
  unit_left : ∀ j k, N 0 j k = if j = k then 1 else 0
  unit_right : ∀ i k, N i 0 k = if i = k then 1 else 0
  star : Fin r → Fin r
  star_invol : ∀ i, star (star i) = i
  star_unit : star 0 = 0
  d_star : ∀ i, d (star i) = d i
  recip : ∀ i j k, N i j k = N i (star k) (star j)

/-- The dimension $n = \sum_i d_i^2$ of the fusion ring. -/
def totalDim {r : ℕ} [NeZero r] (D : FusionRingData r) : ℕ :=
  ∑ i, (D.d i) ^ 2

/-- The Frobenius-type hypothesis: every dimension divides $n$. -/
def FrobeniusType {r : ℕ} [NeZero r] (D : FusionRingData r) : Prop :=
  ∀ i, D.d i ∣ totalDim D

/-- $n$ is not of the form $p^a q^b$ with $p, q$ prime and positive
exponents. -/
def NotPABQ (n : ℕ) : Prop :=
  ¬ ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 0 < a ∧ 0 < b ∧ n = p ^ a * q ^ b

/-- $n$ is not of the form $pqr$ with $p, q, r$ prime. -/
def NotPQR (n : ℕ) : Prop :=
  ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = p * q * r

/-- The gcd condition: every common divisor of the non-unit dimensions
divides $1$, i.e. $\gcd(d_2,\dots,d_r) = 1$. -/
def GcdOne {r : ℕ} [NeZero r] (D : FusionRingData r) : Prop :=
  ∀ m : ℕ, (∀ i, i ≠ 0 → m ∣ D.d i) → m ∣ 1

/-- The four conditions of the source: $n$ not of the form $p^a q^b$ or
$pqr$; every non-unit dimension at least $3$; at least three distinct
dimensions; and $\gcd(d_2,\dots,d_r) = 1$. -/
def FourConditions {r : ℕ} [NeZero r] (D : FusionRingData r) : Prop :=
  NotPABQ (totalDim D) ∧ NotPQR (totalDim D) ∧
  (∀ i, i ≠ 0 → 3 ≤ D.d i) ∧
  3 ≤ (Finset.univ.image D.d).card ∧
  GcdOne D

/-- The coproduct action of a Hopf algebra on a tensor product of two
modules: $a$ acts through $\Delta(a)$ via the two factor actions. -/
noncomputable def coprodAct {A : Type*} [Ring A]
    [HopfAlgebra ℂ A] {W Z : Type*} [AddCommGroup W] [AddCommGroup Z]
    [Module A W] [Module A Z] [Module ℂ W] [Module ℂ Z]
    [IsScalarTower ℂ A W] [IsScalarTower ℂ A Z]
    [SMulCommClass A ℂ W] [SMulCommClass A ℂ Z] (a : A) :
    (W ⊗[ℂ] Z) →ₗ[ℂ] (W ⊗[ℂ] Z) :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ
      (fun x y => TensorProduct.map (Algebra.lsmul ℂ ℂ W x) (Algebra.lsmul ℂ ℂ Z y))
      (fun x₁ x₂ y => by rw [map_add, TensorProduct.map_add_left])
      (fun c x y => by rw [map_smul, TensorProduct.map_smul_left])
      (fun x y₁ y₂ => by rw [map_add, TensorProduct.map_add_right])
      (fun c x y => by rw [map_smul, TensorProduct.map_smul_right]))
    (Bialgebra.comulAlgHom ℂ A a)

/-- A realization of a fusion ring by a Kac algebra: a finite-dimensional
Hopf $*$-algebra over $\mathbb{C}$ whose simple modules have the prescribed
dimensions and whose coproduct tensor products decompose with the
prescribed multiplicities. -/
structure KacRealization {r : ℕ} [NeZero r] (D : FusionRingData r) where
  A : Type
  [ringA : Ring A]
  [hopfA : HopfAlgebra ℂ A]
  [starA : StarRing A]
  [finiteA : Module.Finite ℂ A]
  star_antipode : ∀ a : A,
    Star.star (HopfAlgebra.antipode ℂ a) = HopfAlgebra.antipode ℂ (Star.star a)
  V : Fin r → Type
  [addV : ∀ i, AddCommGroup (V i)]
  [modVA : ∀ i, Module A (V i)]
  [modVC : ∀ i, Module ℂ (V i)]
  [towerV : ∀ i, IsScalarTower ℂ A (V i)]
  [smulCommV : ∀ i, SMulCommClass A ℂ (V i)]
  [simpleV : ∀ i, IsSimpleModule A (V i)]
  finrankV : ∀ i, Module.finrank ℂ (V i) = D.d i
  tensorEquiv : ∀ i j, (V i ⊗[ℂ] V j) ≃ₗ[ℂ] (∀ k : Fin r, Fin (D.N i j k) → V k)
  tensorEquiv_compat : ∀ (i j : Fin r) (a : A) (x : V i ⊗[ℂ] V j),
    tensorEquiv i j (coprodAct a x) = a • tensorEquiv i j x

theorem main : ∀ (r : ℕ) [NeZero r] (D : FusionRingData r),
    FrobeniusType D → FourConditions D → Nonempty (KacRealization D) := by
  sorry

end OMA.S_mo_141812

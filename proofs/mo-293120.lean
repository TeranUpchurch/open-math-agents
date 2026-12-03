import OMAStatements.S_mo_293120

-- Problem: Recovering the Zariski topology from the Zariski topology over an extension
-- Upstream: formal-conjectures statements/mo-293120.lean:0 (declaration OMA.S_mo_293120.main)
-- Credit: @TeranUpchurch

namespace OMA_mo_293120

open TensorProduct
open scoped Polynomial

private lemma part1 :
    ∀ {k K A : Type*} [Field k] [Field K] [CommRing A] [Algebra k K] [Algebra k A],
      Topology.IsQuotientMap (PrimeSpectrum.comap (algebraMap A (A ⊗[k] K))) := by
  intro k K A _ _ _ _ _
  exact PrimeSpectrum.isQuotientMap_of_generalizingMap
    PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance)

private lemma isTorsionFree_of_faithfulSMul {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] :
    Module.IsTorsionFree R S :=
  Module.IsTorsionFree.of_smul_eq_zero fun r s hrs => by
    rw [Algebra.smul_def, mul_eq_zero,
      map_eq_zero_iff (algebraMap R S) (FaithfulSMul.algebraMap_injective R S)] at hrs
    exact hrs

private lemma injective_of_isIntegral_of_faithfulSMul
    {R S M : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Field M]
    [Algebra R S] [Algebra R M] [Algebra.IsIntegral R S] [FaithfulSMul R M]
    (f : S →ₐ[R] M) : Function.Injective f := by
  change Function.Injective f.toRingHom
  rw [RingHom.injective_iff_ker_eq_bot]
  apply Ideal.eq_bot_of_comap_eq_bot (R := R) (S := S)
  ext x
  simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.commutes, Ideal.mem_bot]
  exact map_eq_zero_iff (algebraMap R M) (FaithfulSMul.algebraMap_injective R M)

private lemma part2 :
    ∀ {k K A : Type*} [Field k] [Field K] [CommRing A] [Algebra k K] [Algebra k A]
      [Normal k K] (p q : PrimeSpectrum (A ⊗[k] K)),
      PrimeSpectrum.comap (algebraMap A (A ⊗[k] K)) p =
        PrimeSpectrum.comap (algebraMap A (A ⊗[k] K)) q →
      ∃ e : K ≃ₐ[k] K, PrimeSpectrum.comap
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) e).toRingHom p = q := by
  intro k K A _ _ _ _ _ _ p q hpq
  have : Algebra.IsIntegral k K := Algebra.IsAlgebraic.isIntegral
  have : Algebra.IsIntegral A (A ⊗[k] K) := Algebra.IsIntegral.tensorProduct k A K
  let P : Ideal A := p.asIdeal.under A
  have : P.IsPrime := p.isPrime.comap _
  have : p.asIdeal.LiesOver P := ⟨rfl⟩
  have : q.asIdeal.LiesOver P :=
    ⟨by simpa [P, Ideal.under_def, PrimeSpectrum.ext_iff] using hpq⟩
  have : Algebra.IsIntegral (A ⧸ P) ((A ⊗[k] K) ⧸ p.asIdeal) :=
    Ideal.Quotient.algebra_isIntegral_of_liesOver p.asIdeal P
  have : Algebra.IsIntegral (A ⧸ P) ((A ⊗[k] K) ⧸ q.asIdeal) :=
    Ideal.Quotient.algebra_isIntegral_of_liesOver q.asIdeal P
  have : Algebra.IsAlgebraic (A ⧸ P) ((A ⊗[k] K) ⧸ p.asIdeal) :=
    Algebra.IsIntegral.isAlgebraic
  have : Algebra.IsAlgebraic (A ⧸ P) ((A ⊗[k] K) ⧸ q.asIdeal) :=
    Algebra.IsIntegral.isAlgebraic
  let Ω := AlgebraicClosure (FractionRing (A ⧸ P))
  have : FaithfulSMul (A ⧸ P) Ω := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq (A ⧸ P) (FractionRing (A ⧸ P)) Ω]
    exact (RingHom.injective (algebraMap (FractionRing (A ⧸ P)) Ω)).comp
      (IsFractionRing.injective (A ⧸ P) (FractionRing (A ⧸ P)))
  have : Module.IsTorsionFree (A ⧸ P) Ω := isTorsionFree_of_faithfulSMul
  have : Module.IsTorsionFree (A ⧸ P) ((A ⊗[k] K) ⧸ p.asIdeal) :=
    isTorsionFree_of_faithfulSMul
  have : Module.IsTorsionFree (A ⧸ P) ((A ⊗[k] K) ⧸ q.asIdeal) :=
    isTorsionFree_of_faithfulSMul
  let φp₀ : ((A ⊗[k] K) ⧸ p.asIdeal) →ₐ[A ⧸ P] Ω := IsAlgClosed.lift
  let φq₀ : ((A ⊗[k] K) ⧸ q.asIdeal) →ₐ[A ⧸ P] Ω := IsAlgClosed.lift
  have hφp₀ : Function.Injective φp₀ := injective_of_isIntegral_of_faithfulSMul φp₀
  have hφq₀ : Function.Injective φq₀ := injective_of_isIntegral_of_faithfulSMul φq₀
  let φp : A ⊗[k] K →ₐ[k] Ω := (φp₀.restrictScalars k).comp (Ideal.Quotient.mkₐ k p.asIdeal)
  let φq : A ⊗[k] K →ₐ[k] Ω := (φq₀.restrictScalars k).comp (Ideal.Quotient.mkₐ k q.asIdeal)
  have hφp_zero : ∀ x, φp x = 0 ↔ x ∈ p.asIdeal := fun x => by
    change φp₀ (Ideal.Quotient.mk p.asIdeal x) = 0 ↔ x ∈ p.asIdeal
    rw [map_eq_zero_iff φp₀ hφp₀, Ideal.Quotient.eq_zero_iff_mem]
  have hφq_zero : ∀ x, φq x = 0 ↔ x ∈ q.asIdeal := fun x => by
    change φq₀ (Ideal.Quotient.mk q.asIdeal x) = 0 ↔ x ∈ q.asIdeal
    rw [map_eq_zero_iff φq₀ hφq₀, Ideal.Quotient.eq_zero_iff_mem]
  have hleft : ∀ a : A, φp (a ⊗ₜ[k] 1) = φq (a ⊗ₜ[k] 1) := fun a => by
    have hp1 : φp (a ⊗ₜ[k] 1) = algebraMap (A ⧸ P) Ω (Ideal.Quotient.mk P a) := by
      change φp₀ (Ideal.Quotient.mk p.asIdeal (algebraMap A (A ⊗[k] K) a)) = _
      rw [← Ideal.Quotient.algebraMap_mk_of_liesOver p.asIdeal P a, φp₀.commutes]
    have hq1 : φq (a ⊗ₜ[k] 1) = algebraMap (A ⧸ P) Ω (Ideal.Quotient.mk P a) := by
      change φq₀ (Ideal.Quotient.mk q.asIdeal (algebraMap A (A ⊗[k] K) a)) = _
      rw [← Ideal.Quotient.algebraMap_mk_of_liesOver q.asIdeal P a, φq₀.commutes]
    exact hp1.trans hq1.symm
  let fp : K →ₐ[k] Ω := φp.comp Algebra.TensorProduct.includeRight
  let fq : K →ₐ[k] Ω := φq.comp Algebra.TensorProduct.includeRight
  let : Algebra K Ω := fp.toRingHom.toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' fp.comp_algebraMap.symm
  let e : K ≃ₐ[k] K := Normal.algHomEquivAut k Ω K fq
  have he : ∀ y : K, fp (e y) = fq y := fun y =>
    congrArg (fun f : K →ₐ[k] Ω => f y) ((Normal.algHomEquivAut k Ω K).symm_apply_apply fq)
  have hcomp :
      φp.comp (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) e).toAlgHom = φq := by
    apply Algebra.TensorProduct.ext'
    intro a y
    have hcongr :
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) e) (a ⊗ₜ[k] y) =
          a ⊗ₜ[k] e y := by
      simp
    change φp ((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) e) (a ⊗ₜ[k] y)) =
      φq (a ⊗ₜ[k] y)
    rw [hcongr]
    have h1 : a ⊗ₜ[k] e y = (a ⊗ₜ[k] (1 : K)) * ((1 : A) ⊗ₜ[k] e y) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have h2 : a ⊗ₜ[k] y = (a ⊗ₜ[k] (1 : K)) * ((1 : A) ⊗ₜ[k] y) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [h1, h2, map_mul, map_mul, hleft a]
    congr 1
    exact he y
  refine ⟨e, ?_⟩
  ext x
  change (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) e) x ∈ p.asIdeal ↔ x ∈ q.asIdeal
  rw [← hφp_zero, ← hφq_zero]
  have hx : φp ((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) e) x) = φq x :=
    congrArg (fun f : A ⊗[k] K →ₐ[k] Ω => f x) hcomp
  rw [hx]

private lemma part3 :
    let K := RatFunc ℚ
    let f : ℚ[X] →+* K[X] := Polynomial.mapRingHom (algebraMap ℚ K)
    ∃ p q : PrimeSpectrum K[X], p.asIdeal = ⊥ ∧ q.asIdeal ≠ ⊥ ∧
      PrimeSpectrum.comap f p = PrimeSpectrum.comap f q ∧
      ∀ e : K[X] ≃+* K[X], PrimeSpectrum.comap e.toRingHom p ≠ q := by
  intro K f
  let ev : K[X] →+* K := Polynomial.evalRingHom (RatFunc.X : K)
  let p : PrimeSpectrum K[X] := ⟨⊥, Ideal.isPrime_bot⟩
  let q : PrimeSpectrum K[X] := ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩
  have hq_ne : q.asIdeal ≠ ⊥ := by
    intro h
    have hmem : (Polynomial.X - Polynomial.C (RatFunc.X : K)) ∈ q.asIdeal := by
      simp [q, ev, RingHom.mem_ker]
    rw [h, Ideal.mem_bot] at hmem
    exact Polynomial.X_sub_C_ne_zero (RatFunc.X : K) hmem
  have hev : ∀ g : ℚ[X], ev (f g) = algebraMap ℚ[X] K g := fun g => by
    induction g using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | monomial n a =>
      have h1 : algebraMap ℚ K (Rat.cast a) = (a : K) := map_ratCast (algebraMap ℚ K) a
      have h2 : RatFunc.C (Rat.cast a) = (a : K) := map_ratCast (RatFunc.C : ℚ →+* K) a
      rw [Rat.cast_id] at h1 h2
      have hq : algebraMap ℚ K a = RatFunc.C a := h1.trans h2.symm
      simp only [ev, f, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom,
        Polynomial.map_monomial, Polynomial.eval_monomial, hq]
      exact (RatFunc.algebraMap_monomial n a).symm
  have hcomap : PrimeSpectrum.comap f p = PrimeSpectrum.comap f q := by
    ext g
    have h0 : f g = 0 ↔ g = 0 :=
      map_eq_zero_iff f (Polynomial.map_injective _ (algebraMap ℚ K).injective)
    have h1 : ev (f g) = 0 ↔ g = 0 := by
      rw [hev g, map_eq_zero_iff (algebraMap ℚ[X] K) (RatFunc.algebraMap_injective ℚ)]
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, p, q, Ideal.mem_bot,
      RingHom.mem_ker, h0, h1]
  refine ⟨p, q, rfl, hq_ne, hcomap, fun e he => ?_⟩
  have hbot : q.asIdeal = ⊥ := by
    have h1 : q.asIdeal = Ideal.comap e.toRingHom ⊥ := congrArg PrimeSpectrum.asIdeal he.symm
    exact h1.trans (Ideal.comap_bot_of_injective e.toRingHom e.injective)
  exact hq_ne hbot

end OMA_mo_293120

theorem OMA.solution : type_of% @OMA.S_mo_293120.main :=
  ⟨OMA_mo_293120.part1, OMA_mo_293120.part2, OMA_mo_293120.part3⟩

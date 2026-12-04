import OMAStatements.S_mo_397019

-- Problem: Distribution of unbiased estimator of covariance matrix with missing values
-- Upstream: formal-conjectures statements/mo-397019.lean:0 (declaration OMA.S_mo_397019.main)
-- Credit: @TeranUpchurch (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_397019_Proof

open OMA.S_mo_397019

/-! ### Combinatorial identities for Bernoulli mask weights -/

private lemma weight_nonneg {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (S : Mask m) :
    0 ≤ weight δ S := by
  unfold weight
  exact mul_nonneg (pow_nonneg hδ _) (pow_nonneg (sub_nonneg.mpr hδ₁) _)

private lemma sum_weight_superset {m : ℕ} (δ : ℝ) (A : Finset (Fin m)) :
    (∑ S : Mask m, if A ⊆ S then weight δ S else 0) = δ ^ A.card := by
  classical
  let f : Fin m → ℝ := fun _ => δ
  let g : Fin m → ℝ := fun i => if i ∈ A then 0 else 1 - δ
  have hprod : (∏ i ∈ (Finset.univ : Finset (Fin m)), (f i + g i)) = δ ^ A.card := by
    calc (∏ i ∈ (Finset.univ : Finset (Fin m)), (f i + g i))
        = ∏ i ∈ (Finset.univ : Finset (Fin m)), (if i ∈ A then δ else 1) := by
          refine Finset.prod_congr rfl (fun i _ => ?_)
          by_cases hi : i ∈ A <;> simp [f, g, hi]
      _ = ∏ i ∈ A, δ := by
          rw [← Finset.prod_filter]
          have hfilt : Finset.filter (fun i : Fin m => i ∈ A) Finset.univ = A := by
            ext i; simp
          rw [hfilt]
      _ = δ ^ A.card := by simp
  rw [← hprod, Finset.prod_add]
  have hpow : (Finset.univ : Finset (Fin m)).powerset = (Finset.univ : Finset (Mask m)) := by
    ext S; simp
  rw [hpow]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  by_cases hAS : A ⊆ S
  · rw [if_pos hAS]
    have hg : (∏ i ∈ Finset.univ \ S, g i) = (1 - δ) ^ (m - S.card) := by
      have hcongr : (∏ i ∈ Finset.univ \ S, g i) = ∏ _i ∈ Finset.univ \ S, (1 - δ) := by
        refine Finset.prod_congr rfl (fun i hi => ?_)
        have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hiA : i ∉ A := fun h => hiS (hAS h)
        simp [g, hiA]
      rw [hcongr, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin]
    simp [weight, f, hg]
  · rw [if_neg hAS]
    have hex : ∃ i ∈ A, i ∉ S := Finset.not_subset.mp hAS
    rcases hex with ⟨i, hiA, hiS⟩
    have hzero : (∏ j ∈ Finset.univ \ S, g j) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩) ?_
      simp [g, hiA]
    rw [hzero, mul_zero]

private lemma sum_weight_eq_one {m : ℕ} (δ : ℝ) : (∑ S : Mask m, weight δ S) = 1 := by
  have h := sum_weight_superset (m := m) δ ∅
  simpa using h

private lemma exists_mask_measure {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ B : Measure (Mask m), IsProbabilityMeasure B ∧ ∀ S, B.real {S} = weight δ S := by
  let B : Measure (Mask m) := ∑ S : Mask m, ENNReal.ofReal (weight δ S) • Measure.dirac S
  have hB_single : ∀ S : Mask m, B {S} = ENNReal.ofReal (weight δ S) := by
    intro S
    simp only [B, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton S)]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS
      simp [Pi.single_eq_of_ne hTS]
    · intro h; exact (h (Finset.mem_univ S)).elim
  have hprob : IsProbabilityMeasure B := by
    refine ⟨?_⟩
    simp only [B, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => weight_nonneg hδ.le hδ₁ S),
      sum_weight_eq_one, ENNReal.ofReal_one]
  refine ⟨B, hprob, fun S => ?_⟩
  rw [Measure.real, hB_single S, ENNReal.toReal_ofReal (weight_nonneg hδ.le hδ₁ S)]

private lemma integral_mask_eq_sum {m : ℕ} {δ : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : Measure (Mask m)) [IsProbabilityMeasure B] (hB : ∀ S, B.real {S} = weight δ S)
    (f : Mask m → E) :
    (∫ S, f S ∂B) = ∑ S : Mask m, weight δ S • f S := by
  rw [integral_fintype (f := f) Integrable.of_finite]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [hB S]

/-! ### Mask coefficient helpers -/

private noncomputable def maskCoeff {m : ℕ} (δ : ℝ) (i j : Fin m) (S : Mask m) : ℝ :=
  if coords i j ⊆ S then (δ ^ (coords i j).card)⁻¹ else 0

private lemma entry_eq_maskCoeff {m : ℕ} (δ : ℝ) (r : Row m) (i j : Fin m) :
    entry δ r i j = maskCoeff δ i j r.1 * (r.2 i * r.2 j) := rfl

private lemma integral_maskCoeff {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (B : Measure (Mask m)) [IsProbabilityMeasure B] (hB : ∀ S, B.real {S} = weight δ S)
    (i j : Fin m) :
    (∫ S, maskCoeff δ i j S ∂B) = 1 := by
  rw [integral_mask_eq_sum B hB]
  have hsum : (∑ S : Mask m, weight δ S • maskCoeff δ i j S) =
      (δ ^ (coords i j).card)⁻¹ * (∑ S : Mask m, if coords i j ⊆ S then weight δ S else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    by_cases h : coords i j ⊆ S <;> simp [maskCoeff, h, mul_comm]
  rw [hsum, sum_weight_superset, inv_mul_cancel₀ (pow_ne_zero _ hδ.ne')]

private lemma integral_maskCoeff_mul {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (B : Measure (Mask m)) [IsProbabilityMeasure B] (hB : ∀ S, B.real {S} = weight δ S)
    (i j k l : Fin m) :
    (∫ S, maskCoeff δ i j S * maskCoeff δ k l S ∂B) =
      (δ ^ (coords i j ∩ coords k l).card)⁻¹ := by
  rw [integral_mask_eq_sum B hB]
  have hsum : (∑ S : Mask m, weight δ S • (maskCoeff δ i j S * maskCoeff δ k l S)) =
      (δ ^ (coords i j).card)⁻¹ * (δ ^ (coords k l).card)⁻¹ *
        (∑ S : Mask m, if (coords i j ∪ coords k l) ⊆ S then weight δ S else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    by_cases h1 : coords i j ⊆ S <;> by_cases h2 : coords k l ⊆ S <;>
      simp [maskCoeff, Finset.union_subset_iff, h1, h2]
    ring
  rw [hsum, sum_weight_superset]
  have hcard : (coords i j ∪ coords k l).card + (coords i j ∩ coords k l).card =
      (coords i j).card + (coords k l).card :=
    Finset.card_union_add_card_inter (coords i j) (coords k l)
  have hpow : δ ^ (coords i j ∪ coords k l).card * δ ^ (coords i j ∩ coords k l).card =
      δ ^ (coords i j).card * δ ^ (coords k l).card := by
    rw [← pow_add, ← pow_add, hcard]
  have h1 : δ ^ (coords i j).card ≠ 0 := pow_ne_zero _ hδ.ne'
  have h2 : δ ^ (coords k l).card ≠ 0 := pow_ne_zero _ hδ.ne'
  have h3 : δ ^ (coords i j ∩ coords k l).card ≠ 0 := pow_ne_zero _ hδ.ne'
  apply mul_right_cancel₀ h3
  rw [inv_mul_cancel₀ h3]
  calc (δ ^ (coords i j).card)⁻¹ * (δ ^ (coords k l).card)⁻¹ *
          δ ^ (coords i j ∪ coords k l).card * δ ^ (coords i j ∩ coords k l).card
      = (δ ^ (coords i j).card)⁻¹ * (δ ^ (coords k l).card)⁻¹ *
          (δ ^ (coords i j ∪ coords k l).card * δ ^ (coords i j ∩ coords k l).card) := by ring
    _ = (δ ^ (coords i j).card)⁻¹ * (δ ^ (coords k l).card)⁻¹ *
          (δ ^ (coords i j).card * δ ^ (coords k l).card) := by rw [hpow]
    _ = 1 := by field_simp [h1, h2]

/-! ### Part 1: Joint characteristic function -/

private lemma probe_estimate {m n : ℕ} (δ : ℝ) (H : Mat m) (r : Fin n → Row m) :
    probe H (estimate δ r) = ∑ t : Fin n, probe H (entry δ (r t)) / (n : ℝ) := by
  unfold probe estimate
  calc ∑ i : Fin m, ∑ j : Fin m, H i j * ((∑ t : Fin n, entry δ (r t) i j) / (n : ℝ))
      = ∑ i : Fin m, ∑ j : Fin m, ∑ t : Fin n, H i j * entry δ (r t) i j / (n : ℝ) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    _ = ∑ i : Fin m, ∑ t : Fin n, ∑ j : Fin m, H i j * entry δ (r t) i j / (n : ℝ) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ t : Fin n, ∑ i : Fin m, ∑ j : Fin m, H i j * entry δ (r t) i j / (n : ℝ) :=
        Finset.sum_comm
    _ = ∑ t : Fin n, (∑ i : Fin m, ∑ j : Fin m, H i j * entry δ (r t) i j) / (n : ℝ) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        simp_rw [← Finset.sum_div]

private lemma phase_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    phase (∑ t ∈ s, f t) = ∏ t ∈ s, phase (f t) := by
  unfold phase
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

private lemma part1_charFun {m n : ℕ} (δ : ℝ)
    (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P]
    (hB : ∀ S, B.real {S} = weight δ S)
    (H : Mat m) :
    (∫ r, phase (probe H (estimate δ r)) ∂(Measure.pi fun _ : Fin n => B.prod P)) =
      (∑ S : Mask m, (weight δ S : ℂ) * ∫ x, phase (probe H (entry δ (S, x)) / (n : ℝ)) ∂P) ^ n := by
  have hrew : (fun r : Fin n → Row m => phase (probe H (estimate δ r))) =
      fun r => ∏ t : Fin n, phase (probe H (entry δ (r t)) / (n : ℝ)) := by
    ext r
    rw [probe_estimate, phase_sum]
  rw [hrew, integral_fintype_prod_eq_pow (fun u : Row m => phase (probe H (entry δ u) / (n : ℝ))),
    Fintype.card_fin]
  congr 1
  have hmeas : Measurable (fun u : Row m => phase (probe H (entry δ u) / (n : ℝ))) := by
    refine measurable_from_prod_countable_right (fun S => ?_)
    have hcont : Continuous (fun x : Vec m => phase (probe H (entry δ (S, x)) / (n : ℝ))) := by
      unfold phase probe
      simp_rw [entry_eq_maskCoeff]
      fun_prop
    exact hcont.measurable
  have hint : Integrable (fun u : Row m => phase (probe H (entry δ u) / (n : ℝ))) (B.prod P) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ (fun u => ?_))
    unfold phase
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [integral_prod _ hint, integral_mask_eq_sum B hB]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Complex.real_smul]

/-! ### Part 2: Expectation (unbiasedness) -/

private lemma integrable_entry_prod {m : ℕ} {δ : ℝ}
    (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P]
    {i j : Fin m} (hint : Integrable (fun x : Vec m => x i * x j) P) :
    Integrable (fun u : Row m => entry δ u i j) (B.prod P) := by
  simp_rw [entry_eq_maskCoeff]
  exact (Integrable.of_finite (μ := B) (f := maskCoeff δ i j)).mul_prod hint

private lemma integral_entry_prod {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P]
    (hB : ∀ S, B.real {S} = weight δ S)
    (i j : Fin m) :
    (∫ u : Row m, entry δ u i j ∂(B.prod P)) = ∫ x, x i * x j ∂P := by
  simp_rw [entry_eq_maskCoeff]
  rw [integral_prod_mul (μ := B) (ν := P) (fun S => maskCoeff δ i j S) (fun x => x i * x j),
    integral_maskCoeff hδ B hB i j, one_mul]

private lemma part2_expectation {m n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P]
    (hB : ∀ S, B.real {S} = weight δ S)
    (i j : Fin m) (hint : Integrable (fun x : Vec m => x i * x j) P) :
    (∫ r, estimate δ r i j ∂(Measure.pi fun _ : Fin n => B.prod P)) = ∫ x, x i * x j ∂P := by
  have hint_u : Integrable (fun u : Row m => entry δ u i j) (B.prod P) :=
    integrable_entry_prod B P hint
  unfold estimate
  rw [integral_div, integral_finsetSum]
  · have hterm : ∀ t : Fin n,
        (∫ r, entry δ (r t) i j ∂(Measure.pi fun _ : Fin n => B.prod P)) = ∫ x, x i * x j ∂P := by
      intro t
      rw [integral_comp_eval (μ := fun _ : Fin n => B.prod P) hint_u.aestronglyMeasurable,
        integral_entry_prod hδ B P hB i j]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
  · intro t _
    exact integrable_comp_eval (μ := fun _ : Fin n => B.prod P) hint_u

/-! ### Part 3: Covariance -/

private lemma memLp_entry_prod {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P]
    {i j : Fin m} (hmem : MemLp (fun x : Vec m => x i * x j) 2 P) :
    MemLp (fun u : Row m => entry δ u i j) 2 (B.prod P) := by
  have hmem_snd : MemLp (fun u : Row m => u.2 i * u.2 j) 2 (B.prod P) :=
    hmem.comp_measurePreserving measurePreserving_snd
  have hmeas_c : Measurable (fun u : Row m => maskCoeff δ i j u.1) :=
    (Measurable.of_discrete (f := maskCoeff δ i j)).comp measurable_fst
  have haesm : AEStronglyMeasurable (fun u : Row m => entry δ u i j) (B.prod P) := by
    simp_rw [entry_eq_maskCoeff]
    exact hmeas_c.aestronglyMeasurable.mul hmem_snd.aestronglyMeasurable
  let C : ℝ := (δ ^ (coords i j).card)⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (pow_nonneg hδ.le _)
  refine (hmem_snd.const_mul C).mono haesm (ae_of_all _ (fun u => ?_))
  simp only [entry_eq_maskCoeff, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold maskCoeff
  split_ifs
  · exact (abs_of_nonneg hC).le
  · simpa using hC

private lemma memLp_entry_eval {m n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P]
    {i j : Fin m} (hmem : MemLp (fun x : Vec m => x i * x j) 2 P) (t : Fin n) :
    MemLp (fun r : Fin n → Row m => entry δ (r t) i j) 2
      (Measure.pi fun _ : Fin n => B.prod P) :=
  (memLp_entry_prod hδ B P hmem).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => B.prod P) t)

private lemma memLp_estimate {m n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P]
    {i j : Fin m} (hmem : MemLp (fun x : Vec m => x i * x j) 2 P) :
    MemLp (fun r : Fin n → Row m => estimate δ r i j) 2
      (Measure.pi fun _ : Fin n => B.prod P) := by
  have hsum : MemLp (fun r : Fin n → Row m => ∑ t : Fin n, entry δ (r t) i j) 2
      (Measure.pi fun _ : Fin n => B.prod P) :=
    memLp_finsetSum Finset.univ (fun t _ => memLp_entry_eval hδ B P hmem t)
  have hrew : (fun r : Fin n → Row m => estimate δ r i j) =
      fun r => (n : ℝ)⁻¹ * (∑ t : Fin n, entry δ (r t) i j) := by
    ext r; unfold estimate; ring
  rw [hrew]
  exact hsum.const_mul (n : ℝ)⁻¹

private lemma part3_covariance {m n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P]
    (hB : ∀ S, B.real {S} = weight δ S)
    (i j k l : Fin m)
    (hmem1 : MemLp (fun x : Vec m => x i * x j) 2 P)
    (hmem2 : MemLp (fun x : Vec m => x k * x l) 2 P) :
    covariance (fun r => estimate δ r i j) (fun r => estimate δ r k l)
        (Measure.pi fun _ : Fin n => B.prod P) =
      ((δ ^ (coords i j ∩ coords k l).card)⁻¹ * (∫ x, (x i * x j) * (x k * x l) ∂P) -
        (∫ x, x i * x j ∂P) * (∫ x, x k * x l ∂P)) / (n : ℝ) := by
  let Q := Measure.pi fun _ : Fin n => B.prod P
  have hX : MemLp (fun r => estimate δ r i j) 2 Q := memLp_estimate hδ B P hmem1
  have hY : MemLp (fun r => estimate δ r k l) 2 Q := memLp_estimate hδ B P hmem2
  have hint1 : Integrable (fun x : Vec m => x i * x j) P := hmem1.integrable one_le_two
  have hint2 : Integrable (fun x : Vec m => x k * x l) P := hmem2.integrable one_le_two
  rw [covariance_eq_sub hX hY]
  change (∫ r, estimate δ r i j * estimate δ r k l ∂Q) -
      (∫ r, estimate δ r i j ∂Q) * (∫ r, estimate δ r k l ∂Q) = _
  rw [part2_expectation hn hδ B P hB i j hint1, part2_expectation hn hδ B P hB k l hint2]
  have hterm_eq : ∀ t s : Fin n,
      (∫ r, entry δ (r t) i j * entry δ (r s) k l ∂Q) =
        if t = s then
          (δ ^ (coords i j ∩ coords k l).card)⁻¹ * (∫ x, (x i * x j) * (x k * x l) ∂P)
        else
          (∫ x, x i * x j ∂P) * (∫ x, x k * x l ∂P) := by
    intro t s
    by_cases hts : t = s
    · subst hts
      rw [if_pos rfl]
      have haesm : AEStronglyMeasurable (fun u : Row m => entry δ u i j * entry δ u k l)
          (B.prod P) :=
        ((memLp_entry_prod hδ B P hmem1).aestronglyMeasurable).mul
          ((memLp_entry_prod hδ B P hmem2).aestronglyMeasurable)
      rw [integral_comp_eval (μ := fun _ : Fin n => B.prod P) haesm]
      have hrew : (fun u : Row m => entry δ u i j * entry δ u k l) =
          fun u => (maskCoeff δ i j u.1 * maskCoeff δ k l u.1) *
            ((u.2 i * u.2 j) * (u.2 k * u.2 l)) := by
        ext u; simp only [entry_eq_maskCoeff]; ring
      rw [hrew,
        integral_prod_mul (μ := B) (ν := P)
          (fun S => maskCoeff δ i j S * maskCoeff δ k l S)
          (fun x => (x i * x j) * (x k * x l)),
        integral_maskCoeff_mul hδ B hB i j k l]
    · rw [if_neg hts]
      let g : Fin n → Row m → ℝ := fun a u =>
        if a = t then entry δ u i j else if a = s then entry δ u k l else 1
      have hprod_eq : ∀ r : Fin n → Row m,
          entry δ (r t) i j * entry δ (r s) k l = ∏ a : Fin n, g a (r a) := by
        intro r
        have h1 : (∏ a : Fin n, g a (r a)) =
            g t (r t) * ∏ a ∈ Finset.univ.erase t, g a (r a) :=
          (Finset.mul_prod_erase Finset.univ (fun a => g a (r a)) (Finset.mem_univ t)).symm
        have hs_mem : s ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨Ne.symm hts, Finset.mem_univ s⟩
        have h2 : (∏ a ∈ Finset.univ.erase t, g a (r a)) =
            g s (r s) * ∏ a ∈ (Finset.univ.erase t).erase s, g a (r a) :=
          (Finset.mul_prod_erase (Finset.univ.erase t) (fun a => g a (r a)) hs_mem).symm
        have h3 : (∏ a ∈ (Finset.univ.erase t).erase s, g a (r a)) = 1 := by
          refine Finset.prod_eq_one (fun a ha => ?_)
          have has : a ≠ s := (Finset.mem_erase.mp ha).1
          have hat : a ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          simp [g, hat, has]
        rw [h1, h2, h3, mul_one]
        simp [g, Ne.symm hts]
      simp_rw [hprod_eq]
      rw [integral_fintype_prod_eq_prod]
      have h1 : (∏ a : Fin n, ∫ u, g a u ∂(B.prod P)) =
          (∫ u, g t u ∂(B.prod P)) * ∏ a ∈ Finset.univ.erase t, ∫ u, g a u ∂(B.prod P) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)).symm
      have hs_mem : s ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨Ne.symm hts, Finset.mem_univ s⟩
      have h2 : (∏ a ∈ Finset.univ.erase t, ∫ u, g a u ∂(B.prod P)) =
          (∫ u, g s u ∂(B.prod P)) *
            ∏ a ∈ (Finset.univ.erase t).erase s, ∫ u, g a u ∂(B.prod P) :=
        (Finset.mul_prod_erase (Finset.univ.erase t) _ hs_mem).symm
      have h3 : (∏ a ∈ (Finset.univ.erase t).erase s, ∫ u, g a u ∂(B.prod P)) = 1 := by
        refine Finset.prod_eq_one (fun a ha => ?_)
        have has : a ≠ s := (Finset.mem_erase.mp ha).1
        have hat : a ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        simp [g, hat, has]
      rw [h1, h2, h3, mul_one]
      have hgt : (∫ u, g t u ∂(B.prod P)) = ∫ x, x i * x j ∂P := by
        simp only [g, ↓reduceIte]
        exact integral_entry_prod hδ B P hB i j
      have hgs : (∫ u, g s u ∂(B.prod P)) = ∫ x, x k * x l ∂P := by
        simp only [g, Ne.symm hts, ↓reduceIte]
        exact integral_entry_prod hδ B P hB k l
      rw [hgt, hgs]
  have hprod_int : (∫ r, estimate δ r i j * estimate δ r k l ∂Q) =
      (∑ t : Fin n, ∑ s : Fin n, ∫ r, entry δ (r t) i j * entry δ (r s) k l ∂Q) / ((n : ℝ) * (n : ℝ)) := by
    have hrew : (fun r : Fin n → Row m => estimate δ r i j * estimate δ r k l) =
        fun r => (∑ t : Fin n, ∑ s : Fin n, entry δ (r t) i j * entry δ (r s) k l) /
          ((n : ℝ) * (n : ℝ)) := by
      ext r
      unfold estimate
      rw [div_mul_div_comm, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun t _ => Finset.mul_sum _ _ _)
    rw [hrew, integral_div, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [integral_finsetSum]
      intro s _
      exact (memLp_entry_eval hδ B P hmem1 t).integrable_mul (memLp_entry_eval hδ B P hmem2 s)
    · intro t _
      exact integrable_finsetSum _ (fun s _ =>
        (memLp_entry_eval hδ B P hmem1 t).integrable_mul (memLp_entry_eval hδ B P hmem2 s))
  rw [hprod_int]
  simp_rw [hterm_eq]
  set A : ℝ := (δ ^ (coords i j ∩ coords k l).card)⁻¹ * (∫ x, (x i * x j) * (x k * x l) ∂P)
  set C : ℝ := (∫ x, x i * x j ∂P) * (∫ x, x k * x l ∂P)
  have hsum_eval : (∑ t : Fin n, ∑ s : Fin n, if t = s then A else C) =
      (n : ℝ) * A + ((n : ℝ) * (n : ℝ) - (n : ℝ)) * C := by
    have hinner : ∀ t : Fin n, (∑ s : Fin n, if t = s then A else C) = A + ((n : ℝ) - 1) * C := by
      intro t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
      simp only [↓reduceIte]
      have hrest : (∑ s ∈ Finset.univ.erase t, if t = s then A else C) =
          ∑ _s ∈ Finset.univ.erase t, C := by
        refine Finset.sum_congr rfl (fun s hs => ?_)
        rw [if_neg (Ne.symm (Finset.mem_erase.mp hs).1)]
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_eval]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]
  ring

/-! ### Part 4: Diagonal Laplace transform for Gaussian coordinates -/

private lemma integral_exp_neg_mul_sq_gaussianReal (v : NNReal) {a : ℝ} (ha : 0 ≤ a) :
    (∫ y : ℝ, Real.exp (-a * y ^ 2) ∂(gaussianReal 0 v)) =
      (Real.sqrt (1 + 2 * (v : ℝ) * a))⁻¹ := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var]
  · have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    rw [integral_gaussianReal_eq_integral_smul hv]
    have hrew : (fun y : ℝ => gaussianPDFReal 0 v y • Real.exp (-a * y ^ 2)) =
        fun y => (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(a + (2 * (v : ℝ))⁻¹) * y ^ 2) := by
      ext y
      simp only [smul_eq_mul, gaussianPDFReal, sub_zero]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      field_simp [hvpos.ne']
      ring
    rw [hrew, integral_const_mul, integral_gaussian]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hb : 0 < a + (2 * (v : ℝ))⁻¹ := by positivity
    have h1 : 0 < 1 + 2 * (v : ℝ) * a := by positivity
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    field_simp [hvpos.ne', hpi.ne', hb.ne', h1.ne']
    ring

private lemma part4_gaussian_laplace {m n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (B : Measure (Mask m)) [IsProbabilityMeasure B]
    (P : Measure (Vec m)) [IsProbabilityMeasure P]
    (hB : ∀ S, B.real {S} = weight δ S)
    (j : Fin m) (v : NNReal) (hP : P.map (fun x => x j) = gaussianReal 0 v)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ r, Real.exp (-t * estimate δ r j j) ∂(Measure.pi fun _ : Fin n => B.prod P)) =
      (1 - δ + δ * (Real.sqrt (1 + 2 * (v : ℝ) * t / (δ * n)))⁻¹) ^ n := by
  have hrew : (fun r : Fin n → Row m => Real.exp (-t * estimate δ r j j)) =
      fun r => ∏ s : Fin n, Real.exp (-(t / (n : ℝ)) * entry δ (r s) j j) := by
    ext r
    unfold estimate
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum]
    ring
  rw [hrew,
    integral_fintype_prod_eq_pow (fun u : Row m => Real.exp (-(t / (n : ℝ)) * entry δ u j j)),
    Fintype.card_fin]
  congr 1
  have hmeas : Measurable (fun u : Row m => Real.exp (-(t / (n : ℝ)) * entry δ u j j)) := by
    refine measurable_from_prod_countable_right (fun S => ?_)
    have hcont : Continuous (fun x : Vec m => Real.exp (-(t / (n : ℝ)) * entry δ (S, x) j j)) := by
      simp_rw [entry_eq_maskCoeff]
      fun_prop
    exact hcont.measurable
  have hint : Integrable (fun u : Row m => Real.exp (-(t / (n : ℝ)) * entry δ u j j)) (B.prod P) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ (fun u => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.mpr ?_
    have hentry_nonneg : 0 ≤ entry δ u j j := by
      unfold entry
      refine mul_nonneg ?_ (mul_self_nonneg (u.2 j))
      split_ifs
      · exact inv_nonneg.mpr (pow_nonneg hδ.le _)
      · exact le_rfl
    have htn : 0 ≤ t / (n : ℝ) := div_nonneg ht (Nat.cast_nonneg n)
    nlinarith
  rw [integral_prod _ hint, integral_mask_eq_sum B hB]
  set G : ℝ := (Real.sqrt (1 + 2 * (v : ℝ) * t / (δ * n)))⁻¹
  have hinner : ∀ S : Mask m,
      (∫ x, Real.exp (-(t / (n : ℝ)) * entry δ (S, x) j j) ∂P) = if j ∈ S then G else 1 := by
    intro S
    have hcoords : coords j j = ({j} : Finset (Fin m)) := by
      ext a; simp [coords]
    have hsub : coords j j ⊆ S ↔ j ∈ S := by
      rw [hcoords, Finset.singleton_subset_iff]
    by_cases hjS : j ∈ S
    · rw [if_pos hjS]
      have hfn : (fun x : Vec m => Real.exp (-(t / (n : ℝ)) * entry δ (S, x) j j)) =
          fun x => Real.exp (-(t / (δ * (n : ℝ))) * (x j) ^ 2) := by
        ext x
        unfold entry
        rw [if_pos (hsub.mpr hjS), hcoords, Finset.card_singleton, pow_one]
        congr 1
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hδ.ne', hn0]
      rw [hfn]
      have hmap : (∫ x, Real.exp (-(t / (δ * (n : ℝ))) * (x j) ^ 2) ∂P) =
          ∫ y : ℝ, Real.exp (-(t / (δ * (n : ℝ))) * y ^ 2) ∂(P.map (fun x => x j)) := by
        refine (integral_map (φ := fun x : Vec m => x j)
          (f := fun y : ℝ => Real.exp (-(t / (δ * (n : ℝ))) * y ^ 2)) ?_ ?_).symm
        · exact (continuous_apply j).measurable.aemeasurable
        · exact (by fun_prop : Continuous fun y : ℝ =>
            Real.exp (-(t / (δ * (n : ℝ))) * y ^ 2)).aestronglyMeasurable
      rw [hmap, hP, integral_exp_neg_mul_sq_gaussianReal v (by positivity)]
      have harg : 1 + 2 * (v : ℝ) * (t / (δ * (n : ℝ))) = 1 + 2 * (v : ℝ) * t / (δ * (n : ℝ)) := by
        ring
      rw [harg]
    · rw [if_neg hjS]
      have hfn : (fun x : Vec m => Real.exp (-(t / (n : ℝ)) * entry δ (S, x) j j)) = fun _ => 1 := by
        ext x
        unfold entry
        rw [if_neg (mt hsub.mp hjS)]
        simp
      rw [hfn, integral_const, probReal_univ, one_smul]
  simp_rw [hinner, smul_eq_mul]
  have hsum_in : (∑ S : Mask m, if ({j} : Finset (Fin m)) ⊆ S then weight δ S else 0) = δ := by
    have h := sum_weight_superset (m := m) δ {j}
    simpa using h
  have hsplit : (∑ S : Mask m, weight δ S * (if j ∈ S then G else 1)) =
      (∑ S : Mask m, weight δ S) + (G - 1) * (∑ S : Mask m, if ({j} : Finset (Fin m)) ⊆ S then weight δ S else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    by_cases hjS : j ∈ S <;> simp [Finset.singleton_subset_iff, hjS]
    ring
  rw [hsplit, sum_weight_eq_one, hsum_in]
  ring

/-! ### Main theorem -/

private lemma main_proof :
    ∀ (m n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      (∃ B : Measure (Mask m), IsProbabilityMeasure B ∧ ∀ S, B.real {S} = weight δ S) ∧
      ∀ (B : Measure (Mask m)) [IsProbabilityMeasure B] (P : Measure (Vec m)) [IsProbabilityMeasure P],
        (∀ S, B.real {S} = weight δ S) →
      let Q := Measure.pi fun _ : Fin n => B.prod P
      (∀ H : Mat m, (∫ r, phase (probe H (estimate δ r)) ∂Q) =
        (∑ S : Mask m, (weight δ S : ℂ) * ∫ x, phase (probe H (entry δ (S,x)) / (n:ℝ)) ∂P)^n) ∧
      (∀ i j : Fin m, Integrable (fun x : Vec m => x i*x j) P →
        (∫ r, estimate δ r i j ∂Q) = ∫ x, x i*x j ∂P) ∧
      (∀ i j k l : Fin m, MemLp (fun x : Vec m => x i*x j) 2 P →
        MemLp (fun x : Vec m => x k*x l) 2 P →
        covariance (fun r => estimate δ r i j) (fun r => estimate δ r k l) Q =
          ((δ ^ (coords i j ∩ coords k l).card)⁻¹ * (∫ x, (x i*x j)*(x k*x l) ∂P) -
            (∫ x, x i*x j ∂P)*(∫ x, x k*x l ∂P)) / (n:ℝ)) ∧
      (∀ (j : Fin m) (v : NNReal), P.map (fun x => x j) = gaussianReal 0 v →
        ∀ t : ℝ, 0 ≤ t → (∫ r, Real.exp (-t*estimate δ r j j) ∂Q) =
          (1-δ + δ*(Real.sqrt (1+2*(v:ℝ)*t/(δ*n)))⁻¹)^n) := by
  intro m n hn δ hδ hδ₁
  refine ⟨exists_mask_measure hδ hδ₁, ?_⟩
  intro B _ P _ hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun H => part1_charFun δ B P hB H
  · exact fun i j hint => part2_expectation hn hδ B P hB i j hint
  · exact fun i j k l h1 h2 => part3_covariance hn hδ B P hB i j k l h1 h2
  · exact fun j v hP t ht => part4_gaussian_laplace hn hδ B P hB j v hP t ht

end OMA.S_mo_397019_Proof

theorem OMA.solution : type_of% @OMA.S_mo_397019.main :=
  OMA.S_mo_397019_Proof.main_proof

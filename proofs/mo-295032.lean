import OMAStatements.S_mo_295032

-- Problem: Closure of orbit in complex manifold
-- Upstream: formal-conjectures statements/mo-295032.lean:0 (declaration OMA.S_mo_295032.main)
-- Credit: @TeranUpchurch (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_295032_Proof

open OMA.S_mo_295032

private def U : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0}

private noncomputable def α : ℝ := Real.sqrt 2

private noncomputable def φ (t : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp t * p.1, Complex.exp ((α : ℂ) * t) * p.2)

private lemma isOpen_U : IsOpen U :=
  (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)

private lemma isHolAction_φ : IsHolAction U φ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _
    simp [φ]
  · intro s t x _
    simp [φ, mul_add, Complex.exp_add, mul_assoc]
  · intro t x hx
    exact ⟨mul_ne_zero (Complex.exp_ne_zero _) hx.1, mul_ne_zero (Complex.exp_ne_zero _) hx.2⟩
  · apply Differentiable.differentiableOn
    refine Differentiable.prodMk ?_ ?_
    · exact (Complex.differentiable_exp.comp differentiable_fst).mul
        (differentiable_fst.comp differentiable_snd)
    · exact (Complex.differentiable_exp.comp
        ((differentiable_const _).mul differentiable_fst)).mul
        (differentiable_snd.comp differentiable_snd)

private lemma exists_small_linear_comb {δ : ℝ} (hδ : 0 < δ) :
    ∃ d q : ℤ, d ≠ 0 ∧ |((d : ℝ) * α - (q : ℝ))| < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    have h0 : (0 : ℝ) < 1 / δ := by positivity
    have : (0 : ℝ) < (N : ℝ) := lt_trans h0 hN
    exact_mod_cast this
  have hinv : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hδ).mp hN
    linarith
  let bucket : Fin (N + 1) → Fin N := fun j =>
    ⟨Nat.floor ((N : ℝ) * Int.fract ((j.1 : ℝ) * α)), by
      have hf1 : Int.fract ((j.1 : ℝ) * α) < 1 := Int.fract_lt_one _
      have hmul : (N : ℝ) * Int.fract ((j.1 : ℝ) * α) < (N : ℝ) := by
        calc
          (N : ℝ) * Int.fract ((j.1 : ℝ) * α) < (N : ℝ) * 1 :=
            mul_lt_mul_of_pos_left hf1 (by positivity)
          _ = (N : ℝ) := mul_one _
      exact (Nat.floor_lt (by
        have hf0 : 0 ≤ Int.fract ((j.1 : ℝ) * α) := Int.fract_nonneg _
        positivity)).mpr hmul⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by
    simp
  obtain ⟨j1, j2, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hfl_eq : Nat.floor ((N : ℝ) * Int.fract ((j1.1 : ℝ) * α)) =
      Nat.floor ((N : ℝ) * Int.fract ((j2.1 : ℝ) * α)) := congrArg Fin.val hbeq
  set k : ℕ := Nat.floor ((N : ℝ) * Int.fract ((j1.1 : ℝ) * α))
  have h1_lo : (k : ℝ) ≤ (N : ℝ) * Int.fract ((j1.1 : ℝ) * α) :=
    Nat.floor_le (by have := Int.fract_nonneg ((j1.1 : ℝ) * α); positivity)
  have h1_hi : (N : ℝ) * Int.fract ((j1.1 : ℝ) * α) < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2_lo : (k : ℝ) ≤ (N : ℝ) * Int.fract ((j2.1 : ℝ) * α) := by
    rw [hfl_eq]
    exact Nat.floor_le (by have := Int.fract_nonneg ((j2.1 : ℝ) * α); positivity)
  have h2_hi : (N : ℝ) * Int.fract ((j2.1 : ℝ) * α) < (k : ℝ) + 1 := by
    rw [hfl_eq]
    exact Nat.lt_floor_add_one _
  have hdiff_N : |(N : ℝ) * (Int.fract ((j2.1 : ℝ) * α) - Int.fract ((j1.1 : ℝ) * α))| < 1 := by
    rw [mul_sub, abs_lt]
    constructor <;> linarith
  have hdiff : |Int.fract ((j2.1 : ℝ) * α) - Int.fract ((j1.1 : ℝ) * α)| < 1 / (N : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ))] at hdiff_N
    rw [lt_div_iff₀ (by positivity), mul_comm]
    exact hdiff_N
  refine ⟨(j2.1 : ℤ) - (j1.1 : ℤ), ⌊(j2.1 : ℝ) * α⌋ - ⌊(j1.1 : ℝ) * α⌋, ?_, ?_⟩
  · intro h0
    apply hne
    ext
    omega
  · have hEq : (((j2.1 : ℤ) - (j1.1 : ℤ) : ℤ) : ℝ) * α -
        ((⌊(j2.1 : ℝ) * α⌋ - ⌊(j1.1 : ℝ) * α⌋ : ℤ) : ℝ) =
        Int.fract ((j2.1 : ℝ) * α) - Int.fract ((j1.1 : ℝ) * α) := by
      simp only [Int.fract, Int.cast_sub, Int.cast_natCast]
      ring
    rw [hEq]
    exact lt_trans hdiff hinv

private lemma exists_approx_half {δ : ℝ} (hδ : 0 < δ) :
    ∃ k m : ℤ, |((k : ℝ) * α - (m : ℝ) - 1 / 2)| < δ := by
  obtain ⟨d, q, hd, hlt⟩ := exists_small_linear_comb hδ
  set θ : ℝ := (d : ℝ) * α - (q : ℝ)
  have hθ_ne : θ ≠ 0 := by
    intro h0
    have hEq : α = (((q : ℚ) / (d : ℚ) : ℚ) : ℝ) := by
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
      push_cast
      rw [eq_div_iff hdR, mul_comm]
      linarith
    exact irrational_sqrt_two ⟨(q : ℚ) / (d : ℚ), hEq.symm⟩
  set s : ℤ := ⌊(1 / 2 : ℝ) / θ⌋
  have hs_lo : (s : ℝ) ≤ (1 / 2 : ℝ) / θ := Int.floor_le _
  have hs_hi : (1 / 2 : ℝ) / θ < (s : ℝ) + 1 := Int.lt_floor_add_one _
  have hdist : |(s : ℝ) * θ - 1 / 2| < |θ| := by
    rcases lt_or_gt_of_ne hθ_ne with hneg | hpos
    · have h1 : (1 / 2 : ℝ) ≤ (s : ℝ) * θ := by
        have := mul_le_mul_of_nonpos_right hs_lo (le_of_lt hneg)
        rwa [div_mul_cancel₀ _ hθ_ne] at this
      have h2 : ((s : ℝ) + 1) * θ < 1 / 2 := by
        have := mul_lt_mul_of_neg_right hs_hi hneg
        rwa [div_mul_cancel₀ _ hθ_ne] at this
      rw [abs_of_nonneg (by linarith), abs_of_neg hneg]
      linarith
    · have h1 : (s : ℝ) * θ ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right hs_lo (le_of_lt hpos)
        rwa [div_mul_cancel₀ _ hθ_ne] at this
      have h2 : 1 / 2 < ((s : ℝ) + 1) * θ := by
        have := mul_lt_mul_of_pos_right hs_hi hpos
        rwa [div_mul_cancel₀ _ hθ_ne] at this
      rw [abs_of_nonpos (by linarith), abs_of_pos hpos]
      linarith
  refine ⟨s * d, s * q, ?_⟩
  have hEq : ((s * d : ℤ) : ℝ) * α - ((s * q : ℤ) : ℝ) - 1 / 2 = (s : ℝ) * θ - 1 / 2 := by
    simp only [θ, Int.cast_mul]
    ring
  rw [hEq]
  exact lt_trans hdist hlt

private lemma neg_snd_not_mem_orbit (y : ℂ × ℂ) (hy : y ∈ U) :
    (y.1, -y.2) ∉ orbit φ y := by
  rintro ⟨t, ht⟩
  simp only [φ, Prod.mk.injEq] at ht
  rcases ht with ⟨h1, h2⟩
  have hexp1 : Complex.exp t = 1 := by
    have h1' : Complex.exp t * y.1 = 1 * y.1 := by simpa using h1
    exact mul_right_cancel₀ hy.1 h1'
  have hexp2 : Complex.exp ((α : ℂ) * t) = -1 := by
    have h2' : Complex.exp ((α : ℂ) * t) * y.2 = (-1) * y.2 := by simpa using h2
    exact mul_right_cancel₀ hy.2 h2'
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  have hexp_shift : Complex.exp ((α : ℂ) * t - Real.pi * Complex.I) = 1 := by
    rw [Complex.exp_sub, hexp2, Complex.exp_pi_mul_I]
    norm_num
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_shift
  have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hlinC : ((2 * (k : ℝ) * α : ℝ) : ℂ) * ((Real.pi : ℂ) * Complex.I) =
      (((2 * (m : ℝ) + 1 : ℝ) : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by
    have hsub : (α : ℂ) * t = (m : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I :=
      sub_eq_iff_eq_add.mp hm
    rw [hk] at hsub
    push_cast
    linear_combination hsub
  have hlinR : 2 * (k : ℝ) * α = 2 * (m : ℝ) + 1 := by
    exact Complex.ofReal_injective (mul_right_cancel₀ hpiI hlinC)
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero, mul_zero, zero_mul] at hlinR
    have h0 : (2 * m + 1 : ℤ) = 0 := by
      exact_mod_cast hlinR.symm
    omega
  · have hEq : α = (((2 * m + 1 : ℚ) / (2 * k : ℚ) : ℚ) : ℝ) := by
      have hkR : (2 : ℝ) * (k : ℝ) ≠ 0 := by
        apply mul_ne_zero (by norm_num)
        exact_mod_cast hk0
      push_cast
      rw [eq_div_iff hkR, mul_comm]
      exact hlinR
    exact irrational_sqrt_two ⟨(2 * m + 1 : ℚ) / (2 * k : ℚ), hEq.symm⟩

private lemma neg_snd_mem_closure_orbit (y : ℂ × ℂ) :
    (y.1, -y.2) ∈ closure (orbit φ y) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hwpos : 0 < ‖y.2‖ + 1 := by positivity
  have hcont : ContinuousAt (fun η : ℝ => Complex.exp (2 * Real.pi * Complex.I * (η : ℂ))) 0 := by
    have hfun : Continuous (fun η : ℝ => Complex.exp (2 * Real.pi * Complex.I * (η : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hfun.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont (ε / (‖y.2‖ + 1)) (div_pos hε hwpos)
  obtain ⟨k, m, hkm⟩ := exists_approx_half hδ
  set η : ℝ := (k : ℝ) * α - (m : ℝ) - 1 / 2
  have hη : dist η 0 < δ := by
    simpa [Real.dist_eq, η] using hkm
  have hexp_close : ‖Complex.exp (2 * Real.pi * Complex.I * (η : ℂ)) - 1‖ < ε / (‖y.2‖ + 1) := by
    have h1 := hclose hη
    simpa [dist_eq_norm] using h1
  set t : ℂ := (k : ℂ) * (2 * Real.pi * Complex.I)
  refine ⟨φ t y, ⟨t, rfl⟩, ?_⟩
  have h1 : Complex.exp t = 1 := Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩
  have h2 : Complex.exp ((α : ℂ) * t) = -Complex.exp (2 * Real.pi * Complex.I * (η : ℂ)) := by
    have harg : (α : ℂ) * t =
        (m : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I +
          2 * Real.pi * Complex.I * (η : ℂ) := by
      simp only [t, η]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_add,
      Complex.exp_eq_one_iff.mpr ⟨m, rfl⟩, Complex.exp_pi_mul_I]
    ring
  rw [Prod.dist_eq]
  simp only [φ, h1, one_mul, h2, dist_self]
  rw [max_eq_right dist_nonneg, dist_eq_norm]
  have hsub : -y.2 - -Complex.exp (2 * Real.pi * Complex.I * (η : ℂ)) * y.2 =
      (Complex.exp (2 * Real.pi * Complex.I * (η : ℂ)) - 1) * y.2 := by
    ring
  rw [hsub, norm_mul]
  calc
    ‖Complex.exp (2 * Real.pi * Complex.I * (η : ℂ)) - 1‖ * ‖y.2‖
        ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (η : ℂ)) - 1‖ * (‖y.2‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / (‖y.2‖ + 1)) * (‖y.2‖ + 1) :=
          mul_lt_mul_of_pos_right hexp_close hwpos
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hwpos)

private theorem disproof_main : ¬ (type_of% @OMA.S_mo_295032.main) := by
  intro h
  have hx : ((1 : ℂ), (1 : ℂ)) ∈ U := ⟨one_ne_zero, one_ne_zero⟩
  obtain ⟨y, hyU, _, hclosed⟩ := h U isOpen_U φ isHolAction_φ (1, 1) hx
  have hnegU : (y.1, -y.2) ∈ U := ⟨hyU.1, neg_ne_zero.mpr hyU.2⟩
  have hmem : (y.1, -y.2) ∈ orbit φ y :=
    hclosed ⟨neg_snd_mem_closure_orbit y, hnegU⟩
  exact neg_snd_not_mem_orbit y hyU hmem

end OMA.S_mo_295032_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295032.main) :=
  OMA.S_mo_295032_Proof.disproof_main

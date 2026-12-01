import OMAStatements.S_mo_422745

/-!
# mo-422745: flatness at `1` does not make the coefficient series converge

Counterexample: `g z = exp (-(1 - z)⁻¹) / (1 + z) ^ 2`, holomorphic on the unit disc. Its Taylor
coefficients at `0` give the real sequence `b n` (real parts). On `[0, 1)` the series sums to
`E x = expNegInvGlue (1 - x) / (1 + x) ^ 2`. That function is smooth on `(-1, ∞)` and vanishes on
`[1, ∞)`, so all its derivatives at `1` vanish.

The double pole at `-1` makes `b` unbounded. If `|b n| ≤ B`, then `|g (-x)| ≤ B / (1 - x)`, while
`g (-x) = exp (-(1 + x)⁻¹) / (1 - x) ^ 2 ≥ e⁻¹ / (1 - x) ^ 2`. Unbounded coefficients rule out
convergence of the partial sums, and they also rule out absolute convergence at any radius `r > 1`.
-/

namespace OMA.Q_mo_422745

open Filter Topology

/-- The counterexample on the unit disc. -/
noncomputable def g (z : ℂ) : ℂ := Complex.exp (-(1 - z)⁻¹) * ((1 + z) ^ 2)⁻¹

/-- Its Taylor coefficients at `0`. -/
noncomputable def c (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0

/-- Their real parts: the coefficient sequence of the counterexample. -/
noncomputable def b (n : ℕ) : ℝ := (c n).re

/-- The flat smooth extension to `[0, 1]`. -/
noncomputable def E (x : ℝ) : ℝ := expNegInvGlue (1 - x) * ((1 + x) ^ 2)⁻¹

theorem g_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have h1 : 1 - z ≠ 0 := by
    intro h
    have hz1 : z = 1 := by linear_combination -h
    rw [hz1, norm_one] at hz
    exact lt_irrefl _ hz
  have h2 : (1 + z) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h
    have hz1 : z = -1 := by linear_combination h
    rw [hz1, norm_neg, norm_one] at hz
    exact lt_irrefl _ hz
  apply DifferentiableAt.differentiableWithinAt
  unfold g
  exact (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv h1).neg.cexp.mul
    ((((differentiableAt_const (1 : ℂ)).add differentiableAt_id).pow 2).inv h2)

theorem g_hasSum {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun n => c n * z ^ n) (g z) := by
  have hz' : z ∈ Metric.ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
  have h := Complex.hasSum_taylorSeries_on_ball g_diff hz'
  have e : (fun n => c n * z ^ n) =
      fun n : ℕ => (n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n g 0 := by
    funext n
    simp only [c, smul_eq_mul, sub_zero]
    ring
  rw [e]
  exact h

theorem g_ofReal (x : ℝ) :
    g x = ((Real.exp (-(1 - x)⁻¹) * ((1 + x) ^ 2)⁻¹ : ℝ) : ℂ) := by
  simp only [g]
  push_cast
  ring

theorem b_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => b n * x ^ n) (Real.exp (-(1 - x)⁻¹) * ((1 + x) ^ 2)⁻¹) := by
  have hz : ‖(x : ℂ)‖ < 1 := by simpa using hx
  have h := Complex.hasSum_re (g_hasSum hz)
  rw [g_ofReal, Complex.ofReal_re] at h
  convert h using 1
  funext n
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  rfl

theorem bdd_of_tendsto {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (𝓝 l)) :
    ∃ C, ∀ n, |u n| ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u h)
  exact ⟨C, fun n => by simpa [Real.norm_eq_abs] using hC (u n) ⟨n, rfl⟩⟩

theorem b_unbounded : ¬ ∃ B, ∀ n, |b n| ≤ B := by
  rintro ⟨B, hB⟩
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have ht0 : 0 < 1 / (3 * B + 3) := by positivity
  have ht1 : 1 / (3 * B + 3) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have htB : B * (1 / (3 * B + 3)) < 1 / 3 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  generalize 1 / (3 * B + 3) = t at ht0 ht1 htB
  have hx0 : 0 ≤ 1 - t := by linarith
  have hx1 : 1 - t < 1 := by linarith
  have hsum := b_hasSum (x := -(1 - t)) (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1)
  have hgeo : HasSum (fun n : ℕ => B * (1 - t) ^ n) (B * (1 - (1 - t))⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 hx1).mul_left B
  have hle := hsum.norm_le_of_bounded hgeo (fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_right (hB n) (pow_nonneg hx0 n))
  have e1 : (1 : ℝ) - -(1 - t) = 2 - t := by ring
  have e2 : (1 : ℝ) + -(1 - t) = t := by ring
  have e3 : (1 : ℝ) - (1 - t) = t := by ring
  rw [e1, e2, e3, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
  have key : Real.exp (-(2 - t)⁻¹) ≤ B * t := by
    have h' := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ t ^ 2)
    have e4 : Real.exp (-(2 - t)⁻¹) * (t ^ 2)⁻¹ * t ^ 2 = Real.exp (-(2 - t)⁻¹) :=
      inv_mul_cancel_right₀ (pow_ne_zero 2 ht0.ne') _
    have e5 : B * t⁻¹ * t ^ 2 = B * t := by
      rw [pow_two, ← mul_assoc, mul_assoc B, inv_mul_cancel₀ ht0.ne', mul_one]
    linarith
  have hexp : Real.exp (-1) ≤ Real.exp (-(2 - t)⁻¹) := by
    apply Real.exp_le_exp.mpr
    have : (2 - t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have he : 1 / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  linarith

theorem not_conv : ¬ ∃ L, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, b n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), b n) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto b atTop (𝓝 (L - L)) := by
    refine (h1.sub hL).congr (fun N => ?_)
    simp [Finset.sum_range_succ]
  exact b_unbounded (bdd_of_tendsto h2)

theorem summable_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n => |b n| * r ^ n) := by
  have hs0 : 0 < (1 + r) / 2 := by positivity
  have hs1 : (1 + r) / 2 < 1 := by linarith
  have hrs : r < (1 + r) / 2 := by linarith
  generalize (1 + r) / 2 = s at hs0 hs1 hrs
  have hsum := b_hasSum (x := s) (by rw [abs_of_pos hs0]; exact hs1)
  obtain ⟨C, hC⟩ := bdd_of_tendsto hsum.summable.tendsto_atTop_zero
  have hq0 : 0 ≤ r / s := div_nonneg hr0 hs0.le
  have hq1 : r / s < 1 := (div_lt_one hs0).mpr hrs
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n))
    (fun n => ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_left C)
  have hCn := hC n
  rw [abs_mul, abs_pow, abs_of_pos hs0] at hCn
  have e : |b n| * r ^ n = (|b n| * s ^ n) * (r / s) ^ n := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero n hs0.ne')]
  rw [e]
  exact mul_le_mul_of_nonneg_right hCn (pow_nonneg hq0 n)

theorem not_summable_gt_one {r : ℝ} (hr : 1 < r) : ¬ Summable (fun n => |b n| * r ^ n) := by
  intro hs
  obtain ⟨C, hC⟩ := bdd_of_tendsto hs.tendsto_atTop_zero
  apply b_unbounded
  refine ⟨C, fun n => ?_⟩
  have h1 : 1 ≤ r ^ n := one_le_pow₀ hr.le
  have h2 := hC n
  rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) n))] at h2
  nlinarith [abs_nonneg (b n)]

theorem hasSum_E {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n => b n * x ^ n) (E x) := by
  have h := b_hasSum (x := x) (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have hn : ¬ (1 - x ≤ 0) := by linarith [hx.2]
  have hE : E x = Real.exp (-(1 - x)⁻¹) * ((1 + x) ^ 2)⁻¹ := by
    simp only [E, expNegInvGlue, if_neg hn]
  rw [hE]
  exact h

theorem E_contDiffOn (k : ℕ) : ContDiffOn ℝ k E (Set.Ioi (-1)) := by
  have h1 : ContDiff ℝ k (fun x : ℝ => expNegInvGlue (1 - x)) :=
    (contDiff_infty.mp expNegInvGlue.contDiff k).comp (contDiff_const.sub contDiff_id)
  have h2 : ContDiffOn ℝ k (fun x : ℝ => (1 + x) ^ 2) (Set.Ioi (-1)) :=
    ((contDiff_const.add contDiff_id).pow 2).contDiffOn
  have h3 : ∀ x ∈ Set.Ioi (-1 : ℝ), (1 + x) ^ 2 ≠ 0 := by
    intro x hx
    have : 0 < 1 + x := by
      have := Set.mem_Ioi.mp hx
      linarith
    positivity
  exact h1.contDiffOn.mul (h2.inv h3)

theorem E_flat (k : ℕ) : iteratedDerivWithin k E (Set.Icc 0 1) 1 = 0 := by
  have hat : ContDiffAt ℝ k E 1 :=
    (E_contDiffOn k).contDiffAt (Ioi_mem_nhds (by norm_num))
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hat
    (Set.right_mem_Icc.mpr zero_le_one)]
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 1) hat Set.self_mem_Ici]
  have hEq : Set.EqOn E (fun _ => (0 : ℝ)) (Set.Ici 1) := by
    intro x hx
    have : 1 - x ≤ 0 := by
      have := Set.mem_Ici.mp hx
      linarith
    simp only [E, expNegInvGlue.zero_of_nonpos this, zero_mul]
  rw [iteratedDerivWithin_congr hEq Set.self_mem_Ici, iteratedDerivWithin_const]
  simp

end OMA.Q_mo_422745

theorem OMA.solution : type_of% @OMA.S_mo_422745.main := by
  intro h
  exact OMA.Q_mo_422745.not_conv
    (h OMA.Q_mo_422745.b OMA.Q_mo_422745.E
      (fun _ hr0 hr1 => OMA.Q_mo_422745.summable_lt_one hr0 hr1)
      (fun _ hr => OMA.Q_mo_422745.not_summable_gt_one hr)
      (fun _ hx => OMA.Q_mo_422745.hasSum_E hx)
      (fun k => (OMA.Q_mo_422745.E_contDiffOn k).mono (fun x hx => by
        simp only [Set.mem_Ioi]
        linarith [hx.1]))
      (fun k => OMA.Q_mo_422745.E_flat k))

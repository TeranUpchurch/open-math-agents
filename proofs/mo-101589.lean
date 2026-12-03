import OMAStatements.S_mo_101589

-- Problem: Convexified threshold of a function
-- Upstream: statements/mo-101589.lean (declaration OMA.S_mo_101589.main)
-- Credit: @TeranUpchurch (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Discrete part: the cost depends only on which of the finitely many points lie in the polygon,
-- so it takes finitely many values and attains its minimum.
-- Continuous part: replace the support S of a competitor by the compact convex set
-- closure (S ∩ disc); the objective does not change because the frontier of a convex set is
-- null. Convex compacts inside a closed ball form a compact set for the Vietoris topology on
-- `Compacts`, and the objective is continuous there: a nearby convex compact lies in a thin
-- thickening (outer bound) and, by Hahn-Banach separation, contains every point at depth 3δ
-- once it meets each ball of a δ-net (inner bound). The extreme value theorem then gives the
-- minimiser.

namespace OMA.P_mo101589

open MeasureTheory OMA.S_mo_101589

theorem discrete_part {N : ℕ} (p : Fin N → ℝ × ℝ) (v : Fin N → ℝ) :
    ∃ S : Finset (ℝ × ℝ), ∀ T : Finset (ℝ × ℝ),
      discreteCost p v (convexHull ℝ (S : Set (ℝ × ℝ))) ≤
        discreteCost p v (convexHull ℝ (T : Set (ℝ × ℝ))) := by
  classical
  let F : Finset (ℝ × ℝ) → ℝ := fun T => discreteCost p v (convexHull ℝ (T : Set (ℝ × ℝ)))
  let H : Set (Fin N) → ℝ := fun s =>
    (∑ i ∈ Finset.univ.filter (fun i => i ∈ s), (1 - v i)) +
      ∑ i ∈ Finset.univ.filter (fun i => i ∉ s), v i
  have hFH : ∀ T, F T = H (p ⁻¹' (convexHull ℝ (T : Set (ℝ × ℝ)))) := by
    intro T
    simp only [F, H, discreteCost, Set.mem_preimage]
  have hfin : (Set.range F).Finite :=
    (Set.finite_range H).subset (by rintro _ ⟨T, rfl⟩; exact ⟨_, (hFH T).symm⟩)
  obtain ⟨a, ⟨S, rfl⟩, ha⟩ := Set.exists_min_image (Set.range F) id hfin ⟨F ∅, ∅, rfl⟩
  exact ⟨S, fun T => ha (F T) ⟨T, rfl⟩⟩

/-- A convex set `L` meeting every ball of a `δ`-net of `K` contains every point of `K` at depth
at least `3δ`. -/
theorem mem_of_net {K L t : Set (ℝ × ℝ)} {δ : ℝ} (hδ : 0 < δ) (ht : t.Finite)
    (hK : K ⊆ ⋃ x ∈ t, Metric.ball x δ) (hL : Convex ℝ L)
    (hmeet : ∀ x ∈ t, ∃ y ∈ L, dist y x < δ) {z : ℝ × ℝ}
    (hz : Metric.closedBall z (3 * δ) ⊆ K) : z ∈ L := by
  choose! y hyL hyd using hmeet
  set C := convexHull ℝ (y '' t) with hC
  have hCL : C ⊆ L := convexHull_min (by rintro _ ⟨x, hx, rfl⟩; exact hyL x hx) hL
  have hCc : IsClosed C :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (ht.image y)).isClosed
  by_contra hzL
  have hzC : z ∉ C := fun h => hzL (hCL h)
  obtain ⟨φ, u, hφz, hφC⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hCc hzC
  obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (f := fun v => -φ v)
    (φ.continuous.neg).continuousOn
  set M := -φ w₀ with hM
  have hM0 : 0 ≤ M := by
    have := hmax (Metric.mem_closedBall_self zero_le_one : (0 : ℝ × ℝ) ∈ Metric.closedBall 0 1)
    simp at this
    rw [hM]; linarith
  have hw₀n : ‖w₀‖ ≤ 1 := by simpa using hw₀
  have hzK : z + (3 * δ) • w₀ ∈ K := by
    apply hz
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    nlinarith
  obtain ⟨x, hxt, hx⟩ := Set.mem_iUnion₂.mp (hK hzK)
  have hyC : y x ∈ C := subset_convexHull ℝ _ ⟨x, hxt, rfl⟩
  have h1 : u < φ (y x) := hφC _ hyC
  set D := z + (3 * δ) • w₀ - y x with hDdef
  have hD : ‖D‖ < 2 * δ := by
    have e1 : ‖z + (3 * δ) • w₀ - x‖ < δ := by rw [← dist_eq_norm]; exact hx
    have e2 : ‖x - y x‖ < δ := by rw [← dist_eq_norm, dist_comm]; exact hyd x hxt
    calc ‖D‖ = ‖(z + (3 * δ) • w₀ - x) + (x - y x)‖ := by rw [hDdef]; congr 1; abel
      _ ≤ ‖z + (3 * δ) • w₀ - x‖ + ‖x - y x‖ := norm_add_le _ _
      _ < 2 * δ := by linarith
  have hD' : (1 / (2 * δ)) • D ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    exact hD.le
  have h2 : -φ ((1 / (2 * δ)) • D) ≤ M := hmax hD'
  rw [map_smul, smul_eq_mul] at h2
  have h3 : -φ D ≤ 2 * δ * M := by
    have : (1 / (2 * δ)) * (-φ D) ≤ M := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at this
    linarith
  have h4 : -φ D = -φ z - 3 * δ * φ w₀ + φ (y x) := by
    rw [hDdef, map_sub, map_add, map_smul, smul_eq_mul]; ring
  rw [h4] at h3
  have hw : φ w₀ = -M := by rw [hM]; ring
  rw [hw] at h3
  nlinarith [mul_nonneg hδ.le hM0]

open TopologicalSpace in
/-- Convex compact sets form a closed subset of `Compacts (ℝ × ℝ)` (Vietoris topology). -/
theorem isClosed_setOf_convex :
    IsClosed {K : Compacts (ℝ × ℝ) | Convex ℝ (K : Set (ℝ × ℝ))} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro K hK
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Convex, StarConvex, not_forall,
    exists_prop] at hK
  obtain ⟨x, hx, y, hy, a, b, ha, hb, hab, hz⟩ := hK
  set z := a • x + b • y with hzdef
  have hKc : IsClosed (K : Set (ℝ × ℝ)) := K.isCompact.isClosed
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hKc.isOpen_compl z hz
  set U : Set (ℝ × ℝ) := (Metric.closedBall z (η / 2))ᶜ with hU
  have hKU : (K : Set (ℝ × ℝ)) ⊆ U := by
    intro w hw hwz
    exact hball (Metric.closedBall_subset_ball (by linarith) hwz) hw
  have h1 : IsOpen {L : Compacts (ℝ × ℝ) | (L : Set (ℝ × ℝ)) ⊆ U} :=
    Compacts.isOpen_subsets_of_isOpen Metric.isClosed_closedBall.isOpen_compl
  have h2 : IsOpen {L : Compacts (ℝ × ℝ) | ((L : Set (ℝ × ℝ)) ∩ Metric.ball x (η / 2)).Nonempty} :=
    Compacts.isOpen_inter_nonempty_of_isOpen Metric.isOpen_ball
  have h3 : IsOpen {L : Compacts (ℝ × ℝ) | ((L : Set (ℝ × ℝ)) ∩ Metric.ball y (η / 2)).Nonempty} :=
    Compacts.isOpen_inter_nonempty_of_isOpen Metric.isOpen_ball
  refine Filter.mem_of_superset (((h1.inter h2).inter h3).mem_nhds ⟨⟨hKU,
    ⟨x, hx, Metric.mem_ball_self (by linarith)⟩⟩, ⟨y, hy, Metric.mem_ball_self (by linarith)⟩⟩) ?_
  rintro L ⟨⟨hLU, ⟨x', hx'L, hx'⟩⟩, ⟨y', hy'L, hy'⟩⟩ hLc
  have hmem : a • x' + b • y' ∈ (L : Set (ℝ × ℝ)) := hLc hx'L hy'L ha hb hab
  apply hLU hmem
  rw [Metric.mem_closedBall, hzdef, dist_eq_norm]
  have e : a • x' + b • y' - (a • x + b • y) = a • (x' - x) + b • (y' - y) := by
    simp only [smul_sub]; abel
  rw [e]
  have hx2 : ‖x' - x‖ < η / 2 := by rw [← dist_eq_norm]; exact hx'
  have hy2 : ‖y' - y‖ < η / 2 := by rw [← dist_eq_norm]; exact hy'
  calc ‖a • (x' - x) + b • (y' - y)‖ ≤ ‖a • (x' - x)‖ + ‖b • (y' - y)‖ := norm_add_le _ _
    _ = a * ‖x' - x‖ + b * ‖y' - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * (η / 2) + b * (η / 2) := by gcongr
    _ = η / 2 := by rw [← add_mul, hab, one_mul]

theorem integrable_abs_sub_indicator {f : ℝ × ℝ → ℝ} (hf : Integrable f) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hSf : volume S ≠ ⊤) :
    Integrable (fun q => |f q - S.indicator (1 : ℝ × ℝ → ℝ) q|) := by
  have hSi : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hSf)
  exact (hf.sub hSi).abs

theorem abs_objective_sub_le {R : ℝ} {f : ℝ × ℝ → ℝ} (hf : Integrable f) {A B : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤) :
    |objective R f (A.indicator 1) - objective R f (B.indicator 1)| ≤
      (volume (A \ B)).toReal + (volume (B \ A)).toReal := by
  set D := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R}
  have hiA := integrable_abs_sub_indicator hf hA hAf
  have hiB := integrable_abs_sub_indicator hf hB hBf
  have hAB : Integrable ((A \ B).indicator (1 : ℝ × ℝ → ℝ)) :=
    (integrable_indicator_iff (hA.diff hB)).2
      (integrableOn_const (measure_ne_top_of_subset Set.sdiff_subset hAf))
  have hBA : Integrable ((B \ A).indicator (1 : ℝ × ℝ → ℝ)) :=
    (integrable_indicator_iff (hB.diff hA)).2
      (integrableOn_const (measure_ne_top_of_subset Set.sdiff_subset hBf))
  have hpt : ∀ q, |(|f q - A.indicator 1 q| - |f q - B.indicator 1 q|)| ≤
      (A \ B).indicator (1 : ℝ × ℝ → ℝ) q + (B \ A).indicator (1 : ℝ × ℝ → ℝ) q := by
    intro q
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    by_cases ha : q ∈ A <;> by_cases hb : q ∈ B <;> simp [ha, hb, Set.indicator]
  unfold objective
  rw [← integral_sub hiA.integrableOn hiB.integrableOn]
  calc |∫ q in D, (|f q - A.indicator 1 q| - |f q - B.indicator 1 q|)|
      ≤ ∫ q in D, |(|f q - A.indicator 1 q| - |f q - B.indicator 1 q|)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ q in D, ((A \ B).indicator (1 : ℝ × ℝ → ℝ) q + (B \ A).indicator 1 q) :=
        integral_mono (hiA.sub hiB).abs.integrableOn (hAB.add hBA).integrableOn hpt
    _ ≤ ∫ q, ((A \ B).indicator (1 : ℝ × ℝ → ℝ) q + (B \ A).indicator 1 q) :=
        setIntegral_le_integral (hAB.add hBA)
          (Filter.Eventually.of_forall fun q => add_nonneg
            (Set.indicator_nonneg (fun _ _ => zero_le_one) q)
            (Set.indicator_nonneg (fun _ _ => zero_le_one) q))
    _ = (volume (A \ B)).toReal + (volume (B \ A)).toReal := by
        rw [integral_add hAB hBA, integral_indicator_one (hA.diff hB),
          integral_indicator_one (hB.diff hA)]
        rfl

/-- Outer approximation: a thin thickening of a compact set adds little measure. -/
theorem exists_thickening_measure_lt {K : Set (ℝ × ℝ)} (hK : IsCompact K) {ε : ENNReal}
    (hε : 0 < ε) : ∃ δ > 0, volume (Metric.thickening δ K \ K) < ε := by
  have hfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hT := tendsto_measure_thickening_of_isClosed (μ := volume)
    ⟨1, one_pos, (hK.isBounded.thickening).measure_lt_top.ne⟩ hK.isClosed
  have hev := (tendsto_order.1 hT).2 (volume K + ε) (ENNReal.lt_add_right hfin hε.ne')
  obtain ⟨δ, hδ, hδpos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδpos, ?_⟩
  rw [measure_diff (Metric.self_subset_thickening hδpos K) hK.isClosed.measurableSet.nullMeasurableSet hfin]
  exact ENNReal.sub_lt_of_lt_add (measure_mono (Metric.self_subset_thickening hδpos K)) (by
    rwa [add_comm] at hδ)

/-- Inner approximation: the points of a compact convex set that are close to its boundary have
small measure. -/
theorem exists_inner_measure_lt {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKc : Convex ℝ K)
    {ε : ENNReal} (hε : 0 < ε) :
    ∃ ρ > 0, volume (K \ {z | Metric.closedBall z ρ ⊆ K}) < ε := by
  set F : Set (ℝ × ℝ) := (interior K)ᶜ with hF
  have hFne : F.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, hF, Set.compl_empty_iff] at h
    have : (Set.univ : Set (ℝ × ℝ)) ⊆ K := h ▸ interior_subset
    exact noncompact_univ (ℝ × ℝ) (hK.of_isClosed_subset isClosed_univ this)
  have hFc : IsClosed F := isOpen_interior.isClosed_compl
  set s : ℕ → Set (ℝ × ℝ) := fun n => K ∩ {z | Metric.infDist z F < 1 / ((n : ℝ) + 1)} with hs
  have hsm : ∀ n, NullMeasurableSet (s n) volume := fun n =>
    (hK.isClosed.measurableSet.inter
      (measurableSet_lt (Metric.continuous_infDist_pt F).measurable measurable_const)).nullMeasurableSet
  have hanti : Antitone s := by
    intro m n hmn z hz
    refine ⟨hz.1, ?_⟩
    have h2 : Metric.infDist z F < 1 / ((n : ℝ) + 1) := hz.2
    show Metric.infDist z F < 1 / ((m : ℝ) + 1)
    refine lt_of_lt_of_le h2 ?_
    gcongr
  have hTend := tendsto_measure_iInter_atTop (μ := volume) hsm hanti
    ⟨0, (measure_mono Set.inter_subset_left).trans_lt hK.measure_lt_top |>.ne⟩
  have hInter : volume (⋂ n, s n) = 0 := by
    apply measure_mono_null _ (hKc.addHaar_frontier volume)
    intro z hz
    have hzK : z ∈ K := (Set.mem_iInter.1 hz 0).1
    have h0 : Metric.infDist z F = 0 := by
      apply le_antisymm _ Metric.infDist_nonneg
      apply le_of_forall_pos_lt_add
      intro e he
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
      have := (Set.mem_iInter.1 hz n).2
      simp only [Set.mem_ofPred_eq] at this
      linarith
    have hzF : z ∈ F := by
      rw [← hFc.closure_eq, Metric.mem_closure_iff_infDist_zero hFne]; exact h0
    rw [frontier, hK.isClosed.closure_eq]
    exact ⟨hzK, hzF⟩
  rw [hInter] at hTend
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hTend).2 ε hε).exists
  refine ⟨1 / (2 * ((n : ℝ) + 1)), by positivity, (measure_mono ?_).trans_lt hn⟩
  intro z ⟨hzK, hz⟩
  refine ⟨hzK, ?_⟩
  by_contra hlt
  simp only [Set.mem_ofPred_eq, not_lt] at hlt
  apply hz
  intro w hw
  have hwb : w ∈ Metric.ball z (Metric.infDist z F) := by
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hw
    have : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
      rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]; linarith
    linarith
  have := Metric.ball_infDist_subset_compl hwb
  rw [hF, compl_compl] at this
  exact interior_subset this

open TopologicalSpace in
/-- The objective is continuous on convex compact sets for the Vietoris topology. -/
theorem continuousOn_objective {R : ℝ} {f : ℝ × ℝ → ℝ} (hf : Integrable f) :
    ContinuousOn (fun K : Compacts (ℝ × ℝ) => objective R f ((K : Set (ℝ × ℝ)).indicator 1))
      {K | Convex ℝ (K : Set (ℝ × ℝ))} := by
  intro K hK
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : (0 : ENNReal) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨δ₁, hδ₁, hout⟩ := exists_thickening_measure_lt K.isCompact hε2
  obtain ⟨ρ, hρ, hin⟩ := exists_inner_measure_lt K.isCompact hK hε2
  have hδ₂ : 0 < ρ / 3 := by positivity
  obtain ⟨t, htK, htfin, hcover⟩ := finite_cover_balls_of_compact K.isCompact hδ₂
  set N := {L : Compacts (ℝ × ℝ) | (L : Set (ℝ × ℝ)) ⊆ Metric.thickening δ₁ K} ∩
    ⋂ x ∈ t, {L : Compacts (ℝ × ℝ) | ((L : Set (ℝ × ℝ)) ∩ Metric.ball x (ρ / 3)).Nonempty}
    with hN
  have hNo : IsOpen N :=
    (Compacts.isOpen_subsets_of_isOpen Metric.isOpen_thickening).inter
      (htfin.isOpen_biInter fun x _ => Compacts.isOpen_inter_nonempty_of_isOpen Metric.isOpen_ball)
  have hKN : K ∈ N := ⟨Metric.self_subset_thickening hδ₁ _,
    Set.mem_iInter₂.2 fun x hx => ⟨x, htK hx, Metric.mem_ball_self hδ₂⟩⟩
  filter_upwards [nhdsWithin_le_nhds (hNo.mem_nhds hKN), self_mem_nhdsWithin] with L hLN hLc
  obtain ⟨hLsub, hLmeet⟩ := hLN
  rw [Real.dist_eq]
  have hKm : MeasurableSet (K : Set (ℝ × ℝ)) := K.isCompact.isClosed.measurableSet
  have hLm : MeasurableSet (L : Set (ℝ × ℝ)) := L.isCompact.isClosed.measurableSet
  refine (abs_objective_sub_le hf hLm hKm L.isCompact.measure_lt_top.ne
    K.isCompact.measure_lt_top.ne).trans_lt ?_
  have h1 : volume ((L : Set (ℝ × ℝ)) \ K) < ENNReal.ofReal (ε / 2) :=
    (measure_mono (Set.diff_subset_diff_left hLsub)).trans_lt hout
  have h2 : volume ((K : Set (ℝ × ℝ)) \ L) < ENNReal.ofReal (ε / 2) := by
    refine (measure_mono ?_).trans_lt hin
    rintro z ⟨hzK, hzL⟩
    refine ⟨hzK, fun hzb => hzL ?_⟩
    refine mem_of_net hδ₂ htfin hcover hLc (fun x hx => ?_) ?_
    · obtain ⟨y, hyL, hyb⟩ := Set.mem_iInter₂.1 hLmeet x hx
      exact ⟨y, hyL, hyb⟩
    · have e : 3 * (ρ / 3) = ρ := by ring
      rw [e]; exact hzb
  have h1' := ENNReal.toReal_lt_of_lt_ofReal h1
  have h2' := ENNReal.toReal_lt_of_lt_ofReal h2
  linarith

theorem disk_convex (R : ℝ) : Convex ℝ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.1 - y.1)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2 - y.2)),
    mul_nonneg ha (sub_pos.2 hx).le, mul_nonneg hb (sub_pos.2 hy).le]

theorem support_indicator_one' (s : Set (ℝ × ℝ)) :
    Function.support (s.indicator (1 : ℝ × ℝ → ℝ)) = s := by
  ext q; by_cases h : q ∈ s <;> simp [h]

open TopologicalSpace in
theorem continuous_part (R : ℝ) (f : ℝ × ℝ → ℝ) (hf : Integrable f) :
    ∃ c : ℝ × ℝ → ℝ, IsConvexBinary c ∧
      ∀ t : ℝ × ℝ → ℝ, IsConvexBinary t → objective R f c ≤ objective R f t := by
  set D : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R} with hD
  set r : ℝ := |R| + 1 with hr
  have hr0 : 0 ≤ r := by positivity
  have hDr : D ⊆ Metric.closedBall 0 r := by
    intro q hq
    simp only [hD, Set.mem_ofPred_eq] at hq
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hR : R ≤ |R| := le_abs_self R
    have hrr : |R| < r ^ 2 := by rw [hr]; nlinarith [abs_nonneg R]
    have h1 : q.1 ^ 2 < r ^ 2 := by nlinarith [sq_nonneg q.2]
    have h2 : q.2 ^ 2 < r ^ 2 := by nlinarith [sq_nonneg q.1]
    exact max_le (abs_lt_of_sq_lt_sq h1 hr0).le (abs_lt_of_sq_lt_sq h2 hr0).le
  set 𝒦 : Set (Compacts (ℝ × ℝ)) :=
    {K : Compacts (ℝ × ℝ) | (K : Set (ℝ × ℝ)) ⊆ Metric.closedBall 0 r} ∩
      {K | Convex ℝ (K : Set (ℝ × ℝ))} with h𝒦
  have hcomp : IsCompact 𝒦 :=
    (Compacts.isCompact_subsets_of_isCompact (isCompact_closedBall 0 r)).inter_right
      isClosed_setOf_convex
  have hne : 𝒦.Nonempty := ⟨⊥, by simp [h𝒦, Compacts.coe_bot, convex_empty]⟩
  obtain ⟨K₀, hK₀, hmin⟩ :=
    hcomp.exists_isMinOn hne ((continuousOn_objective (R := R) hf).mono Set.inter_subset_right)
  refine ⟨(K₀ : Set (ℝ × ℝ)).indicator 1, ⟨fun q => ?_, ?_⟩, ?_⟩
  · by_cases h : q ∈ (K₀ : Set (ℝ × ℝ)) <;> simp [h]
  · rw [support_indicator_one']; exact hK₀.2
  · rintro t ⟨ht01, htc⟩
    set S := Function.support t with hS
    have ht : t = S.indicator 1 := by
      funext q
      rcases ht01 q with h | h
      · have : q ∉ S := by simp [hS, Function.mem_support, h]
        simp [Set.indicator_of_notMem this, h]
      · have : q ∈ S := by simp [hS, Function.mem_support, h]
        simp [Set.indicator_of_mem this, h]
    set K := closure (S ∩ D) with hKdef
    have hSD : Convex ℝ (S ∩ D) := htc.inter (disk_convex R)
    have hKsub : K ⊆ Metric.closedBall 0 r :=
      closure_minimal (Set.inter_subset_right.trans hDr) Metric.isClosed_closedBall
    have hKcomp : IsCompact K :=
      (isCompact_closedBall (0 : ℝ × ℝ) r).of_isClosed_subset isClosed_closure hKsub
    let KK : Compacts (ℝ × ℝ) := ⟨K, hKcomp⟩
    have hKK : KK ∈ 𝒦 := ⟨hKsub, hSD.closure⟩
    have hle := hmin hKK
    have heq : objective R f t = objective R f (K.indicator 1) := by
      rw [ht]
      unfold objective
      apply setIntegral_congr_ae (measurableSet_lt (by fun_prop) measurable_const)
      have hnull := hSD.addHaar_frontier volume
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with q hq hqD
      have hiff : q ∈ S ↔ q ∈ K := by
        constructor
        · intro hqS; exact subset_closure ⟨hqS, hqD⟩
        · intro hqK
          have hi : q ∈ interior (S ∩ D) := by
            by_contra hint; exact hq ⟨hqK, hint⟩
          exact (interior_subset hi).1
      by_cases hqS : q ∈ S
      · rw [Set.indicator_of_mem hqS, Set.indicator_of_mem (hiff.1 hqS)]
      · rw [Set.indicator_of_notMem hqS, Set.indicator_of_notMem (fun h => hqS (hiff.2 h))]
    rw [heq]; exact hle

end OMA.P_mo101589

theorem OMA.solution : type_of% @OMA.S_mo_101589.main :=
  ⟨fun R f hf _ _ => OMA.P_mo101589.continuous_part R f hf,
    fun _ p v _ _ => OMA.P_mo101589.discrete_part p v⟩

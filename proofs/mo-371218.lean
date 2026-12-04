import OMAStatements.S_mo_371218

-- Problem: Forcing zero subset sums in zero characteristic
-- Upstream: formal-conjectures statements/mo-371218.lean:0 (declaration OMA.S_mo_371218.main)
-- Credit: @TeranUpchurch (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators

namespace OMA.S_mo_371218_Proof

open OMA.S_mo_371218

private noncomputable def zeta (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

private noncomputable def psi (p : ℕ) (t : ZMod p) : ℂ :=
  zeta p ^ t.val

private lemma zeta_pow_p {p : ℕ} (hp : p.Prime) : zeta p ^ p = 1 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [zeta, ← Complex.exp_nat_mul]
  have harg : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hp0]
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma psi_zero (p : ℕ) : psi p 0 = 1 := by
  simp [psi]

private lemma psi_add {p : ℕ} (hp : p.Prime) (s t : ZMod p) :
    psi p (s + t) = psi p s * psi p t := by
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold psi
  rw [ZMod.val_add, ← pow_add]
  have hdiv : p * ((s.val + t.val) / p) + (s.val + t.val) % p = s.val + t.val :=
    Nat.div_add_mod (s.val + t.val) p
  conv_rhs => rw [← hdiv, pow_add, pow_mul, zeta_pow_p hp, one_pow, one_mul]

private lemma psi_sum {p : ℕ} (hp : p.Prime) {α : Type*} (S : Finset α) (f : α → ZMod p) :
    psi p (∑ i ∈ S, f i) = ∏ i ∈ S, psi p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [psi_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, psi_add hp, ih]

private lemma psi_ne_one_of_ne_zero {p : ℕ} (hp : p.Prime) {t : ZMod p} (ht : t ≠ 0) :
    psi p t ≠ 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro h
  have hpos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => ht ((ZMod.val_eq_zero t).mp h0))
  have hlt : t.val < p := ZMod.val_lt t
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold psi zeta at h
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : (t.val : ℂ) / (p : ℂ) = (n : ℂ) := by
    apply mul_right_cancel₀ h2pi
    calc ((t.val : ℂ) / (p : ℂ)) * (2 * Real.pi * Complex.I)
        = (t.val : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
  have heqC : (t.val : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hp0).mp hdiv
  have heqZ : (t.val : ℤ) = n * (p : ℤ) := by
    exact_mod_cast heqC
  have hposZ : (0 : ℤ) < (t.val : ℤ) := by exact_mod_cast hpos
  have hltZ : (t.val : ℤ) < (p : ℤ) := by exact_mod_cast hlt
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  rcases le_or_gt n 0 with hn0 | hn1
  · nlinarith
  · have hn1' : (1 : ℤ) ≤ n := hn1
    nlinarith

private lemma sum_psi_mul {p : ℕ} [NeZero p] (hp : p.Prime) (c : ZMod p) :
    (∑ x : ZMod p, psi p (c * x)) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [psi_zero]
  · simp only [hc, ↓reduceIte]
    have hshift : psi p c * (∑ x : ZMod p, psi p (c * x)) = ∑ x : ZMod p, psi p (c * x) := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod p, psi p c * psi p (c * x)
          = ∑ x : ZMod p, psi p (c * (x + 1)) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [← psi_add hp]
            ring_nf
        _ = ∑ x : ZMod p, psi p (c * x) :=
            Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun x => psi p (c * x))
    have hsub : (psi p c - 1) * (∑ x : ZMod p, psi p (c * x)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (psi_ne_one_of_ne_zero hp hc))

private lemma sum_psi_dot {p m : ℕ} [NeZero p] (hp : p.Prime) (w : Fin m → ZMod p) :
    (∑ x : Fin m → ZMod p, psi p (∑ j, w j * x j)) = if w = 0 then (p : ℂ) ^ m else 0 := by
  have hfact : (∑ x : Fin m → ZMod p, psi p (∑ j, w j * x j)) =
      ∏ j : Fin m, ∑ t : ZMod p, psi p (w j * t) := by
    calc (∑ x : Fin m → ZMod p, psi p (∑ j, w j * x j))
        = ∑ x : Fin m → ZMod p, ∏ j : Fin m, psi p (w j * x j) := by
          refine Finset.sum_congr rfl (fun x _ => psi_sum hp _ _)
      _ = ∏ j : Fin m, ∑ t : ZMod p, psi p (w j * t) :=
          (Fintype.prod_sum (fun j t => psi p (w j * t))).symm
  rw [hfact]
  by_cases hw : w = 0
  · subst hw
    simp [psi_zero]
  · simp only [hw, ↓reduceIte]
    have hex : ∃ j : Fin m, w j ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [sum_psi_mul hp, if_neg hj]

private lemma exists_nonempty_zero_sum_mod {p m k : ℕ} (hp : p.Prime)
    (a : Fin k → Fin m → ℤ) (hcov : CoversMod p a) :
    ∃ S : Finset (Fin k), S.Nonempty ∧ ∀ j, (∑ i ∈ S, (a i j : ZMod p)) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let v : Fin k → Fin m → ZMod p := fun i j => (a i j : ZMod p)
  have hprod_zero : ∀ x : Fin m → ZMod p,
      (∏ i : Fin k, (1 - psi p (∑ j, v i j * x j))) = 0 := by
    intro x
    rcases hcov x with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    change 1 - psi p (∑ j, (a i j : ZMod p) * x j) = 0
    rw [hi, psi_zero, sub_self]
  have hexpand : ∀ x : Fin m → ZMod p,
      (∏ i : Fin k, (1 - psi p (∑ j, v i j * x j))) =
        ∑ S : Finset (Fin k), (-1 : ℂ) ^ S.card * psi p (∑ j, (∑ i ∈ S, v i j) * x j) := by
    intro x
    have h1 : (∏ i : Fin k, (1 - psi p (∑ j, v i j * x j))) =
        ∏ i ∈ (Finset.univ : Finset (Fin k)), (1 + (-psi p (∑ j, v i j * x j))) := by
      refine Finset.prod_congr rfl (fun i _ => by ring)
    rw [h1, Finset.prod_one_add]
    have hpow : (Finset.univ : Finset (Fin k)).powerset =
        (Finset.univ : Finset (Finset (Fin k))) := by
      ext S
      simp
    rw [hpow]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.prod_neg, ← psi_sum hp]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul]
  have htot : (∑ S : Finset (Fin k),
      (-1 : ℂ) ^ S.card * (if (fun j => ∑ i ∈ S, v i j) = 0 then (p : ℂ) ^ m else 0)) = 0 := by
    have h0 : (∑ x : Fin m → ZMod p, ∏ i : Fin k, (1 - psi p (∑ j, v i j * x j))) = 0 := by
      simp [hprod_zero]
    calc (∑ S : Finset (Fin k),
            (-1 : ℂ) ^ S.card * (if (fun j => ∑ i ∈ S, v i j) = 0 then (p : ℂ) ^ m else 0))
        = ∑ S : Finset (Fin k),
            (-1 : ℂ) ^ S.card * (∑ x : Fin m → ZMod p, psi p (∑ j, (∑ i ∈ S, v i j) * x j)) := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [sum_psi_dot hp]
      _ = ∑ S : Finset (Fin k), ∑ x : Fin m → ZMod p,
            (-1 : ℂ) ^ S.card * psi p (∑ j, (∑ i ∈ S, v i j) * x j) := by
          refine Finset.sum_congr rfl (fun S _ => Finset.mul_sum _ _ _)
      _ = ∑ x : Fin m → ZMod p, ∑ S : Finset (Fin k),
            (-1 : ℂ) ^ S.card * psi p (∑ j, (∑ i ∈ S, v i j) * x j) := Finset.sum_comm
      _ = ∑ x : Fin m → ZMod p, ∏ i : Fin k, (1 - psi p (∑ j, v i j * x j)) := by
          refine Finset.sum_congr rfl (fun x _ => (hexpand x).symm)
      _ = 0 := h0
  by_contra hno
  push Not at hno
  have hcond : ∀ S : Finset (Fin k),
      ((fun j => ∑ i ∈ S, v i j) = 0) ↔ S = ∅ := by
    intro S
    constructor
    · intro hS
      by_contra hne
      rcases hno S (Finset.nonempty_iff_ne_empty.mpr hne) with ⟨j, hj⟩
      exact hj (congrFun hS j)
    · intro hS
      subst hS
      ext j
      simp
  have heval : (∑ S : Finset (Fin k),
      (-1 : ℂ) ^ S.card * (if (fun j => ∑ i ∈ S, v i j) = 0 then (p : ℂ) ^ m else 0)) =
      (p : ℂ) ^ m := by
    calc (∑ S : Finset (Fin k),
            (-1 : ℂ) ^ S.card * (if (fun j => ∑ i ∈ S, v i j) = 0 then (p : ℂ) ^ m else 0))
        = ∑ S : Finset (Fin k),
            if S = ∅ then (-1 : ℂ) ^ S.card * (p : ℂ) ^ m else 0 := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          by_cases hS : S = ∅
          · rw [if_pos ((hcond S).mpr hS), if_pos hS]
          · rw [if_neg (mt (hcond S).mp hS), if_neg hS, mul_zero]
      _ = (-1 : ℂ) ^ (∅ : Finset (Fin k)).card * (p : ℂ) ^ m := by
          simp
      _ = (p : ℂ) ^ m := by simp
  rw [heval] at htot
  exact pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero) htot

private lemma main_proof :
    ∀ {p m n k : ℕ}, p.Prime →
      ∀ (a : Fin k → Fin m → ℤ) (b : Fin k → Fin n → ℝ)
        (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
        (∀ i, b i = L (fun j => (a i j : ℝ))) →
        CoversMod p a → SubsetSumsInRange p a →
        ∃ S : Finset (Fin k), S.Nonempty ∧
          (∀ j, (∑ i ∈ S, a i j) = 0) ∧ (∑ i ∈ S, b i) = 0 := by
  intro p m n k hp a b L hb hcov hrange
  rcases exists_nonempty_zero_sum_mod hp a hcov with ⟨S, hSne, hSmod⟩
  have hSzero : ∀ j : Fin m, (∑ i ∈ S, a i j) = 0 := by
    intro j
    have hdvd : (p : ℤ) ∣ ∑ i ∈ S, a i j := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
      exact hSmod j
    have hupper : (∑ i ∈ S, a i j) < (p : ℤ) := by
      calc (∑ i ∈ S, a i j)
          ≤ ∑ i ∈ S, max (a i j) 0 := Finset.sum_le_sum (fun i _ => le_max_left _ _)
        _ ≤ ∑ i : Fin k, max (a i j) 0 :=
            Finset.sum_le_univ_sum_of_nonneg (fun i => le_max_right _ _)
        _ < (p : ℤ) := (hrange j).2
    have hlower : -(p : ℤ) < (∑ i ∈ S, a i j) := by
      have hmin_le : (∑ i : Fin k, min (a i j) 0) ≤ ∑ i ∈ S, min (a i j) 0 := by
        have hcomp : (∑ i ∈ Finset.univ \ S, min (a i j) 0) ≤ 0 :=
          Finset.sum_nonpos (fun i _ => min_le_right _ _)
        have hsplit : (∑ i ∈ Finset.univ \ S, min (a i j) 0) + (∑ i ∈ S, min (a i j) 0) =
            ∑ i : Fin k, min (a i j) 0 :=
          Finset.sum_sdiff (Finset.subset_univ S)
        linarith
      calc -(p : ℤ)
          < ∑ i : Fin k, min (a i j) 0 := (hrange j).1
        _ ≤ ∑ i ∈ S, min (a i j) 0 := hmin_le
        _ ≤ ∑ i ∈ S, a i j := Finset.sum_le_sum (fun i _ => min_le_left _ _)
    rcases hdvd with ⟨q, hq⟩
    have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hq0 : q = 0 := by nlinarith
    simp [hq, hq0]
  refine ⟨S, hSne, hSzero, ?_⟩
  have hsum_b : (∑ i ∈ S, b i) = L (∑ i ∈ S, fun j => (a i j : ℝ)) := by
    calc (∑ i ∈ S, b i)
        = ∑ i ∈ S, L (fun j => (a i j : ℝ)) := Finset.sum_congr rfl (fun i _ => hb i)
      _ = L (∑ i ∈ S, fun j => (a i j : ℝ)) := (map_sum L _ S).symm
  rw [hsum_b]
  have harg0 : (∑ i ∈ S, fun j : Fin m => (a i j : ℝ)) = 0 := by
    ext j
    simp [Finset.sum_apply, ← Int.cast_sum, hSzero j]
  rw [harg0, map_zero]

end OMA.S_mo_371218_Proof

theorem OMA.solution : type_of% @OMA.S_mo_371218.main :=
  OMA.S_mo_371218_Proof.main_proof

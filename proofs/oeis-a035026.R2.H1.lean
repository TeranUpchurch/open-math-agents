import OMAReductions.R_oeis_a035026_R2

/-!
# oeis-a035026.R2.H1: the tables over `n ≤ 496`

`a n` only looks at primality below `2 * 496 = 992`. Trial division by `m < 32` decides
primality below `1024` (`Nat.prime_def_le_sqrt`), and a kernel computation matches it against the
bitmask `M` of the primes below `1024`. So for `n ≤ 496`, `a n` equals the bitmask count `c n`.
A second kernel computation tabulates `min (c n) 31` as the base-32 digits of `T`. Since every
tabulated value is at most `30`, each fibre `{n ≤ 496 | a n = k}` equals
`{n ≤ 496 | digit n of T = k}`, and a last kernel computation reads both tables off `T`.
-/

namespace OMA.P_oeis_a035026_R2_H1

open OMA.S_oeis_a035026

/-- Bit `p` of `M` is set iff `p < 1024` is prime. -/
def M : ℕ := 28182220701789888395583957103943461995072211371276093773394817721037389106417790289438866172148017890126699187951566217096374886743849126609848603256611393349762448412894354026274823266364850803975048664927981519480733916067958742502208862794925131816984549797804572040263242686667790100524637178534164048044

/-- Base-32 digit `n` of `T` is `min (a n) 31`, for `1 ≤ n ≤ 496`. -/
def T : ℕ := 9677273400573379992914948761228976851872336289882644920850890802280284501131966417597644510215348499659038959782482954882305671452139634854143945151750966642343919482732392937520620857504798443878057638676637505402576201040248986769707725160082840592982874391738816925911742570045121634079385486054935998976262699250210933627132312263933000295918212680165812584477713665135468277214583157434147114038209752619970442217926194682802073144750776390840239468016329961878464842763257453699842942215528017975738207143263411325442538063019141435394816637877254068335644149635860974955018258383015851450619283383042782789700558632558716473796358905113036996420407561826031005714627440638853396512377274005528126557634776693978276017331272286621187230958592

/-- Trial division by `m < 32` decides primality below `1024`. -/
theorem prime_iff_trial {p : ℕ} (hp : p < 1024) :
    p.Prime ↔ 2 ≤ p ∧ ∀ m < 32, 2 ≤ m → m * m ≤ p → p % m ≠ 0 := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m _ hm2 hmm hmod =>
      h m hm2 (Nat.le_sqrt.mpr hmm) (Nat.dvd_of_mod_eq_zero hmod)⟩
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
    have hm32 : m < 32 := by nlinarith
    exact h m hm32 hm2 hmm (Nat.mod_eq_zero_of_dvd hdvd)

theorem trial_iff_M : ∀ p < 1024,
    ((2 ≤ p ∧ ∀ m < 32, 2 ≤ m → m * m ≤ p → p % m ≠ 0) ↔ M.testBit p = true) := by
  decide +kernel

theorem prime_iff_M {p : ℕ} (hp : p < 1024) : p.Prime ↔ M.testBit p = true :=
  (prime_iff_trial hp).trans (trial_iff_M p hp)

/-- `a` with primality read off the bitmask. -/
def c (n : ℕ) : ℕ :=
  ((Finset.Ico 1 (2 * n)).filter fun i => M.testBit i = true ∧ M.testBit (2 * n - i) = true).card

theorem a_eq_c {n : ℕ} (hn : n < 497) : a n = c n := by
  unfold a c
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_Ico] at hi
  rw [prime_iff_M (by omega), prime_iff_M (by omega)]

set_option maxRecDepth 100000 in
theorem c_tab : ∀ n < 497, 1 ≤ n → min (c n) 31 = T / 32 ^ n % 32 := by
  decide +kernel

theorem tab {n : ℕ} (h1 : 1 ≤ n) (h2 : n < 497) : min (a n) 31 = T / 32 ^ n % 32 := by
  rw [a_eq_c h2]
  exact c_tab n h2 h1

theorem filt (k : ℕ) (hk : k ≤ 30) :
    (Finset.Ico 1 497).filter (fun n => a n = k) =
      (Finset.Ico 1 497).filter (fun n => T / 32 ^ n % 32 = k) := by
  apply Finset.filter_congr
  intro n hn
  rw [Finset.mem_Ico] at hn
  rw [← tab hn.1 hn.2]
  rw [Nat.min_def]
  split_ifs <;> omega

set_option maxRecDepth 100000 in
theorem tables :
    (∀ i : Fin lastIndices.length,
      lastIndices[i] ∈ (Finset.Ico 1 497).filter (fun n => T / 32 ^ n % 32 = i.val) ∧
      ∀ n ∈ (Finset.Ico 1 497).filter (fun n => T / 32 ^ n % 32 = i.val), n ≤ lastIndices[i]) ∧
    (∀ i : Fin counts.length,
      ((Finset.Ico 1 497).filter (fun n => T / 32 ^ n % 32 = i.val)).card = counts[i]) := by
  decide +kernel

theorem h1 : OMA.R_oeis_a035026_R2.H1 := by
  obtain ⟨hA, hB⟩ := tables
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hi : i.val ≤ 30 := by
      have := i.isLt
      simp [lastIndices] at this
      omega
    rw [filt _ hi]
    exact hA i
  · have hi : i.val ≤ 30 := by
      have := i.isLt
      simp [counts] at this
      omega
    rw [filt _ hi]
    exact hB i

end OMA.P_oeis_a035026_R2_H1

theorem OMA.solution : OMA.R_oeis_a035026_R2.H1 :=
  OMA.P_oeis_a035026_R2_H1.h1

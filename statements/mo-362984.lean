import Mathlib

/-!
# Besov or Triebel-Lizorkin spaces versus Lorentz spaces

Source: https://mathoverflow.net/questions/362984
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* At the `0` order of derivatives and for a fixed integrability
  order `p`, the source considers the homogeneous Besov spaces
  `Ḃ⁰_{p,q}`, the homogeneous Triebel-Lizorkin spaces
  `Ḟ⁰_{p,q}` and the Lorentz spaces `L^{p,q}` (for `p ≥ 2` it
  displays the familiar chains
  `Ḃ⁰_{p,1} ⊂ Ḃ⁰_{p,2} ⊂ L^p = Ḟ⁰_{p,2} ⊂ Ḟ⁰_{p,p} = Ḃ⁰_{p,p}
  ⊂ Ḃ⁰_{p,∞}` and
  `L^{p,1} ⊂ L^{p,2} ⊂ L^p = L^{p,p} ⊂ L^{p,∞}`), and asks: is
  there any embedding from one setting into the other one
  (except the trivial embeddings on/from `L^p`)? The MathOverflow
  page has no answers, but a comment points to the answer at
  MathOverflow's sister site (Mathematics Stack Exchange question
  3654495, answered by Liding Yao citing Seeger-Trebels,
  "Embeddings for spaces of Lorentz-Sobolev type",
  arXiv:1801.10570). The main statement below is exactly that
  characterization, at smoothness `0` and fixed integrability
  `p` (`1 < p < ∞`): for `0 < q, r ≤ ∞`,
  `Ḃ⁰_{p,q} ↪ L^{p,r}` iff (`p ≠ 2` and `p ≤ r` and
  `q ≤ min(p,2)`) or (`p = 2` and `p ≤ r` and `q ≤ min(p,r)`);
  `L^{p,r} ↪ Ḃ⁰_{p,q}` iff (`p ≠ 2` and `r ≤ p` and
  `q ≥ max(p,2)`) or (`p = 2` and `r ≤ p` and `q ≥ max(p,r)`);
  and, since `L^{p,r} = F_{(p,r),2}⁰` in Triebel-Lorentz notation
  and `F_{(p,r₀),q₀}⁰ ↪ F_{(p,r₁),q₁}⁰` iff `r₀ ≤ r₁` and
  `q₀ ≤ q₁`, `Ḟ⁰_{p,q} ↪ L^{p,r}` iff `p ≤ r` and `q ≤ 2`, and
  `L^{p,r} ↪ Ḟ⁰_{p,q}` iff `r ≤ p` and `2 ≤ q`. This submission
  is STATEMENT-ONLY, per the verified-proof standard: no proof
  is claimed, because the characterization is the embedding
  theory of Seeger-Trebels (Littlewood-Paley multiplier theory
  for Lorentz-Sobolev type spaces), which Mathlib does not
  contain (Mathlib has no Besov, Triebel-Lizorkin or Lorentz
  spaces; see below for the definitions used here).
* Encoding of Besov/Triebel-Lizorkin: following the merged
  statement `statements/mo-401914.lean`, a Littlewood-Paley
  system on `EuclideanSpace ℝ (Fin n)` is a pair of Schwartz
  symbols (low/high frequency) with compact support in a ball /
  annulus and the dyadic partition identity
  `low ξ + ∑' j, high (2^{-j} • ξ) = 1`. Dyadic blocks of a
  tempered distribution `u` are its Fourier multipliers by the
  scaled symbols, evaluated by convolution with the inverse
  Fourier transform of the scaled symbol. The homogeneous
  `Ḃ⁰_{p,q}` quasi-norm is the `ℓ^q` sum (`q < ∞`) resp.
  supremum (`q = ∞`) of the `L^p` norms of the dyadic blocks;
  the homogeneous `Ḟ⁰_{p,q}` quasi-norm is the `L^p` norm of
  the pointwise `ℓ^q` sum resp. supremum of the blocks.
  Membership also imposes the homogeneous low-frequency
  condition that the `L^∞` norms of the low blocks of `u` tend
  to `0`. The statement is quantified over all such systems
  `L`; the usual independence of the resulting spaces and
  embedding properties from the chosen system is part of the
  cited characterization.
* Encoding of Lorentz: `L^{p,r}` is represented by measurable
  functions `f` on Euclidean space with finite distribution
  quasi-norm: for `r = ∞` the weak quasi-norm
  `sup_a a · μ{|f| > a}^{1/p}` (as in `statements/mo-264811.lean`),
  and for `r < ∞` the distribution integral
  `(∫₀^∞ λ^{r-1} μ{|f| > λ}^{r/p} dλ)^{1/r}`, which is the
  standard rearrangement Lorentz quasi-norm up to the constant
  factor `r/p` (irrelevant for the existence of an embedding
  constant below). A tempered distribution has a Lorentz
  representative when it agrees with such an `f` against all
  compactly supported Schwartz test functions.
* Embeddings are continuous embeddings: there is a constant
  `C > 0` such that the target quasi-norm of the image is at
  most `C` times the source quasi-norm, with representatives
  identified as above.
-/

namespace OMA.S_mo_362984

open MeasureTheory Filter
open scoped SchwartzMap FourierTransform ENNReal NNReal Topology

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Distribution (n : ℕ) := TemperedDistribution (Space n) ℂ

structure LittlewoodPaley (n : ℕ) where
  low : SchwartzMap (Space n) ℂ
  high : SchwartzMap (Space n) ℂ
  low_support : ∃ b : ℝ, 0 < b ∧ tsupport (low : Space n → ℂ) ⊆ Metric.closedBall 0 b
  high_support : ∃ a b : ℝ, 0 < a ∧ a < b ∧
    tsupport (high : Space n → ℂ) ⊆ {ξ | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b}
  partition : ∀ ξ : Space n, low ξ + (∑' j : ℕ, high ((2 : ℝ) ^ (-(j : ℤ)) • ξ)) = 1

/-- The function with Fourier multiplier symbol ξ ↦ m (a • ξ) applied to u. -/
def multiplierValues {n : ℕ} (m : SchwartzMap (Space n) ℂ)
    (hm : HasCompactSupport (m : Space n → ℂ)) (a : ℝ) (ha : a ≠ 0)
    (u : Distribution n) (x : Space n) : ℂ :=
  let scaled := (hm.comp_smul ha).toSchwartzMap
    (m.smooth'.comp (by fun_prop))
  let kernel := 𝓕⁻ scaled
  let reflected := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.neg ℝ : Space n ≃L[ℝ] Space n) kernel
  u (reflected.compSubConstCLM ℂ x)

def lowBlock {n : ℕ} (L : LittlewoodPaley n) (k : ℕ) (u : Distribution n) :
    Space n → ℂ :=
  multiplierValues L.low
    (by
      obtain ⟨b, _, hb⟩ := L.low_support
      exact (isCompact_closedBall 0 b).of_isClosed_subset (isClosed_tsupport _) hb)
    ((2 : ℝ) ^ k) (by positivity) u

def dyadicBlock {n : ℕ} (L : LittlewoodPaley n) (j : ℤ) (u : Distribution n) :
    Space n → ℂ :=
  multiplierValues L.high
    (by
      obtain ⟨a, b, _, _, hb⟩ := L.high_support
      exact (isCompact_closedBall 0 b).of_isClosed_subset (isClosed_tsupport _)
        (fun ξ hξ => by simpa [Metric.mem_closedBall, dist_zero_right] using (hb hξ).2))
    ((2 : ℝ) ^ (-j)) (by positivity) u

/-- The homogeneous Besov quasi-norm `Ḃ⁰_{p,q}` of a distribution:
the `ℓ^q` sum, resp. supremum for `q = ∞`, of the `L^p` norms of
its dyadic blocks. -/
def besovNorm0 {n : ℕ} (L : LittlewoodPaley n) (p q : ℝ≥0∞)
    (u : Distribution n) : ℝ≥0∞ :=
  if q = ⊤ then ⨆ j : ℤ, eLpNorm (dyadicBlock L j u) p volume
  else (∑' j : ℤ, (eLpNorm (dyadicBlock L j u) p volume) ^ q.toReal) ^ (1 / q.toReal)

/-- The homogeneous Triebel-Lizorkin quasi-norm `Ḟ⁰_{p,q}` of a
distribution: the `L^p` norm of the pointwise `ℓ^q` sum, resp.
supremum for `q = ∞`, of its dyadic blocks. -/
def triebelNorm0 {n : ℕ} (L : LittlewoodPaley n) (p q : ℝ≥0∞)
    (u : Distribution n) : ℝ≥0∞ :=
  if q = ⊤ then
    eLpNorm (fun x => ⨆ j : ℤ, ‖dyadicBlock L j u x‖ₑ) p volume
  else
    eLpNorm (fun x => (∑' j : ℤ, ‖dyadicBlock L j u x‖ₑ ^ q.toReal) ^ (1 / q.toReal)) p volume

/-- Membership in the homogeneous Besov space `Ḃ⁰_{p,q}`:
finite quasi-norm and vanishing low-frequency blocks. -/
def MemBesov0 {n : ℕ} (L : LittlewoodPaley n) (p q : ℝ≥0∞)
    (u : Distribution n) : Prop :=
  Tendsto (fun k : ℕ => eLpNorm (lowBlock L k u) ∞ volume) atTop (𝓝 0) ∧
    besovNorm0 L p q u < ∞

/-- Membership in the homogeneous Triebel-Lizorkin space
`Ḟ⁰_{p,q}`: finite quasi-norm and vanishing low-frequency
blocks. -/
def MemTriebel0 {n : ℕ} (L : LittlewoodPaley n) (p q : ℝ≥0∞)
    (u : Distribution n) : Prop :=
  Tendsto (fun k : ℕ => eLpNorm (lowBlock L k u) ∞ volume) atTop (𝓝 0) ∧
    triebelNorm0 L p q u < ∞

/-- The Lorentz distribution quasi-norm `L^{p,r}` of a measurable
function: the weak quasi-norm for `r = ∞`, and the distribution
integral (the rearrangement quasi-norm up to a constant factor
depending only on `p, r`) for `r < ∞`. -/
noncomputable def lorentzNorm0 {n : ℕ} (p r : ℝ≥0∞) (f : Space n → ℂ) : ℝ≥0∞ :=
  if r = ⊤ then
    ⨆ a : ℝ≥0∞, a * (volume {x : Space n | a < ‖f x‖ₑ}) ^ (1 / p.toReal)
  else
    (∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (r.toReal - 1)) *
        (volume {x : Space n | ENNReal.ofReal t < ‖f x‖ₑ}) ^ (r.toReal / p.toReal)) ^ (1 / r.toReal)

/-- A distribution has an `L^{p,r}` representative `f` when `f`
is measurable with finite Lorentz quasi-norm and agrees with
the distribution against all compactly supported Schwartz test
functions. -/
def HasLorentzRepresentative {n : ℕ} (p r : ℝ≥0∞) (u : Distribution n) : Prop :=
  ∃ f : Space n → ℂ, Measurable f ∧ lorentzNorm0 p r f < ∞ ∧
    ∀ g : SchwartzMap (Space n) ℂ, HasCompactSupport (g : Space n → ℂ) →
      u g = ∫ x, f x * g x

/-- Continuous embedding `Ḃ⁰_{p,q} ↪ L^{p,r}`. -/
def BesovEmbedsLorentz {n : ℕ} (L : LittlewoodPaley n) (p q r : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : Distribution n, MemBesov0 L p q u →
    ∃ f : Space n → ℂ, Measurable f ∧ lorentzNorm0 p r f < ∞ ∧
      lorentzNorm0 p r f ≤ ENNReal.ofReal C * besovNorm0 L p q u ∧
      ∀ g : SchwartzMap (Space n) ℂ, HasCompactSupport (g : Space n → ℂ) →
        u g = ∫ x, f x * g x

/-- Continuous embedding `L^{p,r} ↪ Ḃ⁰_{p,q}`. -/
def LorentzEmbedsBesov {n : ℕ} (L : LittlewoodPaley n) (p q r : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (u : Distribution n) (f : Space n → ℂ),
    Measurable f → lorentzNorm0 p r f < ∞ →
    (∀ g : SchwartzMap (Space n) ℂ, HasCompactSupport (g : Space n → ℂ) →
      u g = ∫ x, f x * g x) →
    MemBesov0 L p q u ∧
      besovNorm0 L p q u ≤ ENNReal.ofReal C * lorentzNorm0 p r f

/-- Continuous embedding `Ḟ⁰_{p,q} ↪ L^{p,r}`. -/
def TriebelEmbedsLorentz {n : ℕ} (L : LittlewoodPaley n) (p q r : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : Distribution n, MemTriebel0 L p q u →
    ∃ f : Space n → ℂ, Measurable f ∧ lorentzNorm0 p r f < ∞ ∧
      lorentzNorm0 p r f ≤ ENNReal.ofReal C * triebelNorm0 L p q u ∧
      ∀ g : SchwartzMap (Space n) ℂ, HasCompactSupport (g : Space n → ℂ) →
        u g = ∫ x, f x * g x

/-- Continuous embedding `L^{p,r} ↪ Ḟ⁰_{p,q}`. -/
def LorentzEmbedsTriebel {n : ℕ} (L : LittlewoodPaley n) (p q r : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (u : Distribution n) (f : Space n → ℂ),
    Measurable f → lorentzNorm0 p r f < ∞ →
    (∀ g : SchwartzMap (Space n) ℂ, HasCompactSupport (g : Space n → ℂ) →
      u g = ∫ x, f x * g x) →
    MemTriebel0 L p q u ∧
      triebelNorm0 L p q u ≤ ENNReal.ofReal C * lorentzNorm0 p r f

/-- Besov/Triebel-Lizorkin versus Lorentz embeddings at smoothness
`0`: the Seeger-Trebels characterization cited in the header.
For `1 < p < ∞` and `0 < q, r ≤ ∞`, `Ḃ⁰_{p,q}` embeds into
`L^{p,r}` iff (`p ≠ 2`, `p ≤ r`, `q ≤ min(p,2)`) or (`p = 2`,
`p ≤ r`, `q ≤ min(p,r)`); `L^{p,r}` embeds into `Ḃ⁰_{p,q}` iff
(`p ≠ 2`, `r ≤ p`, `q ≥ max(p,2)`) or (`p = 2`, `r ≤ p`,
`q ≥ max(p,r)`); `Ḟ⁰_{p,q}` embeds into `L^{p,r}` iff
`p ≤ r` and `q ≤ 2`; and `L^{p,r}` embeds into `Ḟ⁰_{p,q}` iff
`r ≤ p` and `2 ≤ q`. -/
theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (L : LittlewoodPaley n) (p q r : ℝ≥0∞),
      1 < p → p < ⊤ → 0 < q → 0 < r →
      (BesovEmbedsLorentz L p q r ↔
        ((p ≠ 2 ∧ p ≤ r ∧ q ≤ p ⊓ 2) ∨ (p = 2 ∧ p ≤ r ∧ q ≤ p ⊓ r))) ∧
      (LorentzEmbedsBesov L p q r ↔
        ((p ≠ 2 ∧ r ≤ p ∧ p ⊔ 2 ≤ q) ∨ (p = 2 ∧ r ≤ p ∧ p ⊔ r ≤ q))) ∧
      (TriebelEmbedsLorentz L p q r ↔ (p ≤ r ∧ q ≤ 2)) ∧
      (LorentzEmbedsTriebel L p q r ↔ (r ≤ p ∧ 2 ≤ q)) := by
  sorry

end

end OMA.S_mo_362984

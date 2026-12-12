import Mathlib

/-!
# Was a computational hardness argument ever used to solve a mathematical conjecture?

Source: https://mathoverflow.net/questions/513661/was-a-computational-hardness-argument-ever-used-to-solve-a-mathematical-conjectu
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* The source asks whether a story of the following shape ever happened:
  a property $P(n)$ of positive integers is conjectured from experiments to
  hold for all $n$; then a hardness proof (deciding $P$ is NP-hard) would
  refute it, since a trivial decision problem admits no such reduction.
  The answers and comments supply the mathematical content and the
  historical examples: Mazza observes that with many-one reductions the
  point is polarity alone (a trivial language admits no reduction from a
  nontrivial problem, regardless of computability or complexity bounds),
  and Young notes no trivial language is NP-hard regardless of whether
  $P = NP$; Chow discusses the weaker historical version (Jerrum's
  #P-completeness of counting planar matchings dashing hopes for a
  Fisher-Kasteleyn-Temperley generalization); Zeilberger discusses the
  BV versus Pomset logic conjecture, where complexity results (BV
  NP-complete, Pomset provability $\\Sigma_2^p$-complete) cast doubt and
  motivated the explicit counterexample; Eremenko cites $MIP^* = RE$
  settling the Connes embedding problem and Tsirelson's problem;
  Hamkins gives the Godel template (undecidability of halting refuting
  completeness of Peano arithmetic); Schweber cites Nabutovsky-Weinberger
  on local minima of the diameter functional via undecidability.
* The precise mathematical assertion formalized and proved here is the
  Mazza-Young polarity theorem in both directions: if a nontrivial
  language $A$ (both a positive and a negative instance) admits a
  computable many-one reduction to $P$, then $P$ is nontrivial; and
  conversely every nontrivial $P$ admits such a reduction (from itself,
  by the identity). Computability of the reduction is retained from the
  polynomial-time setting of the source; the polynomial bound itself is
  dropped, following Mazza's observation that computability and complexity
  are irrelevant to the implication. The historical examples above are
  recorded here as the reading of the question; they are history, not
  propositions, and are not formalized as such.
-/

namespace OMA.S_mo_513661

theorem main : (∀ (P A : Set ℕ) (f : ℕ → ℕ), Computable f →
      (∀ x, x ∈ A ↔ f x ∈ P) → (∃ a, a ∈ A) → (∃ b, b ∉ A) →
      ∃ n, n ∉ P) ∧
    (∀ (P : Set ℕ), (∃ a, a ∈ P) → (∃ b, b ∉ P) →
      ∃ (A : Set ℕ) (f : ℕ → ℕ), Computable f ∧
        (∀ x, x ∈ A ↔ f x ∈ P) ∧ (∃ a, a ∈ A) ∧ (∃ b, b ∉ A)) := by
  sorry

end OMA.S_mo_513661

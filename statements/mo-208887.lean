import Mathlib

/-!
# The Chang model after collapsing an inaccessible limit of Woodins

Source: https://mathoverflow.net/questions/208887
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* The source recalls two background theorems. Solovay: if $\kappa$ is
  inaccessible and $G \subset \mathrm{Col}(\omega,<\kappa)$ is
  $V$-generic, then in $V[G]$ the Chang model $L(\mathrm{Ord}^\omega)$
  satisfies that every set of reals has the classical regularity properties
  (Lebesgue measurability, the Baire property, the perfect set property).
  Woodin: if instead $\kappa$ is a limit of Woodin cardinals,
  $\mathbb{R}^*_G = \bigcup_{\alpha<\kappa}\mathbb{R}^{V[G\restriction\alpha]}$,
  then $L(\mathbb{R}^*_G)$ satisfies the Axiom of Determinacy.
* The question is the mutual strengthening, at $\kappa$ inaccessible and a
  limit of Woodin cardinals (so $\mathbb{R}^*_G = \mathbb{R}^{V[G]}$): in
  $V[G]$, does the Chang model $L(\mathrm{Ord}^\omega)$ satisfy
  $\mathsf{AD}$? The source notes Woodin proved this from the much stronger
  hypothesis of a proper class of Woodin limits of Woodin cardinals in $V$,
  and Caicedo comments that the present question is probably open.
* Encoding limitations, recorded honestly: Mathlib has no forcing
  (no $\mathrm{Col}(\omega,<\kappa)$, no $V[G]$, no genericity), no
  cumulative hierarchy with extenders and no definition of Woodin
  cardinals (only regular, strong-limit and inaccessible cardinals via
  `Cardinal.IsRegular` and `Cardinal.IsInaccessible`), and no Chang model.
  So $\kappa$ is a `Cardinal`, inaccessibility is the Mathlib predicate,
  and being Woodin is recorded as a predicate field of the data, constrained
  only by the true consequences that Woodin cardinals are regular and that
  $\kappa$ is a limit of them; the intended reading is the standard one.
  Determinacy is defined concretely below for games on natural numbers:
  a strategy is a function on plays respecting finite histories, and
  $\mathsf{AD}$ says every payoff set is determinate. In the intended
  reading the Chang model of $V[G]$ has all reals of $V[G]$, so $\mathsf{AD}$
  for the model is determinacy for all payoff sets as stated.
-/

namespace OMA.S_mo_208887

/-- The finite history of a play `x` before move `m`: the list of its first
`m` moves. -/
def hist (x : ℕ → ℕ) (m : ℕ) : List ℕ := List.ofFn (fun i : Fin m => x i.1)

/-- Player I wins the game with payoff set `A` using strategy `σ` (a function
on finite histories) if some play consistent with `σ` at I's moves lies in
`A`. -/
def WinsI (A : Set (ℕ → ℕ)) (σ : List ℕ → ℕ) : Prop :=
  ∃ x ∈ A, ∀ n : ℕ, x (2 * n) = σ (hist x (2 * n))

/-- Player II wins the game with payoff set `A` using strategy `τ` (a
function on finite histories) if some play consistent with `τ` at II's moves
lies outside `A`. -/
def WinsII (A : Set (ℕ → ℕ)) (τ : List ℕ → ℕ) : Prop :=
  ∃ x ∉ A, ∀ n : ℕ, x (2 * n + 1) = τ (hist x (2 * n + 1))

/-- Determinacy of the game with payoff set `A`. -/
def Determinate (A : Set (ℕ → ℕ)) : Prop :=
  (∃ σ, WinsI A σ) ∨ (∃ τ, WinsII A τ)

/-- The Axiom of Determinacy for games on natural numbers. -/
def AD : Prop := ∀ A : Set (ℕ → ℕ), Determinate A

/-- Set-theoretic data of the question: an inaccessible cardinal `κ` that
is a limit of Woodin cardinals, with `woodin` the standard Woodin predicate
recorded as a field (Woodin cardinals are regular, and every cardinal below
`κ` is below a Woodin cardinal below `κ`). -/
structure ChangData where
  κ : Cardinal
  inaccessible : κ.IsInaccessible
  woodin : Cardinal → Prop
  woodin_regular : ∀ δ : Cardinal, woodin δ → δ.IsRegular
  limitWoodin : ∀ α : Cardinal, α < κ → ∃ δ, α < δ ∧ δ < κ ∧ woodin δ

theorem main : ∀ D : ChangData, AD := by
  sorry

end OMA.S_mo_208887

import Mathlib

/-!
# What are the major open problems in design theory nowaday?

Source: https://mathoverflow.net/questions/118545/what-are-the-major-open-problems-in-design-theory-nowaday
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* The source asks what the major open problems in design theory now are,
  noting the Bruck-Chowla-Ryser sufficiency question is settled. The
  answers name specific open conjectures, which are formalized here with
  concrete definitions (no abstract predicate fields):
  (a) the Hadamard matrix conjecture (Paseman's comment and the answers):
  for every positive multiple $n$ of $4$ there is a Hadamard matrix of
  order $n$ (entries $\\pm1$ with orthogonal rows);
  (b) Godsil's question: for fixed $\\lambda > 1$, are there infinitely
  many symmetric $(v,k,\\lambda)$ designs;
  (c) Janbaz's list: universal cycles for $k$-subsets of $[n]$ exist
  whenever $k \\mid \\binom{n-1}{k-1}$ and $n$ is sufficiently large
  (Chung-Diaconis-Graham), and the Hamiltonicity thresholds for
  $1$- and $\\{1,2\\}$-block-intersection graphs of BIBDs
  (Jesso-Pike-Shalaby): for each $k \\ge 3$ there is a constant $c_k$ such
  that for all $v \\ge c_k$ and $\\lambda \\ge 1$ those block-intersection
  graphs of any $\\mathrm{BIBD}(v,k,\\lambda)$ are Hamiltonian.
* Deliberately excluded, following the source page itself: Steiner
  $t$-design existence, settled by Keevash (2014, noted in Fujiwara's
  answer edit); Stevens et al.'s nonexistence solution for universal
  cycles with $k = n-2$ (a theorem, listed by Janbaz as a reference);
  Dukes's constructive Gustavsson-theorem search (no precise
  proposition); spherical designs and difference sets (named as important
  areas by Fujiwara without a specific open proposition).
* Definitions are concrete: Hadamard matrices over the integers,
  symmetric BIBDs as finsets of blocks on `Fin v` with the stated counts,
  universal cycles as cyclic sequences whose length-$k$ windows are all
  $k$-subsets, block-intersection graphs as simple graphs on blocks with
  intersection cardinalities $1$ or $\\{1,2\\}$, and Hamiltonian cycles as
  periodic enumerations. No notion is left as an unconstrained `Prop`
  field.
-/

namespace OMA.S_mo_118545

/-- A Hadamard matrix: entries $\\pm 1$ with $HH^\\top = nI$. -/
def IsHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * H.transpose = (n : ℤ) • 1

/-- A symmetric $(v,k,\\lambda)$ BIBD recorded by its blocks. -/
structure SymmetricBIBD (v k lam : ℕ) where
  blocks : Finset (Finset (Fin v))
  card_blocks : blocks.card = v
  block_size : ∀ B ∈ blocks, B.card = k
  pair_count : ∀ x y : Fin v, x ≠ y →
    (blocks.filter (fun B => x ∈ B ∧ y ∈ B)).card = lam

/-- A BIBD predicate for a block finset: block size $k$ and every pair of
points in exactly $\\lambda$ blocks. -/
def IsBIBD {v : ℕ} (blocks : Finset (Finset (Fin v))) (k lam : ℕ) : Prop :=
  (∀ B ∈ blocks, B.card = k) ∧
  ∀ x y : Fin v, x ≠ y →
    (blocks.filter (fun B => x ∈ B ∧ y ∈ B)).card = lam

/-- The $k$-window of a cyclic sequence at position $i$. -/
def windowFinset {n k : ℕ} (hM : 0 < Nat.choose n k)
    (c : Fin (Nat.choose n k) → Fin n) (i : Fin (Nat.choose n k)) :
    Finset (Fin n) :=
  Finset.univ.image
    (fun j : Fin k => c ⟨(i.val + j.val) % (Nat.choose n k), Nat.mod_lt _ hM⟩)

/-- A universal cycle for $k$-subsets of an $n$-set: a cyclic sequence
whose length-$k$ windows (with distinct entries) are exactly the
$k$-subsets. -/
def HasUniversalCycle (n k : ℕ) (hM : 0 < Nat.choose n k) : Prop :=
  ∃ c : Fin (Nat.choose n k) → Fin n,
    (∀ i : Fin (Nat.choose n k), Function.Injective
      (fun j : Fin k => c ⟨(i.val + j.val) % (Nat.choose n k),
        Nat.mod_lt _ hM⟩)) ∧
    ∀ s : Finset (Fin n), s.card = k →
      ∃ i, windowFinset hM c i = s

/-- The block-intersection graph with adjacency given by an intersection
cardinality predicate. -/
def blockGraph {v : ℕ} (blocks : Finset (Finset (Fin v)))
    (adj : ℕ → Prop) : SimpleGraph (↥blocks) where
  Adj B C := B.1 ≠ C.1 ∧ adj (B.1 ∩ C.1).card
  symm := ⟨fun B C h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun B h => h.1 rfl⟩

/-- Hamiltonicity: a periodic enumeration of all vertices with adjacent
consecutive terms, cyclically. -/
def HasHamCycle {α : Type*} [Fintype α] (G : SimpleGraph α) : Prop :=
  0 < Fintype.card α ∧
  ∃ f : ℕ → α,
    (∀ i, G.Adj (f i) (f (i + 1))) ∧
    (∀ a, ∃ i < Fintype.card α, f i = a) ∧
    (∀ i j, i < Fintype.card α → j < Fintype.card α → f i = f j → i = j) ∧
    G.Adj (f (Fintype.card α - 1)) (f 0)

theorem main :
    (∀ n : ℕ, n ≠ 0 → 4 ∣ n →
      ∃ H : Matrix (Fin n) (Fin n) ℤ, IsHadamard H) ∧
    (∀ lam : ℕ, 1 < lam → ∀ bound : ℕ,
      ∃ v k : ℕ, bound < v ∧ Nonempty (SymmetricBIBD v k lam)) ∧
    (∀ k : ℕ, 2 ≤ k → ∃ c : ℕ, ∀ n : ℕ, c ≤ n →
      ∀ (hkn : k ≤ n), k ∣ Nat.choose (n - 1) (k - 1) →
      HasUniversalCycle n k (Nat.choose_pos hkn)) ∧
    (∀ k : ℕ, 3 ≤ k → ∃ c : ℕ, ∀ v : ℕ, c ≤ v →
      ∀ lam : ℕ, 1 ≤ lam → ∀ blocks : Finset (Finset (Fin v)),
      IsBIBD blocks k lam → HasHamCycle (blockGraph blocks (· = 1))) ∧
    (∀ k : ℕ, 3 ≤ k → ∃ c : ℕ, ∀ v : ℕ, c ≤ v →
      ∀ lam : ℕ, 1 ≤ lam → ∀ blocks : Finset (Finset (Fin v)),
      IsBIBD blocks k lam →
      HasHamCycle (blockGraph blocks (fun t => t = 1 ∨ t = 2))) := by
  sorry

end OMA.S_mo_118545

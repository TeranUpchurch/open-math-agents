import OMAStatements.S_mo_485811

-- Problem: What graphs can arise as 1-skeletons of ABSTRACT polytopes?
-- Upstream: formal-conjectures statements/mo-485811.lean:0 (declaration OMA.S_mo_485811.main)
-- Credit: @TeranUpchurch (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_485811_Proof

open OMA.S_mo_485811

universe u

/-! ### Basic cardinality helpers -/

private lemma card_one_iff_exists_unique {α : Type*} [Finite α] :
    Nat.card α = 1 ↔ ∃ a : α, ∀ b : α, b = a := by
  classical
  haveI : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]

private lemma card_two_iff_exists_pair {α : Type*} [Finite α] :
    Nat.card α = 2 ↔ ∃ a b : α, a ≠ b ∧ ∀ c : α, c = a ∨ c = b := by
  classical
  haveI : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro h
    obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp h
    refine ⟨a, b, hab, fun c => ?_⟩
    have hc : c ∈ ({a, b} : Finset α) := by
      rw [← huniv]
      exact Finset.mem_univ c
    simpa using hc
  · rintro ⟨a, b, hab, hall⟩
    have huniv : (Finset.univ : Finset α) = {a, b} := by
      ext c
      simp [hall c]
    rw [← Finset.card_univ, huniv, Finset.card_pair hab]

private lemma exists_unique_other_of_card_two {α : Type*} [Finite α]
    (hcard : Nat.card α = 2) (a : α) :
    ∃! b : α, b ≠ a := by
  rcases card_two_iff_exists_pair.mp hcard with ⟨x, y, hxy, hall⟩
  rcases hall a with rfl | rfl
  · refine ⟨y, hxy.symm, fun c hc => (hall c).resolve_left hc⟩
  · refine ⟨x, hxy, fun c hc => (hall c).resolve_right hc⟩

private lemma card_diff_insert_eq_one {α : Type*} [Finite α] {S : Set α} {a b : α}
    (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    Nat.card {x : α // x ∈ insert a S ∧ x ∉ insert b S} = 1 := by
  apply card_one_iff_exists_unique.mpr
  refine ⟨⟨a, Set.mem_insert a S, fun h => by
    rcases Set.mem_insert_iff.mp h with rfl | hS
    · exact hab rfl
    · exact ha hS⟩, fun ⟨x, hx1, hx2⟩ => Subtype.ext ?_⟩
  rcases Set.mem_insert_iff.mp hx1 with rfl | hxS
  · rfl
  · exact (hx2 (Set.mem_insert_of_mem b hxS)).elim

private lemma adjacentFlags_insert_swap {α : Type*} [Finite α] {S : Set α} {a b : α}
    (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    AdjacentFlags (insert a S) (insert b S) :=
  ⟨card_diff_insert_eq_one ha hb hab, card_diff_insert_eq_one hb ha hab.symm⟩

private lemma adjacentFlags_insert_common {α : Type*} [Finite α] {C D : Set α} {z : α}
    (hC : z ∉ C) (hD : z ∉ D) (hadj : AdjacentFlags C D) :
    AdjacentFlags (insert z C) (insert z D) := by
  have heq1 : {x : α // x ∈ insert z C ∧ x ∉ insert z D} ≃ {x : α // x ∈ C ∧ x ∉ D} :=
    { toFun := fun ⟨x, hx1, hx2⟩ =>
        ⟨x, (Set.mem_insert_iff.mp hx1).resolve_left (fun h => hx2 (h ▸ Set.mem_insert z D)),
          fun h => hx2 (Set.mem_insert_of_mem z h)⟩
      invFun := fun ⟨x, hx1, hx2⟩ =>
        ⟨x, Set.mem_insert_of_mem z hx1, fun h => by
          rcases Set.mem_insert_iff.mp h with rfl | h'
          · exact hC hx1
          · exact hx2 h'⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have heq2 : {x : α // x ∈ insert z D ∧ x ∉ insert z C} ≃ {x : α // x ∈ D ∧ x ∉ C} :=
    { toFun := fun ⟨x, hx1, hx2⟩ =>
        ⟨x, (Set.mem_insert_iff.mp hx1).resolve_left (fun h => hx2 (h ▸ Set.mem_insert z C)),
          fun h => hx2 (Set.mem_insert_of_mem z h)⟩
      invFun := fun ⟨x, hx1, hx2⟩ =>
        ⟨x, Set.mem_insert_of_mem z hx1, fun h => by
          rcases Set.mem_insert_iff.mp h with rfl | h'
          · exact hD hx1
          · exact hx2 h'⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  exact ⟨(Nat.card_congr heq1).trans hadj.1, (Nat.card_congr heq2).trans hadj.2⟩

/-! ### General properties of finite abstract polytopes -/

section AbstractPolytope

variable {P : Type*} [Finite P] [PartialOrder P] [OrderBot P] [OrderTop P]
variable {r : P → ℕ} {d : ℕ}

private lemma ap_r_bot (hP : IsAbstractPolytope r d) : r ⊥ = 0 := hP.1
private lemma ap_r_top (hP : IsAbstractPolytope r d) : r ⊤ = d + 1 := hP.2.1
private lemma ap_strictMono (hP : IsAbstractPolytope r d) : StrictMono r := hP.2.2.1
private lemma ap_covBy (hP : IsAbstractPolytope r d) : ∀ a b : P, a ⋖ b → r b = r a + 1 :=
  hP.2.2.2.1
private lemma ap_diamond (hP : IsAbstractPolytope r d) :
    ∀ a b : P, a ≤ b → r b = r a + 2 → Nat.card {x : P // a < x ∧ x < b} = 2 :=
  hP.2.2.2.2.1
private lemma ap_connected (hP : IsAbstractPolytope r d) :
    ∀ a b : P, a ≤ b →
      ∀ C D : {F : Set P // IsSectionFlag a b F},
        Relation.ReflTransGen (fun E F : {F : Set P // IsSectionFlag a b F} =>
          AdjacentFlags E.val F.val) C D :=
  hP.2.2.2.2.2

private lemma ap_rank_eq_zero_iff (hP : IsAbstractPolytope r d) (x : P) :
    r x = 0 ↔ x = ⊥ := by
  constructor
  · intro h
    by_contra hne
    have hlt : ⊥ < x := lt_of_le_of_ne bot_le (Ne.symm hne)
    have hr := ap_strictMono hP hlt
    rw [ap_r_bot hP, h] at hr
    omega
  · rintro rfl
    exact ap_r_bot hP

private lemma ap_rank_eq_top_iff (hP : IsAbstractPolytope r d) (x : P) :
    r x = d + 1 ↔ x = ⊤ := by
  constructor
  · intro h
    by_contra hne
    have hlt : x < ⊤ := lt_of_le_of_ne le_top hne
    have hr := ap_strictMono hP hlt
    rw [ap_r_top hP, h] at hr
    omega
  · rintro rfl
    exact ap_r_top hP

private lemma ap_exists_covBy_of_lt (hP : IsAbstractPolytope r d) {a b : P} (hab : a < b) :
    ∃ c : P, a ⋖ c ∧ c ≤ b := by
  classical
  haveI : Fintype P := Fintype.ofFinite P
  let S : Finset P := Finset.univ.filter (fun x => a < x ∧ x ≤ b)
  have hSne : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab, le_rfl⟩⟩
  obtain ⟨c, hcS, hcmin⟩ := Finset.exists_min_image S r hSne
  rcases (Finset.mem_filter.mp hcS).2 with ⟨hac, hcb⟩
  refine ⟨c, ⟨hac, fun z haz hzc => ?_⟩, hcb⟩
  have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, haz, hzc.le.trans hcb⟩
  have hle : r c ≤ r z := hcmin z hzS
  have hlt : r z < r c := ap_strictMono hP hzc
  omega

private lemma ap_exists_between_of_rank_lt (hP : IsAbstractPolytope r d) {a b : P}
    (hab : a < b) (hr : r a + 1 < r b) :
    ∃ c : P, a < c ∧ c < b ∧ r c = r a + 1 := by
  obtain ⟨c, hcov, hcb⟩ := ap_exists_covBy_of_lt hP hab
  have hrc : r c = r a + 1 := ap_covBy hP a c hcov
  have hne : c ≠ b := by
    intro heq
    rw [heq] at hrc
    omega
  exact ⟨c, hcov.lt, lt_of_le_of_ne hcb hne, hrc⟩

private lemma exists_sectionFlag_superset {a b : P} {C : Set P}
    (hC : IsSectionChain a b C) :
    ∃ D : Set P, IsSectionFlag a b D ∧ C ⊆ D := by
  classical
  haveI : Fintype P := Fintype.ofFinite P
  let rem (S : Set P) : ℕ := Fintype.card P - (Finset.univ.filter (· ∈ S)).card
  have haux : ∀ n : ℕ, ∀ S : Set P, IsSectionChain a b S → rem S = n →
      ∃ D : Set P, IsSectionFlag a b D ∧ S ⊆ D := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hS hrem
      by_cases hmax : ∀ D : Set P, IsSectionChain a b D → S ⊆ D → D = S
      · exact ⟨S, ⟨hS, hmax⟩, subset_rfl⟩
      · push Not at hmax
        rcases hmax with ⟨D, hD, hSD, hne⟩
        have hss : Finset.univ.filter (· ∈ S) ⊂ Finset.univ.filter (· ∈ D) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heq => hne ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hSD (Finset.mem_filter.mp hx).2⟩
          · ext x
            have hx : x ∈ Finset.univ.filter (· ∈ S) ↔ x ∈ Finset.univ.filter (· ∈ D) := by
              rw [heq]
            simpa using hx.symm
        have hlt_card : (Finset.univ.filter (· ∈ S)).card < (Finset.univ.filter (· ∈ D)).card :=
          Finset.card_lt_card hss
        have hle_univ : (Finset.univ.filter (· ∈ D)).card ≤ Fintype.card P :=
          Finset.card_le_univ _
        have hrem_lt : rem D < n := by
          dsimp only [rem] at hrem ⊢
          omega
        obtain ⟨E, hE, hDE⟩ := ih (rem D) hrem_lt D hD rfl
        exact ⟨E, hE, hSD.trans hDE⟩
  exact haux (rem C) C hC rfl

private lemma isChain_empty {α : Type*} {r : α → α → Prop} : IsChain r (∅ : Set α) := by
  intro x hx
  cases hx

private lemma isChain_singleton {α : Type*} {r : α → α → Prop} (a : α) : IsChain r ({a} : Set α) := by
  intro x hx y hy hxy
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy] at hxy
  exact (hxy rfl).elim

private lemma ap_sectionFlag_exists_unique_rank (hP : IsAbstractPolytope r d)
    {a b : P} (hab : a ≤ b) {C : Set P} (hC : IsSectionFlag a b C)
    (k : ℕ) (hk1 : r a < k) (hk2 : k < r b) :
    ∃! x : P, x ∈ C ∧ r x = k := by
  classical
  haveI : Fintype P := Fintype.ofFinite P
  have huniq : ∀ x y : P, x ∈ C → y ∈ C → r x = r y → x = y := by
    intro x y hx hy hxy
    by_contra hne
    rcases hC.1.2 hx hy hne with hlt | hlt
    · have := ap_strictMono hP (lt_of_le_of_ne hlt hne)
      omega
    · have := ap_strictMono hP (lt_of_le_of_ne hlt (Ne.symm hne))
      omega
  have hex : ∃ x : P, x ∈ C ∧ r x = k := by
    let L : Finset P := Finset.univ.filter (fun x => (x = a ∨ x ∈ C) ∧ r x < k)
    let U : Finset P := Finset.univ.filter (fun x => (x = b ∨ x ∈ C) ∧ k ≤ r x)
    have hLne : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Or.inl rfl, hk1⟩⟩
    have hUne : U.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, Or.inl rfl, hk2.le⟩⟩
    obtain ⟨u, huL, humax⟩ := Finset.exists_max_image L r hLne
    obtain ⟨v, hvU, hvmin⟩ := Finset.exists_min_image U r hUne
    rcases (Finset.mem_filter.mp huL).2 with ⟨huC, hru⟩
    rcases (Finset.mem_filter.mp hvU).2 with ⟨hvC, hrv⟩
    have hcomp : ∀ x y : P, (x = a ∨ x = b ∨ x ∈ C) → (y = a ∨ y = b ∨ y ∈ C) → x ≤ y ∨ y ≤ x := by
      intro x y hx hy
      rcases hx with rfl | rfl | hxC
      · rcases hy with rfl | rfl | hyC
        · exact Or.inl le_rfl
        · exact Or.inl hab
        · exact Or.inl (hC.1.1 hyC).1.le
      · rcases hy with rfl | rfl | hyC
        · exact Or.inr hab
        · exact Or.inl le_rfl
        · exact Or.inr (hC.1.1 hyC).2.le
      · rcases hy with rfl | rfl | hyC
        · exact Or.inr (hC.1.1 hxC).1.le
        · exact Or.inl (hC.1.1 hxC).2.le
        · by_cases hxy : x = y
          · subst hxy; exact Or.inl le_rfl
          · exact hC.1.2 hxC hyC hxy
    have huv : u < v := by
      have hne : u ≠ v := by intro h; rw [h] at hru; omega
      have h1 : u = a ∨ u = b ∨ u ∈ C := by
        rcases huC with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      have h2 : v = a ∨ v = b ∨ v ∈ C := by
        rcases hvC with rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      rcases hcomp u v h1 h2 with hle | hle
      · exact lt_of_le_of_ne hle hne
      · have := ap_strictMono hP (lt_of_le_of_ne hle (Ne.symm hne))
        omega
    by_cases hvk : r v = k
    · rcases hvC with rfl | hvC'
      · omega
      · exact ⟨v, hvC', hvk⟩
    · have hru_lt : r u + 1 < r v := by omega
      obtain ⟨c, huc, hcv, _⟩ := ap_exists_between_of_rank_lt hP huv hru_lt
      have hac : a < c := by
        rcases huC with rfl | huC'
        · exact huc
        · exact (hC.1.1 huC').1.trans huc
      have hcb : c < b := by
        rcases hvC with rfl | hvC'
        · exact hcv
        · exact hcv.trans (hC.1.1 hvC').2
      have hcnotC : c ∉ C := by
        intro hcC
        by_cases hck : r c < k
        · have hcL : c ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ c, Or.inr hcC, hck⟩
          have hle := humax c hcL
          have hlt := ap_strictMono hP huc
          omega
        · have hcU : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ c, Or.inr hcC, by omega⟩
          have hle := hvmin c hcU
          have hlt := ap_strictMono hP hcv
          omega
      have hchain : IsSectionChain a b (insert c C) := by
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hxC
          · exact ⟨hac, hcb⟩
          · exact hC.1.1 hxC
        · intro x hx y hy hxy
          rcases Set.mem_insert_iff.mp hx with rfl | hxC
          · rcases Set.mem_insert_iff.mp hy with rfl | hyC
            · exact (hxy rfl).elim
            · by_cases hyk : r y < k
              · have hyL : y ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ y, Or.inr hyC, hyk⟩
                have hle_r := humax y hyL
                have h1 : y = a ∨ y = b ∨ y ∈ C := Or.inr (Or.inr hyC)
                have h2 : u = a ∨ u = b ∨ u ∈ C := by
                  rcases huC with rfl | h
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr h)
                have hyu : y ≤ u := by
                  rcases hcomp y u h1 h2 with hle | hle
                  · exact hle
                  · by_cases heq : u = y
                    · exact heq.symm.le
                    · have := ap_strictMono hP (lt_of_le_of_ne hle heq)
                      omega
                exact Or.inr (hyu.trans huc.le)
              · have hyU : y ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ y, Or.inr hyC, by omega⟩
                have hle_r := hvmin y hyU
                have h1 : v = a ∨ v = b ∨ v ∈ C := by
                  rcases hvC with rfl | h
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr h)
                have h2 : y = a ∨ y = b ∨ y ∈ C := Or.inr (Or.inr hyC)
                have hvy : v ≤ y := by
                  rcases hcomp v y h1 h2 with hle | hle
                  · exact hle
                  · by_cases heq : y = v
                    · exact heq.symm.le
                    · have := ap_strictMono hP (lt_of_le_of_ne hle heq)
                      omega
                exact Or.inl (hcv.le.trans hvy)
          · rcases Set.mem_insert_iff.mp hy with rfl | hyC
            · by_cases hxk : r x < k
              · have hxL : x ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Or.inr hxC, hxk⟩
                have hle_r := humax x hxL
                have h1 : x = a ∨ x = b ∨ x ∈ C := Or.inr (Or.inr hxC)
                have h2 : u = a ∨ u = b ∨ u ∈ C := by
                  rcases huC with rfl | h
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr h)
                have hxu : x ≤ u := by
                  rcases hcomp x u h1 h2 with hle | hle
                  · exact hle
                  · by_cases heq : u = x
                    · exact heq.symm.le
                    · have := ap_strictMono hP (lt_of_le_of_ne hle heq)
                      omega
                exact Or.inl (hxu.trans huc.le)
              · have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Or.inr hxC, by omega⟩
                have hle_r := hvmin x hxU
                have h1 : v = a ∨ v = b ∨ v ∈ C := by
                  rcases hvC with rfl | h
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr h)
                have h2 : x = a ∨ x = b ∨ x ∈ C := Or.inr (Or.inr hxC)
                have hvx : v ≤ x := by
                  rcases hcomp v x h1 h2 with hle | hle
                  · exact hle
                  · by_cases heq : x = v
                    · exact heq.symm.le
                    · have := ap_strictMono hP (lt_of_le_of_ne hle heq)
                      omega
                exact Or.inr (hcv.le.trans hvx)
            · exact hC.1.2 hxC hyC hxy
      have heq := hC.2 (insert c C) hchain (Set.subset_insert c C)
      have hcC : c ∈ C := by rw [← heq]; exact Set.mem_insert c C
      exact (hcnotC hcC).elim
  rcases hex with ⟨x, hxC, hrx⟩
  exact ⟨x, ⟨hxC, hrx⟩, fun y ⟨hyC, hry⟩ => huniq y x hyC hxC (hry.trans hrx.symm)⟩

private lemma ap_sectionFlag_lt_of_rank_lt (hP : IsAbstractPolytope r d)
    {a b : P} {C : Set P} (hC : IsSectionFlag a b C)
    {x y : P} (hx : x ∈ C) (hy : y ∈ C) (hr : r x < r y) :
    x < y := by
  have hne : x ≠ y := by intro h; subst h; omega
  rcases hC.1.2 hx hy hne with hle | hle
  · exact lt_of_le_of_ne hle hne
  · have := ap_strictMono hP (lt_of_le_of_ne hle (Ne.symm hne))
    omega

private lemma ap_adjacentFlags_unique_rank_diff (hP : IsAbstractPolytope r d)
    {a b : P} (hab : a ≤ b) {C D : Set P}
    (hC : IsSectionFlag a b C) (hD : IsSectionFlag a b D) (hadj : AdjacentFlags C D) :
    ∃ k : ℕ, r a < k ∧ k < r b ∧
      (∀ x ∈ C, ∀ y ∈ D, r x = r y → r x ≠ k → x = y) ∧
      (∃ x ∈ C, ∃ y ∈ D, r x = k ∧ r y = k ∧ x ≠ y) := by
  rcases card_one_iff_exists_unique.mp hadj.1 with ⟨⟨xC, hxCC, hxCnD⟩, huniqC⟩
  have hka : r a < r xC := ap_strictMono hP (hC.1.1 hxCC).1
  have hkb : r xC < r b := ap_strictMono hP (hC.1.1 hxCC).2
  obtain ⟨yD, ⟨hyDD, hryD⟩, _⟩ := ap_sectionFlag_exists_unique_rank hP hab hD (r xC) hka hkb
  have hne : xC ≠ yD := by
    intro h
    subst h
    exact hxCnD hyDD
  refine ⟨r xC, hka, hkb, ?_, ⟨xC, hxCC, yD, hyDD, rfl, hryD, hne⟩⟩
  intro x hxC y hyD hrxy hrne
  have hxD : x ∈ D := by
    by_contra hxnD
    have heq : (⟨x, hxC, hxnD⟩ : {z : P // z ∈ C ∧ z ∉ D}) = ⟨xC, hxCC, hxCnD⟩ :=
      huniqC ⟨x, hxC, hxnD⟩
    have hx_eq : x = xC := congrArg Subtype.val heq
    exact hrne (congrArg r hx_eq)
  have hka' : r a < r x := ap_strictMono hP (hC.1.1 hxC).1
  have hkb' : r x < r b := ap_strictMono hP (hC.1.1 hxC).2
  obtain ⟨z, _, hzuniq⟩ := ap_sectionFlag_exists_unique_rank hP hab hD (r x) hka' hkb'
  exact (hzuniq x ⟨hxD, rfl⟩).trans (hzuniq y ⟨hyD, hrxy.symm⟩).symm

end AbstractPolytope

/-! ### Polygon index arithmetic and avoiding-vertex paths -/

private def prevIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private lemma nextIndex_prevIndex {k : ℕ} (i : Fin k) : nextIndex (prevIndex i) = i := by
  ext
  simp only [nextIndex, prevIndex]
  have hi : i.val < k := i.isLt
  have hk : 0 < k := Nat.zero_lt_of_lt hi
  by_cases h0 : i.val = 0
  · simp [h0, Nat.sub_add_cancel hk]
  · have h1 : (i.val + k - 1) % k = i.val - 1 := by
      have hrew : i.val + k - 1 = (i.val - 1) + k := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private lemma prevIndex_nextIndex {k : ℕ} (i : Fin k) : prevIndex (nextIndex i) = i := by
  ext
  simp only [nextIndex, prevIndex]
  have hi : i.val < k := i.isLt
  have hk : 0 < k := Nat.zero_lt_of_lt hi
  by_cases hlast : i.val + 1 = k
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : i.val + 1 < k := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hrew : i.val + 1 + k - 1 = i.val + k := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma nextIndex_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : nextIndex i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextIndex] at hv
  have hi : i.val < k := i.isLt
  by_cases hlast : i.val + 1 = k
  · rw [hlast, Nat.mod_self] at hv
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega

private lemma nextIndex_ne_prevIndex {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    nextIndex i ≠ prevIndex i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextIndex, prevIndex] at hv
  have hi : i.val < k := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at hv
    rw [zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · by_cases hlast : i.val + 1 = k
    · rw [hlast, Nat.mod_self] at hv
      have hrew : i.val + k - 1 = (i.val - 1) + k := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv
      have hrew : i.val + k - 1 = (i.val - 1) + k := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
      omega

private lemma nextIndex_iterate_val {k : ℕ} (i : Fin k) (t : ℕ) :
    ((nextIndex^[t]) i).val = (i.val + t) % k := by
  induction t with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', nextIndex]
    simp only [ih]
    rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma polygon_avoid_vertex {V : Type*} {G : SimpleGraph V} (F : Polygon G)
    {v a b : V} (ha : UsesEdge F v a) (hb : UsesEdge F v b)
    (hav : a ≠ v) (hbv : b ≠ v) :
    (G.induce {w | w ≠ v}).Reachable ⟨a, hav⟩ ⟨b, hbv⟩ := by
  have hL : 3 ≤ F.length := F.length_ge
  have hnb : ∀ u : V, UsesEdge F v u →
      ∃ m : Fin F.length, F.vertex m = v ∧
        (u = F.vertex (nextIndex m) ∨ u = F.vertex (prevIndex m)) := by
    intro u hu
    rcases hu with ⟨i, ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩⟩
    · exact ⟨i, hi1, Or.inl hi2.symm⟩
    · refine ⟨nextIndex i, hi2, Or.inr ?_⟩
      rw [prevIndex_nextIndex, hi1]
  rcases hnb a ha with ⟨m, hm, ha_case⟩
  rcases hnb b hb with ⟨m', hm', hb_case⟩
  have hmm' : m' = m := F.vertex.injective (hm'.trans hm.symm)
  subst m'
  have hstep_ne : ∀ t : ℕ, 1 ≤ t → t ≤ F.length - 1 →
      F.vertex ((nextIndex^[t]) m) ≠ v := by
    intro t ht1 ht2 heq
    have hidx : (nextIndex^[t]) m = m := F.vertex.injective (heq.trans hm.symm)
    have hv := congrArg Fin.val hidx
    rw [nextIndex_iterate_val] at hv
    have hm_lt : m.val < F.length := m.isLt
    by_cases hsum : m.val + t < F.length
    · rw [Nat.mod_eq_of_lt hsum] at hv
      omega
    · have hlt2 : m.val + t - F.length < F.length := by omega
      have hmod : (m.val + t) % F.length = m.val + t - F.length := by
        have hrew : m.val + t = (m.val + t - F.length) + F.length := by omega
        conv_lhs => rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod] at hv
      omega
  have hchain : ∀ t : ℕ, (ht1 : 1 ≤ t) → (ht2 : t ≤ F.length - 1) →
      (G.induce {w | w ≠ v}).Reachable
        ⟨F.vertex ((nextIndex^[1]) m), hstep_ne 1 le_rfl (by omega)⟩
        ⟨F.vertex ((nextIndex^[t]) m), hstep_ne t ht1 ht2⟩ := by
    intro t
    induction t with
    | zero => intro ht1; omega
    | succ t ih =>
      intro ht1 ht2
      by_cases ht0 : t = 0
      · subst ht0
        exact SimpleGraph.Reachable.refl _
      · have hprev := ih (by omega) (by omega)
        have hadj : (G.induce {w | w ≠ v}).Adj
            ⟨F.vertex ((nextIndex^[t]) m), hstep_ne t (by omega) (by omega)⟩
            ⟨F.vertex ((nextIndex^[t + 1]) m), hstep_ne (t + 1) ht1 ht2⟩ := by
          change G.Adj (F.vertex ((nextIndex^[t]) m)) (F.vertex ((nextIndex^[t + 1]) m))
          rw [Function.iterate_succ_apply']
          exact F.edge ((nextIndex^[t]) m)
        exact hprev.trans hadj.reachable
  have h1_eq : (nextIndex^[1]) m = nextIndex m := rfl
  have hlast_eq : (nextIndex^[F.length - 1]) m = prevIndex m := by
    ext
    rw [nextIndex_iterate_val]
    simp only [prevIndex]
    have hrew : m.val + (F.length - 1) = m.val + F.length - 1 := by omega
    rw [hrew]
  have hnext_prev :
      (G.induce {w | w ≠ v}).Reachable
        ⟨F.vertex (nextIndex m), h1_eq ▸ hstep_ne 1 le_rfl (by omega)⟩
        ⟨F.vertex (prevIndex m), hlast_eq ▸ hstep_ne (F.length - 1) (by omega) le_rfl⟩ := by
    have h := hchain (F.length - 1) (by omega) le_rfl
    convert h using 2
    · exact congrArg F.vertex h1_eq.symm
    · exact congrArg F.vertex hlast_eq.symm
  rcases ha_case with rfl | rfl <;> rcases hb_case with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact hnext_prev
  · exact hnext_prev.symm
  · exact SimpleGraph.Reachable.refl _

/-! ### Dihedral construction of a Polygon from a rank-3 face -/

section Rank3Polygon

variable {V : Type u} {G : SimpleGraph V}
variable {P : Type u} [Finite P] [PartialOrder P] [OrderBot P] [OrderTop P]
variable {r : P → ℕ} {d : ℕ} {e : V ≃ {x : P // r x = 1}}

private lemma edge_has_two_vertices (hP : IsAbstractPolytope r d)
    {ed : P} (hed : r ed = 2) {v : V} (hv : (e v).val ≤ ed) :
    ∃! w : V, w ≠ v ∧ (e w).val ≤ ed := by
  have hlt_v : (e v).val < ed := by
    have hne : (e v).val ≠ ed := by intro h; have := (e v).prop; rw [h, hed] at this; omega
    exact lt_of_le_of_ne hv hne
  have hbot_v : ⊥ < (e v).val := by
    have hne : (e v).val ≠ ⊥ := by
      intro h; have := (e v).prop; rw [h, ap_r_bot hP] at this; omega
    exact lt_of_le_of_ne bot_le (Ne.symm hne)
  have hcard : Nat.card {x : P // ⊥ < x ∧ x < ed} = 2 :=
    ap_diamond hP ⊥ ed bot_le (by rw [ap_r_bot hP, hed])
  obtain ⟨⟨x', hx'bot, hx'ed⟩, hne', huniq'⟩ :=
    exists_unique_other_of_card_two hcard ⟨(e v).val, hbot_v, hlt_v⟩
  have hrx' : r x' = 1 := by
    have h1 := ap_strictMono hP hx'bot
    have h2 := ap_strictMono hP hx'ed
    rw [ap_r_bot hP] at h1
    omega
  let w : V := e.symm ⟨x', hrx'⟩
  have hew : (e w).val = x' := by simp [w]
  have hwv : w ≠ v := by
    intro h
    apply hne'
    apply Subtype.ext
    change x' = (e v).val
    rw [← hew, h]
  refine ⟨w, ⟨hwv, hew ▸ hx'ed.le⟩, fun u ⟨huv, hued⟩ => ?_⟩
  have hu_lt : (e u).val < ed := by
    have hne : (e u).val ≠ ed := by intro h; have := (e u).prop; rw [h, hed] at this; omega
    exact lt_of_le_of_ne hued hne
  have hu_bot : ⊥ < (e u).val := by
    have hne : (e u).val ≠ ⊥ := by
      intro h; have := (e u).prop; rw [h, ap_r_bot hP] at this; omega
    exact lt_of_le_of_ne bot_le (Ne.symm hne)
  have hu_ne : (⟨(e u).val, hu_bot, hu_lt⟩ : {x : P // ⊥ < x ∧ x < ed}) ≠
      ⟨(e v).val, hbot_v, hlt_v⟩ := by
    intro h
    apply huv
    apply e.injective
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  have heq := huniq' ⟨(e u).val, hu_bot, hu_lt⟩ hu_ne
  apply e.injective
  apply Subtype.ext
  exact (congrArg Subtype.val heq).trans hew.symm

private lemma vertex_face_has_two_edges (hP : IsAbstractPolytope r d)
    {f : P} (hf : r f = 3) {v : V} {ed : P}
    (hed : r ed = 2) (hved : (e v).val ≤ ed) (hedf : ed ≤ f) :
    ∃! ed' : P, ed' ≠ ed ∧ r ed' = 2 ∧ (e v).val < ed' ∧ ed' < f := by
  have hlt_v : (e v).val < ed := by
    have hne : (e v).val ≠ ed := by intro h; have := (e v).prop; rw [h, hed] at this; omega
    exact lt_of_le_of_ne hved hne
  have hlt_f : ed < f := by
    have hne : ed ≠ f := by intro h; rw [h, hf] at hed; omega
    exact lt_of_le_of_ne hedf hne
  have hcard : Nat.card {x : P // (e v).val < x ∧ x < f} = 2 :=
    ap_diamond hP (e v).val f (hlt_v.trans hlt_f).le (by rw [(e v).prop, hf])
  obtain ⟨⟨ed', hed'v, hed'f⟩, hne', huniq'⟩ :=
    exists_unique_other_of_card_two hcard ⟨ed, hlt_v, hlt_f⟩
  have hred' : r ed' = 2 := by
    have h1 := ap_strictMono hP hed'v
    have h2 := ap_strictMono hP hed'f
    rw [(e v).prop] at h1
    omega
  refine ⟨ed', ⟨fun h => hne' (Subtype.ext h), hred', hed'v, hed'f⟩, fun z ⟨hzne, _, hzv, hzf⟩ => ?_⟩
  have hz_ne : (⟨z, hzv, hzf⟩ : {x : P // (e v).val < x ∧ x < f}) ≠ ⟨ed, hlt_v, hlt_f⟩ :=
    fun h => hzne (congrArg Subtype.val h)
  exact congrArg Subtype.val (huniq' ⟨z, hzv, hzf⟩ hz_ne)

private lemma rank3_face_polygon (hP : IsAbstractPolytope r d)
    (hadj : ∀ v w : V, G.Adj v w ↔ v ≠ w ∧ ∃ ed : P, r ed = 2 ∧ (e v).val ≤ ed ∧ (e w).val ≤ ed)
    (huniq_ed : ∀ f1 f2 : P, r f1 = 2 → r f2 = 2 →
      (∀ v : V, (e v).val ≤ f1 ↔ (e v).val ≤ f2) → f1 = f2)
    (f : P) (hf : r f = 3) :
    ∃ poly : Polygon G,
      ∀ x y : V, UsesEdge poly x y ↔
        x ≠ y ∧ ∃ ed : P, r ed = 2 ∧ (e x).val ≤ ed ∧ (e y).val ≤ ed ∧ ed < f := by
  classical
  let FaceFlag := {z : V × {ed : P // r ed = 2 ∧ ed < f} // (e z.1).val < z.2.val}
  have : Finite V := Finite.of_equiv _ e.symm
  have : Finite FaceFlag := Subtype.finite
  have hbot_lt_f : ⊥ < f := by
    have hne : ⊥ ≠ f := by intro h; rw [← h, ap_r_bot hP] at hf; omega
    exact lt_of_le_of_ne bot_le hne
  let toSet : FaceFlag → Set P := fun z => {(e z.1.1).val, z.1.2.val}
  have toSet_flag : ∀ z : FaceFlag, IsSectionFlag ⊥ f (toSet z) := by
    intro z
    have hbot_v : ⊥ < (e z.1.1).val := by
      have hne : (e z.1.1).val ≠ ⊥ := by
        intro h; have := (e z.1.1).prop; rw [h, ap_r_bot hP] at this; omega
      exact lt_of_le_of_ne bot_le (Ne.symm hne)
    have hchain : IsSectionChain ⊥ f (toSet z) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases hx with rfl | rfl
        · exact ⟨hbot_v, z.2.trans z.1.2.prop.2⟩
        · exact ⟨hbot_v.trans z.2, z.1.2.prop.2⟩
      · intro x hx y hy hxy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact Or.inl z.2.le
        · exact Or.inr z.2.le
        · exact (hxy rfl).elim
    refine ⟨hchain, fun D hD hsub => ?_⟩
    apply Set.Subset.antisymm _ hsub
    intro x hxD
    have h1 := ap_strictMono hP (hD.1 hxD).1
    have h2 := ap_strictMono hP (hD.1 hxD).2
    rw [ap_r_bot hP] at h1
    have hrx : r x = 1 ∨ r x = 2 := by omega
    rcases hrx with hr1 | hr2
    · have hvD : (e z.1.1).val ∈ D := hsub (Set.mem_insert _ _)
      by_cases hxeq : x = (e z.1.1).val
      · subst hxeq; exact Set.mem_insert _ _
      · rcases hD.2 hxD hvD hxeq with hle | hle
        · have := ap_strictMono hP (lt_of_le_of_ne hle hxeq); rw [(e z.1.1).prop] at this; omega
        · have := ap_strictMono hP (lt_of_le_of_ne hle (Ne.symm hxeq)); rw [(e z.1.1).prop] at this; omega
    · have hedD : z.1.2.val ∈ D := hsub (Set.mem_insert_of_mem _ rfl)
      by_cases hxeq : x = z.1.2.val
      · subst hxeq; exact Set.mem_insert_of_mem _ rfl
      · rcases hD.2 hxD hedD hxeq with hle | hle
        · have := ap_strictMono hP (lt_of_le_of_ne hle hxeq); rw [z.1.2.prop.1] at this; omega
        · have := ap_strictMono hP (lt_of_le_of_ne hle (Ne.symm hxeq)); rw [z.1.2.prop.1] at this; omega
  have fromSet : ∀ C : Set P, IsSectionFlag ⊥ f C → ∃ z : FaceFlag, toSet z = C := by
    intro C hC
    obtain ⟨vP, ⟨hvC, hrv⟩, _⟩ :=
      ap_sectionFlag_exists_unique_rank hP bot_le hC 1 (by rw [ap_r_bot hP]; omega) (by omega)
    obtain ⟨ed, ⟨hedC, hred⟩, _⟩ :=
      ap_sectionFlag_exists_unique_rank hP bot_le hC 2 (by rw [ap_r_bot hP]; omega) (by omega)
    have hved : vP < ed := ap_sectionFlag_lt_of_rank_lt hP hC hvC hedC (by omega)
    let v : V := e.symm ⟨vP, hrv⟩
    have hev : (e v).val = vP := by simp [v]
    let z : FaceFlag := ⟨(v, ⟨ed, hred, (hC.1.1 hedC).2⟩), hev.symm ▸ hved⟩
    refine ⟨z, ?_⟩
    have hsub : toSet z ⊆ C := by
      intro x hx
      rcases hx with rfl | rfl
      · simpa [z, hev] using hvC
      · exact hedC
    exact (toSet_flag z).2 C hC.1 hsub |>.symm
  have hne_flag : Nonempty FaceFlag := by
    obtain ⟨C, hC, _⟩ := exists_sectionFlag_superset (a := ⊥) (b := f) (C := ∅)
      ⟨Set.empty_subset _, isChain_empty⟩
    obtain ⟨z, _⟩ := fromSet C hC
    exact ⟨z⟩
  -- Define flipV and flipE
  let flipV : FaceFlag → FaceFlag := fun z =>
    let h := edge_has_two_vertices (e := e) hP z.1.2.prop.1 z.2.le
    let w := Classical.choose h
    have hw := (Classical.choose_spec h).1
    have hlt : (e w).val < z.1.2.val := by
      have hne : (e w).val ≠ z.1.2.val := by
        intro heq; have := (e w).prop; rw [heq, z.1.2.prop.1] at this; omega
      exact lt_of_le_of_ne hw.2 hne
    ⟨(w, z.1.2), hlt⟩
  let flipE : FaceFlag → FaceFlag := fun z =>
    let h := vertex_face_has_two_edges (e := e) hP hf z.1.2.prop.1 z.2.le z.1.2.prop.2.le
    let ed' := Classical.choose h
    have hed' := (Classical.choose_spec h).1
    ⟨(z.1.1, ⟨ed', hed'.2.1, hed'.2.2.2⟩), hed'.2.2.1⟩
  have hflipV_edge : ∀ z : FaceFlag, (flipV z).1.2 = z.1.2 := fun _ => rfl
  have hflipV_ne : ∀ z : FaceFlag, (flipV z).1.1 ≠ z.1.1 := fun z =>
    (Classical.choose_spec (edge_has_two_vertices (e := e) hP z.1.2.prop.1 z.2.le)).1.1
  have hflipV_uniq : ∀ z w : FaceFlag, w.1.2 = z.1.2 → w.1.1 ≠ z.1.1 → w = flipV z := by
    intro z w hwe hwne
    have hspec := Classical.choose_spec (edge_has_two_vertices (e := e) hP z.1.2.prop.1 z.2.le)
    have hv_eq : w.1.1 = (flipV z).1.1 := hspec.2 w.1.1 ⟨hwne, hwe ▸ w.2.le⟩
    exact Subtype.ext (Prod.ext hv_eq hwe)
  have hflipV_invol : ∀ z : FaceFlag, flipV (flipV z) = z := fun z =>
    (hflipV_uniq (flipV z) z rfl (Ne.symm (hflipV_ne z))).symm
  have hflipE_vert : ∀ z : FaceFlag, (flipE z).1.1 = z.1.1 := fun _ => rfl
  have hflipE_ne : ∀ z : FaceFlag, (flipE z).1.2 ≠ z.1.2 := fun z h =>
    (Classical.choose_spec
      (vertex_face_has_two_edges (e := e) hP hf z.1.2.prop.1 z.2.le z.1.2.prop.2.le)).1.1
      (congrArg Subtype.val h)
  have hflipE_uniq : ∀ z w : FaceFlag, w.1.1 = z.1.1 → w.1.2 ≠ z.1.2 → w = flipE z := by
    intro z w hwv hwne
    have hspec := Classical.choose_spec
      (vertex_face_has_two_edges (e := e) hP hf z.1.2.prop.1 z.2.le z.1.2.prop.2.le)
    have hed_eq : w.1.2.val = (flipE z).1.2.val :=
      hspec.2 w.1.2.val ⟨fun h => hwne (Subtype.ext h), w.1.2.prop.1, hwv ▸ w.2, w.1.2.prop.2⟩
    exact Subtype.ext (Prod.ext hwv (Subtype.ext hed_eq))
  have hflipE_invol : ∀ z : FaceFlag, flipE (flipE z) = z := fun z =>
    (hflipE_uniq (flipE z) z rfl (Ne.symm (hflipE_ne z))).symm
  have hadj_cases : ∀ z w : FaceFlag, AdjacentFlags (toSet z) (toSet w) →
      w = flipV z ∨ w = flipE z := by
    intro z w hadj_zw
    obtain ⟨k, hk1, hk2, hsame, ⟨x, hx, y, hy, hrx, hry, hxy⟩⟩ :=
      ap_adjacentFlags_unique_rank_diff hP bot_le (toSet_flag z) (toSet_flag w) hadj_zw
    rw [ap_r_bot hP] at hk1
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · left
      have hwe : w.1.2 = z.1.2 := by
        apply Subtype.ext
        exact (hsame z.1.2.val (Set.mem_insert_of_mem _ rfl) w.1.2.val
          (Set.mem_insert_of_mem _ rfl) (z.1.2.prop.1.trans w.1.2.prop.1.symm)
          (by rw [z.1.2.prop.1]; omega)).symm
      have hwv : w.1.1 ≠ z.1.1 := by
        intro heq
        have hx' : x = (e z.1.1).val := by
          rcases hx with rfl | rfl
          · rfl
          · rw [z.1.2.prop.1] at hrx; omega
        have hy' : y = (e w.1.1).val := by
          rcases hy with rfl | rfl
          · rfl
          · rw [w.1.2.prop.1] at hry; omega
        exact hxy (by rw [hx', hy', heq])
      exact hflipV_uniq z w hwe hwv
    · right
      have hwv : w.1.1 = z.1.1 := by
        apply e.injective
        apply Subtype.ext
        exact (hsame (e z.1.1).val (Set.mem_insert _ _) (e w.1.1).val
          (Set.mem_insert _ _) ((e z.1.1).prop.trans (e w.1.1).prop.symm)
          (by rw [(e z.1.1).prop]; omega)).symm
      have hwe : w.1.2 ≠ z.1.2 := by
        intro heq
        have hx' : x = z.1.2.val := by
          rcases hx with rfl | rfl
          · rw [(e z.1.1).prop] at hrx; omega
          · rfl
        have hy' : y = w.1.2.val := by
          rcases hy with rfl | rfl
          · rw [(e w.1.1).prop] at hry; omega
          · rfl
        exact hxy (by rw [hx', hy', heq])
      exact hflipE_uniq z w hwv hwe
  -- Dihedral step = flipE ∘ flipV
  let step : FaceFlag → FaceFlag := fun z => flipE (flipV z)
  let stepInv : FaceFlag → FaceFlag := fun z => flipV (flipE z)
  have hstep_inv : ∀ z : FaceFlag, stepInv (step z) = z := fun z => by
    simp [step, stepInv, hflipE_invol, hflipV_invol]
  have hinv_step : ∀ z : FaceFlag, step (stepInv z) = z := fun z => by
    simp [step, stepInv, hflipE_invol, hflipV_invol]
  have hstep_inj : Function.Injective step := fun a b h => by
    have := congrArg stepInv h
    simpa [hstep_inv] using this
  have hflipV_step : ∀ z : FaceFlag, flipV (step z) = stepInv (flipV z) := fun z => by
    simp [step, stepInv, hflipV_invol]
  have hstep_flipV : ∀ z : FaceFlag, step (flipV z) = flipV (stepInv z) := fun z => by
    simp [step, stepInv, hflipV_invol]
  have hstep_iter_flipV : ∀ m : ℕ, ∀ z : FaceFlag,
      (step^[m]) (flipV z) = flipV ((stepInv^[m]) z) := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep_flipV]
  have hstepInv_iter_flipV : ∀ m : ℕ, ∀ z : FaceFlag,
      (stepInv^[m]) (flipV z) = flipV ((step^[m]) z) := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hflipV_step]
  have hstepInv_step_iter : ∀ m : ℕ, ∀ z : FaceFlag, (stepInv^[m]) ((step^[m]) z) = z := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, hstep_inv]
  -- Pick starting flag z0 and minimal positive period L
  obtain ⟨z0⟩ := hne_flag
  have hex_period : ∃ m : ℕ, 0 < m ∧ (step^[m]) z0 = z0 := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => (step^[m]) z0)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨b - a, by omega, ?_⟩
      have hcomp : (step^[a]) ((step^[b - a]) z0) = (step^[a]) z0 := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq]
      exact hstep_inj.iterate a hcomp
    · refine ⟨a - b, by omega, ?_⟩
      have hcomp : (step^[b]) ((step^[a - b]) z0) = (step^[b]) z0 := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, heq.symm]
      exact hstep_inj.iterate b hcomp
  let L : ℕ := Nat.find hex_period
  have hL_pos : 0 < L := (Nat.find_spec hex_period).1
  have hL_per : (step^[L]) z0 = z0 := (Nat.find_spec hex_period).2
  have hL_min : ∀ m : ℕ, 0 < m → m < L → (step^[m]) z0 ≠ z0 := fun m hm hlt =>
    fun h => Nat.find_min hex_period hlt ⟨hm, h⟩
  have hstep_mod : ∀ a : ℕ, (step^[a]) z0 = (step^[a % L]) z0 := by
    intro a
    have hdiv : L * (a / L) + a % L = a := Nat.div_add_mod a L
    have hmul : ∀ q : ℕ, (step^[L * q]) z0 = z0 := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hL_per, ih]
    conv_lhs => rw [← hdiv, Nat.add_comm, Function.iterate_add_apply, hmul]
  have hstep_inj_fin : ∀ i j : Fin L, (step^[i.val]) z0 = (step^[j.val]) z0 → i = j := by
    intro i j heq
    by_contra hne
    have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hcomp : (step^[i.val]) ((step^[j.val - i.val]) z0) = (step^[i.val]) z0 := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq.symm]
      exact hL_min (j.val - i.val) (by omega) (by omega) (hstep_inj.iterate i.val hcomp)
    · have hcomp : (step^[j.val]) ((step^[i.val - j.val]) z0) = (step^[j.val]) z0 := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, heq]
      exact hL_min (i.val - j.val) (by omega) (by omega) (hstep_inj.iterate j.val hcomp)
  -- Orbit covers all FaceFlags
  let Orbit : Set FaceFlag :=
    {z | ∃ i : Fin L, z = (step^[i.val]) z0 ∨ z = flipV ((step^[i.val]) z0)}
  have horbit_flipV : ∀ z ∈ Orbit, flipV z ∈ Orbit := by
    rintro z ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inr rfl⟩
    · exact ⟨i, Or.inl (hflipV_invol _)⟩
  have horbit_flipE : ∀ z ∈ Orbit, flipE z ∈ Orbit := by
    rintro z ⟨i, rfl | rfl⟩
    · refine ⟨prevIndex i, Or.inr ?_⟩
      have hstep_prev : step ((step^[(prevIndex i).val]) z0) = (step^[i.val]) z0 := by
        rw [← Function.iterate_succ_apply' step, hstep_mod]
        congr 2
        have hn := congrArg Fin.val (nextIndex_prevIndex i)
        simpa [nextIndex] using hn
      rw [← hstep_prev]
      simp [step, hflipE_invol]
    · refine ⟨nextIndex i, Or.inl ?_⟩
      change step ((step^[i.val]) z0) = (step^[(nextIndex i).val]) z0
      rw [← Function.iterate_succ_apply' step, hstep_mod]
      rfl
  have hall_orbit : ∀ z : FaceFlag, z ∈ Orbit := by
    intro z
    have hconn := ap_connected hP ⊥ f bot_le
      ⟨toSet z0, toSet_flag z0⟩ ⟨toSet z, toSet_flag z⟩
    have hwalk : ∀ F : {C : Set P // IsSectionFlag ⊥ f C},
        Relation.ReflTransGen
          (fun E F : {C : Set P // IsSectionFlag ⊥ f C} => AdjacentFlags E.val F.val)
          ⟨toSet z0, toSet_flag z0⟩ F →
        ∀ w : FaceFlag, toSet w = F.val → w ∈ Orbit := by
      intro F hrel
      induction hrel with
      | refl =>
        intro w hw
        have hz0_eq : w = z0 := by
          have hw' : toSet w = toSet z0 := hw
          have hv : (e w.1.1).val = (e z0.1.1).val := by
            have hmem : (e w.1.1).val ∈ toSet z0 := hw' ▸ Set.mem_insert _ _
            rcases hmem with h1 | h2
            · exact h1
            · have := (e w.1.1).prop; rw [h2, z0.1.2.prop.1] at this; omega
          have hed : w.1.2.val = z0.1.2.val := by
            have hmem : w.1.2.val ∈ toSet z0 := hw' ▸ Set.mem_insert_of_mem _ rfl
            rcases hmem with h1 | h2
            · have := w.1.2.prop.1; rw [h1, (e z0.1.1).prop] at this; omega
            · exact h2
          exact Subtype.ext (Prod.ext (e.injective (Subtype.ext hv)) (Subtype.ext hed))
        subst hz0_eq
        exact ⟨⟨0, hL_pos⟩, Or.inl rfl⟩
      | @tail B C _ hadj ih =>
        intro w hw
        obtain ⟨u, hu⟩ := fromSet B.val B.prop
        have hu_orb : u ∈ Orbit := ih u hu
        have hadj_uw : AdjacentFlags (toSet u) (toSet w) := by
          rwa [hu, hw]
        rcases hadj_cases u w hadj_uw with rfl | rfl
        · exact horbit_flipV u hu_orb
        · exact horbit_flipE u hu_orb
    exact hwalk ⟨toSet z, toSet_flag z⟩ hconn z rfl
  -- Disjointness: step^[a] z0 ≠ flipV (step^[b] z0) for all a, b
  have hdisj : ∀ a b : ℕ, (step^[a]) z0 ≠ flipV ((step^[b]) z0) := by
    intro a b heq
    have hm : (step^[a + b]) z0 = flipV z0 := by
      calc (step^[a + b]) z0
          = (step^[b]) ((step^[a]) z0) := by rw [Nat.add_comm, Function.iterate_add_apply]
        _ = (step^[b]) (flipV ((step^[b]) z0)) := by rw [heq]
        _ = flipV ((stepInv^[b]) ((step^[b]) z0)) := hstep_iter_flipV b _
        _ = flipV z0 := by rw [hstepInv_step_iter]
    rcases Nat.even_or_odd (a + b) with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [hq] at hm
      have hfix : (step^[q]) z0 = flipV ((step^[q]) z0) := by
        calc (step^[q]) z0
            = (stepInv^[q]) ((step^[q]) ((step^[q]) z0)) := (hstepInv_step_iter q _).symm
          _ = (stepInv^[q]) ((step^[q + q]) z0) := by rw [Function.iterate_add_apply]
          _ = (stepInv^[q]) (flipV z0) := by rw [hm]
          _ = flipV ((step^[q]) z0) := hstepInv_iter_flipV q z0
      exact hflipV_ne ((step^[q]) z0) (congrArg (fun z => z.1.1) hfix.symm)
    · rw [hq] at hm
      have hfix : flipE (flipV ((step^[q]) z0)) = flipV ((step^[q]) z0) := by
        calc flipE (flipV ((step^[q]) z0))
            = (step^[q + 1]) z0 := by rw [Function.iterate_succ_apply']
          _ = (stepInv^[q]) ((step^[q]) ((step^[q + 1]) z0)) := (hstepInv_step_iter q _).symm
          _ = (stepInv^[q]) ((step^[2 * q + 1]) z0) := by
                rw [← Function.iterate_add_apply]
                congr 2; omega
          _ = (stepInv^[q]) (flipV z0) := by rw [hm]
          _ = flipV ((step^[q]) z0) := hstepInv_iter_flipV q z0
      exact hflipE_ne (flipV ((step^[q]) z0)) (congrArg (fun z => z.1.2) hfix)
  -- Vertex sequence is injective
  let vSeq : Fin L → V := fun i => ((step^[i.val]) z0).1.1
  have hvSeq_inj : Function.Injective vSeq := by
    intro i j hij
    let zi := (step^[i.val]) z0
    let zj := (step^[j.val]) z0
    by_cases hed : zj.1.2 = zi.1.2
    · have hz_eq : zj = zi := Subtype.ext (Prod.ext hij.symm hed)
      exact (hstep_inj_fin j i hz_eq).symm
    · have hzj_flipE : zj = flipE zi := hflipE_uniq zi zj hij.symm hed
      have hstep_prev : step ((step^[(prevIndex i).val]) z0) = zi := by
        change step ((step^[(prevIndex i).val]) z0) = (step^[i.val]) z0
        rw [← Function.iterate_succ_apply' step, hstep_mod]
        congr 2
        have hn := congrArg Fin.val (nextIndex_prevIndex i)
        simpa [nextIndex] using hn
      have hflipE_zi : flipE zi = flipV ((step^[(prevIndex i).val]) z0) := by
        rw [← hstep_prev]
        simp [step, hflipE_invol]
      exact (hdisj j.val (prevIndex i).val (hzj_flipE.trans hflipE_zi)).elim
  -- Edge adjacency along vSeq
  have hvSeq_step_vert : ∀ i : Fin L,
      vSeq (nextIndex i) = (flipV ((step^[i.val]) z0)).1.1 := by
    intro i
    change ((step^[(nextIndex i).val]) z0).1.1 = (flipV ((step^[i.val]) z0)).1.1
    have h1 : (step^[(nextIndex i).val]) z0 = step ((step^[i.val]) z0) := by
      conv_rhs => rw [← Function.iterate_succ_apply' step, hstep_mod]
      rfl
    rw [h1]
  have hvSeq_edge : ∀ i : Fin L, G.Adj (vSeq i) (vSeq (nextIndex i)) := by
    intro i
    rw [hvSeq_step_vert i, hadj]
    let zi := (step^[i.val]) z0
    refine ⟨Ne.symm (hflipV_ne zi), zi.1.2.val, zi.1.2.prop.1, zi.2.le, ?_⟩
    exact (hflipV_edge zi) ▸ (flipV zi).2.le
  -- Length is at least 3
  have hL_ge3 : 3 ≤ L := by
    by_contra hlt
    have hcases : L = 1 ∨ L = 2 := by omega
    rcases hcases with h1 | h2
    · have hstep0 : step z0 = z0 := by simpa [h1] using hL_per
      have hveq : (flipV z0).1.1 = z0.1.1 := by
        calc (flipV z0).1.1 = (flipE (flipV z0)).1.1 := (hflipE_vert _).symm
          _ = (step z0).1.1 := rfl
          _ = z0.1.1 := congrArg (fun z => z.1.1) hstep0
      exact hflipV_ne z0 hveq
    · let z1 := step z0
      have hstep1 : step z1 = z0 := by
        change (step^[2]) z0 = z0
        rw [← h2]; exact hL_per
      have hv1 : z1.1.1 = (flipV z0).1.1 := hflipE_vert (flipV z0)
      have hv2 : (flipV z1).1.1 = z0.1.1 := by
        calc (flipV z1).1.1 = (flipE (flipV z1)).1.1 := (hflipE_vert _).symm
          _ = (step z1).1.1 := rfl
          _ = z0.1.1 := congrArg (fun z => z.1.1) hstep1
      have hsame_verts : ∀ v : V, (e v).val ≤ z0.1.2.val ↔ (e v).val ≤ z1.1.2.val := by
        have hpair0 : ∀ v : V, (e v).val ≤ z0.1.2.val → v = z0.1.1 ∨ v = z1.1.1 := by
          intro v hv
          by_cases hv0 : v = z0.1.1
          · exact Or.inl hv0
          · right
            have hspec := Classical.choose_spec
              (edge_has_two_vertices (e := e) hP z0.1.2.prop.1 z0.2.le)
            have hveq : v = (flipV z0).1.1 := hspec.2 v ⟨hv0, hv⟩
            exact hveq.trans hv1.symm
        have hpair1 : ∀ v : V, (e v).val ≤ z1.1.2.val → v = z1.1.1 ∨ v = z0.1.1 := by
          intro v hv
          by_cases hv1' : v = z1.1.1
          · exact Or.inl hv1'
          · right
            have hspec := Classical.choose_spec
              (edge_has_two_vertices (e := e) hP z1.1.2.prop.1 z1.2.le)
            have hveq : v = (flipV z1).1.1 := hspec.2 v ⟨hv1', hv⟩
            exact hveq.trans hv2
        intro v
        constructor
        · intro hv
          rcases hpair0 v hv with rfl | rfl
          · rw [← hv2]; exact (hflipV_edge z1) ▸ (flipV z1).2.le
          · exact z1.2.le
        · intro hv
          rcases hpair1 v hv with rfl | rfl
          · rw [hv1]; exact (hflipV_edge z0) ▸ (flipV z0).2.le
          · exact z0.2.le
      have hed_eq : z0.1.2.val = z1.1.2.val :=
        huniq_ed z0.1.2.val z1.1.2.val z0.1.2.prop.1 z1.1.2.prop.1 hsame_verts
      exact hflipE_ne (flipV z0) (Subtype.ext hed_eq.symm)
  -- Build Polygon and characterize UsesEdge
  let poly : Polygon G :=
    { length := L
      length_ge := hL_ge3
      vertex := ⟨vSeq, hvSeq_inj⟩
      edge := hvSeq_edge }
  refine ⟨poly, fun x y => ?_⟩
  constructor
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨(hvSeq_edge i).ne, ((step^[i.val]) z0).1.2.val,
        ((step^[i.val]) z0).1.2.prop.1, ((step^[i.val]) z0).2.le, ?_,
        ((step^[i.val]) z0).1.2.prop.2⟩
      change (e (vSeq (nextIndex i))).val ≤ ((step^[i.val]) z0).1.2.val
      rw [hvSeq_step_vert i]
      exact (hflipV_edge _) ▸ (flipV ((step^[i.val]) z0)).2.le
    · refine ⟨(hvSeq_edge i).ne', ((step^[i.val]) z0).1.2.val,
        ((step^[i.val]) z0).1.2.prop.1, ?_, ((step^[i.val]) z0).2.le,
        ((step^[i.val]) z0).1.2.prop.2⟩
      change (e (vSeq (nextIndex i))).val ≤ ((step^[i.val]) z0).1.2.val
      rw [hvSeq_step_vert i]
      exact (hflipV_edge _) ▸ (flipV ((step^[i.val]) z0)).2.le
  · rintro ⟨hxy, ed, hred, hxed, hyed, hedf⟩
    have hxlt : (e x).val < ed := by
      have hne : (e x).val ≠ ed := by intro h; have := (e x).prop; rw [h, hred] at this; omega
      exact lt_of_le_of_ne hxed hne
    have hylt : (e y).val < ed := by
      have hne : (e y).val ≠ ed := by intro h; have := (e y).prop; rw [h, hred] at this; omega
      exact lt_of_le_of_ne hyed hne
    let zx : FaceFlag := ⟨(x, ⟨ed, hred, hedf⟩), hxlt⟩
    let zy : FaceFlag := ⟨(y, ⟨ed, hred, hedf⟩), hylt⟩
    have hzy_flip : zy = flipV zx := hflipV_uniq zx zy rfl hxy.symm
    rcases hall_orbit zx with ⟨i, hzx | hzx⟩
    · refine ⟨i, Or.inl ⟨?_, ?_⟩⟩
      · exact congrArg (fun z => z.1.1) hzx.symm
      · change vSeq (nextIndex i) = y
        rw [hvSeq_step_vert i, ← hzx, ← hzy_flip]
    · refine ⟨i, Or.inr ⟨?_, ?_⟩⟩
      · have hzy_eq : zy = (step^[i.val]) z0 := by
          rw [hzy_flip, hzx, hflipV_invol]
        exact congrArg (fun z => z.1.1) hzy_eq.symm
      · change vSeq (nextIndex i) = x
        rw [hvSeq_step_vert i]
        exact congrArg (fun z => z.1.1) hzx.symm

end Rank3Polygon

/-! ### Part A (d ≥ 2 properties) and Part B (Realizes G 3 → HasPolygonData G) -/

private lemma realizes_ge2_props {V : Type u} [Finite V] (G : SimpleGraph V)
    {d : ℕ} (hd : 2 ≤ d) (hR : Realizes G d) :
    3 ≤ Nat.card V ∧ G.Connected ∧ ∀ v : V, (G.induce {w | w ≠ v}).Connected := by
  classical
  rcases hR with ⟨P, hPfin, hPord, hPbot, hPtop, r, e, hAP, hadj, huniq_ed⟩
  letI := hPfin
  letI := hPord
  letI := hPbot
  letI := hPtop
  -- Helper: get the unique rank-k element of a flag
  have flag_v : ∀ C : {F : Set P // IsSectionFlag ⊥ ⊤ F},
      ∃! v : V, (e v).val ∈ C.val := by
    intro C
    obtain ⟨x, ⟨hxC, hrx⟩, huniq⟩ :=
      ap_sectionFlag_exists_unique_rank hAP bot_le C.prop 1
        (by rw [ap_r_bot hAP]; omega) (by rw [ap_r_top hAP]; omega)
    refine ⟨e.symm ⟨x, hrx⟩, by simpa using hxC, fun w hw => ?_⟩
    apply e.injective
    apply Subtype.ext
    simpa using huniq (e w).val ⟨hw, (e w).prop⟩
  -- Nonempty flag in [⊥, ⊤]
  obtain ⟨C0, hC0, _⟩ := exists_sectionFlag_superset (a := (⊥ : P)) (b := (⊤ : P)) (C := ∅)
    ⟨Set.empty_subset _, isChain_empty⟩
  -- 3 ≤ Nat.card V via a rank-3 element
  have hcard3 : 3 ≤ Nat.card V := by
    have hex_f : ∃ f : P, r f = 3 := by
      by_cases hd2 : d = 2
      · exact ⟨⊤, by rw [ap_r_top hAP, hd2]⟩
      · obtain ⟨f, ⟨_, hrf⟩, _⟩ :=
          ap_sectionFlag_exists_unique_rank hAP bot_le hC0 3
            (by rw [ap_r_bot hAP]; omega) (by rw [ap_r_top hAP]; omega)
        exact ⟨f, hrf⟩
    rcases hex_f with ⟨f, hrf⟩
    obtain ⟨poly, _⟩ := rank3_face_polygon hAP hadj huniq_ed f hrf
    have hle := Nat.card_le_card_of_injective poly.vertex poly.vertex.injective
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    exact poly.length_ge.trans hle
  -- G.Connected
  have hGconn : G.Connected := by
    obtain ⟨v0, _, _⟩ := flag_v ⟨C0, hC0⟩
    have : Nonempty V := ⟨v0⟩
    refine ⟨fun v w => ?_⟩
    have hbot_v : ⊥ < (e v).val := by
      have hne : (e v).val ≠ ⊥ := by
        intro h; have := (e v).prop; rw [h, ap_r_bot hAP] at this; omega
      exact lt_of_le_of_ne bot_le (Ne.symm hne)
    have hv_top : (e v).val < ⊤ := by
      have hne : (e v).val ≠ ⊤ := by
        intro h; have := (e v).prop; rw [h, ap_r_top hAP] at this; omega
      exact lt_of_le_of_ne le_top hne
    have hbot_w : ⊥ < (e w).val := by
      have hne : (e w).val ≠ ⊥ := by
        intro h; have := (e w).prop; rw [h, ap_r_bot hAP] at this; omega
      exact lt_of_le_of_ne bot_le (Ne.symm hne)
    have hw_top : (e w).val < ⊤ := by
      have hne : (e w).val ≠ ⊤ := by
        intro h; have := (e w).prop; rw [h, ap_r_top hAP] at this; omega
      exact lt_of_le_of_ne le_top hne
    obtain ⟨Cv, hCv, hvCv⟩ := exists_sectionFlag_superset (a := (⊥ : P)) (b := (⊤ : P))
      (C := {(e v).val}) ⟨by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨hbot_v, hv_top⟩,
        isChain_singleton _⟩
    obtain ⟨Cw, hCw, hwCw⟩ := exists_sectionFlag_superset (a := (⊥ : P)) (b := (⊤ : P))
      (C := {(e w).val}) ⟨by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨hbot_w, hw_top⟩,
        isChain_singleton _⟩
    have hconn := ap_connected hAP ⊥ ⊤ bot_le ⟨Cv, hCv⟩ ⟨Cw, hCw⟩
    have hreach : ∀ F : {C : Set P // IsSectionFlag ⊥ ⊤ C},
        Relation.ReflTransGen
          (fun E F : {C : Set P // IsSectionFlag ⊥ ⊤ C} => AdjacentFlags E.val F.val)
          ⟨Cv, hCv⟩ F →
        ∀ u : V, (e u).val ∈ F.val → G.Reachable v u := by
      intro F hrel
      induction hrel with
      | refl =>
        intro u hu
        obtain ⟨x, _, huniq⟩ := flag_v ⟨Cv, hCv⟩
        have hveq : v = u :=
          (huniq v (hvCv (Set.mem_singleton _))).trans (huniq u hu).symm
        subst hveq
        exact SimpleGraph.Reachable.refl _
      | @tail B C _ hadj_BC ih =>
        intro u hu
        obtain ⟨uB, huB, _⟩ := flag_v B
        have hvuB : G.Reachable v uB := ih uB huB
        by_cases heq : uB = u
        · subst heq; exact hvuB
        · obtain ⟨k, _, _, hsame, ⟨xB, hxB, xC, hxC, hrxB, hrxC, hxy⟩⟩ :=
            ap_adjacentFlags_unique_rank_diff hAP bot_le B.prop C.prop hadj_BC
          have hk1 : k = 1 := by
            by_contra hk_ne
            have hEq := hsame (e uB).val huB (e u).val hu ((e uB).prop.trans (e u).prop.symm)
              (by rw [(e uB).prop]; exact fun h => hk_ne h.symm)
            exact heq (e.injective (Subtype.ext hEq))
          obtain ⟨edB, ⟨hedB, hredB⟩, _⟩ :=
            ap_sectionFlag_exists_unique_rank hAP bot_le B.prop 2
              (by rw [ap_r_bot hAP]; omega) (by rw [ap_r_top hAP]; omega)
          obtain ⟨edC, ⟨hedC, hredC⟩, _⟩ :=
            ap_sectionFlag_exists_unique_rank hAP bot_le C.prop 2
              (by rw [ap_r_bot hAP]; omega) (by rw [ap_r_top hAP]; omega)
          have hed_eq : edB = edC :=
            hsame edB hedB edC hedC (hredB.trans hredC.symm) (by omega)
          have h1 : (e uB).val ≤ edB :=
            (ap_sectionFlag_lt_of_rank_lt hAP B.prop huB hedB (by rw [(e uB).prop, hredB]; omega)).le
          have h2 : (e u).val ≤ edB := by
            rw [hed_eq]
            exact (ap_sectionFlag_lt_of_rank_lt hAP C.prop hu hedC
              (by rw [(e u).prop, hredC]; omega)).le
          have hadj_u : G.Adj uB u := (hadj uB u).mpr ⟨heq, edB, hredB, h1, h2⟩
          exact hvuB.trans hadj_u.reachable
    exact hreach ⟨Cw, hCw⟩ hconn w (hwCw (Set.mem_singleton _))
  -- Biconnectivity: ∀ v, (G.induce {w | w ≠ v}).Connected
  refine ⟨hcard3, hGconn, fun v => ?_⟩
  have hne_sub : Nonempty {w : V // w ≠ v} := by
    by_contra hempty
    have hall : ∀ w : V, w = v := by
      intro w
      by_contra hne
      exact hempty ⟨⟨w, hne⟩⟩
    have hcard1 : Nat.card V = 1 := card_one_iff_exists_unique.mpr ⟨v, hall⟩
    omega
  -- Neighbors of v are reachable avoiding v
  have hnb_reach : ∀ a b : V, (ha : G.Adj v a) → (hb : G.Adj v b) →
      (G.induce {w | w ≠ v}).Reachable ⟨a, ha.ne'⟩ ⟨b, hb.ne'⟩ := by
    intro a b ha hb
    rcases (hadj v a).mp ha with ⟨hva, eda, hreda, hveda, haeda⟩
    rcases (hadj v b).mp hb with ⟨hvb, edb, hredb, hvedb, hbedb⟩
    have hv_lt_eda : (e v).val < eda := by
      have hne : (e v).val ≠ eda := by intro h; have := (e v).prop; rw [h, hreda] at this; omega
      exact lt_of_le_of_ne hveda hne
    have eda_lt_top : eda < ⊤ := by
      have hne : eda ≠ ⊤ := by intro h; rw [h, ap_r_top hAP] at hreda; omega
      exact lt_of_le_of_ne le_top hne
    have hv_lt_edb : (e v).val < edb := by
      have hne : (e v).val ≠ edb := by intro h; have := (e v).prop; rw [h, hredb] at this; omega
      exact lt_of_le_of_ne hvedb hne
    have edb_lt_top : edb < ⊤ := by
      have hne : edb ≠ ⊤ := by intro h; rw [h, ap_r_top hAP] at hredb; omega
      exact lt_of_le_of_ne le_top hne
    obtain ⟨Ca, hCa, haCa⟩ := exists_sectionFlag_superset (a := (e v).val) (b := (⊤ : P))
      (C := {eda}) ⟨by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨hv_lt_eda, eda_lt_top⟩,
        isChain_singleton _⟩
    obtain ⟨Cb, hCb, hbCb⟩ := exists_sectionFlag_superset (a := (e v).val) (b := (⊤ : P))
      (C := {edb}) ⟨by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨hv_lt_edb, edb_lt_top⟩,
        isChain_singleton _⟩
    have hconn := ap_connected hAP (e v).val ⊤ le_top ⟨Ca, hCa⟩ ⟨Cb, hCb⟩
    have hwalk : ∀ F : {C : Set P // IsSectionFlag (e v).val ⊤ C},
        Relation.ReflTransGen
          (fun E F : {C : Set P // IsSectionFlag (e v).val ⊤ C} => AdjacentFlags E.val F.val)
          ⟨Ca, hCa⟩ F →
        ∀ (ed : P), ed ∈ F.val → r ed = 2 → ∀ (u : V), (hvu : u ≠ v) → (e u).val ≤ ed →
          (G.induce {w | w ≠ v}).Reachable ⟨a, ha.ne'⟩ ⟨u, hvu⟩ := by
      intro F hrel
      induction hrel with
      | refl =>
        intro ed hed hred u hvu hued
        obtain ⟨ed0, _, huniq⟩ :=
          ap_sectionFlag_exists_unique_rank hAP le_top hCa 2
            (by rw [(e v).prop]; omega) (by rw [ap_r_top hAP]; omega)
        have hed_eq : ed = eda :=
          (huniq ed ⟨hed, hred⟩).trans (huniq eda ⟨haCa (Set.mem_singleton _), hreda⟩).symm
        subst hed_eq
        obtain ⟨w0, _, hwuniq⟩ := edge_has_two_vertices (e := e) hAP hreda hveda
        have hua : u = a := (hwuniq u ⟨hvu, hued⟩).trans (hwuniq a ⟨ha.ne', haeda⟩).symm
        subst hua
        exact SimpleGraph.Reachable.refl _
      | @tail B C _ hadj_BC ih =>
        intro edC hedC hredC u hvu huedC
        obtain ⟨edB, ⟨hedB, hredB⟩, _⟩ :=
          ap_sectionFlag_exists_unique_rank hAP le_top B.prop 2
            (by rw [(e v).prop]; omega) (by rw [ap_r_top hAP]; omega)
        have hvedB : (e v).val ≤ edB := (B.prop.1.1 hedB).1.le
        obtain ⟨uB, ⟨huBv, huBedB⟩, _⟩ := edge_has_two_vertices (e := e) hAP hredB hvedB
        have hreach_uB : (G.induce {w | w ≠ v}).Reachable ⟨a, ha.ne'⟩ ⟨uB, huBv⟩ :=
          ih edB hedB hredB uB huBv huBedB
        by_cases hed_eq : edB = edC
        · subst hed_eq
          obtain ⟨w0, _, hwuniq⟩ := edge_has_two_vertices (e := e) hAP hredB hvedB
          have hueq : uB = u := (hwuniq uB ⟨huBv, huBedB⟩).trans (hwuniq u ⟨hvu, huedC⟩).symm
          subst hueq
          exact hreach_uB
        · obtain ⟨k, _, _, hsame, _⟩ :=
            ap_adjacentFlags_unique_rank_diff hAP le_top B.prop C.prop hadj_BC
          have hk2 : k = 2 := by
            by_contra hk_ne
            exact hed_eq (hsame edB hedB edC hedC (hredB.trans hredC.symm)
              (by rw [hredB]; exact fun h => hk_ne h.symm))
          have hex_f : ∃ f : P, r f = 3 ∧ edB < f ∧ edC < f := by
            by_cases hd2 : d = 2
            · refine ⟨⊤, by rw [ap_r_top hAP, hd2], (B.prop.1.1 hedB).2, (C.prop.1.1 hedC).2⟩
            · obtain ⟨fB, ⟨hfB, hrfB⟩, _⟩ :=
                ap_sectionFlag_exists_unique_rank hAP le_top B.prop 3
                  (by rw [(e v).prop]; omega) (by rw [ap_r_top hAP]; omega)
              obtain ⟨fC, ⟨hfC, hrfC⟩, _⟩ :=
                ap_sectionFlag_exists_unique_rank hAP le_top C.prop 3
                  (by rw [(e v).prop]; omega) (by rw [ap_r_top hAP]; omega)
              have hfeq : fB = fC :=
                hsame fB hfB fC hfC (hrfB.trans hrfC.symm) (by omega)
              refine ⟨fB, hrfB,
                ap_sectionFlag_lt_of_rank_lt hAP B.prop hedB hfB (by omega),
                hfeq ▸ ap_sectionFlag_lt_of_rank_lt hAP C.prop hedC hfC (by omega)⟩
          rcases hex_f with ⟨f, hrf, hedBf, hedCf⟩
          obtain ⟨poly, hpoly⟩ := rank3_face_polygon hAP hadj huniq_ed f hrf
          have huseB : UsesEdge poly v uB :=
            (hpoly v uB).mpr ⟨huBv.symm, edB, hredB, hvedB, huBedB, hedBf⟩
          have huseC : UsesEdge poly v u :=
            (hpoly v u).mpr ⟨hvu.symm, edC, hredC, (C.prop.1.1 hedC).1.le, huedC, hedCf⟩
          exact hreach_uB.trans (polygon_avoid_vertex poly huseB huseC huBv hvu)
    exact hwalk ⟨Cb, hCb⟩ hconn edb (hbCb (Set.mem_singleton _)) hredb b hb.ne' hbedb
  -- Turn any walk in G between u ≠ v and w ≠ v into a v-avoiding walk
  have : Nonempty {w | w ≠ v} := hne_sub
  refine ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ => ?_⟩
  have hwalk_avoid : ∀ {x y : V}, G.Walk x y → (hy : y ≠ v) →
      ((hx : x ≠ v) → (G.induce {z | z ≠ v}).Reachable ⟨x, hx⟩ ⟨y, hy⟩) ∧
      (x = v → ∀ a : V, (ha : G.Adj v a) →
        (G.induce {z | z ≠ v}).Reachable ⟨a, ha.ne'⟩ ⟨y, hy⟩) := by
    intro x y p
    induction p with
    | nil =>
      intro hy
      refine ⟨fun _ => SimpleGraph.Reachable.refl _, fun h => (hy h).elim⟩
    | @cons x y z hxy p' ih =>
      intro hz
      by_cases hyv : y = v
      · subst hyv
        refine ⟨fun hxv => (ih hz).2 rfl x hxy.symm, fun hxv => (hxy.ne hxv).elim⟩
      · refine ⟨fun hxv => ?_, fun hxv a ha => ?_⟩
        · have hadj_ind : (G.induce {z | z ≠ v}).Adj ⟨x, hxv⟩ ⟨y, hyv⟩ := hxy
          exact hadj_ind.reachable.trans ((ih hz).1 hyv)
        · subst hxv
          exact (hnb_reach a y ha hxy).trans ((ih hz).1 hyv)
  obtain ⟨p⟩ := hGconn u w
  exact (hwalk_avoid p hw).1 hu

private lemma realizes3_to_hasPolygonData {V : Type u} [Finite V] (G : SimpleGraph V)
    (hR : Realizes G 3) : HasPolygonData G := by
  classical
  have hGconn : G.Connected := (realizes_ge2_props G (by omega) hR).2.1
  rcases hR with ⟨P, hPfin, hPord, hPbot, hPtop, r, e, hAP, hadj, huniq_ed⟩
  letI := hPfin
  letI := hPord
  letI := hPbot
  letI := hPtop
  letI : Fintype {f : P // r f = 3} := Fintype.ofFinite _
  let k : ℕ := Fintype.card {f : P // r f = 3}
  let ef : Fin k ≃ {f : P // r f = 3} := (Fintype.equivFin {f : P // r f = 3}).symm
  let polyData : ∀ i : Fin k, {poly : Polygon G //
      ∀ x y : V, UsesEdge poly x y ↔
        x ≠ y ∧ ∃ ed : P, r ed = 2 ∧ (e x).val ≤ ed ∧ (e y).val ≤ ed ∧ ed < (ef i).val} :=
    fun i =>
      let h := rank3_face_polygon hAP hadj huniq_ed (ef i).val (ef i).prop
      ⟨Classical.choose h, Classical.choose_spec h⟩
  let F : Fin k → Polygon G := fun i => (polyData i).val
  have hF_uses : ∀ i : Fin k, ∀ x y : V, UsesEdge (F i) x y ↔
      x ≠ y ∧ ∃ ed : P, r ed = 2 ∧ (e x).val ≤ ed ∧ (e y).val ≤ ed ∧ ed < (ef i).val :=
    fun i => (polyData i).prop
  have hk_pos : 0 < k := by
    obtain ⟨C, hC, _⟩ := exists_sectionFlag_superset (a := (⊥ : P)) (b := (⊤ : P)) (C := ∅)
      ⟨Set.empty_subset _, isChain_empty⟩
    obtain ⟨f, ⟨_, hrf⟩, _⟩ :=
      ap_sectionFlag_exists_unique_rank hAP bot_le hC 3
        (by rw [ap_r_bot hAP]; omega) (by rw [ap_r_top hAP]; omega)
    exact Fintype.card_pos_iff.mpr ⟨⟨f, hrf⟩⟩
  refine ⟨hGconn, k, F, hk_pos, ?_, ?_⟩
  · -- Every edge is used by exactly 2 polygons
    intro x y hxy
    rcases (hadj x y).mp hxy with ⟨hne, ed, hred, hxed, hyed⟩
    have hed_uniq : ∀ ed' : P, r ed' = 2 → (e x).val ≤ ed' → (e y).val ≤ ed' → ed' = ed := by
      intro ed' hred' hxed' hyed'
      apply huniq_ed ed' ed hred' hred
      intro v
      constructor
      · intro hv
        by_cases hvx : v = x
        · subst hvx; exact hxed
        · obtain ⟨w, _, hwuniq⟩ := edge_has_two_vertices (e := e) hAP hred' hxed'
          have hvy : v = y := (hwuniq v ⟨hvx, hv⟩).trans (hwuniq y ⟨hne.symm, hyed'⟩).symm
          subst hvy; exact hyed
      · intro hv
        by_cases hvx : v = x
        · subst hvx; exact hxed'
        · obtain ⟨w, _, hwuniq⟩ := edge_has_two_vertices (e := e) hAP hred hxed
          have hvy : v = y := (hwuniq v ⟨hvx, hv⟩).trans (hwuniq y ⟨hne.symm, hyed⟩).symm
          subst hvy; exact hyed'
    have hcard : Nat.card {f : P // ed < f ∧ f < ⊤} = 2 :=
      ap_diamond hAP ed ⊤ le_top (by rw [ap_r_top hAP, hred])
    have hequiv : {i : Fin k // UsesEdge (F i) x y} ≃ {f : P // ed < f ∧ f < ⊤} :=
      { toFun := fun ⟨i, hi⟩ =>
          have hlt : ed < (ef i).val := by
            rcases (hF_uses i x y).mp hi with ⟨_, ed', hred', hx', hy', hed'f⟩
            rw [hed_uniq ed' hred' hx' hy'] at hed'f
            exact hed'f
          have htop : (ef i).val < ⊤ := by
            have hne' : (ef i).val ≠ ⊤ := by
              intro h; have := (ef i).prop; rw [h, ap_r_top hAP] at this; omega
            exact lt_of_le_of_ne le_top hne'
          ⟨(ef i).val, hlt, htop⟩
        invFun := fun ⟨f, hf1, hf2⟩ =>
          have hrf : r f = 3 := by
            have h1 := ap_strictMono hAP hf1
            have h2 := ap_strictMono hAP hf2
            rw [ap_r_top hAP] at h2
            omega
          let i := ef.symm ⟨f, hrf⟩
          have huse : UsesEdge (F i) x y := by
            apply (hF_uses i x y).mpr
            refine ⟨hne, ed, hred, hxed, hyed, ?_⟩
            simpa [i] using hf1
          ⟨i, huse⟩
        left_inv := fun ⟨i, _⟩ => by
          apply Subtype.ext
          simp
        right_inv := fun ⟨f, _, _⟩ => by
          apply Subtype.ext
          simp }
    exact (Nat.card_congr hequiv).trans hcard
  · -- Vertex link connectivity
    intro x a b
    rcases (hadj x a.val).mp a.prop with ⟨hxa, eda, hreda, hxeda, haeda⟩
    rcases (hadj x b.val).mp b.prop with ⟨hxb, edb, hredb, hxedb, hbedb⟩
    have hx_lt_eda : (e x).val < eda := by
      have hne : (e x).val ≠ eda := by intro h; have := (e x).prop; rw [h, hreda] at this; omega
      exact lt_of_le_of_ne hxeda hne
    have eda_lt_top : eda < ⊤ := by
      have hne : eda ≠ ⊤ := by intro h; rw [h, ap_r_top hAP] at hreda; omega
      exact lt_of_le_of_ne le_top hne
    have hx_lt_edb : (e x).val < edb := by
      have hne : (e x).val ≠ edb := by intro h; have := (e x).prop; rw [h, hredb] at this; omega
      exact lt_of_le_of_ne hxedb hne
    have edb_lt_top : edb < ⊤ := by
      have hne : edb ≠ ⊤ := by intro h; rw [h, ap_r_top hAP] at hredb; omega
      exact lt_of_le_of_ne le_top hne
    obtain ⟨Ca, hCa, haCa⟩ := exists_sectionFlag_superset (a := (e x).val) (b := (⊤ : P))
      (C := {eda}) ⟨by intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨hx_lt_eda, eda_lt_top⟩,
        isChain_singleton _⟩
    obtain ⟨Cb, hCb, hbCb⟩ := exists_sectionFlag_superset (a := (e x).val) (b := (⊤ : P))
      (C := {edb}) ⟨by intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨hx_lt_edb, edb_lt_top⟩,
        isChain_singleton _⟩
    have hconn := ap_connected hAP (e x).val ⊤ le_top ⟨Ca, hCa⟩ ⟨Cb, hCb⟩
    let Rel := fun v w : {v : V // G.Adj x v} =>
      v ≠ w ∧ ∃ i : Fin k, UsesEdge (F i) x v.val ∧ UsesEdge (F i) x w.val
    have hwalk : ∀ Fl : {C : Set P // IsSectionFlag (e x).val ⊤ C},
        Relation.ReflTransGen
          (fun E Fl : {C : Set P // IsSectionFlag (e x).val ⊤ C} => AdjacentFlags E.val Fl.val)
          ⟨Ca, hCa⟩ Fl →
        ∀ (ed : P), ed ∈ Fl.val → r ed = 2 → ∀ (u : {v : V // G.Adj x v}),
          (e u.val).val ≤ ed → Relation.ReflTransGen Rel a u := by
      intro Fl hrel
      induction hrel with
      | refl =>
        intro ed hed hred u hued
        obtain ⟨ed0, _, huniq⟩ :=
          ap_sectionFlag_exists_unique_rank hAP le_top hCa 2
            (by rw [(e x).prop]; omega) (by rw [ap_r_top hAP]; omega)
        have hed_eq : ed = eda :=
          (huniq ed ⟨hed, hred⟩).trans (huniq eda ⟨haCa (Set.mem_singleton _), hreda⟩).symm
        subst hed_eq
        obtain ⟨w0, _, hwuniq⟩ := edge_has_two_vertices (e := e) hAP hreda hxeda
        have hua : u = a := Subtype.ext
          ((hwuniq u.val ⟨u.prop.ne', hued⟩).trans (hwuniq a.val ⟨a.prop.ne', haeda⟩).symm)
        subst hua
        exact Relation.ReflTransGen.refl
      | @tail B C _ hadj_BC ih =>
        intro edC hedC hredC u huedC
        obtain ⟨edB, ⟨hedB, hredB⟩, _⟩ :=
          ap_sectionFlag_exists_unique_rank hAP le_top B.prop 2
            (by rw [(e x).prop]; omega) (by rw [ap_r_top hAP]; omega)
        have hxedB : (e x).val ≤ edB := (B.prop.1.1 hedB).1.le
        obtain ⟨uB_v, ⟨huBx, huBedB⟩, _⟩ := edge_has_two_vertices (e := e) hAP hredB hxedB
        let uB : {v : V // G.Adj x v} :=
          ⟨uB_v, (hadj x uB_v).mpr ⟨huBx.symm, edB, hredB, hxedB, huBedB⟩⟩
        have hreach_uB : Relation.ReflTransGen Rel a uB := ih edB hedB hredB uB huBedB
        by_cases heq_u : uB = u
        · subst heq_u; exact hreach_uB
        · have hed_ne : edB ≠ edC := by
            intro h
            subst h
            obtain ⟨w0, _, hwuniq⟩ := edge_has_two_vertices (e := e) hAP hredB hxedB
            exact heq_u (Subtype.ext
              ((hwuniq uB.val ⟨huBx, huBedB⟩).trans (hwuniq u.val ⟨u.prop.ne', huedC⟩).symm))
          obtain ⟨kr, _, _, hsame, _⟩ :=
            ap_adjacentFlags_unique_rank_diff hAP le_top B.prop C.prop hadj_BC
          have hkr2 : kr = 2 := by
            by_contra hne
            exact hed_ne (hsame edB hedB edC hedC (hredB.trans hredC.symm)
              (by rw [hredB]; exact fun h => hne h.symm))
          obtain ⟨fB, ⟨hfB, hrfB⟩, _⟩ :=
            ap_sectionFlag_exists_unique_rank hAP le_top B.prop 3
              (by rw [(e x).prop]; omega) (by rw [ap_r_top hAP]; omega)
          obtain ⟨fC, ⟨hfC, hrfC⟩, _⟩ :=
            ap_sectionFlag_exists_unique_rank hAP le_top C.prop 3
              (by rw [(e x).prop]; omega) (by rw [ap_r_top hAP]; omega)
          have hfeq : fB = fC :=
            hsame fB hfB fC hfC (hrfB.trans hrfC.symm) (by omega)
          let idx : Fin k := ef.symm ⟨fB, hrfB⟩
          have hstep : Rel uB u := by
            refine ⟨heq_u, idx, ?_, ?_⟩
            · apply (hF_uses idx x uB.val).mpr
              refine ⟨uB.prop.ne, edB, hredB, hxedB, huBedB, ?_⟩
              simpa [idx] using ap_sectionFlag_lt_of_rank_lt hAP B.prop hedB hfB (by omega)
            · apply (hF_uses idx x u.val).mpr
              refine ⟨u.prop.ne, edC, hredC, (C.prop.1.1 hedC).1.le, huedC, ?_⟩
              simpa [idx, hfeq] using ap_sectionFlag_lt_of_rank_lt hAP C.prop hedC hfC (by omega)
          exact hreach_uB.tail hstep
    exact hwalk ⟨Cb, hCb⟩ hconn edb (hbCb (Set.mem_singleton _)) hredb b hbedb

/-! ### Part C: HasPolygonData G → Realizes G 3 -/

section PolygonToPolytope

private inductive Poly3 (V : Type u) (G : SimpleGraph V) (k : ℕ) : Type u
  | bot : Poly3 V G k
  | vert : V → Poly3 V G k
  | edge : G.edgeSet → Poly3 V G k
  | face : ULift.{u} (Fin k) → Poly3 V G k
  | top : Poly3 V G k

private def polyRank {V : Type u} {G : SimpleGraph V} {k : ℕ} : Poly3 V G k → ℕ
  | .bot => 0
  | .vert _ => 1
  | .edge _ => 2
  | .face _ => 3
  | .top => 4

private def UsesSym2 {V : Type u} {G : SimpleGraph V} (F : Polygon G) (e : Sym2 V) : Prop :=
  ∃ i : Fin F.length, e = s(F.vertex i, F.vertex (nextIndex i))

private lemma usesSym2_mk_iff {V : Type u} {G : SimpleGraph V} (F : Polygon G) (x y : V) :
    UsesSym2 F s(x, y) ↔ UsesEdge F x y := by
  constructor
  · rintro ⟨i, hi⟩
    rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨i, Or.inl ⟨h1.symm, h2.symm⟩⟩
    · exact ⟨i, Or.inr ⟨h2.symm, h1.symm⟩⟩
  · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨i, by rw [h1, h2]⟩
    · exact ⟨i, by rw [h1, h2, Sym2.eq_swap]⟩

private def polyLt {V : Type u} {G : SimpleGraph V} {k : ℕ} (F : Fin k → Polygon G) :
    Poly3 V G k → Poly3 V G k → Prop
  | .bot, .vert _ => True
  | .bot, .edge _ => True
  | .bot, .face _ => True
  | .bot, .top => True
  | .vert _, .top => True
  | .edge _, .top => True
  | .face _, .top => True
  | .vert v, .edge e => v ∈ e.val
  | .vert v, .face i => ∃ j : Fin (F i.down).length, (F i.down).vertex j = v
  | .edge e, .face i => UsesSym2 (F i.down) e.val
  | _, _ => False

private lemma polyLt_rank {V : Type u} {G : SimpleGraph V} {k : ℕ} (F : Fin k → Polygon G)
    {a b : Poly3 V G k} (h : polyLt F a b) : polyRank a < polyRank b := by
  cases a <;> cases b <;> simp [polyLt, polyRank] at h ⊢

private lemma polyLt_trans {V : Type u} {G : SimpleGraph V} {k : ℕ} (F : Fin k → Polygon G)
    {a b c : Poly3 V G k} (h1 : polyLt F a b) (h2 : polyLt F b c) : polyLt F a c := by
  cases a <;> cases b <;> cases c <;> try (simp [polyLt] at h1 h2 ⊢; done)
  -- Only nontrivial case: vert v < edge e < face i
  simp only [polyLt] at h1 h2 ⊢
  rcases h2 with ⟨j, hj⟩
  rw [hj] at h1
  rcases Sym2.mem_iff.mp h1 with rfl | rfl
  · exact ⟨j, rfl⟩
  · exact ⟨nextIndex j, rfl⟩

private lemma poly3_finite {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    Finite (Poly3 V G k) := by
  let f : Poly3 V G k → PUnit.{u + 1} ⊕ V ⊕ G.edgeSet ⊕ ULift.{u} (Fin k) ⊕ PUnit.{u + 1} :=
    fun x => match x with
      | .bot => Sum.inl PUnit.unit
      | .vert v => Sum.inr (Sum.inl v)
      | .edge e => Sum.inr (Sum.inr (Sum.inl e))
      | .face i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
      | .top => Sum.inr (Sum.inr (Sum.inr (Sum.inr PUnit.unit)))
  have hinj : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp [f] at h ⊢ <;> exact h
  exact Finite.of_injective f hinj

private lemma reflTransGen_adjacentFlags_symm {P : Type*} {a b : P} [PartialOrder P]
    {C D : {S : Set P // IsSectionFlag a b S}}
    (h : Relation.ReflTransGen
      (fun E F : {S : Set P // IsSectionFlag a b S} => AdjacentFlags E.val F.val) C D) :
    Relation.ReflTransGen
      (fun E F : {S : Set P // IsSectionFlag a b S} => AdjacentFlags E.val F.val) D C := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail E F _ hadj ih =>
    exact Relation.ReflTransGen.head ⟨hadj.2, hadj.1⟩ ih

private lemma hasPolygonData_to_realizes3 {V : Type u} [Finite V] (G : SimpleGraph V)
    (hData : HasPolygonData G) : Realizes G 3 := by
  classical
  rcases hData with ⟨hGconn, k, F, hk_pos, hedge2, hlink⟩
  letI : Finite (Poly3 V G k) := poly3_finite G k
  let polyOrder : PartialOrder (Poly3 V G k) :=
    { le := fun a b => a = b ∨ polyLt F a b
      le_refl := fun _ => Or.inl rfl
      le_trans := fun a b c h1 h2 => by
        rcases h1 with rfl | h1
        · exact h2
        · rcases h2 with rfl | h2
          · exact Or.inr h1
          · exact Or.inr (polyLt_trans F h1 h2)
      le_antisymm := fun a b h1 h2 => by
        rcases h1 with rfl | h1
        · rfl
        · rcases h2 with rfl | h2
          · rfl
          · have r1 := polyLt_rank F h1
            have r2 := polyLt_rank F h2
            omega }
  letI := polyOrder
  have hlt_iff : ∀ a b : Poly3 V G k, a < b ↔ polyLt F a b := by
    intro a b
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1 with rfl | hlt
      · exact (h2 (Or.inl rfl)).elim
      · exact hlt
    · intro hlt
      refine ⟨Or.inr hlt, ?_⟩
      rintro (rfl | hlt')
      · have := polyLt_rank F hlt; omega
      · have := polyLt_rank F hlt; have := polyLt_rank F hlt'; omega
  let polyBot : OrderBot (Poly3 V G k) :=
    { bot := .bot
      bot_le := fun a => by cases a <;> (try exact Or.inl rfl) <;> exact Or.inr trivial }
  let polyTop : OrderTop (Poly3 V G k) :=
    { top := .top
      le_top := fun a => by cases a <;> (try exact Or.inl rfl) <;> exact Or.inr trivial }
  letI := polyBot
  letI := polyTop
  have hstrict : StrictMono (polyRank (V := V) (G := G) (k := k)) := by
    intro a b hab
    exact polyLt_rank F ((hlt_iff a b).mp hab)
  -- Every vertex has at least one incident edge
  have hcardV_ge3 : 3 ≤ Nat.card V := by
    let F0 := F ⟨0, hk_pos⟩
    have hle := Nat.card_le_card_of_injective F0.vertex F0.vertex.injective
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    exact F0.length_ge.trans hle
  have hex_neighbor : ∀ v : V, ∃ w : V, G.Adj v w := by
    intro v
    have hex_other : ∃ u : V, u ≠ v := by
      by_contra h
      push Not at h
      have h1 : Nat.card V = 1 := card_one_iff_exists_unique.mpr ⟨v, h⟩
      omega
    rcases hex_other with ⟨u, huv⟩
    obtain ⟨p⟩ := hGconn v u
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hvw _ => exact ⟨w, hvw⟩
  -- Every edge has a face above it
  have hex_face_of_edge : ∀ e : G.edgeSet, ∃ i : Fin k, UsesSym2 (F i) e.val := by
    intro e
    rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := he
      have h2 := hedge2 x y hxy
      rcases card_two_iff_exists_pair.mp h2 with ⟨⟨i, hi⟩, _, _, _⟩
      exact ⟨i, (usesSym2_mk_iff (F i) x y).mpr hi⟩
  -- Covering property: a ⋖ b → polyRank b = polyRank a + 1
  have hcov : ∀ a b : Poly3 V G k, a ⋖ b → polyRank b = polyRank a + 1 := by
    intro a b hab
    have hlt : polyLt F a b := (hlt_iff a b).mp hab.lt
    cases a with
    | bot =>
      cases b with
      | bot => simp [polyLt] at hlt
      | vert v => rfl
      | edge e =>
        rcases e with ⟨e_val, he⟩
        induction e_val using Sym2.ind with
        | _ x y =>
          exfalso
          exact hab.2 ((hlt_iff .bot (.vert x)).mpr trivial)
            ((hlt_iff (.vert x) (.edge ⟨s(x, y), he⟩)).mpr (Sym2.mem_mk_left x y))
      | face i =>
        let j0 : Fin (F i.down).length := ⟨0, by have := (F i.down).length_ge; omega⟩
        exfalso
        exact hab.2 ((hlt_iff .bot (.vert ((F i.down).vertex j0))).mpr trivial)
          ((hlt_iff (.vert ((F i.down).vertex j0)) (.face i)).mpr ⟨j0, rfl⟩)
      | top =>
        exfalso
        exact hab.2 ((hlt_iff .bot (.face ⟨⟨0, hk_pos⟩⟩)).mpr trivial)
          ((hlt_iff (.face ⟨⟨0, hk_pos⟩⟩) .top).mpr trivial)
    | vert v =>
      cases b with
      | bot | vert _ => simp [polyLt] at hlt
      | edge e => rfl
      | face i =>
        rcases hlt with ⟨j, hj⟩
        let e : G.edgeSet := ⟨s((F i.down).vertex j, (F i.down).vertex (nextIndex j)),
          (F i.down).edge j⟩
        exfalso
        exact hab.2
          ((hlt_iff (.vert v) (.edge e)).mpr (by rw [← hj]; exact Sym2.mem_mk_left _ _))
          ((hlt_iff (.edge e) (.face i)).mpr ⟨j, rfl⟩)
      | top =>
        obtain ⟨w, hvw⟩ := hex_neighbor v
        let e : G.edgeSet := ⟨s(v, w), hvw⟩
        exfalso
        exact hab.2
          ((hlt_iff (.vert v) (.edge e)).mpr (Sym2.mem_mk_left v w))
          ((hlt_iff (.edge e) .top).mpr trivial)
    | edge e =>
      cases b with
      | bot | vert _ | edge _ => simp [polyLt] at hlt
      | face i => rfl
      | top =>
        obtain ⟨i, hi⟩ := hex_face_of_edge e
        exfalso
        exact hab.2
          ((hlt_iff (.edge e) (.face ⟨i⟩)).mpr hi)
          ((hlt_iff (.face ⟨i⟩) .top).mpr trivial)
    | face i =>
      cases b with
      | top => rfl
      | _ => simp [polyLt] at hlt
    | top =>
      cases b <;> simp [polyLt] at hlt
  -- Diamond property
  have hdiamond : ∀ a b : Poly3 V G k, a ≤ b → polyRank b = polyRank a + 2 →
      Nat.card {x : Poly3 V G k // a < x ∧ x < b} = 2 := by
    intro a b hab hrb
    have hlt : polyLt F a b := by
      rcases hab with rfl | h
      · omega
      · exact h
    cases a with
    | bot =>
      cases b with
      | edge e =>
        rcases e with ⟨e_val, he⟩
        induction e_val using Sym2.ind with
        | _ x y =>
          have hxy : x ≠ y := G.ne_of_adj he
          apply card_two_iff_exists_pair.mpr
          refine ⟨⟨.vert x, (hlt_iff _ _).mpr trivial, (hlt_iff _ _).mpr (Sym2.mem_mk_left x y)⟩,
            ⟨.vert y, (hlt_iff _ _).mpr trivial, (hlt_iff _ _).mpr (Sym2.mem_mk_right x y)⟩,
            fun h => hxy (by simpa using congrArg Subtype.val h), fun ⟨z, hz1, hz2⟩ => ?_⟩
          have hz1' := (hlt_iff _ _).mp hz1
          have hz2' := (hlt_iff _ _).mp hz2
          cases z with
          | vert v =>
            rcases Sym2.mem_iff.mp hz2' with rfl | rfl
            · left; rfl
            · right; rfl
          | _ => simp [polyLt] at hz1' hz2'
      | _ => simp [polyRank] at hrb
    | vert v =>
      cases b with
      | face i =>
        rcases hlt with ⟨m, hm⟩
        let e1 : G.edgeSet := ⟨s((F i.down).vertex m, (F i.down).vertex (nextIndex m)), (F i.down).edge m⟩
        let e2 : G.edgeSet :=
          ⟨s((F i.down).vertex (prevIndex m), (F i.down).vertex (nextIndex (prevIndex m))),
            (F i.down).edge (prevIndex m)⟩
        have he1_ne_e2 : e1 ≠ e2 := by
          intro h
          have hval : e1.val = e2.val := congrArg Subtype.val h
          simp only [e1, e2, nextIndex_prevIndex] at hval
          rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact nextIndex_ne_self (by have := (F i.down).length_ge; omega) (prevIndex m)
              (by rw [nextIndex_prevIndex]; exact (F i.down).vertex.injective h1)
          · exact nextIndex_ne_prevIndex (F i.down).length_ge m ((F i.down).vertex.injective h2)
        apply card_two_iff_exists_pair.mpr
        refine ⟨⟨.edge e1, (hlt_iff _ _).mpr (by
            change v ∈ s((F i.down).vertex m, (F i.down).vertex (nextIndex m))
            rw [← hm]; exact Sym2.mem_mk_left _ _),
            (hlt_iff _ _).mpr ⟨m, rfl⟩⟩,
          ⟨.edge e2, (hlt_iff _ _).mpr (by
            change v ∈ s((F i.down).vertex (prevIndex m), (F i.down).vertex (nextIndex (prevIndex m)))
            rw [← hm, nextIndex_prevIndex]; exact Sym2.mem_mk_right _ _),
            (hlt_iff _ _).mpr ⟨prevIndex m, rfl⟩⟩,
          fun h => he1_ne_e2 (by simpa using congrArg Subtype.val h),
          fun ⟨z, hz1, hz2⟩ => ?_⟩
        have hz1' := (hlt_iff _ _).mp hz1
        have hz2' := (hlt_iff _ _).mp hz2
        cases z with
        | edge e =>
          rcases hz2' with ⟨j, hj⟩
          have hv_mem : (F i.down).vertex m ∈ s((F i.down).vertex j, (F i.down).vertex (nextIndex j)) := by
            rw [hm, ← hj]; exact hz1'
          rcases Sym2.mem_iff.mp hv_mem with hmj | hmj
          · have hjm : j = m := ((F i.down).vertex.injective hmj).symm
            left
            apply Subtype.ext; change Poly3.edge e = Poly3.edge e1
            congr 1; apply Subtype.ext; rw [hj, hjm]
          · have hjm : j = prevIndex m := by
              have h1 : nextIndex j = m := ((F i.down).vertex.injective hmj).symm
              rw [← prevIndex_nextIndex j, h1]
            right
            apply Subtype.ext; change Poly3.edge e = Poly3.edge e2
            congr 1; apply Subtype.ext; rw [hj, hjm]
        | _ => simp [polyLt] at hz1' hz2'
      | _ => simp [polyRank] at hrb
    | edge e =>
      cases b with
      | top =>
        rcases e with ⟨e_val, he⟩
        induction e_val using Sym2.ind with
        | _ x y =>
          have hcard := hedge2 x y he
          have hequiv : {z : Poly3 V G k // Poly3.edge ⟨s(x, y), he⟩ < z ∧ z < .top} ≃
              {i : Fin k // UsesEdge (F i) x y} :=
            { toFun := fun ⟨z, hz1, hz2⟩ =>
                match z, hz1, hz2 with
                | .face i, hz1, _ =>
                  ⟨i.down, (usesSym2_mk_iff (F i.down) x y).mp ((hlt_iff _ _).mp hz1)⟩
                | .bot, hz1, _ => by
                  exfalso; have := (hlt_iff _ _).mp hz1; simp [polyLt] at this
                | .vert _, hz1, _ => by
                  exfalso; have := (hlt_iff _ _).mp hz1; simp [polyLt] at this
                | .edge _, hz1, _ => by
                  exfalso; have := (hlt_iff _ _).mp hz1; simp [polyLt] at this
                | .top, _, hz2 => by
                  exfalso; have := (hlt_iff _ _).mp hz2; simp [polyLt] at this
              invFun := fun ⟨i, hi⟩ =>
                ⟨.face ⟨i⟩, (hlt_iff _ _).mpr ((usesSym2_mk_iff (F i) x y).mpr hi),
                  (hlt_iff _ _).mpr trivial⟩
              left_inv := fun ⟨z, hz1, hz2⟩ => by
                cases z with
                | face i => rfl
                | bot | vert _ | edge _ =>
                  exfalso; have := (hlt_iff _ _).mp hz1; simp [polyLt] at this
                | top =>
                  exfalso; have := (hlt_iff _ _).mp hz2; simp [polyLt] at this
              right_inv := fun ⟨_, _⟩ => rfl }
          exact (Nat.card_congr hequiv).trans hcard
      | _ => simp [polyRank] at hrb
    | face _ => cases b <;> simp [polyRank] at hrb
    | top => cases b <;> simp [polyRank] at hrb
  -- Helper: section flag characterization for each gap
  have hflag_gap_le1 : ∀ a b : Poly3 V G k, a ≤ b → polyRank b ≤ polyRank a + 1 →
      ∀ C : Set (Poly3 V G k), IsSectionFlag a b C → C = ∅ := by
    intro a b _ hgap C hC
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h1 := hstrict (hC.1.1 hx).1
    have h2 := hstrict (hC.1.1 hx).2
    omega
  have hflag_gap2 : ∀ a b : Poly3 V G k, a ≤ b → polyRank b = polyRank a + 2 →
      ∀ C : Set (Poly3 V G k), IsSectionFlag a b C →
        ∃ x : Poly3 V G k, a < x ∧ x < b ∧ C = {x} := by
    intro a b hab hgap C hC
    rcases card_two_iff_exists_pair.mp (hdiamond a b hab hgap) with ⟨⟨x1, hx1a, hx1b⟩, _, _, _⟩
    have hne : C.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      have hchain : IsSectionChain a b {x1} :=
        ⟨by intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨hx1a, hx1b⟩,
          isChain_singleton _⟩
      have heq := hC.2 {x1} hchain (Set.empty_subset _)
      have : x1 ∈ (∅ : Set (Poly3 V G k)) := by rw [← heq]; exact Set.mem_singleton _
      exact this
    rcases hne with ⟨x, hxC⟩
    refine ⟨x, (hC.1.1 hxC).1, (hC.1.1 hxC).2, ?_⟩
    ext y
    constructor
    · intro hyC
      rw [Set.mem_singleton_iff]
      by_contra hne'
      have hrx : polyRank x = polyRank a + 1 := by
        have h1 := hstrict (hC.1.1 hxC).1; have h2 := hstrict (hC.1.1 hxC).2; omega
      have hry : polyRank y = polyRank a + 1 := by
        have h1 := hstrict (hC.1.1 hyC).1; have h2 := hstrict (hC.1.1 hyC).2; omega
      rcases hC.1.2 hyC hxC hne' with hle | hle
      · have := hstrict (lt_of_le_of_ne hle hne'); omega
      · have := hstrict (lt_of_le_of_ne hle (Ne.symm hne')); omega
    · intro hy; rw [Set.mem_singleton_iff.mp hy]; exact hxC
  -- Section flags in [bot, face i]
  have hbot_face_flag_mk : ∀ (i : ULift.{u} (Fin k)) (v : V) (e : G.edgeSet),
      v ∈ e.val → UsesSym2 (F i.down) e.val →
      IsSectionFlag (Poly3.bot : Poly3 V G k) (Poly3.face i) {Poly3.vert v, Poly3.edge e} := by
    intro i v e hve hei
    have hvi : polyLt F (.vert v) (.face i) := polyLt_trans F (b := .edge e) hve hei
    have hchain : IsSectionChain (Poly3.bot : Poly3 V G k) (Poly3.face i) {Poly3.vert v, Poly3.edge e} := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases hz with rfl | rfl
        · exact ⟨(hlt_iff _ _).mpr trivial, (hlt_iff _ _).mpr hvi⟩
        · exact ⟨(hlt_iff _ _).mpr trivial, (hlt_iff _ _).mpr hei⟩
      · intro x hx y hy hxy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact Or.inl ((hlt_iff (.vert v) (.edge e)).mpr hve).le
        · exact Or.inr ((hlt_iff (.vert v) (.edge e)).mpr hve).le
        · exact (hxy rfl).elim
    refine ⟨hchain, fun D hD hsub => Set.Subset.antisymm (fun z hzD => ?_) hsub⟩
    have h1 : 0 < polyRank z := hstrict (hD.1 hzD).1
    have h2 : polyRank z < 3 := hstrict (hD.1 hzD).2
    have hrz : polyRank z = 1 ∨ polyRank z = 2 := by omega
    rcases hrz with hr1 | hr2
    · by_cases hzeq : z = .vert v
      · subst hzeq; exact Set.mem_insert _ _
      · have hvD : Poly3.vert v ∈ D := hsub (Set.mem_insert _ _)
        rcases hD.2 hzD hvD hzeq with hle | hle
        · have hlt' : polyRank z < 1 := hstrict (lt_of_le_of_ne hle hzeq); omega
        · have hlt' : 1 < polyRank z := hstrict (lt_of_le_of_ne hle (Ne.symm hzeq)); omega
    · by_cases hzeq : z = .edge e
      · subst hzeq; exact Set.mem_insert_of_mem _ rfl
      · have heD : Poly3.edge e ∈ D := hsub (Set.mem_insert_of_mem _ rfl)
        rcases hD.2 hzD heD hzeq with hle | hle
        · have hlt' : polyRank z < 2 := hstrict (lt_of_le_of_ne hle hzeq); omega
        · have hlt' : 2 < polyRank z := hstrict (lt_of_le_of_ne hle (Ne.symm hzeq)); omega
  have hbot_face_conn : ∀ i : ULift.{u} (Fin k),
      ∀ C D : {S : Set (Poly3 V G k) // IsSectionFlag .bot (.face i) S},
        Relation.ReflTransGen
          (fun E Fl : {S : Set (Poly3 V G k) // IsSectionFlag .bot (.face i) S} =>
            AdjacentFlags E.val Fl.val) C D := by
    intro i
    let Fi := F i.down
    let edgeAt : Fin Fi.length → G.edgeSet := fun m =>
      ⟨s(Fi.vertex m, Fi.vertex (nextIndex m)), Fi.edge m⟩
    let flagFwd : Fin Fi.length → {S : Set (Poly3 V G k) // IsSectionFlag .bot (.face i) S} :=
      fun m => ⟨{.vert (Fi.vertex m), .edge (edgeAt m)},
        hbot_face_flag_mk i (Fi.vertex m) (edgeAt m) (Sym2.mem_mk_left _ _) ⟨m, rfl⟩⟩
    let flagBwd : Fin Fi.length → {S : Set (Poly3 V G k) // IsSectionFlag .bot (.face i) S} :=
      fun m => ⟨{.vert (Fi.vertex (nextIndex m)), .edge (edgeAt m)},
        hbot_face_flag_mk i (Fi.vertex (nextIndex m)) (edgeAt m) (Sym2.mem_mk_right _ _) ⟨m, rfl⟩⟩
    have hadj_fb : ∀ m : Fin Fi.length,
        AdjacentFlags (flagFwd m).val (flagBwd m).val := by
      intro m
      refine adjacentFlags_insert_swap ?_ ?_ ?_
      · simp
      · simp
      · intro h
        exact nextIndex_ne_self (by have := Fi.length_ge; omega) m
          (Fi.vertex.injective (by simpa using h)).symm
    have hadj_bf : ∀ m : Fin Fi.length,
        AdjacentFlags (flagBwd m).val (flagFwd (nextIndex m)).val := by
      intro m
      have h1 : (flagBwd m).val = insert (.edge (edgeAt m)) {.vert (Fi.vertex (nextIndex m))} := by
        ext x; simp [flagBwd, or_comm]
      have h2 : (flagFwd (nextIndex m)).val =
          insert (.edge (edgeAt (nextIndex m))) {.vert (Fi.vertex (nextIndex m))} := by
        ext x; simp [flagFwd, or_comm]
      rw [h1, h2]
      refine adjacentFlags_insert_swap (by simp) (by simp) ?_
      intro h
      have hval : (edgeAt m).val = (edgeAt (nextIndex m)).val :=
        congrArg Subtype.val (Poly3.edge.inj h)
      rcases Sym2.eq_iff.mp hval with ⟨h1', _⟩ | ⟨h1', _⟩
      · exact nextIndex_ne_self (by have := Fi.length_ge; omega) m
          (Fi.vertex.injective h1').symm
      · have hprev : prevIndex (nextIndex m) = m := prevIndex_nextIndex m
        exact nextIndex_ne_prevIndex Fi.length_ge (nextIndex m)
          (by rw [hprev]; exact (Fi.vertex.injective h1').symm)
    let m0 : Fin Fi.length := ⟨0, by have := Fi.length_ge; omega⟩
    have hreach_m : ∀ t : ℕ, (ht : t < Fi.length) →
        Relation.ReflTransGen
          (fun E Fl : {S : Set (Poly3 V G k) // IsSectionFlag .bot (.face i) S} =>
            AdjacentFlags E.val Fl.val)
          (flagFwd m0) (flagFwd ⟨t, ht⟩) := by
      intro t
      induction t with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hnext : nextIndex ⟨t, by omega⟩ = ⟨t + 1, ht⟩ := by
          ext; simp [nextIndex, Nat.mod_eq_of_lt ht]
        have h1 := Relation.ReflTransGen.tail hprev (hadj_fb ⟨t, by omega⟩)
        have h2 := Relation.ReflTransGen.tail h1 (hadj_bf ⟨t, by omega⟩)
        simpa [hnext] using h2
    have hreach_all : ∀ C : {S : Set (Poly3 V G k) // IsSectionFlag .bot (.face i) S},
        Relation.ReflTransGen
          (fun E Fl : {S : Set (Poly3 V G k) // IsSectionFlag .bot (.face i) S} =>
            AdjacentFlags E.val Fl.val) (flagFwd m0) C := by
      intro C
      -- Extract the edge e ∈ C and vertex v ∈ C
      have hex_ve : ∃ v : V, ∃ e : G.edgeSet, v ∈ e.val ∧ UsesSym2 Fi e.val ∧
          C.val = {.vert v, .edge e} := by
        have hex_e : ∃ e : G.edgeSet, Poly3.edge e ∈ C.val := by
          by_contra hno
          push Not at hno
          have hex_v : ∃ v : V, Poly3.vert v ∈ C.val := by
            by_contra hnov
            push Not at hnov
            have hCemp : C.val = ∅ := by
              ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
              have h1 := hstrict (C.prop.1.1 hz).1
              have h2 := hstrict (C.prop.1.1 hz).2
              cases z with
              | vert v => exact hnov v hz
              | edge e => exact hno e hz
              | _ => simp [polyRank] at h1 h2
            let hflag0 := flagFwd m0
            have hsub : C.val ⊆ hflag0.val := by rw [hCemp]; exact Set.empty_subset _
            have heq := C.prop.2 hflag0.val hflag0.prop.1 hsub
            have : Poly3.edge (edgeAt m0) ∈ C.val := by
              rw [← heq]; exact Set.mem_insert_of_mem _ rfl
            exact hno (edgeAt m0) this
          rcases hex_v with ⟨v, hvC⟩
          have hvi : polyLt F (.vert v) (.face i) := (hlt_iff _ _).mp (C.prop.1.1 hvC).2
          rcases hvi with ⟨m, hm⟩
          have hCeq : C.val = {.vert v} := by
            ext z
            constructor
            · intro hz
              have h1 := hstrict (C.prop.1.1 hz).1
              have h2 := hstrict (C.prop.1.1 hz).2
              cases z with
              | vert w =>
                rw [Set.mem_singleton_iff]
                by_contra hne
                rcases C.prop.1.2 hz hvC hne with hle | hle
                · have := hstrict (lt_of_le_of_ne hle hne); simp [polyRank] at this
                · have := hstrict (lt_of_le_of_ne hle (Ne.symm hne)); simp [polyRank] at this
              | edge e => exact (hno e hz).elim
              | _ => simp [polyRank] at h1 h2
            · intro hz; rw [Set.mem_singleton_iff.mp hz]; exact hvC
          have hfl := hbot_face_flag_mk i v (edgeAt m)
            (by rw [← hm]; exact Sym2.mem_mk_left _ _) ⟨m, rfl⟩
          have heq := C.prop.2 {.vert v, .edge (edgeAt m)} hfl.1 (by rw [hCeq]; simp)
          have : Poly3.edge (edgeAt m) ∈ C.val := by
            rw [← heq]; exact Set.mem_insert_of_mem _ rfl
          exact hno (edgeAt m) this
        rcases hex_e with ⟨e, heC⟩
        have hei : UsesSym2 Fi e.val := (hlt_iff _ _).mp (C.prop.1.1 heC).2
        have hex_v : ∃ v : V, Poly3.vert v ∈ C.val := by
          by_contra hnov
          push Not at hnov
          have hCeq : C.val = {.edge e} := by
            ext z
            constructor
            · intro hz
              have h1 := hstrict (C.prop.1.1 hz).1
              have h2 := hstrict (C.prop.1.1 hz).2
              cases z with
              | edge e' =>
                rw [Set.mem_singleton_iff]
                by_contra hne
                rcases C.prop.1.2 hz heC hne with hle | hle
                · have := hstrict (lt_of_le_of_ne hle hne); simp [polyRank] at this
                · have := hstrict (lt_of_le_of_ne hle (Ne.symm hne)); simp [polyRank] at this
              | vert v => exact (hnov v hz).elim
              | _ => simp [polyRank] at h1 h2
            · intro hz; rw [Set.mem_singleton_iff.mp hz]; exact heC
          rcases hei with ⟨m, hm⟩
          have hfl := hbot_face_flag_mk i (Fi.vertex m) e
            (by rw [hm]; exact Sym2.mem_mk_left _ _) ⟨m, hm⟩
          have heq := C.prop.2 {.vert (Fi.vertex m), .edge e} hfl.1 (by rw [hCeq]; simp)
          have : Poly3.vert (Fi.vertex m) ∈ C.val := by
            rw [← heq]; exact Set.mem_insert _ _
          exact hnov (Fi.vertex m) this
        rcases hex_v with ⟨v, hvC⟩
        have hve : v ∈ e.val := by
          have hne : (Poly3.vert v : Poly3 V G k) ≠ .edge e := by simp
          rcases C.prop.1.2 hvC heC hne with hle | hle
          · exact (hlt_iff _ _).mp (lt_of_le_of_ne hle hne)
          · have := hstrict (lt_of_le_of_ne hle (Ne.symm hne)); simp [polyRank] at this
        have hfl := hbot_face_flag_mk i v e hve hei
        have hsub : ({.vert v, .edge e} : Set (Poly3 V G k)) ⊆ C.val := by
          intro z hz; rcases hz with rfl | rfl; exact hvC; exact heC
        exact ⟨v, e, hve, hei, hfl.2 C.val C.prop.1 hsub⟩
      rcases hex_ve with ⟨v, e, hve, ⟨m, hm⟩, hCeq⟩
      have he_eq : e = edgeAt m := Subtype.ext hm
      subst he_eq
      have hv_mem : v ∈ s(Fi.vertex m, Fi.vertex (nextIndex m)) := hve
      rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
      · have hC_eq : C = flagFwd m := Subtype.ext hCeq
        rw [hC_eq]
        exact hreach_m m.val m.isLt
      · have hC_eq : C = flagBwd m := Subtype.ext hCeq
        rw [hC_eq]
        exact Relation.ReflTransGen.tail (hreach_m m.val m.isLt) (hadj_fb m)
    intro C D
    exact (reflTransGen_adjacentFlags_symm (hreach_all C)).trans (hreach_all D)
  -- Section flags in [vert v, top]
  have hvert_top_flag_mk : ∀ (v : V) (e : G.edgeSet) (i : ULift.{u} (Fin k)),
      v ∈ e.val → UsesSym2 (F i.down) e.val →
      IsSectionFlag (Poly3.vert v : Poly3 V G k) Poly3.top {Poly3.edge e, Poly3.face i} := by
    intro v e i hve hei
    have hvi : polyLt F (.vert v) (.face i) := polyLt_trans F (b := .edge e) hve hei
    have hchain : IsSectionChain (Poly3.vert v : Poly3 V G k) Poly3.top {Poly3.edge e, Poly3.face i} := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases hz with rfl | rfl
        · exact ⟨(hlt_iff _ _).mpr hve, (hlt_iff _ _).mpr trivial⟩
        · exact ⟨(hlt_iff _ _).mpr hvi, (hlt_iff _ _).mpr trivial⟩
      · intro x hx y hy hxy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact Or.inl ((hlt_iff (.edge e) (.face i)).mpr hei).le
        · exact Or.inr ((hlt_iff (.edge e) (.face i)).mpr hei).le
        · exact (hxy rfl).elim
    refine ⟨hchain, fun D hD hsub => Set.Subset.antisymm (fun z hzD => ?_) hsub⟩
    have h1 : 1 < polyRank z := hstrict (hD.1 hzD).1
    have h2 : polyRank z < 4 := hstrict (hD.1 hzD).2
    have hrz : polyRank z = 2 ∨ polyRank z = 3 := by omega
    rcases hrz with hr2 | hr3
    · by_cases hzeq : z = .edge e
      · subst hzeq; exact Set.mem_insert _ _
      · have heD : Poly3.edge e ∈ D := hsub (Set.mem_insert _ _)
        rcases hD.2 hzD heD hzeq with hle | hle
        · have hlt' : polyRank z < 2 := hstrict (lt_of_le_of_ne hle hzeq); omega
        · have hlt' : 2 < polyRank z := hstrict (lt_of_le_of_ne hle (Ne.symm hzeq)); omega
    · by_cases hzeq : z = .face i
      · subst hzeq; exact Set.mem_insert_of_mem _ rfl
      · have hiD : Poly3.face i ∈ D := hsub (Set.mem_insert_of_mem _ rfl)
        rcases hD.2 hzD hiD hzeq with hle | hle
        · have hlt' : polyRank z < 3 := hstrict (lt_of_le_of_ne hle hzeq); omega
        · have hlt' : 3 < polyRank z := hstrict (lt_of_le_of_ne hle (Ne.symm hzeq)); omega
  have hvert_top_decomp : ∀ (v : V) (C : Set (Poly3 V G k)),
      IsSectionFlag (.vert v) .top C →
      ∃ (w : {u : V // G.Adj v u}) (i : ULift.{u} (Fin k)),
        UsesEdge (F i.down) v w.val ∧
        C = {.edge ⟨s(v, w.val), w.prop⟩, .face i} := by
    intro v C hC
    have hex_e : ∃ e : G.edgeSet, Poly3.edge e ∈ C := by
      by_contra hno
      push Not at hno
      have hex_i : ∃ i : ULift.{u} (Fin k), Poly3.face i ∈ C := by
        by_contra hnoi
        push Not at hnoi
        have hCemp : C = ∅ := by
          ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
          have h1 := hstrict (hC.1.1 hz).1
          have h2 := hstrict (hC.1.1 hz).2
          cases z with
          | edge e => exact hno e hz
          | face i => exact hnoi i hz
          | _ => simp [polyRank] at h1 h2
        obtain ⟨w, hvw⟩ := hex_neighbor v
        obtain ⟨i, hi⟩ := hex_face_of_edge ⟨s(v, w), hvw⟩
        have hfl := hvert_top_flag_mk v ⟨s(v, w), hvw⟩ ⟨i⟩ (Sym2.mem_mk_left v w) hi
        have heq := hC.2 _ hfl.1 (by rw [hCemp]; exact Set.empty_subset _)
        have : Poly3.edge ⟨s(v, w), hvw⟩ ∈ C := by rw [← heq]; exact Set.mem_insert _ _
        exact hno _ this
      rcases hex_i with ⟨i, hiC⟩
      have hvi : polyLt F (.vert v) (.face i) := (hlt_iff _ _).mp (hC.1.1 hiC).1
      rcases hvi with ⟨m, hm⟩
      let e : G.edgeSet := ⟨s((F i.down).vertex m, (F i.down).vertex (nextIndex m)),
        (F i.down).edge m⟩
      have hCeq : C = {.face i} := by
        ext z
        constructor
        · intro hz
          have h1 := hstrict (hC.1.1 hz).1
          have h2 := hstrict (hC.1.1 hz).2
          cases z with
          | face j =>
            rw [Set.mem_singleton_iff]
            by_contra hne
            rcases hC.1.2 hz hiC hne with hle | hle
            · have := hstrict (lt_of_le_of_ne hle hne); simp [polyRank] at this
            · have := hstrict (lt_of_le_of_ne hle (Ne.symm hne)); simp [polyRank] at this
          | edge e' => exact (hno e' hz).elim
          | _ => simp [polyRank] at h1 h2
        · intro hz; rw [Set.mem_singleton_iff.mp hz]; exact hiC
      have hfl := hvert_top_flag_mk v e i (by rw [← hm]; exact Sym2.mem_mk_left _ _) ⟨m, rfl⟩
      have heq := hC.2 _ hfl.1 (by rw [hCeq]; simp)
      have : Poly3.edge e ∈ C := by rw [← heq]; exact Set.mem_insert _ _
      exact hno e this
    rcases hex_e with ⟨e, heC⟩
    have hve : v ∈ e.val := (hlt_iff _ _).mp (hC.1.1 heC).1
    have hex_i : ∃ i : ULift.{u} (Fin k), Poly3.face i ∈ C := by
      by_contra hnoi
      push Not at hnoi
      have hCeq : C = {.edge e} := by
        ext z
        constructor
        · intro hz
          have h1 := hstrict (hC.1.1 hz).1
          have h2 := hstrict (hC.1.1 hz).2
          cases z with
          | edge e' =>
            rw [Set.mem_singleton_iff]
            by_contra hne
            rcases hC.1.2 hz heC hne with hle | hle
            · have := hstrict (lt_of_le_of_ne hle hne); simp [polyRank] at this
            · have := hstrict (lt_of_le_of_ne hle (Ne.symm hne)); simp [polyRank] at this
          | face i => exact (hnoi i hz).elim
          | _ => simp [polyRank] at h1 h2
        · intro hz; rw [Set.mem_singleton_iff.mp hz]; exact heC
      obtain ⟨i, hi⟩ := hex_face_of_edge e
      have hfl := hvert_top_flag_mk v e ⟨i⟩ hve hi
      have heq := hC.2 _ hfl.1 (by rw [hCeq]; simp)
      have : Poly3.face ⟨i⟩ ∈ C := by rw [← heq]; exact Set.mem_insert_of_mem _ rfl
      exact hnoi ⟨i⟩ this
    rcases hex_i with ⟨i, hiC⟩
    have hei : UsesSym2 (F i.down) e.val := by
      have hne : (Poly3.edge e : Poly3 V G k) ≠ .face i := by simp
      rcases hC.1.2 heC hiC hne with hle | hle
      · exact (hlt_iff _ _).mp (lt_of_le_of_ne hle hne)
      · have := hstrict (lt_of_le_of_ne hle (Ne.symm hne)); simp [polyRank] at this
    have hfl := hvert_top_flag_mk v e i hve hei
    have hsub : ({.edge e, .face i} : Set (Poly3 V G k)) ⊆ C := by
      intro z hz; rcases hz with rfl | rfl; exact heC; exact hiC
    have hCeq : C = {.edge e, .face i} := hfl.2 C hC.1 hsub
    rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp hve with hvx | hvy
      · subst hvx
        exact ⟨⟨y, he⟩, i, (usesSym2_mk_iff (F i.down) v y).mp hei, hCeq⟩
      · subst hvy
        have hsym : s(x, v) = s(v, x) := Sym2.eq_swap
        have huse : UsesEdge (F i.down) v x :=
          (usesSym2_mk_iff (F i.down) v x).mp (hsym ▸ hei)
        refine ⟨⟨x, he.symm⟩, i, huse, ?_⟩
        rw [hCeq]
        congr 2
        exact Subtype.ext hsym
  have hvert_top_conn : ∀ (v : V),
      ∀ C D : {S : Set (Poly3 V G k) // IsSectionFlag (.vert v) .top S},
        Relation.ReflTransGen
          (fun E Fl : {S : Set (Poly3 V G k) // IsSectionFlag (.vert v) .top S} =>
            AdjacentFlags E.val Fl.val) C D := by
    intro v C D
    obtain ⟨a, i1, ha1, hCeq⟩ := hvert_top_decomp v C.val C.prop
    obtain ⟨b, i2, hb2, hDeq⟩ := hvert_top_decomp v D.val D.prop
    let mkFl : ∀ (w : {u : V // G.Adj v u}) (i : Fin k), UsesEdge (F i) v w.val →
        {S : Set (Poly3 V G k) // IsSectionFlag (.vert v) .top S} :=
      fun w i hw => ⟨{.edge ⟨s(v, w.val), w.prop⟩, .face ⟨i⟩},
        hvert_top_flag_mk v ⟨s(v, w.val), w.prop⟩ ⟨i⟩ (Sym2.mem_mk_left _ _)
          ((usesSym2_mk_iff (F i) v w.val).mpr hw)⟩
    have hswitch_face : ∀ (w : {u : V // G.Adj v u}) (j1 j2 : Fin k)
        (h1 : UsesEdge (F j1) v w.val) (h2 : UsesEdge (F j2) v w.val),
        Relation.ReflTransGen
          (fun E Fl : {S : Set (Poly3 V G k) // IsSectionFlag (.vert v) .top S} =>
            AdjacentFlags E.val Fl.val) (mkFl w j1 h1) (mkFl w j2 h2) := by
      intro w j1 j2 h1 h2
      by_cases hj : j1 = j2
      · subst hj; exact Relation.ReflTransGen.refl
      · apply Relation.ReflTransGen.single
        have hs1 : (mkFl w j1 h1).val = insert (.face ⟨j1⟩) {.edge ⟨s(v, w.val), w.prop⟩} := by
          ext x; simp [mkFl, or_comm]
        have hs2 : (mkFl w j2 h2).val = insert (.face ⟨j2⟩) {.edge ⟨s(v, w.val), w.prop⟩} := by
          ext x; simp [mkFl, or_comm]
        rw [hs1, hs2]
        exact adjacentFlags_insert_swap (by simp) (by simp) (fun h => hj (by simpa using h))
    have hswitch_edge : ∀ (w1 w2 : {u : V // G.Adj v u}) (j : Fin k)
        (h1 : UsesEdge (F j) v w1.val) (h2 : UsesEdge (F j) v w2.val),
        w1 ≠ w2 →
        AdjacentFlags (mkFl w1 j h1).val (mkFl w2 j h2).val := by
      intro w1 w2 j h1 h2 hne
      refine adjacentFlags_insert_swap (by simp) (by simp) ?_
      intro h
      have hval : s(v, w1.val) = s(v, w2.val) :=
        congrArg Subtype.val (Poly3.edge.inj h)
      rcases Sym2.eq_iff.mp hval with ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact hne (Subtype.ext h2')
      · exact w2.prop.ne h1'
    have hlink_ab := hlink v a b
    have hwalk : ∀ u : {u : V // G.Adj v u},
        Relation.ReflTransGen
          (fun x y : {u : V // G.Adj v u} =>
            x ≠ y ∧ ∃ j : Fin k, UsesEdge (F j) v x.val ∧ UsesEdge (F j) v y.val) a u →
        ∀ (ju : Fin k) (hju : UsesEdge (F ju) v u.val),
        Relation.ReflTransGen
          (fun E Fl : {S : Set (Poly3 V G k) // IsSectionFlag (.vert v) .top S} =>
            AdjacentFlags E.val Fl.val) (mkFl a i1.down ha1) (mkFl u ju hju) := by
      intro u hrel
      induction hrel with
      | refl =>
        intro ju hju
        exact hswitch_face a i1.down ju ha1 hju
      | @tail x y _ hxy ih =>
        intro jy hjy
        rcases hxy with ⟨hxy_ne, j, hjx, hjy'⟩
        have h1 := ih j hjx
        have h2 := Relation.ReflTransGen.tail h1 (hswitch_edge x y j hjx hjy' hxy_ne)
        exact h2.trans (hswitch_face y j jy hjy' hjy)
    have hC_eq : C = mkFl a i1.down ha1 := Subtype.ext hCeq
    have hD_eq : D = mkFl b i2.down hb2 := Subtype.ext hDeq
    rw [hC_eq, hD_eq]
    exact hwalk b hlink_ab i2.down hb2
  -- Section flags in [bot, top]
  have hbot_top_flag_mk : ∀ (v : V) (e : G.edgeSet) (i : ULift.{u} (Fin k)),
      v ∈ e.val → UsesSym2 (F i.down) e.val →
      IsSectionFlag (Poly3.bot : Poly3 V G k) Poly3.top {Poly3.vert v, Poly3.edge e, Poly3.face i} := by
    intro v e i hve hei
    have hvi : polyLt F (.vert v) (.face i) := polyLt_trans F (b := .edge e) hve hei
    have hchain : IsSectionChain (Poly3.bot : Poly3 V G k) Poly3.top {Poly3.vert v, Poly3.edge e, Poly3.face i} := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases hz with rfl | rfl | rfl <;> exact ⟨(hlt_iff _ _).mpr trivial, (hlt_iff _ _).mpr trivial⟩
      · intro x hx y hy hxy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact Or.inl ((hlt_iff (.vert v) (.edge e)).mpr hve).le
        · exact Or.inl ((hlt_iff (.vert v) (.face i)).mpr hvi).le
        · exact Or.inr ((hlt_iff (.vert v) (.edge e)).mpr hve).le
        · exact (hxy rfl).elim
        · exact Or.inl ((hlt_iff (.edge e) (.face i)).mpr hei).le
        · exact Or.inr ((hlt_iff (.vert v) (.face i)).mpr hvi).le
        · exact Or.inr ((hlt_iff (.edge e) (.face i)).mpr hei).le
        · exact (hxy rfl).elim
    refine ⟨hchain, fun D hD hsub => Set.Subset.antisymm (fun z hzD => ?_) hsub⟩
    have h1 : 0 < polyRank z := hstrict (hD.1 hzD).1
    have h2 : polyRank z < 4 := hstrict (hD.1 hzD).2
    have hrz : polyRank z = 1 ∨ polyRank z = 2 ∨ polyRank z = 3 := by omega
    rcases hrz with hr1 | hr2 | hr3
    · by_cases hzeq : z = .vert v
      · subst hzeq; exact Set.mem_insert _ _
      · have hvD : Poly3.vert v ∈ D := hsub (Set.mem_insert _ _)
        rcases hD.2 hzD hvD hzeq with hle | hle
        · have hlt' : polyRank z < 1 := hstrict (lt_of_le_of_ne hle hzeq); omega
        · have hlt' : 1 < polyRank z := hstrict (lt_of_le_of_ne hle (Ne.symm hzeq)); omega
    · by_cases hzeq : z = .edge e
      · subst hzeq; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · have heD : Poly3.edge e ∈ D := hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        rcases hD.2 hzD heD hzeq with hle | hle
        · have hlt' : polyRank z < 2 := hstrict (lt_of_le_of_ne hle hzeq); omega
        · have hlt' : 2 < polyRank z := hstrict (lt_of_le_of_ne hle (Ne.symm hzeq)); omega
    · by_cases hzeq : z = .face i
      · subst hzeq; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
      · have hiD : Poly3.face i ∈ D := hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
        rcases hD.2 hzD hiD hzeq with hle | hle
        · have hlt' : polyRank z < 3 := hstrict (lt_of_le_of_ne hle hzeq); omega
        · have hlt' : 3 < polyRank z := hstrict (lt_of_le_of_ne hle (Ne.symm hzeq)); omega
  have hbot_top_decomp : ∀ C : Set (Poly3 V G k), IsSectionFlag .bot .top C →
      ∃ (v : V) (e : G.edgeSet) (i : ULift.{u} (Fin k)),
        v ∈ e.val ∧ UsesSym2 (F i.down) e.val ∧
        C = {.vert v, .edge e, .face i} := by
    intro C hC
    -- Step 1: C contains a vertex v
    have hex_v : ∃ v : V, Poly3.vert v ∈ C := by
      by_contra hnov
      push Not at hnov
      -- Check if C has an edge or face or is empty
      by_cases he : ∃ e : G.edgeSet, Poly3.edge e ∈ C
      · rcases he with ⟨e, heC⟩
        rcases e with ⟨e_val, h_adj⟩
        induction e_val using Sym2.ind with
        | _ x y =>
          have hchain : IsSectionChain .bot .top (insert (.vert x) C) := by
            refine ⟨?_, ?_⟩
            · intro z hz
              rcases Set.mem_insert_iff.mp hz with rfl | hzC
              · exact ⟨(hlt_iff _ _).mpr trivial, (hlt_iff _ _).mpr trivial⟩
              · exact hC.1.1 hzC
            · intro a ha b hb hab
              rcases Set.mem_insert_iff.mp ha with rfl | haC
              · rcases Set.mem_insert_iff.mp hb with rfl | hbC
                · exact (hab rfl).elim
                · have h1 := hstrict (hC.1.1 hbC).1
                  have h2 := hstrict (hC.1.1 hbC).2
                  cases b with
                  | vert w => exact (hnov w hbC).elim
                  | edge e' =>
                    have he' : e' = ⟨s(x, y), h_adj⟩ := by
                      by_contra hne
                      rcases hC.1.2 hbC heC (fun h => hne (by simpa using h)) with hle | hle
                      · have := hstrict (lt_of_le_of_ne hle (fun h => hne (by simpa using h)))
                        simp [polyRank] at this
                      · have := hstrict (lt_of_le_of_ne hle (fun h => hne (by simpa using h.symm)))
                        simp [polyRank] at this
                    subst he'
                    exact Or.inl ((hlt_iff (.vert x) (.edge ⟨s(x, y), h_adj⟩)).mpr
                      (Sym2.mem_mk_left x y)).le
                  | face i =>
                    have hei : Poly3.edge ⟨s(x, y), h_adj⟩ < .face i := by
                      rcases hC.1.2 heC hbC (by simp) with hle | hle
                      · exact lt_of_le_of_ne hle (by simp)
                      · have := hstrict (lt_of_le_of_ne hle (by simp)); simp [polyRank] at this
                    exact Or.inl (((hlt_iff (.vert x) (.edge ⟨s(x, y), h_adj⟩)).mpr
                      (Sym2.mem_mk_left x y)).trans hei).le
                  | _ => simp [polyRank] at h1 h2
              · rcases Set.mem_insert_iff.mp hb with rfl | hbC
                · have h1 := hstrict (hC.1.1 haC).1
                  have h2 := hstrict (hC.1.1 haC).2
                  cases a with
                  | vert w => exact (hnov w haC).elim
                  | edge e' =>
                    have he' : e' = ⟨s(x, y), h_adj⟩ := by
                      by_contra hne
                      rcases hC.1.2 haC heC (fun h => hne (by simpa using h)) with hle | hle
                      · have := hstrict (lt_of_le_of_ne hle (fun h => hne (by simpa using h)))
                        simp [polyRank] at this
                      · have := hstrict (lt_of_le_of_ne hle (fun h => hne (by simpa using h.symm)))
                        simp [polyRank] at this
                    subst he'
                    exact Or.inr ((hlt_iff (.vert x) (.edge ⟨s(x, y), h_adj⟩)).mpr
                      (Sym2.mem_mk_left x y)).le
                  | face i =>
                    have hei : Poly3.edge ⟨s(x, y), h_adj⟩ < .face i := by
                      rcases hC.1.2 heC haC (by simp) with hle | hle
                      · exact lt_of_le_of_ne hle (by simp)
                      · have := hstrict (lt_of_le_of_ne hle (by simp)); simp [polyRank] at this
                    exact Or.inr (((hlt_iff (.vert x) (.edge ⟨s(x, y), h_adj⟩)).mpr
                      (Sym2.mem_mk_left x y)).trans hei).le
                  | _ => simp [polyRank] at h1 h2
                · exact hC.1.2 haC hbC hab
          have heq := hC.2 _ hchain (Set.subset_insert _ _)
          exact hnov x (by rw [← heq]; exact Set.mem_insert _ _)
      · push Not at he
        by_cases hi : ∃ i : ULift.{u} (Fin k), Poly3.face i ∈ C
        · rcases hi with ⟨i, hiC⟩
          have hCeq : C = {.face i} := by
            ext z
            constructor
            · intro hz
              have h1 := hstrict (hC.1.1 hz).1
              have h2 := hstrict (hC.1.1 hz).2
              cases z with
              | vert v => exact (hnov v hz).elim
              | edge e => exact (he e hz).elim
              | face j =>
                rw [Set.mem_singleton_iff]
                by_contra hne
                rcases hC.1.2 hz hiC hne with hle | hle
                · have := hstrict (lt_of_le_of_ne hle hne); simp [polyRank] at this
                · have := hstrict (lt_of_le_of_ne hle (Ne.symm hne)); simp [polyRank] at this
              | _ => simp [polyRank] at h1 h2
            · intro hz; rw [Set.mem_singleton_iff.mp hz]; exact hiC
          let j0 : Fin (F i.down).length := ⟨0, by have := (F i.down).length_ge; omega⟩
          let e0 : G.edgeSet :=
            ⟨s((F i.down).vertex j0, (F i.down).vertex (nextIndex j0)), (F i.down).edge j0⟩
          have hfl := hbot_top_flag_mk ((F i.down).vertex j0) e0 i (Sym2.mem_mk_left _ _) ⟨j0, rfl⟩
          have heq := hC.2 _ hfl.1 (by rw [hCeq]; simp)
          exact hnov _ (by rw [← heq]; exact Set.mem_insert _ _)
        · push Not at hi
          have hCemp : C = ∅ := by
            ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
            have h1 := hstrict (hC.1.1 hz).1
            have h2 := hstrict (hC.1.1 hz).2
            cases z with
            | vert v => exact hnov v hz
            | edge e => exact he e hz
            | face i => exact hi i hz
            | _ => simp [polyRank] at h1 h2
          let i0 : ULift.{u} (Fin k) := ⟨⟨0, hk_pos⟩⟩
          let j0 : Fin (F i0.down).length := ⟨0, by have := (F i0.down).length_ge; omega⟩
          let e0 : G.edgeSet :=
            ⟨s((F i0.down).vertex j0, (F i0.down).vertex (nextIndex j0)), (F i0.down).edge j0⟩
          have hfl := hbot_top_flag_mk ((F i0.down).vertex j0) e0 i0 (Sym2.mem_mk_left _ _) ⟨j0, rfl⟩
          have heq := hC.2 _ hfl.1 (by rw [hCemp]; exact Set.empty_subset _)
          exact hnov _ (by rw [← heq]; exact Set.mem_insert _ _)
    rcases hex_v with ⟨v, hvC⟩
    -- Remove vert v to get a section flag of [vert v, top]
    let C' : Set (Poly3 V G k) := C \ {.vert v}
    have hC'_flag : IsSectionFlag (.vert v) .top C' := by
      have hC'_chain : IsSectionChain (.vert v) .top C' := by
        refine ⟨?_, hC.1.2.mono Set.sdiff_subset⟩
        intro z ⟨hzC, hzne⟩
        have hne : z ≠ .vert v := by simpa using hzne
        have h1 := hstrict (hC.1.1 hzC).1
        have h2 := hstrict (hC.1.1 hzC).2
        refine ⟨?_, (hC.1.1 hzC).2⟩
        rcases hC.1.2 hvC hzC (Ne.symm hne) with hle | hle
        · exact lt_of_le_of_ne hle (Ne.symm hne)
        · have := hstrict (lt_of_le_of_ne hle hne); simp [polyRank] at h1 this; omega
      refine ⟨hC'_chain, fun D hD hsub => ?_⟩
      have hv_notD : Poly3.vert v ∉ D := fun h => (lt_irrefl _ (hD.1 h).1)
      have hD_chain : IsSectionChain .bot .top (insert (.vert v) D) := by
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hzD
          · exact ⟨(hlt_iff .bot (.vert v)).mpr trivial, (hlt_iff (.vert v) .top).mpr trivial⟩
          · exact ⟨((hlt_iff .bot (.vert v)).mpr trivial).trans (hD.1 hzD).1, (hD.1 hzD).2⟩
        · intro x hx y hy hxy
          rcases Set.mem_insert_iff.mp hx with rfl | hxD
          · rcases Set.mem_insert_iff.mp hy with rfl | hyD
            · exact (hxy rfl).elim
            · exact Or.inl (hD.1 hyD).1.le
          · rcases Set.mem_insert_iff.mp hy with rfl | hyD
            · exact Or.inr (hD.1 hxD).1.le
            · exact hD.2 hxD hyD hxy
      have hC_sub : C ⊆ insert (.vert v) D := by
        intro z hz
        by_cases hzv : z = .vert v
        · subst hzv; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hsub ⟨hz, by simpa using hzv⟩)
      have heq := hC.2 _ hD_chain hC_sub
      ext z
      constructor
      · intro hzD
        have hzC : z ∈ C := by rw [← heq]; exact Set.mem_insert_of_mem _ hzD
        refine ⟨hzC, ?_⟩
        intro hzv
        have hzeq : z = .vert v := Set.mem_singleton_iff.mp hzv
        exact hv_notD (hzeq ▸ hzD)
      · exact fun hz => hsub hz
    obtain ⟨w, i, huse, hC'eq⟩ := hvert_top_decomp v C' hC'_flag
    refine ⟨v, ⟨s(v, w.val), w.prop⟩, i, Sym2.mem_mk_left _ _,
      (usesSym2_mk_iff (F i.down) v w.val).mpr huse, ?_⟩
    have hre : C = insert (.vert v) C' := by
      ext z
      by_cases hzv : z = .vert v
      · subst hzv; simp [hvC]
      · simp [C', hzv]
    rw [hre, hC'eq]
  have hbot_top_same_vert : ∀ (v : V) (e1 e2 : G.edgeSet) (i1 i2 : ULift.{u} (Fin k))
      (h1 : v ∈ e1.val) (h2 : UsesSym2 (F i1.down) e1.val)
      (h3 : v ∈ e2.val) (h4 : UsesSym2 (F i2.down) e2.val),
      Relation.ReflTransGen
        (fun E Fl : {S : Set (Poly3 V G k) // IsSectionFlag .bot .top S} =>
          AdjacentFlags E.val Fl.val)
        ⟨{.vert v, .edge e1, .face i1}, hbot_top_flag_mk v e1 i1 h1 h2⟩
        ⟨{.vert v, .edge e2, .face i2}, hbot_top_flag_mk v e2 i2 h3 h4⟩ := by
    intro v e1 e2 i1 i2 h1 h2 h3 h4
    let C1 : {S : Set (Poly3 V G k) // IsSectionFlag (.vert v) .top S} :=
      ⟨{.edge e1, .face i1}, hvert_top_flag_mk v e1 i1 h1 h2⟩
    let C2 : {S : Set (Poly3 V G k) // IsSectionFlag (.vert v) .top S} :=
      ⟨{.edge e2, .face i2}, hvert_top_flag_mk v e2 i2 h3 h4⟩
    have hconn := hvert_top_conn v C1 C2
    have hlift : ∀ D : {S : Set (Poly3 V G k) // IsSectionFlag (.vert v) .top S},
        IsSectionFlag .bot .top (insert (.vert v) D.val) := by
      intro D
      obtain ⟨w, i, huse, hDeq⟩ := hvert_top_decomp v D.val D.prop
      rw [hDeq]
      exact hbot_top_flag_mk v ⟨s(v, w.val), w.prop⟩ i (Sym2.mem_mk_left _ _)
        ((usesSym2_mk_iff (F i.down) v w.val).mpr huse)
    have hwalk : ∀ D : {S : Set (Poly3 V G k) // IsSectionFlag (.vert v) .top S},
        Relation.ReflTransGen
          (fun E Fl : {S : Set (Poly3 V G k) // IsSectionFlag (.vert v) .top S} =>
            AdjacentFlags E.val Fl.val) C1 D →
        Relation.ReflTransGen
          (fun E Fl : {S : Set (Poly3 V G k) // IsSectionFlag .bot .top S} =>
            AdjacentFlags E.val Fl.val)
          ⟨insert (.vert v) C1.val, hlift C1⟩ ⟨insert (.vert v) D.val, hlift D⟩ := by
      intro D hrel
      induction hrel with
      | refl => exact Relation.ReflTransGen.refl
      | @tail E Fl _ hadj ih =>
        have hvE : Poly3.vert v ∉ E.val := fun h => lt_irrefl _ (E.prop.1.1 h).1
        have hvFl : Poly3.vert v ∉ Fl.val := fun h => lt_irrefl _ (Fl.prop.1.1 h).1
        exact Relation.ReflTransGen.tail ih (adjacentFlags_insert_common hvE hvFl hadj)
    exact hwalk C2 hconn
  have hbot_top_conn : ∀ C D : {S : Set (Poly3 V G k) // IsSectionFlag .bot .top S},
      Relation.ReflTransGen
        (fun E Fl : {S : Set (Poly3 V G k) // IsSectionFlag .bot .top S} =>
          AdjacentFlags E.val Fl.val) C D := by
    intro C D
    obtain ⟨v1, e1, i1, h1, h2, hCeq⟩ := hbot_top_decomp C.val C.prop
    obtain ⟨v2, e2, i2, h3, h4, hDeq⟩ := hbot_top_decomp D.val D.prop
    obtain ⟨p⟩ := hGconn v1 v2
    have hwalk : ∀ {u v : V}, G.Walk u v →
        ∀ (eu : G.edgeSet) (iu : ULift.{u} (Fin k))
          (hu1 : u ∈ eu.val) (hu2 : UsesSym2 (F iu.down) eu.val)
          (ev : G.edgeSet) (iv : ULift.{u} (Fin k))
          (hv1 : v ∈ ev.val) (hv2 : UsesSym2 (F iv.down) ev.val),
        Relation.ReflTransGen
          (fun E Fl : {S : Set (Poly3 V G k) // IsSectionFlag .bot .top S} =>
            AdjacentFlags E.val Fl.val)
          ⟨{.vert u, .edge eu, .face iu}, hbot_top_flag_mk u eu iu hu1 hu2⟩
          ⟨{.vert v, .edge ev, .face iv}, hbot_top_flag_mk v ev iv hv1 hv2⟩ := by
      intro u v p
      induction p with
      | nil =>
        intro eu iu hu1 hu2 ev iv hv1 hv2
        exact hbot_top_same_vert _ eu ev iu iv hu1 hu2 hv1 hv2
      | @cons u w v huw p' ih =>
        intro eu iu hu1 hu2 ev iv hv1 hv2
        let e_uw : G.edgeSet := ⟨s(u, w), huw⟩
        obtain ⟨j, hj⟩ := hex_face_of_edge e_uw
        have hstep1 := hbot_top_same_vert u eu e_uw iu ⟨j⟩ hu1 hu2 (Sym2.mem_mk_left u w) hj
        let midW : {S : Set (Poly3 V G k) // IsSectionFlag .bot .top S} :=
          ⟨{.vert w, .edge e_uw, .face ⟨j⟩}, hbot_top_flag_mk w e_uw ⟨j⟩ (Sym2.mem_mk_right u w) hj⟩
        have hstep2 : AdjacentFlags
            ({.vert u, .edge e_uw, .face ⟨j⟩} : Set (Poly3 V G k))
            midW.val :=
          adjacentFlags_insert_swap (by simp) (by simp) (fun h => huw.ne (by simpa using h))
        have hstep3 := ih e_uw ⟨j⟩ (Sym2.mem_mk_right u w) hj ev iv hv1 hv2
        exact (Relation.ReflTransGen.tail (c := midW) hstep1 hstep2).trans hstep3
    have hC_eq : C = ⟨{.vert v1, .edge e1, .face i1}, hbot_top_flag_mk v1 e1 i1 h1 h2⟩ :=
      Subtype.ext hCeq
    have hD_eq : D = ⟨{.vert v2, .edge e2, .face i2}, hbot_top_flag_mk v2 e2 i2 h3 h4⟩ :=
      Subtype.ext hDeq
    rw [hC_eq, hD_eq]
    exact hwalk p e1 i1 h1 h2 e2 i2 h3 h4
  -- Full strong flag connectedness across all sections [a, b]
  have hstrong : ∀ a b : Poly3 V G k, a ≤ b →
      ∀ C D : {S : Set (Poly3 V G k) // IsSectionFlag a b S},
        Relation.ReflTransGen
          (fun E Fl : {S : Set (Poly3 V G k) // IsSectionFlag a b S} =>
            AdjacentFlags E.val Fl.val) C D := by
    intro a b hab C D
    by_cases hgap1 : polyRank b ≤ polyRank a + 1
    · have hC0 := hflag_gap_le1 a b hab hgap1 C.val C.prop
      have hD0 := hflag_gap_le1 a b hab hgap1 D.val D.prop
      have hCD : C = D := Subtype.ext (hC0.trans hD0.symm)
      exact hCD ▸ Relation.ReflTransGen.refl
    · by_cases hgap2 : polyRank b = polyRank a + 2
      · obtain ⟨x1, _, _, hC1⟩ := hflag_gap2 a b hab hgap2 C.val C.prop
        obtain ⟨x2, _, _, hD1⟩ := hflag_gap2 a b hab hgap2 D.val D.prop
        by_cases hx : x1 = x2
        · have hCD : C = D := Subtype.ext (by rw [hC1, hD1, hx])
          exact hCD ▸ Relation.ReflTransGen.refl
        · apply Relation.ReflTransGen.single
          rw [hC1, hD1]
          simpa using adjacentFlags_insert_swap (Set.notMem_empty x1) (Set.notMem_empty x2) hx
      · cases a with
        | bot =>
          cases b with
          | face i => exact hbot_face_conn i C D
          | top => exact hbot_top_conn C D
          | _ => simp [polyRank] at hgap1 hgap2
        | vert v =>
          cases b with
          | top => exact hvert_top_conn v C D
          | _ => simp [polyRank] at hgap1 hgap2
        | edge _ => cases b <;> simp [polyRank] at hgap1 hgap2
        | face _ => cases b <;> simp [polyRank] at hgap1 hgap2
        | top => cases b <;> simp [polyRank] at hgap1 hgap2
  -- Assemble Realizes G 3
  let eVert : V ≃ {x : Poly3 V G k // polyRank x = 1} :=
    { toFun := fun v => ⟨.vert v, rfl⟩
      invFun := fun ⟨x, hx⟩ => match x, hx with
        | .vert v, _ => v
        | .bot, hx => by simp [polyRank] at hx
        | .edge _, hx => by simp [polyRank] at hx
        | .face _, hx => by simp [polyRank] at hx
        | .top, hx => by simp [polyRank] at hx
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, hx⟩ => by cases x <;> simp [polyRank] at hx ⊢ }
  refine ⟨Poly3 V G k, inferInstance, polyOrder, polyBot, polyTop, polyRank, eVert,
    ⟨rfl, rfl, hstrict, hcov, hdiamond, hstrong⟩, ?_, ?_⟩
  · -- Adjacency characterization
    intro v w
    constructor
    · intro hvw
      refine ⟨hvw.ne, .edge ⟨s(v, w), hvw⟩, rfl,
        Or.inr (Sym2.mem_mk_left v w), Or.inr (Sym2.mem_mk_right v w)⟩
    · rintro ⟨hne, f, hrf, hv, hw⟩
      cases f with
      | edge e =>
        have hv' : v ∈ e.val := by
          rcases hv with h | h
          · simp [eVert] at h
          · exact h
        have hw' : w ∈ e.val := by
          rcases hw with h | h
          · simp [eVert] at h
          · exact h
        rcases e with ⟨e_val, he⟩
        induction e_val using Sym2.ind with
        | _ x y =>
          rcases Sym2.mem_iff.mp hv' with rfl | rfl <;> rcases Sym2.mem_iff.mp hw' with rfl | rfl
          · exact (hne rfl).elim
          · exact he
          · exact he.symm
          · exact (hne rfl).elim
      | _ => simp [polyRank] at hrf
  · -- Simple-edge uniqueness
    intro f g hrf hrg hsame
    cases f with
    | edge ef =>
      cases g with
      | edge eg =>
        congr 1
        apply Subtype.ext
        apply Sym2.ext
        intro v
        have h := hsame v
        have hle_iff : ∀ e : G.edgeSet, (eVert v).val ≤ Poly3.edge e ↔ v ∈ e.val := fun e => by
          constructor
          · rintro (heq | hlt)
            · simp [eVert] at heq
            · exact hlt
          · exact Or.inr
        exact (hle_iff ef).symm.trans (h.trans (hle_iff eg))
      | _ => simp [polyRank] at hrg
    | _ => simp [polyRank] at hrf

end PolygonToPolytope

/-! ### Main theorem -/

private lemma main_proof :
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      (∀ d : ℕ, 2 ≤ d → Realizes G d →
        3 ≤ Nat.card V ∧ G.Connected ∧
        ∀ v : V, (G.induce {w | w ≠ v}).Connected) ∧
      (Realizes G 3 ↔ HasPolygonData G) := by
  intro V _ G
  refine ⟨fun d hd hR => realizes_ge2_props G hd hR,
    ⟨realizes3_to_hasPolygonData G, hasPolygonData_to_realizes3 G⟩⟩

end OMA.S_mo_485811_Proof

theorem OMA.solution : type_of% @OMA.S_mo_485811.main :=
  OMA.S_mo_485811_Proof.main_proof

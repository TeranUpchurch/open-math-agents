import OMAStatements.S_mo_418328

-- Problem: Lindstrom-Gessel-Viennot from properties of the Alt^k functor
-- Upstream: statements/mo-418328.lean (declaration OMA.S_mo_418328.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators
open OMA.S_mo_418328

namespace OMA_mo_418328

abbrev emb {n k : ℕ} (s : KSubset n k) : Fin k ↪o Fin n :=
  s.1.orderEmbOfFin s.2

lemma emb_mem {n k : ℕ} (s : KSubset n k) (i : Fin k) : emb s i ∈ s.1 :=
  Finset.orderEmbOfFin_mem s.1 s.2 i

lemma mem_iff_exists_emb {n k : ℕ} (s : KSubset n k) (x : Fin n) :
    x ∈ s.1 ↔ ∃ i : Fin k, emb s i = x := by
  constructor
  · intro hx
    have hrange : Set.range (emb s) = (s.1 : Set (Fin n)) :=
      Finset.range_orderEmbOfFin s.1 s.2
    have hx' : x ∈ Set.range (emb s) := by rw [hrange]; exact hx
    exact hx'
  · rintro ⟨i, rfl⟩
    exact emb_mem s i

-- ============================================================
-- Part 1: Cauchy-Binet (compound is multiplicative)
-- ============================================================

lemma det_apply_row {R : Type*} [CommRing R] {k : ℕ} (M : Matrix (Fin k) (Fin k) R) :
    M.det = ∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) * ∏ i : Fin k, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

lemma compound_one {R : Type*} [CommRing R] {n k : ℕ} :
    compound (k := k) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext s t
  dsimp [compound]
  by_cases hst : s = t
  · subst hst
    rw [Matrix.one_apply_eq]
    have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix (emb s) (emb s) = 1 := by
      ext i j
      simp [Matrix.one_apply, (emb s).injective.eq_iff]
    rw [h1, Matrix.det_one]
  · rw [Matrix.one_apply_ne hst]
    have hns : ¬ (s.1 ⊆ t.1) := by
      intro hsub
      apply hst
      apply Subtype.ext
      exact Finset.eq_of_subset_of_card_le hsub (by rw [s.2, t.2])
    rw [Finset.not_subset] at hns
    obtain ⟨x, hxs, hxnt⟩ := hns
    obtain ⟨a, ha⟩ := (mem_iff_exists_emb s x).mp hxs
    apply Matrix.det_eq_zero_of_row_eq_zero a
    intro b
    simp only [Matrix.submatrix_apply, Matrix.one_apply, ha]
    rw [if_neg]
    intro h
    exact hxnt (h ▸ emb_mem t b)

lemma compound_mul_aux {R : Type*} [CommRing R] {n k : ℕ}
    (M N : Matrix (Fin n) (Fin n) R) (s t : KSubset n k)
    {p : Fin k → Fin n} (hp : ¬ Function.Injective p) :
    (∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) *
      ∏ i : Fin k, M (emb s (σ i)) (p i) * N (p i) (emb t i)) = 0 := by
  unfold Function.Injective at hp
  push Not at hp
  obtain ⟨i, j, hpij, hij⟩ := hp
  refine Finset.sum_involution (fun σ _ => σ * Equiv.swap i j) ?_ ?_ ?_ ?_
  · intro σ _
    have hprod : (∏ x : Fin k, M (emb s (σ x)) (p x)) =
        ∏ x : Fin k, M (emb s ((σ * Equiv.swap i j) x)) (p x) :=
      Fintype.prod_equiv (Equiv.swap i j) _ _ (fun x => by
        simp [Equiv.apply_swap_eq_self hpij])
    simp [Finset.prod_mul_distrib, hprod, Equiv.Perm.sign_swap hij]
  · intro σ _ _ h
    have h1 := congrArg (fun e : Equiv.Perm (Fin k) => e i) h
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h1
    exact hij (σ.injective h1).symm
  · intro _ _
    exact Finset.mem_univ _
  · intro σ _
    simp [mul_assoc]

lemma emb_orderIso_symm {n k : ℕ} (s : KSubset n k) (x : Fin n) (hx : x ∈ s.1) :
    emb s ((s.1.orderIsoOfFin s.2).symm ⟨x, hx⟩) = x := by
  change ((s.1.orderIsoOfFin s.2) ((s.1.orderIsoOfFin s.2).symm ⟨x, hx⟩)).1 = x
  simp

noncomputable def injEquiv {n k : ℕ} :
    {p : Fin k → Fin n // Function.Injective p} ≃ KSubset n k × Equiv.Perm (Fin k) where
  toFun p :=
    let u : KSubset n k :=
      ⟨Finset.univ.image p.1, by rw [Finset.card_image_of_injective _ p.2, Finset.card_fin]⟩
    let g : Fin k → Fin k := fun i =>
      (u.1.orderIsoOfFin u.2).symm ⟨p.1 i, Finset.mem_image_of_mem p.1 (Finset.mem_univ i)⟩
    have hg : Function.Injective g := by
      intro a b hab
      have h1 := congrArg (emb u) hab
      dsimp [g] at h1
      rw [emb_orderIso_symm, emb_orderIso_symm] at h1
      exact p.2 h1
    (u, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg))
  invFun q :=
    ⟨fun i => emb q.1 (q.2 i), (emb q.1).injective.comp q.2.injective⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    exact emb_orderIso_symm
      ⟨Finset.univ.image p.1, by rw [Finset.card_image_of_injective _ p.2, Finset.card_fin]⟩
      (p.1 i) (Finset.mem_image_of_mem p.1 (Finset.mem_univ i))
  right_inv q := by
    rcases q with ⟨u, τ⟩
    have hu : (⟨Finset.univ.image (fun i => emb u (τ i)),
        by rw [Finset.card_image_of_injective _ (fun a b h => τ.injective ((emb u).injective h)),
          Finset.card_fin]⟩ : KSubset n k) = u := by
      apply Subtype.ext
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [mem_iff_exists_emb]
      exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
    apply Prod.ext hu
    apply Equiv.ext
    intro i
    apply (emb u).injective
    have hval : ∀ (u' : KSubset n k) (hu' : u' = u) (x : Fin n) (hx : x ∈ u'.1),
        emb u ((u'.1.orderIsoOfFin u'.2).symm ⟨x, hx⟩) = x := by
      intro u' hu' x hx
      subst hu'
      exact emb_orderIso_symm u' x hx
    exact hval _ hu (emb u (τ i)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma compound_mul {R : Type*} [CommRing R] {n k : ℕ}
    (M N : Matrix (Fin n) (Fin n) R) :
    compound (k := k) (M * N) = compound (k := k) M * compound (k := k) N := by
  classical
  ext s t
  change ((M * N).submatrix (emb s) (emb t)).det =
    ∑ u : KSubset n k, (M.submatrix (emb s) (emb u)).det * (N.submatrix (emb u) (emb t)).det
  have h1 : ((M * N).submatrix (emb s) (emb t)).det =
      ∑ p : Fin k → Fin n, ∑ σ : Equiv.Perm (Fin k),
        ((σ.sign : ℤ) : R) * ∏ i : Fin k, M (emb s (σ i)) (p i) * N (p i) (emb t i) := by
    simp only [Matrix.det_apply', Matrix.submatrix_apply, Matrix.mul_apply,
      Fintype.prod_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  have h2 : (∑ p : Fin k → Fin n, ∑ σ : Equiv.Perm (Fin k),
      ((σ.sign : ℤ) : R) * ∏ i : Fin k, M (emb s (σ i)) (p i) * N (p i) (emb t i)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k → Fin n => Function.Injective p),
        ∑ σ : Equiv.Perm (Fin k),
          ((σ.sign : ℤ) : R) * ∏ i : Fin k, M (emb s (σ i)) (p i) * N (p i) (emb t i) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_).symm
    exact compound_mul_aux M N s t (by simpa using hp)
  have h3 : (∑ p ∈ Finset.univ.filter (fun p : Fin k → Fin n => Function.Injective p),
      ∑ σ : Equiv.Perm (Fin k),
        ((σ.sign : ℤ) : R) * ∏ i : Fin k, M (emb s (σ i)) (p i) * N (p i) (emb t i)) =
      ∑ q : KSubset n k × Equiv.Perm (Fin k),
        ∑ σ : Equiv.Perm (Fin k),
          ((σ.sign : ℤ) : R) *
            ∏ i : Fin k, M (emb s (σ i)) (emb q.1 (q.2 i)) * N (emb q.1 (q.2 i)) (emb t i) := by
    rw [← Finset.sum_coe_sort]
    let hfilt : (Finset.univ.filter (fun p : Fin k → Fin n => Function.Injective p) : Type _) ≃
        {p : Fin k → Fin n // Function.Injective p} :=
      Equiv.subtypeEquivRight (fun p => by simp)
    exact Fintype.sum_equiv (hfilt.trans injEquiv)
      (fun p => ∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) *
        ∏ i : Fin k, M (emb s (σ i)) (p.1 i) * N (p.1 i) (emb t i))
      (fun q => ∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) *
        ∏ i : Fin k, M (emb s (σ i)) (emb q.1 (q.2 i)) * N (emb q.1 (q.2 i)) (emb t i))
      (fun p => by
        have hp : ∀ i, p.1 i = emb ((hfilt.trans injEquiv) p).1 (((hfilt.trans injEquiv) p).2 i) := by
          intro i
          have hli := congrArg (fun x : {f : Fin k → Fin n // Function.Injective f} => x.1 i)
            (injEquiv.symm_apply_apply (hfilt p))
          simpa [hfilt, injEquiv] using hli.symm
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hp i])
  rw [h1, h2, h3, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hinner : (∑ τ : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
      ((σ.sign : ℤ) : R) * ∏ i : Fin k, M (emb s (σ i)) (emb u (τ i)) * N (emb u (τ i)) (emb t i)) =
      ∑ τ : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
        (∏ i : Fin k, N (emb u (τ i)) (emb t i)) *
          (((τ.sign : ℤ) : R) * ((σ.sign : ℤ) : R)) *
          ∏ i : Fin k, M (emb s (σ i)) (emb u i) := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
    have hprod : (∏ i : Fin k, M (emb s (σ i)) (emb u (τ i))) =
        ∏ j : Fin k, M (emb s ((σ * τ⁻¹) j)) (emb u j) := by
      rw [← (τ⁻¹ : Fin k ≃ Fin k).prod_comp]
      simp [Equiv.Perm.mul_apply]
    have hsign : ((τ.sign : ℤ) : R) * (((σ * τ⁻¹).sign : ℤ) : R) = ((σ.sign : ℤ) : R) := by
      rw [mul_comm, ← Int.cast_mul, ← Units.val_mul, ← Equiv.Perm.sign_mul, inv_mul_cancel_right]
    simp only [Equiv.coe_mulRight, Finset.prod_mul_distrib, hprod, hsign]
    ring
  rw [hinner]
  simp only [Matrix.det_apply', Matrix.submatrix_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

lemma compound_list_prod {R : Type*} [CommRing R] {n k : ℕ}
    (L : List (Matrix (Fin n) (Fin n) R)) :
    compound (k := k) L.prod = (L.map (compound (k := k))).prod := by
  induction L with
  | nil => exact compound_one
  | cons M L ih =>
    simp only [List.prod_cons, List.map_cons, compound_mul, ih]

-- ============================================================
-- Part 2: Matrix factorization (1 - A)⁻¹ = ∏ rowFactor A i
-- ============================================================

def rowMat {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun u v => if u = i then A u v else 0)

def prefixMat {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun u v => if u.val < m then A u v else 0)

def prefixProd {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) : Matrix (Fin n) (Fin n) R :=
  (((List.finRange n).take m).map (rowFactor A)).prod

lemma rowMat_mul_rowMat_self {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, j ≤ i → A i j = 0) (r : Fin n) :
    rowMat A r * rowMat A r = 0 := by
  ext u v
  simp only [Matrix.mul_apply, rowMat, Matrix.of_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro w _
  by_cases hu : u = r
  · by_cases hw : w = r
    · subst hu; subst hw; simp [hA w w le_rfl]
    · simp [hw]
  · simp [hu]

lemma one_sub_rowMat_mul_rowFactor {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, j ≤ i → A i j = 0) (r : Fin n) :
    (1 - rowMat A r) * rowFactor A r = 1 := by
  have hrf : rowFactor A r = 1 + rowMat A r := rfl
  rw [hrf, sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, rowMat_mul_rowMat_self A hA r]
  abel

lemma rowMat_mul_prefixMat {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, j ≤ i → A i j = 0)
    (m : ℕ) (hm : m < n) :
    rowMat A ⟨m, hm⟩ * prefixMat A m = 0 := by
  ext u v
  simp only [Matrix.mul_apply, rowMat, prefixMat, Matrix.of_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro w _
  by_cases hu : u = ⟨m, hm⟩
  · by_cases hw : w.val < m
    · subst hu
      have hle : w ≤ ⟨m, hm⟩ := Fin.le_def.mpr (le_of_lt hw)
      simp [hA ⟨m, hm⟩ w hle]
    · simp [hw]
  · simp [hu]

lemma prefixMat_succ {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (hm : m < n) :
    prefixMat A (m + 1) = prefixMat A m + rowMat A ⟨m, hm⟩ := by
  ext u v
  simp only [prefixMat, rowMat, Matrix.add_apply, Matrix.of_apply]
  by_cases h1 : u.val < m
  · have h2 : u.val < m + 1 := Nat.lt_succ_of_lt h1
    have h3 : u ≠ ⟨m, hm⟩ := fun h => by subst h; exact Nat.lt_irrefl m h1
    simp [h1, h2, h3]
  · by_cases h3 : u = ⟨m, hm⟩
    · subst h3
      simp
    · have h2 : ¬ u.val < m + 1 := by
        intro hlt
        apply h3
        apply Fin.ext
        dsimp
        omega
      simp [h1, h2, h3]

lemma take_succ_finRange {n m : ℕ} (hm : m < n) :
    (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hm⟩] := by
  rw [List.take_add_one]
  have hget : (List.finRange n)[m]? = some ⟨m, hm⟩ := by
    rw [List.getElem?_eq_getElem (by simp [hm])]
    simp
  rw [hget]
  rfl

lemma one_sub_prefixMat_mul_prefixProd {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, j ≤ i → A i j = 0)
    (m : ℕ) (hm : m ≤ n) :
    (1 - prefixMat A m) * prefixProd A m = 1 := by
  induction m with
  | zero =>
    have h0 : prefixMat A 0 = 0 := by ext u v; simp [prefixMat]
    have hp0 : prefixProd A 0 = 1 := by simp [prefixProd]
    rw [h0, hp0, sub_zero, one_mul]
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_le hm
    have hstep : 1 - prefixMat A (m + 1) = (1 - rowMat A ⟨m, hm'⟩) * (1 - prefixMat A m) := by
      rw [prefixMat_succ A m hm', sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul,
        rowMat_mul_prefixMat A hA m hm']
      abel
    have hp : prefixProd A (m + 1) = prefixProd A m * rowFactor A ⟨m, hm'⟩ := by
      simp only [prefixProd, take_succ_finRange hm', List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton]
    rw [hstep, hp, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - prefixMat A m),
      ih (Nat.le_of_lt hm'), one_mul, one_sub_rowMat_mul_rowFactor A hA ⟨m, hm'⟩]

lemma inv_one_sub_eq_list_prod {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, j ≤ i → A i j = 0) :
    (1 - A)⁻¹ = (List.ofFn (rowFactor A)).prod := by
  have hpm : prefixMat A n = A := by
    ext u v
    simp [prefixMat]
  have hpp : prefixProd A n = (List.ofFn (rowFactor A)).prod := by
    simp only [prefixProd, List.take_of_length_le (by simp : (List.finRange n).length ≤ n),
      List.ofFn_eq_map]
  have hmul := one_sub_prefixMat_mul_prefixProd A hA n le_rfl
  rw [hpm, hpp] at hmul
  exact Matrix.inv_eq_right_inv hmul

-- ============================================================
-- Part 3: Entries of compound (rowFactor A r)
-- ============================================================

lemma perm_exists_ne_of_ne {k : ℕ} {σ τ : Equiv.Perm (Fin k)} (hne : σ ≠ τ) (i₀ : Fin k) :
    ∃ i : Fin k, i ≠ i₀ ∧ σ i ≠ τ i := by
  by_contra hall
  push Not at hall
  apply hne
  apply Equiv.ext
  intro i
  by_cases hi : i = i₀
  · rw [hi]
    by_contra h0
    let j := τ.symm (σ i₀)
    have hji : j ≠ i₀ := by
      intro h
      apply h0
      have := congrArg τ h
      simpa [j] using this
    have hj := hall j hji
    have h1 : τ j = σ i₀ := τ.apply_symm_apply (σ i₀)
    have h2 : σ j = σ i₀ := hj.trans h1
    exact hji (σ.injective h2)
  · exact hall i hi

lemma compound_rowFactor_diag {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, j ≤ i → A i j = 0)
    (r : Fin n) (u : KSubset n k) :
    compound (k := k) (rowFactor A r) u u = 1 := by
  change ((rowFactor A r).submatrix (emb u) (emb u)).det = 1
  rw [det_apply_row]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
      id_eq]
    apply Finset.prod_eq_one
    intro i _
    simp only [Matrix.submatrix_apply, rowFactor, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.of_apply]
    split_ifs with h
    · rw [h, hA r r le_rfl, add_zero]
    · rw [add_zero]
  · intro σ _ hne
    have hex : ∃ i : Fin k, emb u i ≠ r ∧ σ i ≠ i := by
      by_cases hr : r ∈ u.1
      · obtain ⟨i₀, hi₀⟩ := (mem_iff_exists_emb u r).mp hr
        obtain ⟨i, hii₀, hσi⟩ := perm_exists_ne_of_ne hne i₀
        exact ⟨i, fun h => hii₀ ((emb u).injective (h.trans hi₀.symm)), hσi⟩
      · have hne' : ∃ i, σ i ≠ i := by
          by_contra hall
          push Not at hall
          exact hne (Equiv.ext hall)
        obtain ⟨i, hσi⟩ := hne'
        exact ⟨i, fun h => hr (h ▸ emb_mem u i), hσi⟩
    obtain ⟨i, hir, hσi⟩ := hex
    have hzero : ((rowFactor A r).submatrix (emb u) (emb u)) i (σ i) = 0 := by
      simp only [Matrix.submatrix_apply, rowFactor, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply, (emb u).injective.eq_iff, if_neg hir, add_zero]
      exact if_neg (Ne.symm hσi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def swapPerm {n k : ℕ} (u t : KSubset n k) (r v : Fin n)
    (_hru : r ∈ u.1) (hvt : v ∈ t.1) (herase : u.1.erase r = t.1.erase v) :
    Equiv.Perm (Fin k) :=
  let f : Fin k → Fin n := fun i => if emb u i = r then v else emb u i
  have hf_mem : ∀ i, f i ∈ t.1 := by
    intro i
    dsimp [f]
    split_ifs with h
    · exact hvt
    · have : emb u i ∈ u.1.erase r := Finset.mem_erase.mpr ⟨h, emb_mem u i⟩
      rw [herase] at this
      exact (Finset.mem_erase.mp this).2
  have hvnu : v ∉ u.1.erase r := by
    rw [herase]
    exact Finset.notMem_erase v t.1
  let g : Fin k → Fin k := fun i => (t.1.orderIsoOfFin t.2).symm ⟨f i, hf_mem i⟩
  have hg : Function.Injective g := by
    intro a b hab
    have h1 := congrArg (emb t) hab
    dsimp [g] at h1
    rw [emb_orderIso_symm, emb_orderIso_symm] at h1
    dsimp [f] at h1
    split_ifs at h1 with ha hb hb
    · exact (emb u).injective (ha.trans hb.symm)
    · exfalso; exact hvnu (Finset.mem_erase.mpr ⟨by rw [h1]; exact hb, h1 ▸ emb_mem u b⟩)
    · exfalso; exact hvnu (Finset.mem_erase.mpr ⟨by rw [← h1]; exact ha, h1.symm ▸ emb_mem u a⟩)
    · exact (emb u).injective h1
  Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)

lemma emb_swapPerm {n k : ℕ} (u t : KSubset n k) (r v : Fin n)
    (hru : r ∈ u.1) (hvt : v ∈ t.1) (herase : u.1.erase r = t.1.erase v) (i : Fin k) :
    emb t (swapPerm u t r v hru hvt herase i) = if emb u i = r then v else emb u i := by
  exact emb_orderIso_symm t (if emb u i = r then v else emb u i) _

lemma compound_rowFactor_swap {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (r v : Fin n) (hrv : r ≠ v)
    (u t : KSubset n k) (hru : r ∈ u.1) (hvt : v ∈ t.1)
    (herase : u.1.erase r = t.1.erase v) :
    compound (k := k) (rowFactor A r) u t =
      (((swapPerm u t r v hru hvt herase).sign : ℤ) : R) * A r v := by
  set τ := swapPerm u t r v hru hvt herase
  obtain ⟨i₀, hi₀⟩ := (mem_iff_exists_emb u r).mp hru
  change ((rowFactor A r).submatrix (emb u) (emb t)).det = ((τ.sign : ℤ) : R) * A r v
  rw [det_apply_row]
  rw [Finset.sum_eq_single τ]
  · congr 1
    rw [Finset.prod_eq_single i₀]
    · simp only [Matrix.submatrix_apply, rowFactor, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply]
      have hτ0 : emb t (τ i₀) = v := by
        rw [emb_swapPerm, if_pos hi₀]
      rw [hi₀, hτ0, if_neg hrv, if_pos rfl, zero_add]
    · intro i _ hii₀
      have hir : emb u i ≠ r := fun h => hii₀ ((emb u).injective (h.trans hi₀.symm))
      have hτi : emb t (τ i) = emb u i := by
        rw [emb_swapPerm, if_neg hir]
      simp [Matrix.submatrix_apply, rowFactor, hτi, hir]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro σ _ hne
    obtain ⟨i, hii₀, hσi⟩ := perm_exists_ne_of_ne hne i₀
    have hir : emb u i ≠ r := fun h => hii₀ ((emb u).injective (h.trans hi₀.symm))
    have hτi : emb t (τ i) = emb u i := by rw [emb_swapPerm, if_neg hir]
    have hne_val : emb u i ≠ emb t (σ i) := by
      intro h
      apply hσi
      exact (emb t).injective (h.symm.trans hτi.symm)
    have hzero : ((rowFactor A r).submatrix (emb u) (emb t)) i (σ i) = 0 := by
      simp only [Matrix.submatrix_apply, rowFactor, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply, if_neg hne_val, if_neg hir, add_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma compound_rowFactor_zero {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (r : Fin n) (u t : KSubset n k)
    (hne : u ≠ t) (hnot : ¬ (r ∈ u.1 ∧ u.1.erase r ⊆ t.1)) :
    compound (k := k) (rowFactor A r) u t = 0 := by
  have hex : ∃ x ∈ u.1, x ≠ r ∧ x ∉ t.1 := by
    by_cases hru : r ∈ u.1
    · have hnsub : ¬ (u.1.erase r ⊆ t.1) := fun hs => hnot ⟨hru, hs⟩
      rw [Finset.not_subset] at hnsub
      obtain ⟨x, hxe, hxnt⟩ := hnsub
      obtain ⟨hxr, hxu⟩ := Finset.mem_erase.mp hxe
      exact ⟨x, hxu, hxr, hxnt⟩
    · have hnsub : ¬ (u.1 ⊆ t.1) := fun hs => hne (Subtype.ext
        (Finset.eq_of_subset_of_card_le hs (by rw [u.2, t.2])))
      rw [Finset.not_subset] at hnsub
      obtain ⟨x, hxu, hxnt⟩ := hnsub
      exact ⟨x, hxu, fun h => hru (h ▸ hxu), hxnt⟩
  obtain ⟨x, hxu, hxr, hxnt⟩ := hex
  obtain ⟨a, ha⟩ := (mem_iff_exists_emb u x).mp hxu
  change ((rowFactor A r).submatrix (emb u) (emb t)).det = 0
  apply Matrix.det_eq_zero_of_row_eq_zero a
  intro b
  simp only [Matrix.submatrix_apply, rowFactor, Matrix.add_apply, Matrix.one_apply,
    Matrix.of_apply, ha, if_neg hxr, add_zero]
  rw [if_neg]
  intro h
  exact hxnt (h ▸ emb_mem t b)

-- ============================================================
-- Part 4: pathWeight and inductive disjoint path sum
-- ============================================================

lemma pathWeight_singleton {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n) :
    pathWeight A ({x} : Finset (Fin n)) = 1 := by
  classical
  unfold pathWeight
  convert Finset.prod_empty
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.notMem_empty,
    iff_false, not_and]
  rintro ⟨rfl, rfl⟩ hlt _
  exact lt_irrefl _ hlt

lemma pathWeight_insert_gt {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (P : Finset (Fin n)) {r v : Fin n}
    (hmax : IsGreatest (↑P : Set (Fin n)) r) (hrv : r < v) :
    pathWeight A (insert v P) = A r v * pathWeight A P := by
  classical
  unfold pathWeight
  have hv_nmem : v ∉ P := fun hv => not_lt_of_ge (hmax.2 hv) hrv
  have hrv_nmem : (r, v) ∉ (P ×ˢ P).filter (fun e => e.1 < e.2 ∧ ¬ ∃ w ∈ P, e.1 < w ∧ w < e.2) := by
    simp [hv_nmem]
  have hset : ((insert v P) ×ˢ (insert v P)).filter
      (fun e => e.1 < e.2 ∧ ¬ ∃ w ∈ insert v P, e.1 < w ∧ w < e.2) =
      insert (r, v) ((P ×ˢ P).filter (fun e => e.1 < e.2 ∧ ¬ ∃ w ∈ P, e.1 < w ∧ w < e.2)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab, hno⟩
      have haP : a ∈ P := by
        rcases ha with rfl | haP
        · exfalso
          rcases hb with rfl | hbP
          · exact lt_irrefl _ hab
          · exact not_lt_of_ge (le_trans (hmax.2 hbP) (le_of_lt hrv)) hab
        · exact haP
      rcases hb with rfl | hbP
      · left
        refine ⟨?_, rfl⟩
        have har : a ≤ r := hmax.2 haP
        rcases lt_or_eq_of_le har with hlt | heq
        · exfalso
          exact hno ⟨r, Or.inr hmax.1, hlt, hrv⟩
        · exact heq
      · right
        refine ⟨⟨haP, hbP⟩, hab, ?_⟩
        rintro ⟨w, hwP, haw, hwb⟩
        exact hno ⟨w, Or.inr hwP, haw, hwb⟩
    · rintro (⟨rfl, rfl⟩ | ⟨⟨haP, hbP⟩, hab, hno⟩)
      · refine ⟨⟨Or.inr hmax.1, Or.inl rfl⟩, hrv, ?_⟩
        rintro ⟨w, hw, hrw, hwv⟩
        rcases hw with rfl | hwP
        · exact lt_irrefl _ hwv
        · exact not_lt_of_ge (hmax.2 hwP) hrw
      · refine ⟨⟨Or.inr haP, Or.inr hbP⟩, hab, ?_⟩
        rintro ⟨w, hw, haw, hwb⟩
        rcases hw with rfl | hwP
        · exact not_lt_of_ge (le_trans (hmax.2 hbP) (le_of_lt hrv)) hwb
        · exact hno ⟨w, hwP, haw, hwb⟩
  rw [hset, Finset.prod_insert hrv_nmem]

def validFamily {n k : ℕ} (m : ℕ) (s t : KSubset n k)
    (σ : Equiv.Perm (Fin k)) (P : Fin k → Finset (Fin n)) : Prop :=
  (∀ i, IsLeast (↑(P i) : Set (Fin n)) (emb s i) ∧
    IsGreatest (↑(P i) : Set (Fin n)) (emb t (σ i)) ∧
    ∀ x ∈ P i, x < emb t (σ i) → x.val < m) ∧
  (∀ i j, i ≠ j → Disjoint (P i) (P j))

noncomputable def boundedPathSum {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (s t : KSubset n k) : R := by
  classical
  exact ∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) *
    ∑ P : Fin k → Finset (Fin n),
      if validFamily m s t σ P then ∏ i, pathWeight A (P i) else 0

lemma boundedPathSum_eq_disjointPathSum {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (s t : KSubset n k) :
    boundedPathSum A n s t = disjointPathSum A s t := by
  classical
  unfold boundedPathSum disjointPathSum
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  have hiff : validFamily n s t σ P ↔
      (∀ i, IsLeast (↑(P i) : Set (Fin n)) (emb s i) ∧
        IsGreatest (↑(P i) : Set (Fin n)) (emb t (σ i))) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) := by
    unfold validFamily
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => ⟨(h1 i).1, (h1 i).2.1⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => ⟨(h1 i).1, (h1 i).2, fun x _ _ => x.isLt⟩, h2⟩
  simp [hiff]

lemma boundedPathSum_zero {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (s t : KSubset n k) :
    boundedPathSum A 0 s t = (1 : Matrix (KSubset n k) (KSubset n k) R) s t := by
  classical
  unfold boundedPathSum
  have hchar : ∀ σ P, validFamily 0 s t σ P ↔
      (∀ i, emb s i = emb t (σ i)) ∧ P = fun i => {emb s i} := by
    intro σ P
    constructor
    · rintro ⟨h1, _⟩
      have heq : ∀ i, emb s i = emb t (σ i) := by
        intro i
        have hle : emb s i ≤ emb t (σ i) := (h1 i).2.1.2 (h1 i).1.1
        rcases lt_or_eq_of_le hle with hlt | h
        · exfalso; exact Nat.not_lt_zero _ ((h1 i).2.2 (emb s i) (h1 i).1.1 hlt)
        · exact h
      refine ⟨heq, funext fun i => ?_⟩
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have hle : x ≤ emb t (σ i) := (h1 i).2.1.2 hx
        rcases lt_or_eq_of_le hle with hlt | h
        · exfalso; exact Nat.not_lt_zero _ ((h1 i).2.2 x hx hlt)
        · exact h.trans (heq i).symm
      · rintro rfl
        exact (h1 i).1.1
    · rintro ⟨heq, rfl⟩
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · simp [IsLeast, lowerBounds]
        · simp [IsGreatest, upperBounds, heq i]
        · intro x hx hlt
          simp only [Finset.mem_singleton] at hx
          subst hx
          rw [heq i] at hlt
          exact absurd hlt (lt_irrefl _)
      · simp [(emb s).injective.ne hij]
  by_cases hst : s = t
  · subst hst
    rw [Matrix.one_apply_eq]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
      rw [Finset.sum_eq_single (fun i => {emb s i})]
      · rw [if_pos ((hchar 1 _).mpr ⟨fun _ => rfl, rfl⟩)]
        exact Finset.prod_eq_one fun i _ => pathWeight_singleton A (emb s i)
      · intro P _ hP
        rw [if_neg]
        intro hv
        exact hP ((hchar 1 P).mp hv).2
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro σ _ hσ
      have h0 : (∑ P : Fin k → Finset (Fin n),
          if validFamily 0 s s σ P then ∏ i, pathWeight A (P i) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro P _
        rw [if_neg]
        intro hv
        have heq := ((hchar σ P).mp hv).1
        apply hσ
        apply Equiv.ext
        intro i
        exact ((emb s).injective (heq i)).symm
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Matrix.one_apply_ne hst]
    apply Finset.sum_eq_zero
    intro σ _
    have h0 : (∑ P : Fin k → Finset (Fin n),
        if validFamily 0 s t σ P then ∏ i, pathWeight A (P i) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro P _
      rw [if_neg]
      intro hv
      have heq := ((hchar σ P).mp hv).1
      apply hst
      apply Subtype.ext
      ext x
      rw [mem_iff_exists_emb, mem_iff_exists_emb]
      exact ⟨fun ⟨i, hi⟩ => ⟨σ i, (heq i).symm.trans hi⟩,
        fun ⟨j, hj⟩ => ⟨σ.symm j, by rw [heq, σ.apply_symm_apply]; exact hj⟩⟩
    rw [h0, mul_zero]

lemma validFamily_step_no_r {n k : ℕ} (m : ℕ) (hm : m < n)
    (s t : KSubset n k) (σ : Equiv.Perm (Fin k)) (P : Fin k → Finset (Fin n)) :
    (validFamily (m + 1) s t σ P ∧ ¬ ∃ i, (⟨m, hm⟩ : Fin n) ∈ P i ∧ (⟨m, hm⟩ : Fin n) < emb t (σ i)) ↔
      validFamily m s t σ P := by
  constructor
  · rintro ⟨⟨h1, h2⟩, hno⟩
    refine ⟨fun i => ⟨(h1 i).1, (h1 i).2.1, fun x hx hlt => ?_⟩, h2⟩
    have hxm : x.val < m + 1 := (h1 i).2.2 x hx hlt
    have hne : x ≠ ⟨m, hm⟩ := fun h => hno ⟨i, h ▸ hx, h ▸ hlt⟩
    have hvalne : x.val ≠ m := fun h => hne (Fin.ext h)
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => ⟨(h1 i).1, (h1 i).2.1, fun x hx hlt => Nat.lt_succ_of_lt ((h1 i).2.2 x hx hlt)⟩, h2⟩, ?_⟩
    rintro ⟨i, hri, hlt⟩
    exact Nat.lt_irrefl m ((h1 i).2.2 ⟨m, hm⟩ hri hlt)

lemma validFamily_step_has_r_notMem {n k : ℕ} (m : ℕ) (hm : m < n)
    (s t : KSubset n k) (σ : Equiv.Perm (Fin k)) (P : Fin k → Finset (Fin n))
    (hv : validFamily (m + 1) s t σ P)
    (hhas : ∃ i, (⟨m, hm⟩ : Fin n) ∈ P i ∧ (⟨m, hm⟩ : Fin n) < emb t (σ i)) :
    (⟨m, hm⟩ : Fin n) ∉ t.1 := by
  intro hrt
  obtain ⟨i, hri, hlt⟩ := hhas
  obtain ⟨j, hj⟩ := (mem_iff_exists_emb t ⟨m, hm⟩).mp hrt
  have hij : i ≠ σ.symm j := by
    intro h
    subst h
    rw [σ.apply_symm_apply, hj] at hlt
    exact lt_irrefl _ hlt
  have hrj : (⟨m, hm⟩ : Fin n) ∈ P (σ.symm j) := by
    have h := (hv.1 (σ.symm j)).2.1.1
    rwa [σ.apply_symm_apply, hj] at h
  exact Finset.disjoint_left.mp (hv.2 i (σ.symm j) hij) hri hrj

lemma boundedPathSum_step {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, j ≤ i → A i j = 0)
    (m : ℕ) (hm : m < n) (s t : KSubset n k) :
    (∑ u : KSubset n k, boundedPathSum A m s u * compound (k := k) (rowFactor A ⟨m, hm⟩) u t) =
      boundedPathSum A (m + 1) s t := by
  classical
  set r : Fin n := ⟨m, hm⟩
  -- Split RHS into those without r as non-terminal vertex and those with r as non-terminal vertex
  have hRHS_split : boundedPathSum A (m + 1) s t =
      boundedPathSum A m s t +
        ∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) *
          ∑ P : Fin k → Finset (Fin n),
            if validFamily (m + 1) s t σ P ∧ ∃ i, r ∈ P i ∧ r < emb t (σ i) then
              ∏ i, pathWeight A (P i)
            else 0 := by
    unfold boundedPathSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases hv : validFamily (m + 1) s t σ P
    · by_cases hhas : ∃ i, r ∈ P i ∧ r < emb t (σ i)
      · have hnotm : ¬ validFamily m s t σ P := fun h =>
          ((validFamily_step_no_r m hm s t σ P).mpr h).2 hhas
        simp [hv, hhas, hnotm]
      · have hm_ok : validFamily m s t σ P :=
          (validFamily_step_no_r m hm s t σ P).mp ⟨hv, hhas⟩
        simp [hv, hhas, hm_ok]
    · have hnotm : ¬ validFamily m s t σ P := fun h =>
        hv ((validFamily_step_no_r m hm s t σ P).mpr h).1
      simp [hv, hnotm]
  -- Split LHS into u = t and u ≠ t
  have hLHS_split : (∑ u : KSubset n k, boundedPathSum A m s u * compound (k := k) (rowFactor A r) u t) =
      boundedPathSum A m s t +
        ∑ u ∈ Finset.univ.erase t, boundedPathSum A m s u * compound (k := k) (rowFactor A r) u t := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), compound_rowFactor_diag A hA r t, mul_one]
  rw [hLHS_split, hRHS_split]
  congr 1
  -- Case 1: r ∈ t.1 (both extra sums are 0)
  by_cases hrt : r ∈ t.1
  · have hL0 : (∑ u ∈ Finset.univ.erase t,
        boundedPathSum A m s u * compound (k := k) (rowFactor A r) u t) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hne : u ≠ t := (Finset.mem_erase.mp hu).1
      have hnot : ¬ (r ∈ u.1 ∧ u.1.erase r ⊆ t.1) := by
        rintro ⟨hru, hsub⟩
        apply hne
        apply Subtype.ext
        apply Finset.eq_of_subset_of_card_le _ (by rw [u.2, t.2])
        intro x hx
        by_cases hxr : x = r
        · exact hxr ▸ hrt
        · exact hsub (Finset.mem_erase.mpr ⟨hxr, hx⟩)
      rw [compound_rowFactor_zero A r u t hne hnot, mul_zero]
    have hR0 : (∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) *
        ∑ P : Fin k → Finset (Fin n),
          if validFamily (m + 1) s t σ P ∧ ∃ i, r ∈ P i ∧ r < emb t (σ i) then
            ∏ i, pathWeight A (P i)
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro σ _
      have h0 : (∑ P : Fin k → Finset (Fin n),
          if validFamily (m + 1) s t σ P ∧ ∃ i, r ∈ P i ∧ r < emb t (σ i) then
            ∏ i, pathWeight A (P i)
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro P _
        rw [if_neg]
        rintro ⟨hv, hhas⟩
        exact validFamily_step_has_r_notMem m hm s t σ P hv hhas hrt
      rw [h0, mul_zero]
    rw [hL0, hR0]
  -- Case 2: r ∉ t.1
  · -- Reindex LHS over v ∈ t.1 with r < v
    let mkU : ∀ v ∈ t.1, KSubset n k := fun v hv =>
      ⟨insert r (t.1.erase v), by
        have hr_nmem : r ∉ t.1.erase v := fun h => hrt (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hr_nmem, Finset.card_erase_of_mem hv, t.2]
        have hpos : 0 < k := by
          rw [← t.2]
          exact Finset.card_pos.mpr ⟨v, hv⟩
        omega⟩
    have hLHS_v : (∑ u ∈ Finset.univ.erase t,
        boundedPathSum A m s u * compound (k := k) (rowFactor A r) u t) =
        ∑ v ∈ t.1.filter (fun v => r < v),
          if hv : v ∈ t.1 then
            let u := mkU v hv
            have hru : r ∈ u.1 := Finset.mem_insert_self r _
            have herase : u.1.erase r = t.1.erase v :=
              Finset.erase_insert (fun h => hrt (Finset.mem_of_mem_erase h))
            let τ := swapPerm u t r v hru hv herase
            boundedPathSum A m s u * (((τ.sign : ℤ) : R) * A r v)
          else 0 := by
      -- Restrict u to those with r ∈ u.1 ∧ u.1.erase r ⊆ t.1 ∧ ∃ v ∈ t.1, r < v ∧ u.1.erase r = t.1.erase v
      have hsub : (∑ u ∈ Finset.univ.erase t,
          boundedPathSum A m s u * compound (k := k) (rowFactor A r) u t) =
          ∑ u ∈ (Finset.univ.erase t).filter (fun u => r ∈ u.1 ∧ u.1.erase r ⊆ t.1),
            boundedPathSum A m s u * compound (k := k) (rowFactor A r) u t := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_).symm
        have hne : u ≠ t := (Finset.mem_erase.mp hu).1
        rw [compound_rowFactor_zero A r u t hne (by simpa [hu] using hnot), mul_zero]
      rw [hsub]
      -- First rewrite sum over v ∈ t.1 (terms with v ≤ r vanish since A r v = 0)
      have hv_filter : (∑ v ∈ t.1.filter (fun v => r < v),
          if hv : v ∈ t.1 then
            let u := mkU v hv
            have hru : r ∈ u.1 := Finset.mem_insert_self r _
            have herase : u.1.erase r = t.1.erase v :=
              Finset.erase_insert (fun h => hrt (Finset.mem_of_mem_erase h))
            let τ := swapPerm u t r v hru hv herase
            boundedPathSum A m s u * (((τ.sign : ℤ) : R) * A r v)
          else 0) =
          ∑ v ∈ t.1,
            if hv : v ∈ t.1 then
              let u := mkU v hv
              have hru : r ∈ u.1 := Finset.mem_insert_self r _
              have herase : u.1.erase r = t.1.erase v :=
                Finset.erase_insert (fun h => hrt (Finset.mem_of_mem_erase h))
              let τ := swapPerm u t r v hru hv herase
              boundedPathSum A m s u * (((τ.sign : ℤ) : R) * A r v)
            else 0 := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v hvt hnot => ?_
        have hle : v ≤ r := le_of_not_gt (by simpa [hvt] using hnot)
        simp [hvt, hA r v hle]
      rw [hv_filter]
      symm
      refine Finset.sum_bij (fun v hv => mkU v hv) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨?_, Finset.mem_insert_self r _, ?_⟩
        · intro heq
          have : r ∈ t.1 := by rw [← heq]; exact Finset.mem_insert_self r _
          exact hrt this
        · intro x hx
          have hx' : x ∈ t.1.erase v := by
            rwa [Finset.erase_insert (fun h => hrt (Finset.mem_of_mem_erase h))] at hx
          exact Finset.mem_of_mem_erase hx'
      · intro v₁ hv₁ v₂ hv₂ heq
        have heq' : t.1.erase v₁ = t.1.erase v₂ := by
          have h1 := congrArg (fun u : KSubset n k => u.1.erase r) heq
          dsimp [mkU] at h1
          rwa [Finset.erase_insert (fun h => hrt (Finset.mem_of_mem_erase h)),
            Finset.erase_insert (fun h => hrt (Finset.mem_of_mem_erase h))] at h1
        by_contra hne
        have hv₁_in : v₁ ∈ t.1.erase v₂ := Finset.mem_erase.mpr ⟨hne, hv₁⟩
        rw [← heq'] at hv₁_in
        exact (Finset.notMem_erase v₁ t.1) hv₁_in
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hu
        obtain ⟨hne, hru, hsub⟩ := hu
        have hcard : (t.1 \ u.1.erase r).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_erase_of_mem hru, t.2, u.2]
          have hpos : 0 < k := by rw [← u.2]; exact Finset.card_pos.mpr ⟨r, hru⟩
          omega
        obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard
        have hv_mem : v ∈ t.1 \ u.1.erase r := by rw [hv_eq]; exact Finset.mem_singleton_self v
        obtain ⟨hvt, hvnu⟩ := Finset.mem_sdiff.mp hv_mem
        refine ⟨v, hvt, ?_⟩
        apply Subtype.ext
        dsimp [mkU]
        have herase : t.1.erase v = u.1.erase r := by
          ext x
          rw [Finset.mem_erase]
          constructor
          · rintro ⟨hxv, hxt⟩
            by_contra hxn
            have : x ∈ t.1 \ u.1.erase r := Finset.mem_sdiff.mpr ⟨hxt, hxn⟩
            rw [hv_eq, Finset.mem_singleton] at this
            exact hxv this
          · intro hxu
            exact ⟨fun h => hvnu (h ▸ hxu), hsub hxu⟩
        rw [herase, Finset.insert_erase hru]
      · intro v hv
        rw [dif_pos hv]
        have hrv : r ≠ v := fun h => hrt (h ▸ hv)
        have hru : r ∈ (mkU v hv).1 := Finset.mem_insert_self r _
        have herase : (mkU v hv).1.erase r = t.1.erase v :=
          Finset.erase_insert (fun h => hrt (Finset.mem_of_mem_erase h))
        rw [compound_rowFactor_swap A r v hrv (mkU v hv) t hru hv herase]
    -- Now decompose RHS Case B by the unique v = emb t (σ' i₀) where r ∈ P' i₀ ∧ r < v
    have hRHS_v : (∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) *
        ∑ P : Fin k → Finset (Fin n),
          if validFamily (m + 1) s t σ P ∧ ∃ i, r ∈ P i ∧ r < emb t (σ i) then
            ∏ i, pathWeight A (P i)
          else 0) =
        ∑ v ∈ t.1.filter (fun v => r < v),
          ∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) *
            ∑ P : Fin k → Finset (Fin n),
              if validFamily (m + 1) s t σ P ∧ ∃ i, r ∈ P i ∧ emb t (σ i) = v then
                ∏ i, pathWeight A (P i)
              else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases hv : validFamily (m + 1) s t σ P
      · by_cases hhas : ∃ i, r ∈ P i ∧ r < emb t (σ i)
        · obtain ⟨i₀, hri₀, hlt₀⟩ := hhas
          set v₀ := emb t (σ i₀)
          have hv₀_mem : v₀ ∈ t.1.filter (fun v => r < v) :=
            Finset.mem_filter.mpr ⟨emb_mem t (σ i₀), hlt₀⟩
          rw [if_pos ⟨hv, ⟨i₀, hri₀, hlt₀⟩⟩]
          symm
          rw [Finset.sum_eq_single v₀]
          · rw [if_pos ⟨hv, ⟨i₀, hri₀, rfl⟩⟩]
          · intro v hv_f hne
            rw [if_neg]
            rintro ⟨_, ⟨i, hri, hvi⟩⟩
            have hi : i = i₀ := by
              by_contra hneq
              exact Finset.disjoint_left.mp (hv.2 i i₀ hneq) hri hri₀
            subst hi
            exact hne hvi.symm
          · intro h; exact absurd hv₀_mem h
        · rw [if_neg (fun h => hhas h.2)]
          symm
          apply Finset.sum_eq_zero
          intro v hv_f
          rw [if_neg]
          rintro ⟨_, ⟨i, hri, hvi⟩⟩
          exact hhas ⟨i, hri, hvi.symm ▸ (Finset.mem_filter.mp hv_f).2⟩
      · rw [if_neg (fun h => hv h.1)]
        symm
        apply Finset.sum_eq_zero
        intro v _
        rw [if_neg (fun h => hv h.1)]
    rw [hLHS_v, hRHS_v]
    refine Finset.sum_congr rfl fun v hv_f => ?_
    obtain ⟨hvt, hrv_lt⟩ := Finset.mem_filter.mp hv_f
    rw [dif_pos hvt]
    set u : KSubset n k := mkU v hvt
    have hru : r ∈ u.1 := Finset.mem_insert_self r _
    have herase : u.1.erase r = t.1.erase v :=
      Finset.erase_insert (fun h => hrt (Finset.mem_of_mem_erase h))
    set τ : Equiv.Perm (Fin k) := swapPerm u t r v hru hvt herase
    obtain ⟨j₀, hj₀⟩ := (mem_iff_exists_emb u r).mp hru
    have hτj₀ : emb t (τ j₀) = v := by rw [emb_swapPerm, if_pos hj₀]
    have hτ_ne : ∀ j, j ≠ j₀ → emb t (τ j) = emb u j := by
      intro j hj
      have hjr : emb u j ≠ r := fun h => hj ((emb u).injective (h.trans hj₀.symm))
      rw [emb_swapPerm, if_neg hjr]
    have hv_nu : v ∉ u.1 := by
      intro hvu
      have hrv_ne : v ≠ r := ne_of_gt hrv_lt
      have : v ∈ u.1.erase r := Finset.mem_erase.mpr ⟨hrv_ne, hvu⟩
      rw [herase] at this
      exact Finset.notMem_erase v t.1 this
    -- Match term for this fixed v by reindexing σ' = τ * σ and P' = update P (σ⁻¹ j₀) (insert v (P (σ⁻¹ j₀)))
    unfold boundedPathSum
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    have hsign : ((σ.sign : ℤ) : R) * (((τ.sign : ℤ) : R) * A r v) =
        ((((τ * σ).sign : ℤ) : R) * A r v) := by
      rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
      ring
    calc
      ((σ.sign : ℤ) : R) *
          (∑ P : Fin k → Finset (Fin n), if validFamily m s u σ P then ∏ i, pathWeight A (P i) else 0) *
          (((τ.sign : ℤ) : R) * A r v)
        = (((τ * σ).sign : ℤ) : R) *
            ∑ P : Fin k → Finset (Fin n),
              if validFamily m s u σ P then A r v * ∏ i, pathWeight A (P i) else 0 := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          split_ifs
          · rw [← mul_assoc, mul_comm (((σ.sign : ℤ) : R) * _), ← mul_assoc]
            rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
            ring
          · ring
      _ = (((τ * σ).sign : ℤ) : R) *
            ∑ P' : Fin k → Finset (Fin n),
              if validFamily (m + 1) s t (τ * σ) P' ∧ ∃ i, r ∈ P' i ∧ emb t ((τ * σ) i) = v then
                ∏ i, pathWeight A (P' i)
              else 0 := by
          congr 1
          set i₀ : Fin k := σ.symm j₀
          have hσi₀ : σ i₀ = j₀ := σ.apply_symm_apply j₀
          have hτσi₀ : emb t ((τ * σ) i₀) = v := by
            simp only [Equiv.Perm.mul_apply, hσi₀, hτj₀]
          have hτσ_ne : ∀ i, i ≠ i₀ → emb t ((τ * σ) i) = emb u (σ i) := by
            intro i hi
            have hσi : σ i ≠ j₀ := fun h => hi (σ.injective (h.trans hσi₀.symm))
            simp only [Equiv.Perm.mul_apply, hτ_ne (σ i) hσi]
          have hui₀ : emb u (σ i₀) = r := by rw [hσi₀, hj₀]
          -- Bijection on Fin k → Finset (Fin n): validFamily m s u σ P ↔ validFamily (m+1) s t (τ*σ) P' ∧ r ∈ P' i₀
          refine Finset.sum_bij_ne_zero
            (fun P _ _ => Function.update P i₀ (insert v (P i₀))) ?_ ?_ ?_ ?_
          · intro P _ _
            exact Finset.mem_univ _
          · intro P₁ _ hne₁ P₂ _ hne₂ heq
            have hv₁ : validFamily m s u σ P₁ := by by_contra h; simp [h] at hne₁
            have hv₂ : validFamily m s u σ P₂ := by by_contra h; simp [h] at hne₂
            have hvnP₁ : v ∉ P₁ i₀ := fun hv => not_lt_of_ge (hui₀ ▸ (hv₁.1 i₀).2.1.2 hv) hrv_lt
            have hvnP₂ : v ∉ P₂ i₀ := fun hv => not_lt_of_ge (hui₀ ▸ (hv₂.1 i₀).2.1.2 hv) hrv_lt
            funext i
            by_cases hi : i = i₀
            · subst hi
              have h0 := congrFun heq i₀
              simp only [Function.update_self] at h0
              have h1 := congrArg (fun S => S.erase v) h0
              rwa [Finset.erase_insert hvnP₁, Finset.erase_insert hvnP₂] at h1
            · have h0 := congrFun heq i
              simpa [Function.update_of_ne hi] using h0
          · intro P' _ hne'
            have hcond : validFamily (m + 1) s t (τ * σ) P' ∧
                ∃ i, r ∈ P' i ∧ emb t ((τ * σ) i) = v := by
              by_contra h
              exact hne' (if_neg h)
            obtain ⟨hv', ⟨i, hri, hvi⟩⟩ := hcond
            have hi : i = i₀ := (τ * σ).injective ((emb t).injective (hvi.trans hτσi₀.symm))
            subst hi
            let P : Fin k → Finset (Fin n) := Function.update P' i₀ ((P' i₀).erase v)
            have hv_in : v ∈ P' i₀ := hτσi₀ ▸ (hv'.1 i₀).2.1.1
            have hupd : Function.update P i₀ (insert v (P i₀)) = P' := by
              funext j
              by_cases hj : j = i₀
              · subst hj
                simp only [P, Function.update_self, Finset.insert_erase hv_in]
              · simp [P, Function.update_of_ne hj]
            have hvm : validFamily m s u σ P := by
              refine ⟨fun j => ?_, fun a b hab => ?_⟩
              · by_cases hj : j = i₀
                · subst hj
                  simp only [P, Function.update_self, hui₀]
                  have hmax_r : IsGreatest (↑((P' i₀).erase v) : Set (Fin n)) r := by
                    refine ⟨Finset.mem_erase.mpr ⟨ne_of_lt hrv_lt, hri⟩, ?_⟩
                    intro x hx
                    obtain ⟨hxv, hxP'⟩ := Finset.mem_erase.mp hx
                    have hle : x ≤ v := hτσi₀ ▸ (hv'.1 i₀).2.1.2 hxP'
                    have hlt : x < v := lt_of_le_of_ne hle hxv
                    have hxm : x.val < m + 1 := (hv'.1 i₀).2.2 x hxP' (hτσi₀.symm ▸ hlt)
                    exact Fin.le_def.mpr (Nat.lt_succ_iff.mp hxm)
                  refine ⟨?_, hmax_r, ?_⟩
                  · have hsne : emb s i₀ ≠ v := by
                      intro heq
                      have hle : v ≤ r := heq ▸ (hv'.1 i₀).1.2 hri
                      exact not_lt_of_ge hle hrv_lt
                    refine ⟨Finset.mem_erase.mpr ⟨hsne, (hv'.1 i₀).1.1⟩, ?_⟩
                    intro x hx
                    exact (hv'.1 i₀).1.2 (Finset.mem_of_mem_erase hx)
                  · intro x _ hlt
                    exact Fin.lt_def.mp hlt
                · simp only [P, Function.update_of_ne hj]
                  rw [← hτσ_ne j hj]
                  refine ⟨(hv'.1 j).1, (hv'.1 j).2.1, fun x hx hlt => ?_⟩
                  have hxm : x.val < m + 1 := (hv'.1 j).2.2 x hx hlt
                  have hxr : x ≠ r := fun h =>
                    Finset.disjoint_left.mp (hv'.2 j i₀ hj) (h ▸ hx) hri
                  have hvalne : x.val ≠ m := fun h => hxr (Fin.ext h)
                  omega
              · dsimp only [P]
                by_cases ha : a = i₀
                · subst ha
                  rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]
                  exact Disjoint.mono_left (Finset.erase_subset v _) (hv'.2 i₀ b hab)
                · by_cases hb : b = i₀
                  · subst hb
                    rw [Function.update_of_ne ha, Function.update_self]
                    exact Disjoint.mono_right (Finset.erase_subset v _) (hv'.2 a i₀ hab)
                  · rw [Function.update_of_ne ha, Function.update_of_ne hb]
                    exact hv'.2 a b hab
            have hpw : (∏ j : Fin k, pathWeight A (P' j)) =
                A r v * ∏ j : Fin k, pathWeight A (P j) := by
              rw [← hupd, ← Finset.mul_prod_erase Finset.univ
                (fun j => pathWeight A (Function.update P i₀ (insert v (P i₀)) j)) (Finset.mem_univ i₀),
                ← Finset.mul_prod_erase Finset.univ (fun j => pathWeight A (P j)) (Finset.mem_univ i₀)]
              simp only [Function.update_self]
              rw [pathWeight_insert_gt A (P i₀) (hui₀ ▸ (hvm.1 i₀).2.1) hrv_lt, mul_assoc]
              congr 2
              refine Finset.prod_congr rfl fun j hj => ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            have hprod_ne : (∏ j : Fin k, pathWeight A (P' j)) ≠ 0 := by
              rw [if_pos ⟨hv', ⟨i₀, hri, hτσi₀⟩⟩] at hne'
              exact hne'
            refine ⟨P, Finset.mem_univ _, ?_, hupd⟩
            rw [if_pos hvm, ← hpw]
            exact hprod_ne
          · intro P _ hne
            have hvm : validFamily m s u σ P := by by_contra h; exact hne (if_neg h)
            have hvnP : ∀ j, v ∉ P j := by
              intro j hvj
              have hle : v ≤ emb u (σ j) := (hvm.1 j).2.1.2 hvj
              rcases lt_or_eq_of_le hle with hlt | heq
              · exact not_lt_of_gt hrv_lt (Fin.lt_def.mpr ((hvm.1 j).2.2 v hvj hlt))
              · exact hv_nu (heq ▸ emb_mem u (σ j))
            have hvalid' : validFamily (m + 1) s t (τ * σ) (Function.update P i₀ (insert v (P i₀))) ∧
                ∃ i, r ∈ Function.update P i₀ (insert v (P i₀)) i ∧ emb t ((τ * σ) i) = v := by
              refine ⟨⟨fun i => ?_, fun a b hab => ?_⟩, ⟨i₀, ?_, hτσi₀⟩⟩
              · by_cases hi : i = i₀
                · subst hi
                  simp only [Function.update_self, hτσi₀]
                  refine ⟨?_, ?_, ?_⟩
                  · refine ⟨Finset.mem_insert_of_mem (hvm.1 i₀).1.1, ?_⟩
                    intro x hx
                    rcases Finset.mem_insert.mp hx with rfl | hxP
                    · exact le_trans (hui₀ ▸ (hvm.1 i₀).2.1.2 (hvm.1 i₀).1.1) (le_of_lt hrv_lt)
                    · exact (hvm.1 i₀).1.2 hxP
                  · refine ⟨Finset.mem_insert_self v _, ?_⟩
                    intro x hx
                    rcases Finset.mem_insert.mp hx with rfl | hxP
                    · exact le_rfl
                    · exact le_trans (hui₀ ▸ (hvm.1 i₀).2.1.2 hxP) (le_of_lt hrv_lt)
                  · intro x hx hlt
                    rcases Finset.mem_insert.mp hx with rfl | hxP
                    · exact absurd hlt (lt_irrefl _)
                    · exact Nat.lt_succ_of_le (Fin.le_def.mp (hui₀ ▸ (hvm.1 i₀).2.1.2 hxP))
                · simp only [Function.update_of_ne hi, hτσ_ne i hi]
                  exact ⟨(hvm.1 i).1, (hvm.1 i).2.1,
                    fun x hx hlt => Nat.lt_succ_of_lt ((hvm.1 i).2.2 x hx hlt)⟩
              · by_cases ha : a = i₀
                · subst ha
                  rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]
                  exact Finset.disjoint_insert_left.mpr ⟨hvnP b, hvm.2 i₀ b hab⟩
                · by_cases hb : b = i₀
                  · subst hb
                    rw [Function.update_of_ne ha, Function.update_self]
                    exact Finset.disjoint_insert_right.mpr ⟨hvnP a, hvm.2 a i₀ hab⟩
                  · rw [Function.update_of_ne ha, Function.update_of_ne hb]
                    exact hvm.2 a b hab
              · simp only [Function.update_self]
                exact Finset.mem_insert_of_mem (hui₀ ▸ (hvm.1 i₀).2.1.1)
            rw [if_pos hvm, if_pos hvalid']
            symm
            rw [← Finset.mul_prod_erase Finset.univ
              (fun i => pathWeight A (Function.update P i₀ (insert v (P i₀)) i)) (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase Finset.univ (fun i => pathWeight A (P i)) (Finset.mem_univ i₀)]
            simp only [Function.update_self]
            rw [pathWeight_insert_gt A (P i₀) (hui₀ ▸ (hvm.1 i₀).2.1) hrv_lt, mul_assoc]
            congr 2
            refine Finset.prod_congr rfl fun i hi => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma prefixFactors_eq_boundedPathSum {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j, j ≤ i → A i j = 0)
    (m : ℕ) (hm : m ≤ n) :
    ((((List.finRange n).take m).map (fun i => compound (k := k) (rowFactor A i))).prod) =
      Matrix.of (fun s t => boundedPathSum A m s t) := by
  induction m with
  | zero =>
    ext s t
    simp [boundedPathSum_zero]
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_le hm
    rw [take_succ_finRange hm', List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, ih (Nat.le_of_lt hm')]
    ext s t
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact boundedPathSum_step A hA m hm' s t

end OMA_mo_418328

theorem OMA.solution : type_of% @OMA.S_mo_418328.main := by
  intro R _ n k A hA
  dsimp only
  constructor
  · rw [OMA_mo_418328.inv_one_sub_eq_list_prod A hA, OMA_mo_418328.compound_list_prod]
    simp only [List.ofFn_eq_map, List.map_map]
    rfl
  · intro s t
    have h1 : (List.ofFn (fun i => compound (k := k) (rowFactor A i))).prod =
        (((List.finRange n).take n).map (fun i => compound (k := k) (rowFactor A i))).prod := by
      simp only [List.ofFn_eq_map,
        List.take_of_length_le (by simp : (List.finRange n).length ≤ n)]
    rw [h1, OMA_mo_418328.prefixFactors_eq_boundedPathSum A hA n le_rfl]
    exact OMA_mo_418328.boundedPathSum_eq_disjointPathSum A s t

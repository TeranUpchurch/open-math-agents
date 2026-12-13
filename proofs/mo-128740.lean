import OMAStatements.S_mo_128740

open OMA.S_mo_128740
open TopologicalSpace
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_128740.main := by
  intro X _ D hall
  letI := D.instO
  letI := D.instFadd
  letI := D.instFmod
  letI := D.instGadd
  letI := D.instGmod
  letI := D.instTadd
  letI := D.instTmod
  have htmul : ∀ {U V : Opens X} (h : V ≤ U) (f : D.Fsec U) (g : D.Gsec U),
      tensorResFun D h (f ⊗ₜ[D.Osec U] g) =
        D.resF h f ⊗ₜ[D.Osec V] D.resG h g := by
    intro U V h f g
    simp [tensorResFun]
  have hcompat : ∀ {U V : Opens X} (h : V ≤ U) (x : tensorSec D U),
      D.affineEquiv V (hall V) (tensorResFun D h x) =
        D.resT h (D.affineEquiv U (hall U) x) := by
    intro U V h x
    induction x using TensorProduct.induction_on with
    | zero => simp [tensorResFun, D.resT_zero]
    | tmul f g =>
        rw [htmul h f g]
        exact D.affineEquiv_tmul h (hall U) (hall V) f g
    | add x y hx hy =>
        have hrest : tensorResFun D h (x + y) =
            tensorResFun D h x + tensorResFun D h y := by
          simp [tensorResFun]
        simp only [hrest, map_add, D.resT_add, hx, hy]
  refine ⟨?_, ?_⟩
  · intro U ι V hV s hs
    have hsT : ∀ i j,
        D.resT (show V i ⊓ V j ≤ V i from inf_le_left)
            (D.affineEquiv (V i) (hall (V i)) (s i)) =
          D.resT (show V i ⊓ V j ≤ V j from inf_le_right)
            (D.affineEquiv (V j) (hall (V j)) (s j)) := by
      intro i j
      have hsi : tensorResFun D (show V i ⊓ V j ≤ V i from inf_le_left) (s i) =
          tensorResFun D (show V i ⊓ V j ≤ V j from inf_le_right) (s j) :=
        hs i j
      rw [← hcompat (show V i ⊓ V j ≤ V i from inf_le_left) (s i),
        ← hcompat (show V i ⊓ V j ≤ V j from inf_le_right) (s j), hsi]
    obtain ⟨t, ht, htuniq⟩ := D.sheafT U ι V hV
      (fun i => D.affineEquiv (V i) (hall (V i)) (s i)) hsT
    refine ⟨(D.affineEquiv U (hall U)).symm t, ?_, ?_⟩
    · intro i
      have hgoal : tensorResFun D (hV i) ((D.affineEquiv U (hall U)).symm t) =
          s i := by
        apply (D.affineEquiv (V i) (hall (V i))).injective
        show D.affineEquiv (V i) (hall (V i))
            (tensorResFun D (hV i) ((D.affineEquiv U (hall U)).symm t)) =
          D.affineEquiv (V i) (hall (V i)) (s i)
        rw [hcompat, LinearEquiv.apply_symm_apply]
        exact ht i
      exact hgoal
    · intro t' ht'
      apply (D.affineEquiv U (hall U)).injective
      show D.affineEquiv U (hall U) t' =
        D.affineEquiv U (hall U) ((D.affineEquiv U (hall U)).symm t)
      rw [LinearEquiv.apply_symm_apply]
      apply htuniq
      intro i
      show D.resT (hV i) (D.affineEquiv U (hall U) t') =
        D.affineEquiv (V i) (hall (V i)) (s i)
      have ht'i : tensorResFun D (hV i) t' = s i := ht' i
      rw [← hcompat (hV i) t', ht'i]
  · intro U hU
    exact ⟨D.affineEquiv U hU⟩

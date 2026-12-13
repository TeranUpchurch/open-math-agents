import OMAStatements.S_mo_86943

open OMA.S_mo_86943
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_86943.main := by
  intro α _ μ D
  constructor
  · intro t ht htarea
    have hvol := D.volume t ht
    rw [min_eq_right htarea] at hvol
    have hcov : μ (D.covered t) = μ Set.univ := by
      rw [hvol, ENNReal.ofReal_toReal D.area_ne_top]
    rw [measure_compl (D.covered_measurable t) (by rw [hcov]; exact D.area_ne_top), hcov, tsub_self]
  · intro V0 hV0 _
    have hpos : 0 < (μ Set.univ).toReal :=
      ENNReal.toReal_pos D.area_pos.ne' D.area_ne_top
    refine ⟨fun _ => V0 / (μ Set.univ).toReal, D.lap_const _, ?_, ?_⟩
    · intro x
      exact div_nonneg hV0 hpos.le
    · show ∫ _, V0 / (μ Set.univ).toReal ∂μ = V0
      rw [integral_const, smul_eq_mul, mul_comm]
      show V0 / (μ Set.univ).toReal * (μ Set.univ).toReal = V0
      exact div_mul_cancel₀ V0 (ne_of_gt hpos)

import OMAStatements.S_mo_324640

open MvPolynomial OMA.S_mo_324640

theorem OMA.solution : type_of% @OMA.S_mo_324640.main := by
  intro K _ _ a b c d e x y
  have hg : gM (minorMatrix (cat a b c d e)) x y = explicitH a b c d e x y / 48 := by
    simp [gM, minorMatrix, cat, explicitH, Fin.sum_univ_three, Matrix.det_fin_two, Fin.succAbove]
    ring
  have hnum : ∀ (i : Fin 2) (n : ℕ), pderiv i ((n : ℕ) : MvPolynomial (Fin 2) K) = 0 :=
    fun i n => Derivation.map_natCast _ n
  have h2 : ∀ i : Fin 2, pderiv i (2 : MvPolynomial (Fin 2) K) = 0 := fun i => by
    simpa using hnum i 2
  have h3 : ∀ i : Fin 2, pderiv i (3 : MvPolynomial (Fin 2) K) = 0 := fun i => by
    simpa using hnum i 3
  have h4 : ∀ i : Fin 2, pderiv i (4 : MvPolynomial (Fin 2) K) = 0 := fun i => by
    simpa using hnum i 4
  have hh : eval ![x, y] (hessDet (quartic a b c d e)) = 3 * explicitH a b c d e x y := by
    simp [hessDet, quartic, explicitH, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      Pi.single_apply, h2, h3, h4]
    ring
  refine ⟨?_, ?_⟩
  · rw [hg]; ring
  · rw [hh, hg]; ring

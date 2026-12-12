import OMAStatements.S_mo_513661

theorem OMA.solution : type_of% @OMA.S_mo_513661.main := by
  constructor
  · intro P A f _ hiff _ hb
    obtain ⟨b, hb⟩ := hb
    exact ⟨f b, fun hf => hb ((hiff b).mpr hf)⟩
  · intro P ha hb
    exact ⟨P, id, Computable.id, fun x => Iff.rfl, ha, hb⟩

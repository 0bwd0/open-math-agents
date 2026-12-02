import OMAStatements.S_mo_357918
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357918.main := by
  intro n H hH
  constructor
  · intro h0
    have T1 : ∀ v w : Fin n → ℝ, (v, w) ∈ H → (w, 0) ∈ H := by
      intro v w h
      have h1 := h0 1 0 (-1) 1 (by norm_num) v w h
      have h2 := sub_mem h1 h
      convert h2 using 1
      ext <;> simp
    have T2 : ∀ v w : Fin n → ℝ, (v, w) ∈ H → (-w, v) ∈ H := by
      intro v w h
      have := h0 0 (-1) 1 0 (by norm_num) v w h
      convert this using 1
      ext <;> simp
    let K : AddSubgroup (Fin n → ℝ) :=
      { carrier := {v | (v, 0) ∈ H}
        add_mem' := by
          intro a b ha hb
          have := add_mem (show (a, (0 : Fin n → ℝ)) ∈ H from ha) (show (b, (0 : Fin n → ℝ)) ∈ H from hb)
          simpa using this
        zero_mem' := by exact H.zero_mem
        neg_mem' := by
          intro a ha
          have := neg_mem (show (a, (0 : Fin n → ℝ)) ∈ H from ha)
          simpa using this }
    refine ⟨K, ?_, ?_⟩
    · have : (K : Set (Fin n → ℝ)) = (fun v => (v, (0 : Fin n → ℝ))) ⁻¹' (H : Set _) := rfl
      rw [this]
      exact hH.preimage (by fun_prop)
    · ext ⟨v, w⟩
      simp only [AddSubgroup.mem_prod]
      constructor
      · intro h
        exact ⟨T1 _ _ (T2 _ _ h), T1 _ _ h⟩
      · rintro ⟨hv, hw⟩
        have hw' : ((0 : Fin n → ℝ), w) ∈ H := by
          have := T2 _ _ hw
          simpa using this
        have := add_mem (show (v, (0 : Fin n → ℝ)) ∈ H from hv) hw'
        simpa using this
  · rintro ⟨K, -, rfl⟩ a b c d _ v w h
    rw [AddSubgroup.mem_prod] at h ⊢
    exact ⟨sub_mem (zsmul_mem h.1 d) (zsmul_mem h.2 c), sub_mem (zsmul_mem h.2 a) (zsmul_mem h.1 b)⟩

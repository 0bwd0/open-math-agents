import OMAStatements.S_mo_67649

namespace OMA.S_mo_67649

theorem disproof_aux : ¬ (∀ (V : Set ℝ) (r : ℝ), IsVitali V →
    IsVitali (V ∪ (fun x : ℝ => x + r) '' V)) := by
  intro hmain
  let i : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  have hi : Function.Injective i := Rat.cast_injective
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.range i)
  let φ : ℝ →ₗ[ℚ] ℚ := LinearMap.linearProjOfIsCompl q i hi hq
  have hφ_rat : ∀ a : ℚ, φ (a : ℝ) = a := fun a =>
    LinearMap.linearProjOfIsCompl_apply_left q i hi hq a
  have hφ_one : φ 1 = 1 := by simpa using hφ_rat 1
  let V : Set ℝ := {x : ℝ | φ x = 0}
  let Γ₀ : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range
  have hV : IsVitali V := by
    refine ⟨Γ₀, ?_, ?_, ?_⟩
    · exact Set.countable_range (Rat.cast : ℚ → ℝ)
    · have hdense : Dense (Set.range (Rat.cast : ℚ → ℝ)) := Rat.denseRange_cast
      simpa [Γ₀] using hdense
    · intro x
      refine ⟨x - ((φ x : ℚ) : ℝ), ⟨?_, ?_⟩, ?_⟩
      · change φ (x - ((φ x : ℚ) : ℝ)) = 0
        rw [map_sub, hφ_rat, sub_self]
      · refine ⟨φ x, ?_⟩
        change ((φ x : ℚ) : ℝ) = x - (x - ((φ x : ℚ) : ℝ))
        ring
      · rintro v ⟨hvV, a, ha⟩
        change φ v = 0 at hvV
        change ((a : ℚ) : ℝ) = x - v at ha
        have hφa : a = φ x := by
          calc a = φ (a : ℝ) := (hφ_rat a).symm
            _ = φ (x - v) := by rw [ha]
            _ = φ x - φ v := map_sub φ x v
            _ = φ x := by rw [hvV, sub_zero]
        rw [← hφa]
        linarith
  have hW : IsVitali (V ∪ (fun x : ℝ => x + 1) '' V) := hmain V 1 hV
  rcases hW with ⟨Γ, _, _, huniq⟩
  let W : Set ℝ := V ∪ (fun x : ℝ => x + 1) '' V
  have hW_vals : ∀ w ∈ W, φ w = 0 ∨ φ w = 1 := by
    intro w hw
    rcases hw with hwV | ⟨v, hvV, rfl⟩
    · exact Or.inl hwV
    · right
      change φ (v + 1) = 1
      rw [map_add, hvV, hφ_one, zero_add]
  obtain ⟨w0, ⟨hw0W, hw0Γ⟩, _⟩ := huniq ((1 / 2 : ℚ) : ℝ)
  let g0 : ℝ := ((1 / 2 : ℚ) : ℝ) - w0
  have hg0_val : φ g0 = 1 / 2 ∨ φ g0 = -1 / 2 := by
    dsimp [g0]
    rw [map_sub, hφ_rat]
    rcases hW_vals w0 hw0W with hw0 | hw0 <;> [left; right] <;> linarith
  have h2g0Γ : g0 + g0 ∈ Γ := Γ.add_mem hw0Γ hw0Γ
  have h2g0_val : φ (g0 + g0) = 1 ∨ φ (g0 + g0) = -1 := by
    rw [map_add]
    rcases hg0_val with h | h <;> [left; right] <;> linarith
  obtain ⟨g, hgΓ, hg_val⟩ : ∃ g ∈ Γ, φ g = 1 := by
    rcases h2g0_val with h | h
    · exact ⟨g0 + g0, h2g0Γ, h⟩
    · refine ⟨-(g0 + g0), Γ.neg_mem h2g0Γ, ?_⟩
      rw [map_neg, h]
      norm_num
  have h0_mem : (0 : ℝ) ∈ W ∧ g - 0 ∈ Γ := by
    refine ⟨Or.inl ?_, ?_⟩
    · change φ 0 = 0
      exact map_zero φ
    · simpa using hgΓ
  have hg_mem : g ∈ W ∧ g - g ∈ Γ := by
    refine ⟨Or.inr ⟨g - 1, ?_, by ring⟩, ?_⟩
    · change φ (g - 1) = 0
      rw [map_sub, hg_val, hφ_one, sub_self]
    · simp
  obtain ⟨u, _, hu_uniq⟩ := huniq g
  have h0eq : (0 : ℝ) = u := hu_uniq 0 h0_mem
  have hgeq : g = u := hu_uniq g hg_mem
  have h0g : (0 : ℝ) = g := h0eq.trans hgeq.symm
  have hcontra : (0 : ℚ) = 1 := by
    calc (0 : ℚ) = φ 0 := (map_zero φ).symm
      _ = φ g := by rw [← h0g]
      _ = 1 := hg_val
  norm_num at hcontra

end OMA.S_mo_67649

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67649.main) :=
  OMA.S_mo_67649.disproof_aux

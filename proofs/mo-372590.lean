import OMAStatements.S_mo_372590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372590.main := by
  intro R _ _ I hI _
  constructor
  · rintro ⟨B, -, hB⟩
    exact ⟨LinearEquiv.ofBijective B hB⟩
  · rintro ⟨e⟩
    refine ⟨e.toLinearMap, ?_, e.bijective⟩
    intro x y
    by_cases hx : (x : R) = 0
    · have h : x = 0 := Subtype.ext hx
      simp [h]
    · have hxy : (x : R) • y = (y : R) • x := by
        apply Subtype.ext
        exact mul_comm _ _
      have h₁ := congrArg (fun z : I => e x z) hxy
      have h₂ := congrArg (fun z : I => e z x) hxy
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h₁ h₂
      exact mul_left_cancel₀ hx (h₁.trans h₂.symm)

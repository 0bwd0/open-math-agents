import OMAStatements.S_mo_489980
import Mathlib

/-!
Write `L = log (log t') / log t'`. Then `α * β * r = β * (c₁ + d) * L`, and
`|Re s' - Re s₀| ≤ ‖s' - s₀‖ ≤ β * (c₁ + d) * L` with `Re s₀ = 1 + d * L`. The two bounds are
`Re s₀ ∓ β * (c₁ + d) * L` rearranged.
-/

theorem OMA.solution : type_of% @OMA.S_mo_489980.main := by
  intro t' c₁ d α β r s₀ s' _ _ _ hα _ _ _ _ hr hre _ hn
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (Real.log t') / Real.log t' := ⟨_, rfl⟩
  rw [← hL] at hr hre ⊢
  have hα0 : α ≠ 0 := hα.ne'
  have h4 : α * ((c₁ + d) / α) = c₁ + d := by field_simp
  have h2 : α * β * r = β * (c₁ + d) * L := by
    rw [hr]
    calc α * β * ((c₁ + d) / α * L) = β * (α * ((c₁ + d) / α)) * L := by ring
      _ = β * (c₁ + d) * L := by rw [h4]
  have h1 : |(s' - s₀).re| ≤ ‖s' - s₀‖ := Complex.abs_re_le_norm _
  rw [Complex.sub_re, hre] at h1
  have h3 := abs_le.mp (h1.trans (hn.trans_eq h2))
  constructor <;> nlinarith [h3.1, h3.2]

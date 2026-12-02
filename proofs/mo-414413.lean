import OMAStatements.S_mo_414413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_414413.main := by
  intro G _ H
  constructor
  · intro h2 g hg x
    by_cases hx : x ∈ H
    · exact Or.inl hx
    right
    have hab : ((1 : G) : G ⧸ H) ≠ (g : G ⧸ H) := by
      rw [Ne, QuotientGroup.eq]; simpa using hg
    have hcd : ((1 : G) : G ⧸ H) ≠ (x : G ⧸ H) := by
      rw [Ne, QuotientGroup.eq]; simpa using hx
    obtain ⟨k, hk1, hk2⟩ := h2 _ _ _ _ hab hcd
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at hk1 hk2
    simp only [smul_eq_mul] at hk1 hk2
    refine ⟨k, by simpa using hk1, _, hk2, ?_⟩
    group
  · intro hD
    have key : ∀ y z : G, y ∉ H → z ∉ H → ∃ h ∈ H, h • (y : G ⧸ H) = (z : G ⧸ H) := by
      intro y z hy hz
      rcases hD y hy z with h | ⟨h₁, hh₁, h₂, hh₂, rfl⟩
      · exact absurd h hz
      refine ⟨h₁, hh₁, ?_⟩
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      simpa [mul_assoc] using hh₂
    intro a b c d hab hcd
    induction a using QuotientGroup.induction_on with | H α => ?_
    induction b using QuotientGroup.induction_on with | H β => ?_
    induction c using QuotientGroup.induction_on with | H γ => ?_
    induction d using QuotientGroup.induction_on with | H δ => ?_
    have hb : α⁻¹ * β ∉ H := by
      intro h; exact hab (QuotientGroup.eq.mpr h)
    have hd : γ⁻¹ * δ ∉ H := by
      intro h; exact hcd (QuotientGroup.eq.mpr h)
    obtain ⟨h, hH, he⟩ := key _ _ hb hd
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at he
    refine ⟨γ * h * α⁻¹, ?_, ?_⟩
    · rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      simpa [mul_assoc] using hH
    · rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      simpa [mul_assoc] using he

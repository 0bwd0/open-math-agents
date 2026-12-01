import OMAStatements.S_mo_240468
import Mathlib
open OMA.S_mo_240468

private abbrev C := Multiplicative (ZMod 3)
private abbrev g (n : ZMod 3) : C := Multiplicative.ofAdd n
private def invAut : C ≃* C := MulEquiv.inv C
private lemma casesC (x : C) : x = 1 ∨ x = g 1 ∨ x = g 2 := (by decide : ∀ x : C, x = 1 ∨ x = g 1 ∨ x = g 2) x

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_240468.main := by
  refine ⟨C, inferInstance, inferInstance, invAut, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have h := hu (g 1)
    rw [mul_comm u, mul_assoc, mul_inv_cancel, mul_one] at h
    exact (by decide : invAut (g 1) ≠ g 1) h
  · intro f hf
    obtain ⟨hn, hc⟩ := hf
    have n1 (x y) := (hn x y).1
    have n2 (x y) := (hn x y).2.1
    have n3 (x y) := (hn x y).2.2
    have m11 : g 1 * g 1 = g 2 := rfl
    have m12 : g 1 * g 2 = 1 := rfl
    have m21 : g 2 * g 1 = 1 := rfl
    have m22 : g 2 * g 2 = g 1 := rfl
    have s1 : invAut (g 1) = g 2 := rfl
    have s2 : invAut (g 2) = g 1 := rfl
    have h₁ := hc (g 1) (g 1) (g 1) (g 1)
    have h₂ := hc (g 1) (g 1) (g 1) (g 2)
    have h₃ := hc (g 1) (g 1) (g 2) (g 1)
    have h₄ := hc (g 1) (g 1) (g 2) (g 2)
    have h₅ := hc (g 1) (g 2) (g 1) (g 1)
    have h₆ := hc (g 1) (g 2) (g 1) (g 2)
    have h₇ := hc (g 1) (g 2) (g 2) (g 1)
    have h₈ := hc (g 1) (g 2) (g 2) (g 2)
    have h₉ := hc (g 2) (g 1) (g 1) (g 1)
    have h₁₀ := hc (g 2) (g 1) (g 1) (g 2)
    have h₁₁ := hc (g 2) (g 1) (g 2) (g 1)
    have h₁₂ := hc (g 2) (g 1) (g 2) (g 2)
    have h₁₃ := hc (g 2) (g 2) (g 1) (g 1)
    have h₁₄ := hc (g 2) (g 2) (g 1) (g 2)
    have h₁₅ := hc (g 2) (g 2) (g 2) (g 1)
    have h₁₆ := hc (g 2) (g 2) (g 2) (g 2)
    simp only [m11,m12,m21,m22,n1,n2,n3,sub_zero,zero_add,add_zero] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆
    clear hc hn
    let B (x y : C) : T := if x = g 2 ∧ y = g 1 then f (g 1) (g 1) (g 1) - f (g 2) (g 2) (g 2) else if x = g 2 ∧ y = g 2 then f (g 1) (g 1) (g 2) - f (g 2) (g 2) (g 1) else 0
    refine ⟨B, ?_⟩
    intro x y z
    rcases casesC x with rfl|rfl|rfl <;> rcases casesC y with rfl|rfl|rfl <;> rcases casesC z with rfl|rfl|rfl <;> simp +decide [m11,m12,m21,m22,s1,s2,n1,n2,n3,B] <;> grind

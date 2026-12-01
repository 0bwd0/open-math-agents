import OMAStatements.S_mo_425670
import Mathlib

open OMA.S_mo_425670

theorem OMA.solution : type_of% @OMA.S_mo_425670.main := by
  intro p q A B h
  have eqn (x : Vec p) (t : ℝ) : A ((B (x,t)).1,x) = (t,(B (x,t)).2) := by
    have hm : ((B (x,t)).1,x,t,(B (x,t)).2) ∈ newPlane B := by
      change B (x,t) = _
      simp
    rw [← h] at hm
    exact hm
  have decomp (s : ℝ) (x : Vec p) : (A (s,x)).1 = s * (A (1,0)).1 + (A (0,x)).1 := by
    have hd : (s,x) = s • ((1,0) : ℝ × Vec p) + (0,x) := by ext <;> simp
    rw [hd, map_add, map_smul]
    rfl
  have he (x : Vec p) (t : ℝ) : (B (x,t)).1 * (A (1,0)).1 + (A (0,x)).1 = t := by
    rw [← decomp, eqn]
  have hn : (A (1,0)).1 ≠ 0 := by
    intro hz
    have hh := he 0 1
    simp [hz] at hh
    change (A 0).1 = 1 at hh
    simp at hh
  refine ⟨hn, ?_⟩
  intro x t
  dsimp only
  have hs : (B (x,t)).1 = (t - (A (0,x)).1) / (A (1,0)).1 := by
    apply (eq_div_iff hn).2
    linarith [he x t]
  rw [← hs, eqn]

import OMAStatements.S_mo_158596
import Mathlib
open OMA.S_mo_158596

theorem OMA.solution : type_of% @OMA.S_mo_158596.main := by
  intro G _ J
  refine ⟨Representation.trivial ℂ G ℂ, fun S _ => eq_bot_or_eq_top S, ?_⟩
  intro ψ ω _ hn h ⟨e, he⟩
  have hf : e 1 ≠ 0 := by simp
  obtain ⟨x,hx⟩ : ∃ x : ℝ, e 1 x ≠ 0 := by
    by_contra! hh
    apply hf
    ext x
    exact hh x
  apply hn
  ext t
  have ht := h 0 t (e 1) x
  have he' := he (J.coord.symm ((J.coord 1).1,0,t)) 1
  change e 1 = _ at he'
  rw [← he'] at ht
  simp only [Pi.zero_apply, zero_div, add_zero, zero_mul] at ht
  change ψ t = 1
  exact mul_right_cancel₀ hx (by simpa using ht.symm : ψ t * e 1 x = 1 * e 1 x)

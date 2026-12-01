import OMAStatements.S_mo_472517
import Mathlib
open OMA.S_mo_472517
namespace Counter
private def g : Fin 3 → Fin 3 → ℤ := ![![2,-1,0],![-1,2,-1],![0,-1,2]]
private def s : Finset (V 3) := {![1,0,0],![0,1,0],![0,0,1],![1,1,0],![0,1,1],![1,1,1],![-1,0,0],![0,-1,0],![0,0,-1],![-1,-1,0],![0,-1,-1],![-1,-1,-1]}
private theorem pos (x : V 3) (hx : x ≠ 0) : 0 < dot g x x := by
  simp [dot, Fin.sum_univ_succ,g]
  by_contra! h
  have a : x 0 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2), sq_nonneg (x 0)]
  have b : x 1 = 0 := by nlinarith [sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
  have c : x 2 = 0 := by nlinarith [sq_nonneg (x 2)]
  apply hx; funext i; fin_cases i <;> assumption
private theorem refl' : ∀ x ∈ s, ∀ y ∈ s, ∃ t : ℤ, t * dot g x x = 2 * dot g x y ∧ (y - t • x) ∈ s := by
  have H : ∀ x ∈ s, ∀ y ∈ s, dot g x y * dot g x x = 2 * dot g x y ∧ (y - dot g x y • x) ∈ s := by decide
  exact fun x hx y hy => ⟨_, H x hx y hy⟩
private theorem red : ∀ x ∈ s, ∀ t : ℤ, t • x ∈ s → t = 1 ∨ t = -1 := by
  intro x hx t h
  have key : ∀ a ∈ s, ∃ i : Fin 3, a i = 1 ∨ a i = -1 := by decide
  have bound : ∀ a ∈ s, ∀ i, a i = 0 ∨ a i = 1 ∨ a i = -1 := by decide
  obtain ⟨i,hi⟩ := key x hx
  specialize bound _ h i
  have hn : t ≠ 0 := by
    rintro rfl
    exact (by decide : (0 : V 3) ∉ s) (by simpa using h)
  simp only [Pi.smul_apply,smul_eq_mul] at bound
  rcases hi with hi|hi <;> simp [hi] at bound <;> omega
end Counter
set_option maxRecDepth 10000 in
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472517.main) := by
  intro H
  have bad := H 3 Counter.g Counter.s (by decide) Counter.pos (by decide) (by decide) (by decide) Counter.refl' Counter.red (by decide) ![1,1,1] (by decide) (by decide) 1 1 (by decide) (by decide)
  exact (by decide : ¬ count Counter.s 1 1 = count Counter.s 1 ((ht ![1,1,1] + 1) - 1 - 1)) bad

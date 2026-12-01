import OMAStatements.S_mo_365064
import Mathlib

namespace BranchExample
private def E (x y : Fin 5) (z : Fin 9) : Prop :=
  (x = 0 ∧ y.val = z.val+1) ∨ (y = 0 ∧ x.val = z.val+1) ∨ (x ≠ 0 ∧ x = y)
private def q (x y : Fin 5) (z : Fin 9) : ℚ :=
  if x = 0 ∧ y.val = z.val+1 then 1/4 else
  if y = 0 ∧ x.val = z.val+1 then 1/4 else
  if x ≠ 0 ∧ x = y then (if z.val < 4 then 1/72 else 5/36) else 0

private theorem rows : ∀ x, ∑ y, ∑ z, q x y z = 1 := by decide +kernel
private theorem cols : ∀ y, ∑ x, ∑ z, q x y z = 1 := by decide +kernel
private theorem colors : ∀ z, ∑ x, ∑ y, q x y z = 5/9 := by decide +kernel

end BranchExample
open BranchExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365064.main) := by
  intro h
  obtain ⟨f,g,hf,hg,he⟩ := h 5 9 (by decide) (by decide) E (fun x y z => (q x y z : ℝ))
    (by intro x y z; exact_mod_cast (show 0 ≤ q x y z from (by unfold q; split_ifs <;> norm_num)))
    (by intro x y z hn; simp only [E, not_or] at hn; simp [q, hn.1, hn.2.1, hn.2.2])
    (by intro x; exact_mod_cast rows x) (by intro y; exact_mod_cast cols y)
    (by intro z; simp only [← Rat.cast_sum, colors]; norm_num)
  have e0 := he 0
  have a : (f 0).val = (g 0).val + 1 := by simpa [E] using e0
  have hn : f 0 ≠ 0 := by intro hh; rw [hh] at a; simp at a
  have b := he (f 0)
  rcases b with b | b | b
  · exact hn b.1
  · have eq : g (f 0) = g 0 := Fin.ext (by omega)
    exact hn (hg eq)
  · exact hn (hf b.2.symm)

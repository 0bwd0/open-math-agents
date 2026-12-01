import OMAStatements.S_mo_60418
import Mathlib

open OMA.S_mo_60418

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_60418.main) := by
  intro h
  let p : Bool → ℝ := fun b => if b then 3/4 else 1/4
  have hp : ∀ b, 0 ≤ p b := by intro b; cases b <;> norm_num [p]
  have hs : (∑ b, p b) = 1 := by norm_num [Fintype.sum_bool, p]
  have H := h Bool p hp hs 1 (by decide) (1/2)
  have sum1 (f : (Fin 1 → Bool) → ℝ) : (∑ x, f x) = f (fun _ => true) + f (fun _ => false) := by
    let e : (Fin 1 → Bool) ≃ Bool := { toFun := fun x => x 0, invFun := fun b _ => b, left_inv := by intro x; funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e.symm f, Fintype.sum_bool]
    rfl
  norm_num [tail, sum1, missing, Fintype.sum_bool, p, Fin.prod_univ_one] at H

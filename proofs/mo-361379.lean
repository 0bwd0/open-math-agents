import OMAStatements.S_mo_361379
import Mathlib

open OMA.S_mo_361379

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361379.main) := by
  classical
  intro h
  obtain ⟨K, hK, bound⟩ := h 2 (by decide)
  obtain ⟨q, hq⟩ := exists_nat_gt (max K 1)
  have h1 : (1 : ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq
  have hlt : K < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq
  let r : Fin 2 → ℤ := ![(q : ℤ), 1]
  let v : Fin 2 → ℝ := fun _ => 2
  have hr : ∀ i, (1 : ℝ) ≤ r i := by
    intro i
    fin_cases i <;> simp [r]
    exact_mod_cast h1.le
  have hA : ∀ i j : Fin 2, |(((1 : Matrix (Fin 2) (Fin 2) ℤ) i j) : ℝ)| ≤ 1 := by
    intro i j
    by_cases e : i = j <;> simp [Matrix.one_apply, e]
  have hv : (↑({v} : Finset _) : Set _) ⊆ points (fun _ => 1) r 1 (fun _ => -2) := by
    intro x hx
    have e : x = v := Finset.mem_singleton.mp hx
    subst x
    constructor
    · intro i
      norm_num [v]
    · intro i
      refine ⟨0, ?_⟩
      simp [Matrix.one_apply, v, ite_mul]
  have hb := bound 1 1 (fun _ => 1) r 1 (fun _ => -2) (by norm_num) (fun _ => le_rfl) hr (by simp) hA {v} hv
  simp [Fin.prod_univ_two, r] at hb
  have hp : (0 : ℝ) < q := by linarith
  have he := mul_le_mul_of_nonneg_right hb hp.le
  field_simp [ne_of_gt hp] at he
  linarith

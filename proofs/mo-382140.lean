import OMAStatements.S_mo_382140
import Mathlib

open OMA.S_mo_382140

private lemma sumTwo (f : Fin (1+1) → ℝ) : (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382140.main) := by
  intro h
  let y : Fin 2 → ℝ := ![0,2]
  let s : ℕ → ℝ := fun k => if k = 0 then 0 else if k = 1 then 1/2 else 2
  let t : ℕ → ℝ := fun k => k
  have hp : ∀ x, energy y (inc s) 1 ≤ energy y x 1 := by
    intro x
    simp only [energy, sumTwo, Fin.sum_univ_one]
    norm_num [inc, s, y]
    nlinarith [le_abs_self (x 1 - x 0), sq_nonneg (x 0 - 1/2), sq_nonneg (x 1 - 3/2)]
  have hm := ((h 1 y 1 (by norm_num) s (by simp [s])).mp hp).2
  have hf : tube y 1 t := by
    refine ⟨by simp [t], by simp only [sumTwo]; norm_num [t,y], ?_⟩
    intro k hk
    simp only [sumTwo]
    interval_cases k <;> norm_num [t,y]
  have bad := hm t hf
  simp only [length, sumTwo] at bad
  norm_num [inc, t, s] at bad
  have h1 : (11/5 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : (18/5 : ℝ) < Real.sqrt 13 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h3 : Real.sqrt 2 < (10/7 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

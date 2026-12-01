import OMAStatements.S_mo_82118
import Mathlib

open MeasureTheory OMA.S_mo_82118

theorem OMA.solution : type_of% @OMA.S_mo_82118.main := by
  intro n p hp r γ a b hn hr hγ
  have aux (f : ℕ → ℝ) :
      ∫ m : Fin (n + 1), f m ∂(PMF.binomial p hp n).toMeasure =
        (1 - (p : ℝ)) ^ n * f 0 +
          ∑ i : Fin n, weight p n (i.val+1) * f (i.val+1) := by
    rw [PMF.integral_eq_sum]
    have hw (m : Fin (n + 1)) : ((PMF.binomial p hp n) m).toReal = weight p n m := by
      rw [PMF.binomial_apply]
      simp [weight, ENNReal.toReal_sub_of_le (show (p : ENNReal) ≤ 1 by exact_mod_cast hp) (by simp)]
    simp only [hw, smul_eq_mul]
    rw [Fin.sum_univ_succ]
    simp [weight]
  constructor
  · simpa [firstExtension, firstPositive, q, weight] using aux (firstExtension a r γ)
  · simpa [secondExtension, secondPositive, q, weight] using aux (secondExtension b r γ)

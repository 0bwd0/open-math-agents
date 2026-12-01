import OMAStatements.S_mo_84604
import Mathlib

open scoped BigOperators
open OMA.S_mo_84604

theorem OMA.solution : type_of% @OMA.S_mo_84604.main := by
  intro X _ _ pA pB qA qB hpA hpB hpSum hqA hqB hqASum hqBSum
  let a : X → ℝ := fun x => pA * qA x
  let b : X → ℝ := fun x => pB * qB x
  change (∑ x, harmonicTerm (a x) (b x)) ≤ 1 - (∑ x, max (a x) (b x)) ∧ _
  have ha (x) : 0 ≤ a x := mul_nonneg hpA (hqA x)
  have hb (x) : 0 ≤ b x := mul_nonneg hpB (hqB x)
  have hs : (∑ x, (a x + b x)) = 1 := by
    simp only [a, b, Finset.sum_add_distrib, ← Finset.mul_sum, hqASum, hqBSum, mul_one, hpSum]
  have hp (x) : harmonicTerm (a x) (b x) + max (a x) (b x) ≤ a x + b x := by
    unfold harmonicTerm
    split_ifs with hz
    · rcases le_total (a x) (b x) with h | h
      · rw [max_eq_right h]; linarith [ha x]
      · rw [max_eq_left h]; linarith [hb x]
    · have hh : 0 < a x + b x := lt_of_le_of_ne (add_nonneg (ha x) (hb x)) (Ne.symm hz)
      rcases le_total (a x) (b x) with h | h
      · rw [max_eq_right h, add_le_add_iff_right, div_le_iff₀ hh]; nlinarith [sq_nonneg (a x)]
      · rw [max_eq_left h]; have hh' : a x * b x / (a x + b x) ≤ b x := (div_le_iff₀ hh).2 (by nlinarith [sq_nonneg (b x)])
        linarith
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
    rw [Finset.sum_add_distrib, hs] at h
    linarith
  · change 1 - (∑ x, max (a x) (b x)) = 1 - ((∑ x, |a x - b x|) + 1) / 2
    have he (x) : max (a x) (b x) + max (a x) (b x) = |a x - b x| + (a x + b x) := by
      rcases le_total (a x) (b x) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    have he' := Finset.sum_congr (s₁ := (Finset.univ : Finset X)) rfl (fun x _ => he x)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs] at he'
    linarith

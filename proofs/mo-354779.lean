import OMAStatements.S_mo_354779
import Mathlib
open OMA.S_mo_354779

theorem OMA.solution : type_of% @OMA.S_mo_354779.main := by
  intro n hn c a b ha hb
  constructor
  · intro h p q hp hq
    apply le_trans (h (fun i => p i - q i))
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · have he : (p i - q i)^2 ≤ (p i)^2 := by nlinarith [mul_nonneg (hq i) hi, mul_nonneg (hq i) (hp i)]
      exact le_trans (mul_le_mul_of_nonneg_left he (ha i).le) (le_add_of_nonneg_right (mul_nonneg (hb i).le (sq_nonneg _)))
    · have hd : 0 ≤ q i - p i := by linarith
      have he : (p i - q i)^2 ≤ (q i)^2 := by nlinarith [mul_nonneg (hp i) hd, mul_nonneg (hp i) (hq i)]
      exact le_trans (mul_le_mul_of_nonneg_left he (hb i).le) (le_add_of_nonneg_left (mul_nonneg (ha i).le (sq_nonneg _)))
  · intro h x
    let p := fun i => max (x i) 0
    let q := fun i => max (-x i) 0
    have he : (fun i => p i - q i) = x := by
      funext i
      dsimp [p,q]
      grind
    have hh := h p q (fun i => le_max_right _ _) (fun i => le_max_right _ _)
    rw [he] at hh
    convert hh using 2
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ x i
    · simp [p,q,hi]
    · simp [p,q,hi,max_eq_right (le_of_not_ge hi),max_eq_left (neg_nonneg.mpr (le_of_not_ge hi))]

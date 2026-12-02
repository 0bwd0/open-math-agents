import OMAStatements.S_mo_447278
import Mathlib

namespace OMA.S_mo_447278.W250

theorem hb0 : bernoulli' 0 = 1 := bernoulli'_zero

theorem hb1 : bernoulli' 1 = 1/2 := bernoulli'_one

theorem hb2 : bernoulli' 2 = ((1 : ℚ) / 6) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb3 : bernoulli' 3 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb4 : bernoulli' 4 = ((-1 : ℚ) / 30) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb6 : bernoulli' 6 = ((1 : ℚ) / 42) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb8 : bernoulli' 8 = ((-1 : ℚ) / 30) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb9 : bernoulli' 9 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb10 : bernoulli' 10 = ((5 : ℚ) / 66) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb11 : bernoulli' 11 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb12 : bernoulli' 12 = ((-691 : ℚ) / 2730) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb13 : bernoulli' 13 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb14 : bernoulli' 14 = ((7 : ℚ) / 6) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb15 : bernoulli' 15 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb16 : bernoulli' 16 = ((-3617 : ℚ) / 510) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb17 : bernoulli' 17 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb18 : bernoulli' 18 = ((43867 : ℚ) / 798) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb19 : bernoulli' 19 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb20 : bernoulli' 20 = ((-174611 : ℚ) / 330) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb21 : bernoulli' 21 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb22 : bernoulli' 22 = ((854513 : ℚ) / 138) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb23 : bernoulli' 23 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb24 : bernoulli' 24 = ((-236364091 : ℚ) / 2730) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb25 : bernoulli' 25 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb26 : bernoulli' 26 = ((8553103 : ℚ) / 6) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24, hb25]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb27 : bernoulli' 27 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb28 : bernoulli' 28 = ((-23749461029 : ℚ) / 870) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem hb29 : bernoulli' 29 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem hb30 : bernoulli' 30 = ((8615841276005 : ℚ) / 14322) := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28, hb29]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

end OMA.S_mo_447278.W250

open OMA.S_mo_447278 OMA.S_mo_447278.W250 in
theorem OMA.solution : type_of% @OMA.S_mo_447278.main := by
  intro n hn
  interval_cases n
  · rw [hb0]
    have h1 : (∑ k ∈ Finset.range (0 + 1), (-1 : ℤ) ^ k * (T 0 k : ℤ) : ℤ) = 1 := by decide
    have h2 : ((Finset.range (0 + 1)).lcm fun k => k + 1 : ℕ) = 1 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb1]
    have h1 : (∑ k ∈ Finset.range (1 + 1), (-1 : ℤ) ^ k * (T 1 k : ℤ) : ℤ) = 1 := by decide
    have h2 : ((Finset.range (1 + 1)).lcm fun k => k + 1 : ℕ) = 2 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb2]
    have h1 : (∑ k ∈ Finset.range (2 + 1), (-1 : ℤ) ^ k * (T 2 k : ℤ) : ℤ) = 1 := by decide
    have h2 : ((Finset.range (2 + 1)).lcm fun k => k + 1 : ℕ) = 6 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb3]
    have h1 : (∑ k ∈ Finset.range (3 + 1), (-1 : ℤ) ^ k * (T 3 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (3 + 1)).lcm fun k => k + 1 : ℕ) = 12 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb4]
    have h1 : (∑ k ∈ Finset.range (4 + 1), (-1 : ℤ) ^ k * (T 4 k : ℤ) : ℤ) = -2 := by decide
    have h2 : ((Finset.range (4 + 1)).lcm fun k => k + 1 : ℕ) = 60 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb5]
    have h1 : (∑ k ∈ Finset.range (5 + 1), (-1 : ℤ) ^ k * (T 5 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (5 + 1)).lcm fun k => k + 1 : ℕ) = 60 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb6]
    have h1 : (∑ k ∈ Finset.range (6 + 1), (-1 : ℤ) ^ k * (T 6 k : ℤ) : ℤ) = 10 := by decide
    have h2 : ((Finset.range (6 + 1)).lcm fun k => k + 1 : ℕ) = 420 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb7]
    have h1 : (∑ k ∈ Finset.range (7 + 1), (-1 : ℤ) ^ k * (T 7 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (7 + 1)).lcm fun k => k + 1 : ℕ) = 840 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb8]
    have h1 : (∑ k ∈ Finset.range (8 + 1), (-1 : ℤ) ^ k * (T 8 k : ℤ) : ℤ) = -84 := by decide
    have h2 : ((Finset.range (8 + 1)).lcm fun k => k + 1 : ℕ) = 2520 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb9]
    have h1 : (∑ k ∈ Finset.range (9 + 1), (-1 : ℤ) ^ k * (T 9 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (9 + 1)).lcm fun k => k + 1 : ℕ) = 2520 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb10]
    have h1 : (∑ k ∈ Finset.range (10 + 1), (-1 : ℤ) ^ k * (T 10 k : ℤ) : ℤ) = 2100 := by decide
    have h2 : ((Finset.range (10 + 1)).lcm fun k => k + 1 : ℕ) = 27720 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb11]
    have h1 : (∑ k ∈ Finset.range (11 + 1), (-1 : ℤ) ^ k * (T 11 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (11 + 1)).lcm fun k => k + 1 : ℕ) = 27720 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb12]
    have h1 : (∑ k ∈ Finset.range (12 + 1), (-1 : ℤ) ^ k * (T 12 k : ℤ) : ℤ) = -91212 := by decide
    have h2 : ((Finset.range (12 + 1)).lcm fun k => k + 1 : ℕ) = 360360 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb13]
    have h1 : (∑ k ∈ Finset.range (13 + 1), (-1 : ℤ) ^ k * (T 13 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (13 + 1)).lcm fun k => k + 1 : ℕ) = 360360 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb14]
    have h1 : (∑ k ∈ Finset.range (14 + 1), (-1 : ℤ) ^ k * (T 14 k : ℤ) : ℤ) = 420420 := by decide
    have h2 : ((Finset.range (14 + 1)).lcm fun k => k + 1 : ℕ) = 360360 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb15]
    have h1 : (∑ k ∈ Finset.range (15 + 1), (-1 : ℤ) ^ k * (T 15 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (15 + 1)).lcm fun k => k + 1 : ℕ) = 720720 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb16]
    have h1 : (∑ k ∈ Finset.range (16 + 1), (-1 : ℤ) ^ k * (T 16 k : ℤ) : ℤ) = -86894808 := by decide
    have h2 : ((Finset.range (16 + 1)).lcm fun k => k + 1 : ℕ) = 12252240 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb17]
    have h1 : (∑ k ∈ Finset.range (17 + 1), (-1 : ℤ) ^ k * (T 17 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (17 + 1)).lcm fun k => k + 1 : ℕ) = 12252240 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb18]
    have h1 : (∑ k ∈ Finset.range (18 + 1), (-1 : ℤ) ^ k * (T 18 k : ℤ) : ℤ) = 12796881240 := by decide
    have h2 : ((Finset.range (18 + 1)).lcm fun k => k + 1 : ℕ) = 232792560 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb19]
    have h1 : (∑ k ∈ Finset.range (19 + 1), (-1 : ℤ) ^ k * (T 19 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (19 + 1)).lcm fun k => k + 1 : ℕ) = 232792560 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb20]
    have h1 : (∑ k ∈ Finset.range (20 + 1), (-1 : ℤ) ^ k * (T 20 k : ℤ) : ℤ) = -123176186952 := by decide
    have h2 : ((Finset.range (20 + 1)).lcm fun k => k + 1 : ℕ) = 232792560 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb21]
    have h1 : (∑ k ∈ Finset.range (21 + 1), (-1 : ℤ) ^ k * (T 21 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (21 + 1)).lcm fun k => k + 1 : ℕ) = 232792560 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb22]
    have h1 : (∑ k ∈ Finset.range (22 + 1), (-1 : ℤ) ^ k * (T 22 k : ℤ) : ℤ) = 33154044803880 := by decide
    have h2 : ((Finset.range (22 + 1)).lcm fun k => k + 1 : ℕ) = 5354228880 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb23]
    have h1 : (∑ k ∈ Finset.range (23 + 1), (-1 : ℤ) ^ k * (T 23 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (23 + 1)).lcm fun k => k + 1 : ℕ) = 5354228880 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb24]
    have h1 : (∑ k ∈ Finset.range (24 + 1), (-1 : ℤ) ^ k * (T 24 k : ℤ) : ℤ) = -2317852458291480 := by decide
    have h2 : ((Finset.range (24 + 1)).lcm fun k => k + 1 : ℕ) = 26771144400 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb25]
    have h1 : (∑ k ∈ Finset.range (25 + 1), (-1 : ℤ) ^ k * (T 25 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (25 + 1)).lcm fun k => k + 1 : ℕ) = 26771144400 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb26]
    have h1 : (∑ k ∈ Finset.range (26 + 1), (-1 : ℤ) ^ k * (T 26 k : ℤ) : ℤ) = 114488177740536600 := by decide
    have h2 : ((Finset.range (26 + 1)).lcm fun k => k + 1 : ℕ) = 80313433200 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb27]
    have h1 : (∑ k ∈ Finset.range (27 + 1), (-1 : ℤ) ^ k * (T 27 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (27 + 1)).lcm fun k => k + 1 : ℕ) = 80313433200 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb28]
    have h1 : (∑ k ∈ Finset.range (28 + 1), (-1 : ℤ) ^ k * (T 28 k : ℤ) : ℤ) = -63580025062953158760 := by decide
    have h2 : ((Finset.range (28 + 1)).lcm fun k => k + 1 : ℕ) = 2329089562800 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb29]
    have h1 : (∑ k ∈ Finset.range (29 + 1), (-1 : ℤ) ^ k * (T 29 k : ℤ) : ℤ) = 0 := by decide
    have h2 : ((Finset.range (29 + 1)).lcm fun k => k + 1 : ℕ) = 2329089562800 := by decide
    rw [h1, h2]
    norm_num
  · rw [hb30]
    have h1 : (∑ k ∈ Finset.range (30 + 1), (-1 : ℤ) ^ k * (T 30 k : ℤ) : ℤ) = 43435207772044760997000 := by decide
    have h2 : ((Finset.range (30 + 1)).lcm fun k => k + 1 : ℕ) = 72201776446800 := by decide
    rw [h1, h2]
    norm_num

import OMAStatements.S_mo_220367
import Mathlib
open OMA.S_mo_220367
private def base {n : ℕ} (p q : Fin n → Point) : ℝ :=
  ∑ i, (q i 0^2 + q i 1^2 + p i 0^2 + p i 1^2 + (q i 2 - p i 2)^2)
private theorem expandCost {n : ℕ} (p q : Fin n → Point) (c s t : ℝ) (h : c^2+s^2=1) :
    cost p q c s t = base p q - 2*c*dotXY p q - 2*s*crossXY p q - 2*t*height p q + n*t^2 := by
  unfold cost base dotXY crossXY height
  simp only [Finset.mul_sum]
  rw [show (n:ℝ)*t^2 = ∑ _i : Fin n, t^2 by simp]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination (p i 0^2+p i 1^2)*h

theorem OMA.solution : type_of% @OMA.S_mo_220367.main := by
  intro n hn p q
  let a := dotXY p q
  let b := crossXY p q
  let r := Real.sqrt (a^2+b^2)
  let c := if r=0 then 1 else a/r
  let s := if r=0 then 0 else b/r
  let t := height p q / n
  change c^2+s^2=1 ∧ _
  have hr : r^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have hopt : c^2+s^2=1 ∧ c*a+s*b=r := by
    by_cases h : r=0
    · have ha : a=0 := by nlinarith [sq_nonneg b, sq_nonneg a]
      have hb : b=0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      simp [c,s,h,ha,hb]
    · simp only [c,s,if_neg h]
      constructor <;> field_simp <;> nlinarith
  refine ⟨hopt.1, ?_⟩
  intro x y z hxy
  change cost p q c s t ≤ cost p q x y z
  rw [expandCost _ _ _ _ _ hopt.1, expandCost _ _ _ _ _ hxy]
  have hid : (x*a+y*b)^2 + (x*b-y*a)^2 = r^2 := by
    rw [hr]; linear_combination (a^2+b^2)*hxy
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hle : x*a+y*b ≤ r := by nlinarith [sq_nonneg (x*b-y*a)]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ht : t*(n:ℝ)=height p q := div_mul_cancel₀ _ (ne_of_gt hn')
  change base p q - 2*c*a - 2*s*b - 2*t*height p q + n*t^2 ≤ base p q - 2*x*a - 2*y*b - 2*z*height p q + n*z^2
  rw [← ht]
  nlinarith [hopt.2, mul_nonneg hn'.le (sq_nonneg (z-t))]

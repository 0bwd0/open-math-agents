import OMAStatements.S_mo_249566
import Mathlib
open OMA.S_mo_249566
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_249566.main := by
  intro n hn A u v hu hne hv hA
  let w := fun j => Real.sqrt (v j)
  have hw (j) : 0 < w j := Real.sqrt_pos.2 (hv j)
  have hw2 (j) : w j ^ 2 = v j := Real.sq_sqrt (hv j).le
  let L := fun x : V n => ∑ i, u i * w i * x i
  have hL {x} (hx : x ∈ D n) : 0 < L x := by
    obtain ⟨i, hi⟩ := hne
    exact sum_pos' (fun j _ => mul_nonneg (mul_nonneg (hu j) (hw j).le) (hx j).le) ⟨i, mem_univ _, mul_pos (mul_pos hi (hw i)) (hx i)⟩
  have fac (x : V n) (c : ℝ) (j) : (∑ i, A i j * (x i * w i * c)) = L x * (v j * c) := by
    unfold L
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [hA]; ring
  constructor
  · refine ⟨fun x j => x j * w j * L x, ?_⟩
    intro x hx j
    refine ⟨mul_pos (mul_pos (hx j) (hw j)) (hL hx), ?_⟩
    rw [fac, mul_pow, mul_pow, hw2]; ring
  intro f hf
  have form (x) (hx : x ∈ D n) : ∀ j, f x j = x j * w j * L x := by
    let s := ∑ i, u i * f x i
    have hs : 0 < s := by
      obtain ⟨i, hi⟩ := hne
      exact sum_pos' (fun j _ => mul_nonneg (hu j) (hf x hx j).1.le) ⟨i, mem_univ _, mul_pos hi (hf x hx i).1⟩
    let t := Real.sqrt s
    have ht : 0 < t := Real.sqrt_pos.2 hs
    have ht2 : t^2 = s := Real.sq_sqrt hs.le
    have eqn (j) : f x j = x j * w j * t := by
      have e := (hf x hx j).2
      have hsum : (∑ i, A i j * f x i) = v j * s := by
        unfold s; rw [mul_sum]; apply sum_congr rfl; intro i _; rw [hA]; ring
      rw [hsum] at e
      have eqsq : (x j * w j * t)^2 = (f x j)^2 := by rw [mul_pow, mul_pow, hw2, ht2, e]; ring
      nlinarith [mul_pos (mul_pos (hx j) (hw j)) ht, (hf x hx j).1]
    have es : s = L x * t := by
      unfold s L; rw [sum_mul]; apply sum_congr rfl; intro i _; rw [eqn]; ring
    have et : t = L x := by nlinarith
    intro j; rw [eqn, et]
  intro j
  have cv : Convex ℝ (D n) := by
    intro x hx y hy a b ha hb hab i
    change 0 < a * x i + b * y i
    rcases eq_or_lt_of_le ha with h|h
    · subst a; simp_all [D]
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)
  refine ⟨cv, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ D n := cv hx hy ha hb hab
  have lz : L z = a * L x + b * L y := by
    unfold L; rw [mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro i _; change _ * (a * x i + b * y i) = _; ring
  have p := strictConcaveOn_log_Ioi.concaveOn.2 (show x j ∈ Set.Ioi 0 from hx j) (show y j ∈ Set.Ioi 0 from hy j) ha hb hab
  have q := strictConcaveOn_log_Ioi.concaveOn.2 (show L x ∈ Set.Ioi 0 from hL hx) (show L y ∈ Set.Ioi 0 from hL hy) ha hb hab
  change a * Real.log (f x j) + b * Real.log (f y j) ≤ Real.log (f z j)
  rw [form x hx, form y hy, form z hz, Real.log_mul (mul_pos (hx j) (hw j)).ne' (hL hx).ne', Real.log_mul (mul_pos (hy j) (hw j)).ne' (hL hy).ne', Real.log_mul (mul_pos (hz j) (hw j)).ne' (hL hz).ne', Real.log_mul (hx j).ne' (hw j).ne', Real.log_mul (hy j).ne' (hw j).ne', Real.log_mul (hz j).ne' (hw j).ne', lz]
  change a * Real.log (x j) + b * Real.log (y j) ≤ Real.log (z j) at p
  change a * Real.log (L x) + b * Real.log (L y) ≤ Real.log (a * L x + b * L y) at q
  nlinarith [congrArg (fun r : ℝ => r * Real.log (w j)) hab]

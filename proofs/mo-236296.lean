import OMAStatements.S_mo_236296
import Mathlib
open OMA.S_mo_236296
private lemma nn (p u v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ 1-p) (n : ℕ) (x : ℝ) : 0 ≤ moment p u v n x := by
  induction n generalizing x with
  | zero => exact sq_nonneg _
  | succ n ih => unfold moment; exact add_nonneg (mul_nonneg hp (ih _)) (mul_nonneg hq (ih _))
private lemma far (p u v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ 1-p) (hu : 0 ≤ u) (hv : |v| ≤ 2) (R : ℝ) (hR : 0 ≤ R) (n : ℕ) (x : ℝ) (hx : R+2*n ≤ |x|) : R^2 ≤ moment p u v n x := by
  induction n generalizing x with
  | zero => simp only [Nat.cast_zero,mul_zero,add_zero] at hx; unfold moment; nlinarith [sq_abs x, mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ |x|+R by positivity)]
  | succ n ih =>
    have step (a : ℝ) (ha : -2 ≤ a) : R+2*n ≤ |if 0 ≤ x then x+a else x-a| := by
      push_cast at hx
      split_ifs with h
      · rw [abs_of_nonneg h] at hx; linarith [le_abs_self (x+a)]
      · rw [abs_of_neg (lt_of_not_ge h)] at hx; linarith [neg_le_abs (x-a)]
    have h1 := mul_le_mul_of_nonneg_left (ih _ (step u (by linarith))) hp
    have h2 := mul_le_mul_of_nonneg_left (ih _ (step v (by linarith [neg_le_abs v]))) hq
    unfold moment; nlinarith
private lemma lower (p u v R : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ 1-p) (hR : 0 ≤ R) (hv : |v| ≤ 2) (n : ℕ) (h : R+2*n ≤ u) (x : ℝ) : (n:ℝ)*p*(1-(n:ℝ)*p)*R^2 ≤ moment p u v n x := by
  induction n generalizing x with
  | zero => simp [moment,sq_nonneg]
  | succ n ih =>
    push_cast at h ⊢
    have hh : R+2*(n:ℝ) ≤ u := by linarith
    have hx : R+2*(n:ℝ) ≤ |if 0 ≤ x then x+u else x-u| := by
      split_ifs with hx
      · linarith [le_abs_self (x+u)]
      · linarith [neg_le_abs (x-u)]
    have h1 := mul_le_mul_of_nonneg_left (far p u v hp hq (by linarith [Nat.cast_nonneg (α := ℝ) n]) hv R hR n _ hx) hp
    have h2 := mul_le_mul_of_nonneg_left (ih hh (if 0 ≤ x then x+v else x-v)) hq
    unfold moment
    nlinarith [sq_nonneg (n*p*R),sq_nonneg (p*R),mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (p*R))]
theorem OMA.solution : type_of% @OMA.S_mo_236296.main := by
  intro C
  obtain ⟨n,hn⟩ := exists_nat_gt (max (100*C) 1)
  have hn1 : (1:ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hnC : 100*C < n := lt_of_le_of_lt (le_max_left _ _) hn
  let a : ℝ := 4*n
  have ha : 1 < a := by dsimp [a]; linarith
  let p : ℝ := 1/(1+a^2)
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by dsimp [p]; apply (div_lt_one (by positivity)).2; nlinarith
  refine ⟨p,a-1,-1-1/a,n,hp,hp1,?_,?_,?_⟩
  · dsimp [p]; field_simp; ring
  · dsimp [p]; field_simp; ring
  have hv : |-1-1/a| ≤ 2 := by rw [abs_le]; constructor <;> have := (div_le_one (by linarith : 0 < a)).2 ha.le <;> linarith [show 0 ≤ 1/a by positivity]
  have hb := lower p (a-1) (-1-1/a) n hp.le (by linarith) (by positivity) hv n (by dsimp [a]; linarith) 0
  apply lt_of_lt_of_le _ hb
  have hsmall : (n:ℝ)*p ≤ 1/2 := by dsimp [p,a]; rw [mul_one_div,div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ((n:ℝ)-1)]
  have hlarge : 1/17 ≤ p*(n:ℝ)^2 := by dsimp [p,a]; rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)]; nlinarith
  have hprod := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ 1-n*p by linarith) (show 0 ≤ p*(n:ℝ)^2 by positivity)
  nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (show 0 ≤ p*(n:ℝ)^2*(1-n*p)-1/34 by linarith)]

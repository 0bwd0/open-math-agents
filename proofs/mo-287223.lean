import OMAStatements.S_mo_287223
import Mathlib

open OMA.S_mo_287223

theorem OMA.solution : type_of% @OMA.S_mo_287223.main := by
  intro m n _ _ D r h dt hD hr hh ht hc u₀ hu k
  let a := D*dt/h^2
  let b := dt*r
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  change 4*a + b ≤ 1 at hc
  induction k with
  | zero => exact hu
  | succ k ih =>
    intro i j
    let u := simulate D r h dt u₀ k
    let s := u (i+1) j + u (i-1) j + u i (j+1) + u i (j-1)
    have h0 (p q) : 0 ≤ u p q := (ih p q).1
    have h1 (p q) : u p q ≤ 1 := (ih p q).2
    have hs0 : 0 ≤ s := by dsimp only [s]; linarith [h0 (i+1) j, h0 (i-1) j, h0 i (j+1), h0 i (j-1)]
    have hs1 : s ≤ 4 := by dsimp only [s]; linarith [h1 (i+1) j, h1 (i-1) j, h1 i (j+1), h1 i (j-1)]
    change u i j + a*(s-4*u i j) + b*u i j*(1-u i j) ∈ Set.Icc 0 1
    have hx := h0 i j
    have hy := h1 i j
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ 1-4*a by linarith) hx, mul_nonneg ha hs0,
        mul_nonneg (mul_nonneg hb hx) (sub_nonneg.mpr hy)]
    · have hz : 0 ≤ 1-4*a-b*u i j := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hy)]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hs1), mul_nonneg hz (sub_nonneg.mpr hy)]

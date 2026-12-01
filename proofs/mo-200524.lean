import OMAStatements.S_mo_200524
import Mathlib

open OMA.S_mo_200524

theorem OMA.solution : type_of% @OMA.S_mo_200524.main := by
  intro f _
  rw [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h x hx
    by_contra hn
    have ha : 0 < |f x| := abs_pos.mpr hn
    obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp (h (|f x| / 4) (by positivity))
    let p : ℝ := Nat.nth Nat.Prime j
    have hp : 0 < p := by dsimp [p]; exact_mod_cast (Nat.prime_nth_prime j).pos
    let y := x / p
    have hy : 0 < y := div_pos hx hp
    have hxy : p * y = x := by dsimp [y]; field_simp
    have h₁ := hj j le_rfl y hy
    have h₂ := hj (j+1) (Nat.le_succ j) y hy
    have h₃ := hj j le_rfl x hx
    change dist (f y) (iter f j y - iter f j (p * y)) < _ at h₂
    rw [hxy] at h₂
    rw [Real.dist_eq, abs_lt] at h₁ h₂ h₃
    rcases abs_cases (f x) with hpos | hneg <;> linarith
  · intro hz
    have hzero : ∀ j x, 0 < x → iter f j x = 0 := by
      intro j
      induction j with
      | zero =>
        intro x hx
        change (∑' n : ℕ, f (((n : ℝ) + 1) * x)) = 0
        have H (n : ℕ) : f (((n : ℝ) + 1) * x) = 0 := hz _ (by positivity)
        simp [H]
      | succ j ih =>
        intro x hx
        have hp : 0 < (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast (Nat.prime_nth_prime j).pos
        simp [iter, ih x hx, ih _ (mul_pos hp hx)]
    intro ε hε
    exact Filter.Eventually.of_forall (fun j x hx => by simp [hz x hx, hzero j x hx, hε])

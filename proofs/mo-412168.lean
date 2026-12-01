import OMAStatements.S_mo_412168
import Mathlib

open OMA.S_mo_412168

theorem OMA.solution : type_of% @OMA.S_mo_412168.main := by
  intro k q hq
  let d := fun n : ℕ => 3*n+k.val
  let f := fun x : ℝ => ∑' n : ℕ, x ^ d n / ((d n).factorial : ℝ)
  have inj : Function.Injective d := by intro a b h; dsimp [d] at h; omega
  have hs (x : ℝ) : Summable (fun n => x ^ d n / ((d n).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial x).comp_injective inj
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  let B : ℝ := ((d 1).factorial : ℝ) * (q : ℝ)
  have hfac : (1:ℝ) ≤ ((d 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d 1)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith
  have hc : ContinuousOn f (Set.Icc 0 B) := by
    apply continuousOn_tsum (u := fun n => B ^ d n / ((d n).factorial : ℝ)) _ (hs B)
    · intro n x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hx.1 _) (by positivity))]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 _) (by positivity)
    · intro n; fun_prop
  have h0 : f 0 ≤ 1 := by
    have hz (n : ℕ) (hn : n ≠ 0) : (0:ℝ) ^ d n / ((d n).factorial : ℝ) = 0 := by
      have hd : d n ≠ 0 := by dsimp [d]; omega
      simp [zero_pow hd]
    rw [show f 0 = 0 ^ d 0 / ((d 0).factorial : ℝ) from tsum_eq_single 0 hz]
    by_cases h : d 0 = 0 <;> simp [h, zero_pow]
  have hend : (q:ℝ) ≤ f B := by
    have hd : 1 ≤ d 1 := by dsimp [d]; omega
    have hp : B ≤ B ^ d 1 := by simpa using (pow_le_pow_right₀ hB hd)
    calc
      (q:ℝ) ≤ B ^ d 1 / ((d 1).factorial : ℝ) := by
        apply (le_div_iff₀ (by positivity)).2
        simpa [B, mul_comm] using hp
      _ ≤ f B := (hs B).le_tsum 1 (fun n _ => div_nonneg (pow_nonneg (by linarith : 0 ≤ B) _) (by positivity))
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by linarith : 0 ≤ B) hc (show (q:ℝ) ∈ Set.Icc (f 0) (f B) from ⟨h0.trans hq'.le, hend⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 (by intro h; subst x; linarith), ?_⟩
  simpa [f, t, d, Complex.ofReal_tsum] using congrArg Complex.ofReal he

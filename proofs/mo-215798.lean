import OMAStatements.S_mo_215798
import Mathlib

open OMA.S_mo_215798 Real

private lemma large_phase (t b : ℝ) : ∃ n : ℕ, b < t + n * (2 * π) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - t) / (2 * π))
  have hp : 0 < 2 * π := by positivity
  have h := (div_lt_iff₀ hp).mp hn
  exact ⟨n, by linarith⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215798.main) := by
  rintro ⟨L, inst, q, _, hq⟩
  let f : Omega₀ := ⟨fun x => exp (x * sin x), 0, (by fun_prop : Continuous (fun x : ℝ => exp (x * sin x))).continuousOn⟩
  let g : Omega₀ := ⟨fun _ => 1, 0, continuous_const.continuousOn⟩
  rcases le_total (q f) (q g) with h | h
  · obtain ⟨C, a, hb⟩ := (hq f g).mpr h
    obtain ⟨n, hn⟩ := large_phase (π / 2) (max a C)
    let x := π / 2 + (n : ℝ) * (2 * π)
    have hx : max a C < x := hn
    have hs : sin x = 1 := by simp [x, sin_add_nat_mul_two_pi, sin_pi_div_two]
    have hh := hb x ((le_max_left a C).trans hx.le)
    change |exp (x * sin x) / 1| ≤ C at hh
    rw [hs, mul_one, div_one, abs_of_pos (exp_pos _)] at hh
    linarith [add_one_le_exp x, (le_max_right a C).trans_lt hx]
  · obtain ⟨C, a, hb⟩ := (hq g f).mpr h
    obtain ⟨n, hn⟩ := large_phase (-(π / 2)) (max a C)
    let x := -(π / 2) + (n : ℝ) * (2 * π)
    have hx : max a C < x := hn
    have hs : sin x = -1 := by simp [x, sin_add_nat_mul_two_pi, sin_neg, sin_pi_div_two]
    have hh := hb x ((le_max_left a C).trans hx.le)
    change |1 / exp (x * sin x)| ≤ C at hh
    simp only [hs, mul_neg, mul_one, exp_neg, one_div, inv_inv, abs_of_pos (exp_pos _)] at hh
    linarith [add_one_le_exp x, (le_max_right a C).trans_lt hx]

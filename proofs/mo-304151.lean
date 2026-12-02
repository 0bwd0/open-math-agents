import OMAStatements.S_mo_304151
import Mathlib

theorem OMA.choose_two_real (r : ℝ) : Ring.choose r 2 = r * (r - 1) / 2 := by
  have h := Ring.choose_smul_choose r (n := 2) (k := 1) (by norm_num)
  simp only [Nat.choose_one_right, Ring.choose_one_right, Nat.cast_one,
    show 2 - 1 = 1 from rfl, nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304151.main) := by
  rintro ⟨⟨a, ha⟩, -⟩
  obtain ⟨N, hN⟩ := ha (1 / 16) (by norm_num)
  set n := max N 2 with hn
  have hn2 : (2 : ℝ) ≤ n := by
    have : 2 ≤ n := le_max_right _ _
    exact_mod_cast this
  have h1 := hN n (le_max_left _ _) 1 (by omega)
  have h2 := hN n (le_max_left _ _) 2 (by omega)
  simp only [OMA.S_mo_304151.bounds, OMA.S_mo_304151.firstSum, Finset.sum_range_succ,
    Finset.sum_range_zero, Ring.choose_zero_right, Ring.choose_one_right,
    OMA.choose_two_real, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h1 h2
  norm_num at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  rw [OMA.choose_two_real] at h2a
  have ha1 : a ≤ 9 / 16 := by linarith
  have ha2 : 7 / 16 ≤ a := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hn2) (sub_nonneg.mpr ha1), mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr ha2)]

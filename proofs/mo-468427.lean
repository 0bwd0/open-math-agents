import OMAStatements.S_mo_468427
import Mathlib

open LSeries in
theorem OMA.solution : type_of% @OMA.S_mo_468427.main := by
  intro s hs
  have hs1 : 1 < (s - 1).re := by simp; linarith
  have hs0 : 1 < s.re := by linarith
  set g : ℕ → ℂ := fun n => (n : ℂ) with hg
  have hterm : ∀ n, LSeries.term g s n = LSeries.term 1 (s - 1) n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne']
      rw [Complex.cpow_sub _ _ hn', Complex.cpow_one]
      simp only [hg, Pi.one_apply]
      have : (n : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; tauto
      field_simp
  have hgsum : LSeriesSummable g s := by
    have : LSeriesSummable 1 (s - 1) := LSeriesSummable_one_iff.mpr hs1
    unfold LSeriesSummable at *
    rwa [show term g s = term 1 (s - 1) from funext hterm]
  have hgL : LSeries g s = riemannZeta (s - 1) := by
    rw [← LSeries_one_eq_riemannZeta hs1]
    unfold LSeries
    simp [hterm]
  have hconv : (fun n => ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ)) = LSeries.convolution (1 : ℕ → ℂ) g := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.convolution_map_zero]
    · rw [LSeries.convolution_def, ArithmeticFunction.sigma_one_apply]
      simp only [Pi.one_apply, one_mul, hg]
      rw [Nat.sum_divisorsAntidiagonal' (fun _ y => (y : ℂ))]
      push_cast
      rfl
  have hL := LSeries_convolution' (LSeriesSummable_one_iff.mpr hs0) hgsum
  rw [← hconv, hgL, LSeries_one_eq_riemannZeta hs0] at hL
  rw [← hL]
  unfold LSeries
  congr 1
  funext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [LSeries.term_of_ne_zero hm.ne']

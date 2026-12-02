import OMAStatements.S_mo_429192

namespace OMA.X_mo_429192
open OMA.S_mo_429192

theorem term_split (s : ℂ) (n : ℕ) :
    1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s - 1)) + 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s + 1 - 1))
      = 1 / ((n : ℂ) + 1) ^ s := by
  have hx : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
  have hs : ((n : ℂ) + 1) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  rw [Complex.cpow_sub _ _ hx, Complex.cpow_one, add_sub_cancel_right]
  field_simp
  ring

theorem c_summable (s : ℂ) (hs : 1 < s.re) : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
  have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  simpa using h

theorem b_summable (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s + 1 - 1))) := by
  refine Summable.of_norm_bounded (c_summable s hs).norm fun n => ?_
  rw [add_sub_cancel_right]
  have e : 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ s) = (1 / ((n : ℂ) + 1) ^ s) * (1 / ((n : ℂ) + 2)) := by
    rw [one_div_mul_one_div, mul_comm]
  rw [e, norm_mul]
  have h2 : ‖1 / ((n : ℂ) + 2)‖ ≤ 1 := by
    have : ((n : ℂ) + 2) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this, norm_div, norm_one, Complex.norm_natCast, div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ n + 2 by omega)
  calc ‖1 / ((n : ℂ) + 1) ^ s‖ * ‖1 / ((n : ℂ) + 2)‖ ≤ ‖1 / ((n : ℂ) + 1) ^ s‖ * 1 :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := mul_one _

theorem part1 (s : ℂ) (hs : 1 < s.re) : riemannZeta s = F s + F (s + 1) := by
  have hb := b_summable s hs
  have hc := c_summable s hs
  have ha : Summable (fun n : ℕ => 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s - 1))) := by
    have := hc.sub hb
    refine this.congr fun n => ?_
    rw [← term_split s n]; ring
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, F, F, ← ha.tsum_add hb]
  exact tsum_congr fun n => (term_split s n).symm

theorem real_tele : HasSum (fun k : ℕ => (1 / (((k : ℝ) + 2) * ((k : ℝ) + 1)))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have hps : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) =
      1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  simp_rw [hps]
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  simpa using this

theorem F2 : F 2 = 1 := by
  have h := (Complex.hasSum_ofReal (f := fun k : ℕ => (1 / (((k : ℝ) + 2) * ((k : ℝ) + 1)))) (x := 1)).mpr real_tele
  rw [F]
  convert h.tsum_eq using 1
  · refine tsum_congr fun k => ?_
    norm_num
  · simp

end OMA.X_mo_429192

open OMA.S_mo_429192 OMA.X_mo_429192 in
theorem OMA.solution : type_of% @OMA.S_mo_429192.main := by
  refine ⟨part1, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rw [show ((2 : ℕ) : ℂ) = 2 by norm_num, F2]; simp
  | succ n hn ih =>
    have hre : 1 < ((n : ℂ)).re := by simp; exact_mod_cast (show 1 < n by omega)
    have key := part1 (n : ℂ) hre
    have e : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
    rw [e, show F ((n : ℂ) + 1) = riemannZeta n - F n by rw [key]; ring, ih]
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hs : ∀ k ∈ Finset.Ico 2 n, ((-1 : ℂ) ^ (n + 1 + k + 1)) = -((-1) ^ (n + k + 1)) := by
      intro k _; ring
    have hsum : ∑ k ∈ Finset.Ico 2 n, (-1 : ℂ) ^ (n + 1 + k + 1) * riemannZeta k =
        -∑ k ∈ Finset.Ico 2 n, (-1 : ℂ) ^ (n + k + 1) * riemannZeta k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun k hk => by rw [hs k hk]; ring)
    rw [hsum]
    have : ((-1 : ℂ) ^ (n + 1 + n + 1)) = 1 := by
      rw [show n + 1 + n + 1 = 2 * (n + 1) by ring, pow_mul]; norm_num
    rw [this]
    ring

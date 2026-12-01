import OMAStatements.S_mo_274992
import Mathlib

open MeasureTheory Set OMA.S_mo_274992
open scoped ZeroAtInfty

theorem OMA.solution : type_of% @OMA.S_mo_274992.main := by
  intro k K hK hsign q₀ a r hr hr1 hrow f g hf hg hf0
  have inj0 (v : ℝ →C₀ ℝ) (hv : Fixed K v) (hz : v q₀ = 0) : v = 0 := by
    let M := ‖v.toBCF‖
    have hM : 0 ≤ M := norm_nonneg _
    have hb (q : ℝ) : ‖v q‖ ≤ r * M := by
      let d := fun p : ℝ => K q p - a q * K q₀ p
      have hid : v q = ∫ p in Ioi (0 : ℝ), d p * v p := by
        simp only [d, sub_mul, mul_assoc, integral_sub (hv q).1 ((hv q₀).1.const_mul (a q)), integral_const_mul, ← (hv q).2, ← (hv q₀).2, hz, mul_zero, sub_zero]
      rw [hid]
      calc
        _ ≤ ∫ p in Ioi (0 : ℝ), M * |d p| := by
          apply norm_integral_le_of_norm_le ((hrow q).1.const_mul M)
          filter_upwards [] with p
          rw [norm_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (v.toBCF.norm_coe_le_norm p) (abs_nonneg _)
        _ = M * ∫ p in Ioi (0 : ℝ), |d p| := integral_const_mul _ _
        _ ≤ r * M := by rw [mul_comm r]; exact mul_le_mul_of_nonneg_left (hrow q).2 hM
    have hn : M ≤ r * M := (BoundedContinuousFunction.norm_le (mul_nonneg hr hM)).2 hb
    have hm0 : M = 0 := by nlinarith
    ext x
    have hh := v.toBCF.norm_coe_le_norm x
    change ‖v x‖ ≤ M at hh
    rw [hm0] at hh
    exact norm_le_zero_iff.mp hh
  have hfq : f q₀ ≠ 0 := fun h => hf0 (inj0 f hf h)
  let c := g q₀ / f q₀
  let v := g - c • f
  have hvx (x : ℝ) : v x = g x - c * f x := rfl
  have hv : Fixed K v := by
    intro q
    have he : (fun p => K q p * v p) = (fun p => K q p * g p - c * (K q p * f p)) := by
      funext p
      rw [hvx]; ring
    rw [he]
    refine ⟨(hg q).1.sub ((hf q).1.const_mul c), ?_⟩
    rw [integral_sub (hg q).1 ((hf q).1.const_mul c), integral_const_mul, ← (hg q).2, ← (hf q).2, hvx]
  have hz : v q₀ = 0 := by rw [hvx]; dsimp [c]; rw [div_mul_cancel₀ _ hfq, sub_self]
  exact ⟨c, sub_eq_zero.mp (inj0 v hv hz)⟩

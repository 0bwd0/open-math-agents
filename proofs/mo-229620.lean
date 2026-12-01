import OMAStatements.S_mo_229620
import Mathlib
open Filter MeasureTheory OMA.S_mo_229620
open scoped Topology
private lemma good (ω : ℝ) (hi : Irrational ω) (h : ¬ Liouville ω) : radius ω = 1 := by
  unfold Liouville at h
  push Not at h
  obtain ⟨k,hk⟩ := h
  unfold radius
  apply Tendsto.liminf_eq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => (n : ℝ) ^ (-(k : ℝ) / n)) (h := fun _ => (1 : ℝ)) _ tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with n hn
    let a := round ((n : ℝ)*ω)
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hn0 : (0:ℝ) < n := by linarith
    have H := hk a (n:ℤ) (by omega) ((irrational_iff_ne_rational ω).mp hi a n (by omega))
    push_cast at H
    have H' : 1 / (n:ℝ)^k ≤ |(n:ℝ)*ω - (a:ℝ)| := calc
      _ ≤ |ω - (a:ℝ)/n| := H
      _ ≤ (n:ℝ)*|ω - (a:ℝ)/n| := le_mul_of_one_le_left (abs_nonneg _) hn1
      _ = |(n:ℝ)*(ω - (a:ℝ)/n)| := by rw [abs_mul, abs_of_pos hn0]
      _ = _ := by field_simp
    calc
      _ = ((n:ℝ) ^ (-(k:ℝ))) ^ (1/(n:ℝ)) := by rw [← Real.rpow_mul hn0.le]; congr 1; ring
      _ ≤ _ := by
        apply Real.rpow_le_rpow (Real.rpow_nonneg hn0.le _) _ (by positivity)
        simpa only [Real.rpow_neg hn0.le, Real.rpow_natCast, one_div] using H'
  · filter_upwards with n
    simpa using Real.rpow_le_rpow (abs_nonneg _) ((abs_sub_round ((n : ℝ)*ω)).trans (by norm_num : (1:ℝ)/2 ≤ 1)) (show 0 ≤ 1/(n:ℝ) by positivity)
  · simpa [Function.comp_def] using (tendsto_rpow_div_mul_add (-(k : ℝ)) 1 0 one_ne_zero.symm).comp tendsto_natCast_atTop_atTop

theorem OMA.solution : type_of% @OMA.S_mo_229620.main := by
  refine ⟨good, ?_⟩
  have hai : ∀ᵐ x : ℝ, Irrational x := (Set.countable_range (Rat.cast : ℚ → ℝ)).ae_notMem volume
  filter_upwards [hai, ae_not_liouville] with x hx hn using ⟨hx, good x hx hn⟩

import OMAStatements.S_mo_263670
import Mathlib

namespace OMA.D263670

open Filter Topology Finset

theorem split {n : ℕ} (u : Fin (n + 1) → ℝ) (m h : ℝ) (hh : h ≠ 0) :
    h * Real.log (∑ j, Real.exp (u j / h)) =
      m + h * Real.log (∑ j, Real.exp ((u j - m) / h)) := by
  have hs : ∑ j, Real.exp (u j / h) = Real.exp (m / h) * ∑ j, Real.exp ((u j - m) / h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hpos : 0 < ∑ j, Real.exp ((u j - m) / h) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
  rw [hs, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  field_simp

theorem bounds {n : ℕ} (c : Fin (n + 1) → ℝ) (hc : ∀ j, c j ≤ 0) (j0 : Fin (n + 1))
    (h0 : c j0 = 0) : 1 ≤ ∑ j, Real.exp (c j) ∧ ∑ j, Real.exp (c j) ≤ n + 1 := by
  constructor
  · have := Finset.single_le_sum (f := fun j => Real.exp (c j))
      (fun j _ => (Real.exp_pos (c j)).le) (mem_univ j0)
    simp only [h0, Real.exp_zero] at this
    exact this
  · calc ∑ j, Real.exp (c j) ≤ ∑ _j : Fin (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => Real.exp_le_one_iff.mpr (hc j)
      _ = n + 1 := by simp

theorem lim {n : ℕ} (F S : ℝ → ℝ) (V : ℝ) (l : Filter ℝ) (hl : l ≤ 𝓝 0)
    (hF : ∀ᶠ h in l, F h = V + h * Real.log (S h))
    (hS : ∀ᶠ h in l, 1 ≤ S h ∧ S h ≤ n + 1) : Tendsto F l (𝓝 V) := by
  have hg : Tendsto (fun h => h * Real.log (S h)) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun h => |h| * Real.log (n + 1))
    · filter_upwards [hS] with h hh
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hh.1)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hh.2) (abs_nonneg h)
    · have : Tendsto (fun h : ℝ => |h| * Real.log (n + 1)) (𝓝 0) (𝓝 (|0| * Real.log (n + 1))) :=
        (continuous_abs.mul continuous_const).tendsto 0
      simp only [abs_zero, zero_mul] at this
      exact this.mono_left hl
  have := hg.const_add V
  rw [add_zero] at this
  exact this.congr' (hF.mono fun h hh => hh.symm)

end OMA.D263670

open OMA.D263670 Filter Topology Finset in
theorem OMA.solution : type_of% @OMA.S_mo_263670.main := by
  intro n u
  set M := univ.sup' univ_nonempty u with hM
  set m := univ.inf' univ_nonempty u with hm
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty u
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' univ_nonempty u
  have bpos : ∀ h : ℝ, 0 < h → 1 ≤ ∑ j, Real.exp ((u j - M) / h) ∧
      ∑ j, Real.exp ((u j - M) / h) ≤ n + 1 := by
    intro h hh
    refine bounds _ (fun j => ?_) i (by rw [← hi]; simp only [div_eq_zero_iff]; exact Or.inl (sub_self _))
    rw [div_le_iff₀ hh, zero_mul, sub_nonpos]
    exact Finset.le_sup' u (mem_univ j)
  have bneg : ∀ h : ℝ, h < 0 → 1 ≤ ∑ j, Real.exp ((u j - m) / h) ∧
      ∑ j, Real.exp ((u j - m) / h) ≤ n + 1 := by
    intro h hh
    refine bounds _ (fun j => ?_) k (by rw [← hk]; simp only [div_eq_zero_iff]; exact Or.inl (sub_self _))
    rw [div_le_iff_of_neg hh, zero_mul, sub_nonneg]
    exact Finset.inf'_le u (mem_univ j)
  refine ⟨fun h hh => split u M h hh.ne', fun h hh => split u m h hh.ne, ?_, ?_⟩
  · refine lim (n := n) _ (fun h => ∑ j, Real.exp ((u j - M) / h)) M _ nhdsWithin_le_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact split u M h (ne_of_gt hh)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact bpos h hh
  · refine lim (n := n) _ (fun h => ∑ j, Real.exp ((u j - m) / h)) m _ nhdsWithin_le_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact split u m h (ne_of_lt hh)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact bneg h hh

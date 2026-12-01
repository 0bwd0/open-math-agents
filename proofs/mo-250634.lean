import OMAStatements.S_mo_250634
import Mathlib

open MeasureTheory Filter Set
open scoped Topology

private theorem pickPt {P : ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), P t)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) : ∃ t ∈ Ioo 0 b, P t := by
  by_contra! hn
  have hz := ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mp h)
  have hsubbad : Ioo (0:ℝ) b ⊆ {a | ¬ (a ∈ Icc (0:ℝ) 1 → P a)} := by
    intro t ht himp
    exact (hn t ht) (himp ⟨ht.1.le, ht.2.le.trans hb'⟩)
  have hz' : volume (Ioo (0:ℝ) b) = 0 := measure_mono_null hsubbad hz
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hz'
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250634.main) := by
  intro H
  let s := Ico (0:ℝ) (1/2)
  let f : ℝ → ℝ := s.indicator 1
  have hs : MeasurableSet s := measurableSet_Ico
  have hf : MemLp f 2 (volume.restrict (Icc 0 1)) := (memLp_const (1:ℝ)).indicator hs
  obtain ⟨r, hr, h⟩ := H f hf
  obtain ⟨N, hsmall, hN⟩ := ((hr.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)).and (eventually_ge_atTop (1:ℕ))).exists
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hirr : ∀ᵐ θ : ℝ ∂volume.restrict (Icc (0:ℝ) 1), Irrational θ := by
    apply ae_iff.mpr
    have hz := (countable_range ((↑) : ℚ → ℝ)).measure_zero (volume.restrict (Icc (0:ℝ) 1))
    apply measure_mono_null _ hz
    intro t ht
    exact not_not.mp ht
  obtain ⟨θ, hθ, hi, hθ'⟩ := pickPt (b := 1 / (4 * N)) (hirr.and (h N hN)) (by positivity) (by apply (div_le_iff₀ (by positivity)).2; linarith)
  obtain ⟨x, hx, hx'⟩ := pickPt (b := 1/4) (hθ' hi) (by norm_num) (by norm_num)
  have hsum : (∑ n ∈ Finset.range N, f (Int.fract (x + n * θ))) = (N:ℝ) := by
    calc
      _ = ∑ _n ∈ Finset.range N, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hn' : (n:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hn).le
        have hu := (lt_div_iff₀ (show 0 < 4 * (N:ℝ) by positivity)).mp hθ.2
        have hu' := mul_le_mul_of_nonneg_right hn' hθ.1.le
        have hl : 0 ≤ x + n * θ := add_nonneg hx.1.le (mul_nonneg (Nat.cast_nonneg _) hθ.1.le)
        have hu'' : x + n * θ < 1/2 := by nlinarith [hx.2]
        rw [Int.fract_eq_self.mpr ⟨hl, by linarith⟩]
        exact indicator_of_mem (show x + n * θ ∈ s from ⟨hl, hu''⟩) _
      _ = _ := by simp
  have hsub : s ⊆ Icc (0:ℝ) 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hint : (∫ t in Icc (0:ℝ) 1, f t) = 1/2 := by
    rw [show f = s.indicator 1 from rfl, integral_indicator_one hs, Measure.real, Measure.restrict_apply hs, inter_eq_left.mpr hsub, Real.volume_Ico]
    norm_num
  rw [hsum, div_self hNp.ne', hint] at hx'
  norm_num at hx'
  linarith

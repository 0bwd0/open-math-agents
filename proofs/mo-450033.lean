import OMAStatements.S_mo_450033
import Mathlib
open Filter Topology Set
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_450033.main := by
  let f : (ℝ × ℝ) ≃ (ℝ × ℝ) := {
    toFun := fun p => (p.1, p.2 + expNegInvGlue p.1)
    invFun := fun p => (p.1, p.2 - expNegInvGlue p.1)
    left_inv := fun p => by simp
    right_inv := fun p => by simp }
  have hb : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hf : ContDiff ℝ ∞ (f : (ℝ × ℝ) → (ℝ × ℝ)) := contDiff_fst.prodMk (contDiff_snd.add (hb.comp contDiff_fst))
  refine ⟨f, hf, contDiff_fst.prodMk (contDiff_snd.sub (hb.comp contDiff_fst)), ?_, ?_, ?_⟩
  · change ((0 : ℝ), 0 + expNegInvGlue 0) = (0, 0)
    simp [expNegInvGlue.zero_of_nonpos]
  · intro n
    let a : ℝ → ℝ × ℝ := fun t => (t, 0)
    have ha : Continuous a := continuous_id.prodMk continuous_const
    have he : EqOn (fun t => iteratedFDeriv ℝ n (f : (ℝ × ℝ) → (ℝ × ℝ)) (a t)) (fun t => iteratedFDeriv ℝ n (id : (ℝ × ℝ) → (ℝ × ℝ)) (a t)) (Iio 0) := by
      intro t ht
      have h : (f : (ℝ × ℝ) → (ℝ × ℝ)) =ᶠ[𝓝 (a t)] id := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (show (a t).1 < 0 from ht)] with p hp
        change (p.1, p.2 + expNegInvGlue p.1) = p
        simp [expNegInvGlue.zero_of_nonpos hp.le]
      exact (h.iteratedFDeriv ℝ n).eq_of_nhds
    have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hc := he.closure ((hf.continuous_iteratedFDeriv hn).comp ha) (((contDiff_id (𝕜 := ℝ) (n := ∞)).continuous_iteratedFDeriv hn).comp ha)
    rw [closure_Iio] at hc
    exact hc (show (0 : ℝ) ∈ Iic 0 by simp)
  · intro h
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
    have hm : ((r / 2, 0) : ℝ × ℝ) ∈ Metric.ball 0 r := by
      simp [Metric.mem_ball, abs_of_pos hr, hr, show r / 2 < r by linarith]
    have eq := congrArg Prod.snd (hball hm)
    change 0 + expNegInvGlue (r / 2) = 0 at eq
    linarith [expNegInvGlue.pos_of_pos (show 0 < r / 2 by linarith)]

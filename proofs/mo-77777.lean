import OMAStatements.S_mo_77777
import Mathlib

open OMA.S_mo_77777 Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_77777.main := by
  intro a b x ha hb hx
  constructor
  · let u := fun n : ℕ => (cdf a b)^[n] x
    have hs (n : ℕ) : u (n+1) = cdf a b (u n) := Function.iterate_succ_apply' _ _ _
    have hu (n : ℕ) : u n ∈ Icc (0 : ℝ) 1 := by
      induction n with
      | zero => exact hx
      | succ n ih =>
        rw [hs, cdf]
        have h := Real.rpow_nonneg ih.1 a
        have h' := Real.rpow_le_one ih.1 ih.2 ha.le
        exact ⟨sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr h') (by linarith) hb.le), sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr h') b)⟩
    have hm {m n : ℕ} (h : u m ≤ u n) : u (m+1) ≤ u (n+1) := by
      rw [hs, hs, cdf, cdf]
      exact sub_le_sub_left (Real.rpow_le_rpow (sub_nonneg.mpr (Real.rpow_le_one (hu n).1 (hu n).2 ha.le)) (sub_le_sub_left (Real.rpow_le_rpow (hu m).1 h ha.le) 1) hb.le) 1
    have hex : ∃ L : ℝ, Tendsto u atTop (𝓝 L) := by
      rcases le_total (u 0) (u 1) with hi | hi
      · have hinc : Monotone u := monotone_nat_of_le_succ (fun n => by
          induction n with
          | zero => exact hi
          | succ k ih => exact hm ih)
        exact ⟨_, tendsto_atTop_ciSup hinc ⟨1, by rintro _ ⟨n, rfl⟩; exact (hu n).2⟩⟩
      · have hdec : Antitone u := antitone_nat_of_succ_le (fun n => by
          induction n with
          | zero => exact hi
          | succ k ih => exact hm ih)
        exact ⟨_, tendsto_atTop_ciInf hdec ⟨0, by rintro _ ⟨n, rfl⟩; exact (hu n).1⟩⟩
    obtain ⟨L, hL⟩ := hex
    refine ⟨L, isClosed_Icc.mem_of_tendsto hL (Eventually.of_forall hu), ?_, hL⟩
    have hc : Continuous (cdf a b) := by
      unfold cdf
      fun_prop (disch := positivity)
    have hshift := (tendsto_add_atTop_iff_nat 1).mpr hL
    exact tendsto_nhds_unique ((hc.tendsto L).comp hL) (by simpa only [hs, Function.comp_def] using hshift)
  · intro n
    constructor
    · intro ha1
      subst a
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, cdf, Real.rpow_one, sub_sub_cancel, ← Real.rpow_mul (sub_nonneg.mpr hx.2), pow_succ]
    · intro hb1
      subst b
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, cdf, Real.rpow_one, sub_sub_cancel, ← Real.rpow_mul hx.1, pow_succ]

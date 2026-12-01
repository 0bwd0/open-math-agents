import OMAStatements.S_mo_187032
import Mathlib
open OMA.S_mo_187032 MeasureTheory Set Filter Topology
private noncomputable def jAtom (t : I) : JordanDecomposition I :=
  ⟨Measure.dirac t, 0, Measure.MutuallySingular.zero_right⟩
private noncomputable def atom (t : I) : V := (jAtom t).toSignedMeasure
private theorem atomTest (t : I) (f : C(I,ℝ)) : test (atom t) f = f t := by
  simp [test, atom, JordanDecomposition.toJordanDecomposition_toSignedMeasure, jAtom]
theorem OMA.solution : type_of% @OMA.S_mo_187032.main := by
  letI : TopologicalSpace V := weakStar
  refine ⟨fun v => path v 0, ?_, ?_⟩
  · intro ε hε
    refine ⟨1, one_pos, ?_⟩
    intro g hg _ v w he
    have eq := congrFun he (0 : I)
    simp only [Function.comp_apply, hg.2.1] at eq
    simpa [eq] using hε.le
  · intro hc
    have ha : @Continuous I V _ weakStar atom := by
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro f
      simpa only [Function.comp_apply, atomTest] using f.continuous
    have h := hc.comp ha
    have eq (t : I) : path (atom t) 0 = if t = 0 then 1 else 0 := by
      have ht : t ≤ 0 ↔ t = 0 := le_bot_iff
      by_cases he : t = 0 <;> simp [path, atom, JordanDecomposition.toSignedMeasure, jAtom, Measure.real_def, Measure.dirac_apply, Set.indicator, ht, he]
    let u (n : ℕ) : I := ⟨1 / ((n : ℝ) + 1), by constructor <;> first | positivity | exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hu : Tendsto u atTop (𝓝 0) := by
      apply tendsto_subtype_rng.mpr
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hh := (h.continuousAt.tendsto.comp hu)
    have hz (n : ℕ) : u n ≠ 0 := by
      intro hn
      have hn' := congrArg Subtype.val hn
      change 1 / ((n : ℝ) + 1) = 0 at hn'
      exact (ne_of_gt (by positivity)) hn'
    have hv : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := by
      simpa [Function.comp_def, eq, hz] using hh
    have he := tendsto_nhds_unique hv tendsto_const_nhds
    norm_num at he

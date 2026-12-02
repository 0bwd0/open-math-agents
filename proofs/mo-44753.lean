import OMAStatements.S_mo_44753
import Mathlib

namespace OMA.P243

open Filter OMA.S_mo_44753
open scoped Topology

theorem unused {e : Expr} {a b : ℂ} {u : Bool} (h : DualEval e a b u) :
    u = false → (∀ᶠ z in 𝓝 (0 : ℂ), e.DefinedAt z) ∧ HasDerivAt e.eval b 0 ∧ e.eval 0 = a := by
  induction h with
  | var =>
    intro _
    refine ⟨Eventually.of_forall (fun _ => trivial), ?_, rfl⟩
    exact hasDerivAt_id (0 : ℂ)
  | const c =>
    intro _
    refine ⟨Eventually.of_forall (fun _ => trivial), ?_, rfl⟩
    exact hasDerivAt_const (0 : ℂ) c
  | add hf hg ihf ihg =>
    intro hu
    rw [Bool.or_eq_false_iff] at hu
    obtain ⟨d1, f1, e1⟩ := ihf hu.1
    obtain ⟨d2, f2, e2⟩ := ihg hu.2
    refine ⟨d1.and d2, ?_, ?_⟩
    · exact f1.add f2
    · show _ + _ = _
      rw [e1, e2]
  | neg hf ihf =>
    intro hu
    obtain ⟨d1, f1, e1⟩ := ihf hu
    refine ⟨d1, ?_, ?_⟩
    · exact f1.neg
    · show - _ = _
      rw [e1]
  | mul hf hg ihf ihg =>
    intro hu
    rw [Bool.or_eq_false_iff] at hu
    obtain ⟨d1, f1, e1⟩ := ihf hu.1
    obtain ⟨d2, f2, e2⟩ := ihg hu.2
    refine ⟨d1.and d2, ?_, ?_⟩
    · have := f1.mul f2
      rw [e1, e2] at this
      exact this
    · show _ * _ = _
      rw [e1, e2]
  | div hf hg hc ihf ihg =>
    intro hu
    rw [Bool.or_eq_false_iff] at hu
    obtain ⟨d1, f1, e1⟩ := ihf hu.1
    obtain ⟨d2, f2, e2⟩ := ihg hu.2
    have hne :=
      f2.continuousAt.eventually_ne (by rw [e2]; exact hc)
    refine ⟨(d1.and d2).and hne |>.mono (fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩), ?_, ?_⟩
    · have := f1.div f2 (by rw [e2]; exact hc)
      rw [e1, e2] at this
      exact this
    · show _ / _ = _
      rw [e1, e2]
  | cancel hf hg hd _ _ =>
    intro hu
    exact absurd hu (by decide)
  | exp hf ihf =>
    intro hu
    obtain ⟨d1, f1, e1⟩ := ihf hu
    refine ⟨d1, ?_, ?_⟩
    · have := f1.cexp
      rw [e1] at this
      exact this
    · show Complex.exp _ = _
      rw [e1]
  | log hf ha ihf =>
    intro hu
    obtain ⟨d1, f1, e1⟩ := ihf hu
    have hs : ∀ᶠ z in 𝓝 (0 : ℂ), _ ∈ Complex.slitPlane :=
      f1.continuousAt.eventually (by rw [e1]; exact Complex.isOpen_slitPlane.mem_nhds ha)
    refine ⟨d1.and hs, ?_, ?_⟩
    · have := f1.clog (by rw [e1]; exact ha)
      rw [e1] at this
      exact this
    · show Complex.log _ = _
      rw [e1]

theorem general {e : Expr} {a b : ℂ} {u : Bool} (h : DualEval e a b u) :
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), e.DefinedAt z) ∧ Tendsto e.eval (𝓝[≠] 0) (𝓝 a) := by
  induction h with
  | var =>
    refine ⟨Eventually.of_forall (fun _ => trivial), ?_⟩
    exact tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  | const c =>
    exact ⟨Eventually.of_forall (fun _ => trivial), tendsto_const_nhds⟩
  | add hf hg ihf ihg =>
    exact ⟨ihf.1.and ihg.1, ihf.2.add ihg.2⟩
  | neg hf ihf =>
    exact ⟨ihf.1, ihf.2.neg⟩
  | mul hf hg ihf ihg =>
    exact ⟨ihf.1.and ihg.1, ihf.2.mul ihg.2⟩
  | div hf hg hc ihf ihg =>
    refine ⟨(ihf.1.and ihg.1).and (ihg.2.eventually_ne hc) |>.mono
      (fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩), ihf.2.div ihg.2 hc⟩
  | @cancel f g b d hf hg hd _ _ =>
    obtain ⟨d1, f1, e1⟩ := unused hf rfl
    obtain ⟨d2, f2, e2⟩ := unused hg rfl
    have s1 := hasDerivAt_iff_tendsto_slope.mp f1
    have s2 := hasDerivAt_iff_tendsto_slope.mp f2
    have hne := s2.eventually_ne hd
    have hz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
    have hD : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (Expr.div f g).DefinedAt z := by
      filter_upwards [d1.filter_mono nhdsWithin_le_nhds, d2.filter_mono nhdsWithin_le_nhds,
        hne] with z h1 h2 h3
      refine ⟨h1, h2, ?_⟩
      intro h0
      apply h3
      simp [slope_def_field, e2, h0]
    refine ⟨hD, ?_⟩
    refine (s1.div s2 hd).congr' ?_
    filter_upwards [hz] with z hz
    show slope f.eval 0 z / slope g.eval 0 z = f.eval z / g.eval z
    rw [slope_def_field, slope_def_field, e1, e2, sub_zero, sub_zero, sub_zero]
    field_simp
  | exp hf ihf =>
    exact ⟨ihf.1, (Complex.continuous_exp.tendsto _).comp ihf.2⟩
  | log hf ha ihf =>
    refine ⟨ihf.1.and (ihf.2.eventually (Complex.isOpen_slitPlane.mem_nhds ha)) |>.mono
      (fun z hz => ⟨hz.1, hz.2⟩), ?_⟩
    exact (continuousAt_clog ha).tendsto.comp ihf.2

end OMA.P243

theorem OMA.solution : type_of% @OMA.S_mo_44753.main := by
  intro e a b used h
  exact OMA.P243.general h

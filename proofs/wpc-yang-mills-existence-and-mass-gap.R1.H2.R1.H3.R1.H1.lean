import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1
import Mathlib.Tactic

/-!
# Proof of Two-Point Centered-Trace Vanishing under Trivial Energy Spectrum (H1)

Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Proves `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1.H1`:
if the energy–momentum spectral projection vanishes on `(0, m + 1)` for all `m : ℕ`, then
1. Every state in the Wightman Hilbert space collapses to a scalar multiple of the vacuum
   `scalar • T.theory.vacuum = ψ` (via spectral-measure localization at `p = 0`).
2. Because `T.centeredTrace` has zero one-point vacuum expectation, all two-point Wightman
   vacuum expectations `![T.toLabel 4 T.centeredTrace, T.toLabel 4 T.centeredTrace] ![f₁, f₂]`
   vanish identically.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter

namespace YMVacuumCollapseProof

lemma proj_pos_time_eq_zero {H : YangMills.HilbertSpace} {L : FieldLabels} (W : WightmanTheory H L)
    (hband : ∀ m : ℕ, W.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0) :
    W.energyMomentum.projection {p | 0 < time p} = 0 := by
  have hunion : {p | 0 < time p} = ⋃ m : ℕ, {p | 0 < time p ∧ time p < (m : ℝ) + 1} := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hp
      obtain ⟨m, hm⟩ := exists_nat_gt (time p)
      exact ⟨m, hp, by linarith⟩
    · rintro ⟨m, hp, _⟩
      exact hp
  rw [hunion]
  exact W.energyMomentum.projection_iUnion_null _ hband

lemma diag_compl_zero_eq_zero {H : YangMills.HilbertSpace} {L : FieldLabels} (W : WightmanTheory H L) (ψ : H)
    (hpos : W.energyMomentum.projection {p | 0 < time p} = 0) :
    (W.energyMomentum.diagonalMeasure ψ) ({0}ᶜ) = 0 := by
  have hsub : ({0} : Set Spacetime)ᶜ ⊆
      ({p | time p < 0} ∪ {p | 0 < time p}) ∪ {p | time p = 0 ∧ p ≠ 0} := by
    intro p hp
    simp only [mem_compl_iff, mem_singleton_iff] at hp
    rcases lt_trichotomy (time p) 0 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr ⟨heq, hp⟩
    · exact Or.inl (Or.inr hgt)
  refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
  · exact W.energyMomentum.diagonalMeasure_apply_eq_zero_of_projection_eq_zero ψ
      (W.spectrumCondition)
  · exact W.energyMomentum.diagonalMeasure_apply_eq_zero_of_projection_eq_zero ψ hpos
  · exact W.energyMomentum.diagonalMeasure_apply_eq_zero_of_projection_eq_zero ψ
      (W.lightConeBoundaryZero)

lemma state_eq_scalar_vacuum {H : YangMills.HilbertSpace} {L : FieldLabels} (W : WightmanTheory H L)
    (hband : ∀ m : ℕ, W.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (ψ : H) :
    ∃ scalar : ℂ, scalar • W.vacuum = ψ := by
  have hpos := proj_pos_time_eq_zero W hband
  have hzero := diag_compl_zero_eq_zero W ψ hpos
  apply W.vacuumUnique
  intro x
  let μ := W.energyMomentum.diagonalMeasure ψ
  have hint : ∀ y, Integrable (fun p : Spacetime =>
      Complex.exp ((inner ℝ p y : ℂ) * Complex.I)) μ := fun y =>
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => by
      have := Complex.norm_exp_ofReal_mul_I (inner ℝ p y)
      linarith)
  have hchar : charFun μ x = charFun μ 0 := by
    rw [charFun_apply, charFun_apply,
        ← integral_add_compl (measurableSet_singleton 0) (hint x),
        ← integral_add_compl (measurableSet_singleton 0) (hint 0)]
    have hz1 : ∫ p in ({0} : Set Spacetime)ᶜ, Complex.exp ((inner ℝ p x : ℂ) * Complex.I) ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
    have hz2 : ∫ p in ({0} : Set Spacetime)ᶜ, Complex.exp ((inner ℝ p 0 : ℂ) * Complex.I) ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
    rw [hz1, hz2, add_zero, add_zero]
    simp
  have hinner : inner ℂ ψ (W.translation x ψ) = inner ℂ ψ ψ := by
    rw [← W.energyMomentum.charFun_diagonalMeasure ψ x, hchar,
        W.energyMomentum.charFun_diagonalMeasure ψ 0, W.translation_zero,
        ContinuousLinearMap.id_apply]
  have hsub0 : W.translation x ψ - ψ = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
        ← inner_conj_symm (W.translation x ψ) ψ, hinner, inner_self_eq_norm_sq_to_K,
        W.translation_isometry x ψ]
    simp
  exact sub_eq_zero.mp hsub0

end YMVacuumCollapseProof

open YMVacuumCollapseProof

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1.H1 := by
  intro g C order T k _hn _hsimple _hreg _hord _hprop _hcurv _hstress hband f₁ f₂
  let lbl := T.toLabel 4 T.centeredTrace
  obtain ⟨scalar, hsc⟩ := state_eq_scalar_vacuum T.theory hband (T.theory.fields.field lbl f₂ T.theory.vacuum)
  have h2pt : T.theory.fields.vacuumExpectation ![lbl, lbl] ![f₁, f₂] =
      inner ℂ T.theory.vacuum (T.theory.fields.field lbl f₁ (T.theory.fields.field lbl f₂ T.theory.vacuum)) :=
    T.theory.fields.vacuumExpectation_two lbl lbl f₁ f₂
  have h1pt : inner ℂ T.theory.vacuum (T.theory.fields.field lbl f₁ T.theory.vacuum) =
      T.theory.fields.vacuumExpectation ![lbl] ![f₁] :=
    (T.theory.fields.vacuumExpectation_one lbl f₁).symm
  rw [h2pt, ← hsc, map_smul, inner_smul_right, h1pt, T.centeredTrace_vacuumExpectation f₁, mul_zero]

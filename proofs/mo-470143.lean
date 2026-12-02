import OMAStatements.S_mo_470143
import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable def OMA.S470143_mu : Measure ℝ :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (-1) + (2 / 4 : ℝ≥0∞) • Measure.dirac 0 +
    (1 / 4 : ℝ≥0∞) • Measure.dirac 1

theorem OMA.S470143_ae (P : ℝ → Prop) (hP : MeasurableSet {x | P x})
    (h1 : P (-1)) (h0 : P 0) (h2 : P 1) : ∀ᵐ x ∂OMA.S470143_mu, P x := by
  unfold OMA.S470143_mu
  rw [ae_add_measure_iff, ae_add_measure_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    exact Measure.ae_smul_measure ((ae_dirac_iff hP).2 (by assumption)) _

theorem OMA.S470143_int (f : ℝ → ℝ) (hf : Measurable f) :
    Integrable f OMA.S470143_mu := by
  unfold OMA.S470143_mu
  refine ((Integrable.smul_measure ?_ (ENNReal.div_ne_top (by simp) (by simp))).add_measure
    (Integrable.smul_measure ?_ (ENNReal.div_ne_top (by simp) (by simp)))).add_measure (Integrable.smul_measure ?_ (ENNReal.div_ne_top (by simp) (by simp)))
    <;> exact integrable_dirac' hf.stronglyMeasurable (by simp)

theorem OMA.S470143_integral (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ x, f x ∂OMA.S470143_mu = f (-1) / 4 + f 0 / 2 + f 1 / 4 := by
  unfold OMA.S470143_mu
  rw [integral_add_measure, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
  · simp; ring
  all_goals first
    | exact Integrable.smul_measure (integrable_dirac' hf.stronglyMeasurable (by simp))
        (ENNReal.div_ne_top (by simp) (by simp))
    | exact (Integrable.smul_measure (integrable_dirac' hf.stronglyMeasurable (by simp))
        (ENNReal.div_ne_top (by simp) (by simp))).add_measure (Integrable.smul_measure
          (integrable_dirac' hf.stronglyMeasurable (by simp)) (ENNReal.div_ne_top (by simp) (by simp)))

theorem OMA.S470143_pos_int {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1)
    (k : ℕ) : ∃ z : ℤ, OMA.S_mo_470143.position w k = z := by
  unfold OMA.S_mo_470143.position
  refine Finset.sum_induction (fun i => if h : i < n then w ⟨i, h⟩ else 0)
    (fun x : ℝ => ∃ z : ℤ, x = (z : ℝ)) ?_ ⟨0, by simp⟩ ?_
  · rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩; exact ⟨za + zb, by push_cast; ring⟩
  · intro i _
    split_ifs with h
    · rcases hw ⟨i, h⟩ with h' | h' | h' <;> rw [h']
      · exact ⟨-1, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

theorem OMA.S470143_step (j : ℕ) (hj : 2 ≤ j) (w : Fin (j ^ 2) → ℝ)
    (hw : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1)
    (hs : w ∈ OMA.S_mo_470143.survives (j ^ 2 - 1)) :
    w ∈ OMA.S_mo_470143.survives (j ^ 2) := by
  have hj2 : 1 ≤ j ^ 2 := by nlinarith
  have hlt : j ^ 2 - 1 < j ^ 2 := Nat.sub_lt hj2 one_pos
  have he : j ^ 2 = (j ^ 2 - 1) + 1 := (Nat.sub_add_cancel hj2).symm
  intro m hm hmn
  rcases Nat.lt_or_ge m (j ^ 2) with hlt | hge
  · exact hs m hm (by omega)
  have hmeq : m = j ^ 2 := le_antisymm hmn hge
  subst hmeq
  have hsplit : OMA.S_mo_470143.position w (j ^ 2) =
      OMA.S_mo_470143.position w (j ^ 2 - 1) + w ⟨j ^ 2 - 1, hlt⟩ := by
    rw [congrArg (OMA.S_mo_470143.position w) he]
    unfold OMA.S_mo_470143.position
    rw [Finset.sum_range_succ, dif_pos hlt]
  obtain ⟨z, hz⟩ := OMA.S470143_pos_int w hw (j ^ 2 - 1)
  have hprev := hs (j ^ 2 - 1) (Nat.sub_pos_of_lt (by nlinarith)) le_rfl
  rw [hz] at hprev
  have hsq : ((z : ℝ)) ^ 2 ≤ ((j ^ 2 - 1 : ℕ) : ℝ) := by
    have h0 := sq_abs (z : ℝ)
    have h1 : |(z : ℝ)| ^ 2 ≤ Real.sqrt ((j ^ 2 - 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hprev 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h1
    linarith
  have hcast : ((j ^ 2 - 1 : ℕ) : ℝ) = (j : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub hj2]; push_cast; ring
  rw [hcast] at hsq
  have hzj : z ^ 2 < (j : ℤ) ^ 2 := by
    have : ((z ^ 2 : ℤ) : ℝ) < (((j : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hzabs : |z| ≤ (j : ℤ) - 1 := by
    have := abs_lt_of_sq_lt_sq' hzj (by positivity)
    rw [abs_le]; constructor <;> omega
  rw [hsplit, hz]
  have hzr : |(z : ℝ)| ≤ (j : ℝ) - 1 := by
    have : ((|z| : ℤ) : ℝ) ≤ (((j : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast hzabs
    push_cast at this; exact this
  have hsqrt : Real.sqrt ((j ^ 2 : ℕ) : ℝ) = j := by
    push_cast; exact Real.sqrt_sq (Nat.cast_nonneg _)
  rw [hsqrt]
  have hwv : |w ⟨j ^ 2 - 1, hlt⟩| ≤ 1 := by
    rcases hw ⟨j ^ 2 - 1, hlt⟩ with h' | h' | h' <;> rw [h'] <;> norm_num
  calc |(z : ℝ) + w ⟨j ^ 2 - 1, hlt⟩| ≤ |(z : ℝ)| + |w ⟨j ^ 2 - 1, hlt⟩| :=
        abs_add_le _ _
    _ ≤ (j - 1) + 1 := add_le_add hzr hwv
    _ = j := by ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470143.main) := by
  intro h
  have hP : IsProbabilityMeasure OMA.S470143_mu := by
    constructor
    unfold OMA.S470143_mu
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hsym : Measure.map (fun x : ℝ => -x) OMA.S470143_mu = OMA.S470143_mu := by
    unfold OMA.S470143_mu
    rw [Measure.map_add _ _ measurable_neg, Measure.map_add _ _ measurable_neg,
      Measure.map_smul, Measure.map_smul, Measure.map_smul, Measure.map_dirac' measurable_neg,
      Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg]
    simp only [neg_neg, neg_zero]
    abel
  have hb : ∀ᵐ x ∂OMA.S470143_mu, |x| ≤ 1 :=
    OMA.S470143_ae (fun x => |x| ≤ 1) (measurableSet_le continuous_abs.measurable measurable_const)
      (by norm_num) (by norm_num) (by norm_num)
  have h1 : (∫ x, x ∂OMA.S470143_mu) = 0 := by
    rw [OMA.S470143_integral (fun x => x) measurable_id]; norm_num
  have h2 : (∫ x, x ^ 2 ∂OMA.S470143_mu) = 1 / 2 := by
    rw [OMA.S470143_integral (fun x => x ^ 2) (measurable_id.pow_const 2)]; norm_num
  obtain ⟨g, n0, -, hg⟩ := h OMA.S470143_mu hP hsym hb h1 h2
  have hT : ∀ᵐ x ∂OMA.S470143_mu, x = -1 ∨ x = 0 ∨ x = 1 :=
    OMA.S470143_ae (fun x => x = -1 ∨ x = 0 ∨ x = 1)
      ((measurableSet_singleton _).union ((measurableSet_singleton _).union
        (measurableSet_singleton _))) (by norm_num) (by norm_num) (by norm_num)
  have hj : 2 ≤ n0 + 2 := by omega
  have hn : (n0 + 2) ^ 2 ≥ n0 := by nlinarith
  obtain ⟨hpos, hle⟩ := hg _ hn
  have hall : ∀ᵐ w ∂(Measure.pi (fun _ : Fin ((n0 + 2) ^ 2) => OMA.S470143_mu)),
      ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1 :=
    ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin ((n0 + 2) ^ 2) => OMA.S470143_mu)
      (i := i)).eventually hT
  have hmono : (Measure.pi (fun _ : Fin ((n0 + 2) ^ 2) => OMA.S470143_mu))
      (OMA.S_mo_470143.survives ((n0 + 2) ^ 2 - 1)) ≤
      (Measure.pi (fun _ : Fin ((n0 + 2) ^ 2) => OMA.S470143_mu))
      (OMA.S_mo_470143.survives ((n0 + 2) ^ 2)) := by
    refine measure_mono_ae ?_
    filter_upwards [hall] with w hw hs using OMA.S470143_step (n0 + 2) hj w hw hs
  have hl : OMA.S_mo_470143.loss OMA.S470143_mu ((n0 + 2) ^ 2) ≤ 0 := by
    unfold OMA.S_mo_470143.loss
    rw [measureReal_def, measureReal_def]
    have := ENNReal.toReal_mono (measure_ne_top _ _) hmono
    linarith
  linarith

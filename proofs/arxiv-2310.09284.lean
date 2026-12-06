import OMAStatements.S_arxiv_2310_09284
import Mathlib

namespace OMA.S_arxiv_2310_09284

open MeasureTheory

private lemma ber_isFinite (u : ℝ) : IsFiniteMeasure (ber u) := by
  refine ⟨?_⟩
  unfold ber
  simp [ENNReal.add_lt_top]

private lemma ber_singleton (u : ℝ) (b : Bool) :
    ber u {b} = ENNReal.ofReal (if b then u else 1 - u) := by
  unfold ber
  cases b <;> simp

private lemma P_singleton' (m : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (x : Fin m → Bool) :
    P m u {x} = ENNReal.ofReal (∏ i : Fin m, if x i then u else 1 - u) := by
  have hfin : IsFiniteMeasure (ber u) := ber_isFinite u
  have hset : ({x} : Set (Fin m → Bool)) = Set.univ.pi (fun i => {x i}) := by
    ext y
    simp [funext_iff]
  unfold P
  rw [hset, Measure.pi_pi]
  simp_rw [ber_singleton]
  rw [ENNReal.ofReal_prod_of_nonneg]
  intro i _
  split_ifs <;> linarith

private lemma dens_mul_prod (m : ℕ) {u w : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hw0 : 0 < w)
    (hw1 : w < 1) (x : Fin m → Bool) :
    dens m u w x * (∏ i : Fin m, if x i then u else 1 - u) =
      ∏ i : Fin m, if x i then w else 1 - w := by
  unfold dens
  have h1u : 0 < 1 - u := by linarith
  have h1w : 0 < 1 - w := by linarith
  have hdens_prod : ((1 - w) / (1 - u)) ^ m *
      Real.exp ((Real.log (w / (1 - w)) - Real.log (u / (1 - u))) * ∑ i : Fin m, (if x i then (1 : ℝ) else 0)) =
      ∏ i : Fin m, (((1 - w) / (1 - u)) *
        Real.exp ((Real.log (w / (1 - w)) - Real.log (u / (1 - u))) * (if x i then (1 : ℝ) else 0))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.mul_sum]
  rw [hdens_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
    exact div_mul_cancel₀ _ h1u.ne'
  | true =>
    simp only [↓reduceIte, mul_one, Real.exp_sub, Real.exp_log (div_pos hw0 h1w),
      Real.exp_log (div_pos hu0 h1u)]
    field_simp

private lemma eq_withDensity (m : ℕ) {u w : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hw0 : 0 < w)
    (hw1 : w < 1) :
    P m w = (P m u).withDensity (fun x => ENNReal.ofReal (dens m u w x)) := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm,
    P_singleton' m hw0 hw1 x, P_singleton' m hu0 hu1 x]
  have hdens_nn : 0 ≤ dens m u w x := by
    unfold dens
    have : 0 < 1 - u := by linarith
    have : 0 < 1 - w := by linarith
    positivity
  rw [← ENNReal.ofReal_mul hdens_nn, dens_mul_prod m hu0 hu1 hw0 hw1 x]

private theorem w_main : ∀ (m : ℕ) (u w : ℝ), 0 < u → u < 1 → 0 < w → w < 1 →
    P m w = (P m u).withDensity (fun x => ENNReal.ofReal (dens m u w x)) ∧
    P m w ≪ P m u ∧ P m u ≪ P m w := by
  intro m u w hu0 hu1 hw0 hw1
  have h1 := eq_withDensity m hu0 hu1 hw0 hw1
  have h2 := eq_withDensity m hw0 hw1 hu0 hu1
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]; exact withDensity_absolutelyContinuous _ _
  · rw [h2]; exact withDensity_absolutelyContinuous _ _

end OMA.S_arxiv_2310_09284

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09284.main := OMA.S_arxiv_2310_09284.w_main

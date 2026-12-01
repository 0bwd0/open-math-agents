import OMAStatements.S_mo_291572
import Mathlib

open MeasureTheory Filter Metric Set
open scoped Topology

namespace MO291572Aux

open OMA.S_mo_291572

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def p : E := EuclideanSpace.single 0 10

/-- Counterexample: the closed unit disc together with a far away point. -/
noncomputable def S : Set E := closedBall 0 1 ∪ {p}

lemma dist_p : dist (0 : E) p = 10 := by
  rw [dist_zero_left, p, EuclideanSpace.norm_single]
  norm_num

lemma parC (T : Set E) (hT : IsClosed T) {δ : ℝ} (hδ : 0 ≤ δ) :
    parallel T δ = cthickening δ T :=
  (hT.cthickening_eq_biUnion_closedBall hδ).symm

lemma par (r : ℝ) (hr : 0 ≤ r) : parallel S r = closedBall 0 (r + 1) ∪ closedBall p r := by
  rw [parC S (isClosed_closedBall.union isClosed_singleton) hr, S, cthickening_union,
    cthickening_closedBall hr zero_le_one, cthickening_singleton _ hr]

lemma par2 (r ε : ℝ) (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    parallel (parallel S r) ε = closedBall 0 (ε + (r + 1)) ∪ closedBall p (ε + r) := by
  rw [par r hr, parC _ (isClosed_closedBall.union isClosed_closedBall) hε, cthickening_union,
    cthickening_closedBall hε (by linarith), cthickening_closedBall hε hr]

lemma volU (R ρ : ℝ) (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (h : R + ρ < 10) :
    vol (closedBall (0 : E) R ∪ closedBall p ρ) = Real.pi * R ^ 2 + Real.pi * ρ ^ 2 := by
  unfold vol
  have hd : Disjoint (closedBall (0 : E) R) (closedBall p ρ) :=
    closedBall_disjoint_closedBall (by rw [dist_p]; exact h)
  rw [measure_union hd measurableSet_closedBall, EuclideanSpace.volume_closedBall_fin_two,
    EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

lemma volpar (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    vol (parallel S r) = Real.pi * (r + 1) ^ 2 + Real.pi * r ^ 2 := by
  rw [par r hr0, volU _ _ (by linarith) hr0 (by linarith)]

lemma cont (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    content (parallel S r) = ((Real.pi * (4 * r + 2) : ℝ) : EReal) := by
  unfold content
  apply Tendsto.liminf_eq
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((((vol (parallel (parallel S r) ε) - vol (parallel S r)) / ε : ℝ)) : EReal) =
        ((Real.pi * (4 * r + 2 + 2 * ε) : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    rw [par2 r ε hr0 hε.1.le, volpar r hr0 hr1,
      volU _ _ (by linarith [hε.1]) (by linarith [hε.1]) (by linarith [hε.2])]
    congr 1
    rw [div_eq_iff hε.1.ne']
    ring
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have h1 : Tendsto (fun ε : ℝ => Real.pi * (4 * r + 2 + 2 * ε)) (𝓝[>] 0)
      (𝓝 (Real.pi * (4 * r + 2 + 2 * 0))) :=
    ((by fun_prop : Continuous fun ε : ℝ => Real.pi * (4 * r + 2 + 2 * ε)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at h1
  exact (continuous_coe_real_ereal.tendsto _).comp h1

lemma ratio_eq (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ratio S r = (((Real.pi * (4 * r + 2)) /
      Real.sqrt (Real.pi * (r + 1) ^ 2 + Real.pi * r ^ 2) : ℝ) : EReal) := by
  unfold ratio
  have hexp : (((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [cont r hr0 hr1, volpar r hr0 hr1, hexp, Real.rpow_eq_pow, ← Real.sqrt_eq_rpow,
    ← EReal.coe_div]

end MO291572Aux

open MO291572Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291572.main) := by
  intro h
  have hpos : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 0 < OMA.S_mo_291572.vol (OMA.S_mo_291572.parallel S r) := by
    intro r hr0 hr1
    rw [volpar r hr0 hr1]
    positivity
  have := h 2 (by norm_num) S ((isCompact_closedBall (0 : E) 1).union isCompact_singleton)
    ⟨0, Or.inl (mem_closedBall_self zero_le_one)⟩ 0 1 le_rfl zero_le_one
    (hpos 0 le_rfl zero_le_one) (hpos 1 zero_le_one le_rfl)
  rw [ratio_eq 1 zero_le_one le_rfl, ratio_eq 0 le_rfl zero_le_one, EReal.coe_le_coe_iff] at this
  have hπ := Real.pi_pos
  have e1 : Real.pi * (1 + 1) ^ 2 + Real.pi * 1 ^ 2 = 5 * Real.pi := by ring
  have e0 : Real.pi * (0 + 1) ^ 2 + Real.pi * 0 ^ 2 = Real.pi := by ring
  rw [e1, e0, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)] at this
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5p : 0 < Real.sqrt 5 := by positivity
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hπ
  have hspi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hπ.le
  rw [div_le_div_iff₀ (by positivity) hsp] at this
  -- this : π * 6 * √π ≤ π * 2 * (√5 * √π)
  have h3 : Real.sqrt 5 < 3 := by nlinarith
  have : Real.pi * (4 * 1 + 2) * Real.sqrt Real.pi > Real.pi * (4 * 0 + 2) *
      (Real.sqrt 5 * Real.sqrt Real.pi) := by
    have hpp : 0 < Real.pi * Real.sqrt Real.pi := by positivity
    nlinarith
  linarith

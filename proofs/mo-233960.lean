import OMAStatements.S_mo_233960
import Mathlib

open MeasureTheory Set
open scoped BigOperators

namespace OMA.P_mo_233960
open OMA.S_mo_233960

noncomputable abbrev eqv (d : ℕ) : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0

lemma eqv_mp (d : ℕ) : MeasurePreserving (eqv d) volume (volume.prod volume) :=
  volume_preserving_piFinSuccAbove (fun _ => ℝ) 0

lemma eqv_symm_apply (d : ℕ) (t : ℝ) (y : Fin d → ℝ) :
    (eqv d).symm (t, y) = Fin.cons t y := by
  simp [eqv, MeasurableEquiv.piFinSuccAbove] <;> rfl

lemma eqv_apply (d : ℕ) (x : Fin (d + 1) → ℝ) : eqv d x = (x 0, Fin.tail x) := by
  have : x = (eqv d).symm (x 0, Fin.tail x) := by
    rw [eqv_symm_apply, Fin.cons_self_tail]
  conv_lhs => rw [this]
  simp

lemma integral_slice {d : ℕ} (g : (Fin (d + 1) → ℝ) → ℝ) (hg : Integrable g) :
    ∫ x, g x = ∫ t, ∫ y, g (Fin.cons t y) := by
  have h := (eqv_mp d).symm
  rw [← h.integral_comp' g, integral_prod]
  · simp [eqv_symm_apply]
  · exact (h.integrable_comp_emb (eqv d).symm.measurableEmbedding).2 hg

/-- the corner simplex `{t ≥ 0, Σ t ≤ s}` -/
def corner (d : ℕ) (s : ℝ) : Set (Fin d → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ s}

lemma cons_mem_corner {d : ℕ} {s t : ℝ} {y : Fin d → ℝ} :
    (Fin.cons t y : Fin (d + 1) → ℝ) ∈ corner (d + 1) s ↔ 0 ≤ t ∧ y ∈ corner d (s - t) := by
  simp only [corner, mem_setOf_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, h1⟩, by linarith⟩

lemma corner_closed (d : ℕ) (s : ℝ) : IsClosed (corner d s) := by
  show IsClosed ({t : Fin d → ℝ | ∀ i, 0 ≤ t i} ∩ {t | ∑ i, t i ≤ s})
  apply IsClosed.inter
  · simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_le (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const

lemma corner_sub_Icc (d : ℕ) (s : ℝ) : corner d s ⊆ Icc 0 (fun _ => s) := by
  intro t ht
  refine ⟨fun i => ht.1 i, fun i => ?_⟩
  have := Finset.single_le_sum (f := t) (fun j _ => ht.1 j) (Finset.mem_univ i)
  exact this.trans ht.2

lemma corner_compact (d : ℕ) (s : ℝ) : IsCompact (corner d s) :=
  Metric.isCompact_of_isClosed_isBounded (corner_closed d s)
    ((Metric.isBounded_Icc _ _).subset (corner_sub_Icc d s))

lemma corner_meas (d : ℕ) (s : ℝ) : MeasurableSet (corner d s) :=
  (corner_closed d s).measurableSet

lemma corner_empty {d : ℕ} {s : ℝ} (hs : s < 0) : corner d s = ∅ := by
  ext t
  simp only [mem_empty_iff_false, iff_false]
  intro ht
  have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => ht.1 i)
  linarith [ht.2]

lemma corner_slice {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (g : (Fin (d + 1) → ℝ) → ℝ)
    (hg : Continuous g) :
    ∫ x in corner (d + 1) s, g x =
      ∫ t in (0:ℝ)..s, ∫ y in corner d (s - t), g (Fin.cons t y) := by
  have hint : Integrable ((corner (d + 1) s).indicator g) :=
    (hg.continuousOn.integrableOn_compact (corner_compact _ _)).integrable_indicator
      (corner_meas _ _)
  rw [← integral_indicator (corner_meas _ _), integral_slice _ hint]
  have key : ∀ t : ℝ, ∫ y, (corner (d + 1) s).indicator g (Fin.cons t y) =
      (Icc 0 s).indicator (fun t => ∫ y in corner d (s - t), g (Fin.cons t y)) t := by
    intro t
    by_cases ht : t ∈ Icc 0 s
    · rw [indicator_of_mem ht, ← integral_indicator (corner_meas _ _)]
      congr 1
      funext y
      by_cases hy : y ∈ corner d (s - t)
      · rw [indicator_of_mem hy, indicator_of_mem (cons_mem_corner.2 ⟨ht.1, hy⟩)]
      · rw [indicator_of_notMem hy, indicator_of_notMem]
        rw [cons_mem_corner]
        exact fun h => hy h.2
    · rw [indicator_of_notMem ht]
      have : ∀ y, (corner (d + 1) s).indicator g (Fin.cons t y) = 0 := by
        intro y
        rw [indicator_of_notMem]
        rw [cons_mem_corner]
        rintro ⟨h0, hy⟩
        apply ht
        refine ⟨h0, ?_⟩
        by_contra hlt
        rw [corner_empty (by linarith)] at hy
        exact hy
      simp [this]
  simp_rw [key]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hs]

/-! one-dimensional integrals -/

lemma beta0 (s : ℝ) (n : ℕ) : ∫ t in (0:ℝ)..s, (s - t) ^ n = s ^ (n + 1) / (n + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n)]
  simp [integral_pow]

lemma beta1 (s : ℝ) (n : ℕ) :
    ∫ t in (0:ℝ)..s, t * (s - t) ^ n = s ^ (n + 2) / ((n + 1) * (n + 2)) := by
  have h1 : (fun t : ℝ => t * (s - t) ^ n) = fun t => (fun u => s * u ^ n - u ^ (n + 1)) (s - t) := by
    funext t; ring
  rw [h1, intervalIntegral.integral_comp_sub_left (fun u : ℝ => s * u ^ n - u ^ (n + 1))]
  simp only [sub_self, sub_zero]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]
  · simp
    field_simp
    ring
  · exact (continuous_const.mul (continuous_pow n)).intervalIntegrable _ _
  · exact (continuous_pow _).intervalIntegrable _ _

lemma beta2 (s : ℝ) (n : ℕ) :
    ∫ t in (0:ℝ)..s, t ^ 2 * (s - t) ^ n = 2 * s ^ (n + 3) / ((n + 1) * (n + 2) * (n + 3)) := by
  have h1 : (fun t : ℝ => t ^ 2 * (s - t) ^ n) =
      fun t => (fun u => s ^ 2 * u ^ n - 2 * s * u ^ (n + 1) + u ^ (n + 2)) (s - t) := by
    funext t; ring
  rw [h1, intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => s ^ 2 * u ^ n - 2 * s * u ^ (n + 1) + u ^ (n + 2))]
  simp only [sub_self, sub_zero]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow, integral_pow]
  · simp
    field_simp
    ring
  · exact (continuous_const.mul (continuous_pow n)).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  · exact ((continuous_const.mul (continuous_pow n)).sub
      (continuous_const.mul (continuous_pow _))).intervalIntegrable _ _
  · exact (continuous_pow _).intervalIntegrable _ _

/-! moments of the corner simplex -/

lemma fac1 (d : ℕ) : ((d + 1).factorial : ℝ) = ((d : ℝ) + 1) * d.factorial := by
  rw [Nat.factorial_succ]; push_cast <;> ring

lemma fac2 (d : ℕ) : ((d + 2).factorial : ℝ) = ((d : ℝ) + 2) * ((d : ℝ) + 1) * d.factorial := by
  rw [show d + 2 = (d + 1) + 1 from rfl, Nat.factorial_succ (d + 1), Nat.cast_mul, fac1]
  push_cast <;> ring

lemma fac3 (d : ℕ) : ((d + 3).factorial : ℝ) =
    ((d : ℝ) + 3) * ((d : ℝ) + 2) * ((d : ℝ) + 1) * d.factorial := by
  rw [show d + 3 = (d + 2) + 1 from rfl, Nat.factorial_succ (d + 2), Nat.cast_mul, fac2]
  push_cast <;> ring

lemma corner_zero (s : ℝ) (hs : 0 ≤ s) : corner 0 s = univ := by
  ext t
  simp [corner, hs]

lemma corner_m0 (d : ℕ) : ∀ s : ℝ, 0 ≤ s →
    ∫ y in corner d s, (1:ℝ) = s ^ d / d.factorial := by
  induction d with
  | zero =>
    intro s hs
    rw [corner_zero s hs, setIntegral_const, Measure.real_def, volume_pi, Measure.pi_univ]
    simp
  | succ d ih =>
    intro s hs
    rw [corner_slice hs _ continuous_const]
    rw [intervalIntegral.integral_congr (g := fun t => (s - t) ^ d / d.factorial)]
    · rw [intervalIntegral.integral_div, beta0, fac1]
      field_simp
    · intro t ht
      rw [uIcc_of_le hs] at ht
      exact ih (s - t) (by linarith [ht.2])

lemma corner_const (d : ℕ) (s : ℝ) (hs : 0 ≤ s) (c : ℝ) :
    ∫ y in corner d s, c = c * (s ^ d / d.factorial) := by
  have h := corner_m0 d s hs
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [setIntegral_const, smul_eq_mul, h, mul_comm]

lemma corner_m1 (d : ℕ) : ∀ s : ℝ, 0 ≤ s → ∀ i : Fin d,
    ∫ y in corner d s, y i = s ^ (d + 1) / (d + 1).factorial := by
  induction d with
  | zero =>
    intro s hs i
    exact i.elim0
  | succ d ih =>
    intro s hs i
    rw [corner_slice hs (fun y => y i) (continuous_apply i)]
    rw [show d + 1 + 1 = d + 2 from rfl, fac2]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [intervalIntegral.integral_congr (g := fun t => t * (s - t) ^ d / d.factorial)]
      · rw [intervalIntegral.integral_div, beta1]
        field_simp <;> ring
      · intro t ht
        rw [uIcc_of_le hs] at ht
        simp only [Fin.cons_zero]
        rw [corner_const d (s - t) (by linarith [ht.2])]
        ring
    · rw [intervalIntegral.integral_congr (g := fun t => (s - t) ^ (d + 1) / (d + 1).factorial)]
      · rw [intervalIntegral.integral_div, beta0, fac1]
        push_cast
        field_simp <;> ring
      · intro t ht
        rw [uIcc_of_le hs] at ht
        simp only [Fin.cons_succ]
        exact ih (s - t) (by linarith [ht.2]) j

lemma corner_m2 (d : ℕ) : ∀ s : ℝ, 0 ≤ s → ∀ i j : Fin d,
    ∫ y in corner d s, y i * y j =
      (if i = j then 2 else 1) * s ^ (d + 2) / (d + 2).factorial := by
  induction d with
  | zero =>
    intro s hs i
    exact i.elim0
  | succ d ih =>
    intro s hs i j
    rw [corner_slice hs (fun y => y i * y j) (by fun_prop)]
    rw [show d + 1 + 2 = d + 3 from rfl, fac3]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · rw [intervalIntegral.integral_congr (g := fun t => t ^ 2 * (s - t) ^ d / d.factorial)]
      · rw [intervalIntegral.integral_div, beta2]
        simp only [if_true]
        field_simp <;> ring
      · intro t ht
        rw [uIcc_of_le hs] at ht
        simp only [Fin.cons_zero]
        rw [corner_const d (s - t) (by linarith [ht.2])]
        ring
    · rw [intervalIntegral.integral_congr
        (g := fun t => t * (s - t) ^ (d + 1) / (d + 1).factorial)]
      · rw [intervalIntegral.integral_div, beta1, fac1]
        rw [if_neg (Fin.succ_ne_zero j').symm]
        push_cast
        field_simp <;> ring
      · intro t ht
        rw [uIcc_of_le hs] at ht
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [integral_const_mul, corner_m1 d (s - t) (by linarith [ht.2]) j']
        ring
    · rw [intervalIntegral.integral_congr
        (g := fun t => t * (s - t) ^ (d + 1) / (d + 1).factorial)]
      · rw [intervalIntegral.integral_div, beta1, fac1]
        rw [if_neg (Fin.succ_ne_zero i')]
        push_cast
        field_simp <;> ring
      · intro t ht
        rw [uIcc_of_le hs] at ht
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [integral_mul_const, corner_m1 d (s - t) (by linarith [ht.2]) i']
        ring
    · rw [intervalIntegral.integral_congr (g := fun t =>
          (if i' = j' then 2 else 1) * ((s - t) ^ (d + 2) / (d + 2).factorial))]
      · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, beta0, fac2]
        have : (Fin.succ i' = Fin.succ j') ↔ (i' = j') := Fin.succ_inj
        simp only [this]
        push_cast
        field_simp <;> ring
      · intro t ht
        rw [uIcc_of_le hs] at ht
        simp only [Fin.cons_succ]
        rw [ih (s - t) (by linarith [ht.2]) i' j']
        ring


/-! ## B: simplices as affine images of the corner simplex -/

lemma intOn_corner {d : ℕ} (f : Point d → ℝ) (hf : Continuous f) :
    IntegrableOn f (corner d 1) :=
  hf.continuousOn.integrableOn_compact (corner_compact d 1)

lemma corner_vol (d : ℕ) : volume (corner d 1) = ENNReal.ofReal (1 / d.factorial) := by
  have h := corner_m0 d 1 zero_le_one
  rw [setIntegral_const, smul_eq_mul, mul_one, one_pow, Measure.real] at h
  rw [← h, ENNReal.ofReal_toReal]
  exact (corner_compact d 1).measure_lt_top.ne

lemma corner_lin1 {d : ℕ} (a : ℝ) (α : Fin d → ℝ) :
    ∫ t in corner d 1, (a + ∑ i, t i * α i) =
      a / d.factorial + (∑ i, α i) / (d + 1).factorial := by
  rw [integral_add (intOn_corner _ continuous_const) (intOn_corner _ (by fun_prop)),
    integral_finset_sum _ (fun i _ => intOn_corner _ (by fun_prop))]
  have h0 := corner_m0 d 1 zero_le_one
  rw [one_pow] at h0
  have e0 : ∫ t in corner d 1, a = a / d.factorial := by
    rw [show (fun _ : Point d => a) = fun _ => a * 1 from by funext; ring, integral_const_mul, h0]
    ring
  rw [e0, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, corner_m1 d 1 zero_le_one i, one_pow]
  ring

lemma corner_quad {d : ℕ} (a b : ℝ) (α β : Fin d → ℝ) :
    ∫ t in corner d 1, (a + ∑ i, t i * α i) * (b + ∑ i, t i * β i) =
      a * b / d.factorial + (a * ∑ i, β i + b * ∑ i, α i) / (d + 1).factorial +
        ((∑ i, α i) * (∑ i, β i) + ∑ i, α i * β i) / (d + 2).factorial := by
  have expand : ∀ t : Point d, (a + ∑ i, t i * α i) * (b + ∑ i, t i * β i) =
      (a * b + (a * ∑ i, t i * β i + b * ∑ i, t i * α i)) +
        ∑ i, ∑ j, (t i * α i) * (t j * β j) := by
    intro t
    rw [← Finset.sum_mul_sum]
    ring
  simp_rw [expand]
  have i1 : ∫ t in corner d 1, ((a * b + (a * ∑ i, t i * β i + b * ∑ i, t i * α i)) +
      ∑ i, ∑ j, (t i * α i) * (t j * β j)) =
      (∫ t in corner d 1, (a * b + (a * ∑ i, t i * β i + b * ∑ i, t i * α i))) +
      (∫ t in corner d 1, ∑ i, ∑ j, (t i * α i) * (t j * β j)) :=
    by apply integral_add <;> exact intOn_corner _ (by fun_prop)
  have i2 : ∫ t in corner d 1, (a * b + (a * ∑ i, t i * β i + b * ∑ i, t i * α i)) =
      (∫ t in corner d 1, a * b) + (∫ t in corner d 1, (a * ∑ i, t i * β i + b * ∑ i, t i * α i)) :=
    by apply integral_add <;> exact intOn_corner _ (by fun_prop)
  have i3 : ∫ t in corner d 1, (a * ∑ i, t i * β i + b * ∑ i, t i * α i) =
      (∫ t in corner d 1, a * ∑ i, t i * β i) + (∫ t in corner d 1, b * ∑ i, t i * α i) :=
    by apply integral_add <;> exact intOn_corner _ (by fun_prop)
  have i4 : ∀ (c : ℝ) (γ : Fin d → ℝ), ∫ t in corner d 1, c * ∑ i, t i * γ i =
      c * ∑ i, ∫ t in corner d 1, t i * γ i := by
    intro c γ
    rw [integral_const_mul, integral_finset_sum _ (fun i _ => intOn_corner _ (by fun_prop))]
  have i5 : ∫ t in corner d 1, ∑ i, ∑ j, (t i * α i) * (t j * β j) =
      ∑ i, ∑ j, ∫ t in corner d 1, (t i * α i) * (t j * β j) := by
    rw [integral_finset_sum _ (fun i _ => intOn_corner _ (by fun_prop))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ (fun j _ => intOn_corner _ (by fun_prop))]
  rw [i1, i2, i3, i4, i4, i5]
  have h0 := corner_m0 d 1 zero_le_one
  rw [one_pow] at h0
  have e0 : ∫ t in corner d 1, a * b = a * b / d.factorial := by
    rw [show (fun _ : Point d => a * b) = fun _ => (a * b) * 1 from by funext; ring,
      integral_const_mul, h0]
    ring
  have e1 : ∀ γ : Fin d → ℝ, ∑ i, ∫ t in corner d 1, t i * γ i =
      (∑ i, γ i) / (d + 1).factorial := by
    intro γ
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, corner_m1 d 1 zero_le_one i, one_pow]
    ring
  have e2 : ∑ i, ∑ j, ∫ t in corner d 1, (t i * α i) * (t j * β j) =
      ((∑ i, α i) * (∑ i, β i) + ∑ i, α i * β i) / (d + 2).factorial := by
    have : ∀ i j, ∫ t in corner d 1, (t i * α i) * (t j * β j) =
        (α i * β j) * (if i = j then 2 else 1) / (d + 2).factorial := by
      intro i j
      rw [show (fun t : Point d => (t i * α i) * (t j * β j)) =
          fun t => (α i * β j) * (t i * t j) from by funext t; ring,
        integral_const_mul, corner_m2 d 1 zero_le_one i j, one_pow]
      ring
    simp_rw [this, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ∀ j, α i * β j * (if i = j then (2:ℝ) else 1) =
        α i * β j + (if i = j then α i * β j else 0) := by
      intro j
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  rw [e0, e1, e1, e2]
  ring

variable {d : ℕ}

/-- edge matrix -/
def Mv (v : Vertices d) : Matrix (Fin d) (Fin d) ℝ := fun i j => v i.succ j - v 0 j

noncomputable def Lv (v : Vertices d) : Point d →ₗ[ℝ] Point d := Matrix.toLin' (Mv v).transpose

lemma Lv_apply (v : Vertices d) (t : Point d) (j : Fin d) :
    Lv v t j = ∑ i, t i * (v i.succ j - v 0 j) := by
  simp [Lv, Matrix.mulVec, dotProduct, Mv, Matrix.transpose_apply, mul_comm]

lemma det_Lv (v : Vertices d) : LinearMap.det (Lv v) = Matrix.det (Mv v) := by
  rw [Lv, LinearMap.det_toLin', Matrix.det_transpose]

lemma corner_convex (d : ℕ) : Convex ℝ (corner d 1) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 i; have := hy.1 i; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

lemma simplex_eq_image (v : Vertices d) :
    simplex v = (fun t => v 0 + Lv v t) '' corner d 1 := by
  apply Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨k, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) k
      · refine ⟨0, ⟨fun _ => le_refl 0, by simp⟩, ?_⟩
        simp
      · refine ⟨Pi.single i 1, ⟨fun j => ?_, ?_⟩, ?_⟩
        · by_cases h : j = i
          · subst h; simp
          · simp [h]
        · simp
        · funext j
          simp only [Pi.add_apply, Lv_apply]
          simp [Pi.single_apply]
    · have : (fun t => v 0 + Lv v t) '' corner d 1 =
          (AffineMap.const ℝ (Point d) (v 0) + (Lv v).toAffineMap) '' corner d 1 := by
        rfl
      rw [this]
      exact (corner_convex d).affine_image _
  · rintro _ ⟨t, ht, rfl⟩
    let w : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ i, t i) t
    have hw : (∑ k, w k • v k) = v 0 + Lv v t := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, w,
        Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Lv_apply]
      simp only [mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]
      ring
    show v 0 + Lv v t ∈ simplex v
    rw [← hw]
    apply (convex_convexHull ℝ _).sum_mem
    · intro k _
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [w, Fin.cons_zero]; linarith [ht.2]
      · simp only [w, Fin.cons_succ]; exact ht.1 i
    · simp [w, Fin.sum_univ_succ]
    · intro k _
      exact subset_convexHull ℝ _ ⟨k, rfl⟩

lemma simplex_volume (v : Vertices d) :
    volume (simplex v) = ENNReal.ofReal (simplexVolume v) := by
  rw [simplex_eq_image]
  have : (fun t => v 0 + Lv v t) '' corner d 1 = (fun x => v 0 + x) '' (Lv v '' corner d 1) := by
    rw [image_image]
  rw [this, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, corner_vol, det_Lv,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [simplexVolume, one_div, div_eq_mul_inv]
  rfl

lemma simplex_compact (v : Vertices d) : IsCompact (simplex v) := by
  unfold simplex
  exact (Set.finite_range v).isCompact_convexHull ℝ

lemma simplex_meas (v : Vertices d) : MeasurableSet (simplex v) :=
  (simplex_compact v).isClosed.measurableSet

lemma simplex_integral (v : Vertices d) (g : Point d → ℝ) :
    ∫ x in simplex v, g x =
      |Matrix.det (Mv v)| * ∫ t in corner d 1, g (v 0 + Lv v t) := by
  by_cases hdet : Matrix.det (Mv v) = 0
  · have h0 : volume (simplex v) = 0 := by
      rw [simplex_volume, simplexVolume]
      simp [show (fun i j : Fin d => v i.succ j - v 0 j) = Mv v from rfl, hdet]
    rw [setIntegral_measure_zero _ h0, hdet]
    simp
  · rw [simplex_eq_image]
    have hinj : Function.Injective (Lv v) := by
      have : LinearMap.det (Lv v) ≠ 0 := by rwa [det_Lv]
      exact (LinearMap.equivOfDetNeZero (Lv v) this).injective
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume (corner_meas d 1)
      (f' := fun _ => LinearMap.toContinuousLinearMap (Lv v))]
    · simp only [smul_eq_mul]
      rw [integral_const_mul]
      congr 2
      simp [LinearMap.det_toContinuousLinearMap, det_Lv]
    · intro t _
      exact ((LinearMap.toContinuousLinearMap (Lv v)).hasFDerivAt.const_add (v 0)).hasFDerivWithinAt
    · intro x _ y _ hxy
      exact hinj (add_left_cancel hxy)

lemma simplexVolume_eq (v : Vertices d) :
    simplexVolume v = |Matrix.det (Mv v)| / d.factorial := rfl

lemma simplex_m1 (v : Vertices d) (j : Fin d) :
    ∫ x in simplex v, x j = simplexVolume v * coordinateSum v j / (d + 1) := by
  rw [simplex_integral]
  have : ∀ t : Point d, (v 0 + Lv v t) j = v 0 j + ∑ i, t i * (v i.succ j - v 0 j) := by
    intro t; simp [Lv_apply]
  simp_rw [this]
  rw [corner_lin1, simplexVolume_eq, coordinateSum, Fin.sum_univ_succ, Finset.sum_sub_distrib,
    Nat.factorial_succ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

lemma simplex_m2 (v : Vertices d) (j k : Fin d) :
    ∫ x in simplex v, x j * x k = simplexVolume v *
      (coordinateSum v j * coordinateSum v k + ∑ l, v l j * v l k) /
        (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
  rw [simplex_integral]
  have : ∀ t : Point d, (v 0 + Lv v t) j * (v 0 + Lv v t) k =
      (v 0 j + ∑ i, t i * (v i.succ j - v 0 j)) * (v 0 k + ∑ i, t i * (v i.succ k - v 0 k)) := by
    intro t; simp [Lv_apply]
  simp_rw [this]
  rw [corner_quad, simplexVolume_eq, coordinateSum, coordinateSum, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hl : ∑ i : Fin d, v i.succ j * v i.succ k =
      ∑ i : Fin d, ((v i.succ j - v 0 j) * (v i.succ k - v 0 k)) +
        v 0 j * ∑ i : Fin d, (v i.succ k - v 0 k) + v 0 k * ∑ i : Fin d, (v i.succ j - v 0 j) +
          d * (v 0 j * v 0 k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [show (d : ℝ) * (v 0 j * v 0 k) = ∑ _i : Fin d, v 0 j * v 0 k by simp]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hs : ∀ m : Fin d, ∑ i : Fin d, v i.succ m = ∑ i : Fin d, (v i.succ m - v 0 m) + d * v 0 m := by
    intro m
    rw [Finset.sum_sub_distrib]
    simp
  rw [hl, hs j, hs k]
  rw [Nat.factorial_succ (d + 1), Nat.factorial_succ d]
  push_cast
  field_simp
  ring


/-! ## C: every box polytope is a union of simplices with null overlaps -/

/-- the affine function `y ↦ f.2 + Σ f.1 j * y j` -/
def ev {d : ℕ} (f : (Fin d → ℝ) × ℝ) (y : Fin d → ℝ) : ℝ := f.2 + ∑ j, f.1 j * y j

lemma ev_sub {d : ℕ} (f g : (Fin d → ℝ) × ℝ) (y : Fin d → ℝ) :
    ev (f - g) y = ev f y - ev g y := by
  simp only [ev, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

lemma ev_smul {d : ℕ} (r : ℝ) (f : (Fin d → ℝ) × ℝ) (y : Fin d → ℝ) :
    ev (r • f) y = r * ev f y := by
  simp only [ev, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, mul_assoc]

lemma ev_const {d : ℕ} (a : ℝ) (y : Fin d → ℝ) : ev ((0 : Fin d → ℝ), a) y = a := by
  simp [ev]

lemma ev_cont {d : ℕ} (f : (Fin d → ℝ) × ℝ) : Continuous (ev f) := by
  unfold ev
  fun_prop

lemma ev_comb {d : ℕ} (f : (Fin d → ℝ) × ℝ) (y z : Fin d → ℝ) (a b : ℝ) (hab : a + b = 1) :
    ev f (a • y + b • z) = a * ev f y + b * ev f z := by
  have h1 : ∑ j, f.1 j * (a * y j + b * z j) = a * ∑ j, f.1 j * y j + b * ∑ j, f.1 j * z j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [ev, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1]
  linear_combination (-f.2) * hab

lemma ev_bary {d n : ℕ} (f : (Fin d → ℝ) × ℝ) (c : Fin n → ℝ) (w : Fin n → Point d)
    (hc : ∑ k, c k = 1) : ev f (∑ k, c k • w k) = ∑ k, c k * ev f (w k) := by
  simp only [ev, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hc, one_mul]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- drop the first coefficient -/
def rest {d : ℕ} (c : (Fin (d + 1) → ℝ) × ℝ) : (Fin d → ℝ) × ℝ := (Fin.tail c.1, c.2)

lemma ev_split {d : ℕ} (c : (Fin (d + 1) → ℝ) × ℝ) (x : Fin (d + 1) → ℝ) :
    ev c x = c.1 0 * x 0 + ev (rest c) (Fin.tail x) := by
  simp only [ev, rest, Fin.sum_univ_succ, Fin.tail]
  ring

/-- the bound on the first coordinate given by a constraint -/
noncomputable def hc {d : ℕ} (c : (Fin (d + 1) → ℝ) × ℝ) : (Fin d → ℝ) × ℝ :=
  (-(c.1 0)⁻¹) • rest c

lemma ev_hc_aux {d : ℕ} (c : (Fin (d + 1) → ℝ) × ℝ) (hne : c.1 0 ≠ 0) (x : Fin (d + 1) → ℝ) :
    ev c x = c.1 0 * (x 0 - ev (hc c) (Fin.tail x)) := by
  rw [ev_split, hc, ev_smul]
  have h1 : c.1 0 * (c.1 0)⁻¹ = 1 := mul_inv_cancel₀ hne
  linear_combination (-(ev (rest c) (Fin.tail x))) * h1

lemma low_iff {d : ℕ} (c : (Fin (d + 1) → ℝ) × ℝ) (h : c.1 0 < 0) (x : Fin (d + 1) → ℝ) :
    ev c x ≤ 0 ↔ ev (hc c) (Fin.tail x) ≤ x 0 := by
  rw [ev_hc_aux c h.ne]
  constructor
  · intro h2
    by_contra h3
    have : 0 < c.1 0 * (x 0 - ev (hc c) (Fin.tail x)) := mul_pos_of_neg_of_neg h (by linarith)
    linarith
  · intro h2
    exact mul_nonpos_of_nonpos_of_nonneg h.le (by linarith)

lemma up_iff {d : ℕ} (c : (Fin (d + 1) → ℝ) × ℝ) (h : 0 < c.1 0) (x : Fin (d + 1) → ℝ) :
    ev c x ≤ 0 ↔ x 0 ≤ ev (hc c) (Fin.tail x) := by
  rw [ev_hc_aux c h.ne']
  constructor
  · intro h2
    by_contra h3
    have : 0 < c.1 0 * (x 0 - ev (hc c) (Fin.tail x)) := mul_pos h (by linarith)
    linarith
  · intro h2
    exact mul_nonpos_of_nonneg_of_nonpos h.le (by linarith)

/-- finite unions of simplices with null pairwise overlaps -/
def Tri (d : ℕ) (S : Set (Point d)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → Vertices d), S = ⋃ i, simplex (v i) ∧
    Pairwise fun i j => volume (simplex (v i) ∩ simplex (v j)) = 0

lemma tri_iUnion {d : ℕ} {κ : Type} [Fintype κ] (S : κ → Set (Point d)) (h : ∀ k, Tri d (S k))
    (hd : Pairwise fun k k' => volume (S k ∩ S k') = 0) : Tri d (⋃ k, S k) := by
  choose ι hι v hv using h
  letI : ∀ k, Fintype (ι k) := hι
  refine ⟨Σ k, ι k, inferInstance, fun p => v p.1 p.2, ?_, ?_⟩
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      rw [(hv k).1] at hk
      obtain ⟨i, hi⟩ := mem_iUnion.1 hk
      exact ⟨⟨k, i⟩, hi⟩
    · rintro ⟨⟨k, i⟩, hi⟩
      refine ⟨k, ?_⟩
      rw [(hv k).1]
      exact mem_iUnion.2 ⟨i, hi⟩
  · rintro ⟨k, i⟩ ⟨k', i'⟩ hne
    by_cases hk : k = k'
    · subst hk
      have : i ≠ i' := fun h => hne (by rw [h])
      exact (hv k).2 this
    · apply measure_mono_null _ (hd hk)
      apply inter_subset_inter
      · rw [(hv k).1]
        exact subset_iUnion (fun i => simplex (v k i)) i
      · rw [(hv k').1]
        exact subset_iUnion (fun i => simplex (v k' i)) i'

lemma tri_zero (S : Set (Point 0)) : Tri 0 S := by
  by_cases h : S = ∅
  · refine ⟨Empty, inferInstance, Empty.elim, ?_, fun i => i.elim⟩
    rw [h]
    ext x
    simp
  · obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 h
    refine ⟨Unit, inferInstance, fun _ _ => y, ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    ext x
    have hx : x = y := Subsingleton.elim x y
    constructor
    · intro _
      refine mem_iUnion.2 ⟨(), ?_⟩
      rw [hx]
      exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · intro _
      rw [hx]
      exact hy

lemma cyl_null {d : ℕ} {N : Set (Point d)} (hN : volume N = 0) :
    volume {x : Point (d + 1) | Fin.tail x ∈ N} = 0 := by
  have hs : {x : Point (d + 1) | Fin.tail x ∈ N} = eqv d ⁻¹' (univ ×ˢ N) := by
    ext x
    simp [eqv_apply]
  rw [hs, (eqv_mp d).measure_preimage_equiv, Measure.prod_prod, hN, mul_zero]

lemma graph_null {d : ℕ} (g : Point d → ℝ) (hg : Continuous g) :
    volume {x : Point (d + 1) | x 0 = g (Fin.tail x)} = 0 := by
  have hs : {x : Point (d + 1) | x 0 = g (Fin.tail x)} = eqv d ⁻¹' {p | p.1 = g p.2} := by
    ext x
    simp [eqv_apply]
  have hmeas : MeasurableSet {p : ℝ × Point d | p.1 = g p.2} :=
    measurableSet_eq_fun measurable_fst (hg.measurable.comp measurable_snd)
  rw [hs, (eqv_mp d).measure_preimage_equiv,
    Measure.prod_apply_symm (s := {p : ℝ × Point d | p.1 = g p.2}) hmeas]
  have : ∀ y : Point d, (fun x : ℝ => (x, y)) ⁻¹' {p : ℝ × Point d | p.1 = g p.2} = {g y} := by
    intro y
    ext x
    simp
  simp_rw [this, Real.volume_singleton, lintegral_zero]

lemma hyper_null {d : ℕ} (φ : Point d →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (c : ℝ) :
    volume {y : Point d | φ y = c} = 0 := by
  by_cases h : ∃ y0, φ y0 = c
  · obtain ⟨y0, hy0⟩ := h
    have hs : {y : Point d | φ y = c} =
        ((AffineSubspace.mk' y0 (LinearMap.ker φ) : AffineSubspace ℝ (Point d)) : Set (Point d)) := by
      ext y
      simp only [mem_setOf_eq, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        LinearMap.mem_ker, map_sub, hy0, sub_eq_zero]
    rw [hs]
    apply Measure.addHaar_affineSubspace
    intro htop
    apply hφ
    have := congrArg AffineSubspace.direction htop
    rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at this
    exact LinearMap.ker_eq_top.1 this
  · have : {y : Point d | φ y = c} = ∅ := by
      ext y
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun hy => h ⟨y, hy⟩
    rw [this, measure_empty]

lemma ev_eq_null {d : ℕ} {f g : (Fin d → ℝ) × ℝ} (hfg : f ≠ g) :
    volume {y : Point d | ev f y = ev g y} = 0 := by
  by_cases h1 : f.1 = g.1
  · have h2 : f.2 ≠ g.2 := fun h => hfg (Prod.ext h1 h)
    have : {y : Point d | ev f y = ev g y} = ∅ := by
      ext y
      simp only [ev, h1, mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro h
      exact h2 (by linarith)
    rw [this, measure_empty]
  · obtain ⟨j0, hj0⟩ := Function.ne_iff.1 h1
    let φ : Point d →ₗ[ℝ] ℝ :=
      { toFun := fun y => ∑ j, (f.1 j - g.1 j) * y j
        map_add' := fun y z => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r y => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring }
    have hφ : φ ≠ 0 := by
      intro h
      have := LinearMap.congr_fun h (Pi.single j0 1)
      simp [φ, Pi.single_apply] at this
      exact hj0 (by linarith)
    have hset : {y : Point d | ev f y = ev g y} = {y | φ y = g.2 - f.2} := by
      ext y
      simp only [mem_setOf_eq, ev, φ, LinearMap.coe_mk, AddHom.coe_mk, sub_mul,
        Finset.sum_sub_distrib]
      constructor <;> intro h <;> linarith
    rw [hset]
    exact hyper_null φ hφ _

/-- the region between two affine graphs over `Q` -/
def prism {d : ℕ} (Q : Set (Point d)) (l u : (Fin d → ℝ) × ℝ) : Set (Point (d + 1)) :=
  {x | Fin.tail x ∈ Q ∧ ev l (Fin.tail x) ≤ x 0 ∧ x 0 ≤ ev u (Fin.tail x)}

lemma tail_comb {d : ℕ} (x y : Point (d + 1)) (a b : ℝ) :
    Fin.tail (a • x + b • y) = a • Fin.tail x + b • Fin.tail y := rfl

lemma prism_convex {d : ℕ} (Q : Set (Point d)) (hQ : Convex ℝ Q) (l u : (Fin d → ℝ) × ℝ) :
    Convex ℝ (prism Q l u) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · rw [tail_comb]
    exact hQ hx.1 hy.1 ha hb hab
  · rw [tail_comb, ev_comb _ _ _ _ _ hab]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb]
  · rw [tail_comb, ev_comb _ _ _ _ _ hab]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2 hb]

lemma simplex_bary {d : ℕ} (w : Vertices d) {y : Point d} (hy : y ∈ simplex w) :
    ∃ c : Fin (d + 1) → ℝ, (∀ k, 0 ≤ c k) ∧ ∑ k, c k = 1 ∧ y = ∑ k, c k • w k := by
  revert y
  show simplex w ⊆ {y | ∃ c : Fin (d + 1) → ℝ, (∀ k, 0 ≤ c k) ∧ ∑ k, c k = 1 ∧
    y = ∑ k, c k • w k}
  apply convexHull_min
  · rintro _ ⟨k, rfl⟩
    refine ⟨Pi.single k 1, fun j => ?_, by simp, by simp [Pi.single_apply]⟩
    by_cases h : j = k
    · subst h
      simp
    · simp [Pi.single_apply, h]
  · rintro _ ⟨c, hc0, hc1, rfl⟩ _ ⟨c', hc0', hc1', rfl⟩ a b ha hb hab
    refine ⟨a • c + b • c', fun k => ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hc0 k
      have := hc0' k
      positivity
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hc1, hc1']
      linarith
    · simp only [Finset.smul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib]

/-! ### the staircase dissection of a prism over a simplex -/

/-- lift of a vertex to the graph of `f` -/
def bt {d : ℕ} (w : Vertices d) (f : (Fin d → ℝ) × ℝ) (i : Fin (d + 1)) : Point (d + 1) :=
  Fin.cons (ev f (w i)) (w i)

/-- the `k`-th simplex of the staircase: `b_0 … b_k, c_k … c_d` -/
def sV {d : ℕ} (w : Vertices d) (l u : (Fin d → ℝ) × ℝ) (k : Fin (d + 1)) : Vertices (d + 1) :=
  fun m => if h : (m : ℕ) ≤ k then bt w l ⟨m, by have := k.isLt; omega⟩
    else bt w u ⟨m - 1, by have := m.isLt; omega⟩

lemma sV_bot {d : ℕ} (w : Vertices d) (l u : (Fin d → ℝ) × ℝ) (k i : Fin (d + 1))
    (hik : (i : ℕ) ≤ k) : bt w l i ∈ simplex (sV w l u k) := by
  refine subset_convexHull ℝ _ ⟨⟨i, by have := i.isLt; omega⟩, ?_⟩
  simp [sV, hik]

lemma sV_top {d : ℕ} (w : Vertices d) (l u : (Fin d → ℝ) × ℝ) (k i : Fin (d + 1))
    (hik : (k : ℕ) ≤ i) : bt w u i ∈ simplex (sV w l u k) := by
  refine subset_convexHull ℝ _ ⟨⟨i + 1, by have := i.isLt; omega⟩, ?_⟩
  have h : ¬ ((i : ℕ) + 1 ≤ k) := by omega
  simp [sV, h]

lemma sV_cases {d : ℕ} (w : Vertices d) (l u : (Fin d → ℝ) × ℝ) (k : Fin (d + 1))
    (m : Fin (d + 2)) :
    (∃ i : Fin (d + 1), (i : ℕ) ≤ k ∧ sV w l u k m = bt w l i) ∨
      (∃ i : Fin (d + 1), (k : ℕ) ≤ i ∧ sV w l u k m = bt w u i) := by
  by_cases h : (m : ℕ) ≤ k
  · left
    exact ⟨⟨m, by have := k.isLt; omega⟩, h, by simp [sV, h]⟩
  · right
    refine ⟨⟨m - 1, by have := m.isLt; omega⟩, ?_, by simp [sV, h]⟩
    show (k : ℕ) ≤ (m : ℕ) - 1
    omega

lemma bt_tail {d : ℕ} (w : Vertices d) (f : (Fin d → ℝ) × ℝ) (i : Fin (d + 1)) :
    Fin.tail (bt w f i) = w i := Fin.tail_cons _ _

lemma bt_zero {d : ℕ} (w : Vertices d) (f : (Fin d → ℝ) × ℝ) (i : Fin (d + 1)) :
    bt w f i 0 = ev f (w i) := Fin.cons_zero _ _

lemma stair_sub {d : ℕ} (w : Vertices d) (l u : (Fin d → ℝ) × ℝ)
    (hlu : ∀ y ∈ simplex w, ev l y ≤ ev u y) (k : Fin (d + 1)) :
    simplex (sV w l u k) ⊆ prism (simplex w) l u := by
  apply convexHull_min _ (prism_convex _ (convex_convexHull ℝ _) l u)
  rintro _ ⟨m, rfl⟩
  have hw : ∀ i, w i ∈ simplex w := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  rcases sV_cases w l u k m with ⟨i, _, hi⟩ | ⟨i, _, hi⟩ <;> rw [hi] <;>
    refine ⟨by rw [bt_tail]; exact hw i, ?_, ?_⟩ <;> rw [bt_tail, bt_zero]
  · exact hlu _ (hw i)
  · exact hlu _ (hw i)

lemma stair_cover {d : ℕ} (w : Vertices d) (l u : (Fin d → ℝ) × ℝ)
    (hlu : ∀ y ∈ simplex w, ev l y ≤ ev u y) :
    prism (simplex w) l u ⊆ ⋃ k, simplex (sV w l u k) := by
  intro x hx
  obtain ⟨hy, hlo, hhi⟩ := hx
  obtain ⟨c, hc0, hc1, hyc⟩ := simplex_bary w hy
  set L : Fin (d + 1) → ℝ := fun i => ev l (w i) with hL
  set U : Fin (d + 1) → ℝ := fun i => ev u (w i) with hU
  have hLU : ∀ i, L i ≤ U i := fun i => hlu _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  let G : ℕ → ℝ := fun j => ∑ i : Fin (d + 1), c i * (if (i : ℕ) < j then L i else U i)
  have hG0 : G 0 = ev u (Fin.tail x) := by
    rw [hyc, ev_bary _ _ _ hc1]
    simp [G, U]
  have hGd : G (d + 1) = ev l (Fin.tail x) := by
    show ∑ i : Fin (d + 1), c i * (if (i : ℕ) < d + 1 then L i else U i) = _
    rw [hyc, ev_bary _ _ _ hc1]
    exact Finset.sum_congr rfl fun i _ => by rw [if_pos i.isLt]
  have hstep : ∀ (j : ℕ) (hj : j < d + 1),
      G j = G (j + 1) + c ⟨j, hj⟩ * (U ⟨j, hj⟩ - L ⟨j, hj⟩) := by
    intro j hj
    have : G j - G (j + 1) = c ⟨j, hj⟩ * (U ⟨j, hj⟩ - L ⟨j, hj⟩) := by
      simp only [G]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp only [Fin.val_mk, lt_irrefl, if_false, lt_add_one, if_true]
        ring
      · intro i _ hi
        have hi' : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
        by_cases h1 : (i : ℕ) < j
        · rw [if_pos h1, if_pos (by omega)]
          ring
        · rw [if_neg h1, if_neg (by omega)]
          ring
      · intro h
        exact absurd (Finset.mem_univ _) h
    linarith
  have hex : ∃ j, G (j + 1) ≤ x 0 := ⟨d, by rw [hGd]; exact hlo⟩
  let k0 := Nat.find hex
  have hk0d : k0 ≤ d := Nat.find_min' hex (by rw [hGd]; exact hlo)
  have hk1 : G (k0 + 1) ≤ x 0 := Nat.find_spec hex
  have hk2 : x 0 ≤ G k0 := by
    rcases Nat.eq_zero_or_pos k0 with h | h
    · rw [h, hG0]
      exact hhi
    · have := Nat.find_min hex (show k0 - 1 < k0 by omega)
      rw [show k0 - 1 + 1 = k0 by omega] at this
      exact le_of_lt (not_le.1 this)
  have hk0lt : k0 < d + 1 := by omega
  let k : Fin (d + 1) := ⟨k0, hk0lt⟩
  have hsk := hstep k0 hk0lt
  obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      x 0 = G (k0 + 1) + θ * (c k * (U k - L k)) := by
    by_cases hz : c k * (U k - L k) = 0
    · refine ⟨0, le_refl _, zero_le_one, ?_⟩
      have : G k0 = G (k0 + 1) := by rw [hsk]; simp only [k] at hz; rw [hz, add_zero]
      rw [zero_mul, add_zero]
      linarith
    · have hpos : 0 < c k * (U k - L k) :=
        lt_of_le_of_ne (mul_nonneg (hc0 k) (sub_nonneg.2 (hLU k))) (Ne.symm hz)
      have hsk' : G k0 = G (k0 + 1) + c k * (U k - L k) := hsk
      refine ⟨(x 0 - G (k0 + 1)) / (c k * (U k - L k)), div_nonneg (by linarith) hpos.le,
        (div_le_one hpos).2 (by linarith), ?_⟩
      rw [div_mul_cancel₀ _ hz]
      ring
  let z : Fin (d + 1) → Point (d + 1) := fun i =>
    if (i : ℕ) < k0 then bt w l i
    else if (i : ℕ) = k0 then (1 - θ) • bt w l i + θ • bt w u i else bt w u i
  have hz : ∀ i, z i ∈ simplex (sV w l u k) := by
    intro i
    simp only [z]
    split_ifs with h1 h2
    · exact sV_bot w l u k i (by show (i : ℕ) ≤ k0; omega)
    · exact (convex_convexHull ℝ _) (sV_bot w l u k i (by show (i : ℕ) ≤ k0; omega))
        (sV_top w l u k i (by show k0 ≤ (i : ℕ); omega)) (by linarith) hθ0 (by ring)
    · exact sV_top w l u k i (by show k0 ≤ (i : ℕ); omega)
  have hxz : x = ∑ i, c i • z i := by
    funext m
    refine Fin.cases ?_ (fun j => ?_) m
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ i : Fin (d + 1), c i * z i 0 =
          c i * (if (i : ℕ) < k0 + 1 then L i else U i) +
            (if i = k then θ * (c k * (U k - L k)) else 0) := by
        intro i
        have hik : i = k ↔ (i : ℕ) = k0 := Fin.ext_iff
        simp only [z]
        by_cases h1 : (i : ℕ) < k0
        · rw [if_pos h1, if_pos (by omega), if_neg (by rw [hik]; omega), bt_zero]
          ring
        · by_cases h2 : (i : ℕ) = k0
          · have hik' : i = k := hik.2 h2
            rw [if_neg h1, if_pos h2, if_pos (by omega), if_pos hik']
            subst hik'
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bt_zero]
            ring
          · rw [if_neg h1, if_neg h2, if_neg (by omega), if_neg (by rw [hik]; exact h2), bt_zero]
            ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      linarith
    · have h1 := congrFun hyc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      have hzj : ∀ i, z i j.succ = w i j := by
        intro i
        simp only [z]
        split_ifs
        · exact congrFun (bt_tail w l i) j
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have e1 := congrFun (bt_tail w l i) j
          have e2 := congrFun (bt_tail w u i) j
          simp only [Fin.tail] at e1 e2
          rw [e1, e2]
          ring
        · exact congrFun (bt_tail w u i) j
      simp only [hzj]
      exact h1
  rw [hxz]
  exact mem_iUnion.2 ⟨k, (convex_convexHull ℝ _).sum_mem (fun i _ => hc0 i) hc1 (fun i _ => hz i)⟩

lemma interp {d : ℕ} (w : Vertices d) (hdet : Matrix.det (Mv w) ≠ 0) (val : Fin (d + 1) → ℝ) :
    ∃ ψ : (Fin d → ℝ) × ℝ, ∀ i, ev ψ (w i) = val i := by
  let c : Fin d → ℝ := fun i => val i.succ - val 0
  let α : Fin d → ℝ := Matrix.mulVec (Mv w)⁻¹ c
  have hα : Matrix.mulVec (Mv w) α = c := by
    simp only [α, Matrix.mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
  refine ⟨(α, val 0 - ∑ j, α j * w 0 j), fun i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [ev]
  · have := congrFun hα i
    simp only [Matrix.mulVec, dotProduct, Mv, c] at this
    simp only [ev]
    have h2 : ∑ j, α j * w i.succ j = ∑ j, α j * w 0 j + (val i.succ - val 0) := by
      rw [← this, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith

lemma stair_null {d : ℕ} (w : Vertices d) (l u : (Fin d → ℝ) × ℝ)
    (hlu : ∀ y ∈ simplex w, ev l y ≤ ev u y) (k k' : Fin (d + 1)) (hkk : k < k') :
    volume (simplex (sV w l u k) ∩ simplex (sV w l u k')) = 0 := by
  by_cases hdet : Matrix.det (Mv w) = 0
  · have h0 : volume (simplex w) = 0 := by
      rw [simplex_volume, simplexVolume]
      simp [show (fun i j : Fin d => w i.succ j - w 0 j) = Mv w from rfl, hdet]
    apply measure_mono_null _ (cyl_null h0)
    intro x hx
    exact (stair_sub w l u hlu k hx.1).1
  · have hLU : ∀ i, ev l (w i) ≤ ev u (w i) := fun i => hlu _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
    obtain ⟨ψ, hψ⟩ := interp w hdet (fun i => if (i : ℕ) ≤ k then ev l (w i) else ev u (w i))
    have hconv1 : Convex ℝ {x : Point (d + 1) | ev ψ (Fin.tail x) ≤ x 0} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_setOf_eq] at hx hy ⊢
      rw [tail_comb, ev_comb _ _ _ _ _ hab]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
    have hconv2 : Convex ℝ {x : Point (d + 1) | x 0 ≤ ev ψ (Fin.tail x)} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_setOf_eq] at hx hy ⊢
      rw [tail_comb, ev_comb _ _ _ _ _ hab]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
    have hkk' : (k : ℕ) < k' := hkk
    have h1 : simplex (sV w l u k) ⊆ {x : Point (d + 1) | ev ψ (Fin.tail x) ≤ x 0} := by
      apply convexHull_min _ hconv1
      rintro _ ⟨m, rfl⟩
      simp only [mem_setOf_eq]
      rcases sV_cases w l u k m with ⟨i, hi, e⟩ | ⟨i, hi, e⟩ <;> rw [e, bt_tail, bt_zero, hψ]
      · rw [if_pos hi]
      · by_cases h : (i : ℕ) ≤ k
        · rw [if_pos h]; exact hLU i
        · rw [if_neg h]
    have h2 : simplex (sV w l u k') ⊆ {x : Point (d + 1) | x 0 ≤ ev ψ (Fin.tail x)} := by
      apply convexHull_min _ hconv2
      rintro _ ⟨m, rfl⟩
      simp only [mem_setOf_eq]
      rcases sV_cases w l u k' m with ⟨i, hi, e⟩ | ⟨i, hi, e⟩ <;> rw [e, bt_tail, bt_zero, hψ]
      · by_cases h : (i : ℕ) ≤ k
        · rw [if_pos h]
        · rw [if_neg h]; exact hLU i
      · rw [if_neg (by omega)]
    apply measure_mono_null _ (graph_null (ev ψ) (ev_cont ψ))
    intro x hx
    exact le_antisymm (h2 hx.2) (h1 hx.1)

lemma tri_stair {d : ℕ} (w : Vertices d) (l u : (Fin d → ℝ) × ℝ)
    (hlu : ∀ y ∈ simplex w, ev l y ≤ ev u y) : Tri (d + 1) (prism (simplex w) l u) := by
  refine ⟨Fin (d + 1), inferInstance, sV w l u, ?_, ?_⟩
  · apply Subset.antisymm (stair_cover w l u hlu)
    exact iUnion_subset fun k => stair_sub w l u hlu k
  · intro k k' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact stair_null w l u hlu k k' h
    · rw [inter_comm]
      exact stair_null w l u hlu k' k h

lemma tri_prism {d : ℕ} (Q : Set (Point d)) (l u : (Fin d → ℝ) × ℝ) (hQ : Tri d Q)
    (hlu : ∀ y ∈ Q, ev l y ≤ ev u y) : Tri (d + 1) (prism Q l u) := by
  obtain ⟨ι, hι, v, hQv, hv⟩ := hQ
  letI := hι
  have hsub : ∀ i, simplex (v i) ⊆ Q := fun i => by
    rw [hQv]
    exact subset_iUnion (fun i => simplex (v i)) i
  have heq : prism Q l u = ⋃ i, prism (simplex (v i)) l u := by
    ext x
    simp only [prism, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [hQv] at h1
      obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact ⟨i, hi, h2, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      exact ⟨hsub i h1, h2, h3⟩
  rw [heq]
  apply tri_iUnion
  · intro i
    exact tri_stair (v i) l u (fun y hy => hlu y (hsub i hy))
  · intro i j hij
    apply measure_mono_null _ (cyl_null (hv hij))
    intro x hx
    exact ⟨hx.1.1, hx.2.1⟩

/-! ### the slicing induction -/

def PS (d : ℕ) (a b : Point d) (C : Finset ((Fin d → ℝ) × ℝ)) : Set (Point d) :=
  {y | (∀ j, a j ≤ y j ∧ y j ≤ b j) ∧ ∀ c ∈ C, ev c y ≤ 0}

noncomputable def Lows {d : ℕ} (a0 : ℝ) (C : Finset ((Fin (d + 1) → ℝ) × ℝ)) :
    Finset ((Fin d → ℝ) × ℝ) :=
  insert ((0 : Fin d → ℝ), a0) ((C.filter (fun c => c.1 0 < 0)).image hc)

noncomputable def Ups {d : ℕ} (b0 : ℝ) (C : Finset ((Fin (d + 1) → ℝ) × ℝ)) :
    Finset ((Fin d → ℝ) × ℝ) :=
  insert ((0 : Fin d → ℝ), b0) ((C.filter (fun c => 0 < c.1 0)).image hc)

noncomputable def Qc {d : ℕ} (a0 b0 : ℝ) (C : Finset ((Fin (d + 1) → ℝ) × ℝ))
    (p q : (Fin d → ℝ) × ℝ) : Finset ((Fin d → ℝ) × ℝ) :=
  (C.filter (fun c => c.1 0 = 0)).image rest ∪ (Lows a0 C).image (· - p) ∪
    (Ups b0 C).image (q - ·) ∪ {p - q}

lemma mem_Qc_low {d : ℕ} {a0 b0 : ℝ} {C : Finset ((Fin (d + 1) → ℝ) × ℝ)} {p q r}
    (h : r ∈ Lows a0 C) : r - p ∈ Qc a0 b0 C p q :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (· - p) h)))

lemma mem_Qc_up {d : ℕ} {a0 b0 : ℝ} {C : Finset ((Fin (d + 1) → ℝ) × ℝ)} {p q r}
    (h : r ∈ Ups b0 C) : q - r ∈ Qc a0 b0 C p q :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (q - ·) h))

lemma mem_Qc_pq {d : ℕ} {a0 b0 : ℝ} {C : Finset ((Fin (d + 1) → ℝ) × ℝ)} {p q} :
    p - q ∈ Qc a0 b0 C p q :=
  Finset.mem_union_right _ (Finset.mem_singleton_self _)

lemma mem_Qc_zero {d : ℕ} {a0 b0 : ℝ} {C : Finset ((Fin (d + 1) → ℝ) × ℝ)} {p q c}
    (hc : c ∈ C) (h : c.1 0 = 0) : rest c ∈ Qc a0 b0 C p q :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem rest (Finset.mem_filter.2 ⟨hc, h⟩))))

lemma PS_decomp {d : ℕ} (a b : Point (d + 1)) (C : Finset ((Fin (d + 1) → ℝ) × ℝ)) :
    PS (d + 1) a b C = ⋃ pq : (Lows (a 0) C) × (Ups (b 0) C),
      prism (PS d (Fin.tail a) (Fin.tail b) (Qc (a 0) (b 0) C pq.1 pq.2)) pq.1 pq.2 := by
  ext x
  constructor
  · intro hx
    set y := Fin.tail x
    have hlow : ∀ r ∈ Lows (a 0) C, ev r y ≤ x 0 := by
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · rw [ev_const]
        exact (hx.1 0).1
      · obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.1 hr
        rw [Finset.mem_filter] at hcC
        exact (low_iff c hcC.2 x).1 (hx.2 c hcC.1)
    have hup : ∀ r ∈ Ups (b 0) C, x 0 ≤ ev r y := by
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · rw [ev_const]
        exact (hx.1 0).2
      · obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.1 hr
        rw [Finset.mem_filter] at hcC
        exact (up_iff c hcC.2 x).1 (hx.2 c hcC.1)
    obtain ⟨p, hp, hpmax⟩ := (Lows (a 0) C).exists_max_image (fun f => ev f y)
      ⟨_, Finset.mem_insert_self _ _⟩
    obtain ⟨q, hq, hqmin⟩ := (Ups (b 0) C).exists_min_image (fun f => ev f y)
      ⟨_, Finset.mem_insert_self _ _⟩
    refine mem_iUnion.2 ⟨(⟨p, hp⟩, ⟨q, hq⟩), ⟨fun j => hx.1 j.succ, fun c' hc' => ?_⟩,
      hlow p hp, hup q hq⟩
    simp only [Qc, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      Finset.mem_filter] at hc'
    rcases hc' with ((⟨c, ⟨hcC, hc0⟩, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩) | rfl
    · have := hx.2 c hcC
      rw [ev_split, hc0, zero_mul, zero_add] at this
      exact this
    · rw [ev_sub]
      linarith [hpmax r hr]
    · rw [ev_sub]
      linarith [hqmin r hr]
    · rw [ev_sub]
      linarith [hlow p hp, hup q hq]
  · intro hx
    obtain ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hxQ, hpx, hxq⟩ := mem_iUnion.1 hx
    set y := Fin.tail x
    have hcon := hxQ.2
    have hlowp : ∀ r ∈ Lows (a 0) C, ev r y ≤ ev p y := by
      intro r hr
      have := hcon _ (mem_Qc_low (q := q) (b0 := b 0) hr)
      rw [ev_sub] at this
      linarith
    have hupq : ∀ r ∈ Ups (b 0) C, ev q y ≤ ev r y := by
      intro r hr
      have := hcon _ (mem_Qc_up (p := p) (a0 := a 0) hr)
      rw [ev_sub] at this
      linarith
    refine ⟨fun j => ?_, fun c hc => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · constructor
        · have := hlowp _ (Finset.mem_insert_self _ _)
          rw [ev_const] at this
          linarith
        · have := hupq _ (Finset.mem_insert_self _ _)
          rw [ev_const] at this
          linarith
      · exact hxQ.1 j
    · rcases lt_trichotomy (c.1 0) 0 with h | h | h
      · rw [low_iff c h x]
        exact (hlowp _ (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨hc, h⟩, rfl⟩))).trans hpx
      · rw [ev_split, h, zero_mul, zero_add]
        exact hcon _ (mem_Qc_zero hc h)
      · rw [up_iff c h x]
        exact hxq.trans (hupq _ (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨hc, h⟩, rfl⟩)))

theorem tri_PS : ∀ (d : ℕ) (a b : Point d) (C : Finset ((Fin d → ℝ) × ℝ)),
    Tri d (PS d a b C) := by
  intro d
  induction d with
  | zero => intro a b C; exact tri_zero _
  | succ d ih =>
    intro a b C
    rw [PS_decomp]
    apply tri_iUnion
    · rintro ⟨p, q⟩
      apply tri_prism _ _ _ (ih _ _ _)
      intro y hy
      have := hy.2 _ mem_Qc_pq
      rw [ev_sub] at this
      linarith
    · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩ hne
      have key : ∀ x ∈ prism (PS d (Fin.tail a) (Fin.tail b) (Qc (a 0) (b 0) C p q)) p q ∩
          prism (PS d (Fin.tail a) (Fin.tail b) (Qc (a 0) (b 0) C p' q')) p' q',
          ev p (Fin.tail x) = ev p' (Fin.tail x) ∧ ev q (Fin.tail x) = ev q' (Fin.tail x) := by
        intro x hx
        have h1 := hx.1.1.2 _ (mem_Qc_low (q := q) (b0 := b 0) hp')
        have h2 := hx.2.1.2 _ (mem_Qc_low (q := q') (b0 := b 0) hp)
        have h3 := hx.1.1.2 _ (mem_Qc_up (p := p) (a0 := a 0) hq')
        have h4 := hx.2.1.2 _ (mem_Qc_up (p := p') (a0 := a 0) hq)
        rw [ev_sub] at h1 h2 h3 h4
        exact ⟨by linarith, by linarith⟩
      by_cases hpp : p = p'
      · have hqq : q ≠ q' := by
          intro h
          apply hne
          subst hpp
          subst h
          rfl
        apply measure_mono_null _ (cyl_null (ev_eq_null hqq))
        intro x hx
        exact (key x hx).2
      · apply measure_mono_null _ (cyl_null (ev_eq_null hpp))
        intro x hx
        exact (key x hx).1


/-! ## E: order polytopes -/

def cube (d : ℕ) : Set (Point d) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

def cell {d : ℕ} (e : Equiv.Perm (Fin d)) : Set (Point d) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j, e i ≤ e j → x i ≤ x j}

lemma closed_order {d : ℕ} (R : Fin d → Fin d → Prop) :
    IsClosed {x : Point d | ∀ i j, R i j → x i ≤ x j} := by
  simp only [setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply i) (continuous_apply j)

lemma closed_cube (d : ℕ) : IsClosed (cube d) := by
  unfold cube
  simp only [setOf_forall, setOf_and]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)

lemma cell_meas {d : ℕ} (e : Equiv.Perm (Fin d)) : MeasurableSet (cell e) :=
  ((closed_cube d).inter (closed_order fun i j => e i ≤ e j)).measurableSet

lemma order_meas {d : ℕ} (r : Fin d → Fin d → Prop) : MeasurableSet (orderRegion r) :=
  ((closed_cube d).inter (closed_order r)).measurableSet

lemma vol_cube (d : ℕ) : volume (cube d) = 1 := by
  have : cube d = Set.pi univ (fun _ => Icc (0:ℝ) 1) := by
    ext x
    simp only [cube, mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  rw [this, volume_pi_pi]
  simp

lemma cube_eq_iUnion (d : ℕ) : cube d = ⋃ e : Equiv.Perm (Fin d), cell e := by
  ext x
  constructor
  · intro hx
    refine mem_iUnion.2 ⟨(Tuple.sort x)⁻¹, hx, fun i j hij => ?_⟩
    have hm := Tuple.monotone_sort x hij
    simpa using hm
  · intro hx
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    exact he.1

lemma perm_eq_of_lt {d : ℕ} (e e' : Equiv.Perm (Fin d)) (h : ∀ i j, e i < e j → e' i < e' j) :
    e = e' := by
  have hg : StrictMono (fun a => e' (e.symm a)) := by
    intro a b hab
    apply h
    simpa using hab
  have hs : Function.Surjective (fun a => e' (e.symm a)) := fun b => ⟨e (e'.symm b), by simp⟩
  have key : ∀ a, e' (e.symm a) = a := by
    intro a
    have h1 := Fin.coe_orderIso_apply (StrictMono.orderIsoOfSurjective _ hg hs) a
    exact Fin.ext h1
  ext i
  have := key (e i)
  simp only [Equiv.symm_apply_apply] at this
  rw [this]

lemma diag_null {d : ℕ} {i j : Fin d} (hij : i ≠ j) : volume {x : Point d | x i = x j} = 0 := by
  have hne : ((Pi.single i 1 : Fin d → ℝ), (0:ℝ)) ≠ ((Pi.single j 1 : Fin d → ℝ), (0:ℝ)) := by
    intro h
    have := congrFun (congrArg Prod.fst h) i
    simp [Pi.single_apply, hij] at this
  have hs : {x : Point d | x i = x j} =
      {y : Point d | ev ((Pi.single i 1 : Fin d → ℝ), (0:ℝ)) y =
        ev ((Pi.single j 1 : Fin d → ℝ), (0:ℝ)) y} := by
    ext x
    simp [ev, Pi.single_apply]
  rw [hs]
  exact ev_eq_null hne

lemma cell_inter_null {d : ℕ} {e e' : Equiv.Perm (Fin d)} (hne : e ≠ e') :
    volume (cell e ∩ cell e') = 0 := by
  have hex : ∃ i j, e i < e j ∧ ¬ e' i < e' j := by
    by_contra hcon
    apply hne
    apply perm_eq_of_lt
    intro i j hij
    by_contra h'
    exact hcon ⟨i, j, hij, h'⟩
  obtain ⟨i, j, h1, h2⟩ := hex
  have hij : i ≠ j := fun h => by rw [h] at h1; exact lt_irrefl _ h1
  apply measure_mono_null _ (diag_null hij)
  intro x hx
  exact le_antisymm (hx.1.2 i j h1.le) (hx.2.2 j i (not_lt.1 h2))

lemma cell_eq_preimage {d : ℕ} (e : Equiv.Perm (Fin d)) :
    cell e = (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) ⁻¹' cell 1 := by
  ext x
  have hP : ∀ a, (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e x) a = x (e.symm a) := by
    intro a
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
  simp only [cell, mem_preimage, mem_setOf_eq, hP, Equiv.Perm.one_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => h1 _, fun a b hab => h2 _ _ (by simpa using hab)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => by simpa using h1 (e i), fun i j hij => by simpa using h2 (e i) (e j) hij⟩

lemma vol_cell {d : ℕ} (e : Equiv.Perm (Fin d)) : volume (cell e) = volume (cell (1 : Equiv.Perm (Fin d))) := by
  rw [cell_eq_preimage e,
    (volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) e).measure_preimage_equiv]

lemma vol_cell_one (d : ℕ) :
    (d.factorial : ENNReal) * volume (cell (1 : Equiv.Perm (Fin d))) = 1 := by
  rw [← vol_cube d, cube_eq_iUnion, measure_iUnion₀ (fun e e' hne => cell_inter_null hne)
    (fun e => (cell_meas e).nullMeasurableSet), tsum_fintype]
  simp only [vol_cell, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

theorem partB (d : ℕ) (r : Fin d → Fin d → Prop) :
    (volume (orderRegion r)).toReal * (d.factorial : ℝ) = (linearExtensions r : ℝ) := by
  classical
  have hsub : orderRegion r = ⋃ e : Equiv.Perm (Fin d), (orderRegion r ∩ cell e) := by
    rw [← inter_iUnion, ← cube_eq_iUnion]
    ext x
    simp only [orderRegion, cube, mem_inter_iff, mem_setOf_eq]
    tauto
  have hvol : volume (orderRegion r) = ∑ e, volume (orderRegion r ∩ cell e) := by
    conv_lhs => rw [hsub]
    rw [measure_iUnion₀ _ (fun e => ((order_meas r).inter (cell_meas e)).nullMeasurableSet),
      tsum_fintype]
    intro e e' hne
    exact measure_mono_null (inter_subset_inter inter_subset_right inter_subset_right)
      (cell_inter_null hne)
  have hterm : ∀ e : Equiv.Perm (Fin d), volume (orderRegion r ∩ cell e) =
      if (∀ i j, r i j → e i ≤ e j) then volume (cell (1 : Equiv.Perm (Fin d))) else 0 := by
    intro e
    split_ifs with h
    · rw [← vol_cell e]
      congr 1
      apply inter_eq_right.2
      intro x hx
      exact ⟨hx.1, fun i j hij => hx.2 i j (h i j hij)⟩
    · have hex : ∃ i j, r i j ∧ ¬ e i ≤ e j := by
        by_contra hcon
        apply h
        intro i j hij
        by_contra h'
        exact hcon ⟨i, j, hij, h'⟩
      obtain ⟨i, j, h1, h2⟩ := hex
      have hij : i ≠ j := fun hh => by rw [hh] at h2; exact h2 le_rfl
      apply measure_mono_null _ (diag_null hij)
      intro x hx
      exact le_antisymm (hx.1.2 i j h1) (hx.2.2 j i (not_le.1 h2).le)
  rw [hvol, Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 := vol_cell_one d
  have hfin : volume (cell (1 : Equiv.Perm (Fin d))) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by simp [Nat.factorial_ne_zero])] at h1
    exact ENNReal.top_ne_one h1
  have h2 : (d.factorial : ℝ) * (volume (cell (1 : Equiv.Perm (Fin d)))).toReal = 1 := by
    have := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at this
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_assoc, mul_comm _ (d.factorial : ℝ), h2,
    mul_one]
  unfold linearExtensions
  congr 2


/-! ## D: assembly -/

lemma region_eq {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (K : Fin m → ℝ) (a b : Point d) :
    region A K a b = PS d a b (Finset.univ.image fun i => (A i, -K i)) := by
  ext x
  simp only [region, PS, mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hc
    have := h2 i
    simp only [ev]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i => ?_⟩
    have := h2 _ (Finset.mem_image_of_mem (fun i => (A i, -K i)) (Finset.mem_univ i))
    simp only [ev] at this
    linarith

lemma exists_tri {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (K : Fin m → ℝ) (a b : Point d) :
    ∃ (n : ℕ) (v : Fin n → Vertices d), IsTriangulation (region A K a b) v := by
  obtain ⟨ι, hι, v, hP, hv⟩ := tri_PS d a b (Finset.univ.image fun i => (A i, -K i))
  letI := hι
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => v (e.symm i), ?_⟩
  unfold IsTriangulation
  refine ⟨?_, ?_⟩
  · rw [region_eq, hP]
    exact (e.symm.surjective.iUnion_comp (fun k => simplex (v k))).symm
  · intro i j hij
    exact hv (e.symm.injective.ne hij)

lemma tri_facts {d : ℕ} (P : Set (Point d)) {n : ℕ} (v : Fin n → Vertices d)
    (h : IsTriangulation P v) :
    volume P = ∑ i, ENNReal.ofReal (simplexVolume (v i)) ∧
      ∀ f : Point d → ℝ, Continuous f → ∫ x in P, f x = ∑ i, ∫ x in simplex (v i), f x := by
  unfold IsTriangulation at h
  obtain ⟨hP, hv⟩ := h
  have hd : Pairwise (Function.onFun (AEDisjoint volume) fun i => simplex (v i)) := fun i j hij => hv i j hij
  have hm : ∀ i, NullMeasurableSet (simplex (v i)) volume :=
    fun i => (simplex_meas _).nullMeasurableSet
  refine ⟨?_, fun f hf => ?_⟩
  · rw [hP, measure_iUnion₀ hd hm, tsum_fintype]
    simp only [simplex_volume]
  · rw [hP, integral_iUnion_ae hm hd, tsum_fintype]
    exact integrableOn_finite_iUnion.2 fun i =>
      hf.continuousOn.integrableOn_compact (simplex_compact _)

end OMA.P_mo_233960

open OMA.P_mo_233960 in
theorem OMA.solution : type_of% @OMA.S_mo_233960.main := by
  refine ⟨?_, fun d r _ _ _ => partB d r⟩
  intro d m hd _ A K a b hP
  dsimp only
  refine ⟨exists_tri A K a b, ?_⟩
  intro n v hT
  obtain ⟨hvol, hint⟩ := tri_facts _ v hT
  have hVnn : ∀ i, 0 ≤ OMA.S_mo_233960.simplexVolume (v i) :=
    fun i => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hVeq : (volume (OMA.S_mo_233960.region A K a b)).toReal =
      ∑ i, OMA.S_mo_233960.simplexVolume (v i) := by
    rw [hvol, ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (hVnn i)
  have hpos : 0 < (volume (OMA.S_mo_233960.region A K a b)).toReal := by
    apply ENNReal.toReal_pos
    · exact (MeasureTheory.Measure.measure_pos_of_nonempty_interior _ hP).ne'
    · rw [hvol]
      exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.ofReal_ne_top
  refine ⟨by rw [← hVeq]; exact hpos, hVeq, fun j => ?_, fun j k => ?_⟩
  · rw [hint (fun x => x j) (continuous_apply j)]
    simp only [simplex_m1]
    rw [← Finset.sum_div, div_div]
    congr 1
    ring
  · rw [hint (fun x => x j * x k) ((continuous_apply j).mul (continuous_apply k))]
    simp only [simplex_m2]
    rw [← Finset.sum_div, div_div]
    congr 1
    ring

import OMAStatements.S_mo_324112
open OMA.S_mo_324112
open MeasureTheory Set Filter BigOperators
open scoped Topology ENNReal RealInnerProductSpace
namespace LaguerreProof
variable {d n : ℕ} (P : Instance d n)
lemma min_attains [Nonempty (Fin n)] (f : Fin n → ℝ) :
    ∃ i, (⨅ j, f j) = f i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨i, le_antisymm (ciInf_le (Set.Finite.bddBelow (Set.finite_range f)) i)
    (le_ciInf fun j => hi j (Finset.mem_univ j))⟩

lemma env_le (w : W n) (x : E d) (i : Fin n) :
    lowerEnvelope P w x ≤ dist x (P.site i)^2 - w i :=
  ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i

lemma env_compare [Nonempty (Fin n)] (w v : W n) (x : E d) (a : ℝ)
    (h : ∀ i, v i - w i ≤ a) : lowerEnvelope P w x - lowerEnvelope P v x ≤ a := by
  obtain ⟨i, hi⟩ := min_attains (fun j => dist x (P.site j)^2 - v j)
  change lowerEnvelope P v x = _ at hi
  linarith [env_le P w x i, h i]

lemma env_bound [Nonempty (Fin n)] (w v : W n) (x : E d) :
    |lowerEnvelope P w x - lowerEnvelope P v x| ≤ ‖w-v‖ := by
  apply abs_le.mpr
  constructor
  · have h := env_compare P v w x ‖w-v‖ (fun i => (le_abs_self _).trans (norm_le_pi_norm (w-v) i))
    linarith
  · apply env_compare
    intro i
    have h := norm_le_pi_norm (w-v) i
    change |w i - v i| ≤ _ at h
    linarith [neg_abs_le (w i - v i)]

lemma env_cont [Nonempty (Fin n)] (w : W n) : Continuous (lowerEnvelope P w) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : ∀ i : Fin n, Continuous (fun y : E d => dist y (P.site i)^2 - w i) := by
    intro i
    fun_prop
  have hh : ∀ i : Fin n, ∀ᶠ y in 𝓝 x,
      dist (dist y (P.site i)^2 - w i) (dist x (P.site i)^2 - w i) < ε :=
    fun i => Metric.tendsto_nhds.mp (hc i).continuousAt ε hε
  filter_upwards [Filter.eventually_all.mpr hh] with y hy
  obtain ⟨i, hi⟩ := min_attains (fun j => dist x (P.site j)^2 - w j)
  obtain ⟨j, hj⟩ := min_attains (fun j => dist y (P.site j)^2 - w j)
  change lowerEnvelope P w x = _ at hi
  change lowerEnvelope P w y = _ at hj
  rw [Real.dist_eq, abs_lt]
  have h₁ := abs_lt.mp (by simpa only [Real.dist_eq] using hy i)
  have h₂ := abs_lt.mp (by simpa only [Real.dist_eq] using hy j)
  constructor <;> linarith [env_le P w x j, env_le P w y i]

lemma env_int [Nonempty (Fin n)] (w v : W n) :
    Integrable (fun x => lowerEnvelope P w x - lowerEnvelope P v x) P.μ := by
  letI := P.prob
  apply (integrable_const ‖w-v‖).mono' ((env_cont P w).sub (env_cont P v)).aestronglyMeasurable
  exact ae_of_all _ (env_bound P w v)

lemma dual_cont [Nonempty (Fin n)] : Continuous (dual P) := by
  letI := P.prob
  unfold dual
  apply Continuous.add
  · fun_prop
  · apply LipschitzWith.continuous (K := 1)
    intro w v
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_eq_norm, dist_eq_norm, ← integral_sub (env_int P w 0) (env_int P v 0)]
    have hu : P.μ.real Set.univ = 1 := by simp [Measure.real]
    conv_rhs => rw [← mul_one ‖w-v‖, ← hu]
    apply norm_integral_le_of_norm_le_const
    exact ae_of_all _ (fun x => by
      convert env_bound P w v x using 1
      congr 1
      ring)
lemma gap_formula (x a b : E d) :
    dist x a ^ 2 - dist x b ^ 2 =
      ‖a‖ ^ 2 - ‖b‖ ^ 2 + 2 * ⟪b-a, x⟫ := by
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real,
    inner_sub_left, real_inner_comm b x, real_inner_comm a x]
  ring

lemma tie_null (w : W n) (i j : Fin n) (hij : i ≠ j) :
    P.μ {x | dist x (P.site i)^2 - w i = dist x (P.site j)^2 - w j} = 0 := by
  let T : Set (E d) := {x | dist x (P.site i)^2 - w i = dist x (P.site j)^2 - w j}
  change P.μ T = 0
  by_cases hT : T.Nonempty
  · obtain ⟨y, hy⟩ := hT
    let v := P.site j - P.site i
    let L : E d →L[ℝ] ℝ := innerSL ℝ v
    let A := AffineSubspace.mk' y L.toLinearMap.ker
    have hL : ∀ x ∈ T, L x = L y := by
      intro x hx
      change dist x (P.site i)^2 - w i = dist x (P.site j)^2 - w j at hx
      change dist y (P.site i)^2 - w i = dist y (P.site j)^2 - w j at hy
      change ⟪v, x⟫ = ⟪v, y⟫
      dsimp [v]
      linarith [gap_formula x (P.site i) (P.site j), gap_formula y (P.site i) (P.site j)]
    apply P.ac
    apply measure_mono_null (t := (A : Set (E d))) ?_ 
    · apply Measure.addHaar_affineSubspace
      intro h
      have hh : y + v ∈ A := by simp [h]
      have hh' : L ((y + v) - y) = 0 := by
        simpa [A, AffineSubspace.mem_mk', vsub_eq_sub] using hh
      have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => hij (P.distinct h).symm)
      have hz : L v = 0 := by simpa using hh'
      exact hv (inner_self_eq_zero.mp hz)
    · intro x hx
      change x ∈ A
      rw [AffineSubspace.mem_mk']
      change L (x-y) = 0
      rw [map_sub, hL x hx, sub_self]
  · have : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
    simp [this]

lemma cell_meas (w : W n) (i : Fin n) : MeasurableSet (cell P w i) := by
  have h : cell P w i =
      ⋂ j, {x | dist x (P.site i)^2 - w i ≤ dist x (P.site j)^2 - w j} := by
    ext x
    simp [cell]
  rw [h]
  exact MeasurableSet.iInter fun j => isClosed_le (by fun_prop) (by fun_prop) |>.measurableSet

lemma update_mem (w : W n) (i : Fin n) (s : ℝ) (x : E d) :
    x ∈ cell P (Function.update w i s) i ↔
      ∀ j : {j : Fin n // j ≠ i}, dist x (P.site i)^2 - dist x (P.site j)^2 + w j ≤ s := by
  simp only [cell, Set.mem_setOf_eq, Function.update_self]
  constructor
  · intro h j
    have hj := h j
    rw [Function.update_of_ne j.property] at hj
    linarith
  · intro h j
    by_cases hj : j = i
    · subst j
      simp
    · rw [Function.update_of_ne hj]
      have hh := h ⟨j, hj⟩
      dsimp at hh
      linarith

lemma profile_mono (w : W n) (i : Fin n) : Monotone (profile P w i) := by
  letI := P.prob
  intro s t h
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro x hx
  rw [update_mem] at hx ⊢
  exact fun j => (hx j).trans h

lemma ind_int (A : Set (E d)) (h : MeasurableSet A) (c : ℝ) :
    Integrable (A.indicator (fun _ => c)) P.μ := by
  letI := P.prob
  exact (integrable_const c).indicator h

lemma ind_value (A : Set (E d)) (h : MeasurableSet A) (c : ℝ) :
    (∫ x, A.indicator (fun _ => c) x ∂P.μ) = P.μ.real A * c := by
  rw [integral_indicator h, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
  rfl

lemma profile_cont (w : W n) (i : Fin n) : Continuous (profile P w i) := by
  letI := P.prob
  rw [continuous_iff_continuousAt]
  intro s
  let C := fun t => cell P (Function.update w i t) i
  have he : profile P w i = fun t => ∫ x, (C t).indicator (fun _ => (1 : ℝ)) x ∂P.μ := by
    funext t
    rw [ind_value P _ (cell_meas P _ i), mul_one]
    rfl
  rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun t => (ind_int P _ (cell_meas P _ i) 1).aestronglyMeasurable
  · exact Eventually.of_forall fun t => ae_of_all _ fun x => by
      by_cases hx : x ∈ C t <;> simp [hx]
  · exact integrable_const _
  · have ht : ∀ j : {j : Fin n // j ≠ i}, ∀ᵐ x ∂P.μ,
        dist x (P.site i)^2 - dist x (P.site j)^2 + w j ≠ s := by
      intro j
      apply measure_mono_null (t := {x | dist x (P.site i)^2 -
        Function.update w i s i = dist x (P.site j)^2 - Function.update w i s j})
        ?_ (tie_null P _ _ _ (Ne.symm j.property))
      intro x hx
      change ¬ (dist x (P.site i)^2 - dist x (P.site j)^2 + w j ≠ s) at hx
      have hx' := not_not.mp hx
      simp only [Set.mem_setOf_eq, Function.update_self, Function.update_of_ne j.property]
      linarith [hx']
    filter_upwards [Filter.eventually_all.mpr ht] with x hx
    apply tendsto_const_nhds.congr'
    have hh : ∀ j : {j : Fin n // j ≠ i}, ∀ᶠ t in 𝓝 s,
        (dist x (P.site i)^2 - dist x (P.site j)^2 + w j ≤ t) =
        (dist x (P.site i)^2 - dist x (P.site j)^2 + w j ≤ s) := by
      intro j
      rcases lt_or_gt_of_ne (hx j) with hj | hj
      · filter_upwards [Ioi_mem_nhds hj] with t ht
        exact propext (iff_of_true (le_of_lt (show _ < t from ht)) hj.le)
      · filter_upwards [Iio_mem_nhds hj] with t ht
        exact propext (iff_of_false (not_le_of_gt (show t < _ from ht)) (not_le_of_gt hj))
    filter_upwards [Filter.eventually_all.mpr hh] with t ht
    have hm : x ∈ C t ↔ x ∈ C s := by
      simp only [C, update_mem, ht]
    by_cases h : x ∈ C t
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hm.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hs => h (hm.mpr hs))]
lemma env_at_cell [Nonempty (Fin n)] {w : W n} {x : E d} {i : Fin n}
    (h : x ∈ cell P w i) :
    lowerEnvelope P w x = dist x (P.site i)^2 - w i :=
  le_antisymm (env_le P w x i) (le_ciInf h)

lemma increment_bounds [Nonempty (Fin n)] (w : W n) (i : Fin n) (s t : ℝ) (hst : s ≤ t) :
    (t-s) * (P.α i - profile P w i t) ≤
      dual P (Function.update w i t) - dual P (Function.update w i s) ∧
    dual P (Function.update w i t) - dual P (Function.update w i s) ≤
      (t-s) * (P.α i - profile P w i s) := by
  let v := Function.update w i s
  let u := Function.update w i t
  let c := -(t-s)
  have he : ∀ x, (cell P u i).indicator (fun _ => c) x ≤
      lowerEnvelope P u x - lowerEnvelope P v x ∧
      lowerEnvelope P u x - lowerEnvelope P v x ≤
        (cell P v i).indicator (fun _ => c) x := by
    intro x
    constructor
    · by_cases hx : x ∈ cell P u i
      · rw [Set.indicator_of_mem hx, env_at_cell P hx]
        have := env_le P v x i
        simp [u, v] at *
        dsimp [c]
        linarith
      · rw [Set.indicator_of_notMem hx]
        obtain ⟨j, hj⟩ := min_attains (fun k => dist x (P.site k)^2 - u k)
        change lowerEnvelope P u x = _ at hj
        have hji : j ≠ i := by
          intro h
          subst j
          apply hx
          intro k
          rw [← hj]
          exact env_le P u x k
        have hh := env_le P v x j
        rw [hj]
        simp [u, v, Function.update_of_ne hji] at *
        linarith
    · by_cases hx : x ∈ cell P v i
      · rw [Set.indicator_of_mem hx, env_at_cell P hx]
        have := env_le P u x i
        simp [u, v] at *
        dsimp [c]
        linarith
      · rw [Set.indicator_of_notMem hx]
        apply env_compare
        intro j
        by_cases h : j = i
        · subst j
          simpa [u, v] using sub_nonpos.mpr hst
        · simp [u, v, Function.update_of_ne h]
  have h₁ := integral_mono (ind_int P _ (cell_meas P u i) c) (env_int P u v)
    (fun x => (he x).1)
  have h₂ := integral_mono (env_int P u v) (ind_int P _ (cell_meas P v i) c)
    (fun x => (he x).2)
  rw [ind_value P _ (cell_meas P u i)] at h₁
  rw [ind_value P _ (cell_meas P v i)] at h₂
  have hd : (∫ x, lowerEnvelope P u x - lowerEnvelope P v x ∂P.μ) =
      (∫ x, lowerEnvelope P u x - lowerEnvelope P 0 x ∂P.μ) -
      (∫ x, lowerEnvelope P v x - lowerEnvelope P 0 x ∂P.μ) := by
    rw [← integral_sub (env_int P u 0) (env_int P v 0)]
    congr 1
    funext x
    ring
  have hs : (∑ j, P.α j * u j) - (∑ j, P.α j * v j) = P.α i * (t-s) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [u, v, mul_sub]
    · intro j _ hj
      simp [u, v, Function.update_of_ne hj]
    · simp
  change (t-s) * (P.α i - P.μ.real (cell P u i)) ≤ dual P u - dual P v ∧
    dual P u - dual P v ≤ (t-s) * (P.α i - P.μ.real (cell P v i))
  rw [hd] at h₁ h₂
  dsimp [c] at h₁ h₂
  unfold dual
  constructor <;> nlinarith only [h₁, h₂, hs]

lemma optimum_balanced [Nonempty (Fin n)] (w : W n) (hw : optimum P w) :
    balanced P w := by
  intro i
  have hbase : profile P w i (w i) = mass P w i := by simp [profile]
  rw [← hbase]
  apply le_antisymm
  · by_contra! h
    obtain ⟨ε, hε, H⟩ := Metric.continuousAt_iff.mp
      ((profile_cont P w i).continuousAt (x := w i)) (profile P w i (w i) - P.α i) (by linarith)
    let s := w i - ε/2
    have hs : s < w i := by dsimp [s]; linarith
    have hd : dist s (w i) < ε := by
      rw [Real.dist_eq, abs_lt]
      dsimp [s]
      constructor <;> linarith
    have hh := (abs_lt.mp (by simpa only [Real.dist_eq] using H hd)).1
    have hh' : P.α i < profile P w i s := by linarith
    have hb := (increment_bounds P w i s (w i) hs.le).2
    rw [Function.update_eq_self] at hb
    have hn := mul_neg_of_pos_of_neg (sub_pos.mpr hs) (sub_neg.mpr hh')
    linarith [hw (Function.update w i s)]
  · by_contra! h
    obtain ⟨ε, hε, H⟩ := Metric.continuousAt_iff.mp
      ((profile_cont P w i).continuousAt (x := w i)) (P.α i - profile P w i (w i)) (by linarith)
    let t := w i + ε/2
    have ht : w i < t := by dsimp [t]; linarith
    have hd : dist t (w i) < ε := by
      rw [Real.dist_eq, abs_lt]
      dsimp [t]
      constructor <;> linarith
    have hh := (abs_lt.mp (by simpa only [Real.dist_eq] using H hd)).2
    have hh' : profile P w i t < P.α i := by linarith
    have hb := (increment_bounds P w i (w i) t ht.le).1
    rw [Function.update_eq_self] at hb
    have hp := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hh')
    linarith [hw (Function.update w i t)]

lemma loss_character (w : W n) : balanced P w ↔ ∀ i s, 0 ≤ loss P w i s := by
  have hp (i : Fin n) : profile P w i (w i) = mass P w i := by simp [profile]
  constructor
  · intro h i s
    have he := (hp i).trans (h i)
    unfold loss
    rcases le_total (w i) s with hs | hs
    · apply intervalIntegral.integral_nonneg hs
      intro u hu
      exact sub_nonneg.mpr (he ▸ profile_mono P w i hu.1)
    · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg hs
      intro u hu
      exact neg_nonneg.mpr (sub_nonpos.mpr (he ▸ profile_mono P w i hu.2))
  · intro h i
    have hc : Continuous (fun u => profile P w i u - P.α i) :=
      (profile_cont P w i).sub continuous_const
    have hd : HasDerivAt (loss P w i) (profile P w i (w i) - P.α i) (w i) := by
      apply intervalIntegral.integral_hasDerivAt_right
      · exact hc.intervalIntegrable _ _
      · exact hc.stronglyMeasurable.stronglyMeasurableAtFilter
      · exact hc.continuousAt
    have hm : IsLocalMin (loss P w i) (w i) := by
      apply Eventually.of_forall
      intro s
      simpa [loss] using h i s
    have hz := hm.hasDerivAt_eq_zero hd
    linarith [hp i]
lemma dual_shift [Nonempty (Fin n)] (w : W n) (r : ℝ) :
    dual P (fun i => w i - r) = dual P w := by
  letI := P.prob
  let v : W n := fun i => w i - r
  have he (x : E d) : lowerEnvelope P v x = lowerEnvelope P w x + r := by
    have h₁ := env_compare P v w x r (fun i => by dsimp [v]; linarith)
    have h₂ := env_compare P w v x (-r) (fun i => by dsimp [v]; linarith)
    linarith
  have hs : (∑ i, P.α i * v i) = (∑ i, P.α i * w i) - r := by
    simp only [v, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul]
  change dual P v = dual P w
  unfold dual
  rw [hs]
  have hi : (∫ x, lowerEnvelope P v x - lowerEnvelope P 0 x ∂P.μ) =
      (∫ x, lowerEnvelope P w x - lowerEnvelope P 0 x ∂P.μ) + r := by
    calc
      _ = ∫ x, (lowerEnvelope P w x - lowerEnvelope P 0 x) + r ∂P.μ := by
        congr 1
        funext x
        rw [he]
        ring
      _ = _ := by
        rw [integral_add (env_int P w 0) (integrable_const r), integral_const]
        simp [Measure.real]
  rw [hi]
  ring

lemma large_set [Nonempty (Fin n)] (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ (C : ℝ) (A : Set (E d)), 0 ≤ C ∧ MeasurableSet A ∧
      1-a < P.μ.real A ∧
      ∀ x ∈ A, ∀ i, dist x (P.site i)^2 - lowerEnvelope P 0 x ≤ C := by
  letI := P.prob
  let A (m : ℕ) : Set (E d) :=
    {x | ∀ i, dist x (P.site i)^2 - lowerEnvelope P 0 x ≤ (m : ℝ)}
  have hm : Monotone A := by
    intro m k h x hx i
    exact (hx i).trans (by exact_mod_cast h)
  have hu : ⋃ m, A m = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨j, hj⟩ := min_attains (fun i => -(dist x (P.site i)^2 - lowerEnvelope P 0 x))
    obtain ⟨m, hm⟩ := exists_nat_gt (dist x (P.site j)^2 - lowerEnvelope P 0 x)
    refine mem_iUnion.mpr ⟨m, fun i => ?_⟩
    have hi := ciInf_le (Set.Finite.bddBelow (Set.finite_range
      (fun i => -(dist x (P.site i)^2 - lowerEnvelope P 0 x)))) i
    rw [hj] at hi
    linarith
  have ht := tendsto_measure_iUnion_atTop (μ := P.μ) hm
  rw [hu, measure_univ] at ht
  have hlt : ENNReal.ofReal (1-a) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith)
  obtain ⟨m, hm⟩ := (ht.eventually (Ioi_mem_nhds hlt)).exists
  have hreal := ENNReal.toReal_strict_mono (measure_ne_top P.μ (A m)) hm
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr ha')] at hreal
  refine ⟨m, A m, Nat.cast_nonneg _, ?_, hreal, fun _ hx => hx⟩
  have hA : A m = ⋂ i, {x | dist x (P.site i)^2 - lowerEnvelope P 0 x ≤ (m : ℝ)} := by
    ext x
    simp [A]
  rw [hA]
  exact MeasurableSet.iInter fun i =>
    (isClosed_le (((continuous_id.dist continuous_const).pow 2).sub (env_cont P 0))
      continuous_const).measurableSet

lemma normalized_bound [Nonempty (Fin n)] (a C : ℝ) (A : Set (E d))
    (ha : ∀ i, a ≤ P.α i) (hA : MeasurableSet A)
    (hC : ∀ x ∈ A, ∀ i, dist x (P.site i)^2 - lowerEnvelope P 0 x ≤ C)
    (w : W n) (hw : ∀ i, 0 ≤ w i) (k j : Fin n) (hk : w k = 0)
    (hj : ∀ i, w i ≤ w j) :
    dual P w ≤ C * P.μ.real A - (a + P.μ.real A - 1) * w j := by
  have he : ∀ x, lowerEnvelope P w x - lowerEnvelope P 0 x ≤
      A.indicator (fun _ => C - w j) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      linarith [env_le P w x j, hC x hx j]
    · rw [Set.indicator_of_notMem hx]
      exact env_compare P w 0 x 0 (fun i => by simpa using hw i)
  have hi := integral_mono (env_int P w 0) (ind_int P A hA (C - w j)) he
  rw [ind_value P A hA] at hi
  have hs : P.α k * w j ≤ ∑ i, P.α i * (w j - w i) := by
    have hh := Finset.single_le_sum (f := fun i => P.α i * (w j - w i))
      (fun i _ => mul_nonneg (P.positive i).le (sub_nonneg.mpr (hj i))) (Finset.mem_univ k)
    simpa [hk] using hh
  rw [show (∑ i, P.α i * (w j - w i)) = w j - ∑ i, P.α i * w i by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul]] at hs
  have hh := mul_le_mul_of_nonneg_right (ha k) (hw j)
  unfold dual
  nlinarith only [hi, hs, hh]

lemma exists_opt [Nonempty (Fin n)] : ∃ w, optimum P w := by
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ P.α Finset.univ_nonempty
  let a := P.α k
  have ha : ∀ i, a ≤ P.α i := fun i => hk i (Finset.mem_univ i)
  have ha' : a ≤ 1 := by
    rw [← P.total]
    exact Finset.single_le_sum (fun i _ => (P.positive i).le) (Finset.mem_univ k)
  obtain ⟨C, A, hC, hA, hmass, hgap⟩ := large_set P a (P.positive k) ha'
  let b := a + P.μ.real A - 1
  have hb : 0 < b := by dsimp [b]; linarith
  let R := C * P.μ.real A / b
  have hR : 0 ≤ R := div_nonneg (mul_nonneg hC ENNReal.toReal_nonneg) hb.le
  let B : Set (W n) := Icc 0 (fun _ => R)
  have hzero : (0 : W n) ∈ B := ⟨le_rfl, fun _ => hR⟩
  have hcompact : IsCompact B := isCompact_Icc
  obtain ⟨w, hw, hmax⟩ := hcompact.exists_isMaxOn ⟨0, hzero⟩ (dual_cont P).continuousOn
  refine ⟨w, fun v => ?_⟩
  obtain ⟨i, -, hv⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  let u : W n := fun j => v j - v i
  have hu : ∀ j, 0 ≤ u j := fun j => sub_nonneg.mpr (hv j (Finset.mem_univ j))
  have hi : u i = 0 := sub_self _
  rw [← dual_shift P v (v i)]
  change dual P u ≤ dual P w
  by_cases huB : u ∈ B
  · exact hmax huB
  · obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
    have hmaxu : ∀ l, u l ≤ u j := fun l => hj l (Finset.mem_univ l)
    have hjR : R < u j := by
      by_contra! h
      exact huB ⟨hu, fun l => (hmaxu l).trans h⟩
    have hneg := normalized_bound P a C A ha hA hgap u hu i j hi hmaxu
    have hp : C * P.μ.real A < u j * b := (div_lt_iff₀ hb).mp hjR
    have hd0 : dual P 0 = 0 := by simp [dual]
    have hw0 : dual P 0 ≤ dual P w := hmax hzero
    rw [hd0] at hw0
    change dual P u ≤ C * P.μ.real A - b * u j at hneg
    linarith

end LaguerreProof

theorem OMA.solution : type_of% @OMA.S_mo_324112.main := by
  intro d n hd hn P
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨w, hw⟩ := LaguerreProof.exists_opt P
  exact ⟨⟨w, hw, LaguerreProof.optimum_balanced P w hw⟩,
    LaguerreProof.optimum_balanced P, LaguerreProof.loss_character P⟩

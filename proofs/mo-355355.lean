import OMAStatements.S_mo_355355

/-!
# Proof of mo-355355: Hausdorff dimension of level sets of a locally Lipschitz function

For a locally Lipschitz function `f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ`, we prove that
for Lebesgue-a.e. `t : ℝ`, either `f ⁻¹' {t} = ∅` or `dimH (f ⁻¹' {t}) = n`.

1. **Upper bound (`dimH (f ⁻¹' {t}) ≤ n` for a.e. `t`):**
   On each compact closed ball `B = Metric.closedBall 0 R`, `f` is `K`-Lipschitz. Covering `B`
   at dyadic scale `2^(-m)` by `(2 * R * 2^m + 1)^(n + 1)` coordinate cubes `Q m v`, each
   cube's image under `f` lies in a measurable interval `J m v` of length `≤ C * 2^(-m)`.
   For any `δ > 0`, Tonelli (`lintegral_tsum`) shows
   `∫⁻ t, ∑' m, ∑ v, 1_{J m v}(t) * (D * 2^(-m))^(n + δ) ∂volume < ⊤`,
   so for a.e. `t`, `μH[n + δ] (f ⁻¹' {t} ∩ B) = 0`, giving `dimH (f ⁻¹' {t} ∩ B) ≤ n + δ`.
   Intersecting over `R : ℕ` and `δ = 1 / (j + 1)` yields `dimH (f ⁻¹' {t}) ≤ n` for a.e. `t`.

2. **Lower bound (`n ≤ dimH (f ⁻¹' {t})` for a.e. `t` with `f ⁻¹' {t}` nonempty):**
   Outside at most two extreme values of `Set.range f` (a null set), every `t ∈ Set.range f`
   has `a, b` with `f a < t < f b`. Taking the orthogonal projection `π` onto `(ℝ ∙ (b - a))ᗮ`
   (of dimension `n`) and applying the Intermediate Value Theorem along segments parallel to
   `b - a` shows `π '' (f ⁻¹' {t})` contains a nonempty open ball around `π a`, hence
   `n ≤ dimH (π '' (f ⁻¹' {t})) ≤ dimH (f ⁻¹' {t})`.
-/

namespace OMA.P_mo_355355

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

private lemma ae_btwn_of_locallyLipschitz (n : ℕ) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ∀ᵐ t : ℝ ∂volume, f ⁻¹' {t} = ∅ ∨ ∃ a b, f a < t ∧ t < f b := by
  let S_min : Set ℝ := {t ∈ Set.range f | ∀ y ∈ Set.range f, t ≤ y}
  let S_max : Set ℝ := {t ∈ Set.range f | ∀ y ∈ Set.range f, y ≤ t}
  have hMinSub : S_min.Subsingleton := fun x hx y hy => le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have hMaxSub : S_max.Subsingleton := fun x hx y hy => le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
  have hNull : volume (S_min ∪ S_max) = 0 :=
    (hMinSub.countable.union hMaxSub.countable).measure_zero volume
  have hAE : ∀ᵐ t : ℝ ∂volume, t ∉ S_min ∪ S_max := by
    rw [ae_iff]
    convert hNull using 2
    ext t
    simp only [Set.mem_ofPred_eq, not_not, Set.mem_union]
  filter_upwards [hAE] with t ht
  by_cases hEmpty : f ⁻¹' {t} = ∅
  · exact Or.inl hEmpty
  · right
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hEmpty
    have ht_range : t ∈ Set.range f := ⟨x₀, hx₀⟩
    have hNotMin : ¬ (∀ y ∈ Set.range f, t ≤ y) := fun h => ht (Or.inl ⟨ht_range, h⟩)
    have hNotMax : ¬ (∀ y ∈ Set.range f, y ≤ t) := fun h => ht (Or.inr ⟨ht_range, h⟩)
    push Not at hNotMin hNotMax
    obtain ⟨y₁, ⟨a, ha⟩, hy₁⟩ := hNotMin
    obtain ⟨y₂, ⟨b, hb⟩, hy₂⟩ := hNotMax
    exact ⟨a, b, ha ▸ hy₁, hb ▸ hy₂⟩

private lemma le_dimH_of_btwn (n : ℕ) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hf : LocallyLipschitz f) {t : ℝ} (a b : EuclideanSpace ℝ (Fin (n + 1)))
    (ha : f a < t) (hb : t < f b) :
    (n : ℝ≥0∞) ≤ dimH (f ⁻¹' {t}) := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 fun h => by linarith [h ▸ hb]
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := (ℝ ∙ (b - a))ᗮ
  let π := K.orthogonalProjectionOnto
  have hDimK : Module.finrank ℝ K = n := by
    have hSpan : Module.finrank ℝ (ℝ ∙ (b - a)) = 1 := finrank_span_singleton hne
    have hAdd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (b - a))
    change Module.finrank ℝ (ℝ ∙ (b - a)) + Module.finrank ℝ K =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) at hAdd
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := by simp
    omega
  have hCont := hf.continuous
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1
    (hCont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds ha))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1
    (hCont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hb))
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hSub : Metric.ball (π a) r ⊆ π '' (f ⁻¹' {t}) := by
    intro y hy
    let δ : EuclideanSpace ℝ (Fin (n + 1)) :=
      (y : EuclideanSpace ℝ (Fin (n + 1))) - (π a : EuclideanSpace ℝ (Fin (n + 1)))
    have hδK : δ ∈ K := K.sub_mem y.2 (π a).2
    have hNormδ : ‖δ‖ < r := by
      simpa [δ, dist_eq_norm, AddSubgroupClass.coe_sub] using Metric.mem_ball.1 hy
    have haδ : f (a + δ) < t := hball₁ (by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hNormδ (min_le_left _ _))
    have hbδ : t < f (b + δ) := hball₂ (by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hNormδ (min_le_right _ _))
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun s => a + δ + s • (b - a)
    have hγCont : Continuous (f ∘ γ) := hCont.comp (by fun_prop)
    have hγ0 : (f ∘ γ) 0 < t := by simpa [γ] using haδ
    have hγ1 : t < (f ∘ γ) 1 := by
      have : γ 1 = b + δ := by simp [γ]; abel
      simpa [this] using hbδ
    obtain ⟨s₀, hs₀, hfs₀⟩ := intermediate_value_Icc (zero_le_one' ℝ) hγCont.continuousOn
      ⟨hγ0.le, hγ1.le⟩
    refine ⟨γ s₀, hfs₀, ?_⟩
    have hπv : π (b - a) = 0 := Submodule.orthogonalProjectionOnto_eq_zero_iff.2 (by
      rw [Submodule.mem_orthogonal]
      intro u hu
      exact real_inner_comm (b - a) u ▸ hu (b - a) (Submodule.mem_span_singleton_self _))
    have hπδ : π δ = y - π a := by
      have hEq : δ = ((y - π a : K) : EuclideanSpace ℝ (Fin (n + 1))) := by
        simp [δ]
      rw [hEq]
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (y - π a)
    calc π (γ s₀)
        = π a + π δ + s₀ • π (b - a) := by simp [γ, map_add, map_smul]
      _ = π a + (y - π a) + 0 := by rw [hπδ, hπv, smul_zero]
      _ = y := by abel
  calc (n : ℝ≥0∞)
      = Module.finrank ℝ K := by rw [hDimK]
    _ = dimH (Metric.ball (π a) r) := (Real.dimH_of_mem_nhds (Metric.ball_mem_nhds (π a) hr)).symm
    _ ≤ dimH (π '' (f ⁻¹' {t})) := dimH_mono hSub
    _ ≤ dimH (f ⁻¹' {t}) := dimH_orthogonalProjectionOnto_le K (f ⁻¹' {t})

private def dyadicCube (n R m : ℕ) (v : Fin (n + 1) → Fin (2 * R * 2 ^ m + 1)) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | ∀ j : Fin (n + 1),
    x j ∈ Set.Icc (-(R : ℝ) + (v j : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))
      (-(R : ℝ) + ((v j : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℤ)))}

private lemma closedBall_subset_iUnion_dyadicCube (n R m : ℕ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆
      ⋃ v : Fin (n + 1) → Fin (2 * R * 2 ^ m + 1), dyadicCube n R m v := by
  intro x hx
  have hxNorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hxCoord : ∀ j, -(R : ℝ) ≤ x j ∧ x j ≤ R := fun j =>
    abs_le.1 (le_trans (PiLp.norm_apply_le x j) hxNorm)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let idx : Fin (n + 1) → Fin (2 * R * 2 ^ m + 1) := fun j =>
    ⟨Nat.floor ((x j + R) * (2 : ℝ) ^ m), by
      refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
      have h1 : x j + R ≤ 2 * (R : ℝ) := by linarith [(hxCoord j).2]
      have h2 : (x j + R) * (2 : ℝ) ^ m ≤ ((2 * R * 2 ^ m : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact h2⟩
  refine Set.mem_iUnion.2 ⟨idx, fun j => ?_⟩
  have hNonneg : 0 ≤ (x j + R) * (2 : ℝ) ^ m := by
    have : 0 ≤ x j + R := by linarith [(hxCoord j).1]
    positivity
  have hFL := Nat.floor_le hNonneg
  have hFLT := Nat.lt_floor_add_one ((x j + R) * (2 : ℝ) ^ m)
  have hInv : (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℝ) ^ m)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hInv]
  dsimp [idx]
  constructor
  · have : ((Nat.floor ((x j + R) * (2 : ℝ) ^ m) : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ x j + R := by
      rwa [mul_inv_le_iff₀ h2m_pos]
    linarith
  · have : x j + R ≤ (((Nat.floor ((x j + R) * (2 : ℝ) ^ m) : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ m)⁻¹ := by
      rw [le_mul_inv_iff₀ h2m_pos]
      exact hFLT.le
    linarith

private lemma dist_le_of_mem_dyadicCube {n R m : ℕ}
    {v : Fin (n + 1) → Fin (2 * R * 2 ^ m + 1)} {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ dyadicCube n R m v) (hy : y ∈ dyadicCube n R m v) :
    dist x y ≤ Real.sqrt (n + 1) * (2 : ℝ) ^ (-(m : ℤ)) := by
  have h2m_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  have hCoord : ∀ j : Fin (n + 1), (x j - y j) ^ 2 ≤ ((2 : ℝ) ^ (-(m : ℤ))) ^ 2 := by
    intro j
    have hxj := hx j
    have hyj := hy j
    have hAbs : |x j - y j| ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [abs_le]
      constructor <;> linarith [hxj.1, hxj.2, hyj.1, hyj.2]
    calc (x j - y j) ^ 2 = |x j - y j| ^ 2 := (sq_abs _).symm
      _ ≤ ((2 : ℝ) ^ (-(m : ℤ))) ^ 2 := by gcongr
  rw [EuclideanSpace.dist_eq]
  calc Real.sqrt (∑ j : Fin (n + 1), dist (x j) (y j) ^ 2)
      ≤ Real.sqrt (∑ _j : Fin (n + 1), ((2 : ℝ) ^ (-(m : ℤ))) ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
        simpa [Real.dist_eq, sq_abs] using hCoord j
    _ = Real.sqrt ((n + 1 : ℝ) * ((2 : ℝ) ^ (-(m : ℤ))) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = Real.sqrt (n + 1) * Real.sqrt (((2 : ℝ) ^ (-(m : ℤ))) ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (n + 1) * (2 : ℝ) ^ (-(m : ℤ)) := by
        rw [Real.sqrt_sq h2m_nonneg]

private lemma ediam_dyadicCube_le (n R m : ℕ) (v : Fin (n + 1) → Fin (2 * R * 2 ^ m + 1)) :
    Metric.ediam (dyadicCube n R m v) ≤
      ENNReal.ofReal (Real.sqrt (n + 1)) * (2⁻¹ : ℝ≥0∞) ^ m := by
  have hEq : ENNReal.ofReal (Real.sqrt (n + 1) * (2 : ℝ) ^ (-(m : ℤ))) =
      ENNReal.ofReal (Real.sqrt (n + 1)) * (2⁻¹ : ℝ≥0∞) ^ m := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), zpow_neg, zpow_natCast, ← inv_pow,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_num
  rw [← hEq]
  exact Metric.ediam_le_of_forall_dist_le fun x hx y hy =>
    dist_le_of_mem_dyadicCube hx hy

private lemma liminf_eq_zero_of_tsum_ne_top {g : ℕ → ℝ≥0∞} (hg : ∑' m, g m ≠ ⊤) :
    liminf g atTop = 0 := by
  by_contra hPos
  have h0 : 0 < liminf g atTop := pos_iff_ne_zero.2 hPos
  obtain ⟨c, hc0, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h0
  have hEv : ∀ᶠ m in atTop, (c : ℝ≥0∞) < g m := eventually_lt_of_lt_liminf hc
  obtain ⟨M, hM⟩ := eventually_atTop.1 hEv
  have hc0' : (0 : ℝ≥0∞) < c := by exact_mod_cast hc0
  have hTop : ∑' m, g m = ⊤ := by
    have hGe : ∑' k : ℕ, (c : ℝ≥0∞) ≤ ∑' k : ℕ, g (k + M) :=
      ENNReal.tsum_le_tsum fun k => (hM (k + M) (Nat.le_add_left M k)).le
    have hSub : ∑' k : ℕ, g (k + M) ≤ ∑' m, g m := by
      have : (fun k => g (k + M)) = fun k => g ((fun j => j + M) k) := rfl
      exact ENNReal.tsum_comp_le_tsum_of_injective (fun a b hab => by omega) g
    have hC : ∑' _ : ℕ, (c : ℝ≥0∞) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hc0'.ne'
    exact top_unique (hC ▸ hGe.trans hSub)
  exact hg hTop

private lemma ae_dimH_inter_closedBall_le (n : ℕ) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hf : LocallyLipschitz f) (R : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ t : ℝ ∂volume, dimH (f ⁻¹' {t} ∩ Metric.closedBall 0 R) ≤ (n : ℝ≥0∞) + ENNReal.ofReal δ := by
  classical
  let B : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.closedBall 0 R
  obtain ⟨K, hLip⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 R)
  let D : ℝ := Real.sqrt (n + 1)
  have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg _
  let d : ℝ := (n : ℝ) + δ
  have hd_nonneg : 0 ≤ d := by positivity
  have hd_pos : 0 < d := by positivity
  let J : ∀ m : ℕ, (Fin (n + 1) → Fin (2 * R * 2 ^ m + 1)) → Set ℝ := fun m v =>
    if h : (dyadicCube n R m v ∩ B).Nonempty then
      Set.Icc (f h.some - (K : ℝ) * D * (2 : ℝ) ^ (-(m : ℤ)))
        (f h.some + (K : ℝ) * D * (2 : ℝ) ^ (-(m : ℤ)))
    else ∅
  have hJ_meas : ∀ m v, MeasurableSet (J m v) := by
    intro m v
    dsimp [J]
    split_ifs
    · exact measurableSet_Icc
    · exact MeasurableSet.empty
  have hJ_vol : ∀ m v, volume (J m v) ≤ ENNReal.ofReal (2 * (K : ℝ) * D * (2 : ℝ) ^ (-(m : ℤ))) := by
    intro m v
    dsimp [J]
    split_ifs with h
    · rw [Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith
    · simp
  let term : ℕ → ℝ → ℝ≥0∞ := fun m t =>
    ∑ v : Fin (n + 1) → Fin (2 * R * 2 ^ m + 1),
      (J m v).indicator (fun _ => (ENNReal.ofReal D * (2⁻¹ : ℝ≥0∞) ^ m) ^ d) t
  have hTerm_meas : ∀ m, Measurable (term m) := fun m =>
    Finset.measurable_sum _ fun v _ => measurable_const.indicator (hJ_meas m v)
  let C₀ : ℝ≥0∞ := ENNReal.ofReal (2 * (K : ℝ) * D) * (ENNReal.ofReal D) ^ d * ((2 * R + 1 : ℝ≥0∞) ^ (n + 1))
  have hC₀_ne_top : C₀ ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_
    · exact ENNReal.rpow_ne_top_of_nonneg hd_nonneg ENNReal.ofReal_ne_top
    · exact ENNReal.pow_ne_top (by finiteness)
  have hInt_term : ∀ m : ℕ,
      ∫⁻ t, term m t ∂volume ≤ C₀ * ((2⁻¹ : ℝ≥0∞) ^ δ) ^ m := by
    intro m
    calc ∫⁻ t, term m t ∂volume
        = ∑ v : Fin (n + 1) → Fin (2 * R * 2 ^ m + 1),
            ∫⁻ t, (J m v).indicator (fun _ => (ENNReal.ofReal D * (2⁻¹ : ℝ≥0∞) ^ m) ^ d) t ∂volume := by
          exact lintegral_finsetSum _ fun v _ => measurable_const.indicator (hJ_meas m v)
      _ = ∑ v : Fin (n + 1) → Fin (2 * R * 2 ^ m + 1),
            (ENNReal.ofReal D * (2⁻¹ : ℝ≥0∞) ^ m) ^ d * volume (J m v) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [lintegral_indicator (hJ_meas m v), setLIntegral_const, mul_comm]
      _ ≤ ∑ _v : Fin (n + 1) → Fin (2 * R * 2 ^ m + 1),
            (ENNReal.ofReal D * (2⁻¹ : ℝ≥0∞) ^ m) ^ d *
              ENNReal.ofReal (2 * (K : ℝ) * D * (2 : ℝ) ^ (-(m : ℤ))) := by
          refine Finset.sum_le_sum fun v _ => ?_
          gcongr
          exact hJ_vol m v
      _ = (((2 * R * 2 ^ m + 1 : ℕ) : ℝ≥0∞) ^ (n + 1)) *
            ((ENNReal.ofReal D * (2⁻¹ : ℝ≥0∞) ^ m) ^ d *
              ENNReal.ofReal (2 * (K : ℝ) * D * (2 : ℝ) ^ (-(m : ℤ)))) := by
          simp [Finset.sum_const, Fintype.card_fin]
      _ ≤ ((2 * R + 1 : ℝ≥0∞) ^ (n + 1) * ((2 : ℝ≥0∞) ^ m) ^ (n + 1)) *
            ((ENNReal.ofReal D * (2⁻¹ : ℝ≥0∞) ^ m) ^ d *
              (ENNReal.ofReal (2 * (K : ℝ) * D) * (2⁻¹ : ℝ≥0∞) ^ m)) := by
          refine mul_le_mul' ?_ ?_
          · rw [← mul_pow]
            refine pow_le_pow_left' ?_ _
            push_cast
            have h1 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ m := one_le_pow₀ (by norm_num)
            calc (2 : ℝ≥0∞) * R * 2 ^ m + 1
                ≤ 2 * R * 2 ^ m + 2 ^ m := add_le_add_right h1 _
              _ = (2 * R + 1) * 2 ^ m := by ring
          · gcongr
            rw [ENNReal.ofReal_mul (by positivity), zpow_neg, zpow_natCast, ← inv_pow,
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
            norm_num
      _ = C₀ * ((2⁻¹ : ℝ≥0∞) ^ δ) ^ m := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hd_nonneg]
          have hPow : ((2 : ℝ≥0∞) ^ m) ^ (n + 1) * (((2⁻¹ : ℝ≥0∞) ^ m) ^ d * (2⁻¹ : ℝ≥0∞) ^ m) =
              ((2⁻¹ : ℝ≥0∞) ^ δ) ^ m := by
            have hSplit : ((2⁻¹ : ℝ≥0∞) ^ m) ^ d =
                ((2⁻¹ : ℝ≥0∞) ^ m) ^ (n : ℝ) * ((2⁻¹ : ℝ≥0∞) ^ m) ^ δ :=
              ENNReal.rpow_add _ _ (pow_ne_zero m (by norm_num)) (ENNReal.pow_ne_top (by norm_num))
            have h2m : (2 : ℝ≥0∞) ^ m * (2⁻¹ : ℝ≥0∞) ^ m = 1 := by
              rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
            have hN : ((2 : ℝ≥0∞) ^ m) ^ (n + 1) * (((2⁻¹ : ℝ≥0∞) ^ m) ^ (n : ℝ) * (2⁻¹ : ℝ≥0∞) ^ m) = 1 := by
              rw [ENNReal.rpow_natCast, ← pow_succ, ← mul_pow, h2m, one_pow]
            have hDelta : ((2⁻¹ : ℝ≥0∞) ^ m) ^ δ = ((2⁻¹ : ℝ≥0∞) ^ δ) ^ m := by
              rw [← ENNReal.rpow_natCast (2⁻¹ : ℝ≥0∞) m, ← ENNReal.rpow_mul,
                mul_comm (m : ℝ) δ, ENNReal.rpow_mul, ENNReal.rpow_natCast]
            rw [hSplit]
            calc ((2 : ℝ≥0∞) ^ m) ^ (n + 1) * (((2⁻¹ : ℝ≥0∞) ^ m) ^ (n : ℝ) * ((2⁻¹ : ℝ≥0∞) ^ m) ^ δ * (2⁻¹ : ℝ≥0∞) ^ m)
                = (((2 : ℝ≥0∞) ^ m) ^ (n + 1) * (((2⁻¹ : ℝ≥0∞) ^ m) ^ (n : ℝ) * (2⁻¹ : ℝ≥0∞) ^ m)) *
                    ((2⁻¹ : ℝ≥0∞) ^ m) ^ δ := by ring
              _ = 1 * ((2⁻¹ : ℝ≥0∞) ^ δ) ^ m := by rw [hN, hDelta]
              _ = ((2⁻¹ : ℝ≥0∞) ^ δ) ^ m := one_mul _
          dsimp [C₀]
          calc ((2 * R + 1 : ℝ≥0∞) ^ (n + 1) * ((2 : ℝ≥0∞) ^ m) ^ (n + 1)) *
                  ((ENNReal.ofReal D ^ d * ((2⁻¹ : ℝ≥0∞) ^ m) ^ d) *
                    (ENNReal.ofReal (2 * (K : ℝ) * D) * (2⁻¹ : ℝ≥0∞) ^ m))
              = (ENNReal.ofReal (2 * (K : ℝ) * D) * ENNReal.ofReal D ^ d * (2 * R + 1 : ℝ≥0∞) ^ (n + 1)) *
                  (((2 : ℝ≥0∞) ^ m) ^ (n + 1) * (((2⁻¹ : ℝ≥0∞) ^ m) ^ d * (2⁻¹ : ℝ≥0∞) ^ m)) := by ring
            _ = C₀ * ((2⁻¹ : ℝ≥0∞) ^ δ) ^ m := by rw [hPow]
  have hGeom : ∑' m : ℕ, ((2⁻¹ : ℝ≥0∞) ^ δ) ^ m < ⊤ := by
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_lt_top.2 (tsub_pos_iff_lt.2 ?_)
    exact ENNReal.rpow_lt_one (by norm_num) hδ
  have hSumInt : ∫⁻ t, ∑' m, term m t ∂volume < ⊤ := by
    rw [lintegral_tsum fun m => (hTerm_meas m).aemeasurable]
    calc ∑' m, ∫⁻ t, term m t ∂volume
        ≤ ∑' m, C₀ * ((2⁻¹ : ℝ≥0∞) ^ δ) ^ m := ENNReal.tsum_le_tsum hInt_term
      _ = C₀ * ∑' m, ((2⁻¹ : ℝ≥0∞) ^ δ) ^ m := ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top hC₀_ne_top.lt_top hGeom
  filter_upwards [ae_lt_top (Measurable.tsum hTerm_meas) hSumInt.ne] with t ht
  have hLim : liminf (fun m => term m t) atTop = 0 := liminf_eq_zero_of_tsum_ne_top ht.ne
  let T : ∀ m : ℕ, (Fin (n + 1) → Fin (2 * R * 2 ^ m + 1)) → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun m v => if t ∈ J m v then dyadicCube n R m v ∩ B else ∅
  have hTend : Tendsto (fun m : ℕ => ENNReal.ofReal D * (2⁻¹ : ℝ≥0∞) ^ m) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => (2⁻¹ : ℝ≥0∞) ^ m) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofReal_ne_top)
  have hDiam : ∀ m v, Metric.ediam (T m v) ≤ ENNReal.ofReal D * (2⁻¹ : ℝ≥0∞) ^ m := by
    intro m v
    dsimp [T]
    split_ifs
    · exact (Metric.ediam_mono Set.inter_subset_left).trans (ediam_dyadicCube_le n R m v)
    · simp
  have hCover : ∀ m, f ⁻¹' {t} ∩ B ⊆ ⋃ v, T m v := by
    intro m x ⟨hfx, hxB⟩
    have hxU := closedBall_subset_iUnion_dyadicCube n R m hxB
    obtain ⟨v, hxv⟩ := Set.mem_iUnion.1 hxU
    refine Set.mem_iUnion.2 ⟨v, ?_⟩
    have hne : (dyadicCube n R m v ∩ B).Nonempty := ⟨x, hxv, hxB⟩
    have htJ : t ∈ J m v := by
      simp only [J, hne, ↓reduceDIte, Set.mem_Icc]
      have hDist : dist x hne.some ≤ D * (2 : ℝ) ^ (-(m : ℤ)) :=
        dist_le_of_mem_dyadicCube hxv hne.some_mem.1
      have hLipDist : dist (f x) (f hne.some) ≤ K * dist x hne.some :=
        hLip.dist_le_mul x hxB hne.some hne.some_mem.2
      have hAbs : |t - f hne.some| ≤ (K : ℝ) * D * (2 : ℝ) ^ (-(m : ℤ)) := by
        rw [← hfx.symm, Real.dist_eq] at hLipDist
        exact le_trans hLipDist (by nlinarith [show (0 : ℝ) ≤ K by positivity])
      rw [abs_le] at hAbs
      constructor <;> linarith [hAbs.1, hAbs.2]
    dsimp [T]
    rw [if_pos htJ]
    exact ⟨hxv, hxB⟩
  have hMeasLe := Measure.hausdorffMeasure_le_liminf_sum d (f ⁻¹' {t} ∩ B)
    (fun m => ENNReal.ofReal D * (2⁻¹ : ℝ≥0∞) ^ m) hTend T
    (Eventually.of_forall hDiam) (Eventually.of_forall hCover)
  have hSumLe : ∀ m, ∑ v, Metric.ediam (T m v) ^ d ≤ term m t := by
    intro m
    refine Finset.sum_le_sum fun v _ => ?_
    dsimp [T]
    split_ifs with htv
    · rw [Set.indicator_of_mem htv]
      exact ENNReal.rpow_le_rpow ((Metric.ediam_mono Set.inter_subset_left).trans (ediam_dyadicCube_le n R m v)) hd_nonneg
    · rw [Set.indicator_of_notMem htv]
      simp [hd_pos]
  have hMeasZero : μH[d] (f ⁻¹' {t} ∩ B) = 0 := by
    rw [← nonpos_iff_eq_zero]
    exact hMeasLe.trans ((liminf_le_liminf (Eventually.of_forall hSumLe)).trans_eq hLim)
  let dNN : ℝ≥0 := ⟨d, hd_nonneg⟩
  have hd_coe : (dNN : ℝ≥0∞) = (n : ℝ≥0∞) + ENNReal.ofReal δ := by
    have h1 : (dNN : ℝ≥0∞) = ENNReal.ofReal d := (ENNReal.ofReal_eq_coe_nnreal hd_nonneg).symm
    rw [h1, show d = (n : ℝ) + δ from rfl, ENNReal.ofReal_add (Nat.cast_nonneg n) hδ.le]
    simp
  rw [← hd_coe]
  exact dimH_le_of_hausdorffMeasure_ne_top (by
    change μH[(dNN : ℝ)] (f ⁻¹' {t} ∩ B) ≠ ⊤
    have : (dNN : ℝ) = d := rfl
    rw [this, hMeasZero]
    exact ENNReal.zero_ne_top)

end OMA.P_mo_355355

open MeasureTheory Filter
open scoped ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_355355.main := by
  intro n f hf
  have hUpper : ∀ᵐ t : ℝ ∂volume, dimH (f ⁻¹' {t}) ≤ n := by
    have hAll : ∀ᵐ t : ℝ ∂volume, ∀ (R j : ℕ),
        dimH (f ⁻¹' {t} ∩ Metric.closedBall 0 R) ≤ (n : ℝ≥0∞) + ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
      ae_all_iff.2 fun R => ae_all_iff.2 fun j =>
        OMA.P_mo_355355.ae_dimH_inter_closedBall_le n f hf R (by positivity)
    filter_upwards [hAll] with t ht
    have hBall : ∀ R : ℕ, dimH (f ⁻¹' {t} ∩ Metric.closedBall 0 R) ≤ n := by
      intro R
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hε)
      have h1 : ENNReal.ofReal (1 / ((j : ℝ) + 1)) ≤ ε := by
        have hle : ENNReal.ofReal (1 / ((j : ℝ) + 1)) ≤ ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_le_ofReal hj.le
        simpa using hle
      exact (ht R j).trans (by gcongr)
    have hUnion : f ⁻¹' {t} = ⋃ R : ℕ, f ⁻¹' {t} ∩ Metric.closedBall 0 R := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro hx
        obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
        exact ⟨R, hx, hR⟩
      · rintro ⟨_, hx, _⟩; exact hx
    rw [hUnion, dimH_iUnion]
    exact iSup_le hBall
  filter_upwards [hUpper, OMA.P_mo_355355.ae_btwn_of_locallyLipschitz n f] with t htUp htLow
  rcases htLow with hEmpty | ⟨a, b, ha, hb⟩
  · exact Or.inl hEmpty
  · exact Or.inr (le_antisymm htUp (OMA.P_mo_355355.le_dimH_of_btwn n f hf a b ha hb))

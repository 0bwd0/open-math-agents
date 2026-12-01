import OMAStatements.S_mo_311307

noncomputable section

namespace OMA.Renyi

open OMA.S_mo_311307

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal

theorem corr_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (hu : ∀ i, ‖u i‖^2 ≤ 1)
    (hc : ∀ i, Tendsto (fun n => ⟪u i, u n⟫_ℝ) atTop (𝓝 0))
    (g : E) {c : ℝ} (hcpos : 0 < c) : ∀ᶠ n in atTop, ⟪g,u n⟫_ℝ < c := by
  by_contra hn
  have hb : ∃ᶠ n in atTop, c ≤ ⟪g,u n⟫_ℝ := by simpa [Filter.Frequently] using hn
  let step := c/2
  have hp : 0 < step := by dsimp [step]; positivity
  have hstep : 2 * step = c := by dsimp [step]; ring
  have improve (m : ℕ) : ∃ w : E, Tendsto (fun n => ⟪w,u n⟫_ℝ) atTop (𝓝 0) ∧
      ‖g-w‖^2 ≤ ‖g‖^2 - (m:ℝ)*step^2 := by
    induction m with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨w, hw, hdist⟩ := ih
      obtain ⟨i, hgi, hwi⟩ := (hb.and_eventually (hw.eventually_lt_const hp)).exists
      have hinner : step ≤ ⟪g-w,u i⟫_ℝ := by rw [inner_sub_left]; linarith
      refine ⟨w+step • u i, ?_, ?_⟩
      · simp only [inner_add_left, real_inner_smul_left]
        simpa using hw.add ((hc i).const_mul step)
      · rw [← sub_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hp, mul_pow, Nat.cast_succ]
        nlinarith [mul_le_mul_of_nonneg_left (hu i) (sq_nonneg step),
          mul_le_mul_of_nonneg_left hinner hp.le]
  obtain ⟨m, hm⟩ := exists_nat_gt (‖g‖^2 / step^2)
  obtain ⟨w, _, hw⟩ := improve m
  have hprod := (div_lt_iff₀ (sq_pos_of_pos hp)).mp hm
  linarith [sq_nonneg ‖g-w‖]

theorem corr_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (hu : ∀ i, ‖u i‖^2 ≤ 1)
    (hc : ∀ i, Tendsto (fun n => ⟪u i, u n⟫_ℝ) atTop (𝓝 0))
    (g : E) : Tendsto (fun n => ⟪g,u n⟫_ℝ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [corr_upper u hu hc (-g) (neg_pos.mpr ha)] with n hn
    rw [inner_neg_left] at hn
    linarith
  · exact fun _ ha => corr_upper u hu hc g ha

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [hpμ : IsProbabilityMeasure μ]

def ind {A : Set X} (ha : MeasurableSet A) : Lp ℝ 2 μ :=
  indicatorConstLp 2 ha (measure_ne_top μ A) 1

def centered {A : Set X} (ha : MeasurableSet A) : Lp ℝ 2 μ :=
  ind μ ha - μ.real A • ind μ MeasurableSet.univ

theorem covariance {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ⟪centered μ ha, centered μ hb⟫_ℝ = μ.real (A ∩ B) - μ.real A * μ.real B := by
  simp only [centered, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, ind, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
    inter_univ, univ_inter, probReal_univ, mul_one]
  ring

include hpμ in
theorem renyi {T : X → X} (hT : MeasurePreserving T μ μ) :
    Strong μ T ↔ Diagonal μ T := by
  constructor
  · intro h A hA
    simpa [pow_two] using h A A hA hA
  intro h A B hA hB
  let S (n : ℕ) := (T^[n]) ⁻¹' B
  have hs (n : ℕ) : MeasurableSet (S n) := (hT.iterate n).measurable hB
  have hμ (n : ℕ) : μ.real (S n) = μ.real B :=
    (hT.iterate n).measureReal_preimage hB.nullMeasurableSet
  let u (n : ℕ) := centered μ (hs n)
  have hu (n : ℕ) : ‖u n‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪centered μ (hs n), centered μ (hs n)⟫_ℝ ≤ _
    rw [covariance, inter_self]
    nlinarith [measureReal_le_one (μ := μ) (s := S n), sq_nonneg (μ.real (S n))]
  have hc (i : ℕ) : Tendsto (fun n => ⟪u i,u n⟫_ℝ) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat i).mp
    have hshift (n : ℕ) : S i ∩ S (n+i) = (T^[i]) ⁻¹' (B ∩ S n) := by
      ext x
      simp [S, Function.iterate_add_apply]
    have hm (n : ℕ) : ⟪u i, u (n+i)⟫_ℝ = μ.real (B ∩ S n) - μ.real B ^ 2 := by
      rw [show ⟪u i, u (n+i)⟫_ℝ = _ from covariance μ (hs i) (hs (n+i)),
        hshift, (hT.iterate i).measureReal_preimage (hB.inter (hs n)).nullMeasurableSet,
        hμ, hμ, sq]
    simp_rw [hm]
    have ht := (h B hB).sub_const (μ.real B ^ 2)
    rw [sub_self] at ht
    exact ht
  have hlim := (corr_limit u hu hc (centered μ hA)).add_const (μ.real A * μ.real B)
  simpa [u, covariance, hμ, S] using hlim

end OMA.Renyi

end

theorem OMA.solution : type_of% @OMA.S_mo_311307.main := by
  intro X m μ hp T hT
  exact OMA.Renyi.renyi μ hT

import OMAStatements.S_mo_479774

namespace OMA.X_mo_479774

open OMA.S_mo_479774 MeasureTheory ProbabilityTheory
open scoped BigOperators

abbrev Cantor := ℕ → Bool
abbrev X := C(Cantor, ℝ)
abbrev K := DualBall X × DualBall X
noncomputable abbrev M := BilinearRestrictions X X

noncomputable def fair : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

instance : IsProbabilityMeasure fair := by
  unfold fair
  infer_instance

noncomputable def μ : Measure Cantor := Measure.infinitePi (fun _ : ℕ => fair)

instance : IsProbabilityMeasure μ := by
  unfold μ
  infer_instance

/-- The evaluation at a point of Cantor space is in the dual unit ball. -/
noncomputable def dirac (x : Cantor) : DualBall X :=
  ⟨StrongDual.toWeakDual (ContinuousMap.evalCLM ℝ x), by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun f => by simpa using f.norm_coe_le_norm x))⟩

theorem continuous_dirac : Continuous dirac :=
  (WeakDual.continuous_of_continuous_eval fun f : X => f.continuous).subtype_mk _

/-- Average the values of a bilinear restriction on pairs of equal evaluations. -/
noncomputable def diagonalAverage : StrongDual ℝ M :=
  let f : M →ₗ[ℝ] ℝ :=
    { toFun := fun T => ∫ x, T.val (dirac x, dirac x) ∂μ
      map_add' := by
        intro T S
        apply integral_add
        · exact Continuous.integrable_of_hasCompactSupport
            (T.val.continuous.comp (continuous_dirac.prodMk continuous_dirac))
            (HasCompactSupport.of_compactSpace _)
        · exact Continuous.integrable_of_hasCompactSupport
            (S.val.continuous.comp (continuous_dirac.prodMk continuous_dirac))
            (HasCompactSupport.of_compactSpace _)
      map_smul' := by
        intro c T
        exact integral_smul c (fun x => T.val (dirac x, dirac x)) }
  f.mkContinuous 1 fun T => by
    simpa [f] using norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all _ (fun x => T.val.norm_coe_le_norm (dirac x, dirac x)))

/-- Rank-one test from the product of two fixed-vector evaluations. -/
noncomputable def rankOne (f g : X) : M :=
  ⟨⟨fun p => p.1.val f * p.2.val g,
    ((WeakDual.eval_continuous f).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((WeakDual.eval_continuous g).comp (continuous_subtype_val.comp continuous_snd))⟩,
    ⟨(LinearMap.mul ℝ ℝ).compl₁₂
      (((topDualPairing ℝ X).flip f).comp WeakDual.toStrongDual.toLinearMap)
      (((topDualPairing ℝ X).flip g).comp WeakDual.toStrongDual.toLinearMap), fun _ => rfl⟩⟩

theorem eval_le (p : DualBall X) (f : X) : ‖p.val f‖ ≤ ‖f‖ := by
  have hp : ‖WeakDual.toStrongDual p.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using p.property
  exact ((WeakDual.toStrongDual p.val).le_opNorm f).trans
    (by simpa using mul_le_mul_of_nonneg_right hp (norm_nonneg f))

theorem norm_rankOne (f g : X) : ‖rankOne f g‖ ≤ ‖f‖ * ‖g‖ := by
  change ‖(rankOne f g).val‖ ≤ _
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg g))).mpr
  intro p
  change ‖p.1.val f * p.2.val g‖ ≤ _
  exact (norm_mul _ _).le.trans (mul_le_mul (eval_le p.1 f) (eval_le p.2 g)
    (norm_nonneg _) (norm_nonneg _))

def sign (b : Bool) : ℝ := if b then 1 else -1

def coord (i : ℕ) : X :=
  ⟨fun x => sign (x i), (continuous_of_discreteTopology (f := sign)).comp (continuous_apply i)⟩

theorem norm_coord_le (i : ℕ) : ‖coord i‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  change ‖sign (x i)‖ ≤ 1
  cases x i <;> simp [sign]

theorem sign_mean (i : ℕ) : ∫ x, coord i x ∂μ = 0 := by
  have hsign : Measurable sign := Measurable.of_discrete
  have hmap : Measure.map (fun x : Cantor => x i) μ = fair :=
    Measure.infinitePi_map_eval (fun _ : ℕ => fair) i
  calc
    (∫ x, coord i x ∂μ) = ∫ b, sign b ∂Measure.map (fun x : Cantor => x i) μ :=
      (integral_map (μ := μ) (φ := fun x : Cantor => x i) (f := sign)
        (measurable_pi_apply i).aemeasurable hsign.aestronglyMeasurable).symm
    _ = 0 := by
      rw [hmap]
      norm_num [fair, integral_bernoulliMeasure, sign]

theorem different_coords_integral {i j : ℕ} (hij : i ≠ j) :
    ∫ x, (coord i x - coord j x) ^ 2 ∂μ = 2 := by
  have hsign : Measurable sign := Measurable.of_discrete
  have hi : iIndepFun (fun i (x : Cantor) => sign (x i)) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => fair) fun _ => hsign
  have hpair : (∫ x, coord i x * coord j x ∂μ) =
      (∫ x, coord i x ∂μ) * (∫ x, coord j x ∂μ) :=
    (hi.indepFun hij).integral_fun_mul_eq_mul_integral
      (coord i).continuous.measurable.aestronglyMeasurable
      (coord j).continuous.measurable.aestronglyMeasurable
  have hzero : ∫ x, coord i x * coord j x ∂μ = 0 := by
    rw [hpair, sign_mean, zero_mul]
  have hsq (i : ℕ) (x : Cantor) : coord i x ^ 2 = 1 := by
    change sign (x i) ^ 2 = 1
    cases x i <;> norm_num [sign]
  have hi' : Integrable (fun x => coord i x * coord j x) μ :=
    ((coord i).continuous.mul (coord j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x, (2 : ℝ) - 2 * (coord i x * coord j x) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      nlinarith [hsq i x, hsq j x]
    _ = 2 := by
      rw [integral_sub (integrable_const _) (hi'.const_mul 2), integral_const_mul, hzero]
      simp

/-- Some two coordinates are arbitrarily close on any finite set of dual tests. -/
theorem close_coord (F : Finset K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ i j : ℕ, i ≠ j ∧ ∀ p ∈ F, ‖p.1.val (coord i - coord j)‖ < δ := by
  classical
  let v (i : ℕ) (p : (F : Set K)) : ℝ := p.val.1.val (coord i)
  have hcompact : IsCompact (Set.pi Set.univ fun _ : (F : Set K) => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hv (i : ℕ) : v i ∈ Set.pi Set.univ (fun _ : (F : Set K) => Set.Icc (-1 : ℝ) 1) := by
    intro p _
    exact abs_le.mp (by exact (eval_le p.val.1 (coord i)).trans (norm_coord_le i))
  obtain ⟨u, _, sub, hsub, hconv⟩ := hcompact.isSeqCompact hv
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hconv (δ / 2) (half_pos hδ)
  have hnear : dist (v (sub n)) (v (sub (n + 1))) < δ := by
    have h₁ := hn n le_rfl
    have h₂ := hn (n + 1) (Nat.le_succ n)
    change dist (v (sub n)) u < δ / 2 at h₁
    change dist (v (sub (n + 1))) u < δ / 2 at h₂
    have htri := dist_triangle_right (v (sub n)) (v (sub (n+1))) u
    linarith
  refine ⟨sub n, sub (n+1), (hsub (Nat.lt_succ_self n)).ne, fun p hp => ?_⟩
  rw [map_sub]
  exact (dist_le_pi_dist _ _ (⟨p, hp⟩ : (F : Set K))).trans_lt hnear

end OMA.X_mo_479774

open OMA.S_mo_479774 OMA.X_mo_479774 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479774.main) := by
  classical
  intro h
  letI : SeminormedAddCommGroup M := Submodule.seminormedAddCommGroup M
  letI : NormedSpace ℝ M := Submodule.normedSpace M
  obtain ⟨A, hA, hnear⟩ := (h X X).exists_dist_lt diagonalAverage (by norm_num : 0 < (1 / 8 : ℝ))
  obtain ⟨coeff, hcoeff⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hA
  subst A
  let C : ℝ := ∑ p ∈ coeff.support, ‖coeff p‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let δ : ℝ := 1 / (2 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨i, j, hij, hclose⟩ := close_coord coeff.support hδ
  let d := coord i - coord j
  let T := rankOne d d
  have hd : ‖d‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [norm_coord_le i, norm_coord_le j])
  have hT : ‖T‖ ≤ 4 :=
    (norm_rankOne d d).trans ((mul_le_mul hd hd (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have havg : diagonalAverage T = 2 := by
    change (∫ x, (coord i x - coord j x) * (coord i x - coord j x) ∂μ) = 2
    simpa only [pow_two] using different_coords_integral hij
  have hsmall : ‖(Finsupp.linearCombination ℝ (evaluation X X) coeff) T‖ ≤ 1 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_apply]
    calc
      _ ≤ ∑ p ∈ coeff.support, ‖(coeff p • evaluation X X p) T‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ coeff.support, ‖coeff p‖ * (δ * 2) := by
        apply Finset.sum_le_sum
        intro p hp
        change ‖coeff p * (p.1.val d * p.2.val d)‖ ≤ _
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hclose p hp).le ((eval_le p.2 d).trans hd) (norm_nonneg _) hδ.le)
          (norm_nonneg _)
      _ = C * (δ * 2) := by rw [Finset.sum_mul]
      _ ≤ 1 := by
        dsimp [δ]
        have hpos : 0 < 2 * (C + 1) := by positivity
        rw [one_div, ← mul_assoc, mul_comm C, mul_assoc, inv_mul_le_iff₀ hpos]
        linarith
  have hnorm : ‖diagonalAverage - Finsupp.linearCombination ℝ (evaluation X X) coeff‖ <
      (1 / 8 : ℝ) := by simpa only [dist_eq_norm, Finsupp.linearCombination_apply] using hnear
  have htest : ‖(diagonalAverage - Finsupp.linearCombination ℝ (evaluation X X) coeff) T‖ ≤
      (1 / 8 : ℝ) * 4 :=
    ((diagonalAverage - Finsupp.linearCombination ℝ (evaluation X X) coeff).le_opNorm T).trans
      (mul_le_mul hnorm.le hT (norm_nonneg _) (by norm_num))
  rw [sub_apply, havg, Real.norm_eq_abs] at htest
  rw [Real.norm_eq_abs] at hsmall
  linarith [(abs_le.mp htest).2, (abs_le.mp hsmall).2]

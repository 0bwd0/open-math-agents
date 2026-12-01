import OMAStatements.S_mo_428658
import Mathlib

open MeasureTheory
open scoped Matrix

private lemma one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have hsum := Real.hasSum_cosh x
  rw [Real.cosh_eq_tsum]
  have hle := hsum.summable.sum_le_tsum ({0, 1} : Finset ℕ) (fun k _ => by
    apply div_nonneg
    · rw [pow_mul]
      exact pow_nonneg (sq_nonneg x) k
    · positivity)
  simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using hle

private lemma continuous_matrix_entry {n : ℕ} (i j : Fin n) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) := by
  have h1 : Continuous (fun A : Fin n → Fin n → ℝ => A i) := continuous_apply i
  have h2 : Continuous (fun f : Fin n → ℝ => f j) := continuous_apply j
  exact h2.comp h1

private lemma continuous_mul_transpose {n : ℕ} :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A * Aᵀ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact continuous_finsetSum _ fun k _ =>
    (continuous_matrix_entry i k).mul (continuous_matrix_entry j k)

private lemma isCompact_orthogonalGroup (n : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n =>
      Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have hset : (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
        (fun A : Matrix (Fin n) (Fin n) ℝ => A * Aᵀ) ⁻¹' {1} := by
      ext A
      simp [Matrix.mem_orthogonalGroup_iff]
    rw [hset]
    exact isClosed_singleton.preimage continuous_mul_transpose
  refine hbox.of_isClosed_subset hclosed fun A hA i _ j _ => ?_
  let B : Matrix (Fin n) (Fin n) ℝ := A
  have hA' : B * Bᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hA
  have hrow : ∑ k : Fin n, A i k ^ 2 = 1 := by
    have h1 := congrFun (congrFun hA' i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h1
  have hle : A i j ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
  have habs : |A i j| ≤ 1 := by
    nlinarith [sq_abs (A i j), abs_nonneg (A i j)]
  exact abs_le.mp habs

private lemma compactSpace_orthogonalGroup (n : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  isCompact_iff_compactSpace.mp (isCompact_orthogonalGroup n)

private lemma continuous_entry {n : ℕ} (i j : Fin n) :
    Continuous (fun R : Matrix.orthogonalGroup (Fin n) ℝ => R.1 i j) :=
  (continuous_matrix_entry i j).comp continuous_subtype_val

private lemma isTopologicalGroup_orthogonalGroup (n : ℕ) :
    IsTopologicalGroup (Matrix.orthogonalGroup (Fin n) ℝ) := by
  have hmul : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
      Matrix.orthogonalGroup (Fin n) ℝ => p.1 * p.2) := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.mul_apply]
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((continuous_entry i k).comp continuous_fst).mul
      ((continuous_entry k j).comp continuous_snd)
  have hinv : Continuous (fun R : Matrix.orthogonalGroup (Fin n) ℝ => R⁻¹) := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_entry j i
  exact { continuous_mul := hmul, continuous_inv := hinv }

private lemma isMulRightInvariant_of_haar_prob {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ.IsMulRightInvariant := by
  constructor
  intro g
  let ν : Measure G := Measure.map (· * g) μ
  have hcont : Continuous (fun x : G => x * g) := continuous_mul_const g
  have hmeas : Measurable (fun x : G => x * g) := hcont.measurable
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have : ν.IsMulLeftInvariant := by
    constructor
    intro h
    dsimp [ν]
    rw [Measure.map_map (continuous_const_mul h).measurable hmeas]
    have hcomp : (fun x : G => h * x) ∘ (fun x : G => x * g) =
        (fun x : G => x * g) ∘ (fun x : G => h * x) := by
      funext x
      simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hmeas (continuous_const_mul h).measurable,
      MeasureTheory.map_mul_left_eq_self]
  have : ν.IsOpenPosMeasure := by
    constructor
    intro U hU hne
    dsimp [ν]
    rw [Measure.map_apply hmeas hU.measurableSet]
    have hpre_open : IsOpen ((fun x : G => x * g) ⁻¹' U) := hU.preimage hcont
    obtain ⟨u, hu⟩ := hne
    have hpre_ne : ((fun x : G => x * g) ⁻¹' U).Nonempty := ⟨u * g⁻¹, by simpa using hu⟩
    exact hpre_open.measure_ne_zero μ hpre_ne
  have : ν.IsHaarMeasure := {}
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν μ

private lemma continuous_trace_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun R : Matrix.orthogonalGroup (Fin n) ℝ => Matrix.trace (R.1 * M)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_entry i j).mul continuous_const

private def negOneOrth (n : ℕ) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨-1, by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp⟩

private def signDiag {n : ℕ} (a : Fin n) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.diagonal (fun i => if i = a then (-1 : ℝ) else 1), by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      by_cases ha : i = a <;> simp [ha]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]⟩

private def swapOrth {n : ℕ} (a b : Fin n) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.of (fun i j : Fin n => if j = Equiv.swap a b i then (1 : ℝ) else 0), by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]⟩

private lemma signDiag_mul_apply {n : ℕ} (a i j : Fin n) (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    (signDiag a * R).1 i j = (if i = a then -1 else 1) * R.1 i j := by
  simp [signDiag, Matrix.diagonal_mul]

private lemma mul_signDiag_apply {n : ℕ} (a i j : Fin n) (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    (R * signDiag a).1 i j = R.1 i j * (if j = a then -1 else 1) := by
  simp [signDiag, Matrix.mul_diagonal]

private lemma swapOrth_mul_apply {n : ℕ} (a b i j : Fin n) (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    (swapOrth a b * R).1 i j = R.1 (Equiv.swap a b i) j := by
  simp [swapOrth, Matrix.mul_apply]

private lemma mul_swapOrth_apply {n : ℕ} (a b i j : Fin n) (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    (R * swapOrth a b).1 i j = R.1 i (Equiv.swap a b j) := by
  simp only [Matrix.UnitaryGroup.mul_val, swapOrth, Matrix.mul_apply, Matrix.of_apply, mul_ite,
    mul_one, mul_zero]
  have hiff : ∀ x : Fin n, j = Equiv.swap a b x ↔ x = Equiv.swap a b j := by
    intro x
    constructor <;> intro h <;> simp [h]
  simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma integral_entry_mul_eq_zero_of_ne_left {n : ℕ}
    [MeasurableSpace (Matrix.orthogonalGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ)]
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    {i j k l : Fin n} (hik : i ≠ k) :
    ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, R.1 i j * R.1 k l ∂μ = 0 := by
  have h := MeasureTheory.integral_mul_left_eq_self
    (fun R : Matrix.orthogonalGroup (Fin n) ℝ => R.1 i j * R.1 k l) (signDiag i) (μ := μ)
  have hneg : (fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
      (signDiag i * R).1 i j * (signDiag i * R).1 k l) =
      fun R => -(R.1 i j * R.1 k l) := by
    funext R
    rw [signDiag_mul_apply, signDiag_mul_apply]
    simp [hik.symm]
  rw [hneg, integral_neg] at h
  linarith

private lemma integral_entry_mul_eq_zero_of_ne_right {n : ℕ}
    [MeasurableSpace (Matrix.orthogonalGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ)]
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsMulRightInvariant]
    {i j k l : Fin n} (hjl : j ≠ l) :
    ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, R.1 i j * R.1 k l ∂μ = 0 := by
  have h := MeasureTheory.integral_mul_right_eq_self
    (fun R : Matrix.orthogonalGroup (Fin n) ℝ => R.1 i j * R.1 k l) (signDiag j) (μ := μ)
  have hneg : (fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
      (R * signDiag j).1 i j * (R * signDiag j).1 k l) =
      fun R => -(R.1 i j * R.1 k l) := by
    funext R
    rw [mul_signDiag_apply, mul_signDiag_apply]
    simp [hjl.symm]
  rw [hneg, integral_neg] at h
  linarith

private lemma integral_entry_sq_eq {n : ℕ}
    [MeasurableSpace (Matrix.orthogonalGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ)]
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (i j i' j' : Fin n) :
    ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, R.1 i j ^ 2 ∂μ =
      ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, R.1 i' j' ^ 2 ∂μ := by
  have h1 := MeasureTheory.integral_mul_left_eq_self
    (fun R : Matrix.orthogonalGroup (Fin n) ℝ => R.1 i j ^ 2) (swapOrth i i') (μ := μ)
  have h1' : ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, R.1 i' j ^ 2 ∂μ =
      ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, R.1 i j ^ 2 ∂μ := by
    simpa [swapOrth_mul_apply] using h1
  have h2 := MeasureTheory.integral_mul_right_eq_self
    (fun R : Matrix.orthogonalGroup (Fin n) ℝ => R.1 i' j ^ 2) (swapOrth j j') (μ := μ)
  have h2' : ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, R.1 i' j' ^ 2 ∂μ =
      ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, R.1 i' j ^ 2 ∂μ := by
    simpa [mul_swapOrth_apply] using h2
  linarith

private lemma integral_entry_sq_eq_inv {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Matrix.orthogonalGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ)]
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (i j : Fin n) :
    ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, R.1 i j ^ 2 ∂μ = (n : ℝ)⁻¹ := by
  have : CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) := compactSpace_orthogonalGroup n
  have hsum_eq : ∀ R : Matrix.orthogonalGroup (Fin n) ℝ,
      ∑ k : Fin n, R.1 i k ^ 2 = 1 := by
    intro R
    have hR : R.1 * R.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp R.2
    have h1 := congrFun (congrFun hR i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h1
  have hint : ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, (∑ k : Fin n, R.1 i k ^ 2) ∂μ = 1 := by
    simp [hsum_eq]
  rw [integral_finsetSum] at hint
  · have hconst : ∀ k : Fin n,
        ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, R.1 i k ^ 2 ∂μ =
        ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, R.1 i j ^ 2 ∂μ :=
      fun k => integral_entry_sq_eq μ i k i j
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hint
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    field_simp [hn']
    linarith
  · intro k _
    exact ((continuous_entry i k).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma trace_transpose_mul_eq_sum_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (M.transpose * M) = ∑ i : Fin n, ∑ j : Fin n, M j i ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma integral_trace_mul_sq {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Matrix.orthogonalGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ)]
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Matrix.trace (R.1 * M) ^ 2 ∂μ =
      Matrix.trace (M.transpose * M) / (n : ℝ) := by
  have : CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) := compactSpace_orthogonalGroup n
  have hexpand : ∀ R : Matrix.orthogonalGroup (Fin n) ℝ,
      Matrix.trace (R.1 * M) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (M j i * M l k) * (R.1 i j * R.1 k l) := by
    intro R
    simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hexpand]
  have hint_term : ∀ i j k l : Fin n,
      Integrable (fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
        (M j i * M l k) * (R.1 i j * R.1 k l)) μ := fun i j k l =>
    (continuous_const.mul ((continuous_entry i j).mul (continuous_entry k l))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun l _ => hint_term i j k l]
  have hstep : ∀ i : Fin n,
      ∫ R : Matrix.orthogonalGroup (Fin n) ℝ,
        (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (M j i * M l k) * (R.1 i j * R.1 k l)) ∂μ =
      ∑ j : Fin n, M j i ^ 2 * (n : ℝ)⁻¹ := by
    intro i
    rw [integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun l _ => hint_term i j k l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => hint_term i j k l]
    rw [Finset.sum_eq_single i]
    · rw [integral_finsetSum _ fun l _ => hint_term i j i l]
      rw [Finset.sum_eq_single j]
      · rw [integral_const_mul]
        have hsq : (fun R : Matrix.orthogonalGroup (Fin n) ℝ => R.1 i j * R.1 i j) =
            fun R => R.1 i j ^ 2 := by
          funext R; rw [sq]
        rw [hsq, integral_entry_sq_eq_inv hn μ i j, sq]
      · intro l _ hlj
        rw [integral_const_mul, integral_entry_mul_eq_zero_of_ne_right μ hlj.symm, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hki
      rw [integral_finsetSum _ fun l _ => hint_term i j k l]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [integral_const_mul, integral_entry_mul_eq_zero_of_ne_left μ hki.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hstep, ← Finset.sum_mul, trace_transpose_mul_eq_sum_sq, div_eq_mul_inv]

theorem OMA.solution : type_of% @OMA.S_mo_428658.main := by
  intro n hn _ _ μ _ _ M
  have : CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) := compactSpace_orthogonalGroup n
  have : IsTopologicalGroup (Matrix.orthogonalGroup (Fin n) ℝ) :=
    isTopologicalGroup_orthogonalGroup n
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_haar_prob μ
  have hint_exp : Integrable
      (fun R : Matrix.orthogonalGroup (Fin n) ℝ => Real.exp (Matrix.trace (R.1 * M))) μ :=
    (Real.continuous_exp.comp (continuous_trace_mul M)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_exp_neg : Integrable
      (fun R : Matrix.orthogonalGroup (Fin n) ℝ => Real.exp (-Matrix.trace (R.1 * M))) μ :=
    (Real.continuous_exp.comp (continuous_trace_mul M).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_cosh : Integrable
      (fun R : Matrix.orthogonalGroup (Fin n) ℝ => Real.cosh (Matrix.trace (R.1 * M))) μ :=
    (Real.continuous_cosh.comp (continuous_trace_mul M)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpart1 :
      ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (Matrix.trace (R.1 * M)) ∂μ =
        ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.cosh (Matrix.trace (R.1 * M)) ∂μ := by
    have hneg_eq :
        ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (-Matrix.trace (R.1 * M)) ∂μ =
          ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (Matrix.trace (R.1 * M)) ∂μ := by
      have h := MeasureTheory.integral_mul_left_eq_self
        (fun R : Matrix.orthogonalGroup (Fin n) ℝ => Real.exp (Matrix.trace (R.1 * M)))
        (negOneOrth n) (μ := μ)
      have hfun : (fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
          Real.exp (Matrix.trace ((negOneOrth n * R).1 * M))) =
          fun R => Real.exp (-Matrix.trace (R.1 * M)) := by
        funext R
        simp [negOneOrth, Matrix.trace_neg]
      rw [hfun] at h
      exact h
    have hcosh_def : (fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
        Real.cosh (Matrix.trace (R.1 * M))) =
        fun R => (Real.exp (Matrix.trace (R.1 * M)) + Real.exp (-Matrix.trace (R.1 * M))) / 2 := by
      funext R
      exact Real.cosh_eq _
    rw [hcosh_def, integral_div, integral_add hint_exp hint_exp_neg, hneg_eq]
    ring
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · intro U V
    have htr : ∀ R : Matrix.orthogonalGroup (Fin n) ℝ,
        Matrix.trace (R.1 * (U.1 * M * V.1)) = Matrix.trace ((V * R * U).1 * M) := by
      intro R
      simp only [Matrix.UnitaryGroup.mul_val]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp [Matrix.mul_assoc]
    simp_rw [htr]
    have h1 := MeasureTheory.integral_mul_right_eq_self
      (fun R : Matrix.orthogonalGroup (Fin n) ℝ => Real.exp (Matrix.trace (R.1 * M))) U (μ := μ)
    have h2 := MeasureTheory.integral_mul_left_eq_self
      (fun R : Matrix.orthogonalGroup (Fin n) ℝ => Real.exp (Matrix.trace ((R * U).1 * M))) V
      (μ := μ)
    exact h2.trans h1
  · rw [hpart1]
    have hint_sq : Integrable
        (fun R : Matrix.orthogonalGroup (Fin n) ℝ => Matrix.trace (R.1 * M) ^ 2 / 2) μ :=
      (((continuous_trace_mul M).pow 2).div_const 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_lhs : Integrable
        (fun R : Matrix.orthogonalGroup (Fin n) ℝ => 1 + Matrix.trace (R.1 * M) ^ 2 / 2) μ :=
      (integrable_const (1 : ℝ)).add hint_sq
    have hmono := integral_mono hint_lhs hint_cosh
      (fun R => one_add_sq_div_two_le_cosh (Matrix.trace (R.1 * M)))
    rw [integral_add (integrable_const (1 : ℝ)) hint_sq, integral_const, integral_div,
      integral_trace_mul_sq hn μ M] at hmono
    simpa [div_div, mul_comm] using hmono
  · rw [hpart1]
    have hbound : ∀ R : Matrix.orthogonalGroup (Fin n) ℝ,
        Real.cosh (Matrix.trace (R.1 * M)) ≤
          Real.cosh (Real.sqrt ((n : ℝ) * Matrix.trace (M.transpose * M))) := by
      intro R
      rw [Real.cosh_le_cosh, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq_le : Matrix.trace (R.1 * M) ^ 2 ≤ (n : ℝ) * Matrix.trace (M.transpose * M) := by
        have htr_prod : Matrix.trace (R.1 * M) =
            ∑ p : Fin n × Fin n, R.1 p.1 p.2 * M p.2 p.1 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
        rw [htr_prod]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
          (fun p => R.1 p.1 p.2) (fun p => M p.2 p.1)
        have hRsum : ∑ p : Fin n × Fin n, R.1 p.1 p.2 ^ 2 = (n : ℝ) := by
          rw [Fintype.sum_prod_type]
          have hrow : ∀ i : Fin n, ∑ j : Fin n, R.1 i j ^ 2 = 1 := by
            intro i
            have hR : R.1 * R.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp R.2
            have h1 := congrFun (congrFun hR i) i
            simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h1
          simp [hrow]
        have hMsum : ∑ p : Fin n × Fin n, M p.2 p.1 ^ 2 = Matrix.trace (M.transpose * M) := by
          rw [Fintype.sum_prod_type, trace_transpose_mul_eq_sum_sq]
        rw [hRsum, hMsum] at hcs
        exact hcs
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq_eq_abs] at hsqrt
    have hmono := integral_mono hint_cosh
      (integrable_const (Real.cosh (Real.sqrt ((n : ℝ) * Matrix.trace (M.transpose * M))))) hbound
    simpa [integral_const] using hmono

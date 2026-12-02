import OMAStatements.S_mo_377460

open OMA.S_mo_377460
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace OMA.S_mo_377460

private lemma imbalance_nonneg (d b c : ℂ) : 0 ≤ imbalance d b c := by
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma radius_nonneg (d b c : ℂ) : 0 ≤ squaredRadius d b c :=
  add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (Complex.normSq_nonneg _)

private lemma imbalance_le_one (d b c : ℂ) : imbalance d b c ≤ 1 := by
  by_cases hz : squaredRadius d b c = 0
  · simp [imbalance, hz]
  have hrad : 0 < squaredRadius d b c :=
    lt_of_le_of_ne (radius_nonneg d b c) (Ne.symm hz)
  have habs : |Complex.normSq b - Complex.normSq c| ≤ squaredRadius d b c := by
    rw [abs_le]
    unfold squaredRadius
    have hd := Complex.normSq_nonneg d
    have hb := Complex.normSq_nonneg b
    have hc := Complex.normSq_nonneg c
    constructor <;> linarith
  rw [imbalance, div_le_one (sq_pos_of_pos hrad)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma correction_hom (k d b c : ℂ) :
    correction (k * d) (k * b) (k * c) = k * correction d b c := by
  by_cases hk : k = 0
  · simp [hk, correction]
  have hscale : Complex.normSq k ^ 2 ≠ 0 :=
    pow_ne_zero _ (mt Complex.normSq_eq_zero.mp hk)
  have hradius : squaredRadius (k * d) (k * b) (k * c) =
      Complex.normSq k * squaredRadius d b c := by
    simp only [squaredRadius, Complex.normSq_mul]
    ring
  have hnum : Complex.normSq (k * b) - Complex.normSq (k * c) =
      Complex.normSq k * (Complex.normSq b - Complex.normSq c) := by
    simp only [Complex.normSq_mul, mul_sub]
  have hratio : imbalance (k * d) (k * b) (k * c) = imbalance d b c := by
    simp only [imbalance, hradius, hnum, mul_pow]
    exact mul_div_mul_left _ _ hscale
  rw [correction, hratio, correction, mul_assoc]

private lemma mean_add (A B : QubitMatrix) :
    diagonalMean (A + B) = diagonalMean A + diagonalMean B := by
  simp only [diagonalMean, Matrix.add_apply]
  ring

private lemma difference_add (A B : QubitMatrix) :
    diagonalDifference (A + B) = diagonalDifference A + diagonalDifference B := by
  simp only [diagonalDifference, Matrix.add_apply]
  ring

private lemma quasi_hom (k : ℂ) (A : QubitMatrix) : quasiState (k • A) = k * quasiState A := by
  have hmean : diagonalMean (k • A) = k * diagonalMean A := by
    simp only [diagonalMean, Matrix.smul_apply, smul_eq_mul]
    ring
  have hdiff : diagonalDifference (k • A) = k * diagonalDifference A := by
    simp only [diagonalDifference, Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [quasiState, hmean, hdiff, Matrix.smul_apply, smul_eq_mul, correction_hom, mul_add]

private lemma collinear (d b c e f g : ℂ)
    (hd : d * f = e * b) (hb : d * g = e * c) (hc : b * g = f * c)
    (hn : d ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ k : ℂ, e = k * d ∧ f = k * b ∧ g = k * c := by
  have solve (u v w x : ℂ) (hu : u ≠ 0) (h : u * x = v * w) :
      x = (v / u) * w := by
    rw [div_mul_eq_mul_div, eq_div_iff hu, mul_comm x u]
    exact h
  rcases hn with hn | hn | hn
  · refine ⟨e / d, ?_, solve d e b f hn hd, solve d e c g hn hb⟩
    rw [div_mul_cancel₀ _ hn]
  · refine ⟨f / b, solve b f d e hn ?_, ?_, solve b f c g hn hc⟩
    · linear_combination -hd
    · rw [div_mul_cancel₀ _ hn]
  · refine ⟨g / c, solve c g d e hn ?_, solve c g b f hn ?_, ?_⟩
    · linear_combination -hb
    · linear_combination -hc
    · rw [div_mul_cancel₀ _ hn]

private lemma correction_add (d b c e f g : ℂ)
    (hd : d * f = e * b) (hb : d * g = e * c) (hc : b * g = f * c) :
    correction (d + e) (b + f) (c + g) = correction d b c + correction e f g := by
  by_cases hn : d ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0
  · obtain ⟨k, rfl, rfl, rfl⟩ := collinear d b c e f g hd hb hc hn
    have hp (x : ℂ) : x + k * x = (1 + k) * x := by ring
    simp only [hp, correction_hom]
  · push Not at hn
    obtain ⟨rfl, rfl, rfl⟩ := hn
    simp [correction]

private lemma quasi_add_of_commute (A B : QubitMatrix) (h : A * B = B * A) :
    quasiState (A + B) = quasiState A + quasiState B := by
  have h00 := congrArg (fun M : QubitMatrix => M 0 0) h
  have h01 := congrArg (fun M : QubitMatrix => M 0 1) h
  have h10 := congrArg (fun M : QubitMatrix => M 1 0) h
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
  have hd : diagonalDifference A * B 0 1 = diagonalDifference B * A 0 1 := by
    unfold diagonalDifference
    linear_combination h01 / 2
  have hb : diagonalDifference A * B 1 0 = diagonalDifference B * A 1 0 := by
    unfold diagonalDifference
    linear_combination -h10 / 2
  have hc : A 0 1 * B 1 0 = B 0 1 * A 1 0 := by
    linear_combination h00
  simp only [quasiState, mean_add, difference_add, Matrix.add_apply, correction_add _ _ _ _ _ _
    hd hb hc]
  ring

private lemma quasi_of_normal (A : QubitMatrix) (h : A * Aᴴ = Aᴴ * A) :
    quasiState A = A.trace / 2 := by
  have h00 := congrArg (fun M : QubitMatrix => M 0 0) h
  have hre := congrArg Complex.re h00
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hre
  have heq : Complex.normSq (A 0 1) = Complex.normSq (A 1 0) := by
    simp only [Complex.normSq_apply]
    linear_combination hre
  simp [quasiState, diagonalMean, correction, imbalance, heq, Matrix.trace, Fin.sum_univ_two]

private lemma quasi_positive (A : QubitMatrix) (hA : A.PosSemidef) : 0 ≤ quasiState A := by
  rw [quasi_of_normal A (by rw [hA.isHermitian.eq])]
  have ht := hA.trace_nonneg
  rw [div_eq_mul_inv]
  exact mul_nonneg ht (inv_nonneg.mpr (by norm_num))

private lemma norm_correction_le (d b c : ℂ) : ‖correction d b c‖ ≤ ‖d‖ := by
  rw [correction, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (imbalance_nonneg _ _ _)]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (imbalance_le_one d b c) (norm_nonneg d)

private lemma quasi_bound (A : QubitMatrix) : ‖quasiState A‖ ≤ max ‖A 0 0‖ ‖A 1 1‖ := by
  let r := imbalance (diagonalDifference A) (A 0 1) (A 1 0)
  have hr0 : 0 ≤ r := imbalance_nonneg _ _ _
  have hr1 : r ≤ 1 := imbalance_le_one _ _ _
  have hrepr : quasiState A =
      (((1 + r) / 2 : ℝ) : ℂ) * A 0 0 + (((1 - r) / 2 : ℝ) : ℂ) * A 1 1 := by
    change (A 0 0 + A 1 1) / 2 + ((A 0 0 - A 1 1) / 2) * (r : ℂ) = _
    push_cast
    ring
  rw [hrepr]
  calc
    _ ≤ ‖(((1 + r) / 2 : ℝ) : ℂ) * A 0 0‖ + ‖(((1 - r) / 2 : ℝ) : ℂ) * A 1 1‖ :=
      norm_add_le _ _
    _ ≤ (1 + r) / 2 * max ‖A 0 0‖ ‖A 1 1‖ + (1 - r) / 2 * max ‖A 0 0‖ ‖A 1 1‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (show 0 ≤ (1 + r) / 2 by linarith), abs_of_nonneg (show 0 ≤ (1 - r) / 2 by linarith)]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    _ = _ := by ring

private lemma quasi_opNorm_bound (A : QubitMatrix) : ‖quasiState A‖ ≤ ‖A‖ := by
  have hentry (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
    let x : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single j 1
    let y := (EuclideanSpace.equiv (Fin 2) ℂ).symm (A *ᵥ x)
    have hy : y i = A i j := by
      change (A *ᵥ ⇑x) i = A i j
      exact congrFun (A.mulVec_single_one j) i
    have hx : ‖x‖ = 1 := by simp [x]
    rw [← hy]
    refine (PiLp.norm_apply_le y i).trans ?_
    simpa only [hx, mul_one] using A.l2_opNorm_mulVec x
  exact (quasi_bound A).trans (max_le (hentry 0 0) (hentry 1 1))

private lemma continuous_quasi : Continuous quasiState := by
  have hmean : Continuous diagonalMean := by unfold diagonalMean; fun_prop
  have hdiff : Continuous diagonalDifference := by unfold diagonalDifference; fun_prop
  apply hmean.add
  rw [continuous_iff_continuousAt]
  intro A
  by_cases hz : squaredRadius (diagonalDifference A) (A 0 1) (A 1 0) = 0
  · have hdz : diagonalDifference A = 0 := by
      apply Complex.normSq_eq_zero.mp
      unfold squaredRadius at hz
      have hp₁ := Complex.normSq_nonneg (diagonalDifference A)
      have hp₂ := Complex.normSq_nonneg (A 0 1)
      have hp₃ := Complex.normSq_nonneg (A 1 0)
      linarith
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hdiff.continuousAt ε hε
    refine ⟨δ, hδ, fun B hB => ?_⟩
    change dist (correction (diagonalDifference B) (B 0 1) (B 1 0))
      (correction (diagonalDifference A) (A 0 1) (A 1 0)) < ε
    rw [hdz, show correction 0 (A 0 1) (A 1 0) = 0 by simp [correction], dist_zero_right]
    have hDB := hclose hB
    rw [hdz, dist_zero_right] at hDB
    exact (norm_correction_le _ _ _).trans_lt hDB
  · have h01 : Continuous (fun B : QubitMatrix => B 0 1) := by fun_prop
    have h10 : Continuous (fun B : QubitMatrix => B 1 0) := by fun_prop
    have hnum : Continuous (fun B : QubitMatrix => (Complex.normSq (B 0 1) -
        Complex.normSq (B 1 0)) ^ 2) :=
      ((Complex.continuous_normSq.comp h01).sub (Complex.continuous_normSq.comp h10)).pow 2
    have hden : Continuous (fun B : QubitMatrix => squaredRadius
        (diagonalDifference B) (B 0 1) (B 1 0) ^ 2) := by
      unfold squaredRadius
      exact (((Complex.continuous_normSq.comp hdiff).add (Complex.continuous_normSq.comp h01)).add
        (Complex.continuous_normSq.comp h10)).pow 2
    have hr : ContinuousAt (fun B : QubitMatrix => imbalance (diagonalDifference B)
        (B 0 1) (B 1 0)) A :=
      hnum.continuousAt.div hden.continuousAt (pow_ne_zero 2 hz)
    exact hdiff.continuousAt.mul (Complex.continuous_ofReal.continuousAt.comp hr)

private lemma quasi_identity : quasiState 1 = 1 := by
  norm_num [quasiState, diagonalMean, diagonalDifference, correction, Matrix.one_apply]

private lemma quasi_Z : quasiState Z = 0 := by
  norm_num [quasiState, diagonalMean, diagonalDifference, correction, imbalance, Z]

private lemma quasi_N : quasiState N = 0 := by
  norm_num [quasiState, diagonalMean, diagonalDifference, correction, N]

private lemma quasi_ZN : quasiState (Z + N) = 1 / 4 := by
  norm_num [quasiState, diagonalMean, diagonalDifference, correction, imbalance, Z, N,
    squaredRadius, Matrix.add_apply]

end OMA.S_mo_377460

theorem OMA.solution : type_of% @OMA.S_mo_377460.main := by
  exact ⟨quasi_identity, quasi_hom, quasi_add_of_commute, quasi_of_normal, quasi_positive,
    continuous_quasi, quasi_bound, quasi_opNorm_bound, quasi_Z, quasi_N, quasi_ZN⟩

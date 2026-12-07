import OMAStatements.S_mo_485909

open scoped Matrix.Norms.L2Operator Topology ENNReal
open Filter

namespace OMA.S_mo_485909

lemma entry_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) : ‖A i j‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single j (1:ℂ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ i)
  simp

def zz (j : ℕ) : Fin (2 ^ j) := ⟨0, by positivity⟩

noncomputable def row (j k : ℕ) : Block j :=
  Matrix.of fun a b => if a = zz j ∧ (b : ℕ) = k then 1 else 0

lemma row_trace (j k : ℕ) (hk : k < 2 ^ j) :
    Matrix.trace (Matrix.conjTranspose (row j k) * row j k) = 1 := by
  simp [Matrix.trace, Matrix.mul_apply, row, Matrix.conjTranspose_apply]
  have : ∀ i : Fin (2 ^ j), (∑ j_1 : Fin (2 ^ j), if j_1 = zz j ∧ (i : ℕ) = k then
      (if j_1 = zz j ∧ (i : ℕ) = k then (1:ℂ) else 0) else 0) = if (i : ℕ) = k then 1 else 0 := by
    intro i
    by_cases hi : (i : ℕ) = k <;> simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro c _ hc; rw [if_neg]; intro h; exact hc (Fin.ext h)
  · simp

lemma single_mul_row (j k : ℕ) : Matrix.single (zz j) (zz j) (1:ℂ) * row j k = row j k := by
  ext a b
  simp [Matrix.mul_apply, row, Matrix.single_apply]
  rw [Finset.sum_eq_single (zz j)]
  · by_cases ha : a = zz j <;> by_cases hb : (b : ℕ) = k <;> simp [ha, hb, eq_comm]
  · intro c _ hc; simp [hc]
  · simp

lemma row_mul_entry (j k : ℕ) (hk : k < 2 ^ j) (A : Block j) (b : Fin (2 ^ j)) :
    (row j k * A) (zz j) b = A ⟨k, hk⟩ b := by
  simp [Matrix.mul_apply, row]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro c _ hc; rw [if_neg]; intro h; exact hc (Fin.ext h)
  · simp

lemma single_proj (j : ℕ) : IsStarProjection (Matrix.single (zz j) (zz j) (1:ℂ)) := by
  rw [isStarProjection_iff']
  constructor
  · simp [Matrix.single_mul_single_same]
  · simp [Matrix.star_eq_conjTranspose]


def JJ (n : ℕ) : ℕ := Nat.log 2 (n + 1)
def KK (n : ℕ) : ℕ := n + 1 - 2 ^ JJ n

lemma KK_lt (n : ℕ) : KK n < 2 ^ JJ n := by
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 1)
  have h2 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  unfold KK JJ
  rw [Nat.pow_succ] at h1
  omega

lemma JJ_tendsto : Tendsto JJ atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ⟨2 ^ b, fun n hn => ?_⟩
  exact Nat.le_log_of_pow_le (by norm_num) (by omega)

lemma JJ_KK_of (N k : ℕ) (hk : k < 2 ^ N) : JJ (2 ^ N - 1 + k) = N ∧ KK (2 ^ N - 1 + k) = k := by
  have hp : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  have hJ : JJ (2 ^ N - 1 + k) = N := by
    unfold JJ
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [Nat.pow_succ]; omega
  refine ⟨hJ, ?_⟩
  unfold KK; rw [hJ]; omega

noncomputable def xs (n : ℕ) : Algebra :=
  ⟨fun j => if j = JJ n then row j (KK n) else 0, memℓp_infty ⟨‖row (JJ n) (KK n)‖, by
    rintro _ ⟨j, rfl⟩
    dsimp only
    split_ifs with h
    · subst h; exact le_rfl
    · simp⟩⟩

lemma xs_apply (n j : ℕ) : (xs n : ∀ j, Block j) j = if j = JJ n then row j (KK n) else 0 := rfl

noncomputable def pp (J0 : ℕ) : Algebra :=
  ⟨fun j => if J0 ≤ j then Matrix.single (zz j) (zz j) (1:ℂ) else 0, memℓp_infty ⟨1, by
    rintro _ ⟨j, rfl⟩
    dsimp only
    split_ifs with h
    · exact IsStarProjection.norm_le _ (single_proj j)
    · simp⟩⟩

lemma pp_apply (J0 j : ℕ) : (pp J0 : ∀ j, Block j) j =
    if J0 ≤ j then Matrix.single (zz j) (zz j) (1:ℂ) else 0 := rfl

lemma pp_proj (J0 : ℕ) : IsStarProjection (pp J0) := by
  rw [isStarProjection_iff']
  constructor
  · apply lp.ext; funext j
    rw [lp.infty_coeFn_mul, Pi.mul_apply, pp_apply]
    split_ifs
    · exact (single_proj j).isIdempotentElem.eq
    · simp
  · apply lp.ext; funext j
    rw [lp.coeFn_star, Pi.star_apply, pp_apply]
    split_ifs
    · exact (single_proj j).isSelfAdjoint.star_eq
    · simp

lemma energy_xs (n : ℕ) : energy (xs n) = (2 ^ JJ n : ℝ≥0∞)⁻¹ := by
  unfold energy trace
  rw [tsum_eq_single (JJ n)]
  · rw [lp.infty_coeFn_mul, lp.coeFn_star, Pi.mul_apply, Pi.star_apply, xs_apply, if_pos rfl,
      Matrix.star_eq_conjTranspose, row_trace _ _ (KK_lt n)]
    simp
  · intro j hj
    rw [lp.infty_coeFn_mul, lp.coeFn_star, Pi.mul_apply, Pi.star_apply, xs_apply, if_neg hj]
    simp

lemma shift_tsum (f : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑' j, f j = (∑ i ∈ Finset.range k, f i) + ∑' i, f (i + k) :=
  (ENNReal.summable.sum_add_tsum_nat_add' (f := f) (k := k)).symm

lemma trace_pp (J0 : ℕ) : trace (pp J0) = 2⁻¹ ^ J0 * 2 := by
  unfold trace
  have hf : ∀ j, (2 ^ j : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Matrix.trace ((pp J0 : ∀ j, Block j) j)).re
      = if J0 ≤ j then (2 ^ j : ℝ≥0∞)⁻¹ else 0 := by
    intro j
    rw [pp_apply]
    split_ifs <;> simp [Matrix.trace_single_eq_same]
  rw [tsum_congr hf]
  rw [shift_tsum _ J0]
  rw [Finset.sum_eq_zero (fun i hi => by
    simp only [Finset.mem_range] at hi; simp [not_le.mpr hi]), zero_add]
  simp only [le_add_iff_nonneg_left, zero_le, if_true]
  have h2 : ∀ i : ℕ, (2 ^ (i + J0) : ℝ≥0∞)⁻¹ = 2⁻¹ ^ J0 * 2⁻¹ ^ i := by
    intro i; rw [ENNReal.inv_pow, ← pow_add, add_comm]
  rw [tsum_congr h2, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]


lemma l2_tendsto : Tendsto (fun n => l2Norm (xs n)) atTop (𝓝 0) := by
  have hf : Tendsto (fun m : ℕ => Real.sqrt ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)))
    have h2 := (Real.continuous_sqrt.tendsto 0).comp this
    rw [Real.sqrt_zero] at h2
    exact h2
  refine (hf.comp JJ_tendsto).congr (fun n => ?_)
  simp [l2Norm, energy_xs, Function.comp]

lemma bau : BilaterallyAlmostUniformlyZero xs := by
  intro ε hε
  obtain ⟨J0, hJ0⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1/2:ℝ) < 1)
  refine ⟨1 - pp J0, (pp_proj J0).one_sub, ?_, ?_⟩
  · rw [sub_sub_cancel, trace_pp]
    have : (2⁻¹ : ℝ≥0∞) ^ J0 * 2 = ENNReal.ofReal ((1/2 : ℝ) ^ J0 * 2) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      simp
    rw [this, ENNReal.ofReal_lt_ofReal_iff hε]
    linarith
  · have hz : ∀ n, J0 ≤ JJ n → (1 - pp J0) * xs n = 0 := by
      intro n hn
      apply lp.ext; funext j
      rw [lp.infty_coeFn_mul, lp.coeFn_sub, lp.infty_coeFn_one, Pi.mul_apply, Pi.sub_apply,
        Pi.one_apply, pp_apply, xs_apply, lp.coeFn_zero, Pi.zero_apply]
      split_ifs with h1 h2
      · rw [sub_mul, one_mul, single_mul_row, sub_self]
      · simp
      · exact absurd hn (by omega)
      · simp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [JJ_tendsto.eventually_ge_atTop J0] with n hn
    rw [hz n hn, zero_mul, norm_zero]

lemma not_au : ¬ AlmostUniformlyZero xs := by
  intro H
  obtain ⟨e, -, htr, hT⟩ := H (1/2) (by norm_num)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hT) (1/2) (by norm_num)
  have hdiag : ∀ b : Fin (2 ^ N), ‖(e : ∀ j, Block j) N b b‖ < 1/2 := by
    intro b
    obtain ⟨hJ, hK⟩ := JJ_KK_of N b b.isLt
    have hn : N ≤ 2 ^ N - 1 + b := by
      have := Nat.lt_two_pow_self (n := N)
      omega
    have h1 := hN _ hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    have h2 := lp.norm_apply_le_norm ENNReal.top_ne_zero (xs (2 ^ N - 1 + b) * e) N
    have h3 := entry_le ((xs (2 ^ N - 1 + b) * e : Algebra) N) (zz N) b
    rw [lp.infty_coeFn_mul, Pi.mul_apply, xs_apply, if_pos hJ.symm, hK,
      row_mul_entry N b b.isLt] at h3
    simp only [Fin.eta] at h3
    rw [lp.infty_coeFn_mul, Pi.mul_apply, xs_apply, if_pos hJ.symm, hK] at h2
    linarith
  have hre : (2 ^ N : ℝ) / 2 ≤ (Matrix.trace ((1 - e : Algebra) N)).re := by
    rw [lp.coeFn_sub, lp.infty_coeFn_one, Pi.sub_apply, Pi.one_apply, Matrix.trace_sub,
      Matrix.trace_one, Complex.sub_re, Matrix.trace, Complex.re_sum]
    have hs : ∑ b : Fin (2 ^ N), ((e : ∀ j, Block j) N b b).re ≤ ∑ b : Fin (2 ^ N), (1/2 : ℝ) :=
      Finset.sum_le_sum fun b _ => (Complex.re_le_norm _).trans (hdiag b).le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    simp only [Matrix.diag, Fintype.card_fin, Complex.natCast_re] at hs ⊢
    push_cast at hs ⊢
    linarith
  have hle : ENNReal.ofReal (1/2) ≤ trace (1 - e) := by
    refine le_trans ?_ (ENNReal.le_tsum N)
    have hinv : (2 ^ N : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 ^ N : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
      simp
    rw [hinv, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hp : (0:ℝ) < 2 ^ N := by positivity
    calc (1/2 : ℝ) = (2 ^ N : ℝ)⁻¹ * ((2 ^ N : ℝ) / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hre (by positivity)
  exact absurd htr (not_lt.mpr hle)

end OMA.S_mo_485909

theorem OMA.solution : type_of% @OMA.S_mo_485909.main := by
  refine ⟨OMA.S_mo_485909.xs, fun n => ?_, OMA.S_mo_485909.l2_tendsto,
    OMA.S_mo_485909.bau, OMA.S_mo_485909.not_au⟩
  rw [OMA.S_mo_485909.energy_xs]
  exact ENNReal.inv_lt_top.mpr (ENNReal.pow_pos (by norm_num) _)

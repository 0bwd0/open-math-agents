import OMAStatements.S_mo_371902
import Mathlib

open OMA.S_mo_371902
open scoped RealInnerProductSpace

private def blockVec {n k : ℕ} (b : Fin n → Fin k) (r : Fin k) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if b i = r then x i else 0

private lemma blockDiag_isHermitian {n k : ℕ} (b : Fin n → Fin k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (blockDiag b A).IsHermitian := by
  ext i j
  simp only [blockDiag, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  by_cases hij : b i = b j
  · rw [if_pos hij.symm, if_pos hij]
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.conjTranspose_apply] using this
  · have hji : b j ≠ b i := Ne.symm hij
    simp [hij, hji]

private lemma smul_one_isHermitian {n : ℕ} (c : ℝ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

private lemma blockDiag_one {n k : ℕ} (b : Fin n → Fin k) :
    blockDiag b (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  simp only [blockDiag, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma blockDiag_sub {n k : ℕ} (b : Fin n → Fin k) (A B : Matrix (Fin n) (Fin n) ℝ) :
    blockDiag b (A - B) = blockDiag b A - blockDiag b B := by
  ext i j
  simp only [blockDiag, Matrix.sub_apply, Matrix.of_apply]
  split_ifs <;> ring

private lemma blockDiag_smul {n k : ℕ} (b : Fin n → Fin k) (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    blockDiag b (c • A) = c • blockDiag b A := by
  ext i j
  simp only [blockDiag, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma sum_blockVec {n k : ℕ} (b : Fin n → Fin k) (x : Fin n → ℝ) :
    ∑ r : Fin k, blockVec b r x = x := by
  ext i
  simp [blockVec]

private lemma sum_dotProduct_blockVec {n k : ℕ} (b : Fin n → Fin k) (x : Fin n → ℝ) :
    ∑ r : Fin k, dotProduct (blockVec b r x) (blockVec b r x) = dotProduct x x := by
  simp only [dotProduct, blockVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (b i)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma dotProduct_blockDiag_eq {n k : ℕ} (b : Fin n → Fin k)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    dotProduct x ((blockDiag b A).mulVec x) =
      ∑ r : Fin k, dotProduct (blockVec b r x) (A.mulVec (blockVec b r x)) := by
  simp only [dotProduct, Matrix.mulVec, blockDiag, Matrix.of_apply, blockVec]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (b i)]
  · by_cases hij : b i = b j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  · intro r _ hr
    simp [Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma dotProduct_mulVec_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x y : Fin n → ℝ) :
    dotProduct x (A.mulVec y) = dotProduct y (A.mulVec x) := by
  have hAT : A.transpose = A := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA i) j
  calc
    dotProduct x (A.mulVec y) = dotProduct (Matrix.vecMul x A) y := by
      rw [Matrix.dotProduct_mulVec]
    _ = dotProduct y (Matrix.vecMul x A) := dotProduct_comm _ _
    _ = dotProduct y (A.transpose.mulVec x) := by rw [Matrix.mulVec_transpose]
    _ = dotProduct y (A.mulVec x) := by rw [hAT]

private lemma quadratic_le_mul_blockDiag {n k : ℕ} (b : Fin n → Fin k)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hpos : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (M.mulVec v)) (x : Fin n → ℝ) :
    dotProduct x (M.mulVec x) ≤ (k : ℝ) * dotProduct x ((blockDiag b M).mulVec x) := by
  let u : Fin k → Fin n → ℝ := fun r => blockVec b r x
  have hS_nonneg : 0 ≤ ∑ r : Fin k, ∑ s : Fin k, dotProduct (u r - u s) (M.mulVec (u r - u s)) :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => hpos _
  have hterm : ∀ r s : Fin k,
      dotProduct (u r - u s) (M.mulVec (u r - u s)) =
        dotProduct (u r) (M.mulVec (u r)) + dotProduct (u s) (M.mulVec (u s)) -
          2 * dotProduct (u r) (M.mulVec (u s)) := by
    intro r s
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_mulVec_comm hM (u s) (u r)]
    ring
  have hcross : ∑ r : Fin k, ∑ s : Fin k, dotProduct (u r) (M.mulVec (u s)) =
      dotProduct x (M.mulVec x) := by
    symm
    have hsum : ∑ r : Fin k, u r = x := sum_blockVec b x
    conv_lhs => rw [← hsum]
    simp only [dotProduct, Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => dotProduct_mulVec_comm hM (u s) (u r)
  have hdiag : ∑ r : Fin k, dotProduct (u r) (M.mulVec (u r)) =
      dotProduct x ((blockDiag b M).mulVec x) :=
    (dotProduct_blockDiag_eq b M x).symm
  have hS_eq : ∑ r : Fin k, ∑ s : Fin k, dotProduct (u r - u s) (M.mulVec (u r - u s)) =
      2 * (k : ℝ) * dotProduct x ((blockDiag b M).mulVec x) - 2 * dotProduct x (M.mulVec x) := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      hdiag, hcross]
    ring
  linarith

private lemma inner_toEuclideanCLM_eq_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫ =
      dotProduct (WithLp.ofLp x) (A.mulVec (WithLp.ofLp y)) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, Matrix.ofLp_toEuclideanCLM, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma toEuclideanCLM_eigenvectorBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (hA.eigenvectorBasis i) =
      (hA.eigenvalues i) • (hA.eigenvectorBasis i) := by
  ext j
  have h := congr_fun (hA.mulVec_eigenvectorBasis i) j
  simpa [Matrix.ofLp_toEuclideanCLM] using h

private lemma inner_eigenvectorBasis_toEuclideanCLM {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪hA.eigenvectorBasis i, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫ =
      hA.eigenvalues i * ⟪hA.eigenvectorBasis i, v⟫ := by
  rw [inner_toEuclideanCLM_eq_dotProduct, dotProduct_mulVec_comm hA,
    ← inner_toEuclideanCLM_eq_dotProduct, toEuclideanCLM_eigenvectorBasis,
    inner_smul_right, real_inner_comm]

private lemma dotProduct_mulVec_eq_sum_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : Fin n → ℝ) :
    dotProduct x (A.mulVec x) =
      ∑ i : Fin n, hA.eigenvalues i * ⟪hA.eigenvectorBasis i, WithLp.toLp 2 x⟫ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hv : dotProduct x (A.mulVec x) = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫ := by
    rw [inner_toEuclideanCLM_eq_dotProduct]
  calc
    dotProduct x (A.mulVec x) = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫ := hv
    _ = ⟪∑ i : Fin n, ⟪hA.eigenvectorBasis i, v⟫ • hA.eigenvectorBasis i,
          Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫ := by
      rw [hA.eigenvectorBasis.sum_repr' v]
    _ = ∑ i : Fin n, hA.eigenvalues i * ⟪hA.eigenvectorBasis i, WithLp.toLp 2 x⟫ ^ 2 := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, conj_trivial, inner_eigenvectorBasis_toEuclideanCLM]
      ring

private lemma dotProduct_self_eq_sum_inner_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : Fin n → ℝ) :
    dotProduct x x =
      ∑ i : Fin n, ⟪hA.eigenvectorBasis i, WithLp.toLp 2 x⟫ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hv : dotProduct x x = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, v, sq]
  rw [hv, hA.eigenvectorBasis.sum_sq_inner_right v]

private lemma quadratic_bounds_of_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {m M : ℝ}
    (heig : ∀ i, m ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ M) (x : Fin n → ℝ) :
    m * dotProduct x x ≤ dotProduct x (A.mulVec x) ∧
      dotProduct x (A.mulVec x) ≤ M * dotProduct x x := by
  rw [dotProduct_mulVec_eq_sum_eigenvalues hA, dotProduct_self_eq_sum_inner_sq hA,
    Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (heig i).1 (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (heig i).2 (sq_nonneg _)

private lemma eigenvalues_of_quadratic_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {m M : ℝ}
    (hq : ∀ x : Fin n → ℝ,
      m * dotProduct x x ≤ dotProduct x (A.mulVec x) ∧
        dotProduct x (A.mulVec x) ≤ M * dotProduct x x) :
    ∀ i, m ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ M := by
  intro i
  let x : Fin n → ℝ := WithLp.ofLp (hA.eigenvectorBasis i)
  have hnorm : dotProduct x x = 1 := by
    have h1 : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have h2 : ‖hA.eigenvectorBasis i‖ ^ 2 = ∑ j, (x j) ^ 2 :=
      EuclideanSpace.real_norm_sq_eq (hA.eigenvectorBasis i)
    have h3 : dotProduct x x = ∑ j, (x j) ^ 2 := by simp [dotProduct, sq]
    rw [h3, ← h2, h1, one_pow]
  have heig : dotProduct x (A.mulVec x) = hA.eigenvalues i := by
    have h := hA.eigenvalues_eq i
    simpa [x] using h.symm
  have hxi := hq x
  rw [hnorm, heig, mul_one, mul_one] at hxi
  exact hxi

private lemma opNorm_toEuclideanCLM_le_of_quadratic {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ x : Fin n → ℝ, |dotProduct x (B.mulVec x)| ≤ C * dotProduct x x) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ≤ C := by
  have heig : ∀ i, |hB.eigenvalues i| ≤ C := by
    have h := eigenvalues_of_quadratic_bounds hB (m := -C) (M := C) (fun x => by
      have hx := abs_le.mp (hq x)
      exact ⟨by linarith, hx.2⟩)
    intro i
    exact abs_le.mpr (h i)
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [← hB.eigenvectorBasis.sum_sq_inner_right (Matrix.toEuclideanCLM (𝕜 := ℝ) B v),
      mul_pow, ← hB.eigenvectorBasis.sum_sq_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inner_eigenvectorBasis_toEuclideanCLM, mul_pow]
    have hsqi : hB.eigenvalues i ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs (hB.eigenvalues i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
    exact mul_le_mul_of_nonneg_right hsqi (sq_nonneg _)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) B v),
    mul_nonneg hC (norm_nonneg v)]

private lemma opNorm_sub_blockDiag_le {n k : ℕ} (hk : 1 ≤ k) (b : Fin n → Fin k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {m M : ℝ} (hmM : m ≤ M)
    (hqA : ∀ x : Fin n → ℝ,
      m * dotProduct x x ≤ dotProduct x (A.mulVec x) ∧
        dotProduct x (A.mulVec x) ≤ M * dotProduct x x) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - blockDiag b A)‖ ≤ ((k - 1 : ℝ) / k) * (M - m) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hD : (blockDiag b A).IsHermitian := blockDiag_isHermitian b hA
  have hAD : (A - blockDiag b A).IsHermitian := hA.sub hD
  have hC_nonneg : 0 ≤ ((k - 1 : ℝ) / k) * (M - m) := by
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact mul_nonneg (div_nonneg hk1 hk_pos.le) (sub_nonneg.mpr hmM)
  refine opNorm_toEuclideanCLM_le_of_quadratic hAD hC_nonneg fun x => ?_
  have hA1_herm : (A - m • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    hA.sub (smul_one_isHermitian m)
  have hA1_pos : ∀ v : Fin n → ℝ,
      0 ≤ dotProduct v ((A - m • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec v) := by
    intro v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    linarith [(hqA v).1]
  have h1 := quadratic_le_mul_blockDiag b hA1_herm hA1_pos x
  rw [blockDiag_sub, blockDiag_smul, blockDiag_one] at h1
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h1
  have hA2_herm : (M • (1 : Matrix (Fin n) (Fin n) ℝ) - A).IsHermitian :=
    (smul_one_isHermitian M).sub hA
  have hA2_pos : ∀ v : Fin n → ℝ,
      0 ≤ dotProduct v ((M • (1 : Matrix (Fin n) (Fin n) ℝ) - A).mulVec v) := by
    intro v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    linarith [(hqA v).2]
  have h2 := quadratic_le_mul_blockDiag b hA2_herm hA2_pos x
  rw [blockDiag_sub, blockDiag_smul, blockDiag_one] at h2
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h2
  rw [Matrix.sub_mulVec, dotProduct_sub, abs_le]
  have hqAx := hqA x
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h_upper : (k : ℝ) * (dotProduct x (A.mulVec x) - dotProduct x ((blockDiag b A).mulVec x)) ≤
      ((k : ℝ) - 1) * (M - m) * dotProduct x x := by
    nlinarith [hk1, h1, hqAx.2]
  have h_lower : -(((k : ℝ) - 1) * (M - m) * dotProduct x x) ≤
      (k : ℝ) * (dotProduct x (A.mulVec x) - dotProduct x ((blockDiag b A).mulVec x)) := by
    nlinarith [hk1, h2, hqAx.1]
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  constructor
  · have hmul : (k : ℝ) * (-(((k - 1 : ℝ) / k) * (M - m) * dotProduct x x)) ≤
        (k : ℝ) * (dotProduct x (A.mulVec x) - dotProduct x ((blockDiag b A).mulVec x)) := by
      have heq : (k : ℝ) * (-(((k - 1 : ℝ) / k) * (M - m) * dotProduct x x)) =
          -(((k : ℝ) - 1) * (M - m) * dotProduct x x) := by
        field_simp [hk_ne]
      linarith
    exact le_of_mul_le_mul_left hmul hk_pos
  · have hmul : (k : ℝ) * (dotProduct x (A.mulVec x) - dotProduct x ((blockDiag b A).mulVec x)) ≤
        (k : ℝ) * (((k - 1 : ℝ) / k) * (M - m) * dotProduct x x) := by
      have heq : (k : ℝ) * (((k - 1 : ℝ) / k) * (M - m) * dotProduct x x) =
          ((k : ℝ) - 1) * (M - m) * dotProduct x x := by
        field_simp [hk_ne]
      linarith
    exact le_of_mul_le_mul_left hmul hk_pos

theorem OMA.solution : type_of% @OMA.S_mo_371902.main := by
  constructor
  · intro n k hk b A hA m M hmM heig
    have hqA := quadratic_bounds_of_eigenvalues hA heig
    have hD : (blockDiag b A).IsHermitian := blockDiag_isHermitian b hA
    refine ⟨hD, ?_, opNorm_sub_blockDiag_le hk b hA hmM hqA, ?_⟩
    · refine eigenvalues_of_quadratic_bounds hD fun x => ?_
      rw [dotProduct_blockDiag_eq, ← sum_dotProduct_blockVec b x,
        Finset.mul_sum, Finset.mul_sum]
      exact ⟨Finset.sum_le_sum fun r _ => (hqA _).1,
        Finset.sum_le_sum fun r _ => (hqA _).2⟩
    · intro hm0 x
      refine quadratic_le_mul_blockDiag b hA (fun v => ?_) x
      have hvv : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      nlinarith [(hqA v).1]
  · intro k hk m M hm hmM
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    let J : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ => (1 : ℝ)
    let A : Matrix (Fin k) (Fin k) ℝ :=
      m • (1 : Matrix (Fin k) (Fin k) ℝ) + ((M - m) / (k : ℝ)) • J
    have hA_herm : A.IsHermitian := by
      ext i j
      simp [A, J, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
    have hquadA : ∀ x : Fin k → ℝ,
        dotProduct x (A.mulVec x) =
          m * dotProduct x x + ((M - m) / (k : ℝ)) * (∑ i : Fin k, x i) ^ 2 := by
      intro x
      have hJ : ∀ i, (J.mulVec x) i = ∑ j : Fin k, x j := by
        intro i; simp [J, Matrix.mulVec, dotProduct]
      simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      congr 1
      rw [dotProduct]
      simp_rw [hJ, ← Finset.sum_mul, sq]
    have hqA : ∀ x : Fin k → ℝ,
        m * dotProduct x x ≤ dotProduct x (A.mulVec x) ∧
          dotProduct x (A.mulVec x) ≤ M * dotProduct x x := by
      intro x
      rw [hquadA]
      have hcs : (∑ i : Fin k, x i) ^ 2 ≤ (k : ℝ) * dotProduct x x := by
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
        simpa [Finset.card_univ, Fintype.card_fin, dotProduct, sq] using h
      have hcoeff : 0 ≤ (M - m) / (k : ℝ) := div_nonneg (sub_nonneg.mpr hmM) hk_pos.le
      constructor
      · nlinarith [sq_nonneg (∑ i : Fin k, x i)]
      · have h1 : ((M - m) / (k : ℝ)) * (∑ i : Fin k, x i) ^ 2 ≤
            ((M - m) / (k : ℝ)) * ((k : ℝ) * dotProduct x x) :=
          mul_le_mul_of_nonneg_left hcs hcoeff
        have h2 : ((M - m) / (k : ℝ)) * ((k : ℝ) * dotProduct x x) = (M - m) * dotProduct x x := by
          field_simp [hk_ne]
        linarith
    have hA_posDef : A.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hA_herm, fun x hx => ?_⟩
      have hxx : 0 < dotProduct x x := by
        have hne : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
        obtain ⟨i, hi⟩ := hne
        have h1 : 0 < x i * x i := mul_self_pos.mpr hi
        have h2 : x i * x i ≤ ∑ j : Fin k, x j * x j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
        exact lt_of_lt_of_le h1 h2
      have hq := (hqA x).1
      have hstar : star x = x := rfl
      rw [hstar]
      nlinarith
    have heigA : ∀ i, m ≤ hA_posDef.isHermitian.eigenvalues i ∧
        hA_posDef.isHermitian.eigenvalues i ≤ M :=
      eigenvalues_of_quadratic_bounds hA_posDef.isHermitian hqA
    refine ⟨A, hA_posDef, heigA, le_antisymm (opNorm_sub_blockDiag_le hk id hA_herm hmM hqA) ?_⟩
    let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ : Fin k => (1 : ℝ))
    have hu_norm_pos : 0 < ‖u‖ := by
      rw [norm_pos_iff]
      intro h0
      have h := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, hk⟩
      simp [u] at h
    have hAu : Matrix.toEuclideanCLM (𝕜 := ℝ) (A - blockDiag id A) u =
        (((k - 1 : ℝ) / k) * (M - m)) • u := by
      ext i
      simp only [Matrix.ofLp_toEuclideanCLM, PiLp.smul_apply, smul_eq_mul,
        u, Matrix.mulVec, dotProduct, Matrix.sub_apply, blockDiag, Matrix.of_apply, id_eq,
        A, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, mul_one]
      have hsum : ∑ j : Fin k,
          ((m * (if i = j then (1 : ℝ) else 0) + (M - m) / (k : ℝ)) -
            if i = j then m * (if i = j then (1 : ℝ) else 0) + (M - m) / (k : ℝ) else 0) =
          ∑ j : Fin k, ((M - m) / (k : ℝ) - if i = j then (M - m) / (k : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
      ring
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) (A - blockDiag id A)) u
    rw [hAu, norm_smul, Real.norm_eq_abs] at hle
    have hC_nonneg : 0 ≤ ((k - 1 : ℝ) / k) * (M - m) := by
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact mul_nonneg (div_nonneg hk1 hk_pos.le) (sub_nonneg.mpr hmM)
    rw [abs_of_nonneg hC_nonneg] at hle
    exact le_of_mul_le_mul_right hle hu_norm_pos

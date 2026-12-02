import OMAStatements.S_mo_483846

open scoped RealInnerProductSpace
open Set Matrix Module.End InnerProductSpace

namespace OMA.S_mo_483846

section Rayleigh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (T : Module.End ℝ E)

private lemma rayleigh_bdd :
    BddAbove (Set.range fun x : {x : E // x ≠ 0} ↦
      ⟪T x, (x : E)⟫_ℝ / ‖(x : E)‖ ^ 2) := by
  let C := LinearMap.toContinuousLinearMap T
  refine ⟨‖C‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (le_abs_self _).trans (C.rayleighQuotient_le_norm x)

private lemma quadratic_le_largest (x : E) :
    ⟪T x, x⟫_ℝ ≤ largestEigenvalue T * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (div_le_iff₀ (by positivity : 0 < ‖x‖ ^ 2)).mp
    (le_ciSup (rayleigh_bdd T) ⟨x, hx⟩)

private lemma largest_le_of_unit [Nontrivial E] {C : ℝ}
    (h : ∀ x : E, ‖x‖ = 1 → ⟪T x, x⟫_ℝ ≤ C) : largestEigenvalue T ≤ C := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have : Nonempty {x : E // x ≠ 0} := ⟨⟨v, hv⟩⟩
  apply ciSup_le
  intro x
  let L := LinearMap.toContinuousLinearMap T
  let a := ‖(x : E)‖⁻¹
  have ha : a ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr x.property)
  have hunit : ‖a • (x : E)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)
  change L.rayleighQuotient (x : E) ≤ C
  rw [← L.rayleigh_smul (x : E) ha]
  change L.reApplyInnerSelf (a • (x : E)) / ‖a • (x : E)‖ ^ 2 ≤ C
  rw [hunit, one_pow, div_one]
  exact h _ hunit

private lemma largest_eq_of_eigenvector (hT : T.IsSymmetric) [Nontrivial E] :
    HasEigenvalue T (largestEigenvalue T) := by
  simpa [largestEigenvalue] using hT.hasEigenvalue_iSup_of_finiteDimensional

end Rayleigh

private lemma diff_quadratic_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Q : Module.End ℝ E}
    (hQ : Q.IsSymmetric) (hspec : spectrum ℝ Q ⊆ Icc 0 1) (k : ℕ) (x : E) :
    0 ≤ ⟪(Q ^ k - Q ^ (k + 1)) x, x⟫_ℝ := by
  let hdim : Module.finrank ℝ E = Module.finrank ℝ E := rfl
  let b := hQ.eigenvectorBasis hdim
  let e := hQ.eigenvalues hdim
  have he (i : Fin (Module.finrank ℝ E)) : e i ∈ Icc (0 : ℝ) 1 :=
    hspec (hQ.hasEigenvalue_eigenvalues hdim i).mem_spectrum
  have hrepr (m : ℕ) (i : Fin (Module.finrank ℝ E)) :
      b.repr ((Q ^ m) x) i = (e i) ^ m * b.repr x i := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [pow_succ', Module.End.mul_apply, hQ.eigenvectorBasis_apply_self_apply hdim,
        ← show hQ.eigenvalues hdim = e from rfl, ← show hQ.eigenvectorBasis hdim = b from rfl,
        hm, pow_succ']
      change e i * (e i ^ m * b.repr x i) = e i * e i ^ m * b.repr x i
      ring
  rw [← b.sum_inner_mul_inner]
  apply Finset.sum_nonneg
  intro i _
  rw [real_inner_comm (b i), ← b.repr_apply_apply, ← b.repr_apply_apply]
  rw [LinearMap.sub_apply, map_sub]
  change 0 ≤ (b.repr ((Q ^ k) x) i - b.repr ((Q ^ (k + 1)) x) i) * b.repr x i
  rw [hrepr, hrepr]
  rw [pow_succ]
  have hn : 0 ≤ e i ^ k * (1 - e i) * (b.repr x i) ^ 2 :=
    mul_nonneg (mul_nonneg (pow_nonneg (he i).1 _) (sub_nonneg.mpr (he i).2)) (sq_nonneg _)
  convert hn using 1
  ring

private lemma cross_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Module.End ℝ E} (hh : H.IsSymmetric)
    (hp : ∀ x, 0 ≤ ⟪H x, x⟫_ℝ) (x y : E) :
    4 * ⟪H x, y⟫_ℝ ≤ largestEigenvalue H * ⟪x + y, x + y⟫_ℝ := by
  have hminus := hp (x - y)
  have hplus := quadratic_le_largest H (x + y)
  rw [← real_inner_self_eq_norm_sq] at hplus
  have hcross : ⟪H y, x⟫_ℝ = ⟪H x, y⟫_ℝ := (hh y x).trans (real_inner_comm _ _)
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, hcross] at hplus hminus
  simp only [inner_add_left, inner_add_right]
  linarith

private lemma real_euclidean_inner {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma inner_diagonal {d : ℕ} (a : Fin d → ℝ) (x : Frobenius d) :
    ⟪flatten (diagonal a), x⟫_ℝ = ∑ i, a i * x (i, i) := by
  rw [real_euclidean_inner, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [flatten, diagonal_apply, ite_mul]

private lemma inner_identity {d : ℕ} (x : Frobenius d) :
    ⟪flatten 1, x⟫_ℝ = ∑ i : Fin d, x (i, i) := by
  rw [← diagonal_one, inner_diagonal]
  simp

private lemma inner_identity_self (d : ℕ) :
    ⟪(flatten (1 : Matrix (Fin d) (Fin d) ℝ)), flatten 1⟫_ℝ = (d : ℝ) := by
  rw [inner_identity]
  simp [flatten]

private lemma inner_outer {d : ℕ} (x : Frobenius d) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪x, flatten (vecMulVec v v)⟫_ℝ = ⟪(unflatten x).toEuclideanLin v, v⟫_ℝ := by
  simp only [real_euclidean_inner, Fintype.sum_prod_type]
  change (∑ i, ∑ j, x (i, j) * (v i * v j)) =
    ∑ i, (∑ j, x (i, j) * v j) * v i
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma ratio_le {d k : ℕ} (hd : 0 < d) {Q : Module.End ℝ (Frobenius d)}
    (hQ : Admissible Q) (hden : 0 < largestEigenvalue (Q ^ k - Q ^ (k + 1))) :
    ratio (Q ^ k - Q ^ (k + 1)) ≤ (1 + Real.sqrt (d : ℝ)) / 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let H := Q ^ k - Q ^ (k + 1)
  let s := Real.sqrt (d : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  unfold ratio
  apply (div_le_iff₀ hden).2
  apply largest_le_of_unit
  intro v hv
  let p := flatten (vecMulVec v v)
  let I : Frobenius d := flatten 1
  have hv2 : ∑ i, v i * v i = 1 := by
    rw [← real_euclidean_inner, real_inner_self_eq_norm_sq, hv]
    norm_num
  have hpp : ⟪p, p⟫_ℝ = 1 := by
    rw [real_euclidean_inner, Fintype.sum_prod_type]
    change (∑ i, ∑ j, (v i * v j) * (v i * v j)) = 1
    simp_rw [show ∀ i j, (v i * v j) * (v i * v j) = (v i * v i) * (v j * v j)
      from fun _ _ ↦ by ring, ← Finset.mul_sum, hv2, mul_one]
    exact hv2
  have hIp : ⟪I, p⟫_ℝ = 1 := by
    rw [inner_identity]
    exact hv2
  have hsum : ⟪I + s • p, I + s • p⟫_ℝ = 2 * (d : ℝ) + 2 * s := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      hpp, hIp, show ⟪p, I⟫_ℝ = 1 from (real_inner_comm I p).trans hIp, show ⟪I, I⟫_ℝ = (d : ℝ) from inner_identity_self d]
    nlinarith only [hs2]
  have hcross := cross_bound ((hQ.1.pow k).sub (hQ.1.pow (k + 1)))
    (diff_quadratic_nonneg hQ.1 hQ.2.2.1 k) I (s • p)
  rw [hsum, inner_smul_right, inner_outer] at hcross
  change ⟪(unflatten (H I)).toEuclideanLin v, v⟫_ℝ ≤ (1 + s) / 2 * largestEigenvalue H
  change 4 * (s * ⟪(unflatten (H I)).toEuclideanLin v, v⟫_ℝ) ≤
    largestEigenvalue H * (2 * (d : ℝ) + 2 * s) at hcross
  apply le_of_mul_le_mul_left _ hs
  calc
    s * ⟪(unflatten (H I)).toEuclideanLin v, v⟫_ℝ ≤
        largestEigenvalue H * (2 * (d : ℝ) + 2 * s) / 4 := by linarith
    _ = s * ((1 + s) / 2 * largestEigenvalue H) := by rw [← hs2]; ring

private noncomputable def scaledRankOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (u : E) : Module.End ℝ E :=
  c • (rankOne ℝ u u).toLinearMap

private lemma scaledRankOne_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (u x : E) :
    scaledRankOne c u x = (c * ⟪u, x⟫_ℝ) • u := by
  simp [scaledRankOne, smul_smul]

private lemma scaledRankOne_quadratic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (u x : E) :
    ⟪scaledRankOne c u x, x⟫_ℝ = c * ⟪u, x⟫_ℝ ^ 2 := by
  rw [scaledRankOne_apply, real_inner_smul_left]
  ring

private lemma scaledRankOne_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (u : E) : (scaledRankOne c u).IsSymmetric := by
  intro x y
  simp only [scaledRankOne_apply, real_inner_smul_left, inner_smul_right]
  rw [real_inner_comm u x]
  ring

private lemma scaledRankOne_spectrum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c : ℝ} (hc : 0 ≤ c) (u : E) :
    spectrum ℝ (scaledRankOne c u) ⊆ Icc 0 (c * ‖u‖ ^ 2) := by
  intro μ hμ
  obtain ⟨x, hx, hx₀⟩ := (HasEigenvalue.of_mem_spectrum hμ).exists_hasEigenvector
  have hx' := congrArg (fun v ↦ ⟪v, x⟫_ℝ) (mem_eigenspace_iff.mp hx)
  rw [scaledRankOne_quadratic, real_inner_smul_left, real_inner_self_eq_norm_sq] at hx'
  have hnorm : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx₀) _
  have hsq : ⟪u, x⟫_ℝ ^ 2 ≤ (‖u‖ * ‖x‖) ^ 2 := by
    apply sq_le_sq.mpr
    simpa only [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      abs_real_inner_le_norm u x
  constructor
  · apply nonneg_of_mul_nonneg_left _ hnorm
    rw [← hx']
    positivity
  · apply le_of_mul_le_mul_right _ hnorm
    rw [← hx']
    calc
      c * ⟪u, x⟫_ℝ ^ 2 ≤ c * (‖u‖ * ‖x‖) ^ 2 := mul_le_mul_of_nonneg_left hsq hc
      _ = (c * ‖u‖ ^ 2) * ‖x‖ ^ 2 := by ring

private lemma scaledRankOne_largest {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {c : ℝ} (hc : 0 ≤ c) {u : E} (hu : u ≠ 0) :
    largestEigenvalue (scaledRankOne c u) = c * ‖u‖ ^ 2 := by
  have htop := largest_eq_of_eigenvector _ (scaledRankOne_isSymmetric c u)
  apply le_antisymm (scaledRankOne_spectrum hc u htop.mem_spectrum).2
  have hx := quadratic_le_largest (scaledRankOne c u) u
  rw [scaledRankOne_quadratic, real_inner_self_eq_norm_sq] at hx
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hu) 2)
  calc
    (c * ‖u‖ ^ 2) * ‖u‖ ^ 2 = c * (‖u‖ ^ 2) ^ 2 := by ring
    _ ≤ _ := hx

private lemma diagonal_rankOne_cp {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {a : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) : IsCompletelyPositive (scaledRankOne c (flatten (diagonal a))) := by
  intro n M hM
  let mask (j : Fin d) : (Fin n × Fin d) → ℝ := fun p ↦ if p.2 = j then 1 else 0
  let piece (i j : Fin d) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
    diagonal (mask j) * M.submatrix (fun p ↦ (p.1, i)) (fun p ↦ (p.1, i)) * diagonal (mask j)
  have hpiece (i j : Fin d) : (piece i j).PosSemidef := by
    simpa only [piece, diagonal_conjTranspose, star_trivial] using
      (hM.submatrix (fun p : Fin n × Fin d ↦ (p.1, i))).conjTranspose_mul_mul_same
        (diagonal (mask j))
  have hsum : (∑ i, ∑ j, (c * a i * a j) • piece i j).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ ↦ Matrix.posSemidef_sum _ fun j _ ↦
      (hpiece i j).smul (mul_nonneg (mul_nonneg hc (ha i)) (ha j))
  convert hsum using 1
  ext x y
  simp only [Matrix.of_apply, scaledRankOne_apply, inner_diagonal]
  simp only [flatten, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul, Matrix.sum_apply,
    piece, mul_diagonal, diagonal_mul, Matrix.submatrix_apply, mask]
  change c * (∑ i, a i * M (x.1, i) (y.1, i)) * diagonal a x.2 y.2 =
    ∑ i, ∑ j, c * a i * a j *
      ((if x.2 = j then 1 else 0) * M (x.1, i) (y.1, i) * (if y.2 = j then 1 else 0))
  by_cases hxy : x.2 = y.2
  · rw [← hxy, diagonal_apply_eq, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single x.2]
    · simp
      ring
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · rw [diagonal_apply_ne _ hxy, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hx : x.2 = j
    · have hy : y.2 ≠ j := fun h ↦ hxy (hx.trans h.symm)
      simp [hy]
    · simp [hx]

private lemma scaledRankOne_pow_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (u : E) (n : ℕ) :
    scaledRankOne c u ^ (n + 1) = scaledRankOne (c * (c * ‖u‖ ^ 2) ^ n) u := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [pow_succ, hn, pow_succ]
    ext x
    simp only [Module.End.mul_apply, scaledRankOne_apply, inner_smul_right,
      real_inner_self_eq_norm_sq]
    congr 1
    ring

private lemma witness {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    ∃ Q : Module.End ℝ (Frobenius d), Admissible Q ∧
      0 < largestEigenvalue (Q ^ k - Q ^ (k + 1)) ∧
      (1 + Real.sqrt (d : ℝ)) / 2 = ratio (Q ^ k - Q ^ (k + 1)) := by
  let o : Fin d := ⟨0, hd⟩
  have : Nonempty (Fin d) := ⟨o⟩
  let s := Real.sqrt (d : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hs1 : 1 ≤ s := Real.le_sqrt_of_sq_le (by
    simpa using (show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd))
  have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  have hs_inv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hdim_inv : (d : ℝ) * s⁻¹ = s := by
    rw [← hs2, pow_two, mul_assoc, hs_inv, mul_one]
  have hdim_inv2 : (d : ℝ) * (s⁻¹ * s⁻¹) = 1 := by
    rw [← mul_assoc, hdim_inv, hs_inv]
  let a : Fin d → ℝ := fun i ↦ s⁻¹ + if i = o then 1 else 0
  let u := flatten (diagonal a)
  let I : Frobenius d := flatten 1
  let c := 1 / (8 * (s + 1))
  let q := c * ‖u‖ ^ 2
  let Q := scaledRankOne c u
  have ha (i : Fin d) : 0 ≤ a i := by dsimp [a]; split <;> positivity
  have ha_max (i : Fin d) : a i ≤ 2 := by
    have hi : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    dsimp only [a]
    split <;> linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have huI : ⟪u, I⟫_ℝ = s + 1 := by
    rw [real_inner_comm, inner_identity]
    simp only [u, flatten, diagonal_apply_eq, a, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hdim_inv]
  have hnorm : ‖u‖ ^ 2 = 2 + 2 * s⁻¹ := by
    rw [← real_inner_self_eq_norm_sq, inner_diagonal]
    have hentry (i : Fin d) : a i * u (i, i) =
        s⁻¹ * s⁻¹ + (if i = o then 2 * s⁻¹ + 1 else 0) := by
      change a i * diagonal a i i = _
      rw [diagonal_apply_eq]
      dsimp only [a]
      split <;> ring
    simp_rw [hentry]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hdim_inv2]
    ring
  have hu : u ≠ 0 := by
    intro hz
    have hpos : 0 < 2 + 2 * s⁻¹ := by positivity
    rw [hz, norm_zero, zero_pow (by decide)] at hnorm
    linarith
  have hq : q = 1 / (4 * s) := by
    dsimp only [q, c]
    rw [hnorm]
    field_simp
    ring
  have hqpos : 0 < q := by rw [hq]; positivity
  have hqlt : q < 1 := by
    rw [hq, div_lt_iff₀ (by positivity : 0 < 4 * s)]
    linarith
  have hsub : ((1 : Matrix (Fin d) (Fin d) ℝ) - unflatten (Q I)).PosSemidef := by
    have hcI : c * ⟪u, I⟫_ℝ = 1 / 8 := by
      rw [huI]
      dsimp [c]
      field_simp
    have hdiag : (1 : Matrix (Fin d) (Fin d) ℝ) - unflatten (Q I) =
        diagonal (fun i ↦ 1 - a i / 8) := by
      rw [show Q I = (c * ⟪u, I⟫_ℝ) • u from scaledRankOne_apply c u I, hcI]
      ext i j
      change (1 : Matrix (Fin d) (Fin d) ℝ) i j - (1 / 8) * diagonal a i j = _
      by_cases hij : i = j
      · subst j
        simp [div_eq_mul_inv, mul_comm]
      · simp [hij]
    rw [hdiag, posSemidef_diagonal_iff]
    intro i
    linarith [ha_max i]
  have hQ : Admissible Q :=
    ⟨scaledRankOne_isSymmetric c u, diagonal_rankOne_cp hc.le ha,
      fun μ hm ↦ ⟨(scaledRankOne_spectrum hc.le u hm).1,
        (scaledRankOne_spectrum hc.le u hm).2.trans hqlt.le⟩, hsub⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let h := c * q ^ n * (1 - q)
  have hh : 0 < h := mul_pos (mul_pos hc (pow_pos hqpos _)) (sub_pos.mpr hqlt)
  have hdiff : Q ^ (n + 1) - Q ^ (n + 1 + 1) = scaledRankOne h u := by
    change scaledRankOne c u ^ (n + 1) - scaledRankOne c u ^ ((n + 1) + 1) = _
    rw [scaledRankOne_pow_succ, scaledRankOne_pow_succ, show c * ‖u‖ ^ 2 = q from rfl, pow_succ]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sub_apply, scaledRankOne_apply, ← sub_smul]
    have hscale :
        c * q ^ n * ⟪u, x⟫_ℝ - c * (q ^ n * q) * ⟪u, x⟫_ℝ = h * ⟪u, x⟫_ℝ := by
      dsimp only [h]
      ring
    rw [hscale]
  have hden : 0 < largestEigenvalue (Q ^ (n + 1) - Q ^ (n + 1 + 1)) := by
    rw [hdiff, scaledRankOne_largest hh.le hu]
    positivity
  refine ⟨Q, hQ, hden, le_antisymm ?_ (ratio_le hd hQ hden)⟩
  unfold ratio
  apply (le_div_iff₀ hden).2
  rw [hdiff, scaledRankOne_largest hh.le hu, hnorm]
  let v := EuclideanSpace.single o (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hnum := quadratic_le_largest (unflatten (scaledRankOne h u I)).toEuclideanLin v
  rw [hv, one_pow, mul_one] at hnum
  refine le_trans ?_ hnum
  have hquadratic : ⟪(unflatten (scaledRankOne h u I)).toEuclideanLin v, v⟫_ℝ =
      (h * (s + 1)) * (s⁻¹ + 1) := by
    rw [scaledRankOne_apply, huI, real_euclidean_inner]
    simp [v, unflatten, flatten, u, a, Matrix.toLpLin_apply, mul_ite]
  rw [hquadratic]
  change (1 + s) / 2 * (h * (2 + 2 * s⁻¹)) ≤ _
  exact le_of_eq (by ring)

end OMA.S_mo_483846

open OMA.S_mo_483846 in
theorem OMA.solution : type_of% @OMA.S_mo_483846.main := by
  intro d k hd hk
  refine ⟨witness hd hk, ?_⟩
  rintro r ⟨Q, hQ, hden, rfl⟩
  exact ratio_le hd hQ hden

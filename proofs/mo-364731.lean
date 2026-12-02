import OMAStatements.S_mo_364731

namespace OMA.S_mo_364731

private lemma invJ_eq_u (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    let u : ℝ := (a : ℝ) * b / ((a : ℝ) + b) ^ 2
    invJ a b = (1 / 256 : ℝ) * u ^ 2 / (1 - u) ^ 3 := by
  intro u
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hsum : (a : ℝ) + b ≠ 0 := by positivity
  have hden : (a : ℝ) ^ 2 + (a : ℝ) * b + (b : ℝ) ^ 2 ≠ 0 := by positivity
  have h1u : 1 - u = ((a : ℝ) ^ 2 + (a : ℝ) * b + (b : ℝ) ^ 2) / ((a : ℝ) + b) ^ 2 := by
    dsimp only [u]; field_simp; ring
  rw [invJ, h1u]
  dsimp only [u]
  field_simp
  norm_num

private lemma u_nonneg_le_quarter {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ x * y / (x + y) ^ 2 ∧ x * y / (x + y) ^ 2 ≤ 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (x - y)]

private lemma poly_sum_identity (u : ℝ) (N : ℕ) :
    (1 - u) ^ 3 * (∑ k ∈ Finset.range N, ((k + 2 : ℝ) * (k + 1 : ℝ)) * u ^ k) =
      2 - ((N + 2 : ℝ) * (N + 1 : ℝ)) * u ^ N +
        2 * ((N + 2 : ℝ) * (N : ℝ)) * u ^ (N + 1) -
        ((N + 1 : ℝ) * (N : ℝ)) * u ^ (N + 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma tendsto_quad_mul_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 2) * ((N : ℝ) + 1) * u ^ N)
      Filter.atTop (nhds 0) := by
  have h2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * u ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 hu0 hu1
  have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ 1 * u ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 1 hu0 hu1
  have h0 : Filter.Tendsto (fun N : ℕ => u ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1
  have hcomb : Filter.Tendsto
      (fun N : ℕ => (N : ℝ) ^ 2 * u ^ N + 3 * ((N : ℝ) ^ 1 * u ^ N) + 2 * u ^ N)
      Filter.atTop (nhds (0 + 3 * 0 + 2 * 0)) :=
    (h2.add (h1.const_mul 3)).add (h0.const_mul 2)
  rw [mul_zero, mul_zero, add_zero, add_zero] at hcomb
  refine hcomb.congr fun N => by ring

private lemma tendsto_partial_sum {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Filter.Tendsto
      (fun N : ℕ => (1 / 512 : ℝ) * u ^ 2 *
        ∑ k ∈ Finset.range N, ((k + 2 : ℝ) * (k + 1 : ℝ)) * u ^ k)
      Filter.atTop (nhds ((1 / 256 : ℝ) * u ^ 2 / (1 - u) ^ 3)) := by
  have h1u : 1 - u ≠ 0 := by linarith
  have h1u3 : (1 - u) ^ 3 ≠ 0 := pow_ne_zero 3 h1u
  have hq0 := tendsto_quad_mul_pow hu0 hu1
  have hrem1 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 2) * ((N : ℝ) + 1) * u ^ N)
      Filter.atTop (nhds 0) := hq0
  have hrem2 : Filter.Tendsto (fun N : ℕ => 2 * ((N : ℝ) + 2) * (N : ℝ) * u ^ (N + 1))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) (hq0.const_mul (2 * u) |>.trans (by simp))
    have hnn : 0 ≤ 2 * ((N : ℝ) + 2) * u ^ N * u := by positivity
    rw [pow_succ]
    nlinarith
  have hrem3 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1) * (N : ℝ) * u ^ (N + 2))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) (hq0.const_mul (u ^ 2) |>.trans (by simp))
    have hnn : 0 ≤ ((N : ℝ) + 1) * u ^ N * u ^ 2 := by positivity
    rw [pow_add]
    nlinarith
  have hnum : Filter.Tendsto
      (fun N : ℕ =>
        2 - ((N : ℝ) + 2) * ((N : ℝ) + 1) * u ^ N +
          2 * ((N : ℝ) + 2) * (N : ℝ) * u ^ (N + 1) -
          ((N : ℝ) + 1) * (N : ℝ) * u ^ (N + 2))
      Filter.atTop (nhds 2) := by
    simpa using (((tendsto_const_nhds (x := (2 : ℝ))).sub hrem1).add hrem2).sub hrem3
  have hscaled := (hnum.div_const ((1 - u) ^ 3)).const_mul ((1 / 512 : ℝ) * u ^ 2)
  have hlim : (1 / 512 : ℝ) * u ^ 2 * (2 / (1 - u) ^ 3) = (1 / 256 : ℝ) * u ^ 2 / (1 - u) ^ 3 := by
    field_simp; ring
  rw [hlim] at hscaled
  refine hscaled.congr fun N => ?_
  have hid := poly_sum_identity u N
  have hdiv : ∑ k ∈ Finset.range N, ((k + 2 : ℝ) * (k + 1 : ℝ)) * u ^ k =
      (2 - ((N + 2 : ℝ) * (N + 1 : ℝ)) * u ^ N +
        2 * ((N + 2 : ℝ) * (N : ℝ)) * u ^ (N + 1) -
        ((N + 1 : ℝ) * (N : ℝ)) * u ^ (N + 2)) / (1 - u) ^ 3 := by
    rw [eq_div_iff h1u3, mul_comm]; exact hid
  rw [hdiv]
  ring

private lemma posSemidef_of_quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hsym : M.IsHermitian)
    (hquad : ∀ c : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * M i j) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun x => ?_⟩
  have heq : star x ⬝ᵥ Matrix.mulVec M x = ∑ i : Fin n, ∑ j : Fin n, x i * x j * M i j := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  exact hquad x

private lemma quad_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (c : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * M i j := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 c
  have heq : star c ⬝ᵥ Matrix.mulVec M c = ∑ i : Fin n, ∑ j : Fin n, c i * c j * M i j := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rwa [heq] at h

private lemma cauchyMatrix_posSemidef {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    (Matrix.of fun i j : Fin n => 1 / (x i + x j)).PosSemidef := by
  apply posSemidef_of_quad
  · ext i j
    simp [Matrix.conjTranspose_apply, add_comm]
  · intro c
    have hint : ∀ i j : Fin n,
        MeasureTheory.IntegrableOn (fun t : ℝ => c i * c j * Real.exp (-(x i + x j) * t))
          (Set.Ioi 0) MeasureTheory.volume := fun i j => by
      have hneg : -(x i + x j) < 0 := by linarith [hx i, hx j]
      exact (integrableOn_exp_mul_Ioi hneg 0).const_mul (c i * c j)
    have hval : ∀ i j : Fin n,
        ∫ t in Set.Ioi (0 : ℝ), c i * c j * Real.exp (-(x i + x j) * t) =
          c i * c j * (1 / (x i + x j)) := fun i j => by
      have hneg : -(x i + x j) < 0 := by linarith [hx i, hx j]
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hneg 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp
    have hsum : ∑ i : Fin n, ∑ j : Fin n, c i * c j * (1 / (x i + x j)) =
        ∫ t in Set.Ioi (0 : ℝ), (∑ i : Fin n, c i * Real.exp (-x i * t)) ^ 2 := by
      have hsq : ∀ t : ℝ, (∑ i : Fin n, c i * Real.exp (-x i * t)) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, c i * c j * Real.exp (-(x i + x j) * t) := fun t => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show -(x i + x j) * t = (-x i * t) + (-x j * t) by ring, Real.exp_add]
        ring
      simp_rw [hsq]
      rw [MeasureTheory.integral_finsetSum _ fun i _ =>
            MeasureTheory.integrable_finsetSum _ fun j _ => hint i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun j _ => hint i j]
      refine Finset.sum_congr rfl fun j _ => (hval i j).symm
    change 0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * (1 / (x i + x j))
    rw [hsum]
    exact MeasureTheory.integral_nonneg fun t => sq_nonneg _

private lemma uMatrix_pow_posSemidef {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (m : ℕ) :
    (Matrix.of fun i j : Fin n => (x i * x j / (x i + x j) ^ 2) ^ m).PosSemidef := by
  have hM := cauchyMatrix_posSemidef x hx
  have hR : (Matrix.of fun i j : Fin n => x i * x j).PosSemidef := by
    apply posSemidef_of_quad
    · ext i j; simp [Matrix.conjTranspose_apply, mul_comm]
    · intro c
      have heq : ∑ i : Fin n, ∑ j : Fin n, c i * c j * (x i * x j) =
          (∑ i : Fin n, c i * x i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      change 0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * (x i * x j)
      rw [heq]
      exact sq_nonneg _
  have hU : (Matrix.of fun i j : Fin n => x i * x j / (x i + x j) ^ 2).PosSemidef := by
    have heq : (Matrix.of fun i j : Fin n => x i * x j / (x i + x j) ^ 2) =
        (Matrix.of fun i j : Fin n => x i * x j).hadamard
          ((Matrix.of fun i j : Fin n => 1 / (x i + x j)).hadamard
            (Matrix.of fun i j : Fin n => 1 / (x i + x j))) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.hadamard_apply]
      have hsum : x i + x j ≠ 0 := by linarith [hx i, hx j]
      field_simp
    rw [heq]
    exact hR.hadamard (hM.hadamard hM)
  induction m with
  | zero =>
    apply posSemidef_of_quad
    · ext i j; simp [Matrix.conjTranspose_apply]
    · intro c
      have heq : ∑ i : Fin n, ∑ j : Fin n, c i * c j * (1 : ℝ) = (∑ i : Fin n, c i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      change 0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * (x i * x j / (x i + x j) ^ 2) ^ 0
      simp only [pow_zero]
      rw [heq]
      exact sq_nonneg _
  | succ m ih =>
    have heq : (Matrix.of fun i j : Fin n => (x i * x j / (x i + x j) ^ 2) ^ (m + 1)) =
        (Matrix.of fun i j : Fin n => x i * x j / (x i + x j) ^ 2).hadamard
          (Matrix.of fun i j : Fin n => (x i * x j / (x i + x j) ^ 2) ^ m) := by
      ext i j
      simp [Matrix.hadamard_apply, pow_succ']
    rw [heq]
    exact hU.hadamard ih

private lemma w_main :
    ∀ (n : ℕ) (a : Fin n → ℚ) (c : Fin n → ℝ), (∀ i, 0 < a i) →
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * invJ (a i) (a j) := by
  intro n a c ha
  let x : Fin n → ℝ := fun i => (a i : ℝ)
  have hx : ∀ i, 0 < x i := fun i => Rat.cast_pos.mpr (ha i)
  let F : ℕ → ℝ := fun N =>
    ∑ i : Fin n, ∑ j : Fin n,
      c i * c j * ((1 / 512 : ℝ) * (x i * x j / (x i + x j) ^ 2) ^ 2 *
        ∑ k ∈ Finset.range N, ((k + 2 : ℝ) * (k + 1 : ℝ)) * (x i * x j / (x i + x j) ^ 2) ^ k)
  have hF_nonneg : ∀ N : ℕ, 0 ≤ F N := fun N => by
    have hrew : F N = (1 / 512 : ℝ) * ∑ k ∈ Finset.range N, ((k + 2 : ℝ) * (k + 1 : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * (x i * x j / (x i + x j) ^ 2) ^ (k + 2) := by
      dsimp only [F]
      have h1 : ∀ i j : Fin n,
          c i * c j * ((1 / 512 : ℝ) * (x i * x j / (x i + x j) ^ 2) ^ 2 *
            ∑ k ∈ Finset.range N, ((k + 2 : ℝ) * (k + 1 : ℝ)) * (x i * x j / (x i + x j) ^ 2) ^ k) =
          ∑ k ∈ Finset.range N,
            (1 / 512 : ℝ) * ((k + 2 : ℝ) * (k + 1 : ℝ)) *
              (c i * c j * (x i * x j / (x i + x j) ^ 2) ^ (k + 2)) := fun i j => by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_add]; ring
      simp_rw [h1]
      trans ∑ i : Fin n, ∑ k ∈ Finset.range N, ∑ j : Fin n,
          (1 / 512 : ℝ) * ((k + 2 : ℝ) * (k + 1 : ℝ)) *
            (c i * c j * (x i * x j / (x i + x j) ^ 2) ^ (k + 2))
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) ?_)
    exact quad_of_posSemidef (uMatrix_pow_posSemidef x hx (k + 2)) c
  have hF_tendsto : Filter.Tendsto F Filter.atTop
      (nhds (∑ i : Fin n, ∑ j : Fin n, c i * c j * invJ (a i) (a j))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    rw [invJ_eq_u (a i) (a j) (ha i) (ha j)]
    have hu := u_nonneg_le_quarter (hx i) (hx j)
    exact (tendsto_partial_sum hu.1 (lt_of_le_of_lt hu.2 (by norm_num))).const_mul (c i * c j)
  exact ge_of_tendsto' hF_tendsto hF_nonneg

end OMA.S_mo_364731

theorem OMA.solution : type_of% @OMA.S_mo_364731.main := OMA.S_mo_364731.w_main

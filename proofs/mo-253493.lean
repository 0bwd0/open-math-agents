import OMAStatements.S_mo_253493

open OMA.S_mo_253493

namespace OMA.P_mo_253493

private lemma matrix_pow_entry_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∀ p q : Fin n, |(M ^ m) p q| ≤ C ^ m := by
  let C : ℝ := 1 + ∑ p : Fin n, ∑ q : Fin n, |M p q|
  have hC : 1 ≤ C := by
    have h0 : 0 ≤ ∑ p : Fin n, ∑ q : Fin n, |M p q| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨C, by linarith, fun m => ?_⟩
  induction m with
  | zero =>
    intro p q
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    intro p q
    rw [pow_succ, Matrix.mul_apply]
    calc |∑ k : Fin n, (M ^ m) p k * M k q|
        ≤ ∑ k : Fin n, |(M ^ m) p k * M k q| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin n, |(M ^ m) p k| * |M k q| := by
        refine Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ ≤ ∑ k : Fin n, C ^ m * |M k q| := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (ih p k) (abs_nonneg _)
      _ = C ^ m * ∑ k : Fin n, |M k q| := by rw [← Finset.mul_sum]
      _ ≤ C ^ m * C := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hle1 : ∑ k : Fin n, |M k q| ≤ ∑ k : Fin n, ∑ r : Fin n, |M k r| :=
          Finset.sum_le_sum fun k _ =>
            Finset.single_le_sum (f := fun r => |M k r|) (fun r _ => abs_nonneg _) (Finset.mem_univ q)
        linarith
      _ = C ^ (m + 1) := by rw [pow_succ]

private lemma exp_matrix_summable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Summable (fun m : ℕ => (m.factorial⁻¹ : ℚ) • M ^ m) := by
  obtain ⟨C, hC, hbound⟩ := matrix_pow_entry_bound M
  refine Pi.summable.mpr fun p => Pi.summable.mpr fun q => ?_
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial C) fun m => ?_
  simp only [Matrix.smul_apply, Rat.smul_def, Real.norm_eq_abs, abs_mul]
  have hfac : |((m.factorial⁻¹ : ℚ) : ℝ)| = (m.factorial : ℝ)⁻¹ := by
    push_cast
    exact abs_of_nonneg (by positivity)
  rw [hfac]
  calc (m.factorial : ℝ)⁻¹ * |(M ^ m) p q|
      ≤ (m.factorial : ℝ)⁻¹ * C ^ m := by gcongr; exact hbound m p q
    _ = C ^ m / (m.factorial : ℝ) := by ring

private lemma matrix_exp_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    (NormedSpace.exp M) p q = ∑' m : ℕ, (m.factorial : ℝ)⁻¹ * (M ^ m) p q := by
  rw [NormedSpace.exp_eq_tsum_rat]
  let eval_pq : Matrix (Fin n) (Fin n) ℝ →+ ℝ :=
    { toFun := fun X => X p q
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hcont : Continuous eval_pq := (continuous_apply q).comp (continuous_apply p)
  have hts := ((exp_matrix_summable M).hasSum.map eval_pq hcont).tsum_eq.symm
  dsimp only [eval_pq, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hts
  change (∑' m : ℕ, (m.factorial⁻¹ : ℚ) • M ^ m) p q = _
  exact hts.trans (tsum_congr fun m => by
    change ((m.factorial⁻¹ : ℚ) • M ^ m) p q = (m.factorial : ℝ)⁻¹ * (M ^ m) p q
    simp [Matrix.smul_apply, Rat.smul_def])

private lemma solutionVector_zero (N : ℕ) (a b : ℝ) (i : Fin (2 * N + 1)) :
    solutionVector N a b 0 i = 1 := by
  simp [solutionVector, NormedSpace.exp_zero, Matrix.one_mulVec]

private lemma solutionVector_pos (N : ℕ) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (i : Fin (2 * N + 1)) :
    0 < solutionVector N a b t i := by
  let A := tridiagonal N a b
  let B := A + (a * (N : ℝ)) • (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ)
  have hB_nonneg : ∀ p q, 0 ≤ B p q := by
    intro p q
    simp only [B, A, tridiagonal, Matrix.add_apply, Matrix.diagonal_apply, diagonalRate,
      Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      have hadj : ¬ Adjacent p p := by
        simp [Adjacent]
      simp only [↓reduceIte, hadj, add_zero, mul_one]
      have : a * ((p.val : ℝ) - N) + a * N = a * (p.val : ℝ) := by ring
      rw [this]
      positivity
    · simp only [hpq, ↓reduceIte, zero_add, mul_zero, add_zero]
      split_ifs <;> linarith
  have hcomm : Commute (t • B) ((-(t * a * (N : ℝ))) • (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ)) :=
    (Commute.one_right (t • B)).smul_right _
  have hsum_eq : t • A = t • B + (-(t * a * (N : ℝ))) • (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) := by
    ext p q
    simp [B, A, smul_add]
    ring
  have hexp_eq : NormedSpace.exp (t • A) =
      NormedSpace.exp (t • B) * NormedSpace.exp ((-(t * a * (N : ℝ))) • (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ)) := by
    rw [hsum_eq]
    exact Matrix.exp_add_of_commute _ _ hcomm
  have hexp_scalar : NormedSpace.exp ((-(t * a * (N : ℝ))) • (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ)) =
      Real.exp (-(t * a * (N : ℝ))) • (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) := by
    have hdiag : (-(t * a * (N : ℝ))) • (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) =
        Matrix.diagonal (fun _ => -(t * a * (N : ℝ))) := by
      ext p q; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag, Matrix.exp_diagonal]
    ext p q
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hpq
    · have heval : NormedSpace.exp (fun _ : Fin (2 * N + 1) => -(t * a * (N : ℝ))) p =
          Real.exp (-(t * a * (N : ℝ))) := by
        rw [Real.exp_eq_exp_ℝ]
        simp only [NormedSpace.exp_eq_tsum_rat]
        have hs : Summable (fun n : ℕ => (n.factorial⁻¹ : ℚ) • (fun _ : Fin (2 * N + 1) => -(t * a * (N : ℝ))) ^ n) := by
          rw [Pi.summable]
          intro _
          have hsr := Real.summable_pow_div_factorial (-(t * a * (N : ℝ)))
          convert hsr using 1
          ext n
          simp [Rat.smul_def, div_eq_inv_mul, mul_comm]
        rw [tsum_apply hs]
        rfl
      rw [heval, mul_one]
    · simp
  have htB_nonneg : ∀ m : ℕ, ∀ p q, 0 ≤ ((t • B) ^ m) p q := by
    intro m
    induction m with
    | zero =>
      intro p q
      simp [Matrix.one_apply]
      split_ifs <;> norm_num
    | succ m ih =>
      intro p q
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_nonneg fun k _ => ?_
      refine mul_nonneg (ih p k) ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg ht (hB_nonneg k q)
  have hexpB_summable_mat : Summable (fun m : ℕ => (m.factorial⁻¹ : ℚ) • (t • B) ^ m) :=
    exp_matrix_summable (t • B)
  have hexpB_entry : ∀ p q,
      (NormedSpace.exp (t • B)) p q = ∑' m : ℕ, ((m.factorial : ℝ)⁻¹ * ((t • B) ^ m) p q) :=
    fun p q => matrix_exp_entry (t • B) p q
  have hexpB_summable : ∀ p q, Summable (fun m : ℕ => (m.factorial : ℝ)⁻¹ * ((t • B) ^ m) p q) := by
    intro p q
    have hs1 : Summable (fun m : ℕ => ((m.factorial⁻¹ : ℚ) • (t • B) ^ m) p) :=
      (Pi.summable.mp hexpB_summable_mat) p
    have hs2 := (Pi.summable.mp hs1) q
    simpa [Rat.smul_def] using hs2
  have hexpB_nonneg : ∀ p q, 0 ≤ (NormedSpace.exp (t • B)) p q := by
    intro p q
    rw [hexpB_entry p q]
    exact tsum_nonneg fun m => mul_nonneg (by positivity) (htB_nonneg m p q)
  have hexpB_diag : 1 ≤ (NormedSpace.exp (t • B)) i i := by
    rw [hexpB_entry i i]
    have h0 := (hexpB_summable i i).le_tsum 0 (fun m _ => mul_nonneg (by positivity) (htB_nonneg m i i))
    simpa using h0
  have hmulVec_pos : 1 ≤ ((NormedSpace.exp (t • B)).mulVec (fun _ => 1)) i := by
    simp only [Matrix.mulVec, dotProduct, mul_one]
    have hle : (NormedSpace.exp (t • B)) i i ≤ ∑ j : Fin (2 * N + 1), (NormedSpace.exp (t • B)) i j :=
      Finset.single_le_sum (fun j _ => hexpB_nonneg i j) (Finset.mem_univ i)
    exact hexpB_diag.trans hle
  have hsol_eq : solutionVector N a b t i =
      Real.exp (-(t * a * (N : ℝ))) * ((NormedSpace.exp (t • B)).mulVec (fun _ => 1)) i := by
    simp only [solutionVector]
    rw [hexp_eq, hexp_scalar, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hsol_eq]
  exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one hmulVec_pos)

private lemma solutionVector_coord_tsum (N : ℕ) (a b u : ℝ) (i : Fin (2 * N + 1)) :
    solutionVector N a b u i =
      ∑' m : ℕ, (m.factorial : ℝ)⁻¹ * u ^ m * (((tridiagonal N a b) ^ m).mulVec (fun _ => 1) i) := by
  let A := tridiagonal N a b
  have hexp_eq : NormedSpace.exp (u • A) = ∑' m : ℕ, (m.factorial⁻¹ : ℚ) • (u • A) ^ m := by
    rw [NormedSpace.exp_eq_tsum_rat]
  have hs_uA : Summable (fun m : ℕ => (m.factorial⁻¹ : ℚ) • (u • A) ^ m) := exp_matrix_summable (u • A)
  have hmul_sum : ∀ j : Fin (2 * N + 1),
      (NormedSpace.exp (u • A)) i j = ∑' m : ℕ, (m.factorial : ℝ)⁻¹ * u ^ m * ((A ^ m) i j) := by
    intro j
    rw [matrix_exp_entry (u • A) i j]
    refine tsum_congr fun m => ?_
    simp [smul_pow, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  have hs_entry : ∀ j : Fin (2 * N + 1),
      Summable (fun m : ℕ => (m.factorial : ℝ)⁻¹ * u ^ m * ((A ^ m) i j)) := by
    intro j
    have hs1 := (Pi.summable.mp hs_uA) i
    have hs2 := (Pi.summable.mp hs1) j
    refine hs2.congr fun m => ?_
    simp [Rat.smul_def, smul_pow, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  simp only [solutionVector, Matrix.mulVec, dotProduct, mul_one]
  dsimp only [A] at hmul_sum
  simp_rw [hmul_sum]
  rw [← Summable.tsum_finsetSum (fun j _ => hs_entry j)]
  refine tsum_congr fun m => ?_
  dsimp only [A]
  rw [← Finset.mul_sum]

private lemma hasDerivAt_solutionVector_coord (N : ℕ) (a b t : ℝ) (i : Fin (2 * N + 1)) :
    HasDerivAt (fun u => solutionVector N a b u i)
      (((tridiagonal N a b).mulVec (solutionVector N a b t)) i) t := by
  let A := tridiagonal N a b
  obtain ⟨C, hC, hbound⟩ := matrix_pow_entry_bound A
  let c : ℕ → ℝ := fun m => ((A ^ m).mulVec (fun _ => 1)) i
  have hc_bound : ∀ m : ℕ, |c m| ≤ (2 * N + 1 : ℝ) * C ^ m := by
    intro m
    simp only [c, Matrix.mulVec, dotProduct, mul_one]
    calc |∑ j : Fin (2 * N + 1), (A ^ m) i j|
        ≤ ∑ j : Fin (2 * N + 1), |(A ^ m) i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (2 * N + 1), C ^ m := Finset.sum_le_sum fun j _ => hbound m i j
      _ = (2 * N + 1 : ℝ) * C ^ m := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; rfl
  let R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun m u => (m.factorial : ℝ)⁻¹ * u ^ m * c m
  let g' : ℕ → ℝ → ℝ := fun m u => if m = 0 then 0 else ((m - 1).factorial : ℝ)⁻¹ * u ^ (m - 1) * c m
  let bound : ℕ → ℝ := fun m =>
    if m = 0 then 0 else ((m - 1).factorial : ℝ)⁻¹ * R ^ (m - 1) * ((2 * N + 1 : ℝ) * C ^ m)
  have hbound_sum : Summable bound := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun k : ℕ => bound (k + 1)) =
        fun k => ((2 * N + 1 : ℝ) * C) * ((R * C) ^ k / (k.factorial : ℝ)) := by
      ext k
      simp only [bound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, mul_pow, pow_succ]
      ring
    rw [heq]
    exact (Real.summable_pow_div_factorial (R * C)).mul_left _
  have hg : ∀ m u, u ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g m) (g' m u) u := by
    intro m u _
    cases m with
    | zero =>
      simp only [g, g', Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul, ↓reduceIte]
      exact hasDerivAt_const u _
    | succ m =>
      simp only [g, g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hpow : HasDerivAt (fun z : ℝ => z ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * u ^ m) u :=
        hasDerivAt_pow (m + 1) u
      have hmul := (hpow.const_mul ((m + 1).factorial : ℝ)⁻¹).mul_const (c (m + 1))
      have hder : ((m + 1).factorial : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * u ^ m) * c (m + 1) =
          (m.factorial : ℝ)⁻¹ * u ^ m * c (m + 1) := by
        have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        rw [hfac]
        push_cast
        field_simp [hm1]
      rwa [← hder]
  have hg' : ∀ m u, u ∈ Metric.ball (0 : ℝ) R → ‖g' m u‖ ≤ bound m := by
    { intro m u hu
      cases m with
      | zero => simp [g', bound]
      | succ m =>
        simp only [g', bound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m.factorial) : (0 : ℝ) ≤ (m.factorial : ℝ)⁻¹)]
        have huR : |u| ≤ R := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
          exact hu.le
        gcongr
        exact hc_bound (m + 1) }
  have hs0 : Summable (fun m => g m 0) := by
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial 0).mul_left (2 * N + 1 : ℝ)) fun m => ?_
    simp only [g, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m.factorial) : (0 : ℝ) ≤ (m.factorial : ℝ)⁻¹)]
    cases m with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul]
      simpa using hc_bound 0
    | succ m =>
      simp [zero_pow (Nat.succ_ne_zero m)]
  have hmain : HasDerivAt (fun u => solutionVector N a b u i) (∑' m : ℕ, g' m t) t := by
    have hfun_eq : (fun u => ∑' m : ℕ, g m u) = fun u => solutionVector N a b u i :=
      funext fun u => (solutionVector_coord_tsum N a b u i).symm
    rw [← hfun_eq]
    exact hasDerivAt_tsum_of_isPreconnected hbound_sum Metric.isOpen_ball
      (convex_ball (0 : ℝ) R).isPreconnected hg hg' (Metric.mem_ball_self hR) hs0
      (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have hsum_g' : Summable (fun m => g' m t) :=
    Summable.of_norm_bounded hbound_sum fun m => hg' m t (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have hderiv_eq : (∑' m : ℕ, g' m t) = (A.mulVec (solutionVector N a b t)) i := by
    rw [hsum_g'.tsum_eq_zero_add]
    have hz : g' 0 t = 0 := rfl
    rw [hz, zero_add]
    have hshift : (fun m : ℕ => g' (m + 1) t) =
        fun m => ∑ j : Fin (2 * N + 1), A i j * ((m.factorial : ℝ)⁻¹ * t ^ m * ((A ^ m).mulVec (fun _ => 1) j)) := by
      ext m
      simp only [g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hc_succ : c (m + 1) = ∑ j : Fin (2 * N + 1), A i j * ((A ^ m).mulVec (fun _ => 1) j) := by
        simp only [c, pow_succ', ← Matrix.mulVec_mulVec]
        rfl
      rw [hc_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hs_j : ∀ j : Fin (2 * N + 1),
        Summable (fun m : ℕ => A i j * ((m.factorial : ℝ)⁻¹ * t ^ m * ((A ^ m).mulVec (fun _ => 1) j))) := by
      intro j
      refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|t| * C)).mul_left (|A i j| * (2 * N + 1 : ℝ))) fun m => ?_
      simp only [Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m.factorial) : (0 : ℝ) ≤ (m.factorial : ℝ)⁻¹)]
      have hvec_b : |((A ^ m).mulVec (fun _ => 1)) j| ≤ (2 * N + 1 : ℝ) * C ^ m := by
        simp only [Matrix.mulVec, dotProduct, mul_one]
        calc |∑ r : Fin (2 * N + 1), (A ^ m) j r|
            ≤ ∑ r : Fin (2 * N + 1), |(A ^ m) j r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : Fin (2 * N + 1), C ^ m := Finset.sum_le_sum fun r _ => hbound m j r
          _ = (2 * N + 1 : ℝ) * C ^ m := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; rfl
      calc |A i j| * ((m.factorial : ℝ)⁻¹ * |t| ^ m * |((A ^ m).mulVec (fun _ => 1)) j|)
          ≤ |A i j| * ((m.factorial : ℝ)⁻¹ * |t| ^ m * ((2 * N + 1 : ℝ) * C ^ m)) := by gcongr
        _ = (|A i j| * (2 * N + 1 : ℝ)) * ((|t| * C) ^ m / (m.factorial : ℝ)) := by
            rw [mul_pow]; ring
    rw [hshift, Summable.tsum_finsetSum (fun j _ => hs_j j)]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [A]
    rw [tsum_mul_left, solutionVector_coord_tsum]
    simp [Matrix.mulVec, dotProduct]
  rw [hderiv_eq] at hmain
  exact hmain

private lemma continuous_solutionVector_coord (N : ℕ) (a b : ℝ) (i : Fin (2 * N + 1)) :
    Continuous (fun u => solutionVector N a b u i) := by
  rw [continuous_iff_continuousAt]
  intro u
  exact (hasDerivAt_solutionVector_coord N a b u i).continuousAt

private lemma tridiagonal_mulVec_apply (N : ℕ) (a b : ℝ) (v : Fin (2 * N + 1) → ℝ)
    (m : Fin (2 * N + 1)) :
    ((tridiagonal N a b).mulVec v) m =
      a * ((m.val : ℝ) - N) * v m +
      (if h : 0 < m.val then b * v ⟨m.val - 1, by omega⟩ else 0) +
      (if h : m.val + 1 < 2 * N + 1 then b * v ⟨m.val + 1, h⟩ else 0) := by
  simp only [tridiagonal, Matrix.add_mulVec, Pi.add_apply]
  have hdiag : (Matrix.diagonal (diagonalRate N a)).mulVec v m = a * ((m.val : ℝ) - N) * v m := by
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, diagonalRate]
  rw [hdiag]
  have hoff : (Matrix.of (fun i j => if Adjacent i j then b else 0)).mulVec v m =
      (if h : 0 < m.val then b * v ⟨m.val - 1, by omega⟩ else 0) +
      (if h : m.val + 1 < 2 * N + 1 then b * v ⟨m.val + 1, h⟩ else 0) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hsplit : (∑ j : Fin (2 * N + 1), (if Adjacent m j then b else 0) * v j) =
        (∑ j : Fin (2 * N + 1), if j.val + 1 = m.val then b * v j else 0) +
        (∑ j : Fin (2 * N + 1), if m.val + 1 = j.val then b * v j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Adjacent]
      by_cases h1 : j.val + 1 = m.val <;> by_cases h2 : m.val + 1 = j.val
      · omega
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hsplit]
    congr 1
    · by_cases hm : 0 < m.val
      · rw [dif_pos hm]
        let p : Fin (2 * N + 1) := ⟨m.val - 1, by omega⟩
        have heq : (fun j : Fin (2 * N + 1) => if j.val + 1 = m.val then b * v j else 0) =
            fun j => if j = p then b * v p else 0 := by
          ext j
          by_cases hj : j = p
          · subst hj; simp [p]; omega
          · have hne : ¬ (j.val + 1 = m.val) := by
              intro h; apply hj; ext; dsimp [p]; omega
            simp [hj, hne]
        rw [heq, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rfl
      · rw [dif_neg hm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : ¬ (j.val + 1 = m.val) := by omega
        simp [this]
    · by_cases hm : m.val + 1 < 2 * N + 1
      · rw [dif_pos hm]
        let q : Fin (2 * N + 1) := ⟨m.val + 1, hm⟩
        have heq : (fun j : Fin (2 * N + 1) => if m.val + 1 = j.val then b * v j else 0) =
            fun j => if j = q then b * v q else 0 := by
          ext j
          by_cases hj : j = q
          · subst hj; simp [q]
          · have hne : ¬ (m.val + 1 = j.val) := by
              intro h; apply hj; ext; dsimp [q]; omega
            simp [hj, hne]
        rw [heq, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rfl
      · rw [dif_neg hm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : ¬ (m.val + 1 = j.val) := by omega
        simp [this]
  rw [hoff]
  ring

private lemma ge_deriv_of_barrier {f : ℝ → ℝ} {f' s₀ : ℝ} (hs₀ : 0 < s₀)
    (hf : HasDerivAt f f' s₀) (hneg : ∀ s ∈ Set.Ico 0 s₀, f s < 0) (hf0 : f s₀ = 0) :
    0 ≤ f' := by
  have htend : Filter.Tendsto (slope f s₀) (nhdsWithin s₀ (Set.Iio s₀)) (nhds f') :=
    hf.tendsto_slope.mono_left (nhdsWithin_mono s₀ fun _ h => ne_of_lt h)
  have hmem : Set.Ioo 0 s₀ ∈ nhdsWithin s₀ (Set.Iio s₀) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds hs₀, fun s hs => ⟨hs.1, hs.2⟩⟩
  refine ge_of_tendsto htend (Filter.eventually_of_mem hmem fun s hs => ?_)
  rw [slope_def_field, hf0, sub_zero]
  have h1 : s - s₀ < 0 := sub_neg.mpr hs.2
  have h2 : f s < 0 := hneg s ⟨hs.1.le, hs.2⟩
  exact div_nonneg_of_nonpos h2.le h1.le

end OMA.P_mo_253493

open OMA.P_mo_253493 in
theorem OMA.solution : type_of% @OMA.S_mo_253493.main := by
  intro a b t ha hb ht
  refine ⟨2 * Real.exp (a + b), 2 + 2 * b, by positivity, by positivity, fun N i j hij => ?_⟩
  let v : ℝ → Fin (2 * N + 1) → ℝ := solutionVector N a b
  have hv_pos : ∀ s, 0 ≤ s → ∀ m, 0 < v s m := fun s hs m => solutionVector_pos N ha hb.le hs m
  have hv_coord_cont : ∀ m, Continuous (fun s => v s m) :=
    fun m => continuous_solutionVector_coord N a b m
  let r : Fin (2 * N) → ℝ → ℝ := fun k s =>
    v s ⟨k.val + 1, by omega⟩ / v s ⟨k.val, by omega⟩
  let r_inv : Fin (2 * N) → ℝ → ℝ := fun k s =>
    v s ⟨k.val, by omega⟩ / v s ⟨k.val + 1, by omega⟩
  have hbound1 : ∀ k : Fin (2 * N), r k t ≤ 2 * Real.exp (a + b) := by
    by_cases ht0 : t = 0
    · intro k
      subst ht0
      simp only [r, v, solutionVector_zero, div_one]
      have hexp : 1 ≤ Real.exp (a + b) := Real.one_le_exp (by linarith)
      linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      let B₁ : ℝ → ℝ := fun s => 2 * Real.exp ((a + b) * s)
      have hB₁_le : B₁ t ≤ 2 * Real.exp (a + b) := by
        dsimp only [B₁]
        have : (a + b) * t ≤ a + b := mul_le_of_le_one_right (by linarith) ht.2
        gcongr
      suffices h : ∀ k : Fin (2 * N), r k t ≤ B₁ t from fun k => (h k).trans hB₁_le
      by_contra hnot
      push Not at hnot
      let S₁ : Set ℝ := Set.Icc 0 t ∩ ⋃ k : Fin (2 * N), {s | B₁ s * v s ⟨k.val, by omega⟩ ≤ v s ⟨k.val + 1, by omega⟩}
      have hS₁_closed : IsClosed S₁ := by
        refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun k => isClosed_le ?_ ?_)
        · exact (by fun_prop : Continuous B₁).mul (hv_coord_cont _)
        · exact hv_coord_cont _
      have hS₁_ne : S₁.Nonempty := by
        obtain ⟨k, hk⟩ := hnot
        refine ⟨t, ⟨ht.1, le_rfl⟩, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
        exact (le_div_iff₀ (hv_pos t ht.1 _)).mp hk.le
      have hS₁_bdd : BddBelow S₁ := ⟨0, fun _ hx => hx.1.1⟩
      let s₀ := sInf S₁
      have hs₀_mem : s₀ ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne hS₁_bdd
      have hs₀_Icc : s₀ ∈ Set.Icc 0 t := hs₀_mem.1
      have hs₀_pos : 0 < s₀ := by
        refine lt_of_le_of_ne hs₀_Icc.1 (Ne.symm ?_)
        intro h0
        have h0_mem : 0 ∈ S₁ := h0 ▸ hs₀_mem
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h0_mem.2
        simp only [Set.mem_ofPred_eq, B₁, mul_zero, Real.exp_zero, mul_one, v, solutionVector_zero] at hk
        norm_num at hk
      obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hs₀_mem.2
      have hk₀_le : ∀ k : Fin (2 * N), ∀ s ∈ Set.Ico 0 s₀,
          v s ⟨k.val + 1, by omega⟩ < B₁ s * v s ⟨k.val, by omega⟩ := by
        intro k s hs
        by_contra hge
        push Not at hge
        have hs_mem : s ∈ S₁ := ⟨⟨hs.1, hs.2.le.trans hs₀_Icc.2⟩, Set.mem_iUnion.mpr ⟨k, hge⟩⟩
        exact absurd (csInf_le hS₁_bdd hs_mem) (not_le_of_gt hs.2)
      have hk₀_at : ∀ k : Fin (2 * N),
          v s₀ ⟨k.val + 1, by omega⟩ ≤ B₁ s₀ * v s₀ ⟨k.val, by omega⟩ := by
        intro k
        have hcont1 : Continuous (fun s => v s ⟨k.val + 1, by omega⟩) := hv_coord_cont _
        have hcont2 : Continuous (fun s => B₁ s * v s ⟨k.val, by omega⟩) :=
          (by fun_prop : Continuous B₁).mul (hv_coord_cont _)
        have htend1 : Filter.Tendsto (fun s => v s ⟨k.val + 1, by omega⟩) (nhdsWithin s₀ (Set.Iio s₀))
            (nhds (v s₀ ⟨k.val + 1, by omega⟩)) :=
          hcont1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have htend2 : Filter.Tendsto (fun s => B₁ s * v s ⟨k.val, by omega⟩) (nhdsWithin s₀ (Set.Iio s₀))
            (nhds (B₁ s₀ * v s₀ ⟨k.val, by omega⟩)) :=
          hcont2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hmem : Set.Ioo 0 s₀ ∈ nhdsWithin s₀ (Set.Iio s₀) := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds hs₀_pos, fun s hs => ⟨hs.1, hs.2⟩⟩
        exact le_of_tendsto_of_tendsto htend1 htend2 (Filter.eventually_of_mem hmem fun s hs =>
          (hk₀_le k s ⟨hs.1.le, hs.2⟩).le)
      have hk₀_eq : v s₀ ⟨k₀.val + 1, by omega⟩ = B₁ s₀ * v s₀ ⟨k₀.val, by omega⟩ :=
        le_antisymm (hk₀_at k₀) hk₀
      let f : ℝ → ℝ := fun s => r k₀ s - B₁ s
      have hf_neg : ∀ s ∈ Set.Ico 0 s₀, f s < 0 := by
        intro s hs
        dsimp only [f, r]
        rw [sub_neg, div_lt_iff₀ (hv_pos s hs.1 _)]
        exact hk₀_le k₀ s hs
      have hf_0 : f s₀ = 0 := by
        dsimp only [f, r]
        rw [hk₀_eq, mul_div_cancel_right₀ _ (hv_pos s₀ hs₀_Icc.1 _).ne', sub_self]
      have hdv1 := hasDerivAt_solutionVector_coord N a b s₀ ⟨k₀.val + 1, by omega⟩
      have hdv0 := hasDerivAt_solutionVector_coord N a b s₀ ⟨k₀.val, by omega⟩
      have hdr : HasDerivAt (r k₀)
          (((((tridiagonal N a b).mulVec (v s₀)) ⟨k₀.val + 1, by omega⟩) * v s₀ ⟨k₀.val, by omega⟩ -
            v s₀ ⟨k₀.val + 1, by omega⟩ * (((tridiagonal N a b).mulVec (v s₀)) ⟨k₀.val, by omega⟩)) /
            (v s₀ ⟨k₀.val, by omega⟩) ^ 2) s₀ :=
        hdv1.div hdv0 (hv_pos s₀ hs₀_Icc.1 _).ne'
      have hdB : HasDerivAt B₁ (2 * ((a + b) * Real.exp ((a + b) * s₀))) s₀ := by
        have h1 : HasDerivAt (fun s => (a + b) * s) (a + b) s₀ := by
          simpa using (hasDerivAt_id s₀).const_mul (a + b)
        exact (h1.exp.const_mul 2).congr_deriv (by ring)
      have hdf := hdr.sub hdB
      have hderiv_nonneg := ge_deriv_of_barrier hs₀_pos hdf hf_neg hf_0
      -- Now bound r' k₀ s₀ ≤ a * B₁ s₀ + b
      have hv0_pos : 0 < v s₀ ⟨k₀.val, by omega⟩ := hv_pos s₀ hs₀_Icc.1 _
      have hv1_pos : 0 < v s₀ ⟨k₀.val + 1, by omega⟩ := hv_pos s₀ hs₀_Icc.1 _
      have hmul1 := tridiagonal_mulVec_apply N a b (v s₀) ⟨k₀.val + 1, by omega⟩
      have hmul0 := tridiagonal_mulVec_apply N a b (v s₀) ⟨k₀.val, by omega⟩
      have hleft1 : (if h : 0 < k₀.val + 1 then b * v s₀ ⟨k₀.val + 1 - 1, by omega⟩ else 0) =
          b * v s₀ ⟨k₀.val, by omega⟩ := by
        rw [dif_pos (Nat.succ_pos _)]
        rfl
      have hright0 : (if h : k₀.val + 1 < 2 * N + 1 then b * v s₀ ⟨k₀.val + 1, h⟩ else 0) =
          b * v s₀ ⟨k₀.val + 1, by omega⟩ := by
        rw [dif_pos (by omega)]
      have hright1_le : (if h : k₀.val + 1 + 1 < 2 * N + 1 then b * v s₀ ⟨k₀.val + 1 + 1, h⟩ else 0) ≤
          b * (B₁ s₀ * v s₀ ⟨k₀.val + 1, by omega⟩) := by
        split_ifs with h
        · have hk1 := hk₀_at ⟨k₀.val + 1, by omega⟩
          dsimp only at hk1
          have : (⟨k₀.val + 1 + 1, h⟩ : Fin (2 * N + 1)) = ⟨(⟨k₀.val + 1, by omega⟩ : Fin (2 * N)).val + 1, by omega⟩ := rfl
          rw [this]
          exact mul_le_mul_of_nonneg_left hk1 hb.le
        · positivity
      have hleft0_ge : (if h : 0 < k₀.val then b * (v s₀ ⟨k₀.val, by omega⟩ / B₁ s₀) else 0) ≤
          (if h : 0 < k₀.val then b * v s₀ ⟨k₀.val - 1, by omega⟩ else 0) := by
        split_ifs with h
        · have hkm := hk₀_at ⟨k₀.val - 1, by omega⟩
          dsimp only at hkm
          have hBpos : 0 < B₁ s₀ := by positivity
          have heq1 : (⟨k₀.val - 1 + 1, by omega⟩ : Fin (2 * N + 1)) = ⟨k₀.val, by omega⟩ := by
            ext; dsimp; omega
          rw [heq1] at hkm
          have hdiv : v s₀ ⟨k₀.val, by omega⟩ / B₁ s₀ ≤ v s₀ ⟨k₀.val - 1, by omega⟩ :=
            (div_le_iff₀' hBpos).mpr hkm
          exact mul_le_mul_of_nonneg_left hdiv hb.le
        · exact le_rfl
      have hleft0_bound : b * (v s₀ ⟨k₀.val, by omega⟩) ^ 2 / B₁ s₀ * 0 ≤ 0 := by simp
      have hr_bound : (((tridiagonal N a b).mulVec (v s₀)) ⟨k₀.val + 1, by omega⟩ * v s₀ ⟨k₀.val, by omega⟩ -
            v s₀ ⟨k₀.val + 1, by omega⟩ * ((tridiagonal N a b).mulVec (v s₀)) ⟨k₀.val, by omega⟩) /
            (v s₀ ⟨k₀.val, by omega⟩) ^ 2 ≤ a * B₁ s₀ + b := by
        rw [hmul1, hmul0, hleft1, hright0]
        dsimp only at *
        have hdiag_diff : a * (((k₀.val + 1 : ℕ) : ℝ) - N) * v s₀ ⟨k₀.val + 1, by omega⟩ * v s₀ ⟨k₀.val, by omega⟩ -
            v s₀ ⟨k₀.val + 1, by omega⟩ * (a * ((k₀.val : ℝ) - N) * v s₀ ⟨k₀.val, by omega⟩) =
            a * (v s₀ ⟨k₀.val + 1, by omega⟩ * v s₀ ⟨k₀.val, by omega⟩) := by
          push_cast; ring
        have hnum_le : ((a * (((k₀.val + 1 : ℕ) : ℝ) - N) * v s₀ ⟨k₀.val + 1, by omega⟩ + b * v s₀ ⟨k₀.val, by omega⟩ +
            if h : k₀.val + 1 + 1 < 2 * N + 1 then b * v s₀ ⟨k₀.val + 1 + 1, h⟩ else 0) * v s₀ ⟨k₀.val, by omega⟩ -
            v s₀ ⟨k₀.val + 1, by omega⟩ * (a * ((k₀.val : ℝ) - N) * v s₀ ⟨k₀.val, by omega⟩ +
              (if h : 0 < k₀.val then b * v s₀ ⟨k₀.val - 1, by omega⟩ else 0) + b * v s₀ ⟨k₀.val + 1, by omega⟩)) ≤
            (a * B₁ s₀ + b) * (v s₀ ⟨k₀.val, by omega⟩) ^ 2 := by
          have h1 : (if h : k₀.val + 1 + 1 < 2 * N + 1 then b * v s₀ ⟨k₀.val + 1 + 1, h⟩ else 0) * v s₀ ⟨k₀.val, by omega⟩ ≤
              b * (B₁ s₀ * v s₀ ⟨k₀.val + 1, by omega⟩) * v s₀ ⟨k₀.val, by omega⟩ :=
            mul_le_mul_of_nonneg_right hright1_le hv0_pos.le
          have h2 : 0 ≤ v s₀ ⟨k₀.val + 1, by omega⟩ * (if h : 0 < k₀.val then b * v s₀ ⟨k₀.val - 1, by omega⟩ else 0) := by
            refine mul_nonneg hv1_pos.le ?_
            split_ifs
            · exact mul_nonneg hb.le (hv_pos s₀ hs₀_Icc.1 _).le
            · exact le_rfl
          -- Wait: if k₀ = 0, h2 = 0 leaves b * v₀^2! If k₀ > 0, h2 >= b * v₀^2! Either way h2 >= 0 suffices!
          -- Because b * (B₁ s₀ * v₁) * v₀ - b * v₁^2 = b * B₁ s₀^2 * v₀^2 - b * B₁ s₀^2 * v₀^2 = 0!
          have hcancel : b * (B₁ s₀ * v s₀ ⟨k₀.val + 1, by omega⟩) * v s₀ ⟨k₀.val, by omega⟩ -
              v s₀ ⟨k₀.val + 1, by omega⟩ * (b * v s₀ ⟨k₀.val + 1, by omega⟩) = 0 := by
            rw [hk₀_eq]; ring
          have ha_term : a * (v s₀ ⟨k₀.val + 1, by omega⟩ * v s₀ ⟨k₀.val, by omega⟩) =
              a * B₁ s₀ * (v s₀ ⟨k₀.val, by omega⟩) ^ 2 := by
            rw [hk₀_eq]; ring
          push_cast
          linarith
        exact (div_le_iff₀ (sq_pos_of_pos hv0_pos)).mpr hnum_le
      have hB_gt : a * B₁ s₀ + b < 2 * ((a + b) * Real.exp ((a + b) * s₀)) := by
        have hexp_ge : 1 ≤ Real.exp ((a + b) * s₀) :=
          Real.one_le_exp (mul_nonneg (by linarith) hs₀_Icc.1)
        have hB_ge2 : 2 ≤ B₁ s₀ := by dsimp [B₁]; linarith
        have heqB : 2 * ((a + b) * Real.exp ((a + b) * s₀)) = a * B₁ s₀ + b * B₁ s₀ := by
          dsimp [B₁]; ring
        rw [heqB]
        nlinarith
      linarith
  have hbound2 : ∀ k : Fin (2 * N), r_inv k t ≤ 2 + 2 * b := by
    by_cases ht0 : t = 0
    · intro k
      subst ht0
      simp only [r_inv, v, solutionVector_zero, div_one]
      linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      let B₂ : ℝ → ℝ := fun s => 2 + 2 * b * s
      have hB₂_le : B₂ t ≤ 2 + 2 * b := by
        dsimp only [B₂]
        have : 2 * b * t ≤ 2 * b := mul_le_of_le_one_right (by linarith) ht.2
        linarith
      suffices h : ∀ k : Fin (2 * N), r_inv k t ≤ B₂ t from fun k => (h k).trans hB₂_le
      by_contra hnot
      push Not at hnot
      let S₂ : Set ℝ := Set.Icc 0 t ∩ ⋃ k : Fin (2 * N), {s | B₂ s * v s ⟨k.val + 1, by omega⟩ ≤ v s ⟨k.val, by omega⟩}
      have hS₂_closed : IsClosed S₂ := by
        refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun k => isClosed_le ?_ ?_)
        · exact (by fun_prop : Continuous B₂).mul (hv_coord_cont _)
        · exact hv_coord_cont _
      have hS₂_ne : S₂.Nonempty := by
        obtain ⟨k, hk⟩ := hnot
        refine ⟨t, ⟨ht.1, le_rfl⟩, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
        exact (le_div_iff₀ (hv_pos t ht.1 _)).mp hk.le
      have hS₂_bdd : BddBelow S₂ := ⟨0, fun _ hx => hx.1.1⟩
      let s₀ := sInf S₂
      have hs₀_mem : s₀ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
      have hs₀_Icc : s₀ ∈ Set.Icc 0 t := hs₀_mem.1
      have hs₀_pos : 0 < s₀ := by
        refine lt_of_le_of_ne hs₀_Icc.1 (Ne.symm ?_)
        intro h0
        have h0_mem : 0 ∈ S₂ := h0 ▸ hs₀_mem
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h0_mem.2
        simp only [Set.mem_ofPred_eq, B₂, mul_zero, add_zero, v, solutionVector_zero] at hk
        norm_num at hk
      obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hs₀_mem.2
      have hk₀_le : ∀ k : Fin (2 * N), ∀ s ∈ Set.Ico 0 s₀,
          v s ⟨k.val, by omega⟩ < B₂ s * v s ⟨k.val + 1, by omega⟩ := by
        intro k s hs
        by_contra hge
        push Not at hge
        have hs_mem : s ∈ S₂ := ⟨⟨hs.1, hs.2.le.trans hs₀_Icc.2⟩, Set.mem_iUnion.mpr ⟨k, hge⟩⟩
        exact absurd (csInf_le hS₂_bdd hs_mem) (not_le_of_gt hs.2)
      have hk₀_at : ∀ k : Fin (2 * N),
          v s₀ ⟨k.val, by omega⟩ ≤ B₂ s₀ * v s₀ ⟨k.val + 1, by omega⟩ := by
        intro k
        have hcont1 : Continuous (fun s => v s ⟨k.val, by omega⟩) := hv_coord_cont _
        have hcont2 : Continuous (fun s => B₂ s * v s ⟨k.val + 1, by omega⟩) :=
          (by fun_prop : Continuous B₂).mul (hv_coord_cont _)
        have htend1 : Filter.Tendsto (fun s => v s ⟨k.val, by omega⟩) (nhdsWithin s₀ (Set.Iio s₀))
            (nhds (v s₀ ⟨k.val, by omega⟩)) :=
          hcont1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have htend2 : Filter.Tendsto (fun s => B₂ s * v s ⟨k.val + 1, by omega⟩) (nhdsWithin s₀ (Set.Iio s₀))
            (nhds (B₂ s₀ * v s₀ ⟨k.val + 1, by omega⟩)) :=
          hcont2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hmem : Set.Ioo 0 s₀ ∈ nhdsWithin s₀ (Set.Iio s₀) := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds hs₀_pos, fun s hs => ⟨hs.1, hs.2⟩⟩
        exact le_of_tendsto_of_tendsto htend1 htend2 (Filter.eventually_of_mem hmem fun s hs =>
          (hk₀_le k s ⟨hs.1.le, hs.2⟩).le)
      have hk₀_eq : v s₀ ⟨k₀.val, by omega⟩ = B₂ s₀ * v s₀ ⟨k₀.val + 1, by omega⟩ :=
        le_antisymm (hk₀_at k₀) hk₀
      let f : ℝ → ℝ := fun s => r_inv k₀ s - B₂ s
      have hf_neg : ∀ s ∈ Set.Ico 0 s₀, f s < 0 := by
        intro s hs
        dsimp only [f, r_inv]
        rw [sub_neg, div_lt_iff₀ (hv_pos s hs.1 _)]
        exact hk₀_le k₀ s hs
      have hf_0 : f s₀ = 0 := by
        dsimp only [f, r_inv]
        rw [hk₀_eq, mul_div_cancel_right₀ _ (hv_pos s₀ hs₀_Icc.1 _).ne', sub_self]
      have hdv1 := hasDerivAt_solutionVector_coord N a b s₀ ⟨k₀.val + 1, by omega⟩
      have hdv0 := hasDerivAt_solutionVector_coord N a b s₀ ⟨k₀.val, by omega⟩
      have hdr : HasDerivAt (r_inv k₀)
          (((((tridiagonal N a b).mulVec (v s₀)) ⟨k₀.val, by omega⟩) * v s₀ ⟨k₀.val + 1, by omega⟩ -
            v s₀ ⟨k₀.val, by omega⟩ * (((tridiagonal N a b).mulVec (v s₀)) ⟨k₀.val + 1, by omega⟩)) /
            (v s₀ ⟨k₀.val + 1, by omega⟩) ^ 2) s₀ :=
        hdv0.div hdv1 (hv_pos s₀ hs₀_Icc.1 _).ne'
      have hdB : HasDerivAt B₂ (2 * b) s₀ := by
        have h1 : HasDerivAt (fun s => 2 * b * s) (2 * b) s₀ := by
          simpa using (hasDerivAt_id s₀).const_mul (2 * b)
        exact (h1.const_add 2).congr_deriv (by ring)
      have hdf := hdr.sub hdB
      have hderiv_nonneg := ge_deriv_of_barrier hs₀_pos hdf hf_neg hf_0
      have hv0_pos : 0 < v s₀ ⟨k₀.val, by omega⟩ := hv_pos s₀ hs₀_Icc.1 _
      have hv1_pos : 0 < v s₀ ⟨k₀.val + 1, by omega⟩ := hv_pos s₀ hs₀_Icc.1 _
      have hmul1 := tridiagonal_mulVec_apply N a b (v s₀) ⟨k₀.val + 1, by omega⟩
      have hmul0 := tridiagonal_mulVec_apply N a b (v s₀) ⟨k₀.val, by omega⟩
      have hleft1 : (if h : 0 < k₀.val + 1 then b * v s₀ ⟨k₀.val + 1 - 1, by omega⟩ else 0) =
          b * v s₀ ⟨k₀.val, by omega⟩ := by
        rw [dif_pos (Nat.succ_pos _)]
        rfl
      have hright0 : (if h : k₀.val + 1 < 2 * N + 1 then b * v s₀ ⟨k₀.val + 1, h⟩ else 0) =
          b * v s₀ ⟨k₀.val + 1, by omega⟩ := by
        rw [dif_pos (by omega)]
      have hleft0_le : (if h : 0 < k₀.val then b * v s₀ ⟨k₀.val - 1, by omega⟩ else 0) ≤
          b * (B₂ s₀ * v s₀ ⟨k₀.val, by omega⟩) := by
        split_ifs with h
        · have hkm := hk₀_at ⟨k₀.val - 1, by omega⟩
          dsimp only at hkm
          have : (⟨k₀.val - 1 + 1, by omega⟩ : Fin (2 * N + 1)) = ⟨k₀.val, by omega⟩ := by
            ext; dsimp; omega
          rw [this] at hkm
          exact mul_le_mul_of_nonneg_left hkm hb.le
        · have : 0 ≤ B₂ s₀ := by dsimp [B₂]; nlinarith [hs₀_Icc.1]
          exact mul_nonneg hb.le (mul_nonneg this hv0_pos.le)
      have hr_bound : (((tridiagonal N a b).mulVec (v s₀)) ⟨k₀.val, by omega⟩ * v s₀ ⟨k₀.val + 1, by omega⟩ -
            v s₀ ⟨k₀.val, by omega⟩ * ((tridiagonal N a b).mulVec (v s₀)) ⟨k₀.val + 1, by omega⟩) /
            (v s₀ ⟨k₀.val + 1, by omega⟩) ^ 2 ≤ b := by
        rw [hmul1, hmul0, hleft1, hright0]
        dsimp only at *
        have hnum_le : ((a * ((k₀.val : ℝ) - N) * v s₀ ⟨k₀.val, by omega⟩ +
            (if h : 0 < k₀.val then b * v s₀ ⟨k₀.val - 1, by omega⟩ else 0) + b * v s₀ ⟨k₀.val + 1, by omega⟩) *
            v s₀ ⟨k₀.val + 1, by omega⟩ - v s₀ ⟨k₀.val, by omega⟩ *
            (a * (((k₀.val + 1 : ℕ) : ℝ) - N) * v s₀ ⟨k₀.val + 1, by omega⟩ + b * v s₀ ⟨k₀.val, by omega⟩ +
              if h : k₀.val + 1 + 1 < 2 * N + 1 then b * v s₀ ⟨k₀.val + 1 + 1, h⟩ else 0)) ≤
            b * (v s₀ ⟨k₀.val + 1, by omega⟩) ^ 2 := by
          have h1 : (if h : 0 < k₀.val then b * v s₀ ⟨k₀.val - 1, by omega⟩ else 0) * v s₀ ⟨k₀.val + 1, by omega⟩ ≤
              b * (B₂ s₀ * v s₀ ⟨k₀.val, by omega⟩) * v s₀ ⟨k₀.val + 1, by omega⟩ :=
            mul_le_mul_of_nonneg_right hleft0_le hv1_pos.le
          have h2 : 0 ≤ v s₀ ⟨k₀.val, by omega⟩ * (if h : k₀.val + 1 + 1 < 2 * N + 1 then b * v s₀ ⟨k₀.val + 1 + 1, h⟩ else 0) := by
            refine mul_nonneg hv0_pos.le ?_
            split_ifs
            · exact mul_nonneg hb.le (hv_pos s₀ hs₀_Icc.1 _).le
            · exact le_rfl
          have hcancel : b * (B₂ s₀ * v s₀ ⟨k₀.val, by omega⟩) * v s₀ ⟨k₀.val + 1, by omega⟩ -
              v s₀ ⟨k₀.val, by omega⟩ * (b * v s₀ ⟨k₀.val, by omega⟩) = 0 := by
            rw [hk₀_eq]; ring
          have ha_nonneg : 0 ≤ a * (v s₀ ⟨k₀.val, by omega⟩ * v s₀ ⟨k₀.val + 1, by omega⟩) :=
            mul_nonneg ha (mul_nonneg hv0_pos.le hv1_pos.le)
          push_cast
          linarith
        exact (div_le_iff₀ (sq_pos_of_pos hv1_pos)).mpr hnum_le
      linarith
  let k : Fin (2 * N) := ⟨i.val, by omega⟩
  have h1 := hbound1 k
  have h2 := hbound2 k
  dsimp only [r, r_inv] at h1 h2
  have hi_eq : (⟨k.val, by omega⟩ : Fin (2 * N + 1)) = i := by ext; rfl
  have hj_eq : (⟨k.val + 1, by omega⟩ : Fin (2 * N + 1)) = j := by ext; exact hij
  rw [hi_eq, hj_eq] at h1 h2
  exact ⟨h1, h2⟩

import OMAStatements.S_mo_123720
import Mathlib

private lemma norm_inv_factorial_two (k : ℕ) :
    ‖((k.factorial : ℚ)⁻¹ : ℚ_[2])‖ = (2 : ℝ) ^ (padicValNat 2 k.factorial : ℤ) := by
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [show ((k.factorial : ℚ)⁻¹ : ℚ_[2]) = (((k.factorial : ℚ) : ℚ_[2]))⁻¹ by push_cast; rfl]
  rw [norm_inv, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hk, padicValRat.of_nat]
  push_cast
  rw [zpow_neg, inv_inv]

private lemma padicValNat_two_pow_factorial (m : ℕ) :
    padicValNat 2 (2 ^ m).factorial = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', padicValNat_factorial_mul, ih]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
    omega

private lemma norm_lt_half_of_tendsto_exp_terms {lam : PadicAlgCl 2}
    (ht : Filter.Tendsto (fun k : ℕ => ((k.factorial : ℚ)⁻¹ : ℚ) • (lam ^ k))
      Filter.atTop (nhds 0)) :
    ‖lam‖ < (2 : ℝ)⁻¹ := by
  by_contra hle
  rw [not_lt] at hle
  have h1 : ∀ m : ℕ, (2 : ℝ)⁻¹ ≤ ‖((2 ^ m).factorial : ℚ)⁻¹ • (lam ^ (2 ^ m))‖ := by
    intro m
    have hsmul : ((2 ^ m).factorial : ℚ)⁻¹ • (lam ^ (2 ^ m)) =
        (((2 ^ m).factorial : ℚ)⁻¹ : PadicAlgCl 2) * lam ^ (2 ^ m) := by
      rw [Rat.smul_def]
      push_cast
      rfl
    rw [hsmul, norm_mul, norm_pow]
    have hq : ‖(((2 ^ m).factorial : ℚ)⁻¹ : PadicAlgCl 2)‖ =
        (2 : ℝ) ^ (padicValNat 2 (2 ^ m).factorial : ℤ) := by
      have hext := PadicAlgCl.norm_extends 2 (((2 ^ m).factorial : ℚ)⁻¹ : ℚ_[2])
      rw [norm_inv_factorial_two] at hext
      simpa using hext
    rw [hq, padicValNat_two_pow_factorial]
    have hpow : (1 : ℝ) ≤ (2 * ‖lam‖) ^ (2 ^ m) := by
      apply one_le_pow₀
      linarith
    have hcast : ((2 ^ m - 1 : ℕ) : ℤ) = (2 ^ m : ℤ) - 1 :=
      Int.ofNat_sub (Nat.one_le_pow _ _ (by norm_num))
    rw [hcast, zpow_sub₀ (by norm_num)]
    simp only [zpow_one]
    calc (2 : ℝ)⁻¹ = (2 : ℝ) ^ (2 ^ m) / 2 * (2 : ℝ)⁻¹ ^ (2 ^ m) := by
          rw [inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_div]
      _ ≤ (2 : ℝ) ^ (2 ^ m) / 2 * ‖lam‖ ^ (2 ^ m) := by
          gcongr
  have htpow : Filter.Tendsto (fun m : ℕ => (2 ^ m : ℕ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b =>
      ⟨b, fun n hn => le_trans hn (Nat.lt_pow_self (by norm_num : 1 < 2)).le⟩
  have hsub : Filter.Tendsto
      (fun m : ℕ => ‖((2 ^ m).factorial : ℚ)⁻¹ • (lam ^ (2 ^ m))‖)
      Filter.atTop (nhds 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp ht).comp htpow
  have hlim : (2 : ℝ)⁻¹ ≤ 0 := ge_of_tendsto hsub (Filter.Eventually.of_forall h1)
  norm_num at hlim

private lemma norm_partial_sum_eq_one {lam : PadicAlgCl 2} (hlam : ‖lam‖ < (2 : ℝ)⁻¹) :
    ∀ N : ℕ, 1 ≤ N →
      ‖∑ k ∈ Finset.range N, ((k.factorial : ℚ)⁻¹ : ℚ) • (lam ^ k)‖ = 1 := by
  intro N hN
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hprev : ‖∑ k ∈ Finset.range (M + 1), ((k.factorial : ℚ)⁻¹ : ℚ) • (lam ^ k)‖ = 1 :=
      ih (by omega)
    have hterm : ‖((M + 1).factorial : ℚ)⁻¹ • (lam ^ (M + 1))‖ < 1 := by
      have hsmul : ((M + 1).factorial : ℚ)⁻¹ • (lam ^ (M + 1)) =
          (((M + 1).factorial : ℚ)⁻¹ : PadicAlgCl 2) * lam ^ (M + 1) := by
        rw [Rat.smul_def]
        push_cast
        rfl
      rw [hsmul, norm_mul, norm_pow]
      have hq : ‖(((M + 1).factorial : ℚ)⁻¹ : PadicAlgCl 2)‖ =
          (2 : ℝ) ^ (padicValNat 2 (M + 1).factorial : ℤ) := by
        rw [← norm_inv_factorial_two, ← PadicAlgCl.norm_extends 2 (((M + 1).factorial : ℚ)⁻¹ : ℚ_[2])]
        congr 1
        push_cast
        rfl
      rw [hq]
      have hval : padicValNat 2 (M + 1).factorial ≤ M := by
        have hlt := padicValNat_factorial_lt_of_ne_zero (p := 2) (Nat.add_one_ne_zero M)
        omega
      have hle1 : (2 : ℝ) ^ (padicValNat 2 (M + 1).factorial : ℤ) ≤ (2 : ℝ) ^ M := by
        rw [zpow_natCast]
        exact pow_le_pow_right₀ (by norm_num) hval
      have hle2 : ‖lam‖ ^ (M + 1) ≤ (2 : ℝ)⁻¹ ^ (M + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) hlam.le _
      calc (2 : ℝ) ^ (padicValNat 2 (M + 1).factorial : ℤ) * ‖lam‖ ^ (M + 1)
          ≤ (2 : ℝ) ^ M * (2 : ℝ)⁻¹ ^ (M + 1) := by
            gcongr
        _ = (2 : ℝ)⁻¹ := by
            rw [pow_succ, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)),
              one_mul]
        _ < 1 := by norm_num
    have hle_sum : ‖∑ k ∈ Finset.range (M + 1), ((k.factorial : ℚ)⁻¹ : ℚ) • (lam ^ k) +
        ((M + 1).factorial : ℚ)⁻¹ • (lam ^ (M + 1))‖ ≤ 1 := by
      calc ‖∑ k ∈ Finset.range (M + 1), ((k.factorial : ℚ)⁻¹ : ℚ) • (lam ^ k) +
            ((M + 1).factorial : ℚ)⁻¹ • (lam ^ (M + 1))‖
          ≤ max ‖∑ k ∈ Finset.range (M + 1), ((k.factorial : ℚ)⁻¹ : ℚ) • (lam ^ k)‖
              ‖((M + 1).factorial : ℚ)⁻¹ • (lam ^ (M + 1))‖ :=
            PadicAlgCl.isNonarchimedean 2 _ _
        _ = 1 := by rw [hprev, max_eq_left hterm.le]
    have hge_sum : 1 ≤ ‖∑ k ∈ Finset.range (M + 1), ((k.factorial : ℚ)⁻¹ : ℚ) • (lam ^ k) +
        ((M + 1).factorial : ℚ)⁻¹ • (lam ^ (M + 1))‖ := by
      have htri := PadicAlgCl.isNonarchimedean 2
        (∑ k ∈ Finset.range (M + 1), ((k.factorial : ℚ)⁻¹ : ℚ) • (lam ^ k) +
          ((M + 1).factorial : ℚ)⁻¹ • (lam ^ (M + 1)))
        (-(((M + 1).factorial : ℚ)⁻¹ • (lam ^ (M + 1))))
      rw [add_neg_cancel_right, hprev, norm_neg] at htri
      rcases le_max_iff.mp htri with hle | hlt
      · exact hle
      · exfalso; linarith
    exact le_antisymm hle_sum hge_sum

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123720.main) := by
  intro h
  let g2 : (ℚ_[2])ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
  let g : GL (Fin 2) ℚ_[2] :=
    Units.map (algebraMap ℚ_[2] (Matrix (Fin 2) (Fin 2) ℚ_[2])).toMonoidHom g2
  obtain ⟨A, hsum, heq⟩ := h 2 2 (by norm_num) g
  have hg : (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) = (2 : ℚ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) := by
    simp [g, g2, Algebra.algebraMap_eq_smul_one]
  rw [hg] at heq
  let f : Polynomial (PadicAlgCl 2) := A.charpoly.map (algebraMap ℚ_[2] (PadicAlgCl 2))
  have hf_deg : 0 < f.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _), Matrix.charpoly_natDegree_eq_dim]
    simp
  obtain ⟨lam, hlam_root⟩ := IsAlgClosed.exists_root f
    (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hf_deg))
  have hdet : (lam • (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl 2)) -
      A.map (algebraMap ℚ_[2] (PadicAlgCl 2))).det = 0 := by
    have hsc : lam • (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl 2)) = Matrix.scalar (Fin 2) lam := by
      rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [hsc, ← Matrix.eval_charpoly]
    have hcp : (A.map (algebraMap ℚ_[2] (PadicAlgCl 2))).charpoly = f := by
      simp [f, Matrix.charpoly_map]
    rw [hcp]
    exact hlam_root
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hmul : (A.map (algebraMap ℚ_[2] (PadicAlgCl 2))).mulVec v = lam • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq.symm
  have hpow : ∀ k : ℕ, ((A ^ k).map (algebraMap ℚ_[2] (PadicAlgCl 2))).mulVec v = (lam ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.map_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hmul,
        smul_smul, pow_succ]
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, v i ≠ 0 := Function.ne_iff.mp hv_ne
  have hhas : HasSum (fun k : ℕ => (k.factorial : ℚ)⁻¹ • A ^ k) ((2 : ℚ_[2]) • 1) := by
    rw [← heq]
    exact hsum.hasSum
  have htend_mat : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, (k.factorial : ℚ)⁻¹ • A ^ k)
      Filter.atTop (nhds ((2 : ℚ_[2]) • 1)) := hhas.tendsto_sum_nat
  have htend_term_mat : Filter.Tendsto
      (fun k : ℕ => (k.factorial : ℚ)⁻¹ • A ^ k)
      Filter.atTop (nhds 0) := hsum.tendsto_atTop_zero
  have hc_alg : Continuous (algebraMap ℚ_[2] (PadicAlgCl 2)) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [dist_eq_norm]
    rw [← map_sub, PadicAlgCl.norm_extends 2]
    exact hy
  let L : Matrix (Fin 2) (Fin 2) ℚ_[2] → PadicAlgCl 2 :=
    fun M => ((M.map (algebraMap ℚ_[2] (PadicAlgCl 2))).mulVec v) i
  have hL_cont : Continuous L := by
    have hL_eq : L = fun M => ∑ j : Fin 2, algebraMap ℚ_[2] (PadicAlgCl 2) (M i j) * v j := by
      ext M
      simp [L, Matrix.mulVec, dotProduct]
    rw [hL_eq]
    exact continuous_finsetSum _ fun j _ =>
      (hc_alg.comp ((continuous_apply j).comp (continuous_apply i))).mul continuous_const
  have hL_pow : ∀ k : ℕ, L ((k.factorial : ℚ)⁻¹ • A ^ k) =
      ((k.factorial : ℚ)⁻¹ • (lam ^ k)) * v i := by
    intro k
    have h1 : ((k.factorial : ℚ)⁻¹ • A ^ k).map (algebraMap ℚ_[2] (PadicAlgCl 2)) =
        ((k.factorial : ℚ)⁻¹ : ℚ) • ((A ^ k).map (algebraMap ℚ_[2] (PadicAlgCl 2))) := by
      ext r s
      simp [Rat.smul_def]
    simp only [L, h1, Matrix.smul_mulVec, hpow k, Pi.smul_apply, smul_eq_mul]
    rw [Rat.smul_def, Rat.smul_def]
    ring
  have htend_term_mul : Filter.Tendsto
      (fun k : ℕ => ((k.factorial : ℚ)⁻¹ • (lam ^ k)) * v i)
      Filter.atTop (nhds 0) := by
    have h0 : L 0 = 0 := by fin_cases i <;> simp [L]
    have ht := (hL_cont.tendsto 0).comp htend_term_mat
    rw [h0] at ht
    simpa [Function.comp_def, hL_pow] using ht
  have htend_term : Filter.Tendsto
      (fun k : ℕ => (k.factorial : ℚ)⁻¹ • (lam ^ k))
      Filter.atTop (nhds 0) := by
    have ht := (continuous_mul_const (v i)⁻¹).tendsto 0 |>.comp htend_term_mul
    simpa [Function.comp_def, mul_assoc, mul_inv_cancel₀ hi] using ht
  have hlam : ‖lam‖ < (2 : ℝ)⁻¹ := norm_lt_half_of_tendsto_exp_terms htend_term
  have hL_add : ∀ M₁ M₂, L (M₁ + M₂) = L M₁ + L M₂ := by
    intro M₁ M₂
    simp [L, Matrix.mulVec, dotProduct, add_mul]
    ring
  have hL_sum : ∀ N : ℕ, L (∑ k ∈ Finset.range N, (k.factorial : ℚ)⁻¹ • A ^ k) =
      (∑ k ∈ Finset.range N, (k.factorial : ℚ)⁻¹ • (lam ^ k)) * v i := by
    intro N
    induction N with
    | zero => fin_cases i <;> simp [L]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hL_add, ih, hL_pow, add_mul]
  have htend_sum_mul : Filter.Tendsto
      (fun N : ℕ => (∑ k ∈ Finset.range N, (k.factorial : ℚ)⁻¹ • (lam ^ k)) * v i)
      Filter.atTop (nhds ((2 : PadicAlgCl 2) * v i)) := by
    have h2 : L ((2 : ℚ_[2]) • 1) = (2 : PadicAlgCl 2) * v i := by
      fin_cases i <;> simp [L, Matrix.mulVec, dotProduct, map_ofNat]
    have ht := (hL_cont.tendsto ((2 : ℚ_[2]) • 1)).comp htend_mat
    rw [h2] at ht
    simpa [Function.comp_def, hL_sum] using ht
  have htend_sum : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, (k.factorial : ℚ)⁻¹ • (lam ^ k))
      Filter.atTop (nhds (2 : PadicAlgCl 2)) := by
    have ht := (continuous_mul_const (v i)⁻¹).tendsto ((2 : PadicAlgCl 2) * v i) |>.comp htend_sum_mul
    simpa [Function.comp_def, mul_assoc, mul_inv_cancel₀ hi] using ht
  have htend_norm : Filter.Tendsto
      (fun N : ℕ => ‖∑ k ∈ Finset.range N, (k.factorial : ℚ)⁻¹ • (lam ^ k)‖)
      Filter.atTop (nhds ‖(2 : PadicAlgCl 2)‖) :=
    (continuous_norm.tendsto _).comp htend_sum
  have htend_one : Filter.Tendsto
      (fun N : ℕ => ‖∑ k ∈ Finset.range N, (k.factorial : ℚ)⁻¹ • (lam ^ k)‖)
      Filter.atTop (nhds (1 : ℝ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (norm_partial_sum_eq_one hlam N hN).symm
  have hnorm2 : ‖(2 : PadicAlgCl 2)‖ = 1 := tendsto_nhds_unique htend_norm htend_one
  have hnorm2' : ‖(2 : PadicAlgCl 2)‖ = (2 : ℝ)⁻¹ := by
    rw [show (2 : PadicAlgCl 2) = (((2 : ℚ_[2]) : PadicAlgCl 2)) by norm_cast]
    rw [PadicAlgCl.norm_extends 2]
    simpa using (Padic.norm_p (p := 2))
  linarith

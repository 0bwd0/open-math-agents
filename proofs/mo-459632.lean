import OMAStatements.S_mo_459632
import Mathlib

open OMA.S_mo_459632 MvPolynomial

private noncomputable def homogPoly :
    MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial (MvPolynomial (Fin 3) ℚ) :=
  MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X

private lemma homogPoly_monomial (s : Fin 3 →₀ ℕ) (c : ℚ) :
    homogPoly (monomial s c) =
      Polynomial.C (monomial s c) * Polynomial.X ^ (s.sum fun _ e => e) := by
  rw [monomial_eq, map_mul, map_finsuppProd]
  have hC : homogPoly (C c) = Polynomial.C (C c) := by
    change MvPolynomial.aeval _ (algebraMap ℚ (MvPolynomial (Fin 3) ℚ) c) = _
    rw [AlgHom.commutes]
    rfl
  rw [hC]
  have hprod : (s.prod fun i e => homogPoly (X i ^ e)) =
      Polynomial.C (s.prod fun i e => X i ^ e) * Polynomial.X ^ (s.sum fun _ e => e) := by
    simp only [Finsupp.prod, Finsupp.sum, map_pow, homogPoly, aeval_X, mul_pow,
      Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← mul_assoc, ← map_mul]

private lemma coeff_homogPoly (h : MvPolynomial (Fin 3) ℚ) (d : ℕ) :
    (homogPoly h).coeff d =
      ∑ s ∈ h.support.filter (fun s => (s.sum fun _ e => e) = d), monomial s (coeff s h) := by
  conv_lhs => rw [h.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp_rw [homogPoly_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : (s.sum fun _ e => e) = d <;> simp [hs, eq_comm]

private lemma natDegree_homogPoly {h : MvPolynomial (Fin 3) ℚ} (hh : h ≠ 0) :
    (homogPoly h).natDegree = h.totalDegree := by
  have hle : (homogPoly h).natDegree ≤ h.totalDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    rw [coeff_homogPoly]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.mem_filter] at hs
    have hdeg := MvPolynomial.le_totalDegree hs.1
    omega
  have hne : (homogPoly h).coeff h.totalDegree ≠ 0 := by
    rw [coeff_homogPoly]
    have hsupp : h.support.Nonempty := Finsupp.support_nonempty_iff.mpr hh
    obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup h.support hsupp (fun s => s.sum fun _ e => e)
    have hdeg0 : (s₀.sum fun _ e => e) = h.totalDegree := hmax.symm
    intro hzero
    have hc := congrArg (MvPolynomial.coeff s₀) hzero
    rw [map_zero, map_sum] at hc
    rw [Finset.sum_eq_single s₀] at hc
    · simp only [coeff_monomial, ↓reduceIte] at hc
      exact (Finsupp.mem_support_iff.mp hs₀) hc
    · intro s _ hne_s
      simp [coeff_monomial, hne_s]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hs₀, hdeg0⟩) hnot
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

private lemma homogPoly_ne_zero {h : MvPolynomial (Fin 3) ℚ} (hh : h ≠ 0) :
    homogPoly h ≠ 0 := by
  intro h0
  have hsupp : h.support.Nonempty := Finsupp.support_nonempty_iff.mpr hh
  obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup h.support hsupp (fun s => s.sum fun _ e => e)
  have hc0 : (homogPoly h).coeff h.totalDegree = 0 := by rw [h0, Polynomial.coeff_zero]
  rw [coeff_homogPoly] at hc0
  have hc := congrArg (MvPolynomial.coeff s₀) hc0
  rw [map_zero, map_sum, Finset.sum_eq_single s₀] at hc
  · simp only [coeff_monomial, ↓reduceIte] at hc
    exact (Finsupp.mem_support_iff.mp hs₀) hc
  · intro s _ hne_s; simp [coeff_monomial, hne_s]
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hs₀, hmax.symm⟩) hnot

private lemma target_eq : s3 - s21 + s111 = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 := by
  unfold s3 s21 s111
  ring

private lemma target_ne_zero : (X (0 : Fin 3) ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval ![1, 0, 0]) h0
  simp at hev

private lemma target_totalDegree :
    (X (0 : Fin 3) ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).totalDegree = 3 := by
  have hle : (X (0 : Fin 3) ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
      · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hge : 3 ≤ (X (0 : Fin 3) ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).totalDegree := by
    have hmem : Finsupp.single (0 : Fin 3) 3 ∈
        (X (0 : Fin 3) ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).support := by
      rw [Finsupp.mem_support_iff, map_add, map_add, X_pow_eq_monomial, X_pow_eq_monomial,
        X_pow_eq_monomial, coeff_monomial, coeff_monomial, coeff_monomial]
      have h10 : Finsupp.single (1 : Fin 3) 3 ≠ Finsupp.single 0 3 := by
        intro h; have := DFunLike.congr_fun h 0; simp at this
      have h20 : Finsupp.single (2 : Fin 3) 3 ≠ Finsupp.single 0 3 := by
        intro h; have := DFunLike.congr_fun h 0; simp at this
      simp [h10, h20]
    have hle' := MvPolynomial.le_totalDegree hmem
    simpa using hle'
  exact le_antisymm hle hge

private lemma no_deg_one_symm_factor {f g : MvPolynomial (Fin 3) ℚ}
    (hf_sym : f.IsSymmetric) (hf_deg : f.totalDegree = 1)
    (hfg : f * g = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3) : False := by
  let c0 : ℚ := coeff 0 f
  let c1 : ℚ := coeff (Finsupp.single 0 1) f
  have hsym_coeff : ∀ i : Fin 3, coeff (Finsupp.single i 1) f = c1 := by
    intro i
    have hren := hf_sym (Equiv.swap 0 i)
    have hc := congrArg (coeff (Finsupp.single i 1)) hren
    rw [MvPolynomial.coeff_rename_eq] at hc
    · simpa [c1] using hc.symm
    · exact (Equiv.swap (0 : Fin 3) i).injective
  have hf_eq : f = C c0 + C c1 * (X 0 + X 1 + X 2) := by
    ext s
    rw [map_add, coeff_C, mul_add, mul_add, map_add, map_add,
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X', coeff_X', coeff_X']
    have hdeg_s : s.sum (fun _ e => e) ≤ 1 ∨ 1 < s.sum (fun _ e => e) := le_or_gt _ _
    rcases hdeg_s with hle | hgt
    · have hsum : s 0 + s 1 + s 2 ≤ 1 := by
        have : (s.sum fun _ e => e) = ∑ i : Fin 3, s i := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        rw [Fin.sum_univ_three] at this
        omega
      have hcases : s = 0 ∨ s = Finsupp.single 0 1 ∨ s = Finsupp.single 1 1 ∨
          s = Finsupp.single 2 1 := by
        have h0 : s 0 = 0 ∨ s 0 = 1 := by omega
        have h1 : s 1 = 0 ∨ s 1 = 1 := by omega
        have h2 : s 2 = 0 ∨ s 2 = 1 := by omega
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · left; ext i; fin_cases i <;> simp [h0, h1, h2]
        · right; right; right; ext i; fin_cases i <;> simp [h0, h1, h2]
        · right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
        · omega
        · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
        · omega
        · omega
        · omega
      rcases hcases with rfl | rfl | rfl | rfl
      · have h00 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 := by
          intro h; have := DFunLike.congr_fun h 0; simp at this
        have h01 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := by
          intro h; have := DFunLike.congr_fun h 1; simp at this
        have h02 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := by
          intro h; have := DFunLike.congr_fun h 2; simp at this
        simp [c0, h00.symm, h01.symm, h02.symm]
      · have hne0 : Finsupp.single (0 : Fin 3) 1 ≠ 0 := by
          intro h; have := DFunLike.congr_fun h 0; simp at this
        have hne1 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 0 1 := by
          intro h; have := DFunLike.congr_fun h 0; simp at this
        have hne2 : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single 0 1 := by
          intro h; have := DFunLike.congr_fun h 0; simp at this
        simp [c1, hne0.symm, hne1, hne2]
      · have hne0 : Finsupp.single (1 : Fin 3) 1 ≠ 0 := by
          intro h; have := DFunLike.congr_fun h 1; simp at this
        have hne1 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 1 1 := by
          intro h; have := DFunLike.congr_fun h 0; simp at this
        have hne2 : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single 1 1 := by
          intro h; have := DFunLike.congr_fun h 2; simp at this
        have := hsym_coeff 1
        simp [hne0.symm, hne1, hne2, this]
      · have hne0 : Finsupp.single (2 : Fin 3) 1 ≠ 0 := by
          intro h; have := DFunLike.congr_fun h 2; simp at this
        have hne1 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 2 1 := by
          intro h; have := DFunLike.congr_fun h 0; simp at this
        have hne2 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 2 1 := by
          intro h; have := DFunLike.congr_fun h 1; simp at this
        have := hsym_coeff 2
        simp [hne0.symm, hne1, hne2, this]
    · have hf_s : coeff s f = 0 := by
        by_contra hne
        have hle' := MvPolynomial.le_totalDegree (Finsupp.mem_support_iff.mpr hne)
        omega
      have hne0 : (0 : Fin 3 →₀ ℕ) ≠ s := by
        rintro rfl; simp at hgt
      have hne1 : Finsupp.single (0 : Fin 3) 1 ≠ s := by
        rintro rfl; simp at hgt
      have hne2 : Finsupp.single (1 : Fin 3) 1 ≠ s := by
        rintro rfl; simp at hgt
      have hne3 : Finsupp.single (2 : Fin 3) 1 ≠ s := by
        rintro rfl; simp at hgt
      simp [hf_s, hne0, hne1, hne2, hne3]
  have hc1_ne : c1 ≠ 0 := by
    intro hc1
    rw [hc1, map_zero, zero_mul, add_zero] at hf_eq
    rw [hf_eq, MvPolynomial.totalDegree_C] at hf_deg
    omega
  rcases eq_or_ne c0 0 with hc0 | hc0
  · have hev := congrArg (MvPolynomial.eval ![1, 1, -2]) hfg
    rw [hf_eq, hc0] at hev
    simp only [map_mul, map_add, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons] at hev
    norm_num at hev
  · have hev := congrArg (MvPolynomial.eval ![-c0 / c1, 0, 0]) hfg
    rw [hf_eq] at hev
    simp only [map_mul, map_add, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons] at hev
    have hlhs : c0 + c1 * (-c0 / c1 + 0 + 0) = 0 := by field_simp [hc1_ne]; ring
    rw [hlhs, zero_mul] at hev
    have hnz : (-c0 / c1) ^ 3 ≠ 0 := pow_ne_zero 3 (div_ne_zero (neg_ne_zero.mpr hc0) hc1_ne)
    norm_num at hev
    exact hnz hev.symm

theorem OMA.solution : type_of% @OMA.S_mo_459632.main := by
  intro f g hf_sym hg_sym hfg
  rw [target_eq] at hfg
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hfg; exact target_ne_zero hfg.symm
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfg; exact target_ne_zero hfg.symm
  have hdeg_add : f.totalDegree + g.totalDegree = 3 := by
    rw [← natDegree_homogPoly hf_ne, ← natDegree_homogPoly hg_ne,
      ← Polynomial.natDegree_mul (homogPoly_ne_zero hf_ne) (homogPoly_ne_zero hg_ne),
      ← map_mul, hfg, natDegree_homogPoly target_ne_zero, target_totalDegree]
  by_contra hneither
  push Not at hneither
  have hcases : f.totalDegree = 1 ∨ g.totalDegree = 1 := by omega
  rcases hcases with hf1 | hg1
  · exact no_deg_one_symm_factor hf_sym hf1 hfg
  · exact no_deg_one_symm_factor hg_sym hg1 (by rwa [mul_comm])

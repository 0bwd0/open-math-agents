import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1
-- Credit: @Oceanswave

/-!
An irreducible polynomial `f : MvPolynomial (Fin 2) ℝ` with `f.totalDegree ≤ 1` is nonconstant
affine linear: `f = C c + C a * X 0 + C b * X 1` with `(a, b) ≠ (0, 0)`. Through any zero `p` of
`f`, the line spanned by `p` and `p + (-b, a)` lies in the zero locus of `f`.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1.H2 := by
  classical
  intro f hfirr hfdeg p hp
  let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let c : ℝ := MvPolynomial.coeff 0 f
  let a : ℝ := MvPolynomial.coeff e0 f
  let b : ℝ := MvPolynomial.coeff e1 f
  have hsub : f.support ⊆ ({0, e0, e1} : Finset (Fin 2 →₀ ℕ)) := by
    intro d hd
    have hsum : d 0 + d 1 ≤ 1 := by
      have h1 : (d.sum fun _ e => e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hd
      have h2 : (d.sum fun _ e => e) = d 0 + d 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hd0 : d 0 = 0
    · by_cases hd1 : d 1 = 0
      · left
        rw [Finsupp.ext_iff, Fin.forall_fin_two]
        simp only [Finsupp.zero_apply]
        exact ⟨hd0, hd1⟩
      · right
        right
        rw [Finsupp.ext_iff, Fin.forall_fin_two]
        refine ⟨?_, ?_⟩
        · rw [hd0]
          simp [e1]
        · have h1eq : d 1 = 1 := by omega
          rw [h1eq]
          simp [e1]
    · right
      left
      rw [Finsupp.ext_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · have h0eq : d 0 = 1 := by omega
        rw [h0eq]
        simp [e0]
      · have h1eq : d 1 = 0 := by omega
        rw [h1eq]
        simp [e0]
  have hfeq : f = MvPolynomial.C c + MvPolynomial.C a * MvPolynomial.X 0 +
      MvPolynomial.C b * MvPolynomial.X 1 := by
    have hne01 : (0 : Fin 2 →₀ ℕ) ≠ e0 := by
      intro h
      have h0 := Finsupp.ext_iff.mp h 0
      simp [e0] at h0
    have hne02 : (0 : Fin 2 →₀ ℕ) ≠ e1 := by
      intro h
      have h1 := Finsupp.ext_iff.mp h 1
      simp [e1] at h1
    have hne12 : e0 ≠ e1 := by
      intro h
      have h0 := Finsupp.ext_iff.mp h 0
      simp [e0, e1] at h0
    have hmem1 : (0 : Fin 2 →₀ ℕ) ∉ ({e0, e1} : Finset (Fin 2 →₀ ℕ)) := by
      simp [hne01, hne02]
    have hmem2 : e0 ∉ ({e1} : Finset (Fin 2 →₀ ℕ)) := by
      simp [hne12]
    calc
      f = ∑ d ∈ f.support, MvPolynomial.monomial d (MvPolynomial.coeff d f) := f.as_sum
      _ = ∑ d ∈ ({0, e0, e1} : Finset (Fin 2 →₀ ℕ)),
            MvPolynomial.monomial d (MvPolynomial.coeff d f) := by
          refine Finset.sum_subset hsub fun d _ hdn => ?_
          rw [MvPolynomial.notMem_support_iff.mp hdn, MvPolynomial.monomial_zero]
      _ = MvPolynomial.monomial 0 c + MvPolynomial.monomial e0 a + MvPolynomial.monomial e1 b := by
          rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton, ← add_assoc]
      _ = MvPolynomial.C c + MvPolynomial.C a * MvPolynomial.X 0 +
            MvPolynomial.C b * MvPolynomial.X 1 := by
          dsimp only [e0, e1]
          rw [← MvPolynomial.C_apply, ← MvPolynomial.C_mul_X_pow_eq_monomial,
            ← MvPolynomial.C_mul_X_pow_eq_monomial, pow_one, pow_one]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    have ha : a = 0 := by
      by_contra ha0
      exact h (Or.inl ha0)
    have hb : b = 0 := by
      by_contra hb0
      exact h (Or.inr hb0)
    have hfc : f = MvPolynomial.C c := by
      rw [hfeq, ha, hb]
      simp
    have hc0 : c ≠ 0 := by
      intro hc
      apply hfirr.ne_zero
      rw [hfc, hc, map_zero]
    have hunit : IsUnit f := by
      rw [hfc]
      exact IsUnit.map MvPolynomial.C (IsUnit.mk0 c hc0)
    exact hfirr.not_isUnit hunit
  have heval : ∀ q : EuclideanSpace ℝ (Fin 2),
      MvPolynomial.eval (fun i => q i) f = c + a * q 0 + b * q 1 := by
    intro q
    rw [hfeq]
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -b else a)
  have hv0 : v 0 = -b := by
    change (if (0 : Fin 2) = 0 then -b else a) = -b
    exact if_pos rfl
  have hv1 : v 1 = a := by
    change (if (1 : Fin 2) = 0 then -b else a) = a
    exact if_neg (by decide : (1 : Fin 2) ≠ 0)
  refine ⟨p, p + v, ?_, left_mem_affineSpan_pair ℝ p (p + v), ?_⟩
  · intro hEq
    rcases hab with ha | hb
    · apply ha
      have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hEq
      rw [PiLp.add_apply, hv1] at h1
      linarith
    · apply hb
      have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hEq
      rw [PiLp.add_apply, hv0] at h0
      linarith
  · intro q hq
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
    have hq0 : (AffineMap.lineMap p (p + v) r) 0 = p 0 + r * (-b) := by
      rw [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        PiLp.add_apply, smul_eq_mul, hv0]
      ring
    have hq1 : (AffineMap.lineMap p (p + v) r) 1 = p 1 + r * a := by
      rw [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        PiLp.add_apply, smul_eq_mul, hv1]
      ring
    rw [heval, hq0, hq1]
    rw [heval] at hp
    linear_combination hp

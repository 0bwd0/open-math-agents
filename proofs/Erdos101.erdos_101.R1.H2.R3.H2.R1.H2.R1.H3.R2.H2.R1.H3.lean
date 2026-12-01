import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1
-- Credit: @Oceanswave

/-!
Restricting `f : MvPolynomial (Fin 2) ℝ` along the affine parametrization
`t ↦ AffineMap.lineMap x y t` yields a univariate polynomial `g : Polynomial ℝ` with
`g.natDegree ≤ f.totalDegree ≤ 3`. Four distinct zeros of `f` on `line[ℝ, x, y]` give four
distinct roots of `g`, forcing `g = 0` and hence `f` vanishes identically on `line[ℝ, x, y]`.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1.H3 := by
  classical
  intro f hfdeg x y _ p₁ p₂ p₃ p₄ hp₁ hp₂ hp₃ hp₄ h12 h13 h14 h23 h24 h34 hz₁ hz₂ hz₃ hz₄ q hq
  let φ : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (x i) + Polynomial.C (y i - x i) * Polynomial.X
  let g : Polynomial ℝ := MvPolynomial.aeval φ f
  have hcoord : ∀ (t : ℝ) (i : Fin 2), (φ i).eval t = (AffineMap.lineMap x y t) i := by
    intro t i
    dsimp only [φ]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X, AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    ring
  have heval_aux : ∀ (p : MvPolynomial (Fin 2) ℝ) (t : ℝ),
      (MvPolynomial.aeval φ p).eval t =
        MvPolynomial.eval (fun i => (AffineMap.lineMap x y t) i) p := by
    intro p t
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, ← Polynomial.C_eq_algebraMap, Polynomial.eval_C, MvPolynomial.eval_C]
    | add p' q' ihp ihq =>
      rw [map_add, map_add, Polynomial.eval_add, ihp, ihq]
    | mul_X p' i ih =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_mul,
        hcoord, ih]
  have heval : ∀ t : ℝ, g.eval t = MvPolynomial.eval (fun i => (AffineMap.lineMap x y t) i) f :=
    heval_aux f
  have hφdeg : ∀ i : Fin 2, (φ i).natDegree ≤ 1 := by
    intro i
    dsimp only [φ]
    have h2 : (Polynomial.C (y i - x i) * Polynomial.X).natDegree ≤ 1 := by
      calc
        (Polynomial.C (y i - x i) * Polynomial.X).natDegree
            ≤ (Polynomial.C (y i - x i)).natDegree + (Polynomial.X : Polynomial ℝ).natDegree :=
              Polynomial.natDegree_mul_le
        _ = 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
        _ = 1 := by omega
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; omega) h2)
  have hgdeg : g.natDegree ≤ 3 := by
    dsimp only [g]
    rw [f.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, ← Polynomial.C_eq_algebraMap]
    have hprod :
        MvPolynomial.aeval φ
          (d.prod fun i e => (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) ^ e) =
          ∏ i : Fin 2, φ i ^ d i := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, MvPolynomial.aeval_X]
    rw [hprod]
    calc
      (Polynomial.C (MvPolynomial.coeff d f) * ∏ i : Fin 2, φ i ^ d i).natDegree
          ≤ (Polynomial.C (MvPolynomial.coeff d f)).natDegree +
              (∏ i : Fin 2, φ i ^ d i).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + ∑ i : Fin 2, (φ i ^ d i).natDegree := by
          rw [Polynomial.natDegree_C]
          exact Nat.add_le_add_left (Polynomial.natDegree_prod_le _ _) 0
      _ ≤ ∑ i : Fin 2, d i := by
          rw [zero_add]
          refine Finset.sum_le_sum fun i _ => ?_
          calc
            (φ i ^ d i).natDegree ≤ d i * (φ i).natDegree := Polynomial.natDegree_pow_le
            _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hφdeg i)
            _ = d i := mul_one (d i)
      _ = d.sum fun _ e => e := (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
      _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hd
      _ ≤ 3 := hfdeg
  obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp₁
  obtain ⟨t₂, ht₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp₂
  obtain ⟨t₃, ht₃⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp₃
  obtain ⟨t₄, ht₄⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp₄
  have ht12 : t₁ ≠ t₂ := fun h => h12 (by rw [← ht₁, ← ht₂, h])
  have ht13 : t₁ ≠ t₃ := fun h => h13 (by rw [← ht₁, ← ht₃, h])
  have ht14 : t₁ ≠ t₄ := fun h => h14 (by rw [← ht₁, ← ht₄, h])
  have ht23 : t₂ ≠ t₃ := fun h => h23 (by rw [← ht₂, ← ht₃, h])
  have ht24 : t₂ ≠ t₄ := fun h => h24 (by rw [← ht₂, ← ht₄, h])
  have ht34 : t₃ ≠ t₄ := fun h => h34 (by rw [← ht₃, ← ht₄, h])
  have hr₁ : g.eval t₁ = 0 := by rw [heval, ht₁]; exact hz₁
  have hr₂ : g.eval t₂ = 0 := by rw [heval, ht₂]; exact hz₂
  have hr₃ : g.eval t₃ = 0 := by rw [heval, ht₃]; exact hz₃
  have hr₄ : g.eval t₄ = 0 := by rw [heval, ht₄]; exact hz₄
  have hg0 : g = 0 := by
    by_contra hgnz
    let S : Finset ℝ := {t₁, t₂, t₃, t₄}
    have hScard : S.card = 4 := by
      have hm1 : t₁ ∉ ({t₂, t₃, t₄} : Finset ℝ) := by simp [ht12, ht13, ht14]
      have hm2 : t₂ ∉ ({t₃, t₄} : Finset ℝ) := by simp [ht23, ht24]
      have hm3 : t₃ ∉ ({t₄} : Finset ℝ) := by simp [ht34]
      dsimp only [S]
      rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
        Finset.card_insert_of_notMem hm3, Finset.card_singleton]
    have hSsub : S ⊆ g.roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hgnz, Polynomial.IsRoot.def]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hr₁
      · exact hr₂
      · exact hr₃
      · exact hr₄
    have h4le3 : 4 ≤ 3 := by
      calc
        4 = S.card := hScard.symm
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hSsub
        _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le g.roots
        _ ≤ g.natDegree := Polynomial.card_roots' g
        _ ≤ 3 := hgdeg
    omega
  obtain ⟨tq, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  rw [← heval tq, hg0, Polynomial.eval_zero]

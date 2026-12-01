import OMAStatements.S_mo_257043

namespace OMA.Proof_mo_257043

open OMA.S_mo_257043

private lemma mulVec_eq_sum_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (xs w : Fin n → ℝ) (hw : ∀ i : Fin n, i ∉ supp xs → w i = 0) :
    A.mulVec w = ∑ i : supp xs, w i.1 • cols A xs i := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i => i ∈ supp xs)]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ supp xs), A r i * w i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hw i hi, mul_zero]
  rw [hzero, add_zero]
  have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ supp xs) = supp xs := by
    ext i; simp
  rw [hfilt, ← Finset.sum_coe_sort (supp xs)]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem main_proved :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (xs : Fin n → ℝ),
    m < n → (∀ r i, 0 ≤ A r i) → (∀ r, 0 ≤ y r) → (∀ i, 0 ≤ xs i) → A.mulVec xs = y →
    (¬ LinearIndependent ℝ (cols A xs) →
      ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ A.mulVec x = y ∧ x ≠ xs) ∧
    (LinearIndependent ℝ (cols A xs) →
      ((∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → A.mulVec x = y → x = xs) ↔
        (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → A.mulVec x = y → dvec xs ⬝ᵥ x ≤ dvec xs ⬝ᵥ xs))) := by
  intro m n A y xs _ _ _ hxs_nonneg hAxs
  constructor
  · intro hnot
    rw [Fintype.linearIndependent_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨g, hg_sum, i₀, hi₀⟩
    let w : Fin n → ℝ := fun i => if h : i ∈ supp xs then g ⟨i, h⟩ else 0
    have hw_supp : ∀ i : Fin n, i ∉ supp xs → w i = 0 := fun i hi => by
      dsimp [w]; rw [dif_neg hi]
    have hAw : A.mulVec w = 0 := by
      rw [mulVec_eq_sum_cols A xs w hw_supp]
      have hg_eq : (∑ i : supp xs, w i.1 • cols A xs i) = ∑ i : supp xs, g i • cols A xs i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [w, i.2]
      rw [hg_eq, hg_sum]
    have hw_ne : w i₀.1 ≠ 0 := by
      simp [w, i₀.2, hi₀]
    let S : ℝ := 1 + ∑ i ∈ supp xs, |w i| / xs i
    have hS_pos : 0 < S := by
      have hsum_nonneg : 0 ≤ ∑ i ∈ supp xs, |w i| / xs i :=
        Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hxs_nonneg i)
      linarith
    let ε : ℝ := 1 / S
    have hε_pos : 0 < ε := div_pos one_pos hS_pos
    have hε_bound : ∀ i ∈ supp xs, ε * |w i| ≤ xs i := by
      intro i hi
      have hxs_pos : 0 < xs i := by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact lt_of_le_of_ne (hxs_nonneg i) (Ne.symm hi)
      have hterm_le : |w i| / xs i ≤ S := by
        have hmem : |w i| / xs i ≤ ∑ j ∈ supp xs, |w j| / xs j :=
          Finset.single_le_sum (fun j _ => div_nonneg (abs_nonneg _) (hxs_nonneg j)) hi
        linarith
      have h1 : |w i| / xs i ≤ 1 / ε := by
        simpa [ε] using hterm_le
      have h2 : |w i| / xs i * ε ≤ 1 := by
        calc
          |w i| / xs i * ε ≤ (1 / ε) * ε := mul_le_mul_of_nonneg_right h1 hε_pos.le
          _ = 1 := by field_simp [hε_pos.ne']
      calc
        ε * |w i| = (|w i| / xs i * ε) * xs i := by field_simp [hxs_pos.ne']
        _ ≤ 1 * xs i := mul_le_mul_of_nonneg_right h2 (hxs_nonneg i)
        _ = xs i := one_mul _
    refine ⟨xs + ε • w, ?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ supp xs
      · have hle := hε_bound i hi
        have hneg : -(ε * |w i|) ≤ ε * w i := by
          have h1 : -|w i| ≤ w i := neg_abs_le (w i)
          have h2 := mul_le_mul_of_nonneg_left h1 hε_pos.le
          linarith
        linarith
      · rw [hw_supp i hi, mul_zero, add_zero]
        exact hxs_nonneg i
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAw, smul_zero, add_zero, hAxs]
    · intro heq
      have hdiff : (xs + ε • w) i₀.1 = xs i₀.1 := congrFun heq i₀.1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdiff
      have h0 : ε * w i₀.1 = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hε0 | hw0
      · exact hε_pos.ne' hε0
      · exact hw_ne hw0
  · intro hli
    constructor
    · intro huniq x hx hAx
      rw [huniq x hx hAx]
    · intro hopt x hx hAx
      have hdxs : dvec xs ⬝ᵥ xs = 0 := by
        dsimp [dotProduct, dvec]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with h
        · rw [h, mul_zero]
        · rw [zero_mul]
      have hdx_nonneg : ∀ i : Fin n, 0 ≤ dvec xs i * x i := fun i => by
        dsimp [dvec]
        split_ifs
        · simpa using hx i
        · simp
      have hdx_le : dvec xs ⬝ᵥ x ≤ 0 := by
        simpa [hdxs] using hopt x hx hAx
      have hdx_zero : ∀ i : Fin n, dvec xs i * x i = 0 := fun i => by
        have hle := Finset.single_le_sum (fun j _ => hdx_nonneg j) (Finset.mem_univ i)
        dsimp [dotProduct] at hdx_le
        linarith [hdx_nonneg i]
      have hw_supp : ∀ i : Fin n, i ∉ supp xs → (x - xs) i = 0 := by
        intro i hi
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        have hdi : dvec xs i = 1 := by dsimp [dvec]; rw [if_pos hi]
        have hxi := hdx_zero i
        rw [hdi, one_mul] at hxi
        simp [hi, hxi]
      have hAw : A.mulVec (x - xs) = 0 := by
        rw [Matrix.mulVec_sub, hAx, hAxs, sub_self]
      rw [mulVec_eq_sum_cols A xs (x - xs) hw_supp] at hAw
      rw [Fintype.linearIndependent_iff] at hli
      have hzero_supp := hli (fun i : supp xs => (x - xs) i.1) hAw
      ext i
      by_cases hi : i ∈ supp xs
      · have h0 := hzero_supp ⟨i, hi⟩
        simp only [Pi.sub_apply] at h0
        linarith
      · have h0 := hw_supp i hi
        simp only [Pi.sub_apply] at h0
        linarith

end OMA.Proof_mo_257043

theorem OMA.solution : type_of% @OMA.S_mo_257043.main :=
  OMA.Proof_mo_257043.main_proved

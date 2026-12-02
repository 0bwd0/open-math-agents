import OMAStatements.S_mo_92732
import Mathlib

namespace OMA.P92732

open Matrix

theorem quad_ident {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r s : ℝ) (hs : s = 1 ∨ s = -1)
    (hsym : A.IsSymm) (hrow : ∀ i, ∑ j, A i j = r) (v : Fin n → ℝ) :
    ∑ p : Fin n × Fin n, A p.1 p.2 * (v p.1 + s * v p.2) ^ 2
      = 2 * r * ∑ i, v i ^ 2 + 2 * s * ∑ i, v i * (A *ᵥ v) i := by
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> subst h <;> norm_num
  have hcol : ∀ j, ∑ i, A i j = r := by
    intro j
    rw [← hrow j]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrFun (congrFun hsym j) i
    simpa [Matrix.transpose_apply] using this
  rw [Fintype.sum_prod_type]
  simp only []
  have e : ∀ i j, A i j * (v i + s * v j) ^ 2
      = A i j * v i ^ 2 + A i j * v j ^ 2 + 2 * s * (v i * (A i j * v j)) := by
    intro i j; linear_combination (A i j * v j ^ 2) * hs2
  simp only [e, Finset.sum_add_distrib]
  have t1 : ∑ i, ∑ j, A i j * v i ^ 2 = r * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrow]
  have t2 : ∑ i, ∑ j, A i j * v j ^ 2 = r * ∑ i, v i ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hcol]
  have t3 : ∑ i, ∑ j, 2 * s * (v i * (A i j * v j)) = 2 * s * ∑ i, v i * (A *ᵥ v) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [t1, t2, t3]; ring

end OMA.P92732

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_92732.main := by
  intro n a b c A α M β r hab hca hcb hsym hα hβ hr hM hexc hne hrow
  have hexab : OMA.S_mo_92732.exceptional a b a b := Or.inl ⟨rfl, rfl⟩
  have hexba : OMA.S_mo_92732.exceptional a b b a := Or.inr ⟨rfl, rfl⟩
  have nex : ∀ i j, (i = c ∨ j = c) → ¬ OMA.S_mo_92732.exceptional a b i j := by
    intro i j h hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with h | h <;> subst h1 h2 <;>
      simp_all
  have nexd : ∀ i, ¬ OMA.S_mo_92732.exceptional a b i i := by
    intro i hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)
  have hαM : α ≤ M := le_trans (hne a a (nexd a)).1 (hne a a (nexd a)).2
  have h2β : 2 * β < α := by nlinarith
  refine ⟨fun _ => 1, fun _ => one_pos, ?_, ?_⟩
  · ext i
    simp [Matrix.mulVec, dotProduct, hrow]
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  have hAv : A *ᵥ v = μ • v := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  have hq : ∑ i, v i * (A *ᵥ v) i = μ * ∑ i, v i ^ 2 := by
    rw [hAv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.smul_apply]; ring
  have hpos : 0 < ∑ i, v i ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv0
    calc (0:ℝ) < v k ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))
      _ ≤ ∑ i, v i ^ 2 :=
        Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  -- lower bound for the minus form
  have Lminus : 0 ≤ ∑ p : Fin n × Fin n, A p.1 p.2 * (v p.1 + (-1) * v p.2) ^ 2 := by
    have hsub : ({(a, c), (c, a), (c, b), (b, c), (a, b), (b, a)} : Finset (Fin n × Fin n))
        ⊆ Finset.univ := Finset.subset_univ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · have hca' := hca.symm
      have hcb' := hcb.symm
      have hba := hab.symm
      rw [Finset.sum_insert (by simp [hca', hca, hcb, hab]),
        Finset.sum_insert (by simp [hca', hca, hcb, hab]),
        Finset.sum_insert (by simp [hca, hcb', hcb, hba]),
        Finset.sum_insert (by simp [hca, hcb, hba]),
        Finset.sum_insert (by simp [hab, hba]),
        Finset.sum_singleton]
      simp only
      rw [hexc a b hexab, hexc b a hexba]
      have e1 := mul_le_mul_of_nonneg_right (hne a c (nex a c (Or.inr rfl))).1
        (sq_nonneg (v a + -1 * v c))
      have e2 := mul_le_mul_of_nonneg_right (hne c a (nex c a (Or.inl rfl))).1
        (sq_nonneg (v c + -1 * v a))
      have e3 := mul_le_mul_of_nonneg_right (hne c b (nex c b (Or.inl rfl))).1
        (sq_nonneg (v c + -1 * v b))
      have e4 := mul_le_mul_of_nonneg_right (hne b c (nex b c (Or.inr rfl))).1
        (sq_nonneg (v b + -1 * v c))
      have k : (v a - v b) ^ 2 ≤ 2 * ((v a - v c) ^ 2 + (v c - v b) ^ 2) := by
        nlinarith [sq_nonneg (v a - 2 * v c + v b)]
      nlinarith [sq_nonneg (v a - v b)]
    · rintro ⟨i, j⟩ _ hnot
      have hn : ¬ OMA.S_mo_92732.exceptional a b i j := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp at hnot
      exact mul_nonneg (le_trans hα.le (hne i j hn).1) (sq_nonneg _)
  have Lplus : 0 ≤ ∑ p : Fin n × Fin n, A p.1 p.2 * (v p.1 + 1 * v p.2) ^ 2 := by
    have hsub : ({(a, a), (b, b), (a, b), (b, a)} : Finset (Fin n × Fin n))
        ⊆ Finset.univ := Finset.subset_univ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · have hba := hab.symm
      rw [Finset.sum_insert (by simp [hab]),
        Finset.sum_insert (by simp [hba]),
        Finset.sum_insert (by simp [hab, hba]),
        Finset.sum_singleton]
      simp only
      rw [hexc a b hexab, hexc b a hexba]
      have e1 := mul_le_mul_of_nonneg_right (hne a a (nexd a)).1 (sq_nonneg (v a + 1 * v a))
      have e2 := mul_le_mul_of_nonneg_right (hne b b (nexd b)).1 (sq_nonneg (v b + 1 * v b))
      nlinarith [sq_nonneg (v a - v b), sq_nonneg (v a + v b)]
    · rintro ⟨i, j⟩ _ hnot
      have hn : ¬ OMA.S_mo_92732.exceptional a b i j := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp at hnot
      exact mul_nonneg (le_trans hα.le (hne i j hn).1) (sq_nonneg _)
  rw [OMA.P92732.quad_ident A r (-1) (Or.inr rfl) hsym hrow v, hq] at Lminus
  rw [OMA.P92732.quad_ident A r 1 (Or.inl rfl) hsym hrow v, hq] at Lplus
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith


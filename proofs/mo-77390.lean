import OMAStatements.S_mo_77390
import Mathlib
open OMA.S_mo_77390 Matrix
namespace PivotProof
private lemma advW {n} (M : Matrix (Fin n) (Fin n) ℝ) (q z d : Vec n) (t : ℝ) (i : Fin n) :
    (M.mulVec (advance z d t) + q) i = (M.mulVec z + q) i + t * (M.mulVec d) i := by
  change (M.mulVec (z + t • d) + q) i = _
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private def Inv {n} (M : Matrix (Fin n) (Fin n) ℝ) (q : Vec n) (a : Set (Fin n)) (k : Option (Fin n)) (z : Vec n) :=
  (∀ i, 0 ≤ z i) ∧ (∀ i ∈ a, (M.mulVec z + q) i = 0) ∧
    (∀ i, i ∉ a → some i ≠ k → z i = 0) ∧ (∀ r, k = some r → r ∉ a ∧ (M.mulVec z + q) r ≤ 0)

private lemma move {n} {M : Matrix (Fin n) (Fin n) ℝ} {q z d : Vec n} {a : Set (Fin n)} {r s : Fin n} {t : ℝ}
    (h : Inv M q a (some r) z) (hd : Direction M a r d) (hb : Block M q z d a r s t) :
    (∀ i, 0 ≤ advance z d t i) ∧ (∀ i ∈ a, (M.mulVec (advance z d t) + q) i = 0) ∧
    (∀ i, i ∉ a → i ≠ r → advance z d t i = 0) ∧ (M.mulVec (advance z d t) + q) r ≤ 0 := by
  obtain ⟨hn, hw, hz, hk⟩ := h
  obtain ⟨hr, hwr⟩ := hk r rfl
  obtain ⟨hdr, hd0, hdw⟩ := hd
  obtain ⟨hs, hmin, _⟩ := hb
  have ht : 0 ≤ t := by
    rcases hs with ⟨_, hp, rfl⟩ | ⟨_, hp, rfl⟩
    · exact div_nonneg (neg_nonneg.mpr hwr) hp.le
    · rw [div_eq_mul_inv]; exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hn _)) (inv_nonpos.mpr hp.le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : d i < 0
    · have ha : i ∈ a := by
        by_contra H
        by_cases e : i = r
        · subst i; linarith
        · rw [hd0 i H e] at hi; linarith
      have H := hmin i _ (Or.inr ⟨ha, hi, rfl⟩)
      have := (le_div_iff_of_neg hi).mp H
      unfold advance; linarith
    · exact add_nonneg (hn _) (mul_nonneg ht (le_of_not_gt hi))
  · intro i hi; rw [advW, hw i hi, hdw i hi]; ring
  · intro i hi e; rw [advance, hz i hi (by simpa using e), hd0 i hi e]; ring
  · rw [advW]; by_cases hp : 0 < M.mulVec d r
    · have H := hmin r _ (Or.inl ⟨rfl, hp, rfl⟩)
      have := (le_div_iff₀ hp).mp H; linarith
    · exact add_nonpos hwr (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hp))

private lemma invariant {n} {M : Matrix (Fin n) (Fin n) ℝ} {q z : Vec n} {a k} (h : Run M q a k z) : Inv M q a k z := by
  induction h with
  | init => simp [Inv]
  | select h hr hneg hmin ih =>
    exact ⟨ih.1, ih.2.1, fun i hi _ => ih.2.2.1 i hi (by simp), by simpa using And.intro hr hneg.le⟩
  | @finish a r z d t h hd hb ih =>
    obtain ⟨hn, hw, hz, _⟩ := move ih hd hb
    obtain ⟨hr, _⟩ := ih.2.2.2 r rfl
    refine ⟨hn, ?_, ?_, by simp⟩
    · intro i hi; rcases hi with e | hi
      · subst i; rcases hb.1 with ⟨_, hp, he⟩ | ⟨ha, _⟩
        · rw [advW, he, div_mul_cancel₀ _ hp.ne']; ring
        · contradiction
      · exact hw i hi
    · intro i hi _; simp only [Set.mem_insert_iff, not_or] at hi
      exact hz i hi.2 hi.1
  | @release a r s z d t h hd e hb ih =>
    obtain ⟨hn, hw, hz, hwr⟩ := move ih hd hb
    refine ⟨hn, fun i hi => hw i hi.1, ?_, ?_⟩
    · intro i hi hir; by_cases eqs : i = s
      · subst i; rcases hb.1 with ⟨eqr, _⟩ | ⟨_, hp, he⟩
        · contradiction
        · rw [advance, he, div_mul_cancel₀ _ hp.ne]; ring
      · exact hz i (fun ha => hi ⟨ha, eqs⟩) (by simpa using hir)
    · intro j hj; cases hj; exact ⟨fun ha => (ih.2.2.2 _ rfl).1 ha.1, hwr⟩
end PivotProof

theorem OMA.solution : type_of% @OMA.S_mo_77390.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _ M _ _ q z a h hf i
    obtain ⟨hn, hw, hz, _⟩ := PivotProof.invariant h
    by_cases hi : i ∈ a
    · simp [hw i hi, hn i]
    · exact ⟨hn i, hf i hi, by rw [hz i hi (by simp), zero_mul]⟩
  · intro i; fin_cases i <;> norm_num [exampleM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply]
  · rintro ⟨z, h⟩
    obtain ⟨hn, hw, _, _⟩ := PivotProof.invariant h
    have A := hw 0 (Set.mem_univ _); have B := hw 1 (Set.mem_univ _); have C := hw 2 (Set.mem_univ _)
    norm_num [exampleM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply] at A B C
    change 60*z 0 + 26*z 1 + 37*z 2 + -1 = 0 at A
    change 26*z 0 + 36*z 1 + 29*z 2 + -1 = 0 at B
    change 37*z 0 + 29*z 1 + 30*z 2 + -1 = 0 at C
    linarith [hn 0]

import OMAStatements.S_mo_134972
import Mathlib
open OMA.S_mo_134972
 theorem OMA.solution : type_of% @OMA.S_mo_134972.main := by
  intro n _ _ A hs hd he hinv
  classical
  constructor
  · let b : n → n → ℚ := fun i j => if i = j then 0 else -A i j
    let r : n → ℚ := fun i => A i i - ∑ j, b i j
    let w : Option n → Option n → ℚ := fun u v => match u, v with
      | none, none => 0
      | some i, none => r i
      | none, some j => r j
      | some i, some j => b i j
    refine ⟨w, ?_, ?_, ?_⟩
    · intro u v
      cases u <;> cases v <;> simp [w, b, eq_comm, hs.apply]
    · intro u; cases u <;> simp [w, b]
    · intro i j
      by_cases h : i = j
      · subst j; simp [lap, Fintype.sum_option, w, r]
      · simp [lap, h, w, b]
  · intro i j
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Matrix.det_apply, cover, ← Matrix.det_apply]
    simp only [Ring.inverse_eq_inv, smul_eq_mul, div_eq_inv_mul]
    congr 1
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    by_cases h : σ i = j
    · simp only [h, if_true, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      have hn : σ k ≠ j := fun e => (Finset.mem_erase.mp hk).1 (σ.injective (e.trans h.symm))
      rw [Matrix.updateRow_apply]
      simp [hn]
    · simp only [h, if_false]
      have hn : σ.symm j ≠ i := fun e => h (by rw [← e]; simp)
      have hz : (∏ k ∈ Finset.univ.erase i, (A.updateRow j (Pi.single i 1)) (σ k) k) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩)
        simp [hn, Pi.single_apply, Ne.symm hn]
      simp [hz]

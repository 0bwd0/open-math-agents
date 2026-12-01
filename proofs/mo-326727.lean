import OMAStatements.S_mo_326727
import Mathlib
open OMA.S_mo_326727
private lemma root_norm (n k : ℕ) : ‖(root n k : ℂ)‖ = 1 := by
  simp [root, Complex.norm_exp, Complex.mul_re, Complex.div_im, Complex.mul_im]
theorem OMA.solution : type_of% @OMA.S_mo_326727.main := by
  intro d hd p hp v hv r hr h n hn
  have step (k : ℕ) : ∃ b : ℂ, r^k ≤ ‖b‖₊ ∧ (partialProd p n k).mulVec v = b • v := by
    induction k with
    | zero => exact ⟨1, by simp, by simp [partialProd]⟩
    | succ k ih =>
      obtain ⟨b, hb, he⟩ := ih
      obtain ⟨a, ha, he'⟩ := h (root n k) (root_norm n k)
      exact ⟨b*a, by rw [pow_succ, nnnorm_mul]; gcongr, by rw [partialProd, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he', smul_smul]⟩
  obtain ⟨b, hb, he⟩ := step n
  have mem : b ∈ spectrum ℂ (partialProd p n n) := by
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have hz : (u.val).mulVec v = 0 := by
      rw [hu, Matrix.sub_mulVec, he, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    apply hv
    calc v = (1 : Mat d).mulVec v := (Matrix.one_mulVec v).symm
         _ = ((↑u⁻¹ : Mat d) * u.val).mulVec v := by simp
         _ = 0 := by rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  calc (r : ENNReal)^n ≤ (‖b‖₊ : ENNReal) := by exact_mod_cast hb
       _ ≤ spectralRadius ℂ (partialProd p n n) := le_iSup_of_le b (le_iSup_of_le mem le_rfl)

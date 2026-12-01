import OMAStatements.S_mo_172512
import Mathlib
open OMA.S_mo_172512
 theorem OMA.solution : type_of% @OMA.S_mo_172512.main := by
  classical
  intro R _ _ m n hm hmn A
  let B := block A
  let S := LinearMap.range B.mulVecLin
  change Module.annihilator R ((Rows m n → R) ⧸ S) = _
  ext r
  rw [Module.mem_annihilator]
  simp only [Submodule.mem_iInf]
  constructor
  · intro h p
    have h' := h (Submodule.Quotient.mk (p := S) (Pi.single p 1))
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h'
    obtain ⟨x,hx⟩ := h'
    refine ⟨x, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      funext q
      change B.mulVecLin x q.val = 0
      rw [hx]
      simp [Pi.single_eq_of_ne q.property]
    · change B.mulVecLin x p = r
      rw [hx]
      simp
  · intro h y
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      choose x hk he using h
      refine ⟨∑ p, y p • x p, ?_⟩
      rw [map_sum]
      funext q
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single q]
      · change y q * (B.mulVecLin (x q) q) = r * y q
        have heq : B.mulVecLin (x q) q = r := by
          simpa [LinearMap.comp_apply] using he q
        rw [heq, mul_comm]
      · intro p _ hp
        have hz := congrFun (LinearMap.mem_ker.mp (hk p)) (⟨q, Ne.symm hp⟩ : {i // i ≠ p})
        change B.mulVecLin (x p) q = 0 at hz
        simp [hz,B]
      · simp

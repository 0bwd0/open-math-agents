import OMAStatements.S_mo_171722
import Mathlib
open OMA.S_mo_171722

theorem OMA.solution : type_of% @OMA.S_mo_171722.main := by
  constructor
  · intro G X _ _ _ _ _ _ x
    let e := (MulAction.orbitEquivQuotientStabilizer G x).symm
    have he (g : G) : e (QuotientGroup.mk g) = orbitMap x g :=
      Subtype.ext (MulAction.orbitEquivQuotientStabilizer_symm_apply G x g)
    have hcomp : (e : _ → _) ∘ QuotientGroup.mk = orbitMap (M := G) x := funext he
    have hc : Continuous (orbitMap (M := G) x) := by
      unfold orbitMap
      fun_prop
    have hq := QuotientGroup.isQuotientMap_mk (MulAction.stabilizer G x)
    have ce : Continuous e := hq.continuous_iff.mpr (hcomp ▸ hc)
    refine ⟨e, he, ce, ⟨?_, ?_⟩, ?_⟩
    · intro hi
      let H : _ ≃ₜ _ := ⟨e, ce, hi⟩
      rw [← hcomp]
      exact H.isQuotientMap.comp hq
    · intro h
      apply h.continuous_iff.mpr
      simpa only [← hcomp, Function.comp_assoc, Function.comp_def, Equiv.symm_apply_apply] using (QuotientGroup.continuous_mk (N := MulAction.stabilizer G x))
    · intro _ _
      exact ce.homeoOfEquivCompactToT2.continuous_invFun
  · intro M K V _ _ _ _ _ v
    constructor
    · intro a b c h
      change a • v = b • v at h
      change (c * a) • v = (c * b) • v
      rw [mul_smul, mul_smul, h]
    · let f (q : Quotient (orbitRel (M := M) v)) : MulAction.orbit M v :=
        Quotient.lift (fun m : M => (⟨m • v, m, rfl⟩ : MulAction.orbit M v))
          (fun _ _ h => Subtype.ext h) q
      have hf : Function.Bijective f := by
        constructor
        · intro p q
          induction p using Quotient.inductionOn with | _ a =>
          induction q using Quotient.inductionOn with | _ b =>
          intro h
          exact Quotient.sound (congrArg Subtype.val h)
        · rintro ⟨y, m, rfl⟩
          exact ⟨Quotient.mk _ m, rfl⟩
      exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

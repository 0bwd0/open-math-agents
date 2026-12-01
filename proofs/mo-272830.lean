import OMAStatements.S_mo_272830
import Mathlib
open scoped Manifold ContDiff
open OMA.S_mo_272830
theorem OMA.solution : type_of% @OMA.S_mo_272830.main := by
  intro E H _ _ _ _ I M _ _ _ _ _ _
  let F (f : Curr I M) : Pos I M := ⟨⟨fun x => Real.exp (f x), Real.contDiff_exp.contMDiff.comp f.contMDiff⟩, fun x => Real.exp_pos _⟩
  let G (g : Pos I M) : Curr I M := ⟨fun x => Real.log (g.val x), fun x => ((Real.contDiffAt_log.mpr (g.property x).ne').contMDiffAt).comp x (g.val.contMDiff x)⟩
  let e : Curr I M ≃ Pos I M := { toFun := F, invFun := G, left_inv := by
                                    intro f
                                    ext x
                                    exact Real.log_exp _
                                  right_inv := by
                                    intro g
                                    apply Subtype.ext
                                    ext x
                                    exact Real.exp_log (g.property x) }
  refine ⟨e, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro c hc
    exact Real.contDiff_exp.contMDiff.comp hc
  · intro c hc p
    exact ((Real.contDiffAt_log.mpr ((c p.1).property p.2).ne').contMDiffAt).comp p (hc p)

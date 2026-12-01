import OMAStatements.S_mo_427457
import Mathlib

open OMA.S_mo_427457

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427457.main) := by
  intro hall
  let H : Plane × ℝ → ℝ := fun z => z.1.1 + z.2 * z.1.2
  obtain ⟨h,a,_,_,he⟩ := hall H (by dsimp [H]; fun_prop)
  let p : Plane := (0,0)
  have hd (t : ℝ) : fderiv ℝ (fun q : Plane => H (q,t)) p =
      ContinuousLinearMap.fst ℝ ℝ ℝ + t • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    exact ((hasFDerivAt_fst : HasFDerivAt (Prod.fst : Plane → ℝ) _ p).add
      ((hasFDerivAt_snd : HasFDerivAt (Prod.snd : Plane → ℝ) _ p).const_smul t)).fderiv
  have hx := he 0 Prod.fst contDiff_fst p
  have hy := he 0 Prod.snd contDiff_snd p
  have hx' := he 1 Prod.fst contDiff_fst p
  simp [bracket, hd, fderiv_fst, fderiv_snd] at hx hy hx'
  rcases hx with hz | hz
  · simp [hz] at hy
  · simp [hz] at hx'

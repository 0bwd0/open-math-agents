import OMAStatements.S_mo_199057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199057.main := by
  intro A _ _ m _ _ hN hF
  let B := AdicCompletion m A
  let f := algebraMap A B
  have hw : WellFounded ((· > ·) : Ideal B → Ideal B → Prop) :=
    isNoetherian_iff.mp (isNoetherianRing_iff.mp hN)
  apply isNoetherianRing_iff.mpr
  apply isNoetherian_iff.mpr
  apply (InvImage.wf (Ideal.map f) hw).mono
  intro I J h
  change J.map f < I.map f
  exact lt_of_le_of_ne (Ideal.map_mono h.le) (fun he => h.ne (Ideal.map_injective_of_faithfullyFlat he))

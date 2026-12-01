import OMAStatements.S_mo_162370
import Mathlib

open OMA.S_mo_162370

theorem OMA.solution : type_of% @OMA.S_mo_162370.main := by
  intro n k hn hk f
  haveI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  constructor
  · rintro ⟨hc, hf⟩
    let a : Space n → (ZMod k → Space n) := fun x i => f^[i.val] x
    have hzero (x : Space n) : a x 0 = x := by simp [a]
    have ha (x : Space n) : shift (a x) = a (f x) := by
      funext i
      have hp : Function.IsPeriodicPt f k x := hf x
      change f^[(i+1).val] x = f^[i.val] (f x)
      have hval : (i + 1).val = (i.val + 1) % k := by
        rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one (R := ZMod k), ← Nat.cast_add, ZMod.val_natCast, ZMod.natCast_zmod_val]
      rw [hval, hp.iterate_mod_apply, Function.iterate_succ_apply]
    let S := Set.range a
    have hS : Set.MapsTo shift S S := by
      rintro _ ⟨x, rfl⟩
      exact ⟨f x, (ha x).symm⟩
    let e : Space n ≃ₜ S := {
      toFun := fun x => ⟨a x, ⟨x, rfl⟩⟩
      invFun := fun v => v.val 0
      left_inv := hzero
      right_inv := by
        rintro ⟨_, x, rfl⟩
        apply Subtype.ext
        change a (a x 0) = a x
        rw [hzero]
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_pi (fun i => hc.iterate i.val)
      continuous_invFun := (continuous_apply 0).comp continuous_subtype_val }
    refine ⟨S, hS, e, ?_⟩
    intro x
    change f x = shift (a x) 0
    rw [ha, hzero]
  · rintro ⟨S, hS, e, he⟩
    have shc : Continuous (shift (n := n) (k := k)) := continuous_pi (fun i => continuous_apply (i+1))
    constructor
    · have eqf : f = fun x => e.symm ⟨shift (e x).val, hS (e x).property⟩ := funext he
      rw [eqf]
      exact e.symm.continuous.comp ((shc.comp (continuous_subtype_val.comp e.continuous)).subtype_mk _)
    · have step (x : Space n) (i : ZMod k) : (e (f x)).val i = (e x).val (i+1) := by
        rw [he, e.apply_symm_apply]
        rfl
      have it (m : ℕ) (x : Space n) (i : ZMod k) : (e (f^[m] x)).val i = (e x).val (i + m) := by
        induction m generalizing i with
        | zero => simp
        | succ m ih => rw [Function.iterate_succ_apply', step, ih]; congr 1; push_cast; abel
      intro x
      apply e.injective
      apply Subtype.ext
      funext i
      simpa using it k x i

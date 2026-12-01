import OMAStatements.S_mo_352231
import Mathlib

open TopologicalSpace OMA.S_mo_352231

private def pull {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (V : Opens Y) : Opens X :=
  ⟨f ⁻¹' (V : Set Y), f.continuous.isOpen_preimage _ V.isOpen⟩

private def fiberEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Opens Y → Opens X) : {f : C(X, Y) // pull f = a} ≃ ((x : X) → ImageChoices a x) where
  toFun f x := ⟨f.val x, fun V => by
    change x ∈ pull f.val V ↔ x ∈ a V
    rw [f.property]⟩
  invFun g := by
    let f : C(X, Y) := ⟨fun x => (g x).val, ⟨by
      intro s hs
      have h : (fun x => (g x).val) ⁻¹' s = (a ⟨s, hs⟩ : Set X) :=
        Set.ext fun x => (g x).property ⟨s, hs⟩
      rw [h]
      exact (a ⟨s, hs⟩).isOpen⟩⟩
    exact ⟨f, funext fun V => Opens.ext (Set.ext fun x => (g x).property V)⟩
  left_inv f := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  right_inv g := funext fun _ => Subtype.ext rfl

theorem OMA.solution : type_of% @OMA.S_mo_352231.main := by
  intro X Y _ _
  let e := (Equiv.sigmaFiberEquiv (pull (X := X) (Y := Y))).symm.trans
    (Equiv.sigmaCongrRight fun a => fiberEquiv a)
  rw [Cardinal.mk_congr e, Cardinal.mk_sigma]
  exact congrArg Cardinal.sum (funext fun a => Cardinal.mk_pi (ImageChoices a))

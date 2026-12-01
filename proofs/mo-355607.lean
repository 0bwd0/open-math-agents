import OMAStatements.S_mo_355607
import Mathlib

open OMA.S_mo_355607

private theorem homogeneous {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    [MulAction.IsPretransitive G X] (f : X → Y → ℝ)
    (h : ∀ (g : G) x y, f (g • x) (g • y) = f x y) (u : X) (v : Y)
    (H : ∀ x y, f x y ≤ f u v) : MinMax f (f u v) := by
  refine ⟨fun _ => f u v, ?_, ?_⟩
  · intro x
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G u x
    refine ⟨⟨g • v, h g u v⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact H _ _
  · refine ⟨⟨u, rfl⟩, ?_⟩
    rintro _ ⟨_, rfl⟩
    exact le_rfl

theorem OMA.solution : type_of% @OMA.S_mo_355607.main := by
  constructor
  · intro X _ f hf
    have h : f = (fun y x => f x y) := funext fun x => funext (hf x)
    constructor
    · intro t ht
      exact h ▸ ht
    · exact congrArg (fun k : X → X → ℝ => ⨅ x, ⨆ y, (k x y : EReal)) h
  · intro G X Y _ _ _ _ _ _ _ f h u v H
    exact ⟨homogeneous (G := G) f h u v H,
      homogeneous (G := G) (fun y x => f x y) (fun g y x => h g x y) v u (fun y x => H x y)⟩

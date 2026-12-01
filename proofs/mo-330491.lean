import OMAStatements.S_mo_330491
import Mathlib
open OMA.S_mo_330491
namespace OMA.S_mo_330491
private theorem extA {A B : Type} [AddMonoid A] [AddMonoid B] [TopologicalSpace A] [TopologicalSpace B] {a b : Arrow A B} (h : ∀ x, a.toFun x = b.toFun x) : a = b := by
  cases a; cases b; congr 1; exact AddMonoidHom.ext h
private theorem monoInj {A B : Type} [AddMonoid A] [AddMonoid B] [TopologicalSpace A] [TopologicalSpace B] (m : Arrow A B) (h : Function.Injective m.toFun) : IsMono m := by
  intro T _ _ _ a b hab
  apply extA; intro x; apply h; exact congrArg (fun f : Arrow T B => f.toFun x) hab
private theorem surj {X Y : Type} [AddMonoid X] [AddMonoid Y] [TopologicalSpace X] [TopologicalSpace Y] {e : Arrow X Y} (h : ProbeCover e) : Function.Surjective e.toFun := by
  intro y
  let p : Arrow ℕ Y := ⟨multiplesHom Y y, continuous_of_discreteTopology⟩
  obtain ⟨q,hq⟩ := h p
  refine ⟨q.toFun 1, ?_⟩
  have hh := congrArg (fun f : Arrow ℕ Y => f.toFun 1) hq
  change e.toFun (q.toFun 1) = 1 • y at hh
  simpa using hh
end OMA.S_mo_330491

theorem OMA.solution : type_of% @OMA.S_mo_330491.main := by
  refine ⟨⟨monoInj i (fun _ _ => Subtype.ext), ?_⟩, monoInj j (fun _ _ => Subtype.ext), ?_⟩
  · intro X Y _ _ _ _ _ _ e he a b sq
    have hn (y : Y) : 0 ≤ b.toFun y := by
      obtain ⟨x,rfl⟩ := surj he y
      have h := congrArg (fun f : Arrow X ℝ => f.toFun x) sq
      change (a.toFun x : ℝ) = b.toFun (e.toFun x) at h
      exact h ▸ (a.toFun x).property
    let d : Arrow Y NNReal := ⟨{ toFun := fun y => ⟨b.toFun y, hn y⟩, map_zero' := Subtype.ext b.map_zero', map_add' := fun x y => Subtype.ext (b.map_add' x y) }, b.cont.subtype_mk hn⟩
    refine ⟨d, extA (fun x => Subtype.ext ?_), extA (fun _ => rfl)⟩
    exact (congrArg (fun f : Arrow X ℝ => f.toFun x) sq).symm
  · intro hj
    let e : Arrow D NNReal := ⟨AddMonoidHom.id _, continuous_of_discreteTopology⟩
    let a : Arrow D D := ⟨AddMonoidHom.id _, continuous_id⟩
    have he : ProbeCover e := by
      intro p
      exact ⟨⟨p.toAddMonoidHom, continuous_of_discreteTopology⟩, extA (fun _ => rfl)⟩
    obtain ⟨d,hd,_⟩ := hj.2 D NNReal e he a i (extA (fun _ => rfl))
    have h0 : d.toFun 0 = (0 : D) := congrArg (fun f : Arrow D D => f.toFun 0) hd
    have h1 : d.toFun 1 = (1 : NNReal) := congrArg (fun f : Arrow D D => f.toFun (1 : NNReal)) hd
    have hc : d.toFun 0 = d.toFun 1 := isPreconnected_univ.constant d.cont.continuousOn (Set.mem_univ _) (Set.mem_univ _)
    exact zero_ne_one (α := NNReal) (h0.symm.trans (hc.trans h1))

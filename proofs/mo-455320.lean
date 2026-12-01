import OMAStatements.S_mo_455320
import Mathlib
open OMA.S_mo_455320
universe u
private theorem criterion {G A B : Type u} [Group G] (r : A → G × B) :
    WriterEpi r ↔ Function.Surjective (fun a => (r a).2) := by
  classical
  constructor
  · intro he b
    by_contra hn
    let s : B → G × ULift.{u} Bool := fun _ => (1, ⟨false⟩)
    let t : B → G × ULift.{u} Bool := fun x => (1, ⟨decide (x = b)⟩)
    have hst : bindMap r s = bindMap r t := by
      funext a
      have h : (r a).2 ≠ b := fun e => hn ⟨a,e⟩
      simp [bindMap, s, t, h]
    have h := congrArg (fun f : B → G × ULift.{u} Bool => (f b).2.down) (he _ s t hst)
    simp [s, t] at h
  · intro hs D s t h
    funext b
    obtain ⟨a,ha⟩ := hs b
    change (r a).2 = b at ha
    have e := congrFun h a
    change ((r a).1 * (s (r a).2).1, (s (r a).2).2) = ((r a).1 * (t (r a).2).1, (t (r a).2).2) at e
    rw [ha] at e
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    exact Prod.ext (mul_left_cancel h₁) h₂

theorem OMA.solution : type_of% @OMA.S_mo_455320.main := by
  intro G _
  refine ⟨fun A B r => criterion r, ?_⟩
  intro g hg B inst
  refine ⟨(criterion _).2 (fun b => ⟨b,rfl⟩), ?_⟩
  intro hs
  obtain ⟨b⟩ := inst
  obtain ⟨p,_⟩ := hs b
  exact hg (congrArg Prod.fst p.property)

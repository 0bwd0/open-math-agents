import OMAStatements.S_mo_34750
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_34750
private theorem arr_ext {T : Type*} [PartialOrder T] {X Y : TSet T} {f g : Arrow X Y}
    (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; congr; exact funext h

theorem OMA.solution : type_of% @OMA.S_mo_34750.main := by
  intro T inst J cat D
  let U := underlying T
  constructor
  · intro c hc
    let P : TSet T := ⟨c.pt, fun x => ⨅ j, (D.obj j).tag (c.π.app j x)⟩
    let s : Cone D := { pt := P, π := {
      app := fun j => ⟨fun x => c.π.app j x, fun x => iInf_le _ j⟩
      naturality := by
        intro i j f; apply arr_ext; intro x
        exact ConcreteCategory.congr_hom (c.w f).symm x } }
    have hs : U.mapCone s = c := by cases c; rfl
    refine ⟨s, hs, ⟨?_⟩, fun _ => rfl⟩
    let lift (q : Cone D) : q.pt ⟶ s.pt := ⟨fun x => hc.lift (U.mapCone q) x, by
      intro x
      apply le_iInf
      intro j
      have h : c.π.app j (hc.lift (U.mapCone q) x) = (q.π.app j).fn x := ConcreteCategory.congr_hom (hc.fac (U.mapCone q) j) x
      rw [h]; exact (q.π.app j).monoTag x⟩
    refine { lift := lift, fac := ?_, uniq := ?_ }
    · intro q j; apply arr_ext; intro x
      exact ConcreteCategory.congr_hom (hc.fac (U.mapCone q) j) x
    · intro q m hm; apply arr_ext; intro x
      refine ConcreteCategory.congr_hom (hc.uniq (U.mapCone q) (U.map m) ?_) x
      intro j; exact congrArg U.map (hm j)
  · intro c hc
    let P : TSet T := ⟨c.pt, fun x => ⨆ j, ⨆ y, ⨆ (_ : c.ι.app j y = x), (D.obj j).tag y⟩
    let s : Cocone D := { pt := P, ι := {
      app := fun j => ⟨fun y => c.ι.app j y, fun y => le_iSup_of_le j (le_iSup_of_le y (le_iSup_of_le rfl le_rfl))⟩
      naturality := by
        intro i j f; apply arr_ext; intro x
        exact ConcreteCategory.congr_hom (c.w f) x } }
    have hs : U.mapCocone s = c := by cases c; rfl
    refine ⟨s, hs, ⟨?_⟩, fun _ => rfl⟩
    let desc (q : Cocone D) : s.pt ⟶ q.pt := ⟨fun x => hc.desc (U.mapCocone q) x, by
      intro x
      apply iSup_le; intro j; apply iSup_le; intro y; apply iSup_le; intro e
      subst x
      have h : hc.desc (U.mapCocone q) (c.ι.app j y) = (q.ι.app j).fn y := ConcreteCategory.congr_hom (hc.fac (U.mapCocone q) j) y
      rw [h]; exact (q.ι.app j).monoTag y⟩
    refine { desc := desc, fac := ?_, uniq := ?_ }
    · intro q j; apply arr_ext; intro x
      exact ConcreteCategory.congr_hom (hc.fac (U.mapCocone q) j) x
    · intro q m hm; apply arr_ext; intro x
      refine ConcreteCategory.congr_hom (hc.uniq (U.mapCocone q) (U.map m) ?_) x
      intro j; exact congrArg U.map (hm j)

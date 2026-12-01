import Mathlib

/-!
# Which posets arise from closed, transitive relations?
[Source](https://mathoverflow.net/questions/474055)
-/

namespace OMA.S_mo_474055

def diagSetoid {X : Type} (R : X → X → Prop)
    (hTrans : ∀ x y z, R x y → R y z → R x z) : Setoid {x : X // R x x} where
  r x y := R x.1 y.1 ∧ R y.1 x.1
  iseqv :=
    ⟨fun x => ⟨x.2, x.2⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h₁ h₂ => ⟨hTrans _ _ _ h₁.1 h₂.1, hTrans _ _ _ h₂.2 h₁.2⟩⟩

def quotientPoset {X : Type} (R : X → X → Prop)
    (hTrans : ∀ x y z, R x y → R y z → R x z) :
    PartialOrder (Quotient (diagSetoid R hTrans)) where
  le := Quotient.lift₂ (fun x y => R x.1 y.1) (fun _ _ _ _ hx hy =>
    propext ⟨fun h => hTrans _ _ _ hx.2 (hTrans _ _ _ h hy.1),
             fun h => hTrans _ _ _ hx.1 (hTrans _ _ _ h hy.2)⟩)
  le_refl := Quotient.ind (fun x => x.2)
  le_trans := Quotient.ind (fun _ => Quotient.ind (fun _ => Quotient.ind (fun _ h₁ h₂ =>
    hTrans _ _ _ h₁ h₂)))
  le_antisymm := Quotient.ind (fun _ => Quotient.ind (fun _ h₁ h₂ =>
    Quotient.sound ⟨h₁, h₂⟩))

theorem main :
    ∀ {X : Type} [MetricSpace X] [CompactSpace X] {P : Type} [PartialOrder P],
      (∃ (R : X → X → Prop) (hTrans : ∀ x y z, R x y → R y z → R x z),
        IsClosed {p : X × X | R p.1 p.2} ∧
        Nonempty (letI := quotientPoset R hTrans; P ≃o Quotient (diagSetoid R hTrans))) ↔
      (∃ (τ : TopologicalSpace P),
        @CompactSpace P τ ∧
        @T2Space P τ ∧
        @IsClosed (P × P) (@instTopologicalSpaceProd P P τ τ) {p : P × P | p.1 ≤ p.2} ∧
        ∃ (K : Set X), IsClosed K ∧
          ∃ (f : K → P), @Continuous K P inferInstance τ f ∧ Function.Surjective f) := by
  sorry

end OMA.S_mo_474055

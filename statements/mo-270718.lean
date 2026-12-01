import Mathlib

/-!
# MathOverflow 270718, the construction and functoriality questions

Source: https://mathoverflow.net/questions/270718

The first two questions ask for a functorial construction of a poset with
an action of the semidirect product, given a G-poset and an H-poset.
One such construction takes the poset of H-indexed families of points
of the first poset, times the second poset, with the coordinatewise order.

Actions in the category of partial orders represent actions by monotone
bijections, and their morphisms are equivariant monotone maps. The group
orders are invariant under both left and right multiplication, as
specified in the discussion. The automorphisms defining the semidirect
product are order-preserving. The poset action requires each group
element to act by an order automorphism.

MathOverflow status: there was no posted answer giving this construction.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_270718

open CategoryTheory

universe u

/-- The monotone map by which one group element acts. -/
abbrev applyAction {G : Type} [Group G] (P : Action PartOrd.{u} G) (g : G) : P.V →o P.V :=
  (show P.V ⟶ P.V from P.ρ g).hom

theorem main : ∀ (G H : Type) [Group G] [Group H] [PartialOrder G] [PartialOrder H]
    [MulLeftMono G] [MulRightMono G] [MulLeftMono H] [MulRightMono H]
    (φ : H →* MulAut G), (∀ h : H, Monotone (φ h)) →
    ∃ F : (Action PartOrd.{u} G × Action PartOrd.{u} H) ⥤ Action PartOrd.{u} (G ⋊[φ] H),
      ∀ (P : Action PartOrd.{u} G) (Q : Action PartOrd.{u} H),
        ∃ e : (F.obj (P, Q)).V ≃o ((H → P.V) × Q.V),
          ∀ (s : G ⋊[φ] H) (p : (F.obj (P, Q)).V),
            e (applyAction (F.obj (P, Q)) s p) =
              (fun t => applyAction P (φ t⁻¹ s.left) ((e p).1 (s.right⁻¹ * t)),
                applyAction Q s.right (e p).2) := by
  sorry

end OMA.S_mo_270718

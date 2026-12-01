import Mathlib

/-! # Branching of anti-symmetric part of product of irreducible representations
https://mathoverflow.net/questions/303066

Complex characters, in coordinates. By character orthogonality a character is
irreducible iff its squared norm is one. The two containment tests below use
multiplicities (without the common positive group-order denominator); the
exterior-square character is `(χ(g)^2 - χ(g^2))/2`.
-/
namespace OMA.S_mo_303066

def Character {G : Type} [Group G] (χ : G → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (r : G →* Matrix ι ι ℂ), ∀ g, χ g = (r g).trace

def Irr {G : Type} [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  Character χ ∧ ∑ g : G, χ g⁻¹ * χ g = (Fintype.card G : ℂ)

theorem main : ∀ (G H : Type) [Group G] [Fintype G] [Group H] [Fintype H]
    (i : H →* G), Function.Injective i → ∀ (s r : G → ℂ) (a b : H → ℂ),
    Irr s → Irr r → Irr (s ∘ i) → Irr a → Irr b →
    (∀ h, r (i h) = a h + b h) →
    (∑ g : G, s g⁻¹ * (r g ^ 2 - r (g * g))) ≠ 0 →
    (∑ h : H, s (i h)⁻¹ * (a h * b h)) ≠ 0 := by sorry
end OMA.S_mo_303066

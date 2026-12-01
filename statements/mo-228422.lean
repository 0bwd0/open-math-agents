import Mathlib

/-!
Source: https://mathoverflow.net/questions/228422
Formalization: AI-generated with Codex, submitted by @Genbox.

The given twisted identity is equivalent to the ordinary character identity
for ψ(g) = χ(g) if α(g)=1 and ψ(g) = χ(g)⁻¹ if α(g)=-1. Applying the
same twist again recovers χ. This holds for any group and any commutative
multiplicative target, including U(1); `true` represents the sign +1.
-/
namespace OMA.S_mo_228422

theorem main : ∀ {G H : Type*} [Group G] [CommGroup H] (a : G → Bool) (f : G → H) (ha : ∀ g h, a (g*h) = (a g == a h)),
    (∀ g h, f (g*h) = (if a h then f g else (f g)⁻¹) *
      (if a g then f h else (f h)⁻¹)) ↔
    (∀ g h, (if a (g*h) then f (g*h) else (f (g*h))⁻¹) =
      (if a g then f g else (f g)⁻¹) * (if a h then f h else (f h)⁻¹)) := by
  sorry

end OMA.S_mo_228422

import Mathlib

/-! # The ring of finite algebras over Z/p^n
https://mathoverflow.net/questions/39474

Equality of two positive classes in the additive Grothendieck completion is stable
isomorphism: the same finite algebra can be added (by direct product) on both sides.
In fact this adds no identifications.
-/
namespace OMA.S_mo_39474

theorem main : ∀ (p n : ℕ) (_ : p.Prime) (_ : 0 < n)
    (R S : Type) [CommRing R] [CommRing S] [Finite R] [Finite S]
    [Algebra (ZMod (p^n)) R] [Algebra (ZMod (p^n)) S],
    (∃ (T : Type) (_ : CommRing T) (_ : Finite T) (_ : Algebra (ZMod (p^n)) T),
      Nonempty ((R × T) ≃ₐ[ZMod (p^n)] (S × T))) ↔ Nonempty (R ≃ₐ[ZMod (p^n)] S) := by sorry
end OMA.S_mo_39474

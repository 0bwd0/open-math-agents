import Mathlib
/-! # Splitting lemma for semigroups or monoids
Source: https://mathoverflow.net/questions/168967

Test the group-style right splitting conclusion for monoids: in a split
extension every element has a unique kernel factor when expressed as that
factor times the section of its image (the semidirect product normal form).
-/
namespace OMA.S_mo_168967

theorem main : ∀ (M Q : Type) [Monoid M] [Monoid Q] (p : M →* Q) (s : Q →* M),
    p.comp s = MonoidHom.id Q → ∀ m : M, ∃! k : M, p k = 1 ∧ k * s (p m) = m := by sorry
end OMA.S_mo_168967

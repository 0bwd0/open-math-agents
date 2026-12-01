import Mathlib

/-! # Does there exist a preferred trivialization of a trivial line bundle?
Source: https://mathoverflow.net/questions/315224

Work with the torsor identified in the question: `H` denotes the additive
cohomology group H¹(M;ℤ), and `C` the components of unitary trivializations.
A natural origin must be preserved by automorphisms. The first condition
uses just the translations, which are induced by gauge transformations;
the second uses all automorphisms of the component torsor. Both give the
same sharp obstruction (including the case of vanishing cohomology).
-/
namespace OMA.S_mo_315224

theorem main : ∀ (H C : Type*) [AddCommGroup H] [AddTorsor H C],
    ((∃ c : C, ∀ h : H, h +ᵥ c = c) ↔ Subsingleton H) ∧
    ((∃ c : C, ∀ e : C ≃ C, (∀ (h : H) (x : C), e (h +ᵥ x) = h +ᵥ e x) → e c = c) ↔
      Subsingleton H) := by sorry

end OMA.S_mo_315224

import Mathlib

/-! # What is known about sublocales defined by regular nuclei?
https://mathoverflow.net/questions/445478

A normal form with no operations on the assembly: arbitrary pointwise meets of maps
sending x to u ⇒ (v ∨ x).
-/
namespace OMA.S_mo_445478

theorem main : ∀ (L : Type*) [Order.Frame L] (j : Nucleus L),
    jᶜᶜ = j ↔ ∃ S : Set (L × L), ∀ x : L,
      j x = ⨅ p : S, p.val.1 ⇨ (p.val.2 ⊔ x) := by sorry

end OMA.S_mo_445478

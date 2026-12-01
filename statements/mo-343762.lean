import Mathlib

/-! # Topology: what defines (non-trivial) paths as being the same trace (curve)?
https://mathoverflow.net/questions/343762
-/
namespace OMA.S_mo_343762

abbrev I := unitInterval

def Regular {Y : Type*} (p : I → Y) : Prop :=
  ∀ a b : I, a < b → ∃ u ∈ Set.Icc a b, p u ≠ p a

/-- Match visits in both traces without crossing. No uniqueness, continuity or
function assigning the matches is required. -/
def SameSequence {Y : Type*} (p q : I → Y) : Prop :=
  ∃ R : I → I → Prop, (∀ s, ∃ t, R s t) ∧ (∀ t, ∃ s, R s t) ∧
    (∀ s t, R s t → p s = q t) ∧
    ∀ a b c d, R a b → R c d → a < c → b ≤ d

theorem main : ∀ (Y : Type*) [TopologicalSpace Y] [T2Space Y] (p q : I → Y),
    Continuous p → Continuous q → p 0 = q 0 → p 1 = q 1 →
    (Function.Injective p → Function.Injective q → Set.range p = Set.range q →
      ∃ e : I ≃ₜ I, e 0 = 0 ∧ e 1 = 1 ∧ ∀ s, p s = q (e s)) ∧
    (Regular p → Regular q → (SameSequence p q ↔
      ∃ e : I ≃ₜ I, StrictMono e ∧ ∀ s, p s = q (e s))) := by sorry

end OMA.S_mo_343762

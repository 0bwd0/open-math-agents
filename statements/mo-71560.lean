import Mathlib

/-! # Index of elliptic operators III: H-structure invariant under a group G
https://mathoverflow.net/questions/71560

Test the central-homomorphism assertion on the trivial principal S₃-bundle over the real line. Use the trivial linear representation on ℝ: the associated line bundle is the trivial tangent line of ℝ. Hence every gauge transformation induces the identity on the tangent bundle. Both finite groups carry the discrete Lie group structure.
-/
namespace OMA.S_mo_71560
abbrev H := Equiv.Perm (Fin 3)
local instance : TopologicalSpace H := ⊥

theorem main : ∀ a : H → (ℝ × H) → (ℝ × H),
    Continuous (fun q : H × (ℝ × H) => a q.1 q.2) →
    (∀ p, a 1 p = p) → (∀ g k p, a (g*k) p = a g (a k p)) →
    (∀ g p, (a g p).1 = p.1) →
    (∀ g p h, a g (p.1,p.2*h) = ((a g p).1,(a g p).2*h)) →
    ∃ ρ : H →* Subgroup.center H, ∀ g p, a g p = (p.1,p.2 * (ρ g : H)) := by sorry
end OMA.S_mo_71560

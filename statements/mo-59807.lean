import Mathlib

/-!
# Small sum of group elements acting as rank 1 matrix.
[Source](https://mathoverflow.net/questions/59807)
-/

namespace OMA.S_mo_59807

theorem main :
    ∀ C : ℝ,
      ∃ (G : Type) (_ : Group G) (_ : Fintype G)
        (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ G V),
        Representation.IsIrreducible ρ ∧
        1 < Fintype.card G ∧
        C * Real.log (Fintype.card G : ℝ) < (Module.finrank ℂ V : ℝ) ∧
        ∃ (g : Fin 4 → G) (c : Fin 4 → ℂ),
          Module.finrank ℂ (LinearMap.range (∑ k : Fin 4, c k • ρ (g k))) = 1 := by
  sorry

end OMA.S_mo_59807

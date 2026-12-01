import Mathlib

/-!
# Finite dimensional irreps of $p$-adic groups
[Source](https://mathoverflow.net/questions/336313)
-/

namespace OMA.S_mo_336313

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ (ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) (Padic p)) (Fin 2 → ℂ)),
        ρ.IsIrreducible ∧ Function.Injective ρ := by
  sorry

end OMA.S_mo_336313

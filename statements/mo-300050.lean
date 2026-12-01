import Mathlib

/-!
# Finitely generated submodules of projectives lie inside f. g. projectives?
[Source](https://mathoverflow.net/questions/300050)
-/

namespace OMA.S_mo_300050

theorem main :
    ∀ (R : Type) [Ring R] (P : Type) [AddCommGroup P] [Module R P] [Module.Projective R P]
      (M : Submodule R P), M.FG →
      ∃ P' : Submodule R P, M ≤ P' ∧ P'.FG ∧ Module.Projective R P' := by
  sorry

end OMA.S_mo_300050

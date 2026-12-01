import Mathlib

/-!
# Two equivalent definitions of semisimplicity of group representations, proof by Zorn's lemma, a “counterexample” from the Fourier transform theory
[Source](https://mathoverflow.net/questions/428193)
-/

namespace OMA.S_mo_428193

open Classical in
theorem main : ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V),
    (∀ W : Subrepresentation ρ, ∃ W' : Subrepresentation ρ, IsCompl W W') →
    ∃ (S : Set (Subrepresentation ρ)),
      DirectSum.IsInternal (fun W : S => W.1.toSubmodule) ∧
      ∀ W ∈ S, W.toRepresentation.IsIrreducible := by
  sorry

end OMA.S_mo_428193

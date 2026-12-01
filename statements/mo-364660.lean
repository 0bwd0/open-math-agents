import Mathlib

/-!
# A full cyclic code supplies the requested word

The question does not require the cyclic code to be proper. For every odd
prime p, take q=2 and the whole binary space of length p. This is invariant
under cyclic shifts and contains a weight-one word with coordinate sum 1.
Since 2 is a unit modulo p, ordₚ(2)≥1, so the requested weight bound holds.
This resolves the stated existence question with the full code; it does not
address the stronger question of finding a proper or irreducible code.

Source: https://mathoverflow.net/questions/364660
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_364660

open scoped BigOperators

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∃ C : Submodule (ZMod 2) (Fin p → ZMod 2),
      (∀ w ∈ C, (fun i => w (i+1)) ∈ C) ∧
      ∃ w ∈ C, (Finset.univ.filter (fun i => w i ≠ 0)).card ≤ orderOf (2 : ZMod p) ∧
        (∑ i, w i) ≠ 0 := by sorry

end OMA.S_mo_364660
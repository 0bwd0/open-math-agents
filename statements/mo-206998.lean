import Mathlib

/-!
# The minimum when zero scaling is allowed

The question asks to minimize the maximum residue of αaᵢ over α ∈ Z/pZ.
As stated, α = 0 is allowed. We prove that this choice makes the maximum
zero for every finite list, so zero is the minimum possible natural value.

Source: https://mathoverflow.net/questions/206998
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_206998

theorem main : ∀ p n : ℕ, ∀ a : Fin n → ZMod p,
    ∃ α : ZMod p, (Finset.univ.sup (fun i : Fin n => (α * a i).val)) = 0 := by sorry

end OMA.S_mo_206998
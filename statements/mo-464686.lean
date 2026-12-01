import Mathlib

/-!
# Parity obstruction for a prescribed list of swaps

The question asks which permutations can be obtained by applying every
prescribed swap once, in any order. When each pair has distinct indices,
the resulting permutation has sign (-1) to the number of swaps. Thus an
opposite-parity target cannot be obtained by reordering these swaps.

Source: https://mathoverflow.net/questions/464686
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_464686

theorem main : ∀ (n : ℕ) (l : List (Fin n × Fin n)),
    (∀ p ∈ l, p.1 ≠ p.2) →
    Equiv.Perm.sign ((l.map fun p => Equiv.swap p.1 p.2).prod) = (-1) ^ l.length := by sorry

end OMA.S_mo_464686
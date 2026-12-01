import Mathlib
/-! # Repetition coding with known erasures
A binary repetition code of block length n transmits one bit and allows
recovery from any set of fewer than n known erasure locations. Any received
word agreeing with the code outside that set reveals the original bit at a
non-erased location.
Source: https://mathoverflow.net/questions/172159
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_172159
theorem main : ∀ (n : ℕ) (E : Finset (Fin n)) (a : Bool) (b : Fin n → Bool),
  E.card < n → (∀ i, i ∉ E → b i = a) → ∃ i, i ∉ E ∧ b i = a := by sorry
end OMA.S_mo_172159
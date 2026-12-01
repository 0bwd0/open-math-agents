import Mathlib

/-!
# Kernels can appear outside every fixed finite set

On the discrete zero-dimensional manifold ℕ, sections of the trivial real
line bundle are sequences. Let A be the identity and let Bₙ agree with A on
{0,...,n} and vanish afterwards. Each Bₙ has nonzero kernel, while on every
fixed finite initial segment the maps eventually agree exactly with A. This
formalizes the sequence-level calculation underlying a counterexample for the
compact-open topology; it does not formalize the manifold topology itself.

Source: https://mathoverflow.net/questions/354045
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_354045

def trunc (n : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ := if i ≤ n then v i else 0

theorem main : ∀ n : ℕ,
    (∀ v : ℕ → ℝ, ∀ i ≤ n, trunc n v i = v i) ∧
    (∃ v : ℕ → ℝ, v ≠ 0 ∧ trunc n v = 0) := by sorry

end OMA.S_mo_354045
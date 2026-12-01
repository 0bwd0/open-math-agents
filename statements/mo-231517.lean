import Mathlib

/-!
The binary random integers K_n in the question have the finite generating
identity ∏_{j<n}(1+z^{2^j})=∑_{k<2^n}z^k. This is the algebraic core of
their characteristic function; no convergence assertion is made here.

Source: https://mathoverflow.net/questions/231517
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_231517

theorem main : ∀ (n : ℕ) (z : ℂ),
    (∏ j ∈ Finset.range n, (1+z^(2^j))) =
      ∑ k ∈ Finset.range (2^n), z^k := by sorry

end OMA.S_mo_231517
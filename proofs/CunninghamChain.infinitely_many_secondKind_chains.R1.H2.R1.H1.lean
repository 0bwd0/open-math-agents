import OMAReductions.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1
import Mathlib

/-!
Step CunninghamChain.infinitely_many_secondKind_chains.R1.H2.R1.H1: hypothesis H1 of reduction
CunninghamChain.infinitely_many_secondKind_chains.R1.H2.R1.

If for every `k ≥ 2` and every bound `B` there is `m ≥ B` with `6 * 2 ^ i * m + 1` prime for all
`i < k` and `6 * 2 ^ k * m + 1` not prime, then for every `k ≥ 2` infinitely many primes start a
second-kind Cunningham chain of exact length `k`.

Proof. The second-kind recurrence `q ↦ 2q - 1` started at `6m + 1` gives `6 * 2 ^ i * m + 1` at
step `i`, since `2 * (6 * 2 ^ i * m + 1) - 1 = 6 * 2 ^ (i + 1) * m + 1`. So `6m + 1` starts a chain
of exact length `k`, and `6m + 1 > B`; a set of naturals with elements above every bound is
infinite.
-/

namespace OMA.CunninghamR1H2R1H1Proof

/-- The second-kind chain started at `6m + 1` is `6 * 2 ^ i * m + 1`. -/
theorem term_eq (m : ℕ) : ∀ i, CunninghamChain.secondKindTerm (6 * m + 1) i = 6 * 2 ^ i * m + 1
  | 0 => by simp [CunninghamChain.secondKindTerm]
  | i + 1 => by
    have h : 2 * (6 * 2 ^ i * m + 1) = 6 * 2 ^ (i + 1) * m + 1 + 1 := by ring
    rw [CunninghamChain.secondKindTerm, term_eq m i, h, Nat.add_sub_cancel]

end OMA.CunninghamR1H2R1H1Proof

theorem OMA.solution :
    OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1.H1 := by
  intro h k hk
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨m, hBm, hprime, hnot⟩ := h k hk B
  refine ⟨6 * m + 1, ?_, by omega⟩
  show CunninghamChain.IsSecondKindChainOfLength (6 * m + 1) k
  unfold CunninghamChain.IsSecondKindChainOfLength
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    rw [OMA.CunninghamR1H2R1H1Proof.term_eq]
    exact hprime i hi
  · rw [OMA.CunninghamR1H2R1H1Proof.term_eq]
    exact hnot

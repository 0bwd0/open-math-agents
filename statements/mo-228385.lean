import Mathlib
/-! # Order statistic of Markov chain sample path and related probabilities
Source: https://mathoverflow.net/questions/228385

Both the time and state indices are zero-based. The computation uses two
occupation counts on each path, without sorting it or computing conditionals.
-/
namespace OMA.S_mo_228385

def HitsRank {N M : ℕ} (x : Fin N → Fin M) (j : Fin N) (s : Fin M) : Prop :=
  (Finset.univ.filter (fun k => x k < s)).card ≤ j.val ∧
  j.val < (Finset.univ.filter (fun k => x k ≤ s)).card

instance {N M : ℕ} (x : Fin N → Fin M) (j : Fin N) (s : Fin M) : Decidable (HitsRank x j s) := by unfold HitsRank; infer_instance

theorem main : ∀ (m n : ℕ) (p : PMF (Fin (m+1))) (P : Fin (m+1) → PMF (Fin (m+1))) (μ : PMF (Fin (n+1) → Fin (m+1))),
 (∀ x, μ x = p (x 0) * ∏ k : Fin n, P (x k.castSucc) (x k.succ)) →
 ∀ (j t : Fin (n+1)) (i : Fin (m+1)),
 (μ.map (fun x => x (Tuple.sort x j))) i =
 (∑ x : Fin (n+1) → Fin (m+1), if HitsRank x j i then p (x 0) * ∏ k : Fin n, P (x k.castSucc) (x k.succ) else 0) ∧
 (μ.map (fun x => decide (x t = x (Tuple.sort x j)))) true =
 (∑ x : Fin (n+1) → Fin (m+1), if HitsRank x j (x t) then p (x 0) * ∏ k : Fin n, P (x k.castSucc) (x k.succ) else 0) := by sorry
end OMA.S_mo_228385

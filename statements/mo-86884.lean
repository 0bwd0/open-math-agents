import Mathlib
/-! # Algorithm on winning strategy of Winner (simplified card game)
https://mathoverflow.net/questions/86884 -/
namespace OMA.S_mo_86884
abbrev State (n : ℕ) := Bool × Fin (n+1) × Finset (Fin n) × Finset (Fin n)
-- The Boolean says whether the designated player is on turn; card k has rank k+1.
def next {n} (s : State n) : Finset (State n) :=
  let (t,i,A,B) := s
  if B = ∅ then ∅ else
    insert (!t,0,B,A) ((A.filter (fun k => i.val < k.val+1)).image (fun k => (!t,k.succ,B,A.erase k)))
def goal {n} (s : State n) : Prop := s.1 = false ∧ s.2.2.2 = ∅
inductive Wins {n} : State n → Prop where
| done {s} : goal s → Wins s
| play {s u} : s.1 = true → u ∈ next s → Wins u → Wins s
| reply {s} : s.1 = false → s.2.2.2 ≠ ∅ → (∀ u ∈ next s, Wins u) → Wins s
-- The algorithm returns a decision and a move. On winning positions its moves
-- must force termination, as certified by a strictly decreasing natural rank.
theorem main : ∃ alg : (n : ℕ) → State n → Bool × State n × ℕ, ∀ n (s : State n),
  ((alg n s).1 = true ↔ Wins s) ∧ (Wins s → ¬ goal s →
    (s.1 = true → (alg n s).2.1 ∈ next s ∧ Wins (alg n s).2.1 ∧ (alg n (alg n s).2.1).2.2 < (alg n s).2.2) ∧
    (s.1 = false → ∀ u ∈ next s, Wins u ∧ (alg n u).2.2 < (alg n s).2.2)) := by sorry
end OMA.S_mo_86884

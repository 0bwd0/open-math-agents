import OMAStatements.S_oeis_a173515

-- Problem: A173515: Consider positive integer solutions to x^3 + y^3 = z^3 - n or 'Fermat near misses' of 1, 2, 3 ... Arrange known solutions by incre
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a173515.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a173515

theorem OMA.solution : type_of% @OMA.S_oeis_a173515.main := by
  intro N
  refine ⟨(N + 1) ^ 3, (Nat.le_succ N).trans (Nat.le_self_pow (by norm_num) _), ?_⟩
  unfold NearMiss
  exact ⟨6 * (N + 1), 8 * (N + 1), 9 * (N + 1), by positivity, by positivity, by positivity,
    by ring⟩

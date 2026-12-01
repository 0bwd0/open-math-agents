import OMAStatements.S_mo_173195

-- Problem: closed form expression for an infinite series
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_173195.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_173195.main := by
  intro u hu
  have hf : (fun n : ℕ => (1 : ℝ) ^ (n * (n + 1) / 2) *
      (∏ i ∈ Finset.range n, (1 + (1 : ℝ) ^ (i + 1))) * u ^ n) = fun n : ℕ => (2 * u) ^ n := by
    funext n
    simp only [one_pow, one_mul, Finset.prod_const, Finset.card_range]
    rw [mul_pow]
    norm_num
  rw [hf]
  exact hasSum_geometric_of_norm_lt_one hu

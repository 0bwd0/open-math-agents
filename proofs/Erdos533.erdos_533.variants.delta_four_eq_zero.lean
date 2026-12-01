import FormalConjectures.ErdosProblems.«533»

open Filter SimpleGraph Finset

/-! A vertex of at least average degree has a large neighborhood. A triangle
in that neighborhood would form a four-clique together with the vertex. -/

theorem OMA.solution : type_of% @Erdos533.erdos_533.variants.delta_four_eq_zero := by
  classical
  intro δ hδ
  refine ⟨2 * δ, by positivity, (eventually_gt_atTop 0).mono fun n hn G hG he => ?_⟩
  obtain ⟨v, -, hv⟩ := exists_le_of_sum_le (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (f := fun _ => 2 * δ * n) (g := fun v => (G.degree v : ℝ)) (by
      simp [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
      linarith)
  exact ⟨G.neighborFinset v, hv,
    by simpa using CliqueFreeOn.of_succ G hG.cliqueFreeOn (Set.mem_univ v)⟩

import OMAStatements.S_mo_210286

open OMA.S_mo_210286

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : type_of% @OMA.S_mo_210286.main := by
  have h : ∀ n : Fin 21, 1 ≤ n.val →
      ∑ d ∈ (Nat.fib n.val).divisors.filter (fun d => HasRank d n.val), f d = f n.val := by
    decide +kernel
  intro n hn
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hn
  exact h ⟨n, by omega⟩ h₁

import OMAReductions.R_oeis_a355885_R1

/-!
# Proof of `oeis-a355885.R1.H1`: simultaneous witness implies eventual stabilization of `a n`

Given a simultaneous witness `k : ℕ` with `∀ n, Good n k`, the sets `S n := {m | Good n m}` are
nonempty (each contains `k`) and antitone in `n` (`n₁ ≤ n₂ → S n₂ ⊆ S n₁`). Therefore
`a n = sInf (S n)` is monotone and bounded above by `k`. Any bounded monotone sequence in `ℕ`
attains its maximum `K` at some index `N`, and hence satisfies `a n = K` for all `n ≥ N`.
-/

theorem OMA.solution : OMA.R_oeis_a355885_R1.H1 := by
  classical
  rintro ⟨k, hk⟩
  have hle : ∀ n : ℕ, OMA.S_oeis_a355885.a n ≤ k := fun n =>
    Nat.sInf_le (hk n)
  have hmono : Monotone OMA.S_oeis_a355885.a := by
    intro n₁ n₂ h₁₂
    have hmem : OMA.S_oeis_a355885.Good n₂ (OMA.S_oeis_a355885.a n₂) :=
      Nat.sInf_mem (s := {m | OMA.S_oeis_a355885.Good n₂ m}) ⟨k, hk n₂⟩
    exact Nat.sInf_le ⟨hmem.1, fun m hm₁ hm₂ => hmem.2 m hm₁ (le_trans hm₂ h₁₂)⟩
  let T : Finset ℕ := (Finset.range (k + 1)).filter (fun v => ∃ n : ℕ, OMA.S_oeis_a355885.a n = v)
  have hTne : T.Nonempty := by
    refine ⟨OMA.S_oeis_a355885.a 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, 0, rfl⟩⟩
    exact Nat.lt_succ_of_le (hle 0)
  let K : ℕ := T.max' hTne
  have hKmem : K ∈ T := Finset.max'_mem T hTne
  obtain ⟨N, hN⟩ := (Finset.mem_filter.mp hKmem).2
  refine ⟨K, N, fun n hn => le_antisymm ?_ ?_⟩
  · have hnT : OMA.S_oeis_a355885.a n ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle n)), n, rfl⟩
    exact Finset.le_max' T _ hnT
  · rw [← hN]
    exact hmono hn

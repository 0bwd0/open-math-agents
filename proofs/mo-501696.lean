import OMAStatements.S_mo_501696
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_501696.main := by
  intro h
  let W : Submodule ℚ (ℕ → ℚ) := Submodule.span ℚ (Set.range fun k : ℕ => Pi.single k (1 : ℚ))
  have hW : ∀ x ∈ W, ∃ N : ℕ, ∀ n ≥ N, x n = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      refine ⟨k + 1, fun n hn => ?_⟩
      simp [show n ≠ k by omega]
    | zero => exact ⟨0, fun n _ => rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨N1, h1⟩ := ha
      obtain ⟨N2, h2⟩ := hb
      refine ⟨max N1 N2, fun n hn => ?_⟩
      simp [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]
    | smul c a _ ha =>
      obtain ⟨N, hN⟩ := ha
      exact ⟨N, fun n hn => by simp [hN n hn]⟩
  have h1 : (fun _ => (1 : ℚ)) ∉ W := by
    intro hm
    obtain ⟨N, hN⟩ := hW _ hm
    simpa using hN N le_rfl
  obtain ⟨f, hf, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  obtain ⟨s, α, hα⟩ := h ℚ f
  have hsing : ∀ k, f (Pi.single k 1) = 0 := by
    intro k
    have : f (Pi.single k 1) ∈ W.map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨k, rfl⟩)
    rw [hfW] at this
    simpa using this
  have hαk : ∀ k ∈ s, α k = 0 := by
    intro k hk
    have := hα (Pi.single k 1)
    rw [hsing k] at this
    rw [Finset.sum_eq_single k] at this
    · simpa using this.symm
    · intro b _ hb
      simp [hb]
    · intro hk'
      exact absurd hk hk'
  apply hf
  rw [hα]
  exact Finset.sum_eq_zero fun k hk => by simp [hαk k hk]

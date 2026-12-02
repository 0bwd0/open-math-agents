import OMAStatements.S_mo_405950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405950.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro K _ q π N
    constructor
    · rintro ⟨P, hP⟩ i j hij
      rw [← hP i, ← hP j, hij]
    · intro h
      let x : Fin (N + 1) → K := fun i => (q / π) ^ (i : ℕ)
      let r : K → K := fun t =>
        if hh : ∃ j : Fin (N + 1), x j = t then π ^ ((Classical.choose hh : Fin (N + 1)) : ℕ)
        else 0
      refine ⟨Lagrange.interpolate (Finset.univ.image x) id r, fun i => ?_⟩
      have hmem : x i ∈ Finset.univ.image x := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have := Lagrange.eval_interpolate_at_node (v := id) r (Set.injOn_id _) hmem
      simp only [id] at this
      change Polynomial.eval (x i) _ = _
      rw [this]
      have hh : ∃ j : Fin (N + 1), x j = x i := ⟨i, rfl⟩
      simp only [r, dif_pos hh]
      exact h _ _ (Classical.choose_spec hh)
  · rintro ⟨f, hf⟩
    have h0 := hf 0
    have h1 := hf 1
    simp at h0 h1
    rw [h0] at h1
    norm_num at h1
  · rintro N hN ⟨P, hP⟩
    have h0 := hP 0
    have h1 := hP ⟨1, by omega⟩
    simp at h0 h1
    rw [h0] at h1
    norm_num at h1


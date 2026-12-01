import OMAStatements.S_mo_405950

-- Problem: Existence of "nth root function" which is analytic
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_405950.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_405950.main := by
  have h22 : (2 : ℚ_[2]) / 2 = 1 := div_self two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · intro K _ q π N
    constructor
    · rintro ⟨P, hP⟩ i j hij
      calc π ^ (i : ℕ) = P.eval ((q / π) ^ (i : ℕ)) := (hP i).symm
        _ = P.eval ((q / π) ^ (j : ℕ)) := by rw [hij]
        _ = π ^ (j : ℕ) := hP j
    · intro hcrit
      classical
      let x : Fin (N + 1) → K := fun i => (q / π) ^ (i : ℕ)
      let g : K → K := fun a => π ^ ((Function.invFun x a : Fin (N + 1)) : ℕ)
      refine ⟨Lagrange.interpolate (Finset.univ.image x) id g, fun i => ?_⟩
      have key := Lagrange.eval_interpolate_at_node g (Set.injOn_id _)
        (Finset.mem_image_of_mem x (Finset.mem_univ i))
      refine key.trans ?_
      have hinv : x (Function.invFun x (x i)) = x i := Function.invFun_eq ⟨i, rfl⟩
      exact hcrit _ _ hinv
  · rintro ⟨f, hf⟩
    have h0 := hf 0
    have h1 := hf 1
    rw [h22, one_pow] at h0 h1
    have h := h0.symm.trans h1
    norm_num at h
  · rintro N hN ⟨P, hP⟩
    have h0 := hP ⟨0, by omega⟩
    have h1 := hP ⟨1, by omega⟩
    simp only [h22, one_pow] at h0 h1
    have h := h0.symm.trans h1
    norm_num at h

import OMAStatements.S_mo_152728
import Mathlib

/-!
Forward: a Hilbert space is its own Krein realization (identity coordinates, J = id, B = inner).
Backward: transport an invariant subspace of the conjugated operator e T e⁻¹ on H back to E
by taking its preimage under e.
-/

theorem OMA.solution : type_of% @OMA.S_mo_152728.main := by
  constructor
  · intro h H _ _ _ hH
    exact h H hH (fun x y => inner ℂ x y)
      ⟨H, inferInstance, inferInstance, inferInstance, ContinuousLinearEquiv.refl ℂ H,
        ContinuousLinearMap.id ℂ H, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro h E _ _ hE B hB T
    obtain ⟨H, i1, i2, i3, e, J, -, -, -⟩ := hB
    have hH : ¬ FiniteDimensional ℂ H := fun hf => hE (Module.Finite.equiv e.symm.toLinearEquiv)
    obtain ⟨M, hM0, hMT, hMc, hMi⟩ :=
      h H hH ((e : E →L[ℂ] H).comp (T.comp (e.symm : H →L[ℂ] E)))
    refine ⟨M.comap (e : E →L[ℂ] H).toLinearMap, ?_, ?_, ?_, ?_⟩
    · obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
      rw [Submodule.ne_bot_iff]
      refine ⟨e.symm m, ?_, ?_⟩
      · show e (e.symm m) ∈ M
        rw [e.apply_symm_apply]
        exact hm
      · intro h0
        apply hm0
        rw [← e.apply_symm_apply m, h0, map_zero]
    · intro htop
      apply hMT
      rw [Submodule.eq_top_iff']
      intro y
      have hy : e (e.symm y) ∈ M := (Submodule.eq_top_iff'.mp htop) (e.symm y)
      rwa [e.apply_symm_apply] at hy
    · exact hMc.preimage e.continuous
    · intro x hx
      have hx' : e x ∈ M := hx
      have hT := hMi (e x) hx'
      have key : ((e : E →L[ℂ] H).comp (T.comp (e.symm : H →L[ℂ] E))) (e x) = e (T x) := by
        simp
      rw [key] at hT
      exact hT

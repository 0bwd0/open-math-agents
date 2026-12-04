import OMAStatements.S_mo_322350

open OMA.S_mo_322350

private theorem sameComplexLine (L M : Projectivization ℂ ℂ) : L = M := by
  calc
    L = Projectivization.mk ℂ L.rep L.rep_nonzero := L.mk_rep.symm
    _ = Projectivization.mk ℂ M.rep M.rep_nonzero :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
        ⟨L.rep / M.rep, div_mul_cancel₀ _ M.rep_nonzero⟩
    _ = M := M.mk_rep

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322350.main) := by
  intro h
  let K : Subgroup Unit := ⊤
  let φ : K →* (ℂ ≃ₗ[ℂ] ℂ) := 1
  have bundle : projectiveBundleTransitive K φ := by
    intro a b L M
    exact ⟨1, 1, Subsingleton.elim _ _, sameComplexLine _ _⟩
  obtain ⟨k, hk⟩ := (h Unit ℂ K φ).mp bundle 0 1
  exact zero_ne_one ((map_zero (φ k)).symm.trans hk)

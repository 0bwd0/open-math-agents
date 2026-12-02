import OMAStatements.S_mo_195905
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195905.main) := by
  intro h
  obtain ⟨z, w, hspan, -⟩ := h 5 (fun i => (((i : ℕ) : ℝ), (0 : ℝ))) le_rfl
    (by
      intro a b hab
      simp only [Prod.mk.injEq, and_true] at hab
      exact Fin.ext (by exact_mod_cast hab))
  set W : Submodule ℝ (Fin 4 → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)
  have hle : affineSpan ℝ (Set.range fun i : Fin 5 =>
      OMA.S_mo_195905.lift (((i : ℕ) : ℝ), (0 : ℝ)) (z i) (w i)) ≤ W.toAffineSubspace := by
    apply affineSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    simp [W, OMA.S_mo_195905.lift]
  rw [hspan] at hle
  have hmem : (Pi.single 1 1 : Fin 4 → ℝ) ∈ W.toAffineSubspace := hle (AffineSubspace.mem_top _ _ _)
  simp [W] at hmem

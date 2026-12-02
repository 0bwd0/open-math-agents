import OMAStatements.S_mo_279406
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279406.main := by
  intro n hn
  let U : WeierstrassCurve (MvPolynomial (Fin 5) ℤ) :=
    ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩
  refine ⟨⟨U.Φ n, U.ΨSq n, fun K _ W => ?_⟩, fun K _ W => ?_⟩
  · have hW : U.map (MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]) = W := by
      ext <;> simp [U, WeierstrassCurve.map]
    rw [← WeierstrassCurve.map_Φ, ← WeierstrassCurve.map_ΨSq, hW]; exact ⟨rfl, rfl⟩
  · refine ⟨by simp [WeierstrassCurve.natDegree_Φ], WeierstrassCurve.leadingCoeff_Φ _ _, fun h => ?_⟩
    have h' : ((n : ℤ) : K) ≠ 0 := by exact_mod_cast h
    refine ⟨?_, ?_⟩
    · rw [WeierstrassCurve.natDegree_ΨSq _ h']; simp
    · rw [WeierstrassCurve.leadingCoeff_ΨSq _ h']; push_cast; rfl

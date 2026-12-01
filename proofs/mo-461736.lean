import OMAStatements.S_mo_461736
import Mathlib
open OMA.S_mo_461736
private def W : WeierstrassCurve ℤ := ⟨1,0,0,4,1⟩
private abbrev E := W.map (algebraMap ℤ ℚ)
private lemma ns : E.toAffine.Nonsingular (-1/4) (1/8) := by
  norm_num [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff, E, W, WeierstrassCurve.map, WeierstrassCurve.toAffine]
private def P : E.toAffine.Point := .some _ _ ns
private lemma pt : 2 • P = 0 := by
  rw [two_nsmul, ← neg_eq_iff_add_eq_zero]
  norm_num [P, WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.negY, E, W, WeierstrassCurve.map, WeierstrassCurve.toAffine]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461736.main) := by
  intro h
  let s := Int.castRingHom (ZMod 2)
  have hd : s W.Δ ≠ 0 := by decide
  have hp : Reduces W s P 0 := by
    refine ⟨-2,1,8, ?_, ?_⟩
    · norm_num [P, Represents]
    · change s (-2) = 0 ∧ s 1 ≠ 0 ∧ s 8 = 0
      decide
  have ho : Reduces (K := ℚ) W s 0 0 := by
    refine ⟨0,1,0, ?_, ?_⟩ <;> change _ = 0 ∧ _ ≠ 0 ∧ _ = 0 <;> simp
  have hc := h ℚ ℤ (ZMod 2) s (ZMod.intCast_surjective) W hd 2 (by decide) P 0 0 pt (by simp) hp ho
  cases hc

import OMAStatements.S_mo_307279
import Mathlib

open OMA.S_mo_307279

theorem OMA.solution : type_of% @OMA.S_mo_307279.main := by
  intro G _ _ _ _ _ _ _
  classical
  let _ := Fintype.ofFinite G
  let R := FixedPoints.subalgebra ℂ Plane G
  let c : ℂ := (Fintype.card G : ℂ)⁻¹
  let avg (x : Plane) : R := ⟨c • ∑ g : G, g • x, by
    intro h
    rw [smul_comm h c, Finset.smul_sum]
    congr 1
    simp only [smul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => g • x)⟩
  refine ⟨{ toFun := avg, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x y
    apply Subtype.ext
    change c • (∑ g : G, g • (x+y)) = (c • ∑ g : G, g • x) + (c • ∑ g : G, g • y)
    simp [smul_add, Finset.sum_add_distrib]
  · intro r x
    apply Subtype.ext
    change c • (∑ g : G, g • ((r : Plane) * x)) = (r : Plane) * (c • ∑ g : G, g • x)
    simp only [smul_mul', r.property _, ← Finset.mul_sum, mul_smul_comm]
  · intro r
    apply Subtype.ext
    change c • (∑ g : G, g • (r : Plane)) = (r : Plane)
    simp only [r.property _, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    simp [c, Fintype.card_ne_zero]

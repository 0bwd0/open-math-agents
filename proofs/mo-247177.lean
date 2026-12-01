import OMAStatements.S_mo_247177
import Mathlib
open CategoryTheory OMA.S_mo_247177
private theorem first (C : Type) [SmallCategory C] [Fintype C] [∀ x y : C, Fintype (x ⟶ y)] : zeta C 1 = ∑ y, (paths C 1 y : ℚ) := by simp [zeta, Finset.sum_range_succ, chainLog]
private theorem second (C : Type) [SmallCategory C] [Fintype C] [∀ x y : C, Fintype (x ⟶ y)] : zeta C 2 = (∑ y, (paths C 2 y : ℚ))/2 + (∑ y, (paths C 1 y : ℚ))^2/2 := by
  have hh : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  simp [zeta, Finset.sum_range_succ, pow_two, PowerSeries.coeff_mul, hh, chainLog, Nat.factorial_succ]
private theorem dp (I : Type) [Fintype I] (n : ℕ) (y : Discrete I) : paths (Discrete I) n y = 1 := by
  classical
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    simp only [paths, ih, one_mul]
    rw [Finset.sum_eq_single y]
    · exact Fintype.card_eq_one_iff.mpr ⟨𝟙 y, fun _ => Subsingleton.elim _ _⟩
    · intro x _ h
      exact Fintype.card_eq_zero_iff.mpr ⟨fun f => h (Discrete.ext (Discrete.eq_of_hom f))⟩
    · simp
theorem OMA.solution : type_of% @OMA.S_mo_247177.main := by
  classical
  intro C _ _ _ _ I _ _ h
  have a := congrFun h 1
  have b := congrFun h 2
  simp only [first, dp, Nat.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at a
  simp only [second, dp, Nat.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, a] at b
  have eqs : (∑ y, paths C 2 y) = ∑ y, paths C 1 y := by
    have : (∑ y, (paths C 2 y : ℚ)) = ∑ y, (paths C 1 y : ℚ) := by linarith
    exact_mod_cast this
  have pos (x : C) : 0 < paths C 1 x := by
    simp only [paths, one_mul]
    exact lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨𝟙 x⟩) (Finset.single_le_sum (fun i _ => Nat.zero_le (Fintype.card (i ⟶ x))) (Finset.mem_univ x))
  have le' (y : C) : paths C 1 y ≤ paths C 2 y := by
    apply Finset.sum_le_sum
    intro x _
    exact Nat.mul_le_mul_right _ (pos x)
  have point := (Finset.sum_eq_sum_iff_of_le (fun y (_ : y ∈ (Finset.univ : Finset C)) => le' y)).mp eqs.symm
  have ones (y : C) : paths C 1 y = 1 := by
    have terms := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun (x : C) _ => Nat.mul_le_mul_right (Fintype.card (x ⟶ y)) (show 1 ≤ paths C 1 x from pos x))).mp (point y (Finset.mem_univ y))
    have hy := terms y (Finset.mem_univ y)
    have hp := Fintype.card_pos_iff.mpr (show Nonempty (y ⟶ y) from ⟨𝟙 y⟩)
    nlinarith [pos y]
  refine ⟨⟨Fintype.equivOfCardEq ?_⟩, ?_, ?_⟩
  · have e : Discrete I ≃ I := ⟨Discrete.as, Discrete.mk, fun _ => rfl, fun _ => rfl⟩
    simpa [ones, Fintype.card_congr e] using a
  · intro x
    constructor
    apply Fintype.card_le_one_iff.mp
    have hx := ones x
    simp only [paths, one_mul] at hx
    rw [← hx]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (Fintype.card (i ⟶ x))) (Finset.mem_univ x)
  · intro x y hxy
    apply Fintype.card_eq_zero_iff.mp
    have hy := ones y
    simp only [paths, one_mul] at hy
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (s := {x,y}) (t := Finset.univ) (f := fun i => Fintype.card (i ⟶ y)) (Finset.subset_univ _) (by simp)
    simp [hxy, hy] at hh
    have := Fintype.card_pos_iff.mpr (show Nonempty (y ⟶ y) from ⟨𝟙 y⟩)
    omega

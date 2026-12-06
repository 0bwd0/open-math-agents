import OMAReductions.R_oeis_a167161_R1

-- Proof of oeis-a167161.R1.H1
-- Credit: @walterreade

namespace OMA.P_oeis_a167161_R1_H1

open OMA.S_oeis_a167161

private lemma step_injective (n : ℕ) (f : ℕ → ℕ) (hf : Function.Injective f) :
    Function.Injective (step n f) := by
  intro i j hij
  unfold step at hij
  split_ifs at hij <;> have h := hf hij <;> omega

private lemma arr_injective (m : ℕ) : Function.Injective (arr m) := by
  induction m with
  | zero => exact Function.injective_id
  | succ m ih => exact step_injective m (arr m) ih

private lemma arr_eq_of_le {i m : ℕ} (h : i ≤ m) : arr m i = arr i i := by
  induction m with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hle : i ≤ m := Nat.lt_succ_iff.mp hlt
      change step m (arr m) i = arr i i
      unfold step
      rw [if_pos hle]
      exact ih hle

end OMA.P_oeis_a167161_R1_H1

theorem OMA.solution : OMA.R_oeis_a167161_R1.H1 := by
  intro i j hij
  have hi : OMA.S_oeis_a167161.a i = OMA.S_oeis_a167161.arr (max i j) i :=
    (OMA.P_oeis_a167161_R1_H1.arr_eq_of_le (le_max_left i j)).symm
  have hj : OMA.S_oeis_a167161.a j = OMA.S_oeis_a167161.arr (max i j) j :=
    (OMA.P_oeis_a167161_R1_H1.arr_eq_of_le (le_max_right i j)).symm
  exact OMA.P_oeis_a167161_R1_H1.arr_injective (max i j) (hi.symm.trans (hij.trans hj))

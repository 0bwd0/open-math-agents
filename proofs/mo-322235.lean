import OMAStatements.S_mo_322235
import Mathlib

theorem OMA.chooseA (r : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * Ring.choose r (m + 1) = Ring.choose r m * (r - m) := by
  have h := Ring.choose_smul_choose r (Nat.le_succ m)
  simp only [Nat.succ_eq_add_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
    Ring.choose_one_right, nsmul_eq_mul] at h
  push_cast at h
  exact h

theorem OMA.chooseH (k : ℕ) : ∀ x : ℝ,
    ∑ j ∈ Finset.range (k + 1), Ring.choose (x - ((j : ℝ) + 1)) (k - j) = Ring.choose x k := by
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [Finset.sum_range_succ']
    have h1 : ∑ j ∈ Finset.range (k + 1),
        Ring.choose (x - (((j + 1 : ℕ) : ℝ) + 1)) (k + 1 - (j + 1)) =
        ∑ j ∈ Finset.range (k + 1), Ring.choose ((x - 1) - ((j : ℝ) + 1)) (k - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_add_right]
      congr 1
      push_cast; ring
    rw [h1, ih (x - 1)]
    have h2 := Ring.choose_succ_succ (x - 1) k
    rw [sub_add_cancel] at h2
    rw [h2]
    simp

noncomputable def OMA.Gk (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (1 / ((j : ℝ) + 1)) * Ring.choose (x - ((j : ℝ) + 1)) (k - (j + 1))

theorem OMA.Gk_succ (k : ℕ) (x : ℝ) :
    OMA.Gk (k + 1) x * ((k : ℝ) + 1) = OMA.Gk k x * (x - k) + Ring.choose x k := by
  rw [← OMA.chooseH k x]
  unfold OMA.Gk
  simp only [Nat.add_sub_add_right]
  rw [Finset.sum_mul, Finset.sum_mul, ← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ]
  simp only [Nat.sub_self, Ring.choose_zero_right]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [show 1 / ((k : ℝ) + 1) * 1 * ((k : ℝ) + 1) - 1 = 0 by field_simp; ring, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < k := Finset.mem_range.mp hj
  obtain ⟨m, rfl⟩ : ∃ m, k = j + 1 + m := ⟨k - (j + 1), by omega⟩
  have e1 : j + 1 + m - j = m + 1 := by omega
  have e2 : j + 1 + m - (j + 1) = m := by omega
  rw [e1, e2]
  have hA := OMA.chooseA (x - ((j : ℝ) + 1)) m
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  have : Ring.choose (x - ((j : ℝ) + 1)) m * (x - ((j : ℝ) + 1 + m)) =
      ((m : ℝ) + 1) * Ring.choose (x - ((j : ℝ) + 1)) (m + 1) := by
    rw [hA]; ring
  rw [mul_assoc (1 / ((j : ℝ) + 1)) (Ring.choose _ m), this]
  field_simp
  ring

theorem OMA.chooseDeriv (k : ℕ) : ∀ x : ℝ,
    HasDerivAt (fun y : ℝ => Ring.choose y k) (OMA.Gk k x) x := by
  induction k with
  | zero =>
    intro x
    simp only [Ring.choose_zero_right, OMA.Gk, Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const x 1
  | succ k ih =>
    intro x
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hf : (fun y : ℝ => Ring.choose y (k + 1)) =
        fun y => Ring.choose y k * (y - k) / ((k : ℝ) + 1) := by
      funext y
      rw [← OMA.chooseA y k]
      field_simp
    rw [hf]
    have h := ((ih x).mul ((hasDerivAt_id x).sub_const (k : ℝ))).div_const ((k : ℝ) + 1)
    have e : OMA.Gk (k + 1) x = (OMA.Gk k x * (id x - k) + Ring.choose x k * 1) / ((k : ℝ) + 1) := by
      rw [eq_div_iff hk, OMA.Gk_succ]
      simp
    rw [e]
    exact h

theorem OMA.solution : type_of% @OMA.S_mo_322235.main := by
  intro k x
  rw [(OMA.chooseDeriv k x).deriv, OMA.Gk, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm 1 j]
  push_cast
  ring_nf

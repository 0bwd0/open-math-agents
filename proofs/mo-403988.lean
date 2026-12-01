import OMAStatements.S_mo_403988

namespace OMA

open Matrix

private abbrev SL3 := Matrix.SpecialLinearGroup (Fin 3) ℤ

private noncomputable def vnorm (v : Fin 3 → ℝ) : ℝ :=
  max |v 0| (max |v 1| |v 2|)

private noncomputable def rowVec (x : SL3) : Fin 3 → ℝ :=
  fun j => (x.1 0 j : ℝ)

private noncomputable def colInvVec (x : SL3) : Fin 3 → ℝ :=
  fun i => ((x⁻¹).1 i 0 : ℝ)

private noncomputable def qMap (x : SL3) : ℝ :=
  Real.log (vnorm (rowVec x)) - Real.log (vnorm (colInvVec x))

private lemma vnorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ vnorm v := by
  unfold vnorm
  exact le_trans (abs_nonneg (v 0)) (le_max_left _ _)

private lemma abs_le_vnorm (v : Fin 3 → ℝ) (i : Fin 3) : |v i| ≤ vnorm v := by
  unfold vnorm
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma vnorm_eq_mem (v : Fin 3 → ℝ) :
    |v 0| = vnorm v ∨ |v 1| = vnorm v ∨ |v 2| = vnorm v := by
  unfold vnorm
  rcases max_choice |v 0| (max |v 1| |v 2|) with h | h
  · left; exact h.symm
  · right
    rcases max_choice |v 1| |v 2| with h1 | h2
    · left; exact (h.trans h1).symm
    · right; exact (h.trans h2).symm

private lemma rowVec_vnorm_ge_one (x : SL3) : 1 ≤ vnorm (rowVec x) := by
  have hmul : (x.1 * (x⁻¹).1) 0 0 = 1 :=
    congrFun (congrFun (congrArg Subtype.val (mul_inv_cancel x)) 0) 0
  have hsum : ∑ j : Fin 3, x.1 0 j * (x⁻¹).1 j 0 = 1 := by
    simpa [Matrix.mul_apply] using hmul
  by_contra hlt
  push Not at hlt
  have hzero : ∀ j : Fin 3, x.1 0 j = 0 := by
    intro j
    have hj : |(x.1 0 j : ℝ)| < 1 := lt_of_le_of_lt (abs_le_vnorm (rowVec x) j) hlt
    by_contra hne
    have h1 : (1 : ℤ) ≤ |x.1 0 j| := Int.one_le_abs hne
    have h1r : (1 : ℝ) ≤ |(x.1 0 j : ℝ)| := by exact_mod_cast h1
    linarith
  simp [hzero] at hsum

private lemma colInvVec_vnorm_ge_one (x : SL3) : 1 ≤ vnorm (colInvVec x) := by
  have hmul : (x.1 * (x⁻¹).1) 0 0 = 1 :=
    congrFun (congrFun (congrArg Subtype.val (mul_inv_cancel x)) 0) 0
  have hsum : ∑ j : Fin 3, x.1 0 j * (x⁻¹).1 j 0 = 1 := by
    simpa [Matrix.mul_apply] using hmul
  by_contra hlt
  push Not at hlt
  have hzero : ∀ j : Fin 3, (x⁻¹).1 j 0 = 0 := by
    intro j
    have hj : |((x⁻¹).1 j 0 : ℝ)| < 1 := lt_of_le_of_lt (abs_le_vnorm (colInvVec x) j) hlt
    by_contra hne
    have h1 : (1 : ℤ) ≤ |(x⁻¹).1 j 0| := Int.one_le_abs hne
    have h1r : (1 : ℝ) ≤ |((x⁻¹).1 j 0 : ℝ)| := by exact_mod_cast h1
    linarith
  simp [hzero] at hsum

private noncomputable def matBound (M : Matrix (Fin 3) (Fin 3) ℤ) : ℝ :=
  1 + ∑ i : Fin 3, ∑ j : Fin 3, |(M i j : ℝ)|

private lemma one_le_matBound (M : Matrix (Fin 3) (Fin 3) ℤ) : 1 ≤ matBound M := by
  unfold matBound
  have hs : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |(M i j : ℝ)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

private lemma rowVec_mul (x h : SL3) (j : Fin 3) :
    rowVec (x * h) j = ∑ k : Fin 3, rowVec x k * (h.1 k j : ℝ) := by
  simp only [rowVec, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  push_cast
  rfl

private lemma colInvVec_mul (x h : SL3) (i : Fin 3) :
    colInvVec (x * h) i = ∑ k : Fin 3, ((h⁻¹).1 i k : ℝ) * colInvVec x k := by
  unfold colInvVec
  rw [_root_.mul_inv_rev]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  push_cast
  rfl

private lemma vnorm_rowVec_mul_le (x h : SL3) :
    vnorm (rowVec (x * h)) ≤ vnorm (rowVec x) * matBound h.1 := by
  unfold vnorm
  have hcoord : ∀ j : Fin 3, |rowVec (x * h) j| ≤ vnorm (rowVec x) * matBound h.1 := by
    intro j
    rw [rowVec_mul]
    calc |∑ k : Fin 3, rowVec x k * (h.1 k j : ℝ)|
        ≤ ∑ k : Fin 3, |rowVec x k * (h.1 k j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 3, |rowVec x k| * |(h.1 k j : ℝ)| := by
          refine Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ ≤ ∑ k : Fin 3, vnorm (rowVec x) * |(h.1 k j : ℝ)| := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_right (abs_le_vnorm (rowVec x) k) (abs_nonneg _)
      _ = vnorm (rowVec x) * (∑ k : Fin 3, |(h.1 k j : ℝ)|) := by
          rw [← Finset.mul_sum]
      _ ≤ vnorm (rowVec x) * matBound h.1 := by
          refine mul_le_mul_of_nonneg_left ?_ (vnorm_nonneg _)
          have hj : ∑ k : Fin 3, |(h.1 k j : ℝ)| ≤ ∑ i : Fin 3, ∑ b : Fin 3, |(h.1 i b : ℝ)| := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact Finset.single_le_sum (f := fun b : Fin 3 => |(h.1 k b : ℝ)|)
              (fun b _ => abs_nonneg _) (Finset.mem_univ j)
          unfold matBound
          linarith
  exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))

private lemma vnorm_colInvVec_mul_le (x h : SL3) :
    vnorm (colInvVec (x * h)) ≤ matBound (h⁻¹).1 * vnorm (colInvVec x) := by
  unfold vnorm
  have hcoord : ∀ i : Fin 3, |colInvVec (x * h) i| ≤ matBound (h⁻¹).1 * vnorm (colInvVec x) := by
    intro i
    rw [colInvVec_mul]
    calc |∑ k : Fin 3, ((h⁻¹).1 i k : ℝ) * colInvVec x k|
        ≤ ∑ k : Fin 3, |((h⁻¹).1 i k : ℝ) * colInvVec x k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 3, |((h⁻¹).1 i k : ℝ)| * |colInvVec x k| := by
          refine Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ ≤ ∑ k : Fin 3, |((h⁻¹).1 i k : ℝ)| * vnorm (colInvVec x) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_left (abs_le_vnorm (colInvVec x) k) (abs_nonneg _)
      _ = (∑ k : Fin 3, |((h⁻¹).1 i k : ℝ)|) * vnorm (colInvVec x) := by
          rw [← Finset.sum_mul]
      _ ≤ matBound (h⁻¹).1 * vnorm (colInvVec x) := by
          refine mul_le_mul_of_nonneg_right ?_ (vnorm_nonneg _)
          have hi : ∑ k : Fin 3, |((h⁻¹).1 i k : ℝ)| ≤
              ∑ a : Fin 3, ∑ b : Fin 3, |((h⁻¹).1 a b : ℝ)| :=
            Finset.single_le_sum (f := fun a : Fin 3 => ∑ b : Fin 3, |((h⁻¹).1 a b : ℝ)|)
              (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.mem_univ i)
          unfold matBound
          linarith
  exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))

private noncomputable def stepBound (h : SL3) : ℝ :=
  max (matBound h.1) (matBound (h⁻¹).1)

private lemma one_le_stepBound (h : SL3) : 1 ≤ stepBound h :=
  le_trans (one_le_matBound h.1) (le_max_left _ _)

private lemma qMap_mul_step_bound (x h : SL3) :
    |qMap (x * h) - qMap x| ≤ 2 * Real.log (stepBound h) := by
  have hB : 1 ≤ stepBound h := one_le_stepBound h
  have hB_pos : 0 < stepBound h := lt_of_lt_of_le zero_lt_one hB
  have hrx : 0 < vnorm (rowVec x) := lt_of_lt_of_le zero_lt_one (rowVec_vnorm_ge_one x)
  have hrxh : 0 < vnorm (rowVec (x * h)) := lt_of_lt_of_le zero_lt_one (rowVec_vnorm_ge_one (x * h))
  have hcx : 0 < vnorm (colInvVec x) := lt_of_lt_of_le zero_lt_one (colInvVec_vnorm_ge_one x)
  have hcxh : 0 < vnorm (colInvVec (x * h)) := lt_of_lt_of_le zero_lt_one (colInvVec_vnorm_ge_one (x * h))
  have hr1 : vnorm (rowVec (x * h)) ≤ vnorm (rowVec x) * stepBound h :=
    le_trans (vnorm_rowVec_mul_le x h)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (vnorm_nonneg _))
  have hr2 : vnorm (rowVec x) ≤ vnorm (rowVec (x * h)) * stepBound h := by
    have hinv := vnorm_rowVec_mul_le (x * h) h⁻¹
    rw [mul_inv_cancel_right] at hinv
    have hb : matBound (h⁻¹).1 ≤ stepBound h := le_max_right _ _
    exact le_trans hinv (mul_le_mul_of_nonneg_left hb (vnorm_nonneg _))
  have hc1 : vnorm (colInvVec (x * h)) ≤ stepBound h * vnorm (colInvVec x) :=
    le_trans (vnorm_colInvVec_mul_le x h)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (vnorm_nonneg _))
  have hc2 : vnorm (colInvVec x) ≤ stepBound h * vnorm (colInvVec (x * h)) := by
    have hinv := vnorm_colInvVec_mul_le (x * h) h⁻¹
    rw [mul_inv_cancel_right, inv_inv] at hinv
    have hb : matBound h.1 ≤ stepBound h := le_max_left _ _
    exact le_trans hinv (mul_le_mul_of_nonneg_right hb (vnorm_nonneg _))
  have hl1 : |Real.log (vnorm (rowVec (x * h))) - Real.log (vnorm (rowVec x))| ≤
      Real.log (stepBound h) := by
    rw [abs_sub_le_iff]
    constructor
    · have := Real.log_le_log hrxh hr1
      rw [Real.log_mul hrx.ne' hB_pos.ne'] at this
      linarith
    · have := Real.log_le_log hrx hr2
      rw [Real.log_mul hrxh.ne' hB_pos.ne'] at this
      linarith
  have hl2 : |Real.log (vnorm (colInvVec (x * h))) - Real.log (vnorm (colInvVec x))| ≤
      Real.log (stepBound h) := by
    rw [abs_sub_le_iff]
    constructor
    · have := Real.log_le_log hcxh hc1
      rw [Real.log_mul hB_pos.ne' hcx.ne'] at this
      linarith
    · have := Real.log_le_log hcx hc2
      rw [Real.log_mul hB_pos.ne' hcxh.ne'] at this
      linarith
  unfold qMap
  calc |(Real.log (vnorm (rowVec (x * h))) - Real.log (vnorm (colInvVec (x * h)))) -
          (Real.log (vnorm (rowVec x)) - Real.log (vnorm (colInvVec x)))|
      = |(Real.log (vnorm (rowVec (x * h))) - Real.log (vnorm (rowVec x))) -
          (Real.log (vnorm (colInvVec (x * h))) - Real.log (vnorm (colInvVec x)))| := by
        ring_nf
    _ ≤ |Real.log (vnorm (rowVec (x * h))) - Real.log (vnorm (rowVec x))| +
          |Real.log (vnorm (colInvVec (x * h))) - Real.log (vnorm (colInvVec x))| :=
        abs_sub _ _
    _ ≤ Real.log (stepBound h) + Real.log (stepBound h) := add_le_add hl1 hl2
    _ = 2 * Real.log (stepBound h) := by ring

private def matA : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![100, 10, 1], ![10, 1, 0], ![-1, 0, 0]]

private def matAInv : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, 0, -1], ![0, 1, 10], ![1, -10, 0]]

private def matP0 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

private def matP1 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]]

private def matP2 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]]

private def slA (k : Fin 3) : SL3 :=
  match k with
  | 0 => ⟨matP0 * matA, by decide⟩
  | 1 => ⟨matP1 * matA, by decide⟩
  | 2 => ⟨matP2 * matA, by decide⟩

private def slAInv (k : Fin 3) : SL3 :=
  match k with
  | 0 => ⟨matAInv * matP0ᵀ, by decide⟩
  | 1 => ⟨matAInv * matP1ᵀ, by decide⟩
  | 2 => ⟨matAInv * matP2ᵀ, by decide⟩

private def slB (k : Fin 3) : SL3 :=
  match k with
  | 0 => ⟨matP0 * matAInvᵀ, by decide⟩
  | 1 => ⟨matP1 * matAInvᵀ, by decide⟩
  | 2 => ⟨matP2 * matAInvᵀ, by decide⟩

private def slBInv (k : Fin 3) : SL3 :=
  match k with
  | 0 => ⟨matAᵀ * matP0ᵀ, by decide⟩
  | 1 => ⟨matAᵀ * matP1ᵀ, by decide⟩
  | 2 => ⟨matAᵀ * matP2ᵀ, by decide⟩

private lemma slA_inv (k : Fin 3) : (slA k)⁻¹ = slAInv k := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  fin_cases k <;> decide

private lemma slB_inv (k : Fin 3) : (slB k)⁻¹ = slBInv k := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  fin_cases k <;> decide

private lemma abs_sub_add_lower (a b c : ℝ) : |a| - |b| - |c| ≤ |a + b - c| := by
  have h1 := abs_sub_abs_le_abs_sub (a + b) c
  have h2 := abs_sub_abs_le_abs_add a b
  linarith

private lemma abs_neg_sub_add_lower (a b c : ℝ) : |a| - |b| - |c| ≤ |-a + b - c| := by
  have := abs_sub_add_lower (-a) b c
  simpa [abs_neg] using this

private lemma slA_step_range (x : SL3) (k : Fin 3) (hk : |rowVec x k| = vnorm (rowVec x)) :
    2 < qMap (x * slA k) - qMap x ∧ qMap (x * slA k) - qMap x ≤ 12 := by
  have hrx_pos : 0 < vnorm (rowVec x) := lt_of_lt_of_le zero_lt_one (rowVec_vnorm_ge_one x)
  have hcx_pos : 0 < vnorm (colInvVec x) := lt_of_lt_of_le zero_lt_one (colInvVec_vnorm_ge_one x)
  have hrow_lo : 89 * vnorm (rowVec x) ≤ vnorm (rowVec (x * slA k)) := by
    refine le_trans ?_ (abs_le_vnorm (rowVec (x * slA k)) 0)
    rw [rowVec_mul, Fin.sum_univ_three]
    fin_cases k <;> dsimp at *
    · have h0 : ((slA 0).1 0 0 : ℝ) = 100 := by exact_mod_cast (by decide : (slA 0).1 0 0 = 100)
      have h1 : ((slA 0).1 1 0 : ℝ) = 10 := by exact_mod_cast (by decide : (slA 0).1 1 0 = 10)
      have h2 : ((slA 0).1 2 0 : ℝ) = -1 := by exact_mod_cast (by decide : (slA 0).1 2 0 = -1)
      rw [h0, h1, h2]
      have hlow : |100 * rowVec x 0| - |10 * rowVec x 1| - |rowVec x 2| ≤
          |rowVec x 0 * 100 + rowVec x 1 * 10 + rowVec x 2 * (-1)| := by
        simpa [mul_comm, sub_eq_add_neg] using
          abs_sub_add_lower (100 * rowVec x 0) (10 * rowVec x 1) (rowVec x 2)
      have h100 : |100 * rowVec x 0| = 100 * vnorm (rowVec x) := by
        rw [abs_mul, abs_of_pos (by norm_num), hk]
      have hb1 : |10 * rowVec x 1| ≤ 10 * vnorm (rowVec x) := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [abs_le_vnorm (rowVec x) 1]
      have hb2 : |rowVec x 2| ≤ vnorm (rowVec x) := abs_le_vnorm (rowVec x) 2
      linarith
    · have h0 : ((slA 1).1 0 0 : ℝ) = 10 := by exact_mod_cast (by decide : (slA 1).1 0 0 = 10)
      have h1 : ((slA 1).1 1 0 : ℝ) = -100 := by exact_mod_cast (by decide : (slA 1).1 1 0 = -100)
      have h2 : ((slA 1).1 2 0 : ℝ) = -1 := by exact_mod_cast (by decide : (slA 1).1 2 0 = -1)
      rw [h0, h1, h2]
      have hlow : |100 * rowVec x 1| - |10 * rowVec x 0| - |rowVec x 2| ≤
          |rowVec x 0 * 10 + rowVec x 1 * (-100) + rowVec x 2 * (-1)| := by
        have := abs_neg_sub_add_lower (100 * rowVec x 1) (10 * rowVec x 0) (rowVec x 2)
        simpa [mul_comm, add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using this
      have h100 : |100 * rowVec x 1| = 100 * vnorm (rowVec x) := by
        rw [abs_mul, abs_of_pos (by norm_num), hk]
      have hb0 : |10 * rowVec x 0| ≤ 10 * vnorm (rowVec x) := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [abs_le_vnorm (rowVec x) 0]
      have hb2 : |rowVec x 2| ≤ vnorm (rowVec x) := abs_le_vnorm (rowVec x) 2
      linarith
    · have h0 : ((slA 2).1 0 0 : ℝ) = -1 := by exact_mod_cast (by decide : (slA 2).1 0 0 = -1)
      have h1 : ((slA 2).1 1 0 : ℝ) = 10 := by exact_mod_cast (by decide : (slA 2).1 1 0 = 10)
      have h2 : ((slA 2).1 2 0 : ℝ) = -100 := by exact_mod_cast (by decide : (slA 2).1 2 0 = -100)
      rw [h0, h1, h2]
      have hlow : |100 * rowVec x 2| - |10 * rowVec x 1| - |rowVec x 0| ≤
          |rowVec x 0 * (-1) + rowVec x 1 * 10 + rowVec x 2 * (-100)| := by
        have := abs_neg_sub_add_lower (100 * rowVec x 2) (10 * rowVec x 1) (rowVec x 0)
        simpa [mul_comm, add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using this
      have h100 : |100 * rowVec x 2| = 100 * vnorm (rowVec x) := by
        rw [abs_mul, abs_of_pos (by norm_num), hk]
      have hb1 : |10 * rowVec x 1| ≤ 10 * vnorm (rowVec x) := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [abs_le_vnorm (rowVec x) 1]
      have hb0 : |rowVec x 0| ≤ vnorm (rowVec x) := abs_le_vnorm (rowVec x) 0
      linarith
  have hcol_hi : vnorm (colInvVec (x * slA k)) ≤ 11 * vnorm (colInvVec x) := by
    have hcoord : ∀ i : Fin 3, |colInvVec (x * slA k) i| ≤ 11 * vnorm (colInvVec x) := by
      intro i
      rw [colInvVec_mul, slA_inv]
      calc |∑ j : Fin 3, ((slAInv k).1 i j : ℝ) * colInvVec x j|
          ≤ ∑ j : Fin 3, |((slAInv k).1 i j : ℝ) * colInvVec x j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin 3, |((slAInv k).1 i j : ℝ)| * |colInvVec x j| := by
            refine Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j : Fin 3, |((slAInv k).1 i j : ℝ)| * vnorm (colInvVec x) := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (abs_le_vnorm (colInvVec x) j) (abs_nonneg _)
        _ = (∑ j : Fin 3, |((slAInv k).1 i j : ℝ)|) * vnorm (colInvVec x) := by
            rw [← Finset.sum_mul]
        _ ≤ 11 * vnorm (colInvVec x) := by
            refine mul_le_mul_of_nonneg_right ?_ (vnorm_nonneg _)
            have hrs : ∑ j : Fin 3, |(slAInv k).1 i j| ≤ 11 := by
              fin_cases k <;> fin_cases i <;> decide
            have hrsR : ((∑ j : Fin 3, |(slAInv k).1 i j| : ℤ) : ℝ) ≤ (11 : ℤ) := by
              exact_mod_cast hrs
            push_cast at hrsR
            exact hrsR
    unfold vnorm
    exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
  have hlog_row : Real.log 89 + Real.log (vnorm (rowVec x)) ≤ Real.log (vnorm (rowVec (x * slA k))) := by
    rw [← Real.log_mul (by norm_num) hrx_pos.ne']
    exact Real.log_le_log (by positivity) hrow_lo
  have hlog_col : Real.log (vnorm (colInvVec (x * slA k))) ≤
      Real.log 11 + Real.log (vnorm (colInvVec x)) := by
    rw [← Real.log_mul (by norm_num) hcx_pos.ne']
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (colInvVec_vnorm_ge_one _)) hcol_hi
  have hexp2 : Real.exp 2 < (89 : ℝ) / 11 := by
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  have h2_lt : 2 < Real.log 89 - Real.log 11 := by
    have := Real.log_lt_log (Real.exp_pos 2) hexp2
    rw [Real.log_exp, Real.log_div (by norm_num) (by norm_num)] at this
    exact this
  have hsb : stepBound (slA k) ≤ 125 := by
    have hbound_int : ∀ M : Matrix (Fin 3) (Fin 3) ℤ,
        (1 + ∑ i : Fin 3, ∑ j : Fin 3, |M i j| ≤ 125) → matBound M ≤ 125 := by
      intro M hM
      unfold matBound
      have hr : ((1 + ∑ i : Fin 3, ∑ j : Fin 3, |M i j| : ℤ) : ℝ) ≤ (125 : ℤ) := by
        exact_mod_cast hM
      push_cast at hr
      exact hr
    unfold stepBound
    refine max_le (hbound_int _ ?_) ?_
    · fin_cases k <;> decide
    · rw [slA_inv]
      refine hbound_int _ ?_
      fin_cases k <;> decide
  have hstep_le : 2 * Real.log (stepBound (slA k)) ≤ 12 := by
    have h1 : Real.log (stepBound (slA k)) ≤ Real.log 125 :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_stepBound _)) hsb
    have hexp12 : (15625 : ℝ) < Real.exp 12 := by
      have he : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h12 : Real.exp 12 = (Real.exp 1) ^ 12 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h12]
      have hp : (2.7 : ℝ) ^ 12 < (Real.exp 1) ^ 12 := by gcongr
      norm_num at hp ⊢
      linarith
    have hlog125 : 2 * Real.log 125 < 12 := by
      have := Real.log_lt_log (by norm_num) hexp12
      rw [Real.log_exp] at this
      have hsq : Real.log (15625 : ℝ) = 2 * Real.log 125 := by
        have h15 : (15625 : ℝ) = (125 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h15, Real.log_pow]; norm_num
      linarith
    linarith
  have hq_up : qMap (x * slA k) - qMap x ≤ 12 := by
    have := le_trans (le_abs_self _) (qMap_mul_step_bound x (slA k))
    linarith
  have hq_lo : 2 < qMap (x * slA k) - qMap x := by
    unfold qMap
    linarith
  exact ⟨hq_lo, hq_up⟩

private lemma slB_step_range (x : SL3) (k : Fin 3) (hk : |colInvVec x k| = vnorm (colInvVec x)) :
    -12 ≤ qMap (x * slB k) - qMap x ∧ qMap (x * slB k) - qMap x < -2 := by
  have hrx_pos : 0 < vnorm (rowVec x) := lt_of_lt_of_le zero_lt_one (rowVec_vnorm_ge_one x)
  have hcx_pos : 0 < vnorm (colInvVec x) := lt_of_lt_of_le zero_lt_one (colInvVec_vnorm_ge_one x)
  have hcol_lo : 89 * vnorm (colInvVec x) ≤ vnorm (colInvVec (x * slB k)) := by
    refine le_trans ?_ (abs_le_vnorm (colInvVec (x * slB k)) 0)
    rw [colInvVec_mul, slB_inv, Fin.sum_univ_three]
    fin_cases k <;> dsimp at *
    · have h0 : ((slBInv 0).1 0 0 : ℝ) = 100 := by exact_mod_cast (by decide : (slBInv 0).1 0 0 = 100)
      have h1 : ((slBInv 0).1 0 1 : ℝ) = 10 := by exact_mod_cast (by decide : (slBInv 0).1 0 1 = 10)
      have h2 : ((slBInv 0).1 0 2 : ℝ) = -1 := by exact_mod_cast (by decide : (slBInv 0).1 0 2 = -1)
      rw [h0, h1, h2]
      have hlow : |100 * colInvVec x 0| - |10 * colInvVec x 1| - |colInvVec x 2| ≤
          |100 * colInvVec x 0 + 10 * colInvVec x 1 + (-1) * colInvVec x 2| := by
        simpa [sub_eq_add_neg] using
          abs_sub_add_lower (100 * colInvVec x 0) (10 * colInvVec x 1) (colInvVec x 2)
      have h100 : |100 * colInvVec x 0| = 100 * vnorm (colInvVec x) := by
        rw [abs_mul, abs_of_pos (by norm_num), hk]
      have hb1 : |10 * colInvVec x 1| ≤ 10 * vnorm (colInvVec x) := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [abs_le_vnorm (colInvVec x) 1]
      have hb2 : |colInvVec x 2| ≤ vnorm (colInvVec x) := abs_le_vnorm (colInvVec x) 2
      linarith
    · have h0 : ((slBInv 1).1 0 0 : ℝ) = 10 := by exact_mod_cast (by decide : (slBInv 1).1 0 0 = 10)
      have h1 : ((slBInv 1).1 0 1 : ℝ) = -100 := by exact_mod_cast (by decide : (slBInv 1).1 0 1 = -100)
      have h2 : ((slBInv 1).1 0 2 : ℝ) = -1 := by exact_mod_cast (by decide : (slBInv 1).1 0 2 = -1)
      rw [h0, h1, h2]
      have hlow : |100 * colInvVec x 1| - |10 * colInvVec x 0| - |colInvVec x 2| ≤
          |10 * colInvVec x 0 + (-100) * colInvVec x 1 + (-1) * colInvVec x 2| := by
        have := abs_neg_sub_add_lower (100 * colInvVec x 1) (10 * colInvVec x 0) (colInvVec x 2)
        simpa [add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using this
      have h100 : |100 * colInvVec x 1| = 100 * vnorm (colInvVec x) := by
        rw [abs_mul, abs_of_pos (by norm_num), hk]
      have hb0 : |10 * colInvVec x 0| ≤ 10 * vnorm (colInvVec x) := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [abs_le_vnorm (colInvVec x) 0]
      have hb2 : |colInvVec x 2| ≤ vnorm (colInvVec x) := abs_le_vnorm (colInvVec x) 2
      linarith
    · have h0 : ((slBInv 2).1 0 0 : ℝ) = -1 := by exact_mod_cast (by decide : (slBInv 2).1 0 0 = -1)
      have h1 : ((slBInv 2).1 0 1 : ℝ) = 10 := by exact_mod_cast (by decide : (slBInv 2).1 0 1 = 10)
      have h2 : ((slBInv 2).1 0 2 : ℝ) = -100 := by exact_mod_cast (by decide : (slBInv 2).1 0 2 = -100)
      rw [h0, h1, h2]
      have hlow : |100 * colInvVec x 2| - |10 * colInvVec x 1| - |colInvVec x 0| ≤
          |(-1) * colInvVec x 0 + 10 * colInvVec x 1 + (-100) * colInvVec x 2| := by
        have := abs_neg_sub_add_lower (100 * colInvVec x 2) (10 * colInvVec x 1) (colInvVec x 0)
        simpa [add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using this
      have h100 : |100 * colInvVec x 2| = 100 * vnorm (colInvVec x) := by
        rw [abs_mul, abs_of_pos (by norm_num), hk]
      have hb1 : |10 * colInvVec x 1| ≤ 10 * vnorm (colInvVec x) := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [abs_le_vnorm (colInvVec x) 1]
      have hb0 : |colInvVec x 0| ≤ vnorm (colInvVec x) := abs_le_vnorm (colInvVec x) 0
      linarith
  have hrow_hi : vnorm (rowVec (x * slB k)) ≤ 11 * vnorm (rowVec x) := by
    have hcoord : ∀ j : Fin 3, |rowVec (x * slB k) j| ≤ 11 * vnorm (rowVec x) := by
      intro j
      rw [rowVec_mul]
      calc |∑ i : Fin 3, rowVec x i * ((slB k).1 i j : ℝ)|
          ≤ ∑ i : Fin 3, |rowVec x i * ((slB k).1 i j : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin 3, |rowVec x i| * |((slB k).1 i j : ℝ)| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i : Fin 3, vnorm (rowVec x) * |((slB k).1 i j : ℝ)| := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (abs_le_vnorm (rowVec x) i) (abs_nonneg _)
        _ = vnorm (rowVec x) * (∑ i : Fin 3, |((slB k).1 i j : ℝ)|) := by
            rw [← Finset.mul_sum]
        _ ≤ vnorm (rowVec x) * 11 := by
            refine mul_le_mul_of_nonneg_left ?_ (vnorm_nonneg _)
            have hcs : ∑ i : Fin 3, |(slB k).1 i j| ≤ 11 := by
              fin_cases k <;> fin_cases j <;> decide
            have hcsR : ((∑ i : Fin 3, |(slB k).1 i j| : ℤ) : ℝ) ≤ (11 : ℤ) := by
              exact_mod_cast hcs
            push_cast at hcsR
            exact hcsR
        _ = 11 * vnorm (rowVec x) := by ring
    unfold vnorm
    exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
  have hlog_col : Real.log 89 + Real.log (vnorm (colInvVec x)) ≤
      Real.log (vnorm (colInvVec (x * slB k))) := by
    rw [← Real.log_mul (by norm_num) hcx_pos.ne']
    exact Real.log_le_log (by positivity) hcol_lo
  have hlog_row : Real.log (vnorm (rowVec (x * slB k))) ≤
      Real.log 11 + Real.log (vnorm (rowVec x)) := by
    rw [← Real.log_mul (by norm_num) hrx_pos.ne']
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (rowVec_vnorm_ge_one _)) hrow_hi
  have hexp2 : Real.exp 2 < (89 : ℝ) / 11 := by
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  have h2_lt : 2 < Real.log 89 - Real.log 11 := by
    have := Real.log_lt_log (Real.exp_pos 2) hexp2
    rw [Real.log_exp, Real.log_div (by norm_num) (by norm_num)] at this
    exact this
  have hsb : stepBound (slB k) ≤ 125 := by
    have hbound_int : ∀ M : Matrix (Fin 3) (Fin 3) ℤ,
        (1 + ∑ i : Fin 3, ∑ j : Fin 3, |M i j| ≤ 125) → matBound M ≤ 125 := by
      intro M hM
      unfold matBound
      have hr : ((1 + ∑ i : Fin 3, ∑ j : Fin 3, |M i j| : ℤ) : ℝ) ≤ (125 : ℤ) := by
        exact_mod_cast hM
      push_cast at hr
      exact hr
    unfold stepBound
    refine max_le (hbound_int _ ?_) ?_
    · fin_cases k <;> decide
    · rw [slB_inv]
      refine hbound_int _ ?_
      fin_cases k <;> decide
  have hstep_le : 2 * Real.log (stepBound (slB k)) ≤ 12 := by
    have h1 : Real.log (stepBound (slB k)) ≤ Real.log 125 :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_stepBound _)) hsb
    have hexp12 : (15625 : ℝ) < Real.exp 12 := by
      have he : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h12 : Real.exp 12 = (Real.exp 1) ^ 12 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h12]
      have hp : (2.7 : ℝ) ^ 12 < (Real.exp 1) ^ 12 := by gcongr
      norm_num at hp ⊢
      linarith
    have hlog125 : 2 * Real.log 125 < 12 := by
      have := Real.log_lt_log (by norm_num) hexp12
      rw [Real.log_exp] at this
      have hsq : Real.log (15625 : ℝ) = 2 * Real.log 125 := by
        have h15 : (15625 : ℝ) = (125 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h15, Real.log_pow]; norm_num
      linarith
    linarith
  have hq_lo : -12 ≤ qMap (x * slB k) - qMap x := by
    have h2 := neg_le_of_abs_le (qMap_mul_step_bound x (slB k))
    linarith
  have hq_up : qMap (x * slB k) - qMap x < -2 := by
    unfold qMap
    linarith
  exact ⟨hq_lo, hq_up⟩

private lemma walk_to_target (d : MetricSpace SL3)
    (hleft : ∀ g x y : SL3, d.dist (g * x) (g * y) = d.dist x y)
    (D : ℝ) (hDA : ∀ k : Fin 3, d.dist 1 (slA k) ≤ D) (hDB : ∀ k : Fin 3, d.dist 1 (slB k) ≤ D)
    (y : ℝ) :
    ∀ n : ℕ, ∀ x : SL3, |y - qMap x| ≤ 2 * (n : ℝ) + 12 →
      ∃ z : SL3, d.dist x z ≤ (n : ℝ) * D ∧ |y - qMap z| < 13 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    refine ⟨x, ?_, ?_⟩
    · simp
    · simp only [Nat.cast_zero, mul_zero, zero_add] at hx
      linarith
  | succ n ih =>
    intro x hx
    by_cases hnow : |y - qMap x| ≤ 12
    · have hD0 : 0 ≤ D := le_trans (@dist_nonneg _ d.toPseudoMetricSpace 1 (slA 0)) (hDA 0)
      refine ⟨x, ?_, ?_⟩
      · rw [d.dist_self]
        positivity
      · linarith
    · push Not at hnow
      have hpos_or_neg : 12 < y - qMap x ∨ y - qMap x < -12 := by
        rcases lt_or_ge (y - qMap x) 0 with hneg | hpos
        · right; rw [abs_of_neg hneg] at hnow; linarith
        · left; rw [abs_of_nonneg hpos] at hnow; linarith
      rcases hpos_or_neg with hup | hdn
      · have hk_ex : ∃ k : Fin 3, |rowVec x k| = vnorm (rowVec x) := by
          rcases vnorm_eq_mem (rowVec x) with h0 | h1 | h2
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
          · exact ⟨2, h2⟩
        rcases hk_ex with ⟨k, hk⟩
        obtain ⟨hlo, hhi⟩ := slA_step_range x k hk
        have hx' : |y - qMap (x * slA k)| ≤ 2 * (n : ℝ) + 12 := by
          have hy1 : y - qMap x ≤ 2 * ((n : ℝ) + 1) + 12 := by
            have := le_trans (le_abs_self _) hx
            push_cast at this; exact this
          rw [abs_le]
          constructor <;> linarith
        obtain ⟨z, hz_dist, hz_q⟩ := ih (x * slA k) hx'
        refine ⟨z, ?_, hz_q⟩
        have hstep : d.dist x (x * slA k) ≤ D := by
          have := hleft x 1 (slA k)
          rw [mul_one] at this
          rw [this]
          exact hDA k
        calc d.dist x z ≤ d.dist x (x * slA k) + d.dist (x * slA k) z := d.dist_triangle _ _ _
          _ ≤ D + (n : ℝ) * D := add_le_add hstep hz_dist
          _ = ((n + 1 : ℕ) : ℝ) * D := by push_cast; ring
      · have hk_ex : ∃ k : Fin 3, |colInvVec x k| = vnorm (colInvVec x) := by
          rcases vnorm_eq_mem (colInvVec x) with h0 | h1 | h2
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
          · exact ⟨2, h2⟩
        rcases hk_ex with ⟨k, hk⟩
        obtain ⟨hlo, hhi⟩ := slB_step_range x k hk
        have hx' : |y - qMap (x * slB k)| ≤ 2 * (n : ℝ) + 12 := by
          have hy1 : -(2 * ((n : ℝ) + 1) + 12) ≤ y - qMap x := by
            have := neg_le_of_abs_le hx
            push_cast at this; linarith
          rw [abs_le]
          constructor <;> linarith
        obtain ⟨z, hz_dist, hz_q⟩ := ih (x * slB k) hx'
        refine ⟨z, ?_, hz_q⟩
        have hstep : d.dist x (x * slB k) ≤ D := by
          have := hleft x 1 (slB k)
          rw [mul_one] at this
          rw [this]
          exact hDB k
        calc d.dist x z ≤ d.dist x (x * slB k) + d.dist (x * slB k) z := d.dist_triangle _ _ _
          _ ≤ D + (n : ℝ) * D := add_le_add hstep hz_dist
          _ = ((n + 1 : ℕ) : ℝ) * D := by push_cast; ring

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_403988.main := by
  intro d hleft hfin
  refine ⟨OMA.qMap, 13, by norm_num, ?_⟩
  intro R hR
  let ballFin : Finset (Matrix.SpecialLinearGroup (Fin 3) ℤ) := (hfin R).toFinset
  let S1 : ℝ := Finset.sup' (insert 1 ballFin) (Finset.insert_nonempty _ _)
    (fun g => 2 * Real.log (OMA.stepBound g))
  let D : ℝ := max
    (max (d.dist 1 (OMA.slA 0)) (max (d.dist 1 (OMA.slA 1)) (d.dist 1 (OMA.slA 2))))
    (max (d.dist 1 (OMA.slB 0)) (max (d.dist 1 (OMA.slB 1)) (d.dist 1 (OMA.slB 2))))
  let N : ℕ := Nat.ceil (R / 2)
  refine ⟨max (S1 + 1) ((N : ℝ) * D + 1), ?_, ?_⟩
  · have hS1_nonneg : 0 ≤ S1 := by
      have h1mem : (1 : Matrix.SpecialLinearGroup (Fin 3) ℤ) ∈ insert 1 ballFin := Finset.mem_insert_self _ _
      have h0 : 0 ≤ 2 * Real.log (OMA.stepBound (1 : Matrix.SpecialLinearGroup (Fin 3) ℤ)) := by
        have := Real.log_nonneg (OMA.one_le_stepBound (1 : Matrix.SpecialLinearGroup (Fin 3) ℤ))
        linarith
      exact le_trans h0 (Finset.le_sup' (fun g => 2 * Real.log (OMA.stepBound g)) h1mem)
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · intro x
    constructor
    · intro z hz
      let h : Matrix.SpecialLinearGroup (Fin 3) ℤ := x⁻¹ * z
      have hz_eq : z = x * h := by simp [h]
      have hmem : h ∈ insert 1 ballFin := by
        apply Finset.mem_insert_of_mem
        rw [Set.Finite.mem_toFinset]
        show d.dist 1 h ≤ R
        have hd : d.dist 1 h = d.dist x z := by
          have := hleft x 1 h
          rw [mul_one, ← hz_eq] at this
          exact this.symm
        rw [hd]
        exact hz.le
      have hbd : |OMA.qMap z - OMA.qMap x| ≤ S1 := by
        rw [hz_eq]
        exact le_trans (OMA.qMap_mul_step_bound x h)
          (Finset.le_sup' (fun g => 2 * Real.log (OMA.stepBound g)) hmem)
      exact lt_of_le_of_lt hbd (lt_of_lt_of_le (lt_add_one S1) (le_max_left _ _))
    · intro y hy
      have hDA : ∀ k : Fin 3, d.dist 1 (OMA.slA k) ≤ D := by
        intro k
        fin_cases k
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
        · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
      have hDB : ∀ k : Fin 3, d.dist 1 (OMA.slB k) ≤ D := by
        intro k
        fin_cases k
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
        · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
      have hN : R ≤ 2 * (N : ℝ) := by
        have := Nat.le_ceil (R / 2)
        linarith
      have hy_le : |y - OMA.qMap x| ≤ 2 * (N : ℝ) + 12 := by linarith
      obtain ⟨z, hz_dist, hz_q⟩ := OMA.walk_to_target d hleft D hDA hDB y N x hy_le
      refine ⟨z, ?_, hz_q⟩
      exact lt_of_le_of_lt hz_dist (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))

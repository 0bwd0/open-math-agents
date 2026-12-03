import OMAStatements.S_arxiv_2409_03613
import Mathlib

namespace OMA.S_arxiv_2409_03613

private noncomputable def Z {N : ℕ} [NeZero N] (Y : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  ∑ j : ZMod N, Real.exp (cycSum Y i j)

private lemma Z_pos {N : ℕ} [NeZero N] (Y : ZMod N → ℝ) (i : ZMod N) : 0 < Z Y i := by
  refine Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩

private lemma cycSum_self {N : ℕ} [NeZero N] (Y : ZMod N → ℝ) (i : ZMod N) :
    cycSum Y i i = Y i := by
  simp [cycSum]

private lemma sum_range_zmod {N : ℕ} [NeZero N] (Y : ZMod N → ℝ) (a : ZMod N) :
    (∑ m ∈ Finset.range N, Y (a + (m : ZMod N))) = ∑ l : ZMod N, Y l := by
  have h1 : (∑ m ∈ Finset.range N, Y (a + (m : ZMod N))) =
      ∑ m : Fin N, Y (a + ((m : ℕ) : ZMod N)) :=
    (Fin.sum_univ_eq_sum_range (fun m : ℕ => Y (a + (m : ZMod N))) N).symm
  rw [h1]
  have h2 : (∑ m : Fin N, Y (a + ((m : ℕ) : ZMod N))) = ∑ x : ZMod N, Y (a + x) := by
    let e : Fin N ≃ ZMod N := ZMod.finEquiv N
    refine Fintype.sum_equiv e _ _ (fun m => ?_)
    have he : e m = ((m : ℕ) : ZMod N) := by
      simp [e, ZMod.finEquiv]
    rw [he]
  rw [h2]
  exact Equiv.sum_comp (Equiv.addLeft a) Y

private lemma cycSum_pred {N : ℕ} [NeZero N] (Y : ZMod N → ℝ) (i : ZMod N) :
    cycSum Y (i + 1) i = ∑ l : ZMod N, Y l := by
  unfold cycSum
  have hsub : i - (i + 1) = (-1 : ZMod N) := by ring
  rw [hsub, ZMod.val_neg_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N))]
  exact sum_range_zmod Y (i + 1)

private lemma val_sub_eq_succ {N : ℕ} [NeZero N] {i j : ZMod N} (hji : j ≠ i) :
    (j - i).val = (j - (i + 1)).val + 1 := by
  set d : ZMod N := j - (i + 1)
  have hEq : j - i = d + 1 := by simp [d]; ring
  rw [hEq]
  have hd_lt : d.val < N := ZMod.val_lt d
  have hne0 : d + 1 ≠ 0 := by rw [← hEq]; exact sub_ne_zero.2 hji
  have hlt : d.val + 1 < N := by
    by_contra hge
    have hEqN : d.val + 1 = N := by omega
    apply hne0
    have hcast : ((d.val + 1 : ℕ) : ZMod N) = d + 1 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [← hcast, hEqN, ZMod.natCast_self]
  have hcast : ((d.val + 1 : ℕ) : ZMod N) = d + 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

private lemma cycSum_step {N : ℕ} [NeZero N] (Y : ZMod N → ℝ) {i j : ZMod N} (hji : j ≠ i) :
    cycSum Y i j = Y i + cycSum Y (i + 1) j := by
  unfold cycSum
  rw [val_sub_eq_succ hji, Finset.sum_range_succ']
  simp only [Nat.cast_zero, add_zero, add_comm (∑ m ∈ _, _)]
  congr 1
  refine Finset.sum_congr rfl (fun m _ => ?_)
  congr 1
  push_cast
  ring

private lemma Z_rec {N : ℕ} [NeZero N] (Y : ZMod N → ℝ) (i : ZMod N) :
    Z Y i = Real.exp (Y i) * (Z Y (i + 1) + 1 - Real.exp (∑ l : ZMod N, Y l)) := by
  have hZi : Z Y i = Real.exp (Y i) + ∑ j ∈ Finset.univ.erase i, Real.exp (cycSum Y i j) := by
    rw [Z, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), cycSum_self]
  have hZi1 : Z Y (i + 1) = Real.exp (∑ l : ZMod N, Y l) +
      ∑ j ∈ Finset.univ.erase i, Real.exp (cycSum Y (i + 1) j) := by
    rw [Z, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), cycSum_pred]
  have hsum : (∑ j ∈ Finset.univ.erase i, Real.exp (cycSum Y i j)) =
      Real.exp (Y i) * ∑ j ∈ Finset.univ.erase i, Real.exp (cycSum Y (i + 1) j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    rw [cycSum_step Y hji, Real.exp_add]
  linarith

private lemma shift_sum_eq {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (c : ZMod N) :
    (∑ i : ZMod N, f (i + c)) = ∑ i : ZMod N, f i :=
  Equiv.sum_comp (Equiv.addRight c) f

private lemma T_sub_X2 {N : ℕ} [NeZero N] (X₁ X₂ : ZMod N → ℝ) (i : ZMod N) :
    let Y := fun l => X₂ l - X₁ l
    Real.exp (T X₁ X₂ i - X₂ i) = 1 + (1 - Real.exp (∑ l : ZMod N, Y l)) / Z Y (i + 1) := by
  intro Y
  have hZi : 0 < Z Y i := Z_pos Y i
  have hZi1 : 0 < Z Y (i + 1) := Z_pos Y (i + 1)
  have hdiff : T X₁ X₂ i - X₂ i = -Y i + Real.log (Z Y i / Z Y (i + 1)) := by
    simp only [T, Y, Z]
    ring
  rw [hdiff, Real.exp_add, Real.exp_log (div_pos hZi hZi1), Z_rec Y i]
  have hexp : Real.exp (-Y i) * Real.exp (Y i) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp [hZi1.ne']
  linear_combination (Z Y (i + 1) + 1 - Real.exp (∑ l : ZMod N, Y l)) * hexp

private lemma eq_zero_of_mul_shift {N : ℕ} [NeZero N] {Y d : ZMod N → ℝ}
    (hS : ∑ l : ZMod N, Y l ≠ 0) (hrec : ∀ i : ZMod N, d i = Real.exp (Y i) * d (i + 1)) :
    ∀ i : ZMod N, d i = 0 := by
  have hiter : ∀ k : ℕ, ∀ i : ZMod N,
      d i = Real.exp (∑ m ∈ Finset.range k, Y (i + (m : ZMod N))) * d (i + (k : ZMod N)) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [hrec i, ih (i + 1), Finset.sum_range_succ', Real.exp_add, mul_assoc]
      simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
      have hsum : (∑ m ∈ Finset.range k, Y (i + 1 + (m : ZMod N))) =
          ∑ m ∈ Finset.range k, Y (i + ((m : ZMod N) + 1)) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        congr 1; ring
      have harg : i + 1 + (k : ZMod N) = i + ((k : ZMod N) + 1) := by ring
      rw [hsum, harg, add_comm (Y i), Real.exp_add]
      ring
  intro i
  have hN := hiter N i
  rw [sum_range_zmod Y i, ZMod.natCast_self, add_zero] at hN
  have hexp_ne : Real.exp (∑ l : ZMod N, Y l) ≠ 1 := by
    intro h1
    exact hS (Real.exp_eq_one_iff.1 h1)
  have hprod : (1 - Real.exp (∑ l : ZMod N, Y l)) * d i = 0 := by linarith
  exact (mul_eq_zero.1 hprod).resolve_left (sub_ne_zero.2 hexp_ne.symm)

private theorem w_main : ∀ (N : ℕ) [NeZero N],
    (∀ X₁ X₂ : ZMod N → ℝ, ∑ i, X₁ i ≠ ∑ i, X₂ i →
      InR (T X₁ X₂) X₂ ∧ ∑ i, T X₁ X₂ i = ∑ i, X₁ i ∧ L (T X₁ X₂) X₂ = X₁) ∧
    (∀ U₁ U₂ : ZMod N → ℝ, InR U₁ U₂ →
      ∑ i, L U₁ U₂ i = ∑ i, U₁ i ∧ ∑ i, L U₁ U₂ i ≠ ∑ i, U₂ i ∧ T (L U₁ U₂) U₂ = U₁) := by
  intro N _
  constructor
  · intro X₁ X₂ hsum_ne
    let Y : ZMod N → ℝ := fun l => X₂ l - X₁ l
    let S : ℝ := ∑ l : ZMod N, Y l
    have hS_ne : S ≠ 0 := by
      intro h0
      apply hsum_ne
      have : ∑ i : ZMod N, (X₂ i - X₁ i) = 0 := h0
      rw [Finset.sum_sub_distrib, sub_eq_zero] at this
      exact this.symm
    have hInR : InR (T X₁ X₂) X₂ := by
      rcases lt_or_gt_of_ne hS_ne with hSlt | hSgt
      · right
        intro i
        have hexp := T_sub_X2 X₁ X₂ i
        have hgt1 : 1 < Real.exp (T X₁ X₂ i - X₂ i) := by
          rw [hexp]
          have hnum : 0 < 1 - Real.exp S := by linarith [Real.exp_lt_one_iff.2 hSlt]
          have hdiv : 0 < (1 - Real.exp S) / Z Y (i + 1) := div_pos hnum (Z_pos Y (i + 1))
          linarith
        have hpos : 0 < T X₁ X₂ i - X₂ i := Real.one_lt_exp_iff.1 hgt1
        linarith
      · left
        intro i
        have hexp := T_sub_X2 X₁ X₂ i
        have hlt1 : Real.exp (T X₁ X₂ i - X₂ i) < 1 := by
          rw [hexp]
          have hnum : 1 - Real.exp S < 0 := by linarith [Real.one_lt_exp_iff.2 hSgt]
          have hdiv : (1 - Real.exp S) / Z Y (i + 1) < 0 := div_neg_of_neg_of_pos hnum (Z_pos Y (i + 1))
          linarith
        have hneg : T X₁ X₂ i - X₂ i < 0 := Real.exp_lt_one_iff.1 hlt1
        linarith
    have hTsum : ∑ i : ZMod N, T X₁ X₂ i = ∑ i : ZMod N, X₁ i := by
      have hlog : ∀ i : ZMod N, T X₁ X₂ i = X₁ i + (Real.log (Z Y i) - Real.log (Z Y (i + 1))) := by
        intro i
        simp only [T, Y, Z]
        rw [Real.log_div (Z_pos Y i).ne' (Z_pos Y (i + 1)).ne']
      simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [shift_sum_eq (fun i => Real.log (Z Y i)) 1, sub_self, add_zero]
    have hLT : L (T X₁ X₂) X₂ = X₁ := by
      funext i
      have h1 : 1 - Real.exp (T X₁ X₂ i - X₂ i) = (Real.exp S - 1) / Z Y (i + 1) := by
        rw [T_sub_X2 X₁ X₂ i]; ring
      have h2 : 1 - Real.exp (T X₁ X₂ (i - 1) - X₂ (i - 1)) = (Real.exp S - 1) / Z Y i := by
        have := T_sub_X2 X₁ X₂ (i - 1)
        rw [sub_add_cancel] at this
        rw [this]; ring
      have hexp_ne : Real.exp S - 1 ≠ 0 := sub_ne_zero.2 (fun h => hS_ne (Real.exp_eq_one_iff.1 h))
      have hZi_ne : Z Y i ≠ 0 := (Z_pos Y i).ne'
      have hZi1_ne : Z Y (i + 1) ≠ 0 := (Z_pos Y (i + 1)).ne'
      have hratio : (1 - Real.exp (T X₁ X₂ (i - 1) - X₂ (i - 1))) /
          (1 - Real.exp (T X₁ X₂ i - X₂ i)) = Z Y (i + 1) / Z Y i := by
        rw [h1, h2]
        field_simp [hexp_ne, hZi_ne, hZi1_ne]
      rw [L, hratio, T]
      change X₁ i + Real.log (Z Y i / Z Y (i + 1)) + Real.log (Z Y (i + 1) / Z Y i) = X₁ i
      rw [add_assoc, ← Real.log_mul (div_pos (Z_pos Y i) (Z_pos Y (i + 1))).ne'
        (div_pos (Z_pos Y (i + 1)) (Z_pos Y i)).ne']
      have hmul : Z Y i / Z Y (i + 1) * (Z Y (i + 1) / Z Y i) = 1 := by
        field_simp [hZi_ne, hZi1_ne]
      rw [hmul, Real.log_one, add_zero]
    exact ⟨hInR, hTsum, hLT⟩
  · intro U₁ U₂ hInR
    let A : ZMod N → ℝ := fun i => 1 - Real.exp (U₁ i - U₂ i)
    have hA_ne : ∀ i : ZMod N, A i ≠ 0 := by
      intro i
      rcases hInR with hlt | hgt
      · have : Real.exp (U₁ i - U₂ i) < 1 := Real.exp_lt_one_iff.2 (sub_neg.2 (hlt i))
        dsimp [A]; linarith
      · have : 1 < Real.exp (U₁ i - U₂ i) := Real.one_lt_exp_iff.2 (sub_pos.2 (hgt i))
        dsimp [A]; linarith
    have hA_ratio_pos : ∀ i : ZMod N, 0 < A (i - 1) / A i := by
      intro i
      rcases hInR with hlt | hgt
      · exact div_pos (by dsimp [A]; linarith [Real.exp_lt_one_iff.2 (sub_neg.2 (hlt (i - 1)))])
          (by dsimp [A]; linarith [Real.exp_lt_one_iff.2 (sub_neg.2 (hlt i))])
      · exact div_pos_of_neg_of_neg
          (by dsimp [A]; linarith [Real.one_lt_exp_iff.2 (sub_pos.2 (hgt (i - 1)))])
          (by dsimp [A]; linarith [Real.one_lt_exp_iff.2 (sub_pos.2 (hgt i))])
    have hLsum : ∑ i : ZMod N, L U₁ U₂ i = ∑ i : ZMod N, U₁ i := by
      have hlog : ∀ i : ZMod N, L U₁ U₂ i = U₁ i + (Real.log (A (i - 1)) - Real.log (A i)) := by
        intro i
        simp only [L, A]
        rw [Real.log_div (hA_ne (i - 1)) (hA_ne i)]
      simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hshift : (∑ i : ZMod N, Real.log (A (i - 1))) = ∑ i : ZMod N, Real.log (A i) := by
        simpa [sub_eq_add_neg] using shift_sum_eq (fun i => Real.log (A i)) (-1)
      rw [hshift, sub_self, add_zero]
    have hLsum_ne : ∑ i : ZMod N, L U₁ U₂ i ≠ ∑ i : ZMod N, U₂ i := by
      rw [hLsum]
      rcases hInR with hlt | hgt
      · exact ne_of_lt (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ (fun i _ => hlt i))
      · exact ne_of_gt (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ (fun i _ => hgt i))
    have hTL : T (L U₁ U₂) U₂ = U₁ := by
      let Y : ZMod N → ℝ := fun l => U₂ l - L U₁ U₂ l
      let S : ℝ := ∑ l : ZMod N, Y l
      have hS_ne : S ≠ 0 := by
        intro h0
        apply hLsum_ne
        have : ∑ i : ZMod N, (U₂ i - L U₁ U₂ i) = 0 := h0
        rw [Finset.sum_sub_distrib, sub_eq_zero] at this
        exact this.symm
      let W : ZMod N → ℝ := fun i => (Real.exp S - 1) / A (i - 1)
      have hW_rec : ∀ i : ZMod N, W i = Real.exp (Y i) * (W (i + 1) + 1 - Real.exp S) := by
        intro i
        have hexpY : Real.exp (Y i) = Real.exp (U₂ i - U₁ i) * (A i / A (i - 1)) := by
          have hYeq : Y i = (U₂ i - U₁ i) - Real.log (A (i - 1) / A i) := by
            simp only [Y, L, A]; ring
          rw [hYeq, Real.exp_sub, Real.exp_log (hA_ratio_pos i), div_eq_mul_inv, inv_div]
        have hrel : Real.exp (U₂ i - U₁ i) * (1 - A i) = 1 := by
          dsimp [A]
          have : 1 - (1 - Real.exp (U₁ i - U₂ i)) = Real.exp (U₁ i - U₂ i) := by ring
          rw [this, ← Real.exp_add]
          have : U₂ i - U₁ i + (U₁ i - U₂ i) = 0 := by ring
          rw [this, Real.exp_zero]
        dsimp only [W]
        rw [add_sub_cancel_right, hexpY]
        have hAi := hA_ne i
        have hAi1 := hA_ne (i - 1)
        field_simp [hAi, hAi1]
        linear_combination (Real.exp S - 1) * hrel
      have hdiff_rec : ∀ i : ZMod N, (Z Y i - W i) = Real.exp (Y i) * (Z Y (i + 1) - W (i + 1)) := by
        intro i
        rw [Z_rec Y i, hW_rec i]
        ring
      have hZW : ∀ i : ZMod N, Z Y i = W i := fun i =>
        sub_eq_zero.1 (eq_zero_of_mul_shift hS_ne hdiff_rec i)
      funext i
      rw [T]
      change L U₁ U₂ i + Real.log (Z Y i / Z Y (i + 1)) = U₁ i
      rw [hZW i, hZW (i + 1)]
      dsimp only [W]
      rw [add_sub_cancel_right]
      have hexp_ne : Real.exp S - 1 ≠ 0 := sub_ne_zero.2 (fun h => hS_ne (Real.exp_eq_one_iff.1 h))
      have hAi := hA_ne i
      have hAi1 := hA_ne (i - 1)
      have hratio : ((Real.exp S - 1) / A (i - 1)) / ((Real.exp S - 1) / A i) = A i / A (i - 1) := by
        field_simp [hexp_ne, hAi, hAi1]
      rw [hratio, L]
      change U₁ i + Real.log (A (i - 1) / A i) + Real.log (A i / A (i - 1)) = U₁ i
      have hpos2 : 0 < A i / A (i - 1) := by
        simpa [inv_div] using inv_pos.2 (hA_ratio_pos i)
      rw [add_assoc, ← Real.log_mul (hA_ratio_pos i).ne' hpos2.ne']
      have hmul : A (i - 1) / A i * (A i / A (i - 1)) = 1 := by
        field_simp [hAi, hAi1]
      rw [hmul, Real.log_one, add_zero]
    exact ⟨hLsum, hLsum_ne, hTL⟩

end OMA.S_arxiv_2409_03613

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_03613.main := OMA.S_arxiv_2409_03613.w_main

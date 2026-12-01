import OMAStatements.S_mo_181449

/-!
# Proof of mo-181449 (Non-trivial bounds for polynomials at a fixed point)
-/

namespace OMA.P_mo_181449

private lemma diff_poly_natDegree_le (d : ℕ) (f : Polynomial ℂ) (hf : f.natDegree ≤ d + 1) :
    (f.comp (Polynomial.X + 1) - f).natDegree ≤ d := by
  have hsum : f = ∑ j ∈ Finset.range (d + 2), Polynomial.C (f.coeff j) * Polynomial.X ^ j := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' f (d + 2) (Nat.lt_succ_of_le hf)
  have hcomp : f.comp (Polynomial.X + 1) - f =
      ∑ j ∈ Finset.range (d + 2),
        Polynomial.C (f.coeff j) * ((Polynomial.X + 1) ^ j - Polynomial.X ^ j) := by
    conv_lhs => rw [hsum]
    change (Polynomial.compRingHom (Polynomial.X + 1))
        (∑ j ∈ Finset.range (d + 2), Polynomial.C (f.coeff j) * Polynomial.X ^ j) -
      ∑ j ∈ Finset.range (d + 2), Polynomial.C (f.coeff j) * Polynomial.X ^ j = _
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (Polynomial.C (f.coeff j) * Polynomial.X ^ j).comp (Polynomial.X + 1) -
        Polynomial.C (f.coeff j) * Polynomial.X ^ j =
      Polynomial.C (f.coeff j) * ((Polynomial.X + 1) ^ j - Polynomial.X ^ j)
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, mul_sub]
  rw [hcomp]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj_lt : j < d + 2 := Finset.mem_range.1 hj
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  have hpow : (Polynomial.X + 1 : Polynomial ℂ) ^ j - Polynomial.X ^ j =
      ∑ i ∈ Finset.range j, Polynomial.C ((j.choose i : ℕ) : ℂ) * Polynomial.X ^ i := by
    have hadd := (Commute.all (Polynomial.X : Polynomial ℂ) 1).add_pow j
    rw [Finset.sum_range_succ] at hadd
    simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, Nat.sub_self, pow_zero] at hadd
    rw [hadd]
    have hswap : ∑ x ∈ Finset.range j, Polynomial.X ^ x * ↑(j.choose x) =
        ∑ i ∈ Finset.range j, Polynomial.C ((j.choose i : ℕ) : ℂ) * Polynomial.X ^ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Polynomial.C_eq_natCast]
      ring
    rw [hswap]
    ring
  rw [hpow]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi_lt : i < j := Finset.mem_range.1 hi
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
  omega

private lemma finite_diff_sum_eq_zero (d : ℕ) :
    ∀ (f : Polynomial ℂ), f.natDegree ≤ d →
      ∑ m ∈ Finset.range (d + 2), (-1 : ℂ) ^ m * ((d + 1).choose m : ℂ) * f.eval (m : ℂ) = 0 := by
  induction d with
  | zero =>
    intro f hf
    have h0 : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hf
    rw [h0]
    simp [Finset.sum_range_succ]
  | succ d ih =>
    intro f hf
    have hsplit : ∑ m ∈ Finset.range (d + 3),
          (-1 : ℂ) ^ m * ((d + 2).choose m : ℂ) * f.eval (m : ℂ) =
        f.eval 0 + ∑ m ∈ Finset.range (d + 2),
          (-1 : ℂ) ^ (m + 1) * ((d + 2).choose (m + 1) : ℂ) * f.eval ((m + 1 : ℕ) : ℂ) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit]
    have hpascal : ∑ m ∈ Finset.range (d + 2),
          (-1 : ℂ) ^ (m + 1) * ((d + 2).choose (m + 1) : ℂ) * f.eval ((m + 1 : ℕ) : ℂ) =
        ∑ m ∈ Finset.range (d + 2),
          (-1 : ℂ) ^ (m + 1) * ((d + 1).choose m : ℂ) * f.eval ((m + 1 : ℕ) : ℂ) +
        ∑ m ∈ Finset.range (d + 2),
          (-1 : ℂ) ^ (m + 1) * ((d + 1).choose (m + 1) : ℂ) * f.eval ((m + 1 : ℕ) : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    have htail : f.eval 0 + ∑ m ∈ Finset.range (d + 2),
          (-1 : ℂ) ^ (m + 1) * ((d + 1).choose (m + 1) : ℂ) * f.eval ((m + 1 : ℕ) : ℂ) =
        ∑ m ∈ Finset.range (d + 2),
          (-1 : ℂ) ^ m * ((d + 1).choose m : ℂ) * f.eval (m : ℂ) := by
      rw [Finset.sum_range_succ (fun m => (-1 : ℂ) ^ (m + 1) * ((d + 1).choose (m + 1) : ℂ) *
          f.eval ((m + 1 : ℕ) : ℂ)) (d + 1)]
      rw [Nat.choose_eq_zero_of_lt (by omega : d + 1 < d + 2)]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ' (fun m => (-1 : ℂ) ^ m * ((d + 1).choose m : ℂ) * f.eval (m : ℂ))
        (d + 1)]
      simp [add_comm]
    have hcomb : f.eval 0 + (∑ m ∈ Finset.range (d + 2),
          (-1 : ℂ) ^ (m + 1) * ((d + 1).choose m : ℂ) * f.eval ((m + 1 : ℕ) : ℂ) +
        ∑ m ∈ Finset.range (d + 2),
          (-1 : ℂ) ^ (m + 1) * ((d + 1).choose (m + 1) : ℂ) * f.eval ((m + 1 : ℕ) : ℂ)) =
        - ∑ m ∈ Finset.range (d + 2), (-1 : ℂ) ^ m * ((d + 1).choose m : ℂ) *
          (f.comp (Polynomial.X + 1) - f).eval (m : ℂ) := by
      have hre : f.eval 0 + (∑ m ∈ Finset.range (d + 2),
            (-1 : ℂ) ^ (m + 1) * ((d + 1).choose m : ℂ) * f.eval ((m + 1 : ℕ) : ℂ) +
          ∑ m ∈ Finset.range (d + 2),
            (-1 : ℂ) ^ (m + 1) * ((d + 1).choose (m + 1) : ℂ) * f.eval ((m + 1 : ℕ) : ℂ)) =
          (f.eval 0 + ∑ m ∈ Finset.range (d + 2),
            (-1 : ℂ) ^ (m + 1) * ((d + 1).choose (m + 1) : ℂ) * f.eval ((m + 1 : ℕ) : ℂ)) +
          ∑ m ∈ Finset.range (d + 2),
            (-1 : ℂ) ^ (m + 1) * ((d + 1).choose m : ℂ) * f.eval ((m + 1 : ℕ) : ℂ) := by ring
      rw [hre, htail, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    rw [hpascal, hcomb, ih _ (diff_poly_natDegree_le d f hf), neg_zero]

private lemma eval_neg_one_and_bound (d : ℕ) (f : Polynomial ℂ) (hf : f.natDegree ≤ d) :
    f.eval (-1) = ∑ k ∈ Finset.range (d + 1),
        ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ) ∧
    ∀ M : ℝ, (∀ k ≤ d, ‖f.eval (k : ℂ)‖ ≤ M) → ‖f.eval (-1)‖ ≤ (2 ^ (d + 1) - 1) * M := by
  have hid : f.eval (-1) = ∑ k ∈ Finset.range (d + 1),
      ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ) := by
    let g : Polynomial ℂ := f.comp (Polynomial.X - 1)
    have hg_deg : g.natDegree ≤ d := by
      refine le_trans Polynomial.natDegree_comp_le ?_
      rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one]
      exact hf
    have hzero := finite_diff_sum_eq_zero d g hg_deg
    rw [Finset.sum_range_succ'] at hzero
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, g,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Nat.cast_zero, zero_sub] at hzero
    have heq : f.eval (-1) = - ∑ k ∈ Finset.range (d + 1),
        (-1 : ℂ) ^ (k + 1) * ((d + 1).choose (k + 1) : ℂ) * f.eval ((k + 1 : ℕ) - 1 : ℂ) := by
      exact eq_neg_of_add_eq_zero_right hzero
    rw [heq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [pow_succ]
    ring
  refine ⟨hid, fun M hM => ?_⟩
  rw [hid]
  calc ‖∑ k ∈ Finset.range (d + 1),
          ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)‖
      ≤ ∑ k ∈ Finset.range (d + 1),
          ‖((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℝ) * M := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_le : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
          Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hM k hk_le) (Nat.cast_nonneg _)
    _ = (∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℝ)) * M := by
        rw [Finset.sum_mul]
    _ = (2 ^ (d + 1) - 1) * M := by
        congr 1
        have hsum : ∑ m ∈ Finset.range (d + 2), ((d + 1).choose m : ℝ) = 2 ^ (d + 1) := by
          exact_mod_cast Nat.sum_range_choose (d + 1)
        rw [Finset.sum_range_succ'] at hsum
        simp only [Nat.choose_zero_right, Nat.cast_one] at hsum
        linarith

end OMA.P_mo_181449

theorem OMA.solution : type_of% @OMA.S_mo_181449.main :=
  OMA.P_mo_181449.eval_neg_one_and_bound
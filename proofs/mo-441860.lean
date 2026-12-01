import OMAStatements.S_mo_441860
import Mathlib
open OMA.S_mo_441860
namespace RS441860
private theorem signval (m : ℕ) (b : Bool) (j : ℕ) : block m b j = 1 ∨ block m b j = -1 := by
  induction m generalizing b j with
  | zero => simp [block]
  | succ m ih =>
    rw [block]
    split
    · exact ih _ _
    · rcases ih true (j-2^m) with h|h <;> cases b <;> simp [h]
private noncomputable def P (m : ℕ) (b : Bool) (n : ℕ) (z : ℂ) :=
  ∑ j ∈ Finset.range n, (block m b j : ℂ) * z^j
private theorem leftP (m n : ℕ) (b : Bool) (z : ℂ) (hn : n ≤ 2^m) : P (m+1) b n z = P m false n z := by
  apply Finset.sum_congr rfl
  intro j hj
  simp [block, lt_of_lt_of_le (Finset.mem_range.mp hj) hn]
private theorem splitP (m t : ℕ) (b : Bool) (z : ℂ) : P (m+1) b (2^m+t) z = P m false (2^m) z + (if b then -1 else 1 : ℂ) * z^(2^m) * P m true t z := by
  unfold P
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    simp [block, Finset.mem_range.mp hj]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    cases b <;> simp [block, pow_add] <;> ring
private theorem energy (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖P m false (2^m) z‖^2 + ‖P m true (2^m) z‖^2 = 2 * (Real.sqrt 2 ^ m)^2 := by
  induction m with
  | zero => norm_num [P, block]
  | succ m ih =>
    have h : (2:ℕ)^(m+1) = 2^m + 2^m := by rw [pow_succ]; omega
    rw [h, splitP, splitP]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, ← sub_eq_add_neg]
    rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), norm_mul, norm_pow, hz, one_pow, one_mul, pow_succ (Real.sqrt 2) m, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith
private theorem pref (m n : ℕ) (b : Bool) (z : ℂ) (hz : ‖z‖ = 1) (hn : n ≤ 2^m) : ‖P m b n z‖ ≤ 4 * Real.sqrt 2 ^ m := by
  induction m generalizing n b with
  | zero =>
    have h : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases h with rfl|rfl <;> norm_num [P, block]
  | succ m ih =>
    have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hsq := Real.sqrt_nonneg 2
    have hlow : (7:ℝ)/5 ≤ Real.sqrt 2 := by nlinarith
    have hpos : 0 ≤ Real.sqrt 2 ^ m := by positivity
    rw [pow_succ]
    by_cases h : n ≤ 2^m
    · rw [leftP _ _ _ _ h]
      apply (ih n false h).trans
      nlinarith [mul_nonneg hpos (sub_nonneg.mpr hlow)]
    · have he := energy m z hz
      have ha : ‖P m false (2^m) z‖ ≤ (3/2:ℝ) * Real.sqrt 2 ^ m := by
        nlinarith [sq_nonneg (‖P m true (2^m) z‖), sq_nonneg (Real.sqrt 2 ^ m), norm_nonneg (P m false (2^m) z), sq_nonneg (‖P m false (2^m) z‖ - 3/2 * Real.sqrt 2 ^ m)]
      let t := n - 2^m
      have ht : t ≤ 2^m := by dsimp [t]; rw [pow_succ] at hn; omega
      have hn' : n = 2^m+t := by dsimp [t]; omega
      rw [hn', splitP]
      apply (norm_add_le _ _).trans
      have hb := ih t true ht
      cases b <;> simp [norm_mul, norm_pow, hz] <;> nlinarith [mul_nonneg hpos (sub_nonneg.mpr hlow)]
end RS441860
open RS441860
theorem OMA.solution : type_of% @OMA.S_mo_441860.main := by
  intro p k hp _
  let N := p^k
  have hN : 0 < N := pow_pos hp.pos _
  constructor
  · intro x; exact signval _ _ _
  · intro ξ
    let z := Complex.exp (((-2 * Real.pi * (ξ.val : ℝ) / N : ℝ) : ℝ) * Complex.I)
    have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
    have hlt := (Nat.log2_lt hN.ne').mp (Nat.lt_succ_self N.log2)
    have hh := pref (N.log2+1) N false z hz hlt.le
    have he : fourier N (signs N) ξ = P (N.log2+1) false N z := by
      apply Finset.sum_congr rfl
      intro j hj
      letI : NeZero N := ⟨hN.ne'⟩
      simp [signs, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj), z]
    change ‖fourier N (signs N) ξ‖ ≤ 6 * Real.sqrt N
    rw [he]
    apply hh.trans
    have hpow : (2:ℝ)^N.log2 ≤ N := by exact_mod_cast Nat.log2_self_le hN.ne'
    have hs : (Real.sqrt 2 ^ N.log2)^2 = (2:ℝ)^N.log2 := by rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    have hroot := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    have hle : Real.sqrt 2 ^ N.log2 ≤ Real.sqrt N := by nlinarith [Real.sqrt_nonneg (N:ℝ), sq_nonneg (Real.sqrt 2 ^ N.log2 - Real.sqrt N)]
    have hr : Real.sqrt 2 ≤ (3:ℝ)/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [pow_succ]
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 2 ^ N.log2 by positivity) (sub_nonneg.mpr hr)]

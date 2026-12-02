import OMAStatements.S_mo_489033
import Mathlib

namespace OMA.S_mo_489033

open Polynomial

private lemma iter_deriv_nsmul (k c : ℕ) (p : Polynomial ℝ) :
    derivative^[k] (c • p) = c • derivative^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_nsmul, Function.iterate_succ_apply']

private lemma deriv_X_sub_C_pow (c : ℝ) (m : ℕ) :
    derivative ((X - C c) ^ (m + 1)) = (m + 1) • (X - C c) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, derivative_mul, ih]
    have h1 : derivative (X - C c) = 1 := by simp
    rw [h1, mul_one, smul_mul_assoc, ← pow_succ, ← succ_nsmul]

private lemma iter_deriv_X_sub_C_pow (c : ℝ) : ∀ k m : ℕ,
    derivative^[k] ((X - C c) ^ m) = (m.descFactorial k) • (X - C c) ^ (m - k) := by
  intro k
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    rw [Function.iterate_succ_apply]
    cases m with
    | zero =>
      simp
    | succ m =>
      rw [deriv_X_sub_C_pow, iter_deriv_nsmul, ih, smul_smul,
        Nat.succ_descFactorial_succ, Nat.succ_sub_succ]

private lemma iter_deriv_mul : ∀ k : ℕ, ∀ f g : Polynomial ℝ,
    derivative^[k] (f * g) =
      ∑ i ∈ Finset.range (k + 1), (k.choose i) • (derivative^[i] f * derivative^[k - i] g) := by
  intro k
  induction k with
  | zero => intro f g; simp
  | succ k ih =>
    intro f g
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∀ i ∈ Finset.range (k + 1),
        derivative ((k.choose i) • (derivative^[i] f * derivative^[k - i] g)) =
          (k.choose i) • (derivative^[i + 1] f * derivative^[k - i] g) +
          (k.choose i) • (derivative^[i] f * derivative^[k - i + 1] g) := by
      intro i _
      rw [map_nsmul, derivative_mul, smul_add, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : (∑ x ∈ Finset.range k,
        k.choose x • (derivative^[x + 1] f * derivative^[k - x] g)) +
        ∑ x ∈ Finset.range k,
        k.choose (x + 1) • (derivative^[x + 1] f * derivative^[k - (x + 1) + 1] g) =
        ∑ x ∈ Finset.range k,
        (k + 1).choose (x + 1) • (derivative^[x + 1] f * derivative^[k + 1 - (x + 1)] g) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxk : x < k := Finset.mem_range.mp hx
      have hsub1 : k - (x + 1) + 1 = k - x := by omega
      have hsub2 : k + 1 - (x + 1) = k - x := by omega
      rw [hsub1, hsub2, Nat.choose_succ_succ, add_nsmul]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
      Function.iterate_zero, id_eq, one_smul]
    rw [← hmid]
    abel

private lemma part1 (n a : ℕ) :
    derivative^[n] (seed (n + a)) =
      n.factorial • (((X - C (1 : ℝ)) * (X - C (-1))) ^ a * jacobiScaled n a) := by
  unfold seed jacobiScaled
  rw [iter_deriv_mul, Finset.mul_sum, Finset.smul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : n + 1 - 1 - k = n - k := by omega
  have h2 : n - (n - k) = k := by omega
  rw [h1, h2, iter_deriv_X_sub_C_pow, iter_deriv_X_sub_C_pow]
  have h3 : n + a - (n - k) = a + k := by omega
  have h4 : n + a - k = a + (n - k) := by omega
  rw [h3, h4, smul_mul_smul_comm, smul_smul, mul_pow, pow_add, pow_add]
  have hcoeff : n.choose (n - k) * ((n + a).descFactorial (n - k) * (n + a).descFactorial k) =
      n.factorial * ((n + a).choose k * (n + a).choose (n - k)) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    have hch := Nat.choose_mul_factorial_mul_factorial hkn
    rw [Nat.choose_symm hkn]
    calc
      n.choose k * ((n - k).factorial * (n + a).choose (n - k) * (k.factorial * (n + a).choose k))
          = (n.choose k * k.factorial * (n - k).factorial) *
            ((n + a).choose k * (n + a).choose (n - k)) := by ring
      _ = n.factorial * ((n + a).choose k * (n + a).choose (n - k)) := by rw [hch]
  rw [hcoeff, mul_smul_comm, smul_smul]
  congr 1
  ring

private lemma part2_eq (n a : ℕ) :
    derivative^[n + 2 * a] (seed (n + a)) = (n + 2 * a).factorial • jacobiScaled n a := by
  unfold seed jacobiScaled
  rw [iter_deriv_mul, Finset.smul_sum]
  have hsub : (Finset.range (n + 1)).image (fun k => n + a - k) ⊆
      Finset.range (n + 2 * a + 1) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : n + 2 * a - (n + a - k) = a + k := by omega
      have h2 : n + a - (n + a - k) = k := by omega
      have h3 : n + a - (a + k) = n - k := by omega
      rw [h1, iter_deriv_X_sub_C_pow, iter_deriv_X_sub_C_pow, h2, h3,
        smul_mul_smul_comm, smul_smul, smul_smul]
      congr 1
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      have hle : n + a - k ≤ n + 2 * a := by omega
      have hch := Nat.choose_mul_factorial_mul_factorial hle
      rw [h1] at hch
      have hsym1 : (n + a).choose (n + a - k) = (n + a).choose k :=
        Nat.choose_symm (by omega)
      have hsym2 : (n + a).choose (a + k) = (n + a).choose (n - k) := by
        rw [← Nat.choose_symm (by omega : a + k ≤ n + a), h3]
      rw [hsym1, hsym2]
      calc
        (n + 2 * a).choose (n + a - k) *
            ((n + a - k).factorial * (n + a).choose k *
              ((a + k).factorial * (n + a).choose (n - k)))
            = ((n + 2 * a).choose (n + a - k) * (n + a - k).factorial * (a + k).factorial) *
              ((n + a).choose k * (n + a).choose (n - k)) := by ring
        _ = (n + 2 * a).factorial * ((n + a).choose k * (n + a).choose (n - k)) := by rw [hch]
    · intro k1 hk1 k2 hk2 heq
      rw [Finset.mem_coe, Finset.mem_range] at hk1 hk2
      dsimp only at heq
      omega
  · intro i hi hnot
    rw [Finset.mem_range] at hi
    rw [iter_deriv_X_sub_C_pow, iter_deriv_X_sub_C_pow]
    by_cases hlt : n + a < i
    · rw [Nat.descFactorial_of_lt hlt, zero_smul, zero_mul, smul_zero]
    · have hia : i < a := by
        by_contra hge
        apply hnot
        refine Finset.mem_image.mpr ⟨n + a - i, ?_, by omega⟩
        rw [Finset.mem_range]
        omega
      have hlt2 : n + a < n + 2 * a - i := by omega
      rw [Nat.descFactorial_of_lt hlt2, zero_smul, mul_zero, smul_zero]

theorem w_main : type_of% @OMA.S_mo_489033.main := by
  refine ⟨part1, fun n a => ⟨part2_eq n a, fun x => ?_⟩⟩
  rw [part2_eq n a, IsRoot, nsmul_eq_mul, eval_mul, eval_natCast, mul_eq_zero]
  simp [Nat.factorial_ne_zero]

end OMA.S_mo_489033

theorem OMA.solution : type_of% @OMA.S_mo_489033.main := OMA.S_mo_489033.w_main

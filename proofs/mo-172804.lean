import OMAStatements.S_mo_172804
import Mathlib

open OMA.S_mo_172804

private lemma sum_neg_one_pow_even (m : ℕ) :
    ∑ j : Fin (2 * m), (-1 : ℤ) ^ j.val = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k)]
    rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k)] at ih
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_add, pow_mul]

private lemma sum_alt_rev (n : ℕ) :
    ∑ j : Fin (4 * n), (-1 : ℤ) ^ (4 * n - 1 - j.val) = 0 := by
  have hrev : ∑ j : Fin (4 * n), (-1 : ℤ) ^ (4 * n - 1 - j.val) =
      ∑ j : Fin (4 * n), (-1 : ℤ) ^ j.val := by
    refine Fintype.sum_equiv (Fin.revPerm) _ _ ?_
    intro j
    simp [Fin.revPerm, Fin.val_rev]
    congr 1
    omega
  rw [hrev]
  have h4 : 4 * n = 2 * (2 * n) := by omega
  have hcast := sum_neg_one_pow_even (2 * n)
  rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k)] at hcast ⊢
  rw [h4]
  exact hcast

private lemma transpose_mul_of_hadamard {n : ℕ} (hn : 0 < n)
    (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ)
    (hHHT : H * H.transpose = (4 * n : ℤ) • (1 : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ)) :
    H.transpose * H = (4 * n : ℤ) • (1 : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ) := by
  let HQ : Matrix (Fin (4 * n)) (Fin (4 * n)) ℚ := H.map (Int.cast : ℤ → ℚ)
  have h4n : (4 * n : ℚ) ≠ 0 := by positivity
  have hQ1 : HQ * HQ.transpose = (4 * n : ℚ) • (1 : Matrix (Fin (4 * n)) (Fin (4 * n)) ℚ) := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ => (M i j : ℚ)) hHHT
    simpa [HQ, Matrix.mul_apply, Matrix.one_apply] using h
  have hQinv : HQ * ((4 * n : ℚ)⁻¹ • HQ.transpose) = 1 := by
    rw [Matrix.mul_smul, hQ1, smul_smul, inv_mul_cancel₀ h4n, one_smul]
  have hQinv' : ((4 * n : ℚ)⁻¹ • HQ.transpose) * HQ = 1 :=
    mul_eq_one_comm.mp hQinv
  have hQ2 : HQ.transpose * HQ = (4 * n : ℚ) • (1 : Matrix (Fin (4 * n)) (Fin (4 * n)) ℚ) := by
    have h := congrArg (fun M => (4 * n : ℚ) • M) hQinv'
    rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ h4n, one_smul] at h
    exact h
  ext i j
  have h := congrArg (fun M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℚ => M i j) hQ2
  have h' : ((H.transpose * H) i j : ℚ) =
      (((4 * n : ℤ) • (1 : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ)) i j : ℚ) := by
    simpa [HQ, Matrix.mul_apply, Matrix.one_apply] using h
  exact Int.cast_injective h'

private lemma rowBin_ne_three {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ)
    (hPM : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hHHT : H * H.transpose = (4 * n : ℤ) • (1 : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ))
    (hLast : ∀ k last : Fin (4 * n), last.val + 1 = 4 * n → H k last = 1 ∧ H last k = 1)
    (i : Fin (4 * n)) (hi : i.val + 1 < 4 * n) :
    rowBin n H i ≠ 3 := by
  let last : Fin (4 * n) := ⟨4 * n - 1, by omega⟩
  have hlast_val : last.val + 1 = 4 * n := by simp [last]; omega
  have hi_ne : i ≠ last := by
    intro h
    have := congrArg Fin.val h
    simp [last] at this
    omega
  have hdot : ∑ j : Fin (4 * n), H i j = 0 := by
    have h := congrArg (fun M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ => M i last) hHHT
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      hi_ne, ↓reduceIte, smul_zero] at h
    convert h using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hLast j last hlast_val).2, mul_one]
  have hcount : ∑ j : Fin (4 * n), (if H i j = 1 then 1 else 0) = 2 * n := by
    have hZ : ∑ j : Fin (4 * n), (2 * (if H i j = 1 then (1 : ℤ) else 0) - 1) = 0 := by
      convert hdot using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases hPM i j with h1 | h1 <;> simp [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hZ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hZ
    have hZ' : (∑ j : Fin (4 * n), (if H i j = 1 then (1 : ℕ) else 0) : ℤ) = 2 * (n : ℤ) := by
      have : (∑ j : Fin (4 * n), (if H i j = 1 then (1 : ℤ) else 0)) = 2 * (n : ℤ) := by omega
      simpa using this
    exact_mod_cast hZ'
  intro h3
  have hzero : ∀ j : Fin (4 * n), j.val + 2 < 4 * n → (if H i j = 1 then 1 else 0) = 0 := by
    intro j hj
    by_cases h1 : H i j = 1
    · exfalso
      have hge4 : 4 ≤ (if H i j = 1 then 1 else 0) * 2 ^ (4 * n - 1 - j.val) := by
        simp only [h1, ↓reduceIte, one_mul]
        have hexp : 2 ≤ 4 * n - 1 - j.val := by omega
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (4 * n - 1 - j.val) := Nat.pow_le_pow_right (by norm_num) hexp
      have hle : (if H i j = 1 then 1 else 0) * 2 ^ (4 * n - 1 - j.val) ≤ rowBin n H i :=
        Finset.single_le_sum (f := fun j : Fin (4 * n) =>
          (if H i j = 1 then 1 else 0) * 2 ^ (4 * n - 1 - j.val))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    · simp [h1]
  let S : Finset (Fin (4 * n)) := {⟨4 * n - 2, by omega⟩, ⟨4 * n - 1, by omega⟩}
  have hsum_le : ∑ j : Fin (4 * n), (if H i j = 1 then 1 else 0) ≤ S.card := by
    calc ∑ j : Fin (4 * n), (if H i j = 1 then 1 else 0)
        = ∑ j ∈ S, (if H i j = 1 then 1 else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) ?_
          intro j _ hjS
          apply hzero j
          by_contra hlt
          apply hjS
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
      _ ≤ ∑ _j ∈ S, 1 := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
      _ = S.card := by simp
  have hScard : S.card ≤ 2 := Finset.card_le_two
  omega

private lemma zmod3_sq_eq_one (x : ZMod 3) (hx : x ≠ 0) : x ^ 2 = 1 := by
  revert x hx
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172804.main) := by
  rintro ⟨N, hN⟩
  let n : ℕ := 3 * (N + 1)
  have hnN : N ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨H, hPM, hHHT, hLast, hPrime⟩ := hN n hnN
  have hHTH := transpose_mul_of_hadamard hn0 H hHHT
  let w : Fin (4 * n) → ℤ := fun j => (-1 : ℤ) ^ (4 * n - 1 - j.val)
  let u : Fin (4 * n) → ℤ := fun i => ∑ j : Fin (4 * n), H i j * w j
  let last : Fin (4 * n) := ⟨4 * n - 1, by omega⟩
  have hlast_val : last.val + 1 = 4 * n := by simp [last]; omega
  have hw_sum : ∑ j : Fin (4 * n), w j = 0 := sum_alt_rev n
  have hu_last : u last = 0 := by
    simp only [u]
    calc ∑ j : Fin (4 * n), H last j * w j
        = ∑ j : Fin (4 * n), w j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hLast j last hlast_val).2, one_mul]
      _ = 0 := hw_sum
  have hsum_sq : ∑ i : Fin (4 * n), (u i) ^ 2 = 16 * (n : ℤ) ^ 2 := by
    calc ∑ i : Fin (4 * n), (u i) ^ 2
        = ∑ i : Fin (4 * n), (∑ j : Fin (4 * n), H i j * w j) *
            (∑ k : Fin (4 * n), H i k * w k) := by
          simp [u, sq]
      _ = ∑ j : Fin (4 * n), ∑ k : Fin (4 * n),
            w j * w k * (∑ i : Fin (4 * n), H i j * H i k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin (4 * n), ∑ k : Fin (4 * n),
            w j * w k * (if j = k then (4 * n : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hjk := congrArg (fun M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ => M j k) hHTH
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul] at hjk
          rw [hjk]
          split_ifs <;> ring
      _ = ∑ j : Fin (4 * n), w j * w j * (4 * n : ℤ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp
      _ = ∑ _j : Fin (4 * n), (4 * n : ℤ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hw2 : w j * w j = 1 := by
            simp only [w, ← pow_add, ← two_mul, pow_mul]
            norm_num
          rw [hw2, one_mul]
      _ = 16 * (n : ℤ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hu_mod3 : ∀ i : Fin (4 * n), (u i : ZMod 3) = 2 * (rowBin n H i : ZMod 3) := by
    intro i
    simp only [u, rowBin, Int.cast_sum, Int.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Finset.mul_sum]
    have h2 : (2 : ZMod 3) = (-1 : ZMod 3) := by decide
    have hw_z : (∑ j : Fin (4 * n), (w j : ZMod 3)) = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod 3) hw_sum
      simpa using this
    have hstep : ∑ j : Fin (4 * n), (H i j : ZMod 3) * (w j : ZMod 3) =
        ∑ j : Fin (4 * n), ((H i j : ZMod 3) + 1) * (w j : ZMod 3) := by
      have : ∑ j : Fin (4 * n), ((H i j : ZMod 3) + 1) * (w j : ZMod 3) =
          (∑ j : Fin (4 * n), (H i j : ZMod 3) * (w j : ZMod 3)) +
            ∑ j : Fin (4 * n), (w j : ZMod 3) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hw_z, add_zero]
    rw [hstep]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hwj : (w j : ZMod 3) = (2 : ZMod 3) ^ (4 * n - 1 - j.val) := by
      simp only [w, Int.cast_pow, Int.cast_neg, Int.cast_one, h2]
    rw [hwj]
    rcases hPM i j with h1 | h1
    · simp only [h1, ↓reduceIte, Int.cast_one, Nat.cast_one]
      ring
    · simp only [h1, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.cast_neg, Int.cast_one,
        Nat.cast_zero]
      ring
  have hu_sq_mod3 : ∀ i ∈ Finset.univ.erase last, ((u i : ZMod 3) ^ 2) = 1 := by
    intro i hi
    have hi_ne : i ≠ last := Finset.ne_of_mem_erase hi
    have hi_lt : i.val + 1 < 4 * n := by
      have h1 : i.val ≠ 4 * n - 1 := fun h => hi_ne (Fin.ext h)
      omega
    have hprime : Nat.Prime (rowBin n H i) := (hPrime i hi_lt).1
    have hne3 : rowBin n H i ≠ 3 := rowBin_ne_three hn2 H hPM hHHT hLast i hi_lt
    have hndvd : ¬ (3 ∣ rowBin n H i) := by
      intro hdvd
      exact hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp hdvd).symm
    have hr_ne : (rowBin n H i : ZMod 3) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    have h2_ne : (2 : ZMod 3) ≠ 0 := by decide
    have hu_ne : (u i : ZMod 3) ≠ 0 := by
      rw [hu_mod3 i]
      exact mul_ne_zero h2_ne hr_ne
    exact zmod3_sq_eq_one (u i : ZMod 3) hu_ne
  have hZ3 := congrArg (Int.cast : ℤ → ZMod 3) hsum_sq
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hZ3
  have hn_mod3 : (n : ZMod 3) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨N + 1, rfl⟩
  rw [hn_mod3] at hZ3
  have hrhs : (16 : ZMod 3) * (0 : ZMod 3) ^ 2 = 0 := by simp
  rw [hrhs] at hZ3
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)] at hZ3
  rw [hu_last] at hZ3
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hZ3
  rw [Finset.sum_congr rfl hu_sq_mod3] at hZ3
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hZ3
  have hcard_mod3 : ((4 * n - 1 : ℕ) : ZMod 3) = 2 := by
    have h4n1 : 4 * n - 1 = 3 * (4 * N + 3) + 2 := by omega
    rw [h4n1]
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3]
    norm_num
  rw [hcard_mod3] at hZ3
  exact absurd hZ3 (by decide)

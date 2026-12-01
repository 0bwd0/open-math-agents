import OMAStatements.S_mo_180597

namespace OMA.X_mo_180597

open OMA.S_mo_180597

def tbl : List ℤ := [1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2, 3, -4, 5, -6, 7, -7, 6, -4, 1, 3, -8, 14, -21, 28, -34, 38, -40, 38, -31, 18, 2, -29, 62, -99, 139, -178, 211, -232, 234, -210, 154, -62, -70, 242, -449, 680, -917, 1135, -1303, 1386, -1344, 1136, -725, 85, 794, -1898, 3183, -4571, 5944, -7142, 7966, -8190, 7574, -5888, 2938, 1398, -7131, 14118, -22021, 30280, -38095, 44432, -48051, 47572, -41579, 28768, -8138, -20792, 57744, -101444, 149404, -197766, 241242, -273196, 285913, -271079, 220498, -127048, -14132, 204286, -439600, 709820, -997100, 1275292, -1509910, 1659008, -1675218, 1509126, -1114097, 452506, 496811]

def r (n : ℕ) : ℤ := tbl.getD n 0

def cc (n : ℕ) : ℤ := if (List.range (n + 1)).any (fun k => decide (k ^ 3 = n)) then 1 else 0

theorem coeffC (n : ℕ) : PowerSeries.coeff n C = cc n := by
  unfold C cc
  rw [PowerSeries.coeff_mk]
  have : (∃ k : ℕ, k ^ 3 = n) ↔ (List.range (n + 1)).any (fun k => decide (k ^ 3 = n)) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, List.mem_range.mpr ?_, by simpa using hk⟩
      have : k ≤ k ^ 3 := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h]; simp
        · calc k = k ^ 1 := (pow_one k).symm
            _ ≤ k ^ 3 := Nat.pow_le_pow_right h (by norm_num)
      omega
    · rintro ⟨k, _, hk⟩; exact ⟨k, by simpa using hk⟩
  by_cases h : ∃ k : ℕ, k ^ 3 = n
  · rw [if_pos h, if_pos (this.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]

set_option maxRecDepth 100000 in
theorem rec_check : ∀ n, n ≤ 101 →
    r n = (if n = 0 then 1 else 0) - ∑ i ∈ Finset.range n, r i * cc (n - i) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem list_check : (List.range 12).map r = [1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2, 3] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem parity_check : ∀ n, n ≤ 101 → (Odd (r n) ↔ n ∈ S) := by
  decide +kernel

theorem coeff_eq (R : PowerSeries ℤ) (hR : R * C = 1) : ∀ n, n ≤ 101 → PowerSeries.coeff n R = r n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h := congrArg (PowerSeries.coeff n) hR
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, PowerSeries.coeff_one] at h
    simp only [coeffC, Nat.sub_self] at h
    have hc0 : cc 0 = 1 := by decide
    rw [hc0, mul_one] at h
    have hsum : ∑ i ∈ Finset.range n, PowerSeries.coeff i R * cc (n - i) =
        ∑ i ∈ Finset.range n, r i * cc (n - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih i (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hi; omega)]
    rw [hsum] at h
    rw [rec_check n hn]
    split_ifs at h ⊢ <;> linarith

end OMA.X_mo_180597

open OMA.X_mo_180597 in
theorem OMA.solution : type_of% @OMA.S_mo_180597.main := by
  have hC0 : PowerSeries.constantCoeff OMA.S_mo_180597.C = ((1 : ℤˣ) : ℤ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeffC]
    decide
  refine ⟨⟨PowerSeries.invOfUnit OMA.S_mo_180597.C 1, ?_⟩, fun R hR => ⟨?_, fun n hn => ?_⟩⟩
  · rw [mul_comm]; exact PowerSeries.mul_invOfUnit _ _ hC0
  · rw [← list_check]
    apply List.map_congr_left
    intro n hn
    exact coeff_eq R hR n (by simp at hn; omega)
  · rw [coeff_eq R hR n hn]
    exact parity_check n hn

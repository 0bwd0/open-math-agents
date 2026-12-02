import OMAStatements.S_mo_180597
import Mathlib

namespace OMA.P180597

def T : List ℤ := [1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2, 3, -4, 5, -6, 7, -7, 6, -4, 1, 3, -8, 14, -21, 28, -34, 38, -40, 38, -31, 18, 2, -29, 62, -99, 139, -178, 211, -232, 234, -210, 154, -62, -70, 242, -449, 680, -917, 1135, -1303, 1386, -1344, 1136, -725, 85, 794, -1898, 3183, -4571, 5944, -7142, 7966, -8190, 7574, -5888, 2938, 1398, -7131, 14118, -22021, 30280, -38095, 44432, -48051, 47572, -41579, 28768, -8138, -20792, 57744, -101444, 149404, -197766, 241242, -273196, 285913, -271079, 220498, -127048, -14132, 204286, -439600, 709820, -997100, 1275292, -1509910, 1659008, -1675218, 1509126, -1114097, 452506, 496811]

def cc (n : ℕ) : ℤ := if n = 0 ∨ n = 1 ∨ n = 8 ∨ n = 27 ∨ n = 64 then 1 else 0

def lsum (n : ℕ) : ℤ := ((List.range n).map fun i => T.getD i 0 * cc (n - i)).sum

set_option maxRecDepth 100000 in
theorem check : ∀ n < 102, T.getD n 0 = (if n = 0 then 1 else 0) - lsum n := by decide

set_option maxRecDepth 100000 in
theorem check2 : ∀ n < 102, (T.getD n 0 % 2 = 1 ↔ n ∈ OMA.S_mo_180597.S) := by decide

set_option maxRecDepth 100000 in
theorem check3 : (List.range 12).map (fun n => T.getD n 0) = [1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2, 3] := by
  decide

theorem coeffC (n : ℕ) (hn : n ≤ 101) : PowerSeries.coeff n OMA.S_mo_180597.C = cc n := by
  unfold OMA.S_mo_180597.C cc
  rw [PowerSeries.coeff_mk]
  have key : (∃ k : ℕ, k ^ 3 = n) ↔ (n = 0 ∨ n = 1 ∨ n = 8 ∨ n = 27 ∨ n = 64) := by
    constructor
    · rintro ⟨k, rfl⟩
      have hk : k < 5 := by
        by_contra hk
        have : 5 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      interval_cases k <;> simp
    · rintro (h | h | h | h | h)
      · exact ⟨0, by rw [h]; norm_num⟩
      · exact ⟨1, by rw [h]; norm_num⟩
      · exact ⟨2, by rw [h]; norm_num⟩
      · exact ⟨3, by rw [h]; norm_num⟩
      · exact ⟨4, by rw [h]; norm_num⟩
  by_cases h : n = 0 ∨ n = 1 ∨ n = 8 ∨ n = 27 ∨ n = 64
  · rw [if_pos (key.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]

theorem sum_eq (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

theorem coeffR (R : PowerSeries ℤ) (hR : R * OMA.S_mo_180597.C = 1) :
    ∀ n, n ≤ 101 → PowerSeries.coeff n R = T.getD n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have h := congrArg (PowerSeries.coeff n) hR
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, PowerSeries.coeff_one] at h
  simp only [Nat.sub_self] at h
  rw [coeffC 0 (by omega)] at h
  have hs : ∑ k ∈ Finset.range n, PowerSeries.coeff k R * PowerSeries.coeff (n - k) OMA.S_mo_180597.C
      = lsum n := by
    rw [lsum, ← sum_eq]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ih k hk (by omega), coeffC (n - k) (by omega)]
  rw [hs] at h
  have hc := check n (by omega)
  have : cc 0 = 1 := by decide
  rw [this] at h
  linarith

end OMA.P180597

theorem OMA.solution : type_of% @OMA.S_mo_180597.main := by
  refine ⟨⟨PowerSeries.invOfUnit OMA.S_mo_180597.C 1, ?_⟩, ?_⟩
  · rw [mul_comm]
    apply PowerSeries.mul_invOfUnit
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, OMA.P180597.coeffC 0 (by omega)]
    decide
  · intro R hR
    have hc := OMA.P180597.coeffR R hR
    refine ⟨?_, ?_⟩
    · rw [← OMA.P180597.check3]
      apply List.map_congr_left
      intro x hx
      rw [List.mem_range] at hx
      exact hc x (by omega)
    · intro n hn
      rw [hc n hn, Int.odd_iff]
      exact OMA.P180597.check2 n (by omega)

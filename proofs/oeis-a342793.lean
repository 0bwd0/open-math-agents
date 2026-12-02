import OMAStatements.S_oeis_a342793
import Mathlib

open OMA.S_oeis_a342793 in
def OMA.winv : List Bool → ℕ
  | [] => 0
  | true :: l => 3 * OMA.winv l + 3
  | false :: l => OMA.winv l + OMA.winv l / 2 + 1

open OMA.S_oeis_a342793 in
theorem OMA.w_winv (l : List Bool) : w (OMA.winv l) = l := by
  induction l with
  | nil => simp [OMA.winv, w]
  | cons b l ih =>
    cases b with
    | true =>
      have h1 : OMA.winv (true :: l) = (3 * OMA.winv l + 2) + 1 := by simp [OMA.winv]
      rw [h1, w]
      have h2 : (3 * OMA.winv l + 2 + 1) % 3 = 0 := by omega
      have h3 : (3 * OMA.winv l + 2) / 3 = OMA.winv l := by omega
      rw [if_pos h2, h3, ih]
    | false =>
      have h1 : OMA.winv (false :: l) = (OMA.winv l + OMA.winv l / 2) + 1 := by simp [OMA.winv]
      rw [h1, w]
      have h2 : ¬ (OMA.winv l + OMA.winv l / 2 + 1) % 3 = 0 := by omega
      have h3 : (OMA.winv l + OMA.winv l / 2) - (OMA.winv l + OMA.winv l / 2) / 3 = OMA.winv l := by omega
      rw [if_neg h2, h3, ih]

open OMA.S_oeis_a342793 in
theorem OMA.winv_w (n : ℕ) : OMA.winv (w n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [w, OMA.winv]
    · rw [w]
      split_ifs with h
      · have := ih (n / 3) (by omega)
        simp only [OMA.winv, this]
        omega
      · have := ih (n - n / 3) (by omega)
        simp only [OMA.winv, this]
        omega

def OMA.fb : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (OMA.fb l)

theorem OMA.fb_bits (n : ℕ) : OMA.fb (Nat.bits n) = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [OMA.fb]
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    simp [OMA.fb, ih]

theorem OMA.bits_rev (n : ℕ) (hn : n ≠ 0) : ∃ t, (Nat.bits n).reverse = true :: t := by
  induction n using Nat.binaryRec' with
  | zero => exact absurd rfl hn
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb]
    by_cases h0 : n = 0
    · subst h0
      have := hb rfl
      subst this
      exact ⟨[], by simp⟩
    · obtain ⟨t, ht⟩ := ih h0
      exact ⟨t ++ [b], by simp [List.reverse_cons, ht]⟩

theorem OMA.bits_surj (L : List Bool) : ∃ n, Nat.bits n = L ++ [true] := by
  induction L with
  | nil => exact ⟨1, by simp⟩
  | cons b L ih =>
    obtain ⟨n, hn⟩ := ih
    have hn0 : n ≠ 0 := by
      intro h
      subst h
      simp at hn
    refine ⟨Nat.bit b n, ?_⟩
    rw [Nat.bits_append_bit n b (fun h => absurd h hn0), hn]
    rfl

open OMA.S_oeis_a342793 in
theorem OMA.a_eq (n : ℕ) (t : List Bool) (ht : (Nat.bits n).reverse = true :: t) :
    a n = OMA.winv t + 1 := by
  have hS : {m : ℕ | 1 ≤ m ∧ w m = (Nat.bits n).reverse} = {3 * OMA.winv t + 3} := by
    ext m
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, ht]
    constructor
    · rintro ⟨_, hm⟩
      have := OMA.winv_w m
      rw [hm] at this
      simp only [OMA.winv] at this
      omega
    · rintro rfl
      refine ⟨by omega, ?_⟩
      have := OMA.w_winv (true :: t)
      simpa [OMA.winv] using this
  unfold a A342786
  rw [hS, csInf_singleton]
  omega

open OMA.S_oeis_a342793 in
theorem OMA.solution : type_of% @OMA.S_oeis_a342793.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨t, ht⟩ := OMA.bits_rev n (by simp at hn; omega)
    simp only [Set.mem_setOf_eq]
    rw [OMA.a_eq n t ht]
    omega
  · intro n hn n' hn' hnn
    obtain ⟨t, ht⟩ := OMA.bits_rev n (by simp at hn; omega)
    obtain ⟨t', ht'⟩ := OMA.bits_rev n' (by simp at hn'; omega)
    rw [OMA.a_eq n t ht, OMA.a_eq n' t' ht'] at hnn
    have h1 : OMA.winv t = OMA.winv t' := by omega
    have h2 : t = t' := by
      rw [← OMA.w_winv t, ← OMA.w_winv t', h1]
    have h3 : Nat.bits n = Nat.bits n' := by
      rw [← List.reverse_reverse (Nat.bits n), ← List.reverse_reverse (Nat.bits n'), ht, ht', h2]
    rw [← OMA.fb_bits n, ← OMA.fb_bits n', h3]
  · intro m hm
    simp only [Set.mem_setOf_eq] at hm
    obtain ⟨n, hn⟩ := OMA.bits_surj (w (m - 1)).reverse
    have ht : (Nat.bits n).reverse = true :: w (m - 1) := by
      rw [hn]; simp
    have hn0 : n ≠ 0 := by
      intro h; subst h; simp at hn
    refine ⟨n, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq]; omega
    · rw [OMA.a_eq n _ ht, OMA.winv_w]
      omega

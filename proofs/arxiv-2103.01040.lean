import OMAStatements.S_arxiv_2103_01040
import Mathlib

namespace W291A
open OMA.S_arxiv_2103_01040

def F (w : ℕ → ℕ) (x : ℕ) : ℕ :=
  ∑ j ∈ bits x, w ((bits x).filter (fun i => j < i)).card * (j + 1)

lemma mem_bits {x i : ℕ} : i ∈ bits x ↔ x.testBit i := by
  simp [bits]

lemma bits_add {n k : ℕ} (hk : k < 2 ^ n) : bits (2 ^ n + k) = insert n (bits k) := by
  ext i
  simp only [mem_bits, Finset.mem_insert]
  rcases lt_trichotomy i n with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h k]; simp [h.ne]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk]; simp
  · have h1 : 2 ^ n + k < 2 ^ i := by
      have : 2 ^ (n+1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at this; omega
    have h2 : k < 2 ^ i := by omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]; simp [h.ne']

lemma lt_of_mem {n k j : ℕ} (hk : k < 2 ^ n) (h : j ∈ bits k) : j < n := by
  by_contra hc
  rw [mem_bits] at h
  have : k < 2 ^ j := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.testBit_lt_two_pow this] at h
  exact Bool.false_ne_true h

lemma F_add (w : ℕ → ℕ) {n k : ℕ} (hk : k < 2 ^ n) :
    F w (2 ^ n + k) = F (fun c => w (c + 1)) k + w 0 * (n + 1) := by
  unfold F
  rw [bits_add hk]
  have hn : n ∉ bits k := fun h => lt_irrefl _ (lt_of_mem hk h)
  rw [Finset.sum_insert hn]
  have e1 : (insert n (bits k)).filter (fun i => n < i) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | h) hi
    · exact lt_irrefl _ hi
    · exact lt_asymm hi (lt_of_mem hk h)
  rw [e1, Finset.card_empty, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := lt_of_mem hk hj
  rw [Finset.filter_insert, if_pos hjn, Finset.card_insert_of_notMem]
  simp [hn]

def SS (w : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range (2 ^ n), F w k

lemma SS_succ (w : ℕ → ℕ) (n : ℕ) :
    SS w (n + 1) = SS w n + SS (fun c => w (c + 1)) n + 2 ^ n * (w 0 * (n + 1)) := by
  unfold SS
  rw [pow_succ, mul_two, Finset.sum_range_add]
  rw [add_assoc]
  congr 1
  rw [Finset.sum_congr rfl (fun k hk => F_add w (Finset.mem_range.mp hk)),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma F_succ (w : ℕ → ℕ) (x : ℕ) : F (fun c => w c + 1) x = F w x + F (fun _ => 1) x := by
  unfold F
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma S1 (n : ℕ) : 4 * (SS (fun _ => 1) n : ℤ) = n * (n + 1) * 2 ^ n := by
  induction n with
  | zero => simp [SS, F, bits]
  | succ n ih =>
    rw [SS_succ]; push_cast; rw [mul_add, mul_add, ih]; ring

lemma S2 (n : ℕ) : 24 * (SS (fun c => c) n : ℤ) = ((n:ℤ) - 1) * n * (n + 1) * 2 ^ n := by
  induction n with
  | zero => simp [SS, F, bits]
  | succ n ih =>
    rw [SS_succ]
    have : SS (fun c => c + 1) n = SS (fun c => c) n + SS (fun _ => 1) n := by
      unfold SS; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; exact F_succ (fun c => c) k
    rw [this]; push_cast
    have h1 := S1 n
    linear_combination 2 * ih + 6 * h1

lemma S3 (n : ℕ) : 24 * (SS (fun c => c - 1) n : ℤ) =
    2 ^ n * ((n:ℤ)^3 - 6 * n^2 + 17 * n - 24) + 24 := by
  induction n with
  | zero => simp [SS, F, bits]
  | succ n ih =>
    rw [SS_succ]
    have e : (fun c => c + 1 - 1) = (fun c : ℕ => c) := by funext c; omega
    simp only [e]
    push_cast
    have h2 := S2 n
    simp only [zero_mul, mul_zero, add_zero]
    linear_combination ih + h2

lemma P1 (N : ℕ) : 2 * ∑ j ∈ Finset.range N, ((j : ℤ) + 1) = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma P2 (N : ℕ) : 3 * ∑ i ∈ Finset.range N, ((i : ℤ) * (i + 1)) = (N - 1) * N * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma P3 (N : ℕ) : ∑ i ∈ Finset.range N, ((i : ℤ) + 1) * (i + 2) * 2 ^ i =
    2 ^ N * ((N:ℤ)^2 - N + 2) - 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

end W291A

open W291A in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_01040.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hL : (∑ k ∈ Finset.range (2 ^ (m + 2)), OMA.S_arxiv_2103_01040.alpha k : ℕ) =
      SS (fun c => c - 1) (m + 2) := rfl
  rw [hL]
  have h3 := S3 (m + 2)
  have e : m + 2 - 2 = m := by omega
  simp only [e]
  have hR : ∀ i : ℕ, 2 * ∑ j ∈ Finset.range i, ((j : ℤ) + 1) * (2 ^ m - 2 ^ (i - 1)) =
      (i:ℤ) * (i + 1) * 2 ^ m - (i:ℤ) * (i + 1) * 2 ^ (i - 1) := by
    intro i
    rw [← Finset.sum_mul, ← mul_assoc, P1]; ring
  have hsplit : 2 * ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range i,
      ((j : ℤ) + 1) * (2 ^ m - 2 ^ (i - 1)) =
      ∑ i ∈ Finset.range (m + 2), ((i:ℤ) * (i + 1) * 2 ^ m - (i:ℤ) * (i + 1) * 2 ^ (i - 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hR i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsplit
  have hA : ∑ i ∈ Finset.range (m + 2), (i:ℤ) * (i + 1) * 2 ^ (i - 1) =
      ∑ i ∈ Finset.range (m + 1), ((i:ℤ) + 1) * (i + 2) * 2 ^ i := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [hA, P3] at hsplit
  have hB := P2 (m + 2)
  push_cast at h3 hB hsplit
  have h24 : 24 * ((SS (fun c => c - 1) (m + 2) : ℕ) : ℤ) = 24 * ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range i,
      ((j : ℤ) + 1) * (2 ^ m - 2 ^ (i - 1)) := by
    linear_combination h3 - 12 * hsplit - 4 * 2 ^ m * hB
  omega

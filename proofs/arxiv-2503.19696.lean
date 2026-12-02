import OMAStatements.S_arxiv_2503_19696
import Mathlib

namespace W287C

noncomputable def a (n : ℤ) : ℤ := ⌊(n : ℝ) * Real.goldenRatio⌋

theorem frac_bounds (n : ℤ) (hn : n ≠ 0) :
    0 < (n : ℝ) * Real.goldenRatio - (a n : ℝ) ∧ (n : ℝ) * Real.goldenRatio - (a n : ℝ) < 1 := by
  have h1 : (a n : ℝ) ≤ (n : ℝ) * Real.goldenRatio := Int.floor_le _
  have h2 : (n : ℝ) * Real.goldenRatio < (a n : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨?_, by linarith⟩
  rcases h1.lt_or_eq with h | h
  · linarith
  · exfalso
    exact (Real.goldenRatio_irrational.intCast_mul hn).ne_int (a n) h.symm

theorem aa (n : ℤ) (hn : n ≠ 0) : a (a n) = a n + n - 1 := by
  obtain ⟨f0, f1⟩ := frac_bounds n hn
  have hsq := Real.goldenRatio_sq
  have hg1 := Real.one_lt_goldenRatio
  have hg2 := Real.goldenRatio_lt_two
  set f := (n : ℝ) * Real.goldenRatio - (a n : ℝ) with hf
  have key : ((a n : ℤ) : ℝ) * Real.goldenRatio = (a n : ℝ) + n - f * (Real.goldenRatio - 1) := by
    have : (a n : ℝ) = n * Real.goldenRatio - f := by rw [hf]; ring
    rw [this]; linear_combination (n : ℝ) * hsq
  have e : a (a n) = ⌊((a n : ℤ) : ℝ) * Real.goldenRatio⌋ := rfl
  rw [e, Int.floor_eq_iff, key]
  push_cast
  constructor <;> nlinarith

theorem ab (n : ℤ) (hn : n ≠ 0) : a (a n + n) = 2 * a n + n := by
  obtain ⟨f0, f1⟩ := frac_bounds n hn
  have hsq := Real.goldenRatio_sq
  have hg1 := Real.one_lt_goldenRatio
  have hg2 := Real.goldenRatio_lt_two
  set f := (n : ℝ) * Real.goldenRatio - (a n : ℝ) with hf
  have key : ((a n + n : ℤ) : ℝ) * Real.goldenRatio = 2 * (a n : ℝ) + n + f * (2 - Real.goldenRatio) := by
    have : (a n : ℝ) = n * Real.goldenRatio - f := by rw [hf]; ring
    push_cast
    rw [this]; linear_combination (n : ℝ) * hsq
  have e : a (a n + n) = ⌊((a n + n : ℤ) : ℝ) * Real.goldenRatio⌋ := rfl
  rw [e, Int.floor_eq_iff, key]
  push_cast
  constructor <;> nlinarith

theorem a_pos (n : ℤ) (hn : 0 < n) : 0 < a n := by
  unfold a
  rw [Int.floor_pos]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Real.one_lt_goldenRatio]

theorem a_lt (m m' : ℤ) (h : m < m') : a m < a m' := by
  have h1 : (a m : ℝ) ≤ (m : ℝ) * Real.goldenRatio := Int.floor_le _
  have hm : (m : ℝ) + 1 ≤ m' := by exact_mod_cast h
  have : a m + 1 ≤ a m' := by
    have e : a m' = ⌊(m' : ℝ) * Real.goldenRatio⌋ := rfl
    rw [e, Int.le_floor]
    push_cast
    nlinarith [Real.one_lt_goldenRatio]
  omega

noncomputable def g (i : ℕ) (m : ℤ) : ℤ := (Nat.fib (i + 1) : ℤ) * a m + (Nat.fib i : ℤ) * m

theorem g_lt (i : ℕ) (m m' : ℤ) (h : m < m') : g i m < g i m' := by
  unfold g
  have h1 := a_lt m m' h
  have hf : (0 : ℤ) < Nat.fib (i + 1) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos i)
  have hf0 : (0 : ℤ) ≤ Nat.fib i := by positivity
  nlinarith

theorem g_inj (i : ℕ) (m m' : ℤ) (h : g i m = g i m') : m = m' := by
  rcases lt_trichotomy m m' with h' | h' | h'
  · exact absurd h (ne_of_lt (g_lt i m m' h'))
  · exact h'
  · exact absurd h (ne_of_gt (g_lt i m' m h'))

theorem g_a (i : ℕ) (n : ℤ) (hn : n ≠ 0) : g i (a n) = g (i + 1) n - Nat.fib (i + 1) := by
  unfold g
  rw [aa n hn, Nat.fib_add_two]
  push_cast; ring

theorem g_b (i : ℕ) (n : ℤ) (hn : n ≠ 0) : g i (a n + n) = g (i + 2) n := by
  unfold g
  rw [ab n hn, show i + 2 + 1 = (i + 1) + 2 by ring, Nat.fib_add_two, Nat.fib_add_two]
  push_cast; ring

theorem partition (m : ℤ) (hm : 0 < m) :
    ((∃ n, 0 < n ∧ a n = m) ∨ (∃ n, 0 < n ∧ a n + n = m)) ∧
    ¬ ((∃ n, 0 < n ∧ a n = m) ∧ (∃ n, 0 < n ∧ a n + n = m)) := by
  have hc : Real.goldenRatio.HolderConjugate (Real.goldenRatio + 1) := by
    rw [Real.holderConjugate_iff_eq_conjExponent Real.one_lt_goldenRatio]
    have h1 : Real.goldenRatio - 1 ≠ 0 := by linarith [Real.one_lt_goldenRatio]
    rw [eq_div_iff h1]
    linear_combination Real.goldenRatio_sq
  have H := Irrational.beattySeq_symmDiff_beattySeq_pos hc Real.goldenRatio_irrational
  have hmem : m ∈ {n : ℤ | 0 < n} := hm
  rw [← H, Set.mem_symmDiff] at hmem
  have e1 : ∀ k, beattySeq Real.goldenRatio k = a k := fun k => rfl
  have e2 : ∀ k : ℤ, beattySeq (Real.goldenRatio + 1) k = a k + k := by
    intro k
    unfold beattySeq a
    rw [mul_add, mul_one, Int.floor_add_intCast]
  simp only [Set.mem_ofPred_eq, e1, e2] at hmem
  constructor
  · rcases hmem with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨h1, h2⟩
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩
    · exact h h2
    · exact h h1

end W287C

open W287C in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19696.main := by
  have ht : ∀ i j n, OMA.S_arxiv_2503_19696.term i j n = g i n - j := fun _ _ _ => rfl
  intro i j
  constructor
  · ext z
    simp only [OMA.S_arxiv_2503_19696.part, Set.mem_union, Set.mem_ofPred_eq, ht]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rcases (partition m hm).1 with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
      · left; exact ⟨n, hn, by rw [g_a i n hn.ne']; ring⟩
      · right; exact ⟨n, hn, by rw [g_b i n hn.ne']⟩
    · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
      · exact ⟨a n, a_pos n hn, by rw [g_a i n hn.ne']; ring⟩
      · exact ⟨a n + n, by linarith [a_pos n hn], by rw [g_b i n hn.ne']⟩
  · rw [Set.disjoint_left]
    rintro z ⟨n, hn, rfl⟩ ⟨n', hn', h⟩
    simp only [ht] at h
    have h2 : g i (a n) = g i (a n' + n') := by
      rw [g_a i n hn.ne', g_b i n' hn'.ne']; linarith
    have h3 := g_inj i _ _ h2
    have hp : 0 < a n := a_pos n hn
    exact (partition (a n) hp).2 ⟨⟨n, hn, rfl⟩, ⟨n', hn', h3.symm⟩⟩

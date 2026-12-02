import OMAStatements.S_oeis_a172294
import Mathlib

namespace OMA.A172294Aux
open OMA.S_oeis_a172294

theorem radius_eq (s t : ℕ) (ht : t < 8 * (s + 1)) : radius ((2 * s + 1) ^ 2 + t) = s + 1 := by
  unfold radius
  have h1 : 2 * s + 1 ≤ Nat.sqrt ((2 * s + 1) ^ 2 + t) := by
    rw [Nat.le_sqrt]; nlinarith
  have h2 : Nat.sqrt ((2 * s + 1) ^ 2 + t) < 2 * s + 3 := by
    rw [Nat.sqrt_lt]; nlinarith
  omega

theorem pos_eq (s t : ℕ) (ht : t < 8 * (s + 1)) :
    spiralPosition ((2 * s + 1) ^ 2 + t) = shellPosition (s + 1) t := by
  unfold spiralPosition
  rw [if_neg (by positivity), radius_eq s t ht]
  congr 1
  unfold shellStart
  have : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
  rw [this]; omega

theorem decomp (n : ℕ) (hn : 1 ≤ n) : ∃ s t, t < 8 * (s + 1) ∧ n = (2 * s + 1) ^ 2 + t := by
  set q := Nat.sqrt n with hq
  have h1 : q * q ≤ n := Nat.sqrt_le n
  have h2 : n < (q + 1) * (q + 1) := Nat.lt_succ_sqrt n
  have hq1 : 1 ≤ q := by rw [hq, Nat.le_sqrt]; omega
  obtain ⟨s, hs⟩ : ∃ s, q = 2 * s + 1 ∨ q = 2 * s + 2 := ⟨(q - 1) / 2, by omega⟩
  rcases hs with hs | hs
  · refine ⟨s, n - (2 * s + 1) ^ 2, ?_, ?_⟩
    · rw [hs] at h1 h2
      have : (2 * s + 1) ^ 2 = (2 * s + 1) * (2 * s + 1) := by ring
      have : (2 * s + 1 + 1) * (2 * s + 1 + 1) = (2 * s + 1) * (2 * s + 1) + 4 * s + 3 := by ring
      omega
    · rw [hs] at h1
      have : (2 * s + 1) ^ 2 = (2 * s + 1) * (2 * s + 1) := by ring
      omega
  · refine ⟨s, n - (2 * s + 1) ^ 2, ?_, ?_⟩
    · rw [hs] at h1 h2
      have : (2 * s + 1) ^ 2 = (2 * s + 1) * (2 * s + 1) := by ring
      have : (2 * s + 2 + 1) * (2 * s + 2 + 1) = (2 * s + 1) * (2 * s + 1) + 8 * s + 8 := by ring
      omega
    · rw [hs] at h1
      have : (2 * s + 1) ^ 2 = (2 * s + 1) * (2 * s + 1) := by ring
      have : (2 * s + 2) * (2 * s + 2) = (2 * s + 1) * (2 * s + 1) + 4 * s + 3 := by ring
      omega

theorem shell_adj (r t : ℕ) (hr : 1 ≤ r) (ht : t + 1 < 8 * r) :
    adjacent (shellPosition r t) (shellPosition r (t + 1)) := by
  unfold adjacent shellPosition
  split_ifs <;> dsimp only <;> push_cast <;> omega

theorem succ_adj (n : ℕ) : adjacent (spiralPosition n) (spiralPosition (n + 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := pos_eq 0 0 (by norm_num)
    norm_num at this
    rw [this]
    unfold spiralPosition adjacent shellPosition
    simp
  obtain ⟨s, t, ht, rfl⟩ := decomp n hn
  by_cases h : t + 1 < 8 * (s + 1)
  · rw [pos_eq s t ht, add_assoc, pos_eq s (t + 1) h]
    exact shell_adj (s + 1) t (by omega) h
  · have ht' : t = 8 * s + 7 := by omega
    have e : (2 * s + 1) ^ 2 + t + 1 = (2 * (s + 1) + 1) ^ 2 + 0 := by subst ht'; ring
    rw [pos_eq s t ht, e, pos_eq (s + 1) 0 (by omega)]
    subst ht'
    unfold adjacent shellPosition
    split_ifs <;> dsimp only <;> push_cast <;> omega

theorem adj_symm {a b : ℤ × ℤ} (h : adjacent a b) : adjacent b a := by
  unfold adjacent at *; omega

end OMA.A172294Aux

open OMA.S_oeis_a172294 OMA.A172294Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a172294.main := by
  intro hJ
  have key : ∀ n ∈ jewels, 1 ≤ n ∧ (n - 1).Prime ∧ (n - 1 + 2).Prime := by
    intro n hn
    have h1 : (n + 1).Prime := hn (n + 1) (succ_adj n)
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd h1 (by norm_num)
      · exact h
    have h2 : (n - 1).Prime := by
      apply hn
      have := succ_adj (n - 1)
      rw [Nat.sub_add_cancel hn1] at this
      exact adj_symm this
    refine ⟨hn1, h2, ?_⟩
    have : n - 1 + 2 = n + 1 := by omega
    rw [this]; exact h1
  have himg : (fun n => n - 1) '' jewels ⊆ {p : ℕ | p.Prime ∧ (p + 2).Prime} := by
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨(key n hn).2.1, (key n hn).2.2⟩
  refine Set.Infinite.mono himg (hJ.image ?_)
  intro a ha b hb hab
  have := (key a ha).1
  have := (key b hb).1
  simp only at hab
  omega


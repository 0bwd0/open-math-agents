import OMAStatements.S_mo_158121
import Mathlib
open OMA.S_mo_158121
open scoped BigOperators

private lemma bound {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℕ) : rowRank M ≤ m := by
  unfold rowRank
  apply csSup_le
  · exact ⟨0, ∅, by simp [independent], rfl⟩
  rintro d ⟨s, _, rfl⟩
  simpa using s.card_le_univ

theorem OMA.solution : type_of% @OMA.S_mo_158121.main := by
  classical
  intro n hn
  let M : Matrix (Fin n) (Fin 3) ℕ := fun i => ![1, i.val, i.val ^ 2]
  refine ⟨M, le_antisymm (bound M) ?_, ?_, bound _⟩
  · unfold rowRank
    apply le_csSup
    · refine ⟨n, ?_⟩
      rintro d ⟨s, _, rfl⟩
      simpa using s.card_le_univ
    refine ⟨Finset.univ, ?_, by simp⟩
    intro i hi k hk c hc he
    have h0 : (k : ℤ) = ∑ t, (c t : ℤ) := by exact_mod_cast (show k = ∑ t, c t by simpa [M] using he 0)
    have h1 : (k : ℤ) * i.val = ∑ t, (c t : ℤ) * t.val := by exact_mod_cast (show k * i.val = ∑ t, c t * t.val by simpa [M] using he 1)
    have h2 : (k : ℤ) * i.val ^ 2 = ∑ t, (c t : ℤ) * t.val ^ 2 := by exact_mod_cast (show k * i.val ^ 2 = ∑ t, c t * t.val ^ 2 by simpa [M] using he 2)
    have hz : ∑ t, (c t : ℤ) * ((t.val : ℤ) - i.val)^2 = 0 := by
      calc
        _ = ∑ t, ((c t : ℤ) * t.val^2 - (2 * i.val : ℤ) * ((c t : ℤ) * t.val) + (i.val : ℤ)^2 * c t) := by apply Finset.sum_congr rfl; intros; ring
        _ = 0 := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← h0, ← h1, ← h2]; ring
    have hall : ∀ t, c t = 0 := by
      intro t
      by_cases ht : t = i
      · simpa [ht] using hc
      have hle := Finset.single_le_sum (f := fun t : Fin n => (c t : ℤ) * ((t.val : ℤ) - i.val)^2) (fun t _ => by positivity) (Finset.mem_univ t)
      rw [hz] at hle
      have hne : (t.val : ℤ) ≠ i.val := by exact_mod_cast (fun h => ht (Fin.ext h) : t.val ≠ i.val)
      have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      by_contra h
      have hp' : (0 : ℤ) < c t := by exact_mod_cast Nat.pos_of_ne_zero h
      exact (not_lt_of_ge hle) (mul_pos hp' hp)
    simp [hall] at h0
    omega
  · apply Nat.sInf_le
    exact ⟨M, 1, (Matrix.mul_one M).symm⟩

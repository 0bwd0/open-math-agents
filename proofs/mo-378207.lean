import OMAStatements.S_mo_378207
import Mathlib
open OMA.S_mo_378207
private theorem transpose {n : ℕ} (A : Finset (Vertex n)) (x : Vertex n) : cost A x = ∑ i, flips A i (x i) := by
  unfold cost OMA.S_mo_378207.dist flips
  exact Finset.sum_comm
private theorem attains {n : ℕ} (A : Finset (Vertex n)) : cost A (median A) = score A := by
  rw [transpose]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : flips A i false ≤ flips A i true
  · simp [median, h]
  · simp [median, h, min_eq_right (le_of_not_ge h)]
private theorem lower {n : ℕ} (A : Finset (Vertex n)) (x : Vertex n) : score A ≤ cost A x := by
  rw [transpose]
  apply Finset.sum_le_sum
  intro i hi
  cases x i
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem OMA.solution : type_of% @OMA.S_mo_378207.main := by
  intro n S
  have h : (cuts S).Nonempty := by
    exact ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨A, ha, hm⟩ := Finset.exists_min_image (cuts S) (fun B => score B + score (S \ B)) h
  refine ⟨A, ha, by rw [attains, attains], hm, ?_⟩
  intro B hb x y
  exact (hm B hb).trans (Nat.add_le_add (lower B x) (lower (S \ B) y))

import Mathlib

/-! # Ramanujan Digraphs?
https://mathoverflow.net/questions/126440

An improved lower bound: Λ(d) ≥ √(2d−1), in eventual variational form.
The adjacency matrix is encoded by its finite sets of out-neighbors. -/
namespace OMA.S_mo_126440

open Finset

def act {n : ℕ} (S : Fin n → Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ S i, x j

theorem main : ∀ d : ℕ, 2 ≤ d → ∀ t : ℝ, 0 ≤ t → t < 2 * (d : ℝ) - 1 →
    ∃ N : ℕ, ∀ n ≥ N, ∀ S : Fin n → Finset (Fin n),
      (∀ i, (S i).card = d) → (∀ j, (univ.filter (fun i => j ∈ S i)).card = d) →
      ∃ x : Fin n → ℝ, (∑ j, x j) = 0 ∧ 0 < ∑ j, (x j)^2 ∧
        t * (∑ j, (x j)^2) < ∑ i, (act S x i)^2 := by sorry

end OMA.S_mo_126440

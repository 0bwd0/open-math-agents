import Mathlib

/-!
# Weighted Hamming distance
[Source](https://mathoverflow.net/questions/38221)
-/

namespace OMA.S_mo_38221

open Classical

def prefixHamming {n : ℕ} (x y : Fin n → Bool) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i.val < j ∧ x i ≠ y i)).card

noncomputable def weightedDist (n : ℕ) (f : ℕ → ℝ) (x y : Fin n → Bool) : ℝ :=
  if h : 0 < n then
    (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩
      (fun j => (prefixHamming x y j : ℝ) / f j)
  else 0

noncomputable def closedBall (n : ℕ) (f : ℕ → ℝ) (x₀ : Fin n → Bool) (p : ℝ) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => weightedDist n f x x₀ ≤ p)

noncomputable def rBoundary (n : ℕ) (f : ℕ → ℝ) (r : ℝ) (A : Finset (Fin n → Bool)) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => x ∉ A ∧ ∃ y ∈ A, weightedDist n f x y ≤ r)

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (f : ℕ → ℝ), (∀ j, 1 ≤ j → j ≤ n → 0 < f j ∧ f j ≤ (j : ℝ)) →
    ∀ (k : ℕ), 1 ≤ k → k ≤ 2 ^ n →
    ∀ (r : ℝ), 0 < r →
    (∃ x₀ p, (closedBall n f x₀ p).card = k) →
    ∃ x₀ p, (closedBall n f x₀ p).card = k ∧
      ∀ A : Finset (Fin n → Bool), A.card = k →
        (rBoundary n f r (closedBall n f x₀ p)).card ≤ (rBoundary n f r A).card := by
  sorry

end OMA.S_mo_38221

import Mathlib

/-!
# How to obtain the following "trivial" bound on the number of rational points on a hypersurface?
[Source](https://mathoverflow.net/questions/335651)
-/

namespace OMA.S_mo_335651

theorem main : ∀ (n : ℕ), 0 < n →
    ∀ (F : (Fin n → ℝ) → ℝ), ContDiff ℝ ⊤ F →
    ∀ (u v : Fin n → ℝ), (∀ i, u i ≤ v i) →
    let B : Set (Fin n → ℝ) := Set.pi Set.univ fun i => Set.Icc (u i) (v i)
    (∀ x ∈ B, F x = 0 → fderiv ℝ F x ≠ 0) →
    ∃ C : ℝ, ∀ q : ℕ, 0 < q →
      ({ a : Fin n → ℤ | F (fun i => (a i : ℝ) / q) = 0 ∧
        (fun i => (a i : ℝ) / q) ∈ B }.ncard : ℝ) < C * (q : ℝ) ^ (n - 1) := by
  sorry

end OMA.S_mo_335651

import Mathlib
/-! # Characterization of the entrywise one-norm to Frobenius ratio
https://mathoverflow.net/questions/511509

Split matrix space orthogonally along any chosen coordinate subspace. The
angle of the difference to that subspace controls its norm ratio.
-/
namespace OMA.S_mo_511509
abbrev Idx (m : ℕ) := Fin m × Fin m
noncomputable def energy {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (s : Finset (Idx m)) : ℝ :=
  Real.sqrt (∑ x ∈ s, A x.1 x.2 ^ 2)
noncomputable def ratio {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (∑ x : Idx m, |A x.1 x.2|) / energy A Finset.univ
noncomputable def angleBound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (s : Finset (Idx m)) : ℝ :=
  (Real.sqrt s.card * energy A s + Real.sqrt sᶜ.card * energy A sᶜ) / energy A Finset.univ

theorem main : ∀ (m k : ℕ), 0 < k → k < m → ∀ P Q : Matrix (Fin m) (Fin m) ℝ,
    P * P = P → Q * Q = Q → P.transpose = P → Q.transpose = Q → P.rank = k → Q.rank = k → P ≠ Q →
    ∀ s : Finset (Idx m), s.card ≤ 2*k →
    ratio (P-Q) ≤ angleBound (P-Q) s ∧ angleBound (P-Q) s ≤ m ∧
    (energy (P-Q) sᶜ = 0 → angleBound (P-Q) s ≤ Real.sqrt (2*k)) := by sorry
end OMA.S_mo_511509

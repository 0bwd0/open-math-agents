import Mathlib

/-!
# Computing the pseudo-spectral gap
[Source](https://mathoverflow.net/questions/291273)
-/

namespace OMA.S_mo_291273

noncomputable section

/-- The time-reversal `P*` of a Markov transition matrix `P` with respect to a stationary
distribution `π`: `P*(x, y) = P(y, x) * π(y) / π(x)`. -/
def timeReversal {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun x y => P y x * π y / π x

/-- The `L²(π)` inner product on functions `Fin n → ℝ`. -/
def l2Inner {n : ℕ} (π f g : Fin n → ℝ) : ℝ :=
  ∑ x, π x * f x * g x

/-- The spectral gap `γ(Q) = 1 - λ₂(Q)` of a reversible Markov chain `Q` with stationary
distribution `π`, expressed via the `L²(π)` Rayleigh quotient on `{f : f ⊥_π 1, f ≠ 0}`. -/
def spectralGap {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) : ℝ :=
  1 - sSup { r : ℝ | ∃ f : Fin n → ℝ,
    (∑ x, π x * f x = 0) ∧ f ≠ 0 ∧ r = l2Inner π f (Q.mulVec f) / l2Inner π f f }

/-- Paulin's pseudo-spectral gap `γ̃(P) = sup_{k ≥ 1} γ((P*)^k P^k) / k`. -/
def pseudoSpectralGap {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) : ℝ :=
  ⨆ k : ℕ+, spectralGap ((timeReversal P π) ^ (k : ℕ) * P ^ (k : ℕ)) π / ((k : ℕ) : ℝ)

/-- The finite truncation `max_{1 ≤ k ≤ K} γ((P*)^k P^k) / k`. -/
def truncatedPseudoSpectralGap {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (K : ℕ+) : ℝ :=
  (Finset.Icc (1 : ℕ) (K : ℕ)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, K.pos⟩⟩
    (fun k => spectralGap ((timeReversal P π) ^ k * P ^ k) π / (k : ℝ))

theorem main :
    ∀ (n : ℕ) (_ : 2 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ),
      (∀ i j, 0 ≤ P i j) →
      (∀ i, ∑ j, P i j = 1) →
      (∀ i, 0 < π i) →
      (∑ i, π i = 1) →
      (∀ j, ∑ i, π i * P i j = π j) →
      (∀ K : ℕ+,
        truncatedPseudoSpectralGap P π K ≤ pseudoSpectralGap P π ∧
        pseudoSpectralGap P π ≤
          max (truncatedPseudoSpectralGap P π K) (1 / (((K : ℕ) : ℝ) + 1))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ K : ℕ+, 1 / (((K : ℕ) : ℝ) + 1) ≤ ε →
        |pseudoSpectralGap P π - truncatedPseudoSpectralGap P π K| ≤ ε) := by
  sorry

end

end OMA.S_mo_291273

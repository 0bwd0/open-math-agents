import Mathlib

/-!
# Whitney extension theorem variant
[Source](https://mathoverflow.net/questions/495576)
-/

namespace OMA.S_mo_495576

open scoped ContDiff

def multiIndexOrder {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∑ i, α i

def multiIndexFact {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∏ i, (α i).factorial

def multiIndicesLe (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (k + 1)).filter
    (fun β => multiIndexOrder β ≤ k)

noncomputable def partialDeriv1 {n : ℕ} (i : Fin n)
    (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => g (Function.update x i t)) (x i)

noncomputable def partialDeriv {n : ℕ} (α : Fin n → ℕ)
    (g : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  (List.finRange n).foldl (fun h i => (partialDeriv1 i)^[α i] h) g

noncomputable def whitneyRemainder {n : ℕ} (m : ℕ)
    (f : (Fin n → ℕ) → (Fin n → ℝ) → ℝ) (α : Fin n → ℕ)
    (x y : Fin n → ℝ) : ℝ :=
  f α x - ∑ β ∈ multiIndicesLe n (m - multiIndexOrder α),
    (f (α + β) y / (multiIndexFact β : ℝ)) * ∏ i, (x i - y i) ^ (β i)

def SatisfiesWhitneyCondition {n : ℕ} (m : ℕ) (A : Set (Fin n → ℝ))
    (f : (Fin n → ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ A →
    ∀ α : Fin n → ℕ, multiIndexOrder α ≤ m →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ < δ →
          |whitneyRemainder m f α x y| ≤ ε * ‖x - y‖ ^ (m - multiIndexOrder α)

theorem main :
    ∀ (n m : ℕ), 0 < n →
      ∀ (A : Set (Fin n → ℝ)), IsClosed A →
        ∀ (f : (Fin n → ℕ) → (Fin n → ℝ) → ℝ),
          (∀ α : Fin n → ℕ, multiIndexOrder α ≤ m → ContDiff ℝ ∞ (f α)) →
          SatisfiesWhitneyCondition m A f →
          ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧
            ∀ α : Fin n → ℕ, multiIndexOrder α ≤ m →
              ∀ x ∈ A, partialDeriv α g x = f α x := by
  sorry

end OMA.S_mo_495576

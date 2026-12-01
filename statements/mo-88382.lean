import Mathlib

/-! # Another generalized coupon collector's problem
https://mathoverflow.net/questions/88382

The mean is taken in the tail-sum form, summing the probabilities of needing
more than k draws. The formula uses powers of a finite capped-count matrix.
-/
namespace OMA.S_mo_88382
open scoped ENNReal BigOperators
abbrev State {L : ℕ} (d : Fin L → ℕ) := (i : Fin L) → Fin (d i + 1)

def step {L : ℕ} {d : Fin L → ℕ} (s : State d) (j : Fin L) : State d :=
  fun i => if i = j then ⟨min (d i) (s i + 1 : ℕ), by omega⟩ else s i

def collect {L : ℕ} {d : Fin L → ℕ} (s : State d) : (k : ℕ) → (Fin k → Fin L) → State d
  | 0, _ => s
  | k+1, w => collect (step s (w 0)) k (Fin.tail w)

noncomputable def kernel {L : ℕ} {d : Fin L → ℕ} (a : Fin L → ℝ≥0∞) : Matrix (State d) (State d) ℝ≥0∞ :=
  fun s t => ∑ j, if step s j = t then a j else 0

noncomputable def meanDraws {L : ℕ} (d : Fin L → ℕ) (a : Fin L → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, ∑ w : Fin k → Fin L, if (∑ i, ((collect (fun _ => 0 : State d) k w i) : ℕ)) < N then ∏ r, a (w r) else 0

theorem main : ∀ (L : ℕ) (_ : 0 < L) (a : Fin L → ℝ≥0∞) (_ : ∑ i, a i = 1)
    (d : Fin L → ℕ) (_ : Monotone d) (N : ℕ) (_ : ∀ i, d i ≤ N) (_ : N ≤ ∑ i, d i),
    meanDraws d a N = ∑' k : ℕ, ∑ t : State d, (kernel a ^ k) (fun _ => 0 : State d) t * (if (∑ i, (t i : ℕ)) < N then 1 else 0) := by sorry
end OMA.S_mo_88382

import Mathlib

/-! On subset of Deterministic games
https://mathoverflow.net/questions/194868

Record a win by either side as true and a draw as false. -/
namespace OMA.S_mo_194868

def flipBit {n : ℕ} (u : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if i = j then !u j else u j

def hdist {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

def neighbours {n : ℕ} (G : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (u v : Fin n → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter (fun i => G (flipBit u i) v = b)).card +
    (Finset.univ.filter (fun i => G u (flipBit v i) = b)).card

noncomputable def goodGame {n : ℕ} (c r : ℝ)
    (G : (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  (∀ u v, G u v = true →
      (neighbours G u v false : ℝ) ≤ Real.rpow (n : ℝ) (1 / (r * c))) ∧
  (∀ u v, G u v = false →
      (neighbours G u v true : ℝ) ≤ Real.rpow (n : ℝ) (1 / (r * c))) ∧
  (∃ u v u' v', G u v ≠ G u' v' ∧
      (hdist u u' : ℝ) ≥ Real.rpow (n : ℝ) (1 / c) ∧
      (hdist v v' : ℝ) ≥ Real.rpow (n : ℝ) (1 / c))

theorem main :
    ∀ c r : ℝ, 1 ≤ c → 2 < r → ∀ n : ℕ, 1 ≤ n →
      ¬ ∃ G : (Fin n → Bool) → (Fin n → Bool) → Bool, goodGame c r G := by
  sorry

end OMA.S_mo_194868

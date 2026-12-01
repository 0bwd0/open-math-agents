import Mathlib

/-! # Maximize the product of Hadamard matrix and a vector
https://mathoverflow.net/questions/404602

Reduce the bottleneck optimization to clique detection on thresholded binary
words. Edges are given purely by Hamming distance, independently of `w`.
-/
namespace OMA.S_mo_404602

abbrev Word (n : ℕ) := Fin n → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

def rowValue {n : ℕ} (w : Fin n → ℝ) (u : Word n) : ℝ := |∑ j, sign (u j) * w j|

def Had {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, A i j = 1 ∨ A i j = -1) ∧ ∀ i l, i ≠ l → ∑ j, A i j * A l j = 0

noncomputable def score {n : ℕ} [NeZero n] (w : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => |∑ j, A i j * w j|)

def edge {n : ℕ} (u v : Word n) : Prop :=
  2 * (Finset.univ.filter (fun i => u i ≠ v i)).card = n

/-- A candidate is globally optimal exactly when the subgraph on rows strictly
above its score has no clique of size `n`. -/
theorem main : ∀ (n : ℕ) [NeZero n] (w : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ), Had A →
    ((∀ B : Matrix (Fin n) (Fin n) ℝ, Had B → score w B ≤ score w A) ↔
      ¬ ∃ C : Finset (Word n), C.card = n ∧ (∀ u ∈ C, score w A < rowValue w u) ∧
        ∀ u ∈ C, ∀ v ∈ C, u ≠ v → edge u v) := by sorry

end OMA.S_mo_404602

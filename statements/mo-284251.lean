import Mathlib

/-! # Rank of Truncations of Block Binomial Coefficient Matrices
https://mathoverflow.net/questions/284251

Use the rightward column shift and the degree indexing of the displayed example.
A pair consists of the block number and the position within that block.
-/
namespace OMA.S_mo_284251

abbrev Pos := ℕ × ℕ

def valid (n m : ℕ) (p : Pos) : Prop := p.1 ≤ m ∧ p.1 + p.2 ≤ n

def entry (r c : Pos) : ℚ :=
  if c.1 ≤ r.1 ∧ r.1 ≤ c.2 + c.1 then (r.2.choose (c.2 + c.1 - r.1) : ℚ) else 0

def truncation (R C : Finset Pos) : Matrix R C ℚ := fun r c => entry r.val c.val

def discard (R C : Finset Pos) (r : Pos) : Prop :=
  0 < r.2 ∧ (r.1, r.2-1) ∈ R ∧ (r.1+1, r.2-1) ∈ R ∧ ∀ c ∈ C, c.1 ≠ r.1+1

instance (R C : Finset Pos) : DecidablePred (discard R C) := fun r => by unfold discard; infer_instance

theorem main : ∀ (n m : ℕ) (R C : Finset Pos), m ≤ n →
    (∀ r ∈ R, valid n m r) → (∀ c ∈ C, valid n m c) →
    (truncation R C).rank ≤ (R.filter (fun r => ¬ discard R C r)).card := by sorry
end OMA.S_mo_284251

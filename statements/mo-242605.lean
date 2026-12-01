import Mathlib
/-! # Counting fixed-sized pairwise coprime subsets under product constraints
https://mathoverflow.net/questions/242605

Exact count by inclusion-exclusion over forbidden pairs and forbidden k-sets. -/
namespace OMA.S_mo_242605
open Finset
def ground (p : ℕ) := Ico 1 p
def bad (p k : ℕ) := (((ground p).powersetCard 2).filter fun e => ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ ¬ x.Coprime y) ∪ (((ground p).powersetCard k).filter fun e => p ≤ ∏ x ∈ e, x)
def selections (p n k : ℕ) := (((ground p).powersetCard n).filter fun s => (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x.Coprime y) ∧ ∀ e ∈ s.powersetCard k, (∏ x ∈ e, x) < p)
theorem main : ∀ (p n k : ℕ), p.Prime → 0 < k → k < n →
 ((selections p n k).card : ℤ) = ∑ f ∈ (bad p k).powerset, (-1 : ℤ)^f.card * (((p-1-(f.biUnion id).card).choose (n-(f.biUnion id).card) : ℕ) : ℤ) * (if (f.biUnion id).card ≤ n then 1 else 0) := by sorry
end OMA.S_mo_242605

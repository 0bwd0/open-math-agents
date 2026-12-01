import Mathlib
/-! # A suggestion for a superlimit
https://mathoverflow.net/questions/332864
-/
namespace OMA.S_mo_332864

abbrev Seq := ℕ → ℝ
/-- Index zero stores the term at the first positive integer. -/
def indexSeq : Seq := fun i => (i : ℝ) + 1
/-- At the slot for N, sum the terms strictly before N. -/
def partialSum (a : Seq) : Seq := fun n => ∑ j ∈ Finset.range n, a j

def RegularSum (S : Seq → ℝ) : Prop := ∀ a r, Filter.Tendsto (partialSum a) Filter.atTop (nhds r) → S a = r

def RegularLimit (L : Seq → ℝ) : Prop := ∀ a r, Filter.Tendsto a Filter.atTop (nhds r) → L a = r

/-- Every regular summation rule has a regular superlimit representation. But even on
strictly positive sequences, reciprocity is incompatible with linearity and the proposed
polynomial moments. -/
theorem main :
    (∀ S : Seq → ℝ, RegularSum S → ∃ L : Seq → ℝ, RegularLimit L ∧ ∀ a, L (partialSum a) = S a) ∧
    ¬ ∃ L : Seq →ₗ[ℝ] ℝ,
      (∀ p : ℕ, L (indexSeq ^ p) = 1 / ((p : ℝ) + 1)) ∧
      (∀ a : Seq, (∀ n, 0 < a n) → L a⁻¹ = (L a)⁻¹) := by sorry

end OMA.S_mo_332864

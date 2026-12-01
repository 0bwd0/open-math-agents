import Mathlib

/-! # Bent vectors and ±1 eigenvectors with respect to non-Sylvester Hadamard matrices
https://mathoverflow.net/questions/472855

Use a tensor product with the transpose and a coordinate swap. A factor of three in the seed order (e.g. order twelve) rules out Sylvester equivalence by size.
-/
namespace OMA.S_mo_472855

 def SignEntry (x : ℝ) : Prop := x = 1 ∨ x = -1

 def Had {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) : Prop :=
  (∀ i j, SignEntry (A i j)) ∧
  (∀ i j, ∑ k, A i k * A j k = if i = j then (Fintype.card I : ℝ) else 0) ∧
  (∀ i j, ∑ k, A k i * A k j = if i = j then (Fintype.card I : ℝ) else 0)

 noncomputable def liftMatrix {I : Type} (A : Matrix I I ℝ) : Matrix (I × I) (I × I) ℝ :=
  fun i k => A i.1 k.2 * A k.1 i.2

 def flat {I : Type} (A : Matrix I I ℝ) : I × I → ℝ := fun k => A k.1 k.2

 theorem main : ∀ (n : ℕ), 0 < n → 3 ∣ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, Had A →
    let H := liftMatrix A
    let v := flat A
    let d := Fintype.card (Fin n × Fin n)
    (∀ r : ℕ, d ≠ 2 ^ r) ∧ Had H ∧ (∀ i, SignEntry (v i)) ∧
      H.mulVec v = Real.sqrt d • v ∧ (∀ i, SignEntry (((Real.sqrt d)⁻¹ • H.mulVec v) i)) := by sorry

end OMA.S_mo_472855

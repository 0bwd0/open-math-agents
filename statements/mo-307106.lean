import Mathlib
/-! # What is the Jarlskog invariant, conceptually?
https://mathoverflow.net/questions/307106

For two orthonormal frames (unit lifts of the projective configurations), the
orthogonality polygon has signed minors given by the quartets. In dimension
three its side lengths are products of cosines of Fubini–Study distances.
-/
namespace OMA.S_mo_307106
open scoped ComplexConjugate
abbrev Frame (n : ℕ) := OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))
noncomputable def U {n : ℕ} (A B : Frame n) (i k : Fin n) : ℂ := inner ℂ (A i) (B k)
noncomputable def J {n : ℕ} (A B : Frame n) (i j k l : Fin n) : ℝ :=
  (U A B i k * U A B j l * conj (U A B i l) * conj (U A B j k)).im
noncomputable def edge {n : ℕ} (A B : Frame n) (i j k : Fin n) : ℂ := U A B i k * conj (U A B j k)
noncomputable def fs {n : ℕ} (A B : Frame n) (i k : Fin n) : ℝ := Real.arccos ‖U A B i k‖
noncomputable def side {n : ℕ} (A B : Frame n) (i j k : Fin n) : ℝ := Real.cos (fs A B i k) * Real.cos (fs A B j k)
theorem main :
    (∀ (n : ℕ) (A B : Frame n) (i j : Fin n), i ≠ j →
      (∑ k, edge A B i j k) = 0 ∧ ∀ k l, J A B i j k l =
        (edge A B i j k).im * (edge A B i j l).re - (edge A B i j k).re * (edge A B i j l).im) ∧
    (∀ (A B : Frame 3) (i j : Fin 3), i ≠ j →
      let a := side A B i j 0
      let b := side A B i j 1
      let c := side A B i j 2
      4 * J A B i j 0 1 ^ 2 = (a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c)) := by sorry
end OMA.S_mo_307106

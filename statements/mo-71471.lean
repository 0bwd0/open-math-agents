import Mathlib
/-! # More multinomial type integrals over the hypercube
https://mathoverflow.net/questions/71471 -/
namespace OMA.S_mo_71471
open Finset
noncomputable def cube (b a : ℝ) : (n : ℕ) → ((Fin n → ℝ) → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => ∫ t in b..a, cube b a n (fun x => f (Fin.cons t x))
noncomputable def moment (b a : ℝ) (d : ℕ) : ℝ := (a^(d+1)-b^(d+1))/(d+1)
theorem main : ∀ (n k m : ℕ) (b a : ℝ), 0 < n →
  cube b a n (fun x => (∑ i, x i ^ 2)^k * (∑ i, x i)^m) =
    ∑ p ∈ (univ : Finset (Fin n)).piAntidiag k, ∑ q ∈ (univ : Finset (Fin n)).piAntidiag m,
      (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) * ∏ i, moment b a (2*p i+q i) := by sorry
end OMA.S_mo_71471

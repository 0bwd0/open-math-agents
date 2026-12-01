import Mathlib
/-! # How to do the sum over integer compositions
https://mathoverflow.net/questions/401998
-/
namespace OMA.S_mo_401998

def bump : List ℕ → List ℕ
  | [] => []
  | r :: rs => (r+1) :: rs

def compositions : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => {[1]}
  | k+2 => ((compositions (k+1)).image (List.cons 1)) ∪ ((compositions (k+1)).image bump)

noncomputable def weight (q : ℂ) : ℕ → List ℕ → ℂ
  | _, [] => 1
  | n, r :: rs => q^(r-1) * (n.ascFactorial (3*r) : ℂ) * weight q (n+3*r-1) rs

noncomputable def tabulate (q : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 1
  | 1, n => n.ascFactorial 3
  | k+2, n => (n.ascFactorial 3 : ℂ) * (tabulate q (k+1) (n+2) + q * tabulate q (k+1) (n+3))

theorem main : ∀ (a : ℂ) (_ : a ≠ -1) (k n : ℕ),
    (∑ rs ∈ compositions k, weight (-a/(1+a)) n rs) = tabulate (-a/(1+a)) k n := by sorry
end OMA.S_mo_401998

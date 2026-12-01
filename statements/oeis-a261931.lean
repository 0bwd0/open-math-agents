import Mathlib
/-! # A261931 and Collatz steps
https://oeis.org/A261931 -/
namespace OMA.S_oeis_a261931

def candidates (p : List ℕ) (e : ℕ) := [(e-1)/3, 2*e, 2*p[p.length-1]!].filter (fun t => !((p ++ [e]).contains t))

def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | k+1 =>
    let p := terms k
    let e := 6*(k+1)-2
    p ++ [e, (candidates p e).min?.getD 0]

def a (i : ℕ) : ℕ := (terms (i/2))[i]!

def collatz (x : ℕ) := if x % 2 = 0 then x/2 else 3*x+1

def Arrow (x y : ℕ) : Prop :=
  (x % 2 = 1 ∧ y = 3*x+1) ∨ ∃ k : ℕ, 0 < k ∧ x = 2^k*y

def indices : List ℕ := [31,30,13,12,19,18,15,14,7,6,0]
def values : List ℕ := [29,88,11,34,17,52,13,40,5,16,1]

theorem main : (∀ n : ℕ, 1 ≤ n → collatz (2*n-1) = a (2*n) ∧
    (collatz (a (2*n+1)) = a (2*n) ∨ collatz (a (2*n+1)) = a (2*n-1))) ∧
    indices.map a = values ∧ values.IsChain Arrow := by sorry
end OMA.S_oeis_a261931

import Mathlib
/-! # Semirings where solving linear systems is in P
https://mathoverflow.net/questions/121390

Use the Boolean semiring (OR as addition, AND as multiplication, not XOR).
The dense input is an indexed table of bits. The straight-line program below
uses Boolean gates and reads of input bits. `size` counts the full formula tree
(no sharing discount). One output bit signals success; the others are the witness.
-/
namespace OMA.S_mo_121390
inductive E (m n : ℕ) where
| bit (v : Bool)
| coeff (i : Fin m) (j : Fin n)
| rhs (i : Fin m)
| neg (a : E m n)
| conj (a b : E m n)
| disj (a b : E m n)
 deriving Inhabited
namespace E
def eval {m n} (A : Fin m → Fin n → Bool) (b : Fin m → Bool) : E m n → Bool
| .bit v => v
| .coeff i j => A i j
| .rhs i => b i
| .neg x => !(eval A b x)
| .conj x y => eval A b x && eval A b y
| .disj x y => eval A b x || eval A b y
def size {m n} : E m n → ℕ
| .bit _ | .coeff .. | .rhs _ => 1
| .neg x => size x + 1
| .conj x y | .disj x y => size x + size y + 1
end E
def every {m n α} (l : List α) (f : α → E m n) := l.foldr (fun i t => E.conj (f i) t) (.bit true)
def someBit {m n α} (l : List α) (f : α → E m n) := l.foldr (fun i t => E.disj (f i) t) (.bit false)
def witness (m n) (j : Fin n) := every (List.finRange m) fun i => E.disj (.neg (.coeff i j)) (.rhs i)
def valid (m n) := every (List.finRange m) fun i => E.disj (.neg (.rhs i)) (someBit (List.finRange n) fun j => E.conj (.coeff i j) (witness m n j))
/-- A false RHS forces all selected variables false; a true RHS requires a positive clause. This is precisely OR_j (A_ij AND x_j) = b_i. -/
def Sol {m n} (A : Fin m → Fin n → Bool) (b : Fin m → Bool) (x : Fin n → Bool) := ∀ i, (b i = true ↔ ∃ j, A i j = true ∧ x j = true)
theorem main : ∀ (m n : ℕ) (A : Fin m → Fin n → Bool) (b : Fin m → Bool),
  ((valid m n).eval A b = true → Sol A b (fun j => (witness m n j).eval A b)) ∧
  ((∃ x, Sol A b x) → (valid m n).eval A b = true) ∧
  (valid m n).size + ((List.finRange n).map (fun j => (witness m n j).size)).sum ≤ 20 * (m+n+1)^3 := by sorry
end OMA.S_mo_121390

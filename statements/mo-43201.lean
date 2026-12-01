import Mathlib
/-! # High-dimensional analogue of Skew
https://mathoverflow.net/questions/43201
-/
namespace OMA.S_mo_43201
variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]
abbrev C (G A : Type*) := List G → A
def front (a : G) (f : C G A) : C G A := fun l => f (a :: l)
def corr (a : G) (f : C G A) : C G A
  | [] => -f []
  | b :: l => f (a :: l) - f ((a+b) :: l)
def d (f : C G A) : C G A
  | [] => 0
  | a :: l => f l - d (front a f) l + corr a f l
def ins (x : G) (f : C G A) : C G A
  | [] => f [x]
  | a :: l => f (x :: a :: l) - ins x (front a f) l
def skew (f : C G A) : C G A
  | [] => f []
  | x :: l => skew (ins x f) l
theorem main : ∀ (n : ℕ) (f : C G A), (∀ l : List G, l.length = n+1 → d f l = 0) →
    ∀ (p q : List G) (x y : G), p.length + 1 + q.length = n →
    skew f (p ++ (x+y) :: q) = skew f (p ++ x :: q) + skew f (p ++ y :: q) := by sorry
end OMA.S_mo_43201

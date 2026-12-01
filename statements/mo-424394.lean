import Mathlib

/-! # Permutahedra Euler characteristic polynomials from the cumulant-moment relation
https://mathoverflow.net/questions/424394

Coefficient representation: variable `i : Fin N` is moment number `i.val + 1`.
A profile records the multiplicities of block sizes in a labelled set partition.
The common denominator removes internal block permutations and permutations of
blocks of equal size. Cyclic orders (logarithm) and linear orders (permutohedral
faces) supply the two different factorials and signs.
-/
namespace OMA.S_mo_424394

abbrev Profile (N : ℕ) := Fin N → ℕ

def blocks {N} (a : Profile N) := ∑ i, a i

def weight {N} (a : Profile N) := ∑ i, (i.val + 1) * a i

def den {N} (a : Profile N) : ℚ := ∏ i, ((a i).factorial : ℚ) * ((i.val+1).factorial : ℚ) ^ a i

def cumulant {N} (n : ℕ) (a : Profile N) : ℚ :=
  if weight a = n then (-1 : ℚ)^(blocks a - 1) * n.factorial * (blocks a - 1).factorial / den a else 0

def face {N} (n : ℕ) (a : Profile N) : ℚ :=
  if weight a = n then (-1 : ℚ)^(blocks a) * n.factorial * (blocks a).factorial / den a else 0

def partialCoeff {N} (f : Profile N → ℚ) (k : Fin N) (a : Profile N) : ℚ :=
  (a k + 1 : ℕ) * f (Function.update a k (a k + 1))

theorem main : ∀ (N n : ℕ), 0 < n → n ≤ N → ∀ (k : Fin N) (a : Profile N),
    partialCoeff (cumulant n) k a = (n.choose (k.val+1) : ℚ) * face (n-(k.val+1)) a := by sorry
end OMA.S_mo_424394

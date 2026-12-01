import Mathlib

/-!
MathOverflow 248164, Specific unit in ring of Witt vectors.
Source: https://mathoverflow.net/questions/248164

The question asks whether the sequence of powers π^(p^(n+1)-1) is in the
image of the scalar-extended p-typical ghost map. Finite extensions of the
p-adics are represented as finite-dimensional intermediate fields in the
p-adic algebraic closure, with its extending norm. The ring of integers is
the closed unit ball in the intermediate field. A nonzero π of norm less
than one is a uniformizer with residue field of size p precisely when every
integer is a digit from 0 to p-1 plus π times an integer. The tensor product
image consists of finite linear combinations over the ring of integers of
ordinary p-typical ghost sequences. Coordinates are indexed from zero.

No answer was posted on MathOverflow when checked.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_248164

open scoped BigOperators

def integerRing (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Subring (PadicAlgCl p) where
  carrier := {x | x ∈ K ∧ ‖x‖ ≤ 1}
  zero_mem' := ⟨K.zero_mem, by simp⟩
  one_mem' := ⟨K.one_mem, by simp⟩
  add_mem' {x y} hx hy :=
    ⟨K.add_mem hx.1 hy.1, (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx.2 hy.2)⟩
  neg_mem' hx := ⟨K.neg_mem hx.1, by simpa using hx.2⟩
  mul_mem' {x y} hx hy :=
    ⟨K.mul_mem hx.1 hy.1, by rw [norm_mul]; exact mul_le_one₀ hx.2 (norm_nonneg _) hy.2⟩

def ghost {R : Type} [CommRing R] (p : ℕ) (a : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), (p : R) ^ i * a i ^ (p ^ (n - i))

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] (π : integerRing p K),
    0 < ‖(π : PadicAlgCl p)‖ → ‖(π : PadicAlgCl p)‖ < 1 →
    (∀ x : integerRing p K, ∃ (a : Fin p) (y : integerRing p K), x = (a.val : integerRing p K) + π * y) →
    ∃ (m : ℕ) (c : Fin m → integerRing p K) (a : Fin m → ℕ → integerRing p K),
      ∀ n : ℕ, π ^ (p ^ (n + 1) - 1) = ∑ j, c j * ghost p (a j) n := by
  sorry

end OMA.S_mo_248164

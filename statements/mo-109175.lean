import Mathlib

/-!
# Eigenvalue problem for symmetric block tridiagonal matrices?
https://mathoverflow.net/questions/109175

A sparse permutation polynomial procedure, not requiring the coupling block to be invertible.
-/
namespace OMA.S_mo_109175
open scoped BigOperators
open Polynomial
abbrev Idx (n d : ℕ) := Fin n × Fin d

def blockMat {K : Type*} [Zero K] {n d : ℕ} (A B : Matrix (Fin d) (Fin d) K) :
    Matrix (Idx n d) (Idx n d) K := Matrix.of fun r c =>
  if r.1 = c.1 then A r.2 c.2 else if r.1.val + 1 = c.1.val then B r.2 c.2
  else if c.1.val + 1 = r.1.val then B c.2 r.2 else 0

def bandPerms (n d : ℕ) : Finset (Equiv.Perm (Idx n d)) := Finset.univ.filter fun s =>
  ∀ i, (s i).1.val ≤ i.1.val + 1 ∧ i.1.val ≤ (s i).1.val + 1

noncomputable def bandPoly {K : Type*} [Field K] (n : ℕ) {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) K) : Polynomial K :=
  ∑ s ∈ bandPerms n d, C ((s.sign : ℤ) : K) * ∏ i,
    (if s i = i then X - C (A i.2 i.2) else if (s i).1 = i.1 then -C (A (s i).2 i.2)
     else if (s i).1.val + 1 = i.1.val then -C (B (s i).2 i.2) else -C (B i.2 (s i).2))

theorem main : ∀ {K : Type*} [Field K] {n d : ℕ}, 0 < n → 0 < d →
    ∀ (A B : Matrix (Fin d) (Fin d) K), A.IsSymm → ∀ x : K,
    (∃ v : Idx n d → K, v ≠ 0 ∧ (blockMat (n := n) A B).mulVec v = x • v) ↔
      (bandPoly n A B).IsRoot x := by sorry
end OMA.S_mo_109175

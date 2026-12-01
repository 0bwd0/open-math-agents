import Mathlib

/-!
# Factoring a multiset into a product of two multisets
Source: https://mathoverflow.net/questions/230428

An input of size `m*n` is presented by indexing its occurrences on a grid in
arbitrary order. Equality as multisets means that there is a permutation of
these occurrences. Over a field with exact arithmetic we search all
arrangements and pivots; a successful pivot recovers both factor lists,
including for the all-zero input. The first conjunct counts the search space;
each candidate requires at most `m*n` entry tests.
-/
namespace OMA.S_mo_230428

abbrev Grid (m n : ℕ) := Fin m × Fin n
abbrev Trial (m n : ℕ) := Equiv.Perm (Grid m n) × Grid m n

def factors {K : Type} [Field K] {m n : ℕ} (s : Grid m n → K) (t : Trial m n) :
    (Fin m → K) × (Fin n → K) :=
  (fun i => s (t.1 (i, t.2.2)), fun j => s (t.1 (t.2.1, j)) / s (t.1 t.2))

def search {K : Type} [Field K] [DecidableEq K] {m n : ℕ} (s : Grid m n → K) : Finset (Trial m n) :=
  Finset.univ.filter fun t => ∀ p : Grid m n,
    s (t.1 p) = (factors s t).1 p.1 * (factors s t).2 p.2

theorem main : ∀ (K : Type) [Field K] [DecidableEq K] (m n : ℕ), 0 < m → 0 < n →
    ∀ s : Grid m n → K,
    Fintype.card (Trial m n) = (m*n).factorial * (m*n) ∧
    ((search s).Nonempty ↔ ∃ (a : Fin m → K) (b : Fin n → K) (σ : Equiv.Perm (Grid m n)),
        ∀ p, s (σ p) = a p.1 * b p.2) := by sorry

end OMA.S_mo_230428

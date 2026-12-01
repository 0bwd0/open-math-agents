import Mathlib

/-! # Is the Cayley distance on permutation matrices equivalent to the Riemannian metric on O(n)?
https://mathoverflow.net/questions/395499 -/

namespace OMA.S_mo_395499

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def cayley {n : ℕ} (p q : Equiv.Perm (Fin n)) : ℕ :=
  sInf {k | ∃ l : List (Equiv.Perm (Fin n)), l.length = k ∧
    (∀ t ∈ l, t.IsSwap) ∧ p * l.prod = q}

/-- Intrinsic length distance in the orthogonal group for the Frobenius metric.
Flattening the entries into Euclidean space gives the ambient Frobenius norm;
paths in different components have extended distance infinity. -/
noncomputable def riem {n : ℕ} (A B : Mat n) : ENNReal :=
  sInf {r | ∃ f : unitInterval → Mat n, Continuous f ∧ f 0 = A ∧ f 1 = B ∧
    (∀ t, (f t).transpose * f t = 1) ∧
    r = eVariationOn (fun t => (WithLp.toLp 2 (fun ij : Fin n × Fin n => f t ij.1 ij.2) :
      EuclideanSpace ℝ (Fin n × Fin n))) Set.univ}

theorem main : ∃ c : NNReal, ∀ n : ℕ, 1 ≤ n → ∀ p q : Equiv.Perm (Fin n),
    riem (p.permMatrix ℝ) (q.permMatrix ℝ) ≤ (cayley p q : ENNReal) ∧
    (cayley p q : ENNReal) ≤ c * riem (p.permMatrix ℝ) (q.permMatrix ℝ) := by sorry

end OMA.S_mo_395499

import Mathlib

/-!
# System of quadratic inequations
[Source](https://mathoverflow.net/questions/477815)
-/

namespace OMA.S_mo_477815

noncomputable section

inductive EqType (n : ℕ) where
  | prod (j k : Fin n)
  | lin (j : Fin n)
  | sq (j : Fin n)

def EqType.valid {n : ℕ} (i : Fin n) : EqType n → Prop
  | .prod j k => j ≠ i ∧ k ≠ i
  | .lin j => j ≠ i
  | .sq j => j ≠ i

def EqType.eval {n : ℕ} (a x : Fin n → ℝ) (i : Fin n) : EqType n → ℝ
  | .prod j k => a i * (x i - x j * x k)
  | .lin j => a i * (x i - x j)
  | .sq j => a i * ((x i) ^ 2 - x j)

def EqType.negCoeff {n : ℕ} (i : Fin n) : EqType n → ℝ
  | .prod j k => (if j = i then 1 else 0) + (if k = i then 1 else 0)
  | .lin j => if j = i then 1 else 0
  | .sq j => if j = i then 1 else 0

def EqType.posCoeff {n : ℕ} : EqType n → ℝ
  | .prod _ _ => 1
  | .lin _ => 1
  | .sq _ => 2

def EqType.hasEdge {n : ℕ} (e : EqType n) (j : Fin n) : Prop :=
  match e with
  | .prod u v => j = u ∨ j = v
  | .lin u => j = u
  | .sq u => j = u

def satisfiesIneqs {n : ℕ} (eqs : Fin n → EqType n) (s : Fin n → ℝ) : Prop :=
  (∀ i, 0 < s i) ∧ ∀ i, (eqs i).posCoeff * s i < ∑ j : Fin n, (eqs j).negCoeff i * s j

theorem main :
    ∀ (n : ℕ) (_ : 0 < n) (a : Fin n → ℝ) (_ : ∀ i, 0 < a i)
      (eqs : Fin n → EqType n)
      (_ : ∀ i, (eqs i).valid i)
      (_ : ∀ i j : Fin n, Relation.ReflTransGen (fun u v => (eqs u).hasEdge v) i j)
      (_ : ∃ s : Fin n → ℝ, satisfiesIneqs eqs s),
      ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧
        satisfiesIneqs eqs (fun i => (eqs i).eval a x i) := by
  sorry

end

end OMA.S_mo_477815

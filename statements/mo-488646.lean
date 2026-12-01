import Mathlib
/-! # Least-squares problem with a rank constraint
https://mathoverflow.net/questions/488646 -/
namespace OMA.S_mo_488646
open scoped BigOperators
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Sensing (n m : ℕ) := Matrix (Fin m) (Fin n × Fin n) ℝ
def outer {n : ℕ} (u v : V n) : Mat n := fun i j => u i * v j
/-- Nonzero outer products are precisely the real matrices of rank exactly one. -/
def RankOne {n : ℕ} (X : Mat n) : Prop := ∃ u v : V n, u ≠ 0 ∧ v ≠ 0 ∧ X = outer u v
noncomputable def obs {n m : ℕ} (A : Sensing n m) (X : Mat n) : V m := A.mulVec (fun p => X p.1 p.2)
noncomputable def dot {m : ℕ} (a b : V m) : ℝ := ∑ i, a i * b i
noncomputable def loss {m : ℕ} (y z : V m) : ℝ := ∑ i, (y i - z i)^2
/-- Optimal value after eliminating the overall scale, using a homogeneous correlation quotient. -/
theorem main : ∀ (n m : ℕ), n < m → m < n^2 → ∀ (A : Sensing n m), A.rank = m → ∀ y : V m,
    IsGLB {r : ℝ | ∃ X : Mat n, RankOne X ∧ r = loss y (obs A X)}
      (dot y y - sSup {r : ℝ | ∃ u v : V n, u ≠ 0 ∧ v ≠ 0 ∧
        let z := obs A (outer u v); r = (dot y z)^2 / dot z z}) := by sorry
end OMA.S_mo_488646

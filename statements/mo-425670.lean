import Mathlib

/-! # Transition maps between coordinate charts on the Grassmann manifold
https://mathoverflow.net/questions/425670

Write k = p+1 and n-k = q+1. Split ambient coordinates as (s,x,t,z),
with blocks of sizes 1,p,1,q in that order. Rectangular matrices are
represented by their linear maps on column vectors.
-/
namespace OMA.S_mo_425670

abbrev Vec (p : ℕ) := Fin p → ℝ
abbrev Old (p q : ℕ) := (ℝ × Vec p) →ₗ[ℝ] (ℝ × Vec q)
abbrev New (p q : ℕ) := (Vec p × ℝ) →ₗ[ℝ] (ℝ × Vec q)

def oldPlane {p q : ℕ} (A : Old p q) : Set (ℝ × Vec p × ℝ × Vec q) :=
  {v | A (v.1, v.2.1) = v.2.2}

def newPlane {p q : ℕ} (B : New p q) : Set (ℝ × Vec p × ℝ × Vec q) :=
  {v | B (v.2.1, v.2.2.1) = (v.1, v.2.2.2)}

theorem main : ∀ (p q : ℕ) (A : Old p q) (B : New p q),
    oldPlane A = newPlane B → (A (1,0)).1 ≠ 0 ∧
    ∀ (x : Vec p) (t : ℝ),
      let s := (t - (A (0,x)).1) / (A (1,0)).1
      B (x,t) = (s, (A (s,x)).2) := by sorry

end OMA.S_mo_425670

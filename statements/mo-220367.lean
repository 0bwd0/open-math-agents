import Mathlib
/-! # Constrained absolute orientation of 3D point sets
https://mathoverflow.net/questions/220367

Closed form for simultaneous rotation in the XY plane and translation along Z.
-/
namespace OMA.S_mo_220367
abbrev Point := Fin 3 → ℝ
noncomputable def cost {n : ℕ} (p q : Fin n → Point) (c s t : ℝ) : ℝ :=
  ∑ i, ((q i 0 - (c*p i 0 - s*p i 1))^2 + (q i 1 - (s*p i 0 + c*p i 1))^2 + (q i 2 - p i 2 - t)^2)
noncomputable def dotXY {n : ℕ} (p q : Fin n → Point) : ℝ :=
  ∑ i, (q i 0*p i 0 + q i 1*p i 1)
noncomputable def crossXY {n : ℕ} (p q : Fin n → Point) : ℝ :=
  ∑ i, (q i 1*p i 0 - q i 0*p i 1)
noncomputable def height {n : ℕ} (p q : Fin n → Point) : ℝ := ∑ i, (q i 2 - p i 2)
theorem main : ∀ (n : ℕ), 0 < n → ∀ (p q : Fin n → Point),
    let a := dotXY p q
    let b := crossXY p q
    let r := Real.sqrt (a^2 + b^2)
    let c := if r = 0 then 1 else a/r
    let s := if r = 0 then 0 else b/r
    let t := height p q / n
    c^2 + s^2 = 1 ∧ ∀ x y z : ℝ, x^2 + y^2 = 1 → cost p q c s t ≤ cost p q x y z := by sorry
end OMA.S_mo_220367

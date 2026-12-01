import Mathlib
/-! # Quickly checking an inequality on a convex region
https://mathoverflow.net/questions/163062
-/
namespace OMA.S_mo_163062
abbrev V := Fin 2 → ℝ
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
noncomputable def radius (x : V) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
def lin (b x : V) := dotProduct b x
def quad (Q : M) (x : V) := dotProduct x (Q.mulVec x)
def edge (u v : V) (t : ℝ) : V := (1-t) • u + t • v
/-- The filled polygon in origin-fan representation, with edge endpoint pairs. -/
def fan {n : ℕ} (u v : Fin n → V) : Set V :=
  {x | ∃ i t, t ∈ Set.Icc (0:ℝ) 1 ∧ ∃ s, s ∈ Set.Icc (0:ℝ) 1 ∧ x = s • edge (u i) (v i) t}
/-- On each edge only a one-variable fixed-degree algebraic sign test is needed. -/
theorem main : ∀ (n : ℕ) (u v : Fin n → V), 3 ≤ n → Convex ℝ (fan u v) →
  (interior (fan u v)).Nonempty → ∀ (a : ℝ) (b : V) (Q : M), Q.PosSemidef →
  ((∀ x ∈ fan u v, 0 ≤ a + lin b x + quad Q x - radius x) ↔
  0 ≤ a ∧ ∀ i (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
    let y := edge (u i) (v i) t
    let d := radius y - lin b y
    let q := quad Q y
    d ≤ a + q ∧ (0 < d → d < 2*q → d^2 ≤ 4*q*a)) := by sorry
end OMA.S_mo_163062

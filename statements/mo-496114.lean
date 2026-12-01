import Mathlib
/-! # Is there such a thing as a symplectic length?
https://mathoverflow.net/questions/496114

Test the universal positivity claim on the standard area torus ℝ²/ℤ².
Use lifts to the plane (a disk and an interval are simply connected).
In these translation coordinates the standard symplectic form is the determinant.
-/
namespace OMA.S_mo_496114
open Set
abbrev P := ℝ × ℝ
abbrev T := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
def q (x : P) : T := (↑x.1, ↑x.2)
def disk (r : ℝ) : Set P := {x | x.1^2 + x.2^2 < r^2}
def omega (u v : P) : ℝ := u.1*v.2 - u.2*v.1
structure Ball where
  r : ℝ
  pos : 0 < r
  liftMap : P → P
  smooth : ContDiffOn ℝ ⊤ liftMap (disk r)
  sympl : ∀ x ∈ disk r, ∀ u v, omega (fderiv ℝ liftMap x u) (fderiv ℝ liftMap x v) = omega u v
  inj : InjOn (q ∘ liftMap) (disk r)
  opened : IsOpen ((q ∘ liftMap) '' disk r)
noncomputable def costs (c : ℝ → P) : Set ℝ :=
  {s | ∃ n : ℕ, ∃ b : Fin n → Ball,
    (∀ t ∈ Icc (0:ℝ) 1, ∃ i, q (c t) ∈ (q ∘ (b i).liftMap) '' disk (b i).r) ∧
    s = ∑ i, Real.sqrt (Real.pi * (b i).r^2)}
theorem main : ∀ c : ℝ → P, ContDiffOn ℝ ⊤ c (Icc 0 1) →
  (∃ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, q (c t) ≠ q (c s)) →
  0 < sInf (costs c) := by sorry
end OMA.S_mo_496114

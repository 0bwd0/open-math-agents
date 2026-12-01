import Mathlib
/-! # Identifying the conformal equivalence class of a 2-torus subgroup of the cubical 3-torus
https://mathoverflow.net/questions/423839
-/
namespace OMA.S_mo_423839
abbrev Vec := Fin 3 → ℤ

def oriented (K L M : ℤ) (u v : Vec) : Prop :=
  u 1*v 2-u 2*v 1 = K ∧ u 2*v 0-u 0*v 2 = L ∧ u 0*v 1-u 1*v 0 = M

def dot (u v : Vec) : ℤ := u 0*v 0 + u 1*v 1 + u 2*v 2

/-- Squared length in the cubical metric of the point with plane coordinates (s,t). -/
noncomputable def metricSq (u v : Vec) (s t : ℝ) :=
  (s*u 0+t*v 0)^2 + (s*u 1+t*v 1)^2 + (s*u 2+t*v 2)^2

/-- Choose any integer pair with cross product the oriented primitive normal, then reduce
its explicit period ratio by the modular group. The integer kernel and metric identities
certify that the ratio is for the induced period lattice with its cubical metric. -/
theorem main : ∀ K L M : ℤ, Int.gcd (Int.gcd K L : ℤ) M = 1 →
  (∃ u v, oriented K L M u v) ∧
  ∀ u v, oriented K L M u v →
  (∀ x : Vec, K*x 0+L*x 1+M*x 2 = 0 ↔ ∃ a b : ℤ, ∀ i, x i = a*u i+b*v i) ∧
  ∃ z : UpperHalfPlane, z.re = (dot u v : ℝ) / dot u u ∧
    z.im = Real.sqrt ((K:ℝ)^2+(L:ℝ)^2+(M:ℝ)^2) / dot u u ∧
    (∀ s t : ℝ, metricSq u v s t = (dot u u : ℝ) * Complex.normSq ((s:ℂ)+t*(z:ℂ))) ∧
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, g • z ∈ ModularGroup.fd := by sorry
end OMA.S_mo_423839

import Mathlib
/-! # Isotropic ternary forms
https://mathoverflow.net/questions/208158 -/
namespace OMA.S_mo_208158
open Matrix
abbrev V := Fin 3 → ℤ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
def form (A : Mat) (x : V) : ℤ := x ⬝ᵥ (A *ᵥ x)
def model (x : V) : ℤ := x 0 * x 2 - x 1 ^ 2
def normalizer (G : Mat) (p v : V) : Mat :=
  let s := p ᵥ* G
  let t := v ᵥ* G
  let h := s ⬝ᵥ v
  Matrix.of ![(fun i => G.det * s i), (fun i => G.det * (crossProduct p v) i),
    (fun i => 2*h*t i - (t ⬝ᵥ v)*s i)]
theorem main : (∀ (A : Mat) (p : V), p ≠ 0 → form A p = 0 →
    let G := A + A.transpose
    G.det ≠ 0 → (∃ v : V, ((p ᵥ* G) ⬝ᵥ v) ≠ 0) ∧
    ∀ v : V, ((p ᵥ* G) ⬝ᵥ v) ≠ 0 →
      let M := normalizer G p v
      let m := 2 * G.det * ((p ᵥ* G) ⬝ᵥ v)^2
      m ≠ 0 ∧ M.det ≠ 0 ∧ ∀ x : V, m * form A x = model (M *ᵥ x)) ∧
    (let M : Mat := !![-1805,-1425,760;285,-95,0;19,15,8]
     M.det ≠ 0 ∧ ∀ x : V, (-6080) * (19*x 0^2+5*x 1^2-x 2^2) = model (M *ᵥ x)) := by sorry
end OMA.S_mo_208158

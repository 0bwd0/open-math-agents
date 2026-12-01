import Mathlib
/-! # Is the sum of saturated subsheaves also saturated?
https://mathoverflow.net/questions/489897

Standard affine chart presentation on the projective plane. We test the
assertion already for E = O ⊕ O(1) and the graphs O → O ⊕ O(1) of global
linear forms. On D₊(Xᵢ) the frame of O(1) is Xᵢ, so the graph is generated
by (1,L/Xᵢ). The three rows below list the normalized homogeneous coordinates
in the two affine coordinates of each chart. Saturation, sum and intersection
can all be tested on this affine cover.
-/
namespace OMA.S_mo_489897
abbrev R := MvPolynomial (Fin 2) ℂ
noncomputable def chartForm (a : Fin 3 → ℂ) (i : Fin 3) : R :=
  let x : R := MvPolynomial.X 0
  let y : R := MvPolynomial.X 1
  let c := MvPolynomial.C (σ := Fin 2) (R := ℂ)
  ![c (a 0) + c (a 1)*x + c (a 2)*y,
    c (a 0)*x + c (a 1) + c (a 2)*y,
    c (a 0)*x + c (a 1)*y + c (a 2)] i
noncomputable def graph (f : R) : Submodule R (R × R) where
  carrier := {v | v.2 = v.1 * f}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; change a.2 + b.2 = (a.1+b.1)*f; rw [add_mul, ha, hb]
  smul_mem' := by intro c a ha; change c*a.2 = (c*a.1)*f; rw [mul_assoc, ha]
def Saturated (P : Submodule R (R × R)) : Prop :=
  ∀ (r : R), r ≠ 0 → ∀ v : R × R, r • v ∈ P → v ∈ P
theorem main : ∀ (a b : Fin 3 → ℂ),
    (∀ i, Saturated (graph (chartForm a i))) →
    (∀ i, Saturated (graph (chartForm b i))) →
    (∀ i, Disjoint (graph (chartForm a i)) (graph (chartForm b i))) →
    ∀ i, Saturated (graph (chartForm a i) ⊔ graph (chartForm b i)) := by sorry
end OMA.S_mo_489897

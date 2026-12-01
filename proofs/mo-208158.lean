import OMAStatements.S_mo_208158
import Mathlib
open Matrix OMA.S_mo_208158
private lemma doubled (A : Mat) (x : V) : (x ᵥ* (A + A.transpose)) ⬝ᵥ x = 2 * form A x := by
  simp [form, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]; ring
private lemma ident (A : Mat) (p v x : V) (hp : form A p = 0) :
    let G := A + A.transpose
    2 * G.det * ((p ᵥ* G) ⬝ᵥ v)^2 * form A x = model (normalizer G p v *ᵥ x) := by
  dsimp only
  let G := A + A.transpose
  let B : Mat := Matrix.of ![p,v,x]
  have sym (a b : V) : (a ᵥ* G) ⬝ᵥ b = (b ᵥ* G) ⬝ᵥ a := by
    simp [G, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]; ring
  have entry (i j : Fin 3) : (B * G * B.transpose) i j = (B i ᵥ* G) ⬝ᵥ B j := rfl
  have hh : (B * G * B.transpose).det = B.det * G.det * B.det := by
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul]
  rw [Matrix.det_fin_three] at hh
  simp only [entry, show B 0 = p from rfl, show B 1 = v from rfl, show B 2 = x from rfl] at hh
  rw [show (p ᵥ* G) ⬝ᵥ p = 0 by rw [doubled, hp]; ring, sym v p, sym x p, sym x v, show (x ᵥ* G) ⬝ᵥ x = 2 * form A x from doubled A x] at hh
  have cb : B.det = crossProduct p v ⬝ᵥ x := by simp [B, Matrix.det_fin_three, dotProduct, Fin.sum_univ_three, crossProduct]; ring
  rw [cb] at hh
  let s := p ᵥ* G
  let t := v ᵥ* G
  let h := s ⬝ᵥ v
  change 2 * G.det * h^2 * form A x = ((fun i => G.det*s i) ⬝ᵥ x)*((fun i => 2*h*t i-(t ⬝ᵥ v)*s i) ⬝ᵥ x) - ((fun i => G.det*(crossProduct p v) i) ⬝ᵥ x)^2
  have distr (u w : V) (a b : ℤ) : (fun i => a*u i-b*w i) ⬝ᵥ x = a*(u ⬝ᵥ x)-b*(w ⬝ᵥ x) := by simp [dotProduct, Fin.sum_univ_three]; ring
  have scale (u : V) (a : ℤ) : (fun i => a*u i) ⬝ᵥ x = a*(u ⬝ᵥ x) := by simp [dotProduct, Fin.sum_univ_three]; ring
  rw [distr t s, scale s, scale (crossProduct p v)]
  dsimp only [h,s,t]
  linear_combination -G.det * hh

theorem OMA.solution : type_of% @OMA.S_mo_208158.main := by
  constructor
  · intro A p hp hz G hg
    constructor
    · have hn : p ᵥ* G ≠ 0 := fun e => hg (Matrix.exists_vecMul_eq_zero_iff.mp ⟨p,hp,e⟩)
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
      exact ⟨Pi.single i 1, by simpa using hi⟩
    · intro v hv M m
      have hm : m ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hg) (pow_ne_zero _ hv)
      have eqn (x : V) : m * form A x = model (M *ᵥ x) := ident A p v x hz
      refine ⟨hm, ?_, eqn⟩
      intro bad
      obtain ⟨x,hx,hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
      have h0 : form A x = 0 := by have h := eqn x; rw [hMx] at h; exact (mul_eq_zero.mp (by simpa [model] using h)).resolve_left hm
      have orth (y : V) : (x ᵥ* G) ⬝ᵥ y = 0 := by
        have h := eqn (x+y)
        rw [Matrix.mulVec_add,hMx,zero_add, ← eqn] at h
        have k := mul_left_cancel₀ hm h
        have ex : form A (x+y) = form A x + form A y + (x ᵥ* G) ⬝ᵥ y := by
          simp [form,G,Matrix.mulVec,Matrix.vecMul,dotProduct,Fin.sum_univ_three,Matrix.transpose_apply]; ring
        rw [ex,h0] at k; omega
      apply hg
      apply Matrix.exists_vecMul_eq_zero_iff.mp
      refine ⟨x,hx,?_⟩
      funext i; simpa using orth (Pi.single i 1)
  · dsimp only
    constructor
    · decide
    · intro x; simp [model,Matrix.mulVec,dotProduct,Fin.sum_univ_three]; ring

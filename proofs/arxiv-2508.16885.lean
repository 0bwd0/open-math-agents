import OMAStatements.S_arxiv_2508_16885
import Mathlib

open Polynomial Complex
open scoped BigOperators ComplexConjugate

namespace OMA.S_arxiv_2508_16885

private structure F9 where
  a : ZMod 3
  b : ZMod 3
  deriving DecidableEq

private lemma F9.ext {x y : F9} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; congr

private def F9.equivProd : F9 ≃ ZMod 3 × ZMod 3 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

private local instance : Fintype F9 := Fintype.ofEquiv (ZMod 3 × ZMod 3) F9.equivProd.symm

private lemma F9.natCard : Nat.card F9 = 9 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr F9.equivProd]
  decide

private def F9.addOp (x y : F9) : F9 := ⟨x.a + y.a, x.b + y.b⟩
private def F9.mulOp (x y : F9) : F9 := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩

private local instance : Zero F9 := ⟨⟨0, 0⟩⟩
private local instance : One F9 := ⟨⟨1, 0⟩⟩
private local instance : Add F9 := ⟨F9.addOp⟩
private local instance : Neg F9 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private local instance : Mul F9 := ⟨F9.mulOp⟩

private lemma F9.zero_a : (0 : F9).a = 0 := rfl
private lemma F9.zero_b : (0 : F9).b = 0 := rfl
private lemma F9.one_a : (1 : F9).a = 1 := rfl
private lemma F9.one_b : (1 : F9).b = 0 := rfl
private lemma F9.add_a (x y : F9) : (x + y).a = x.a + y.a := rfl
private lemma F9.add_b (x y : F9) : (x + y).b = x.b + y.b := rfl
private lemma F9.neg_a (x : F9) : (-x).a = -x.a := rfl
private lemma F9.neg_b (x : F9) : (-x).b = -x.b := rfl
private lemma F9.mul_a (x y : F9) : (x * y).a = x.a * y.a - x.b * y.b := rfl
private lemma F9.mul_b (x y : F9) : (x * y).b = x.a * y.b + x.b * y.a := rfl

private local instance : CommRing F9 :=
  CommRing.ofMinimalAxioms
    (add_assoc := fun x y z => F9.ext (by simp only [F9.add_a]; ring) (by simp only [F9.add_b]; ring))
    (zero_add := fun x => F9.ext (by simp only [F9.add_a, F9.zero_a]; ring) (by simp only [F9.add_b, F9.zero_b]; ring))
    (neg_add_cancel := fun x => F9.ext (by simp only [F9.add_a, F9.neg_a, F9.zero_a]; ring) (by simp only [F9.add_b, F9.neg_b, F9.zero_b]; ring))
    (mul_assoc := fun x y z => F9.ext (by simp only [F9.mul_a, F9.mul_b]; ring) (by simp only [F9.mul_a, F9.mul_b]; ring))
    (mul_comm := fun x y => F9.ext (by simp only [F9.mul_a]; ring) (by simp only [F9.mul_b]; ring))
    (one_mul := fun x => F9.ext (by simp only [F9.mul_a, F9.one_a, F9.one_b]; ring) (by simp only [F9.mul_b, F9.one_a, F9.one_b]; ring))
    (left_distrib := fun x y z => F9.ext (by simp only [F9.add_a, F9.add_b, F9.mul_a]; ring) (by simp only [F9.add_a, F9.add_b, F9.mul_b]; ring))

private def F9.invFast (x : F9) : F9 :=
  let x2 := F9.mulOp x x
  let x4 := F9.mulOp x2 x2
  F9.mulOp (F9.mulOp x4 x2) x

private lemma F9.isField : IsField F9 where
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    refine ⟨F9.invFast x, ?_⟩
    have hx' : x ≠ ⟨0, 0⟩ := hx
    change F9.mulOp x (F9.invFast x) = ⟨1, 0⟩
    revert x hx'
    decide

private noncomputable local instance : Field F9 := F9.isField.toField

private def F9.hom : ZMod 3 →+* F9 where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' x y := F9.ext (by change x * y = x * y - 0 * 0; ring)
    (by change (0 : ZMod 3) = x * 0 + 0 * y; ring)
  map_zero' := rfl
  map_add' x y := F9.ext (by change x + y = x + y; rfl)
    (by change (0 : ZMod 3) = 0 + 0; ring)

private local instance : Algebra (ZMod 3) F9 := RingHom.toAlgebra F9.hom

private structure F27 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq

private lemma F27.ext {x y : F27} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; congr

private def F27.equivProd : F27 ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.a, x.b, x.c)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

private local instance : Fintype F27 := Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3) F27.equivProd.symm

private lemma F27.natCard : Nat.card F27 = 27 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr F27.equivProd]
  decide

private def F27.addOp (x y : F27) : F27 := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
private def F27.mulOp (x y : F27) : F27 :=
  ⟨x.a * y.a - (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + (x.b * y.c + x.c * y.b) - x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a + x.c * y.c⟩

private local instance : Zero F27 := ⟨⟨0, 0, 0⟩⟩
private local instance : One F27 := ⟨⟨1, 0, 0⟩⟩
private local instance : Add F27 := ⟨F27.addOp⟩
private local instance : Neg F27 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
private local instance : Mul F27 := ⟨F27.mulOp⟩

private lemma F27.zero_a : (0 : F27).a = 0 := rfl
private lemma F27.zero_b : (0 : F27).b = 0 := rfl
private lemma F27.zero_c : (0 : F27).c = 0 := rfl
private lemma F27.one_a : (1 : F27).a = 1 := rfl
private lemma F27.one_b : (1 : F27).b = 0 := rfl
private lemma F27.one_c : (1 : F27).c = 0 := rfl
private lemma F27.add_a (x y : F27) : (x + y).a = x.a + y.a := rfl
private lemma F27.add_b (x y : F27) : (x + y).b = x.b + y.b := rfl
private lemma F27.add_c (x y : F27) : (x + y).c = x.c + y.c := rfl
private lemma F27.neg_a (x : F27) : (-x).a = -x.a := rfl
private lemma F27.neg_b (x : F27) : (-x).b = -x.b := rfl
private lemma F27.neg_c (x : F27) : (-x).c = -x.c := rfl
private lemma F27.mul_a (x y : F27) : (x * y).a = x.a * y.a - (x.b * y.c + x.c * y.b) := rfl
private lemma F27.mul_b (x y : F27) : (x * y).b = x.a * y.b + x.b * y.a + (x.b * y.c + x.c * y.b) - x.c * y.c := rfl
private lemma F27.mul_c (x y : F27) : (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a + x.c * y.c := rfl

private local instance : CommRing F27 :=
  CommRing.ofMinimalAxioms
    (add_assoc := fun x y z => F27.ext (by simp only [F27.add_a]; ring) (by simp only [F27.add_b]; ring) (by simp only [F27.add_c]; ring))
    (zero_add := fun x => F27.ext (by simp only [F27.add_a, F27.zero_a]; ring) (by simp only [F27.add_b, F27.zero_b]; ring) (by simp only [F27.add_c, F27.zero_c]; ring))
    (neg_add_cancel := fun x => F27.ext (by simp only [F27.add_a, F27.neg_a, F27.zero_a]; ring) (by simp only [F27.add_b, F27.neg_b, F27.zero_b]; ring) (by simp only [F27.add_c, F27.neg_c, F27.zero_c]; ring))
    (mul_assoc := fun x y z => F27.ext (by simp only [F27.mul_a, F27.mul_b, F27.mul_c]; ring) (by simp only [F27.mul_a, F27.mul_b, F27.mul_c]; ring) (by simp only [F27.mul_a, F27.mul_b, F27.mul_c]; ring))
    (mul_comm := fun x y => F27.ext (by simp only [F27.mul_a]; ring) (by simp only [F27.mul_b]; ring) (by simp only [F27.mul_c]; ring))
    (one_mul := fun x => F27.ext (by simp only [F27.mul_a, F27.one_a, F27.one_b, F27.one_c]; ring) (by simp only [F27.mul_b, F27.one_a, F27.one_b, F27.one_c]; ring) (by simp only [F27.mul_c, F27.one_a, F27.one_b, F27.one_c]; ring))
    (left_distrib := fun x y z => F27.ext (by simp only [F27.add_a, F27.add_b, F27.add_c, F27.mul_a]; ring) (by simp only [F27.add_a, F27.add_b, F27.add_c, F27.mul_b]; ring) (by simp only [F27.add_a, F27.add_b, F27.add_c, F27.mul_c]; ring))

private def F27.invFast (x : F27) : F27 :=
  let x2 := F27.mulOp x x
  let x4 := F27.mulOp x2 x2
  let x8 := F27.mulOp x4 x4
  let x16 := F27.mulOp x8 x8
  F27.mulOp (F27.mulOp x16 x8) x

private lemma F27.isField : IsField F27 where
  exists_pair_ne := ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, by decide⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    refine ⟨F27.invFast x, ?_⟩
    have hx' : x ≠ ⟨0, 0, 0⟩ := hx
    change F27.mulOp x (F27.invFast x) = ⟨1, 0, 0⟩
    revert x hx'
    decide

private noncomputable local instance : Field F27 := F27.isField.toField

private def F27.hom : ZMod 3 →+* F27 where
  toFun c := ⟨c, 0, 0⟩
  map_one' := rfl
  map_mul' x y := F27.ext (by change x * y = x * y - (0 * 0 + 0 * 0); ring)
    (by change (0 : ZMod 3) = x * 0 + 0 * y + (0 * 0 + 0 * 0) - 0 * 0; ring)
    (by change (0 : ZMod 3) = x * 0 + 0 * 0 + 0 * y + 0 * 0; ring)
  map_zero' := rfl
  map_add' x y := F27.ext (by change x + y = x + y; rfl)
    (by change (0 : ZMod 3) = 0 + 0; ring)
    (by change (0 : ZMod 3) = 0 + 0; ring)

private local instance : Algebra (ZMod 3) F27 := RingHom.toAlgebra F27.hom

private def fPoly : Polynomial (ZMod 3) :=
  X ^ 7 + X + C (2 : ZMod 3)

private lemma fPoly_natDegree : fPoly.natDegree = 7 := by
  unfold fPoly
  have h1 : (X + C (2 : ZMod 3) : Polynomial (ZMod 3)).natDegree < (X ^ 7 : Polynomial (ZMod 3)).natDegree := by
    rw [natDegree_X_pow]
    calc (X + C (2 : ZMod 3)).natDegree
        ≤ max (X : Polynomial (ZMod 3)).natDegree (C (2 : ZMod 3)).natDegree := natDegree_add_le _ _
      _ ≤ max 1 0 := by simp
      _ < 7 := by decide
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]

private lemma fPoly_separable : fPoly.Separable := by
  rw [Polynomial.separable_def]
  have hderiv : Polynomial.derivative fPoly = X ^ 6 + 1 := by
    unfold fPoly
    simp only [derivative_add, derivative_X_pow, derivative_X, derivative_C, add_zero]
    have h7 : C ((7 : ℕ) : ZMod 3) = (1 : Polynomial (ZMod 3)) := by
      have : ((7 : ℕ) : ZMod 3) = 1 := by decide
      rw [this, map_one]
    rw [h7, one_mul]
  rw [hderiv]
  refine ⟨C (2 : ZMod 3), -(C (2 : ZMod 3) * X), ?_⟩
  unfold fPoly
  have h4 : C (2 : ZMod 3) * C (2 : ZMod 3) = 1 := by
    rw [← map_mul]
    have : (2 : ZMod 3) * 2 = 1 := by decide
    rw [this, map_one]
  calc C (2 : ZMod 3) * (X ^ 7 + X + C 2) + -(C 2 * X) * (X ^ 6 + 1)
      = C (2 : ZMod 3) * C (2 : ZMod 3) := by ring
    _ = 1 := h4

private lemma eval_map_fPoly {E : Type} [CommRing E] [Algebra (ZMod 3) E] (x : E) :
    (fPoly.map (algebraMap (ZMod 3) E)).eval x =
      (let x2 := x * x; let x4 := x2 * x2; x4 * x2 * x) + x + algebraMap (ZMod 3) E 2 := by
  unfold fPoly
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    eval_add, eval_pow, eval_X, eval_C]
  ring

private lemma card_curve_eq_sum {E : Type} [Fintype E] [DecidableEq E] [CommRing E]
    (g : E → E) :
    Nat.card {pt : E × E // pt.2 ^ 2 = g pt.1} =
      ∑ x : E, (Finset.univ.filter fun y : E => y * y = g x).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 : (Finset.univ.filter fun pt : E × E => pt.2 ^ 2 = g pt.1).card =
      ∑ pt : E × E, if pt.2 * pt.2 = g pt.1 then 1 else 0 := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro pt _
    rw [sq]
  rw [h1, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.card_filter]

private def F3.fVal (x : ZMod 3) : ZMod 3 :=
  let x2 := x * x
  let x4 := x2 * x2
  x4 * x2 * x + x + 2

private lemma pointCount_F3 : pointCount (ZMod 3) (ZMod 3) fPoly = 4 := by
  unfold pointCount
  rw [if_pos fPoly_natDegree]
  have heq : {pt : ZMod 3 × ZMod 3 // pt.2 ^ 2 = (fPoly.map (algebraMap (ZMod 3) (ZMod 3))).eval pt.1} =
      {pt : ZMod 3 × ZMod 3 // pt.2 ^ 2 = F3.fVal pt.1} := by
    congr 1; funext pt; rw [eval_map_fPoly]; rfl
  rw [heq, card_curve_eq_sum]
  have hsum : (∑ x : ZMod 3, (Finset.univ.filter fun y : ZMod 3 => y * y = F3.fVal x).card) = 3 := by
    decide
  rw [hsum]

private def F9.fVal (x : F9) : F9 :=
  let x2 := F9.mulOp x x
  let x4 := F9.mulOp x2 x2
  F9.addOp (F9.addOp (F9.mulOp (F9.mulOp x4 x2) x) x) ⟨2, 0⟩

private def F27.fVal (x : F27) : F27 :=
  let x2 := F27.mulOp x x
  let x4 := F27.mulOp x2 x2
  F27.addOp (F27.addOp (F27.mulOp (F27.mulOp x4 x2) x) x) ⟨2, 0, 0⟩

private lemma pointCount_F9 : pointCount (ZMod 3) F9 fPoly = 10 := by
  unfold pointCount
  rw [if_pos fPoly_natDegree]
  have heq : {pt : F9 × F9 // pt.2 ^ 2 = (fPoly.map (algebraMap (ZMod 3) F9)).eval pt.1} =
      {pt : F9 × F9 // pt.2 ^ 2 = F9.fVal pt.1} := by
    congr 1; funext pt; rw [eval_map_fPoly]; rfl
  rw [heq, card_curve_eq_sum]
  have hsum : (∑ x : F9, (Finset.univ.filter fun y : F9 => F9.mulOp y y = F9.fVal x).card) = 9 := by
    decide
  exact congrArg (· + 1) hsum

private lemma pointCount_F27 : pointCount (ZMod 3) F27 fPoly = 10 := by
  unfold pointCount
  rw [if_pos fPoly_natDegree]
  have heq : {pt : F27 × F27 // pt.2 ^ 2 = (fPoly.map (algebraMap (ZMod 3) F27)).eval pt.1} =
      {pt : F27 × F27 // pt.2 ^ 2 = F27.fVal pt.1} := by
    congr 1; funext pt; rw [eval_map_fPoly]; rfl
  rw [heq, card_curve_eq_sum]
  have hsum : (∑ x : F27, (Finset.univ.filter fun y : F27 => F27.mulOp y y = F27.fVal x).card) = 9 := by
    decide
  exact congrArg (· + 1) hsum

private noncomputable def θ₀ : ℝ := Real.arccos (1 / Real.sqrt 3) / 3

private noncomputable def ω₃ : ℂ := -1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I

private noncomputable def w₀ : ℂ := (Real.sqrt 3 : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)

private noncomputable def wVec : Fin 3 → ℂ := ![w₀, w₀ * ω₃, w₀ * ω₃ ^ 2]

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma ω₃_cube : ω₃ ^ 3 = 1 := by
  apply Complex.ext
  · simp only [ω₃, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    nlinarith [sqrt3_sq]
  · simp only [ω₃, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring_nf
    rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 * Real.sqrt 3 ^ 2 by ring, sqrt3_sq]
    ring

private lemma ω₃_sum : 1 + ω₃ + ω₃ ^ 2 = 0 := by
  apply Complex.ext
  · simp only [ω₃, sq, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re]
    nlinarith [sqrt3_sq]
  · simp only [ω₃, sq, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im]
    nlinarith [sqrt3_sq]

private lemma normSq_ω₃ : normSq ω₃ = 1 := by
  simp only [ω₃, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [sqrt3_sq]

private lemma normSq_w₀ : normSq w₀ = 3 := by
  unfold w₀
  rw [map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  nlinarith [sqrt3_sq]

private lemma normSq_wVec (i : Fin 3) : normSq (wVec i) = 3 := by
  fin_cases i
  · exact normSq_w₀
  · simp [wVec, map_mul, normSq_w₀, normSq_ω₃]
  · simp [wVec, map_mul, map_pow, normSq_w₀, normSq_ω₃]

private lemma w₀_cube_add_conj : w₀ ^ 3 + conj (w₀ ^ 3) = 6 := by
  have h1 : w₀ ^ 3 = ((Real.sqrt 3 ^ 3 : ℝ) : ℂ) * Complex.exp (((3 * θ₀ : ℝ) : ℂ) * Complex.I) := by
    unfold w₀
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [Complex.add_conj, h1]
  have hre : (((Real.sqrt 3 ^ 3 : ℝ) : ℂ) * Complex.exp (((3 * θ₀ : ℝ) : ℂ) * Complex.I)).re =
      Real.sqrt 3 ^ 3 * Real.cos (3 * θ₀) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
      ← Complex.ofReal_sin, Complex.mul_I_re, Complex.ofReal_im]
    ring
  rw [hre]
  have h3θ : 3 * θ₀ = Real.arccos (1 / Real.sqrt 3) := by unfold θ₀; ring
  have hsqrt_ge1 : 1 ≤ Real.sqrt 3 := by
    have : (1 : ℝ) = Real.sqrt 1 := by norm_num
    rw [this]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 3 := by linarith
  have hmem1 : -1 ≤ 1 / Real.sqrt 3 := by
    have : 0 ≤ 1 / Real.sqrt 3 := by positivity
    linarith
  have hmem2 : 1 / Real.sqrt 3 ≤ 1 := by
    rw [div_le_one hsqrt_pos]
    exact hsqrt_ge1
  rw [h3θ, Real.cos_arccos hmem1 hmem2]
  have hval : Real.sqrt 3 ^ 3 * (1 / Real.sqrt 3) = 3 := by
    field_simp [hsqrt_pos.ne']
    exact sqrt3_sq
  rw [hval]
  push_cast
  norm_num

private lemma wVec_cube (i : Fin 3) : wVec i ^ 3 = w₀ ^ 3 := by
  fin_cases i
  · rfl
  · change (w₀ * ω₃) ^ 3 = w₀ ^ 3
    rw [mul_pow, ω₃_cube, mul_one]
  · change (w₀ * ω₃ ^ 2) ^ 3 = w₀ ^ 3
    rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, ω₃_cube, one_pow, mul_one]

private lemma powerSum_wVec_1 : powerSum wVec 1 = 0 := by
  unfold powerSum
  rw [Fin.sum_univ_three]
  simp only [wVec, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hsum : w₀ + w₀ * ω₃ + w₀ * ω₃ ^ 2 = 0 := by
    calc w₀ + w₀ * ω₃ + w₀ * ω₃ ^ 2 = w₀ * (1 + ω₃ + ω₃ ^ 2) := by ring
      _ = 0 := by rw [ω₃_sum, mul_zero]
  have hconj : conj w₀ + conj (w₀ * ω₃) + conj (w₀ * ω₃ ^ 2) = 0 := by
    rw [← map_add, ← map_add, hsum, map_zero]
  linear_combination hsum + hconj

private lemma powerSum_wVec_2 : powerSum wVec 2 = 0 := by
  unfold powerSum
  rw [Fin.sum_univ_three]
  simp only [wVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hω4 : ω₃ ^ 4 = ω₃ := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, ω₃_cube, one_mul, pow_one]
  have hsum : w₀ ^ 2 + (w₀ * ω₃) ^ 2 + (w₀ * ω₃ ^ 2) ^ 2 = 0 := by
    calc w₀ ^ 2 + (w₀ * ω₃) ^ 2 + (w₀ * ω₃ ^ 2) ^ 2
        = w₀ ^ 2 * (1 + ω₃ ^ 2 + ω₃ ^ 4) := by ring
      _ = w₀ ^ 2 * (1 + ω₃ + ω₃ ^ 2) := by rw [hω4]; ring
      _ = 0 := by rw [ω₃_sum, mul_zero]
  have hconj : conj w₀ ^ 2 + conj (w₀ * ω₃) ^ 2 + conj (w₀ * ω₃ ^ 2) ^ 2 = 0 := by
    rw [← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_add, hsum, map_zero]
  linear_combination hsum + hconj

private lemma powerSum_wVec_3 : powerSum wVec 3 = 18 := by
  unfold powerSum
  rw [Fin.sum_univ_three]
  have h0 : wVec 0 ^ 3 + conj (wVec 0) ^ 3 = 6 := by
    rw [← map_pow, wVec_cube 0]; exact w₀_cube_add_conj
  have h1 : wVec 1 ^ 3 + conj (wVec 1) ^ 3 = 6 := by
    rw [← map_pow, wVec_cube 1]; exact w₀_cube_add_conj
  have h2 : wVec 2 ^ 3 + conj (wVec 2) ^ 3 = 6 := by
    rw [← map_pow, wVec_cube 2]; exact w₀_cube_add_conj
  linear_combination h0 + h1 + h2

private lemma wVec_six (i : Fin 3) : (18 : ℂ) = -(wVec i ^ 6 + conj (wVec i) ^ 6) := by
  have h3 : wVec i ^ 3 + conj (wVec i) ^ 3 = 6 := by
    rw [← map_pow, wVec_cube i]
    exact w₀_cube_add_conj
  have hmul : wVec i * conj (wVec i) = 3 := by
    rw [Complex.mul_conj, normSq_wVec i]
    norm_num
  have hid : wVec i ^ 6 + conj (wVec i) ^ 6 =
      (wVec i ^ 3 + conj (wVec i) ^ 3) ^ 2 - 2 * (wVec i * conj (wVec i)) ^ 3 := by
    ring
  rw [hid, h3, hmul]
  norm_num

private lemma disproof_aux : ¬ (type_of% @OMA.S_arxiv_2508_16885.main) := by
  intro h
  have hcard3 : Nat.card (ZMod 3) = 3 ^ 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    norm_num
  have hcard9 : Nat.card F9 = (Nat.card (ZMod 3)) ^ 2 := by
    rw [F9.natCard, hcard3]
    norm_num
  have hcard27 : Nat.card F27 = (Nat.card (ZMod 3)) ^ 3 := by
    rw [F27.natCard, hcard3]
    norm_num
  have hcontra := h (ZMod 3) F9 F27 3 1 6
    (by decide) (by decide) (by decide) (by decide)
    hcard3 hcard9 hcard27
    fPoly fPoly_separable (Or.inl fPoly_natDegree)
    wVec (fun i => by rw [normSq_wVec i, hcard3]; norm_num)
    (by rw [powerSum_wVec_1, hcard3, pointCount_F3]; norm_num)
    (by rw [powerSum_wVec_2, hcard3, pointCount_F9]; norm_num)
    (by rw [powerSum_wVec_3, hcard3, pointCount_F27]; norm_num)
    (fun _ => (18 : ℤ))
    (fun _ _ _ => le_rfl)
    (fun i => by exact_mod_cast wVec_six i)
    (fun _ => ⟨6, by norm_num⟩)
  apply hcontra
  right
  norm_num

end OMA.S_arxiv_2508_16885

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_16885.main) :=
  OMA.S_arxiv_2508_16885.disproof_aux

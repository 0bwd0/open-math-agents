import OMAStatements.S_mo_405008
import Mathlib.Algebra.Quaternion
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.ULift
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Tactic

namespace OMA.P_mo_405008

open OMA.S_mo_405008

private lemma not_five_dvd_one : ¬ (5 : ℕ) ∣ 1 := by decide

private def Z5 : Subring ℚ where
  carrier := {q : ℚ | ¬ (5 : ℕ) ∣ q.den}
  zero_mem' := by simpa using not_five_dvd_one
  one_mem' := by simpa using not_five_dvd_one
  neg_mem' {x} hx := by simpa [Rat.neg_den] using hx
  add_mem' {a b} ha hb := by
    intro h
    have hp : Nat.Prime 5 := by decide
    have hd := h.trans (Rat.add_den_dvd a b)
    rcases hp.dvd_mul.mp hd with ha' | hb'
    · exact ha ha'
    · exact hb hb'
  mul_mem' {a b} ha hb := by
    intro h
    have hp : Nat.Prime 5 := by decide
    have hd := h.trans (Rat.mul_den_dvd a b)
    rcases hp.dvd_mul.mp hd with ha' | hb'
    · exact ha ha'
    · exact hb hb'

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma z5_den_ne_zero (q : Z5) : (q.1.den : ZMod 5) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact q.2

private def mod5 : Z5 →+* ZMod 5 where
  toFun q := (q.1.num : ZMod 5) * (q.1.den : ZMod 5)⁻¹
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by
    have ha0 : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.1.den_nz
    have hb0 : (b.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.1.den_nz
    have hab0 : ((a.1 + b.1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a.1 + b.1).den_nz
    have hq : ((a.1 + b.1).num : ℚ) / (a.1 + b.1).den =
        (a.1.num : ℚ) / a.1.den + (b.1.num : ℚ) / b.1.den := by
      simp [Rat.num_div_den]
    have hq2 : ((a.1 + b.1).num : ℚ) * ((a.1.den : ℚ) * b.1.den) =
        ((a.1.num : ℚ) * b.1.den + (b.1.num : ℚ) * a.1.den) * (a.1 + b.1).den := by
      field_simp [ha0, hb0, hab0] at hq
      linarith
    have hz : (a.1 + b.1).num * ((a.1.den : ℤ) * b.1.den) =
        (a.1.num * b.1.den + b.1.num * a.1.den) * (a.1 + b.1).den := by
      exact_mod_cast hq2
    have hzm := congrArg (Int.cast : ℤ → ZMod 5) hz
    push_cast at hzm
    change ((a.1 + b.1).num : ZMod 5) * ((a.1 + b.1).den : ZMod 5)⁻¹ =
      (a.1.num : ZMod 5) * (a.1.den : ZMod 5)⁻¹ + (b.1.num : ZMod 5) * (b.1.den : ZMod 5)⁻¹
    have haZ := z5_den_ne_zero a
    have hbZ := z5_den_ne_zero b
    have habZ : ((a.1 + b.1).den : ZMod 5) ≠ 0 := z5_den_ne_zero (a + b)
    field_simp [haZ, hbZ, habZ]
    linear_combination hzm
  map_mul' a b := by
    have ha0 : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.1.den_nz
    have hb0 : (b.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.1.den_nz
    have hab0 : ((a.1 * b.1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a.1 * b.1).den_nz
    have hq : ((a.1 * b.1).num : ℚ) / (a.1 * b.1).den =
        ((a.1.num : ℚ) / a.1.den) * ((b.1.num : ℚ) / b.1.den) := by
      simp [Rat.num_div_den]
    have hq2 : ((a.1 * b.1).num : ℚ) * ((a.1.den : ℚ) * b.1.den) =
        ((a.1.num : ℚ) * b.1.num) * (a.1 * b.1).den := by
      field_simp [ha0, hb0, hab0] at hq
      linarith
    have hz : (a.1 * b.1).num * ((a.1.den : ℤ) * b.1.den) =
        (a.1.num * b.1.num) * (a.1 * b.1).den := by
      exact_mod_cast hq2
    have hzm := congrArg (Int.cast : ℤ → ZMod 5) hz
    push_cast at hzm
    change ((a.1 * b.1).num : ZMod 5) * ((a.1 * b.1).den : ZMod 5)⁻¹ =
      ((a.1.num : ZMod 5) * (a.1.den : ZMod 5)⁻¹) * ((b.1.num : ZMod 5) * (b.1.den : ZMod 5)⁻¹)
    have haZ := z5_den_ne_zero a
    have hbZ := z5_den_ne_zero b
    have habZ : ((a.1 * b.1).den : ZMod 5) ≠ 0 := z5_den_ne_zero (a * b)
    field_simp [haZ, hbZ, habZ]
    linear_combination hzm

private def HQ5 : Subring (Quaternion ℚ) where
  carrier := {q : Quaternion ℚ | q.re ∈ Z5 ∧ q.imI ∈ Z5 ∧ q.imJ ∈ Z5 ∧ q.imK ∈ Z5}
  zero_mem' := ⟨Z5.zero_mem, Z5.zero_mem, Z5.zero_mem, Z5.zero_mem⟩
  one_mem' := ⟨Z5.one_mem, Z5.zero_mem, Z5.zero_mem, Z5.zero_mem⟩
  neg_mem' {q} hq := ⟨Z5.neg_mem hq.1, Z5.neg_mem hq.2.1, Z5.neg_mem hq.2.2.1, Z5.neg_mem hq.2.2.2⟩
  add_mem' {a b} ha hb :=
    ⟨Z5.add_mem ha.1 hb.1, Z5.add_mem ha.2.1 hb.2.1,
     Z5.add_mem ha.2.2.1 hb.2.2.1, Z5.add_mem ha.2.2.2 hb.2.2.2⟩
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
    · exact Z5.sub_mem (Z5.sub_mem (Z5.sub_mem (Z5.mul_mem ha.1 hb.1) (Z5.mul_mem ha.2.1 hb.2.1))
        (Z5.mul_mem ha.2.2.1 hb.2.2.1)) (Z5.mul_mem ha.2.2.2 hb.2.2.2)
    · exact Z5.sub_mem (Z5.add_mem (Z5.add_mem (Z5.mul_mem ha.1 hb.2.1) (Z5.mul_mem ha.2.1 hb.1))
        (Z5.mul_mem ha.2.2.1 hb.2.2.2)) (Z5.mul_mem ha.2.2.2 hb.2.2.1)
    · exact Z5.add_mem (Z5.add_mem (Z5.sub_mem (Z5.mul_mem ha.1 hb.2.2.1) (Z5.mul_mem ha.2.1 hb.2.2.2))
        (Z5.mul_mem ha.2.2.1 hb.1)) (Z5.mul_mem ha.2.2.2 hb.2.1)
    · exact Z5.add_mem (Z5.sub_mem (Z5.add_mem (Z5.mul_mem ha.1 hb.2.2.2) (Z5.mul_mem ha.2.1 hb.2.2.1))
        (Z5.mul_mem ha.2.2.1 hb.2.1)) (Z5.mul_mem ha.2.2.2 hb.1)

private def mat2 {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private def phiMat (q : HQ5) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  let a := mod5 ⟨q.1.re, q.2.1⟩
  let b := mod5 ⟨q.1.imI, q.2.2.1⟩
  let c := mod5 ⟨q.1.imJ, q.2.2.2.1⟩
  let d := mod5 ⟨q.1.imK, q.2.2.2.2⟩
  mat2 (a + 2 * b) (c + 2 * d) (-c + 2 * d) (a - 2 * b)

private lemma phiMat_one : phiMat 1 = 1 := by
  have h1 : (⟨(1 : HQ5).1.re, (1 : HQ5).2.1⟩ : Z5) = 1 := rfl
  have h0i : (⟨(1 : HQ5).1.imI, (1 : HQ5).2.2.1⟩ : Z5) = 0 := rfl
  have h0j : (⟨(1 : HQ5).1.imJ, (1 : HQ5).2.2.2.1⟩ : Z5) = 0 := rfl
  have h0k : (⟨(1 : HQ5).1.imK, (1 : HQ5).2.2.2.2⟩ : Z5) = 0 := rfl
  have hm1 : mod5 1 = 1 := map_one mod5
  have hm0 : mod5 0 = 0 := map_zero mod5
  ext i j
  fin_cases i <;> fin_cases j
  · change mod5 ⟨(1 : HQ5).1.re, (1 : HQ5).2.1⟩ + 2 * mod5 ⟨(1 : HQ5).1.imI, (1 : HQ5).2.2.1⟩ = 1
    rw [h1, h0i, hm1, hm0]; ring
  · change mod5 ⟨(1 : HQ5).1.imJ, (1 : HQ5).2.2.2.1⟩ + 2 * mod5 ⟨(1 : HQ5).1.imK, (1 : HQ5).2.2.2.2⟩ = 0
    rw [h0j, h0k, hm0]; ring
  · change -mod5 ⟨(1 : HQ5).1.imJ, (1 : HQ5).2.2.2.1⟩ + 2 * mod5 ⟨(1 : HQ5).1.imK, (1 : HQ5).2.2.2.2⟩ = 0
    rw [h0j, h0k, hm0]; ring
  · change mod5 ⟨(1 : HQ5).1.re, (1 : HQ5).2.1⟩ - 2 * mod5 ⟨(1 : HQ5).1.imI, (1 : HQ5).2.2.1⟩ = 1
    rw [h1, h0i, hm1, hm0]; ring

private lemma phiMat_add (x y : HQ5) : phiMat (x + y) = phiMat x + phiMat y := by
  have har : mod5 ⟨x.1.re + y.1.re, (x + y).2.1⟩ = mod5 ⟨x.1.re, x.2.1⟩ + mod5 ⟨y.1.re, y.2.1⟩ := by
    have heq : (⟨x.1.re + y.1.re, (x + y).2.1⟩ : Z5) = ⟨x.1.re, x.2.1⟩ + ⟨y.1.re, y.2.1⟩ := by
      apply Subtype.ext; rfl
    have hm := congrArg mod5 heq
    rwa [map_add] at hm
  have hai : mod5 ⟨x.1.imI + y.1.imI, (x + y).2.2.1⟩ = mod5 ⟨x.1.imI, x.2.2.1⟩ + mod5 ⟨y.1.imI, y.2.2.1⟩ := by
    have heq : (⟨x.1.imI + y.1.imI, (x + y).2.2.1⟩ : Z5) = ⟨x.1.imI, x.2.2.1⟩ + ⟨y.1.imI, y.2.2.1⟩ := by
      apply Subtype.ext; rfl
    have hm := congrArg mod5 heq
    rwa [map_add] at hm
  have haj : mod5 ⟨x.1.imJ + y.1.imJ, (x + y).2.2.2.1⟩ = mod5 ⟨x.1.imJ, x.2.2.2.1⟩ + mod5 ⟨y.1.imJ, y.2.2.2.1⟩ := by
    have heq : (⟨x.1.imJ + y.1.imJ, (x + y).2.2.2.1⟩ : Z5) = ⟨x.1.imJ, x.2.2.2.1⟩ + ⟨y.1.imJ, y.2.2.2.1⟩ := by
      apply Subtype.ext; rfl
    have hm := congrArg mod5 heq
    rwa [map_add] at hm
  have hak : mod5 ⟨x.1.imK + y.1.imK, (x + y).2.2.2.2⟩ = mod5 ⟨x.1.imK, x.2.2.2.2⟩ + mod5 ⟨y.1.imK, y.2.2.2.2⟩ := by
    have heq : (⟨x.1.imK + y.1.imK, (x + y).2.2.2.2⟩ : Z5) = ⟨x.1.imK, x.2.2.2.2⟩ + ⟨y.1.imK, y.2.2.2.2⟩ := by
      apply Subtype.ext; rfl
    have hm := congrArg mod5 heq
    rwa [map_add] at hm
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [phiMat, mat2, Matrix.add_apply, Matrix.of_apply] <;>
    dsimp <;> (first | rw [har, hai] | rw [haj, hak]) <;> ring

private lemma phiMat_mul (x y : HQ5) : phiMat (x * y) = phiMat x * phiMat y := by
  have h4 : (4 : ZMod 5) = -1 := by decide
  have hr : mod5 ⟨(x.1 * y.1).re, (x * y).2.1⟩ =
      mod5 ⟨x.1.re, x.2.1⟩ * mod5 ⟨y.1.re, y.2.1⟩ -
      mod5 ⟨x.1.imI, x.2.2.1⟩ * mod5 ⟨y.1.imI, y.2.2.1⟩ -
      mod5 ⟨x.1.imJ, x.2.2.2.1⟩ * mod5 ⟨y.1.imJ, y.2.2.2.1⟩ -
      mod5 ⟨x.1.imK, x.2.2.2.2⟩ * mod5 ⟨y.1.imK, y.2.2.2.2⟩ := by
    have heq : (⟨(x.1 * y.1).re, (x * y).2.1⟩ : Z5) =
        ⟨x.1.re, x.2.1⟩ * ⟨y.1.re, y.2.1⟩ - ⟨x.1.imI, x.2.2.1⟩ * ⟨y.1.imI, y.2.2.1⟩ -
        ⟨x.1.imJ, x.2.2.2.1⟩ * ⟨y.1.imJ, y.2.2.2.1⟩ - ⟨x.1.imK, x.2.2.2.2⟩ * ⟨y.1.imK, y.2.2.2.2⟩ := by
      apply Subtype.ext; simp
    have hm := congrArg mod5 heq
    simp only [map_sub, map_mul] at hm
    exact hm
  have hi : mod5 ⟨(x.1 * y.1).imI, (x * y).2.2.1⟩ =
      mod5 ⟨x.1.re, x.2.1⟩ * mod5 ⟨y.1.imI, y.2.2.1⟩ +
      mod5 ⟨x.1.imI, x.2.2.1⟩ * mod5 ⟨y.1.re, y.2.1⟩ +
      mod5 ⟨x.1.imJ, x.2.2.2.1⟩ * mod5 ⟨y.1.imK, y.2.2.2.2⟩ -
      mod5 ⟨x.1.imK, x.2.2.2.2⟩ * mod5 ⟨y.1.imJ, y.2.2.2.1⟩ := by
    have heq : (⟨(x.1 * y.1).imI, (x * y).2.2.1⟩ : Z5) =
        ⟨x.1.re, x.2.1⟩ * ⟨y.1.imI, y.2.2.1⟩ + ⟨x.1.imI, x.2.2.1⟩ * ⟨y.1.re, y.2.1⟩ +
        ⟨x.1.imJ, x.2.2.2.1⟩ * ⟨y.1.imK, y.2.2.2.2⟩ - ⟨x.1.imK, x.2.2.2.2⟩ * ⟨y.1.imJ, y.2.2.2.1⟩ := by
      apply Subtype.ext; simp
    have hm := congrArg mod5 heq
    simp only [map_add, map_sub, map_mul] at hm
    exact hm
  have hj : mod5 ⟨(x.1 * y.1).imJ, (x * y).2.2.2.1⟩ =
      mod5 ⟨x.1.re, x.2.1⟩ * mod5 ⟨y.1.imJ, y.2.2.2.1⟩ -
      mod5 ⟨x.1.imI, x.2.2.1⟩ * mod5 ⟨y.1.imK, y.2.2.2.2⟩ +
      mod5 ⟨x.1.imJ, x.2.2.2.1⟩ * mod5 ⟨y.1.re, y.2.1⟩ +
      mod5 ⟨x.1.imK, x.2.2.2.2⟩ * mod5 ⟨y.1.imI, y.2.2.1⟩ := by
    have heq : (⟨(x.1 * y.1).imJ, (x * y).2.2.2.1⟩ : Z5) =
        ⟨x.1.re, x.2.1⟩ * ⟨y.1.imJ, y.2.2.2.1⟩ - ⟨x.1.imI, x.2.2.1⟩ * ⟨y.1.imK, y.2.2.2.2⟩ +
        ⟨x.1.imJ, x.2.2.2.1⟩ * ⟨y.1.re, y.2.1⟩ + ⟨x.1.imK, x.2.2.2.2⟩ * ⟨y.1.imI, y.2.2.1⟩ := by
      apply Subtype.ext; simp
    have hm := congrArg mod5 heq
    simp only [map_add, map_sub, map_mul] at hm
    exact hm
  have hk : mod5 ⟨(x.1 * y.1).imK, (x * y).2.2.2.2⟩ =
      mod5 ⟨x.1.re, x.2.1⟩ * mod5 ⟨y.1.imK, y.2.2.2.2⟩ +
      mod5 ⟨x.1.imI, x.2.2.1⟩ * mod5 ⟨y.1.imJ, y.2.2.2.1⟩ -
      mod5 ⟨x.1.imJ, x.2.2.2.1⟩ * mod5 ⟨y.1.imI, y.2.2.1⟩ +
      mod5 ⟨x.1.imK, x.2.2.2.2⟩ * mod5 ⟨y.1.re, y.2.1⟩ := by
    have heq : (⟨(x.1 * y.1).imK, (x * y).2.2.2.2⟩ : Z5) =
        ⟨x.1.re, x.2.1⟩ * ⟨y.1.imK, y.2.2.2.2⟩ + ⟨x.1.imI, x.2.2.1⟩ * ⟨y.1.imJ, y.2.2.2.1⟩ -
        ⟨x.1.imJ, x.2.2.2.1⟩ * ⟨y.1.imI, y.2.2.1⟩ + ⟨x.1.imK, x.2.2.2.2⟩ * ⟨y.1.re, y.2.1⟩ := by
      apply Subtype.ext; simp
    have hm := congrArg mod5 heq
    simp only [map_add, map_sub, map_mul] at hm
    exact hm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [phiMat, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] <;>
    dsimp
  · rw [hr, hi]; ring_nf; simp [h4]; ring
  · rw [hj, hk]; ring_nf; simp [h4]; ring
  · rw [hj, hk]; ring_nf; simp [h4]; ring
  · rw [hr, hi]; ring_nf; simp [h4]; ring

private def phiRing : HQ5 →+* Matrix (Fin 2) (Fin 2) (ZMod 5) where
  toFun := phiMat
  map_one' := phiMat_one
  map_mul' := phiMat_mul
  map_zero' := by
    have hz : mod5 0 = 0 := map_zero mod5
    have hr : (⟨(0 : HQ5).1.re, (0 : HQ5).2.1⟩ : Z5) = 0 := rfl
    have hi : (⟨(0 : HQ5).1.imI, (0 : HQ5).2.2.1⟩ : Z5) = 0 := rfl
    have hj : (⟨(0 : HQ5).1.imJ, (0 : HQ5).2.2.2.1⟩ : Z5) = 0 := rfl
    have hk : (⟨(0 : HQ5).1.imK, (0 : HQ5).2.2.2.2⟩ : Z5) = 0 := rfl
    ext i j
    fin_cases i <;> fin_cases j
    · change mod5 ⟨(0 : HQ5).1.re, (0 : HQ5).2.1⟩ + 2 * mod5 ⟨(0 : HQ5).1.imI, (0 : HQ5).2.2.1⟩ = 0
      rw [hr, hi, hz]; ring
    · change mod5 ⟨(0 : HQ5).1.imJ, (0 : HQ5).2.2.2.1⟩ + 2 * mod5 ⟨(0 : HQ5).1.imK, (0 : HQ5).2.2.2.2⟩ = 0
      rw [hj, hk, hz]; ring
    · change -mod5 ⟨(0 : HQ5).1.imJ, (0 : HQ5).2.2.2.1⟩ + 2 * mod5 ⟨(0 : HQ5).1.imK, (0 : HQ5).2.2.2.2⟩ = 0
      rw [hj, hk, hz]; ring
    · change mod5 ⟨(0 : HQ5).1.re, (0 : HQ5).2.1⟩ - 2 * mod5 ⟨(0 : HQ5).1.imI, (0 : HQ5).2.2.1⟩ = 0
      rw [hr, hi, hz]; ring
  map_add' := phiMat_add

private def R0 : Subring (Quaternion ℚ) where
  carrier := {q : Quaternion ℚ | ∃ h : q ∈ HQ5, phiRing ⟨q, h⟩ 1 0 = 0}
  zero_mem' := ⟨HQ5.zero_mem, by
    change phiRing 0 1 0 = 0
    simp [map_zero]⟩
  one_mem' := ⟨HQ5.one_mem, by
    change phiRing 1 1 0 = 0
    simp [map_one]⟩
  neg_mem' {x} hx := ⟨HQ5.neg_mem hx.1, by
    have : (⟨-x, HQ5.neg_mem hx.1⟩ : HQ5) = -⟨x, hx.1⟩ := rfl
    rw [this, map_neg, Matrix.neg_apply, hx.2, neg_zero]⟩
  add_mem' {a b} ha hb := ⟨HQ5.add_mem ha.1 hb.1, by
    have : (⟨a + b, HQ5.add_mem ha.1 hb.1⟩ : HQ5) = ⟨a, ha.1⟩ + ⟨b, hb.1⟩ := rfl
    rw [this, map_add, Matrix.add_apply, ha.2, hb.2, add_zero]⟩
  mul_mem' {a b} ha hb := ⟨HQ5.mul_mem ha.1 hb.1, by
    have : (⟨a * b, HQ5.mul_mem ha.1 hb.1⟩ : HQ5) = ⟨a, ha.1⟩ * ⟨b, hb.1⟩ := rfl
    rw [this, map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.2, hb.2]
    simp⟩

private def psi2 : R0 →+* ZMod 5 where
  toFun q := phiRing ⟨q.1, q.2.1⟩ 1 1
  map_one' := by
    change phiRing 1 1 1 = 1
    simp [map_one]
  map_zero' := by
    change phiRing 0 1 1 = 0
    simp [map_zero]
  map_add' a b := by
    have : (⟨(a + b).1, (a + b).2.1⟩ : HQ5) = ⟨a.1, a.2.1⟩ + ⟨b.1, b.2.1⟩ := rfl
    rw [this, map_add, Matrix.add_apply]
  map_mul' a b := by
    have : (⟨(a * b).1, (a * b).2.1⟩ : HQ5) = ⟨a.1, a.2.1⟩ * ⟨b.1, b.2.1⟩ := rfl
    rw [this, map_mul, Matrix.mul_apply, Fin.sum_univ_two, a.2.2, zero_mul, zero_add]

private def I0 : Ideal R0 := RingHom.ker psi2

private lemma I0_ne_top : I0 ≠ ⊤ := by
  intro h
  have h1 : (1 : R0) ∈ I0 := by rw [h]; trivial
  have h2 : psi2 1 = 0 := h1
  rw [map_one] at h2
  exact one_ne_zero h2

private lemma I0_mul_right {a : R0} (ha : a ∈ I0) (r : R0) : a * r ∈ I0 := by
  change psi2 (a * r) = 0
  rw [map_mul, (ha : psi2 a = 0), zero_mul]

private def e11Q : Quaternion ℚ := ⟨1 / 2, 2 / 3, 0, 0⟩
private def e12Q : Quaternion ℚ := ⟨0, 0, 5 / 6, 0⟩
private def e21Q : Quaternion ℚ := ⟨0, 0, -(5 / 6), 0⟩

private lemma not_five_dvd_two : ¬ (5 : ℕ) ∣ (1 / 2 : ℚ).den := by
  have : (1 / 2 : ℚ).den = 2 := by norm_num
  rw [this]; decide

private lemma not_five_dvd_three : ¬ (5 : ℕ) ∣ (2 / 3 : ℚ).den := by
  have : (2 / 3 : ℚ).den = 3 := by norm_num
  rw [this]; decide

private lemma not_five_dvd_six : ¬ (5 : ℕ) ∣ (5 / 6 : ℚ).den := by
  have : (5 / 6 : ℚ).den = 6 := by norm_num
  rw [this]; decide

private lemma not_five_dvd_neg_six : ¬ (5 : ℕ) ∣ (-(5 / 6) : ℚ).den := by
  have : (-(5 / 6) : ℚ).den = 6 := by norm_num
  rw [this]; decide

private lemma mod5_one_half : mod5 ⟨1 / 2, not_five_dvd_two⟩ = 3 := by
  have h := congrArg mod5 (Subtype.ext (show ((⟨1 / 2, not_five_dvd_two⟩ : Z5) * 2).1 = (1 : Z5).1 from by
    change (1 / 2 : ℚ) * 2 = 1; norm_num))
  simp only [map_mul, map_ofNat, map_one] at h
  have h23 : (2 : ZMod 5) * 3 = 1 := by decide
  calc mod5 ⟨1 / 2, not_five_dvd_two⟩
      = mod5 ⟨1 / 2, not_five_dvd_two⟩ * ((2 : ZMod 5) * 3) := by rw [h23, mul_one]
    _ = (mod5 ⟨1 / 2, not_five_dvd_two⟩ * 2) * 3 := by ring
    _ = 3 := by rw [h, one_mul]

private lemma mod5_two_thirds : mod5 ⟨2 / 3, not_five_dvd_three⟩ = 4 := by
  have h := congrArg mod5 (Subtype.ext (show ((⟨2 / 3, not_five_dvd_three⟩ : Z5) * 3).1 = (2 : Z5).1 from by
    change (2 / 3 : ℚ) * 3 = 2; norm_num))
  simp only [map_mul, map_ofNat] at h
  have h32 : (3 : ZMod 5) * 2 = 1 := by decide
  have h4 : (2 : ZMod 5) * 2 = 4 := by decide
  calc mod5 ⟨2 / 3, not_five_dvd_three⟩
      = mod5 ⟨2 / 3, not_five_dvd_three⟩ * ((3 : ZMod 5) * 2) := by rw [h32, mul_one]
    _ = (mod5 ⟨2 / 3, not_five_dvd_three⟩ * 3) * 2 := by ring
    _ = 4 := by rw [h, h4]

private lemma mod5_five_sixths : mod5 ⟨5 / 6, not_five_dvd_six⟩ = 0 := by
  have h := congrArg mod5 (Subtype.ext (show ((⟨5 / 6, not_five_dvd_six⟩ : Z5) * 6).1 = (5 : Z5).1 from by
    change (5 / 6 : ℚ) * 6 = 5; norm_num))
  simp only [map_mul, map_ofNat] at h
  have h6 : (6 : ZMod 5) = 1 := by decide
  have h5 : (5 : ZMod 5) = 0 := by decide
  rw [h6, h5, mul_one] at h
  exact h

private lemma mod5_neg_five_sixths : mod5 ⟨-(5 / 6), not_five_dvd_neg_six⟩ = 0 := by
  have h := congrArg mod5 (Subtype.ext (show ((⟨-(5 / 6), not_five_dvd_neg_six⟩ : Z5) * 6).1 = (-5 : Z5).1 from by
    change -(5 / 6 : ℚ) * 6 = -5; norm_num))
  simp only [map_mul, map_neg, map_ofNat] at h
  have h6 : (6 : ZMod 5) = 1 := by decide
  have h5 : (-5 : ZMod 5) = 0 := by decide
  rw [h6, h5, mul_one] at h
  exact h

private lemma e11_mem_R0 : e11Q ∈ R0 := by
  refine ⟨⟨not_five_dvd_two, not_five_dvd_three, Z5.zero_mem, Z5.zero_mem⟩, ?_⟩
  change -mod5 ⟨0, Z5.zero_mem⟩ + 2 * mod5 ⟨0, Z5.zero_mem⟩ = 0
  rw [show (⟨0, Z5.zero_mem⟩ : Z5) = 0 from rfl, map_zero mod5]
  simp

private lemma e12_mem_R0 : e12Q ∈ R0 := by
  refine ⟨⟨Z5.zero_mem, Z5.zero_mem, not_five_dvd_six, Z5.zero_mem⟩, ?_⟩
  have hz : mod5 0 = 0 := map_zero mod5
  change -mod5 ⟨5 / 6, not_five_dvd_six⟩ + 2 * mod5 0 = 0
  rw [mod5_five_sixths, hz]
  simp

private lemma e21_mem_R0 : e21Q ∈ R0 := by
  refine ⟨⟨Z5.zero_mem, Z5.zero_mem, not_five_dvd_neg_six, Z5.zero_mem⟩, ?_⟩
  have hz : mod5 0 = 0 := map_zero mod5
  change -mod5 ⟨-(5 / 6), not_five_dvd_neg_six⟩ + 2 * mod5 0 = 0
  rw [mod5_neg_five_sixths, hz]
  simp

private def e11 : R0 := ⟨e11Q, e11_mem_R0⟩
private def e12 : R0 := ⟨e12Q, e12_mem_R0⟩
private def e21 : R0 := ⟨e21Q, e21_mem_R0⟩

private lemma e11_mem_I0 : e11 ∈ I0 := by
  change psi2 e11 = 0
  change mod5 ⟨1 / 2, not_five_dvd_two⟩ - 2 * mod5 ⟨2 / 3, not_five_dvd_three⟩ = 0
  rw [mod5_one_half, mod5_two_thirds]
  decide

private lemma e12_mem_I0 : e12 ∈ I0 := by
  change psi2 e12 = 0
  have hz : mod5 0 = 0 := map_zero mod5
  change mod5 0 - 2 * mod5 0 = 0
  rw [hz]
  simp

private lemma e21_mem_I0 : e21 ∈ I0 := by
  change psi2 e21 = 0
  have hz : mod5 0 = 0 := map_zero mod5
  change mod5 0 - 2 * mod5 0 = 0
  rw [hz]
  simp

private def eMat : Matrix (Fin 2) (Fin 2) R0 := mat2 e11 e12 e21 e11

private lemma eMat_mem_I0 (i j : Fin 2) : eMat i j ∈ I0 := by
  fin_cases i <;> fin_cases j
  · exact e11_mem_I0
  · exact e12_mem_I0
  · exact e21_mem_I0
  · exact e11_mem_I0

private lemma eMat_mul_self : eMat * eMat = eMat := by
  have coe_add : ∀ a b : R0, (a + b).1 = a.1 + b.1 := fun _ _ => rfl
  have coe_mul : ∀ a b : R0, (a * b).1 = a.1 * b.1 := fun _ _ => rfl
  refine Matrix.ext fun i j => Subtype.ext ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, eMat, mat2, Matrix.of_apply,
      coe_add, coe_mul, e11, e12, e21] <;>
    ext <;> simp <;> simp [e11Q, e12Q, e21Q] <;> norm_num

private lemma e11_ne_zero : e11 ≠ 0 := by
  intro h
  have hre := congrArg (fun z : R0 => z.1.re) h
  have hz : (0 : R0).1.re = 0 := rfl
  rw [hz] at hre
  norm_num [e11, e11Q] at hre

private def projP0 : (Fin 2 → R0) →ₗ[R0ᵐᵒᵖ] (Fin 2 → R0) where
  toFun v i := ∑ j : Fin 2, eMat i j * v j
  map_add' u v := funext fun i => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r v := funext fun i => by
    simp only [RingHom.id_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      Finset.sum_mul, mul_assoc]

private lemma projP0_comp_self : projP0 ∘ₗ projP0 = projP0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  have he0 : eMat i 0 * eMat 0 0 + eMat i 1 * eMat 1 0 = eMat i 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun eMat_mul_self i) 0
  have he1 : eMat i 0 * eMat 0 1 + eMat i 1 * eMat 1 1 = eMat i 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun eMat_mul_self i) 1
  calc projP0 (projP0 v) i
      = (eMat i 0 * eMat 0 0 + eMat i 1 * eMat 1 0) * v 0 +
          (eMat i 0 * eMat 0 1 + eMat i 1 * eMat 1 1) * v 1 := by
          simp only [projP0, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
            mul_add, add_mul, mul_assoc]
          abel
    _ = projP0 v i := by
          rw [he0, he1]
          simp only [projP0, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two]

private def N0 : Type := LinearMap.range projP0

private instance : AddCommGroup N0 :=
  inferInstanceAs (AddCommGroup (LinearMap.range projP0))

private instance : Module R0ᵐᵒᵖ N0 :=
  inferInstanceAs (Module R0ᵐᵒᵖ (LinearMap.range projP0))

private instance uliftN0Module :
    Module (ULift.{u_1} R0)ᵐᵒᵖ (ULift.{u_2} N0) where
  smul r x := ULift.up (MulOpposite.op r.unop.down • x.down)
  one_smul x := ULift.down_injective (one_smul _ x.down)
  mul_smul r s x := ULift.down_injective
    (mul_smul (MulOpposite.op r.unop.down) (MulOpposite.op s.unop.down) x.down)
  smul_zero r := ULift.down_injective (smul_zero _)
  smul_add r x y := ULift.down_injective (smul_add _ x.down y.down)
  add_smul r s x := ULift.down_injective
    (add_smul (MulOpposite.op r.unop.down) (MulOpposite.op s.unop.down) x.down)
  zero_smul x := ULift.down_injective (zero_smul _ x.down)

private def n0Mk (v : Fin 2 → R0) : N0 := ⟨projP0 v, ⟨v, rfl⟩⟩

private def n0Val (x : N0) : Fin 2 → R0 := Subtype.val x

private lemma n0_ext {x y : N0} (h : n0Val x = n0Val y) : x = y := Subtype.ext h

private lemma n0Val_add (x y : N0) : n0Val (x + y) = n0Val x + n0Val y := rfl

private lemma n0Val_smul (r : R0ᵐᵒᵖ) (x : N0) : n0Val (r • x) = r • n0Val x := rfl

private lemma n0Val_mk (v : Fin 2 → R0) : n0Val (n0Mk v) = projP0 v := rfl

private lemma n0_eq_mk (x : N0) : ∃ v : Fin 2 → R0, x = n0Mk v := by
  rcases x with ⟨w, v, hv⟩
  exact ⟨v, Subtype.ext hv.symm⟩

end OMA.P_mo_405008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405008.main) := by
  intro hmain
  let eRing : ULift.{u_1} OMA.P_mo_405008.R0 →+* OMA.P_mo_405008.R0 :=
    { toFun := ULift.down
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  haveI : IsDomain (ULift.{u_1} OMA.P_mo_405008.R0) :=
    Function.Injective.isDomain eRing ULift.down_injective
  haveI : Nontrivial (ULift.{u_2} OMA.P_mo_405008.N0) := by
    refine ⟨⟨ULift.up (OMA.P_mo_405008.n0Mk (Pi.single 0 1)), 0, ?_⟩⟩
    intro h0
    have h1 := congrArg (fun z : ULift.{u_2} OMA.P_mo_405008.N0 =>
      OMA.P_mo_405008.n0Val z.down 0) h0
    simp only [OMA.P_mo_405008.n0Val_mk, OMA.P_mo_405008.projP0, LinearMap.coe_mk,
      AddHom.coe_mk, Fin.sum_univ_two, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero] at h1
    have hz : OMA.P_mo_405008.n0Val
        (ULift.down (0 : ULift.{u_2} OMA.P_mo_405008.N0)) 0 = 0 := rfl
    rw [hz] at h1
    exact OMA.P_mo_405008.e11_ne_zero
      (by simpa [OMA.P_mo_405008.eMat, OMA.P_mo_405008.mat2] using h1)
  let iMap : ULift.{u_2} OMA.P_mo_405008.N0 →ₗ[(ULift.{u_1} OMA.P_mo_405008.R0)ᵐᵒᵖ]
      (Fin 2 → (ULift.{u_1} OMA.P_mo_405008.R0)ᵐᵒᵖ) :=
    { toFun := fun x i => MulOpposite.op (ULift.up (OMA.P_mo_405008.n0Val x.down i))
      map_add' := fun x y => funext fun i => rfl
      map_smul' := fun r x => funext fun i => by
        change MulOpposite.op (ULift.up (OMA.P_mo_405008.n0Val x.down i * r.unop.down)) =
          r • MulOpposite.op (ULift.up (OMA.P_mo_405008.n0Val x.down i))
        simp [smul_eq_mul]
        rfl }
  let sMap : (Fin 2 → (ULift.{u_1} OMA.P_mo_405008.R0)ᵐᵒᵖ) →ₗ[(ULift.{u_1} OMA.P_mo_405008.R0)ᵐᵒᵖ]
      ULift.{u_2} OMA.P_mo_405008.N0 :=
    { toFun := fun v => ULift.up (OMA.P_mo_405008.n0Mk (fun i => (v i).unop.down))
      map_add' := fun u v => by
        apply ULift.down_injective
        apply OMA.P_mo_405008.n0_ext
        rw [OMA.P_mo_405008.n0Val_mk, ULift.add_down, OMA.P_mo_405008.n0Val_add,
          OMA.P_mo_405008.n0Val_mk, OMA.P_mo_405008.n0Val_mk]
        exact OMA.P_mo_405008.projP0.map_add _ _
      map_smul' := fun r v => by
        apply ULift.down_injective
        apply OMA.P_mo_405008.n0_ext
        rw [OMA.P_mo_405008.n0Val_mk]
        change OMA.P_mo_405008.projP0 (MulOpposite.op r.unop.down • fun i => (v i).unop.down) =
          OMA.P_mo_405008.n0Val (MulOpposite.op r.unop.down • OMA.P_mo_405008.n0Mk fun i => (v i).unop.down)
        rw [OMA.P_mo_405008.n0Val_smul, OMA.P_mo_405008.n0Val_mk]
        exact OMA.P_mo_405008.projP0.map_smul _ _ }
  have hsplit : sMap ∘ₗ iMap = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    apply ULift.down_injective
    apply OMA.P_mo_405008.n0_ext
    obtain ⟨v, hv⟩ := OMA.P_mo_405008.n0_eq_mk x.down
    change OMA.P_mo_405008.projP0 (OMA.P_mo_405008.n0Val x.down) = OMA.P_mo_405008.n0Val x.down
    rw [hv, OMA.P_mo_405008.n0Val_mk]
    exact LinearMap.congr_fun OMA.P_mo_405008.projP0_comp_self v
  haveI : Module.Projective (ULift.{u_1} OMA.P_mo_405008.R0)ᵐᵒᵖ (ULift.{u_2} OMA.P_mo_405008.N0) :=
    Module.Projective.of_split iMap sMap hsplit
  let I : Ideal (ULift.{u_1} OMA.P_mo_405008.R0) := OMA.P_mo_405008.I0.comap eRing
  have hI_ne_top : I ≠ ⊤ := by
    intro h
    have h1 : (1 : ULift.{u_1} OMA.P_mo_405008.R0) ∈ I := by rw [h]; trivial
    apply OMA.P_mo_405008.I0_ne_top
    rw [Ideal.eq_top_iff_one]
    exact h1
  have hright : OMA.S_mo_405008.rightProducts (N := ULift.{u_2} OMA.P_mo_405008.N0) I = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro x
    obtain ⟨v, hv⟩ := OMA.P_mo_405008.n0_eq_mk x.down
    let c : Fin 2 → ULift.{u_2} OMA.P_mo_405008.N0 :=
      fun k => ULift.up (OMA.P_mo_405008.n0Mk (Pi.single k 1))
    let r : Fin 2 → ULift.{u_1} OMA.P_mo_405008.R0 :=
      fun k => ULift.up (∑ j : Fin 2, OMA.P_mo_405008.eMat k j * v j)
    have hr_mem : ∀ k : Fin 2, r k ∈ I := by
      intro k
      change (∑ j : Fin 2, OMA.P_mo_405008.eMat k j * v j) ∈ OMA.P_mo_405008.I0
      refine Submodule.sum_mem _ fun j _ => ?_
      exact OMA.P_mo_405008.I0_mul_right (OMA.P_mo_405008.eMat_mem_I0 k j) (v j)
    let term : Fin 2 → ULift.{u_2} OMA.P_mo_405008.N0 :=
      fun k => MulOpposite.op (r k) • c k
    have hx_eq : x = ∑ k : Fin 2, term k := by
      apply ULift.down_injective
      apply OMA.P_mo_405008.n0_ext
      refine funext fun i => ?_
      rw [hv, OMA.P_mo_405008.n0Val_mk]
      have hsum : OMA.P_mo_405008.n0Val (∑ k : Fin 2, term k).down i =
          ∑ k : Fin 2, OMA.P_mo_405008.n0Val (c k).down i * (r k).down := by
        simp only [term, Fin.sum_univ_two, ULift.add_down, OMA.P_mo_405008.n0Val_add,
          Pi.add_apply]
        rfl
      rw [hsum]
      simp only [OMA.P_mo_405008.projP0, LinearMap.coe_mk, AddHom.coe_mk, c, r,
        OMA.P_mo_405008.n0Val_mk, Fin.sum_univ_two, Pi.single_apply, mul_ite, mul_one, mul_zero]
      have hcomp := congrFun (LinearMap.congr_fun OMA.P_mo_405008.projP0_comp_self v) i
      simpa [OMA.P_mo_405008.projP0, Fin.sum_univ_two, mul_add, mul_assoc] using hcomp.symm
    rw [hx_eq]
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    exact AddSubgroup.subset_closure ⟨c k, r k, hr_mem k, rfl⟩
  exact hmain (ULift.{u_1} OMA.P_mo_405008.R0) (ULift.{u_2} OMA.P_mo_405008.N0) I hI_ne_top hright

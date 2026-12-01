import OMAStatements.S_mo_460002
import Mathlib
open OMA.S_mo_460002 Polynomial
private lemma reducePow {R : Type*} [Monoid R] (x : R) (n k : ℕ) (h : x ^ n = 1) : x ^ k = x ^ (k % n) := by
  conv_lhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, h, one_pow, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_460002.main := by
  intro p n hp hn
  constructor
  · let F : Fin (n+1) → Fin n := fun i => ⟨p ^ i.val % n, Nat.mod_lt _ hn⟩
    have h : ¬ Function.Injective F := by
      intro hi
      have := Fintype.card_le_of_injective F hi
      simp at this
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp h
    have he := congrArg Fin.val hij
    change p ^ i.val % n = p ^ j.val % n at he
    have hd : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hd with hh | hh
    · exact ⟨_,_,hh,by omega,he⟩
    · exact ⟨_,_,hh,by omega,he.symm⟩
  · intro s t hst hmod f
    let q : (ZMod p)[X] := X ^ n - 1
    let r := AdjoinRoot.root q
    have hr : r ^ n = 1 := by
      apply sub_eq_zero.mp
      have h := AdjoinRoot.mk_self (f := q)
      change AdjoinRoot.mk q (X ^ n - 1) = 0 at h
      simpa only [map_sub,map_one,map_pow,AdjoinRoot.mk_X] using h
    have hroot : r ^ p ^ s = r ^ p ^ t := by
      rw [reducePow r n (p^s) hr, reducePow r n (p^t) hr,hmod]
    have hconst (c : ZMod p) (k : ℕ) : c ^ p ^ k = c := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul,ih,ZMod.pow_card]
    have hall (g : (ZMod p)[X]) : AdjoinRoot.mk q g ^ p ^ s = AdjoinRoot.mk q g ^ p ^ t := by
      induction g using Polynomial.induction_on' with
      | add a b ha hb =>
        rw [← map_pow, ← map_pow, add_pow_char_pow a b p s, add_pow_char_pow a b p t]
        simp only [map_add,map_pow,ha,hb]
      | monomial k c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul,map_pow]
        change (AdjoinRoot.mk q (C c) * r ^ k) ^ p ^ s = (AdjoinRoot.mk q (C c) * r ^ k) ^ p ^ t
        simp only [mul_pow, ← map_pow, ← C_pow, hconst]
        rw [← pow_mul, Nat.mul_comm k, pow_mul,hroot, ← pow_mul, Nat.mul_comm (p^t),pow_mul]
    let a := symbol p n f
    have hh : a ^ p ^ s = a ^ p ^ t := hall f
    have hlt : p ^ s < p ^ t := Nat.pow_lt_pow_right hp.out.two_le hst
    change IsUnit a ↔ a * a ^ (p ^ t - p ^ s - 1) = 1
    constructor
    · intro hu
      apply (hu.pow (p^s)).mul_left_cancel
      rw [mul_one, ← pow_succ', ← pow_add]
      have he : p^s + (p^t - p^s - 1 + 1) = p^t := by omega
      rw [he,hh]
    · exact fun h => IsUnit.of_mul_eq_one _ h

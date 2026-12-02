import OMAStatements.S_mo_118478
import Mathlib

theorem OMA.X_mo_118478.mulVec_eq {n : ℕ} (d v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ((Matrix.diagonal d * OMA.S_mo_118478.cyc n).mulVec v) i = d i * v (i - 1) := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  congr 1
  simp only [Matrix.mulVec, dotProduct, OMA.S_mo_118478.cyc, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (i - 1)]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h
    apply hj
    rw [h]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

open Fin.NatCast in
theorem OMA.X_mo_118478.spec_eq {n : ℕ} (d : Fin (n + 1) → ℂ) (hd : ∀ i, d i ≠ 0) :
    OMA.S_mo_118478.spec (Matrix.diagonal d * OMA.S_mo_118478.cyc n) =
      {μ | μ ^ (n + 1) = ∏ i, d i} := by
  ext μ
  simp only [OMA.S_mo_118478.spec, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hv0, hv⟩
    have heq : ∀ i, d i * v (i - 1) = μ * v i := by
      intro i
      have := congrFun hv i
      rwa [OMA.X_mo_118478.mulVec_eq, Pi.smul_apply, smul_eq_mul] at this
    have hall : ∀ i, v i ≠ 0 := by
      intro j hj
      have hk : ∀ k : ℕ, v (j - (k : Fin (n + 1))) = 0 := by
        intro k
        induction k with
        | zero => simpa using hj
        | succ k ih =>
          have h1 := heq (j - (k : Fin (n + 1)))
          rw [ih, mul_zero] at h1
          have h2 := (mul_eq_zero.1 h1).resolve_left (hd _)
          rw [show j - ((k + 1 : ℕ) : Fin (n + 1)) = j - (k : Fin (n + 1)) - 1 by
            rw [Nat.cast_succ, sub_add_eq_sub_sub]]
          exact h2
      apply hv0
      funext i
      have := hk (j - i).val
      rwa [Fin.cast_val_eq_self, sub_sub_cancel] at this
    have hprod : (∏ i, d i) * ∏ i, v (i - 1) = μ ^ (n + 1) * ∏ i, v i := by
      rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun i _ => heq i),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hshift : ∏ i, v (i - 1) = ∏ i, v i :=
      Equiv.prod_comp (Equiv.subRight (1 : Fin (n + 1))) v
    rw [hshift] at hprod
    have hne : ∏ i, v i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => hall i)
    exact (mul_right_cancel₀ hne hprod).symm
  · intro hμ
    have hP : ∏ i, d i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => hd i)
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hμ
      exact hP hμ.symm
    let u : ℕ → ℂ := fun k => (∏ j ∈ Finset.range k, d ((j + 1 : ℕ) : Fin (n + 1))) / μ ^ k
    have hu0 : u 0 = 1 := by simp [u]
    have husucc : ∀ k, μ * u (k + 1) = d ((k + 1 : ℕ) : Fin (n + 1)) * u k := by
      intro k
      simp only [u, Finset.prod_range_succ]
      field_simp
      ring
    refine ⟨fun i => u i.val, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp only [Fin.val_zero, Pi.zero_apply] at this
      rw [hu0] at this
      exact one_ne_zero this
    · funext i
      rw [OMA.X_mo_118478.mulVec_eq, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = 0
      · subst hi
        have hval : ((0 : Fin (n + 1)) - 1).val = n := by
          rw [Fin.coe_sub_one]
          simp
        rw [hval, Fin.val_zero, hu0, mul_one]
        have hsplit : ∏ i, d i = d 0 * ∏ j ∈ Finset.range n, d ((j + 1 : ℕ) : Fin (n + 1)) := by
          rw [Fin.prod_univ_succ, ← Fin.prod_univ_eq_prod_range (fun j => d ((j + 1 : ℕ) : Fin (n + 1))) n]
          congr 1
          refine Finset.prod_congr rfl (fun j _ => ?_)
          congr 1
          ext
          simp [Fin.val_succ, Nat.mod_eq_of_lt (show (j : ℕ) + 1 < n + 1 by omega)]
        simp only [u]
        rw [← mul_div_assoc, ← hsplit, ← hμ, pow_succ]
        field_simp
      · have hval : (i - 1).val = i.val - 1 := by
          rw [Fin.coe_sub_one, if_neg hi]
        obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by
          have : i.val ≠ 0 := fun h => hi (Fin.ext h)
          omega⟩
        rw [hval, hk, Nat.add_sub_cancel, husucc]
        congr 2
        ext
        rw [← hk]
        simp

open OMA.S_mo_118478 in
theorem OMA.solution : type_of% @OMA.S_mo_118478.main := by
  intro n
  have hR : ∀ (a w : ℂ), a ≠ 0 → IsPrimitiveRoot w (n + 1) →
      {μ : ℂ | μ ^ (n + 1) = a ^ (n + 1)} = {z | ∃ k ∈ Finset.Icc 1 (n + 1), z = w ^ k * a} := by
    intro a w ha hw
    ext z
    simp only [Set.mem_setOf_eq, Finset.mem_Icc]
    constructor
    · intro hz
      have h1 : (z / a) ^ (n + 1) = 1 := by rw [div_pow, hz, div_self (pow_ne_zero _ ha)]
      obtain ⟨i, hi, hwi⟩ := hw.eq_pow_of_pow_eq_one h1
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · refine ⟨n + 1, ⟨by omega, le_rfl⟩, ?_⟩
        rw [hw.pow_eq_one, one_mul]
        rw [pow_zero, eq_div_iff ha, one_mul] at hwi
        exact hwi.symm
      · refine ⟨i, ⟨hipos, hi.le⟩, ?_⟩
        rw [hwi, div_mul_cancel₀ _ ha]
    · rintro ⟨k, _, rfl⟩
      rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, hw.pow_eq_one, one_pow, one_mul]
  ext s
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hd0 : ∀ i, d i ≠ 0 := fun i h => by
      have := hd i
      rw [h, norm_zero] at this
      exact zero_ne_one this
    rw [OMA.X_mo_118478.spec_eq d hd0]
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, d i) (Nat.succ_pos n)
    have hnorm : ‖a‖ = 1 := by
      have h1 : ‖a‖ ^ (n + 1) = 1 := by
        rw [← norm_pow, ha, norm_prod]
        exact Finset.prod_eq_one (fun i _ => hd i)
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hnorm
    have hw := Complex.isPrimitiveRoot_exp (n + 1) (by omega)
    refine ⟨a, _, hnorm, hw, ?_⟩
    rw [← ha, hR a _ ha0 hw]
  · rintro ⟨a, w, ha, hw, rfl⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at ha
    refine ⟨fun i => if i = 0 then a ^ (n + 1) else 1, ?_, ?_⟩
    · intro i
      show ‖(if i = 0 then a ^ (n + 1) else 1)‖ = 1
      split_ifs
      · rw [norm_pow, ha, one_pow]
      · exact norm_one
    · rw [OMA.X_mo_118478.spec_eq _ (by
        intro i
        show (if i = 0 then a ^ (n + 1) else 1) ≠ 0
        split_ifs
        · exact pow_ne_zero _ ha0
        · exact one_ne_zero), ← hR a w ha0 hw]
      congr
      ext μ
      simp [Finset.prod_ite_eq']

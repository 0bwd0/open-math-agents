import OMAStatements.S_mo_447278
import Mathlib
open OMA.S_mo_447278 Finset

private theorem wd (n : ℕ) (j : Fin (n+1)) : width n j ∣ period n :=
  Finset.dvd_lcm (mem_univ j)
private theorem wp (n : ℕ) (j : Fin (n+1)) : 0 < width n j :=
  Nat.choose_pos (by have := j.isLt; omega)
private theorem pp (n : ℕ) : 0 < period n := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨j, _, hj⟩ := Finset.lcm_eq_zero_iff.mp h
  exact (wp n j).ne' hj

private theorem wheels_inj {n a b : ℕ} (ha : a < period n) (hb : b < period n)
    (h : wheels n a = wheels n b) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha h.symm (by omega)).symm
  have hd : period n ∣ b-a := by
    apply Finset.lcm_dvd
    intro j _
    have hj : a % width n j = b % width n j := congrFun h j
    exact (Nat.modEq_iff_dvd' hab).mp hj
  have he : b-a = 0 := by
    by_contra hn
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    omega
  omega

private def configuration {n : ℕ} (k : Fin (n+1)) (i : Fin (period n / width n k)) : Aligned n k :=
  ⟨wheels n (i.val * width n k), ⟨_,rfl⟩, by simp [wheels]⟩

theorem OMA.solution : type_of% @OMA.S_mo_447278.main := by
  intro n k
  classical
  have bound (i : Fin (period n / width n k)) : i.val * width n k < period n := by
    have := Nat.mul_lt_mul_of_pos_right i.isLt (wp n k)
    rwa [Nat.div_mul_cancel (wd n k)] at this
  have bij : Function.Bijective (configuration k) := by
    constructor
    · intro i j hij
      have eqn := wheels_inj (bound i) (bound j) (congrArg Subtype.val hij)
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_right (wp n k) eqn
    · rintro ⟨s, ⟨t,rfl⟩, hal⟩
      let r := t % period n
      have hr : r < period n := Nat.mod_lt _ (pp n)
      have hw : wheels n r = wheels n t := by
        funext j
        exact Nat.mod_mod_of_dvd _ (wd n j)
      have hd : width n k ∣ r := Nat.dvd_of_mod_eq_zero ((congrFun hw k).trans hal)
      refine ⟨⟨r / width n k, ?_⟩, ?_⟩
      · by_contra! hn
        have hm := Nat.mul_le_mul_right (width n k) hn
        rw [Nat.div_mul_cancel (wd n k), Nat.div_mul_cancel hd] at hm
        omega
      · apply Subtype.ext
        change wheels n (r / width n k * width n k) = wheels n t
        rwa [Nat.div_mul_cancel hd]
  have hc := Nat.card_congr (Equiv.ofBijective _ bij)
  rw [Nat.card_fin] at hc
  rw [Nat.card_prod, ← hc]
  rfl

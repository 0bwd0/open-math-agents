import OMAStatements.S_mo_413704
import Mathlib

open OMA.S_mo_413704

theorem OMA.solution : type_of% @OMA.S_mo_413704.main := by
  intro N inst
  let v (k x : ZMod N) : ℂ := ZMod.stdAddChar (k*x)
  have ortho (k l : ZMod N) : (∑ x, v k x * star (v l x)) = if k = l then (N : ℂ) else 0 := by
    calc
      _ = ∑ x, ZMod.stdAddChar (x*(k-l)) := by
        apply Finset.sum_congr rfl
        intro x hx
        change ZMod.stdAddChar (k*x) * (starRingEnd ℂ) (ZMod.stdAddChar (l*x)) = _
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      _ = _ := by
        rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
        by_cases e : k = l <;> simp [sub_eq_zero, e]
  have li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c h k
    have H : (∑ l, c l * (∑ x, v l x * star (v k x))) = 0 := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      have he (x : ZMod N) := congrFun h x
      simp_all [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [ortho] at H
    simpa [mul_ite, NeZero.ne N] using H
  let b := basisOfLinearIndependentOfCardEqFinrank li (by rw [Module.finrank_fintype_fun_eq_card])
  have hb (k : ZMod N) : b k = v k := by simp [b, basisOfLinearIndependentOfCardEqFinrank, Module.Basis.coe_mk]
  refine ⟨b, ?_, ?_⟩
  · intro k x
    simp [hb, forward, v, mul_add, AddChar.map_add_eq_mul]
    ring
  · intro k l
    rw [hb, hb, gridPair, ortho]
    split <;> simp [v, add_div, NeZero.ne N]

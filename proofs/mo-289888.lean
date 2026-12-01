import OMAStatements.S_mo_289888
import Mathlib

open OMA.S_mo_289888

private def pot (x : ℝ × ℝ) := x.1^3 + x.2^2
private noncomputable def cubLin (x : ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ :=
  (3*x.1^2) • LinearMap.fst ℝ ℝ ℝ + (2*x.2) • LinearMap.snd ℝ ℝ ℝ

private theorem formula (x y : ℝ × ℝ) : divergence pot cubLin x y =
    (x.1-y.1)^2*(x.1+2*y.1)+(x.2-y.2)^2 := by
  simp [divergence, pot, cubLin, smul_eq_mul]; ring

theorem OMA.solution : type_of% @OMA.S_mo_289888.main := by
  constructor
  · intro V _ _ S F L h
    dsimp only
    refine ⟨fun x _ => by simp [divergence], ?_, ?_⟩
    · intro x hx y hy hxy
      have hh := h x hx y hy hxy
      unfold divergence
      linarith
    · intro x _ y _ z _
      have e : x-z = (x-y)+(y-z) := by abel
      simp only [divergence, e, map_add, LinearMap.sub_apply]
      constructor <;> intro hh <;> linarith
  · refine ⟨{x | 0 < x.1}, pot, cubLin, ?_, ?_⟩
    · intro x hx y hy hxy
      change 0 < x.1 at hx
      change 0 < y.1 at hy
      suffices hh : 0 < divergence pot cubLin x y by
        unfold divergence at hh
        linarith
      rw [formula]
      by_cases h : x.1 = y.1
      · have hn : x.2 ≠ y.2 := fun he => hxy (Prod.ext h he)
        rw [h, sub_self]; simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      · have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (show 0 < x.1+2*y.1 by linarith)
        linarith [sq_nonneg (x.2-y.2)]
    · dsimp only
      refine ⟨⟨(1,0), by norm_num [Set.mem_setOf_eq], (2,0), by norm_num [Set.mem_setOf_eq], by norm_num [formula]⟩, ?_, ?_⟩
      · refine ⟨(1,0), by norm_num [Set.mem_setOf_eq], (2,0), by norm_num [Set.mem_setOf_eq], (3,0), by norm_num [Set.mem_setOf_eq], ?_⟩
        norm_num [formula]
        have ha : Real.sqrt 5 < 2.3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
        have hb : Real.sqrt 8 < 2.9 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
        have hc : 5.2 < Real.sqrt 28 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
        linarith
      · refine ⟨(1,1), by norm_num [Set.mem_setOf_eq], (1,0), by norm_num [Set.mem_setOf_eq], (2,0), by norm_num [Set.mem_setOf_eq], ?_⟩
        norm_num [formula]

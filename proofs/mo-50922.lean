import OMAStatements.S_mo_50922
import Mathlib

open OMA.S_mo_50922

theorem OMA.solution : type_of% @OMA.S_mo_50922.main := by
  intro x y b
  constructor
  · intro h
    by_cases hu : b^2 = 1
    · left
      refine ⟨hu, ?_⟩
      rw [hu] at h
      have hf : (x^2-1)*(y^2-1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hf with h1 | h1
      · left; linarith
      · right; linarith
    · right
      have hb : b ≠ 0 := by
        rintro rfl
        nlinarith [sq_nonneg (x*y)]
      have hs : x^2+y^2 ≠ 0 := by
        intro hz
        rw [hz] at h
        nlinarith [sq_nonneg (x*y)]
      let c := 1-2/(b^2*(x^2+y^2))
      let d := (x^2-y^2)/(x^2+y^2)
      have hc : c ≠ 1 := by
        dsimp [c]; field_simp [hb, hs]; ring_nf; norm_num
      have he : d^2-b^4*c^2 = 1-b^4 := by
        dsimp [c,d]; field_simp [hb, hs]; linear_combination -4*h
      let t := d-b^2*c
      have hp : (d+b^2*c)*t = 1-b^4 := by dsimp [t]; nlinarith only [he]
      have ht : t ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hp
        apply hu
        have hh : (b^2-1)*(b^2+1)=0 := by nlinarith
        rcases mul_eq_zero.mp hh with hh | hh <;> nlinarith [sq_nonneg b]
      have hq : (1-b^4)/t = d+b^2*c := (div_eq_iff ht).2 hp.symm
      have hC : C b t = c := by unfold C; rw [hq]; dsimp only [t]; field_simp [hb]; ring
      have hD : D b t = d := by unfold D; rw [hq]; dsimp only [t]; ring
      refine ⟨hb, hu, t, ht, hC ▸ hc, ?_, ?_, ?_⟩
      · rwa [hD,hC]
      · rw [hC,hD,eq_div_iff (mul_ne_zero (pow_ne_zero _ hb) (sub_ne_zero.mpr (Ne.symm hc)))]
        dsimp [c,d]; field_simp [hb, hs]; ring
      · rw [hC,hD,eq_div_iff (mul_ne_zero (pow_ne_zero _ hb) (sub_ne_zero.mpr (Ne.symm hc)))]
        dsimp [c,d]; field_simp [hb, hs]; ring
  · rintro (⟨hu,hx|hy⟩ | ⟨hb,hu,t,ht,hc,he,hx,hy⟩)
    · rw [hu,hx]; ring
    · rw [hu,hy]; ring
    · rw [hx,hy]; field_simp [hb, sub_ne_zero.mpr (Ne.symm hc)]; linear_combination -he

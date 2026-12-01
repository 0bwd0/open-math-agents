import OMAStatements.S_mo_29958
import Mathlib

open OMA.S_mo_29958

theorem OMA.solution : type_of% @OMA.S_mo_29958.main := by
  intro n hn A u c hc L
  have eqLift (x : Nodes n × ℝ) (h : u x.1 + c * x.2 = 0) : liftTrace u c x.1 = x := by
    apply Prod.ext
    · rfl
    · change -c⁻¹ * u x.1 = x.2
      field_simp
      linarith
  have jump (y : Nodes n) : u (liftTrace u c y).1 + c * (liftTrace u c y).2 = 0 := by
    change u y + c * (-c⁻¹ * u y) = 0
    field_simp
    ring
  have nz (x : Nodes n × ℝ) (hx : x ≠ 0) (h : u x.1 + c * x.2 = 0) : x.1 ≠ 0 := by
    intro hz
    apply hx
    rw [← eqLift x h, hz, map_zero]
  have nz' (y : Nodes n) (hy : y ≠ 0) : liftTrace u c y ≠ 0 := by
    intro h
    exact hy (congrArg Prod.fst h)
  constructor
  · constructor
    · rintro ⟨x,hx,ha,h⟩
      refine ⟨x.1,nz x hx h,?_⟩
      change (A (liftTrace u c x.1)).1 = _
      rw [eqLift x h, ha]
    · rintro ⟨y,hy,ha⟩
      exact ⟨liftTrace u c y,nz' y hy,ha,jump y⟩
  · constructor
    · rintro ⟨x,hx,ha,h⟩
      refine ⟨x.1,nz x hx h,?_,?_⟩
      · change (A (liftTrace u c x.1)).1 = _
        rw [eqLift x h, ha]
        rfl
      · rw [eqLift x h, ha]
        rfl
    · rintro ⟨y,hy,ha,hb⟩
      exact ⟨liftTrace u c y,nz' y hy,Prod.ext ha hb,jump y⟩

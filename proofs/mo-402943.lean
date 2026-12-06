import OMAStatements.S_mo_402943
import Mathlib

/-!
The constant field `v` and the shear field whose coordinate 0 is `v 0 + (x 1 - p 1)` (other
coordinates constant) are two different solutions: in both cases every diagonal partial
derivative `D i (u · i)` vanishes identically, and neither field depends on time.
-/

theorem OMA.solution : type_of% @OMA.S_mo_402943.main := by
  intro μ p v
  let w : OMA.S_mo_402943.Field := fun z i => if i = 0 then v 0 + (z.2 1 - p 1) else v i
  have hD : ∀ i, OMA.S_mo_402943.D i (fun y => w y i) = fun _ => 0 := by
    intro i
    funext z
    fin_cases i <;> simp [OMA.S_mo_402943.D, w]
  have hDD : ∀ i, OMA.S_mo_402943.D i (OMA.S_mo_402943.D i (fun y => w y i)) = fun _ => 0 := by
    intro i
    rw [hD i]
    funext z
    simp [OMA.S_mo_402943.D]
  have hcd : ContDiff ℝ ⊤ w := by
    refine contDiff_pi.2 (fun i => ?_)
    by_cases hi : i = 0
    · rw [show (fun z : ℝ × OMA.S_mo_402943.V => w z i) = fun z => v 0 + (z.2 1 - p 1) from
        funext fun z => if_pos hi]
      fun_prop
    · rw [show (fun z : ℝ × OMA.S_mo_402943.V => w z i) = fun _ => v i from
        funext fun z => if_neg hi]
      exact contDiff_const
  have hp : ∀ t : ℝ, w (t, p) = v := by
    intro t
    funext i
    by_cases hi : i = 0
    · subst hi
      simp [w]
    · simp [w, hi]
  refine ⟨fun _ => v, w, ?_, ?_, ?_⟩
  · refine ⟨contDiff_const, fun _ => rfl, fun z => ⟨?_, ?_, ?_⟩⟩ <;> simp [OMA.S_mo_402943.D]
  · refine ⟨hcd, hp, fun z => ⟨?_, ?_, ?_⟩⟩
    · simp only [hDD]
      simp [w]
    · simp [hD]
    · simp [hD]
  · intro h
    have h0 := congrFun (congrFun h (0, p + Pi.single 1 1)) 0
    simp [w] at h0

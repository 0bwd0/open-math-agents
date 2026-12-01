import OMAStatements.S_mo_123085
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_123085.main := by
  intro n hn C hC hpos d R t v
  have hd (i : Fin n) : d i ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
  have hs (i : Fin n) : d i ^ 2 = C i i := Real.sq_sqrt (hpos i).le
  have hf (i : Fin n) : R.mulVec (fun j => d j * v j) i = C.mulVec v i / d i := by
    change (∑ j, C i j / (d i * d j) * (d j * v j)) = (∑ j, C i j * v j) / d i
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hd]
  have hg (i : Fin n) : C.mulVec (fun j => v j / d j) i = d i * R.mulVec v i := by
    change (∑ j, C i j * (v j / d j)) = d i * ∑ j, C i j / (d i * d j) * v j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hd] <;> ring
  constructor
  · constructor
    · intro h
      funext i
      rw [hf, h, ← hs i]
      simp only [Pi.smul_apply]
      field_simp [hd] <;> ring
    · intro h
      funext i
      have e := congrFun h i
      change R.mulVec _ i = t * (d i * v i) / C i i at e
      rw [hf, ← hs i] at e
      field_simp [hd] at e
      exact e
  · constructor
    · intro h
      funext i
      rw [hg, h, ← hs i]
      simp only [Pi.smul_apply]
      field_simp [hd] <;> ring
    · intro h
      funext i
      have e := congrFun h i
      change C.mulVec _ i = t * C i i * (v i / d i) at e
      rw [hg, ← hs i] at e
      simp only [Pi.smul_apply] at e ⊢
      have e' : d i * R.mulVec v i = d i * (t * v i) := by
        calc
          d i * R.mulVec v i = t * d i ^ 2 * (v i / d i) := e
          _ = d i * (t * v i) := by field_simp [hd] <;> ring
      exact mul_left_cancel₀ (hd i) e'

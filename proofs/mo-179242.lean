import OMAStatements.S_mo_179242
import Mathlib
open OMA.S_mo_179242
private theorem bounds {s : ℝ} (hs : 1 < s) (p : Pr) : 0 < weight s p ∧ weight s p ≤ 2 * (p.val : ℝ) ^ (-s) := by
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  let x := (p.val : ℝ) ^ (-s)
  have hx : 0 < x := Real.rpow_pos_of_pos (by linarith) _
  have hhalf : x ≤ 1/2 := by
    calc x ≤ (p.val : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
         _ ≤ 1/2 := by rw [Real.rpow_neg (by linarith), Real.rpow_one]; exact (inv_le_comm₀ (by linarith) (by norm_num)).2 (by simpa using hp)
  change 0 < -Real.log (1-x) ∧ -Real.log (1-x) ≤ 2*x
  have hpos : 0 < 1-x := by linarith
  constructor
  · exact neg_pos.mpr (Real.log_neg hpos (by linarith))
  · rw [← Real.log_inv]
    apply (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans
    rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hx.le (show 0 ≤ 1-2*x by linarith)]

theorem OMA.solution : type_of% @OMA.S_mo_179242.main := by
  classical
  intro s hs
  have hn : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
    apply Real.summable_nat_rpow.mpr
    linarith
  have hw : Summable (weight s) := by
    apply Summable.of_nonneg_of_le (fun p => (bounds hs p).1.le) (fun p => (bounds hs p).2)
    exact (hn.subtype Nat.Prime).mul_left 2
  have nn (A : Set Pr) (p : Pr) : 0 ≤ A.indicator (weight s) p := by simp [Set.indicator, (bounds hs p).1.le, apply_ite]
  refine ⟨fun P Q => tsum_nonneg (nn _), ?_, ?_, ?_⟩
  · intro P Q
    constructor
    · intro h
      ext p
      have hh := (hw.indicator ((P \ Q) ∪ (Q \ P))).le_tsum p (fun j _ => nn _ _)
      change _ ≤ d s P Q at hh
      rw [h] at hh
      by_cases a : p ∈ P <;> by_cases b : p ∈ Q <;> simp_all [Set.indicator, (bounds hs p).1.not_ge]
    · rintro rfl
      simp [d]
  · intro P Q
    simp only [d, Set.union_comm (P \ Q)]
  · intro P Q R
    unfold d
    rw [← (hw.indicator _).tsum_add (hw.indicator _)]
    apply Summable.tsum_le_tsum _ (hw.indicator _) ((hw.indicator _).add (hw.indicator _))
    intro p
    by_cases a : p ∈ P <;> by_cases b : p ∈ Q <;> by_cases c : p ∈ R <;> simp [Set.indicator, a,b,c,(bounds hs p).1.le, add_nonneg]

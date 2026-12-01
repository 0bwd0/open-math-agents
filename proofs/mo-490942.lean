import OMAStatements.S_mo_490942
import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace OMA.S_mo_490942
noncomputable def left (n : ℕ) (i : Fin (n+1)) : I :=
  ⟨(i.val : ℝ)/(n+1), by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).2
      exact_mod_cast Nat.le_of_lt i.isLt⟩
private lemma tags_left (n : ℕ) : Tags n (left n) := by
  intro i
  exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
private lemma bound (f : I → I → ℝ≥0∞) (r c : I → ℝ≥0∞) (a b : ℝ≥0∞)
    (hr : ∀ x, HasRI (f x) (r x)) (hc : ∀ y, HasRI (fun x => f x y) (c y))
    (ha : HasRI r a) (hb : HasRI c b) : a ≤ b := by
  let s := fun n x => rs (f x) n (left n)
  have hm (n : ℕ) : AEMeasurable (s n) volume := by
    apply AEMeasurable.const_mul
    exact Finset.aemeasurable_fun_sum _ (fun i _ => (hc (left n i)).2.1)
  have he (n : ℕ) : (∫⁻ x, s n x) = rs c n (left n) := by
    dsimp [s, rs]
    rw [lintegral_const_mul', lintegral_finsetSum']
    · simp_rw [(hc _).2.2.1]
    · exact fun i _ => (hc _).2.1
    · simp
  have hl (x : I) : liminf (fun n => s n x) atTop = r x :=
    ((hr x).2.2.2 left tags_left).liminf_eq
  have h := lintegral_liminf_le' (u := atTop) hm
  simp_rw [hl, he, ha.2.2.1, (hb.2.2.2 left tags_left).liminf_eq] at h
  exact h
end OMA.S_mo_490942
open OMA.S_mo_490942 in
theorem OMA.solution : type_of% @OMA.S_mo_490942.main := by
  intro f _ r c a b hr hc ha hb
  exact le_antisymm (bound f r c a b hr hc ha hb) (bound (fun y x => f x y) c r b a hc hr hb ha)

import OMAStatements.S_mo_441049
import Mathlib
open MeasureTheory OMA.S_mo_441049
private abbrev I := (ℕ → ℝ) → ℕ → ℝ
private abbrev Gp := I → Multiplicative (ZMod 2)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441049.main) := by
  classical
  intro h
  letI : MeasurableSpace Gp := borel Gp
  letI : BorelSpace Gp := ⟨rfl⟩
  let ν := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Gp)
  haveI : IsProbabilityMeasure ν := by
    rw [isProbabilityMeasure_iff]; simpa [ν] using (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Gp)))
  obtain ⟨n, _, act, _, hf, _⟩ := h Gp ν
  let enc (x : E n) (k : ℕ) : ℝ := if hk : k < n then x ⟨k,hk⟩ else 0
  let dec (s : ℕ → ℝ) : E n := WithLp.toLp 2 (fun i : Fin n => s i.val)
  have he (x : E n) : dec (enc x) = x := by ext i; simp [dec, enc, i.isLt]
  let groupElt (s : Set I) (i : I) : Multiplicative (ZMod 2) := if i ∈ s then Multiplicative.ofAdd 1 else 1
  let f (s : Set I) : I := fun a => enc (groupElt s • dec a)
  apply Function.cantor_injective f
  intro s t eq
  have hg : groupElt s = groupElt t := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := E n)
    intro x
    have e := congrArg dec (congrFun eq (enc x))
    simpa only [f, he] using e
  ext i
  have ei := congrFun hg i
  have hn : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by
    intro hh
    have : (1 : ZMod 2) = 0 := by simpa using congrArg Multiplicative.toAdd hh
    norm_num at this
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all only [groupElt, if_pos, if_neg, not_false_eq_true, iff_self, ne_eq, eq_comm (a := (1 : Multiplicative (ZMod 2))) (b := Multiplicative.ofAdd 1)]

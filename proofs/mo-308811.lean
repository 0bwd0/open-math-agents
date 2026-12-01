import OMAStatements.S_mo_308811
import Mathlib
open MeasureTheory Set OMA.S_mo_308811
open scoped ENNReal BigOperators
private abbrev X := Fin 16
private def A : Finset X := {0,1,2,3,4}
private def B : Finset X := {4,5,10,11,12,13}
private def T (x : X) := x+1
private def g (x : X) : ℕ := if x ∈ A then 1 else 0
private def f (x : X) : ℝ := g x
private noncomputable def m : Measure X := (16:ℝ≥0∞)⁻¹ • Measure.count
private lemma mass (s : Finset X) : m (s : Set X) = (16:ℝ≥0∞)⁻¹ * s.card := by
  simp [m, Measure.smul_apply]
private instance : IsProbabilityMeasure m := ⟨by
  have e : m univ = (16:ℝ≥0∞)⁻¹ *16 := by simpa using mass (Finset.univ : Finset X)
  rw [e]; apply ENNReal.inv_mul_cancel <;> norm_num⟩
private lemma good (x : X) (hx : x ∈ B) : x ∈ exceed T f 2 (15/16) := by
  let n := if x.val < 10 then 2 else 1
  have hn : 1 ≤ n := by dsimp [n]; split <;> decide
  have h : 15 * 2^n < 16 * (∑ i ∈ Finset.Icc ((2*2-1)*2^n) (2*2*2^n), g (T^[i] x)) := by
    dsimp [n]; revert hx; fin_cases x <;> decide
  refine ⟨n, hn, ?_⟩
  have hh : (15:ℝ)*2^n < 16*(∑ i ∈ Finset.Icc ((2*2-1)*2^n) (2*2*2^n), f (T^[i] x)) := by
    unfold f
    exact_mod_cast h
  apply (lt_div_iff₀ (by positivity)).2
  linarith [le_abs_self (∑ i ∈ Finset.Icc ((2*2-1)*2^n) (2*2*2^n), f (T^[i] x))]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308811.main) := by
  intro H
  have hp : MeasurePreserving T m m := ((MeasurePreserving.id (Measure.count : Measure X)).add_right _ _).smul_measure _
  have hh := H X m T hp f (Integrable.of_finite) 2 (by decide) (15/16) (by norm_num)
  have lo : m (B : Set X) ≤ m (exceed T f 2 (15/16)) := measure_mono good
  have ub : (∫⁻ u : ℝ in Ioi 1, m {x | 15/16*u/2 < |f x|}) ≤
      ∫⁻ u : ℝ in Ioi 1, (Iic (32/15 : ℝ)).indicator (fun _ => m (A : Set X)) u := by
    apply setLIntegral_mono' measurableSet_Ioi
    intro u hu
    have hu' : 1 < u := hu
    by_cases h : u ≤ 32/15
    · have hm : u ∈ Iic (32/15 : ℝ) := h
      rw [Set.indicator_of_mem hm]
      apply measure_mono
      intro x hx
      by_contra han
      change x ∉ A at han
      simp [f,g,han] at hx
      linarith
    · have hm : u ∉ Iic (32/15 : ℝ) := h
      rw [Set.indicator_of_notMem hm]
      have he : {x | 15/16*u/2 < |f x|} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x
        simp only [mem_setOf_eq,not_lt,f,g]; split <;> norm_num <;> linarith
      simp [he]
  have bound := lo.trans (hh.trans ub)
  rw [lintegral_indicator measurableSet_Iic, setLIntegral_const, Measure.restrict_apply measurableSet_Iic] at bound
  have hs : Iic (32/15 : ℝ) ∩ Ioi 1 = Ioc 1 (32/15) := by ext; simp [and_comm]
  rw [hs, Real.volume_Ioc, mass, mass] at bound
  have ha : A.card = 5 := by decide
  have hb : B.card = 6 := by decide
  have bound' := ENNReal.toReal_mono (by finiteness) bound
  norm_num [ha,hb,ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal] at bound'

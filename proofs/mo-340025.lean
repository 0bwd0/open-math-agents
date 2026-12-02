import OMAStatements.S_mo_340025
import Mathlib

def ccM : MeasurableSpace (ℝ × ℝ) where
  MeasurableSet' E := ∃ K : Set ℝ, K.Countable ∧
    ∀ a x y : ℝ, x ∉ K → y ∉ K → ((a, x) ∈ E ↔ (a, y) ∈ E)
  measurableSet_empty := ⟨∅, Set.countable_empty, by simp⟩
  measurableSet_compl E := fun ⟨K, hK, h⟩ =>
    ⟨K, hK, fun a x y hx hy => not_congr (h a x y hx hy)⟩
  measurableSet_iUnion F hF := by
    choose K hK h using hF
    refine ⟨⋃ i, K i, Set.countable_iUnion hK, fun a x y hx hy => ?_⟩
    simp only [Set.mem_iUnion]
    exact exists_congr fun i => h i a x y (fun h' => hx (Set.mem_iUnion_of_mem i h'))
      (fun h' => hy (Set.mem_iUnion_of_mem i h'))

def mXs : MeasurableSpace ℝ := MeasurableSpace.generateFrom {s | ∃ x : ℝ, s = {x}}

lemma prod_le_ccM : @MeasurableSpace.prod ℝ ℝ ⊤ mXs ≤ ccM := by
  refine sup_le ?_ ?_
  · rw [MeasurableSpace.comap_le_iff_le_map]
    intro s _
    exact ⟨∅, Set.countable_empty, fun a x y _ _ => Iff.rfl⟩
  · rw [MeasurableSpace.comap_le_iff_le_map]
    refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨z, rfl⟩
    refine ⟨{z}, Set.countable_singleton z, fun a x y hx hy => ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy ⊢
    exact ⟨fun h => absurd h hx, fun h => absurd h hy⟩

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_340025.main := by
  refine ⟨?_, ?_⟩
  · intro A X _ _ _ ν μ _ _ hac
    refine ⟨fun p => (ν.rnDeriv μ p.1 p.2).toReal,
      (Kernel.measurable_rnDeriv ν μ).ennreal_toReal, fun p => ENNReal.toReal_nonneg, ?_⟩
    intro a s hs
    rw [← Kernel.setLIntegral_rnDeriv (hac a) hs]
    refine setLIntegral_congr_fun_ae hs ?_
    filter_upwards [Kernel.rnDeriv_ne_top ν μ (a := a)] with x hx _
    exact ENNReal.ofReal_toReal hx
  · refine ⟨ℝ, ℝ, ⊤, mXs, ?_⟩
    let _ : MeasurableSpace ℝ := mXs
    have : MeasurableSingletonClass ℝ := ⟨fun x => MeasurableSpace.measurableSet_generateFrom ⟨x, rfl⟩⟩
    let ν : @Kernel ℝ ℝ ⊤ mXs := @Kernel.mk ℝ ℝ ⊤ mXs (fun a => Measure.dirac a) measurable_from_top
    let μ : @Kernel ℝ ℝ ⊤ mXs := @Kernel.mk ℝ ℝ ⊤ mXs
      (fun a => (2⁻¹ : ENNReal) • (Measure.dirac a + Measure.dirac (a + 1))) measurable_from_top
    have hν : ∀ a, ν a = Measure.dirac a := fun a => rfl
    have hμ : ∀ a, μ a = (2⁻¹ : ENNReal) • (Measure.dirac a + Measure.dirac (a + 1)) := fun a => rfl
    have h2 : (2⁻¹ : ENNReal) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    refine ⟨ν, μ, ⟨fun a => by rw [hν]; infer_instance⟩, ⟨fun a => ⟨by
      rw [hμ]; simp [ENNReal.inv_two_add_inv_two]⟩⟩, ?_, ?_⟩
    · intro a s hs
      rw [hμ] at hs
      rw [hν]
      simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_eq_zero,
        ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, add_eq_zero] at hs
      exact hs.1
    · rintro ⟨f, hf, hnn, hint⟩
      have hE : MeasurableSet[ccM] {p : ℝ × ℝ | 0 < f p} :=
        prod_le_ccM _ (measurableSet_lt measurable_const hf)
      obtain ⟨K, hK, hKp⟩ := hE
      have hcnt : (K ∪ (fun x => x - 1) '' K).Countable := hK.union (hK.image _)
      obtain ⟨a, ha⟩ : ∃ a, a ∉ K ∪ (fun x => x - 1) '' K := by
        by_contra hcon
        push Not at hcon
        exact Cardinal.not_countable_real (hcnt.mono fun x _ => hcon x)
      have ha0 : a ∉ K := fun h => ha (Or.inl h)
      have ha1 : a + 1 ∉ K := fun h => ha (Or.inr ⟨a + 1, h, by ring⟩)
      have hne : a + 1 ≠ a := by linarith
      have e1 := hint a {a} (measurableSet_singleton a)
      have e2 := hint a {a + 1} (measurableSet_singleton (a + 1))
      rw [lintegral_singleton, hν, hμ] at e1 e2
      simp [Measure.dirac_apply_of_mem, hne, hne.symm] at e1 e2
      have p1 : 0 < f (a, a) := by
        by_contra hc
        push Not at hc
        rw [ENNReal.ofReal_of_nonpos hc] at e1
        simp at e1
      have p2 : ¬ 0 < f (a, a + 1) := by
        exact not_lt.2 e2
      exact p2 ((hKp a a (a + 1) ha0 ha1).1 p1)

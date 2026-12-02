import OMAStatements.S_mo_144892
import Mathlib

namespace OMA.W246A
open MeasureTheory Set

theorem diracReg {Y : Type*} [TopologicalSpace Y] [T1Space Y] [MeasurableSpace Y]
    [BorelSpace Y] (p : Y) : (Measure.dirac p).Regular where
  lt_top_of_isCompact := fun _ _ => measure_lt_top _ _
  outerRegular := by
    intro A _ r hr
    by_cases hp : p ∈ A
    · refine ⟨univ, subset_univ _, isOpen_univ, ?_⟩
      rw [Measure.dirac_apply, indicator_of_mem hp] at hr
      simpa using hr
    · refine ⟨{p}ᶜ, fun x hx h => hp (by rw [mem_singleton_iff] at h; exact h ▸ hx),
        isOpen_compl_singleton, ?_⟩
      rw [Measure.dirac_apply]
      simp only [indicator, mem_compl_iff, mem_singleton_iff, not_true_eq_false, if_false,
        Pi.one_apply]
      exact lt_of_le_of_lt bot_le hr
  innerRegular := by
    intro U _ r hr
    by_cases hp : p ∈ U
    · refine ⟨{p}, singleton_subset_iff.2 hp, isCompact_singleton, ?_⟩
      rw [Measure.dirac_apply, indicator_of_mem hp] at hr
      rw [Measure.dirac_apply, indicator_of_mem (mem_singleton p)]
      exact hr
    · rw [Measure.dirac_apply, indicator_of_notMem hp] at hr
      exact absurd hr (not_lt_bot)

theorem boolUR : OMA.S_mo_144892.UnifRegular (Measure.dirac false : Measure Bool) := by
  refine ⟨{{false}}, countable_singleton _, ?_, ?_⟩
  · intro K hK
    rw [mem_singleton_iff] at hK
    subst hK
    exact ⟨isCompact_singleton, (isOpen_discrete _).isGδ⟩
  · intro U _
    simp only [mem_singleton_iff, iSup_iSup_eq_left, singleton_subset_iff]
    by_cases h : false ∈ U
    · simp [h]
    · simp [h]

end OMA.W246A

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144892.main) := by
  intro h
  let _ : MeasurableSpace (ℝ → Bool) := borel (ℝ → Bool)
  have _ : BorelSpace (ℝ → Bool) := ⟨rfl⟩
  have key := h ℝ (fun _ => Bool) (fun _ => Measure.dirac false)
    (fun _ => ⟨inferInstance, OMA.W246A.diracReg _, OMA.W246A.boolUR⟩)
    (Measure.dirac (fun _ => false)) inferInstance (OMA.W246A.diracReg _) ?_
  · obtain ⟨𝒜, h𝒜c, h𝒜K, h𝒜U⟩ := key
    set p : ℝ → Bool := fun _ => false with hp
    have hI : ∀ V : Set (ℝ → Bool), V ∈ nhds p → ∃ I : Set ℝ, I.Finite ∧
        ∀ x : ℝ → Bool, (∀ i ∈ I, x i = p i) → x ∈ V := by
      intro V hV
      rw [nhds_pi, Filter.mem_pi] at hV
      obtain ⟨I, hIf, t, ht, hsub⟩ := hV
      refine ⟨I, hIf, fun x hx => hsub fun i hi => ?_⟩
      rw [hx i hi]
      exact mem_of_mem_nhds (ht i)
    choose! I hIfin hIsub using hI
    choose! T hTo hTc hTeq using fun K (hK : K ∈ 𝒜) => (h𝒜K K hK).2
    set 𝒱 : Set (Set (ℝ → Bool)) := ⋃ K ∈ 𝒜, T K with h𝒱
    have h𝒱c : 𝒱.Countable := h𝒜c.biUnion hTc
    set C : Set ℝ := ⋃ V ∈ 𝒱 ∩ {V | V ∈ nhds p}, I V with hC
    have hCc : C.Countable :=
      (h𝒱c.mono inter_subset_left).biUnion (fun V hV => (hIfin V hV.2).countable)
    obtain ⟨a, ha⟩ : ∃ a, a ∉ C := by
      by_contra hne
      push Not at hne
      exact Cardinal.not_countable_real (hCc.mono (fun x _ => hne x))
    set U : Set (ℝ → Bool) := {x | x a = false} with hU
    have hUo : IsOpen U := by
      have hc : Continuous (fun x : ℝ → Bool => x a) := continuous_apply a
      exact (isOpen_discrete ({false} : Set Bool)).preimage hc
    have hex : ∃ K ∈ 𝒜, K ⊆ U ∧ p ∈ K := by
      by_contra hne
      push Not at hne
      have h0 : (⨆ K ∈ 𝒜, ⨆ (_ : K ⊆ U), Measure.dirac p K) = 0 := by
        simp only [ENNReal.iSup_eq_zero]
        intro K hK hKU
        rw [Measure.dirac_apply, indicator_of_notMem (hne K hK hKU)]
      have h1 := h𝒜U U hUo
      rw [h0, Measure.dirac_apply, indicator_of_mem (show p ∈ U from rfl)] at h1
      exact one_ne_zero h1
    obtain ⟨K, hK, hKU, hpK⟩ := hex
    have hxK : Function.update p a true ∈ K := by
      rw [hTeq K hK] at hpK ⊢
      intro V hV
      have hpV : p ∈ V := hpK V hV
      apply hIsub V ((hTo K hK V hV).mem_nhds hpV)
      intro i hi
      have hia : i ≠ a := by
        rintro rfl
        apply ha
        rw [hC, mem_iUnion₂]
        exact ⟨V, ⟨mem_biUnion hK hV, (hTo K hK V hV).mem_nhds hpV⟩, hi⟩
      exact Function.update_of_ne hia _ _
    have := hKU hxK
    simp [hU] at this
  · intro F B _
    rw [Measure.dirac_apply]
    by_cases hall : ∀ a ∈ F, false ∈ B a
    · rw [indicator_of_mem (show (fun _ => false) ∈ (F : Set ℝ).pi B from hall)]
      symm
      refine Finset.prod_eq_one fun a ha => ?_
      rw [Measure.dirac_apply, indicator_of_mem (hall a ha)]
      rfl
    · push Not at hall
      obtain ⟨a, ha, hb⟩ := hall
      rw [indicator_of_notMem (fun (hm : (fun _ => false) ∈ (F : Set ℝ).pi B) => hb (hm a ha))]
      symm
      refine Finset.prod_eq_zero ha ?_
      rw [Measure.dirac_apply, indicator_of_notMem hb]


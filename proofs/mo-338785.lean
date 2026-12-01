import OMAStatements.S_mo_338785
import Mathlib

namespace OMA.S_mo_338785
open Set
private theorem monoF {Ω T : Type*} (X : T → Ω → ℝ) {S R : Set T} (h : S ⊆ R) : field X S ≤ field X R :=
  iSup_le fun i => le_iSup (fun j : R => MeasurableSpace.comap (X j) (borel ℝ)) ⟨i, h i.property⟩
private theorem indist {Ω T : Type*} {X : T → Ω → ℝ} {S : Set T} {E : Set Ω}
    (h : (field X S).MeasurableSet' E) {u v : Ω} (e : ∀ t ∈ S, X t u = X t v) : u ∈ E ↔ v ∈ E := by
  let m : MeasurableSpace Ω := { MeasurableSet' := fun D => u ∈ D ↔ v ∈ D
                                 measurableSet_empty := Iff.rfl
                                 measurableSet_compl := fun D hD => not_congr hD
                                 measurableSet_iUnion := fun D hD => by simpa only [Set.mem_iUnion] using exists_congr hD }
  have hm : field X S ≤ m := by
    apply iSup_le
    intro i D hD
    obtain ⟨B, _, rfl⟩ := hD
    change X i u ∈ B ↔ X i v ∈ B
    rw [e i i.property]
  exact hm E h
private theorem onMeas {Ω T : Type*} (X : T → Ω → ℝ) {S : Set T} {t : T} (ht : t ∈ S) : (field X S).MeasurableSet' {w | X t w = 1} := by
  apply (le_iSup (fun j : S => MeasurableSpace.comap (X j) (borel ℝ)) ⟨t,ht⟩ : _ ≤ field X S) _
  exact ⟨{1}, measurableSet_singleton _, rfl⟩
end OMA.S_mo_338785
open OMA.S_mo_338785 Set

theorem OMA.solution : type_of% @OMA.S_mo_338785.main := by
  intro Ω T ct A P hp X hm hb hd hn hzero hA
  classical
  obtain ⟨z,hz⟩ := hzero
  have off {i j : T} {w : Ω} (hi : X i w = 1) (hij : i ≠ j) : X j w = 0 := (hb j w).resolve_right (fun hj => hij (hd i j w hi hj))
  have meet (C : Set (Set T)) : field X (sInter C) = A ⊓ ⨅ S : C, field X S := by
    apply le_antisymm
    · apply le_inf
      · rw [← hA]; exact monoF X (subset_univ _)
      · exact le_iInf fun S => monoF X (sInter_subset_of_mem S.property)
    · intro E hE
      have ha := (inf_le_left : A ⊓ (⨅ S : C, field X S) ≤ A) E hE
      rw [← hA] at ha
      have hs (S : C) := (inf_le_right.trans (iInf_le (fun S : C => field X S) S) : A ⊓ (⨅ S : C, field X S) ≤ field X S) E hE
      have aux (D : Set Ω) (hzD : z ∉ D) (haD : (field X univ).MeasurableSet' D) (hsD : ∀ S : C, (field X S).MeasurableSet' D) : (field X (sInter C)).MeasurableSet' D := by
        let I := {t : T | t ∈ sInter C ∧ ∃ w ∈ D, X t w = 1}
        have he : D = ⋃ i : I, {w | X i w = 1} := by
          ext w
          simp only [mem_iUnion, mem_setOf_eq]
          constructor
          · intro hw
            have hh : ∃ t, X t w = 1 := by
              by_contra! hh
              exact hzD ((indist haD fun t _ => ((hb t w).resolve_right (hh t)).trans (hz t).symm).mp hw)
            obtain ⟨t,ht⟩ := hh
            refine ⟨⟨t, ?_, w,hw,ht⟩,ht⟩
            intro S hS
            by_contra hnS
            exact hzD ((indist (hsD ⟨S,hS⟩) fun j hj => (off ht (fun he => hnS (he ▸ hj))).trans (hz j).symm).mp hw)
          · rintro ⟨i,hi⟩
            obtain ⟨v,hv,hi'⟩ := i.property.2
            apply (indist haD (u := v) (v := w) ?_).mp hv
            intro j _
            by_cases h : (i : T) = j
            · subst j; exact hi'.trans hi.symm
            · exact (off hi' h).trans (off hi h).symm
        rw [he]
        exact @MeasurableSet.iUnion Ω I (field X (sInter C)) _ _ (fun i => onMeas X i.property.1)
      by_cases he : z ∈ E
      · have h := aux Eᶜ (fun h => h he) ((field X univ).measurableSet_compl _ ha) (fun S => (field X S).measurableSet_compl _ (hs S))
        have h' := (field X (sInter C)).measurableSet_compl _ h
        rw [compl_compl] at h'
        exact h'
      · exact aux E he ha hs
  refine ⟨?_, ?_, meet, ?_⟩
  · intro S R
    refine ⟨?_, monoF X⟩
    intro h t ht
    by_contra hR
    obtain ⟨w,hw⟩ := hn t
    have hh := (indist (h _ (onMeas X ht)) (u := w) (v := z) fun j hj => (off hw (fun he => hR (he ▸ hj))).trans (hz j).symm).mp hw
    change X t z = 1 at hh
    linarith [hz t]
  · intro C
    apply le_antisymm
    · apply iSup_le
      intro i
      obtain ⟨S,hS,hi⟩ := i.property
      exact (le_iSup (fun j : S => MeasurableSpace.comap (X j) (borel ℝ)) ⟨i,hi⟩).trans (le_iSup (fun S : C => field X S) ⟨S,hS⟩)
    · exact iSup_le fun S => monoF X (subset_sUnion_of_mem S.property)
  · intro S R
    have h := meet {S,R}
    rw [sInter_insert, sInter_singleton] at h
    rw [h]
    apply le_antisymm
    · apply le_inf
      · exact inf_le_right.trans (iInf_le (fun U : ({S,R} : Set (Set T)) => field X U) ⟨S,by simp⟩)
      · exact inf_le_right.trans (iInf_le (fun U : ({S,R} : Set (Set T)) => field X U) ⟨R,by simp⟩)
    · apply le_inf
      · rw [← hA]; exact inf_le_left.trans (monoF X (subset_univ _))
      · apply le_iInf
        rintro ⟨U,hU⟩
        rcases (show U = S ∨ U = R by simpa using hU) with rfl | rfl
        · exact inf_le_left
        · exact inf_le_right

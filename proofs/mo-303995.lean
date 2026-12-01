import OMAStatements.S_mo_303995
import Mathlib
open Set OMA.S_mo_303995

private theorem pullLift {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : A ⊆ B) (hA : IsClopen ((Subtype.val : B → X) ⁻¹' A)) (hB : Lifts B) : Lifts A := by
  intro L hL
  obtain ⟨U, hU, eU⟩ := isOpen_induced_iff.mp hL.isOpen
  obtain ⟨F, hF, eF⟩ := isClosed_induced_iff.mp hL.isClosed
  let D : Set B := Subtype.val ⁻¹' (A ∩ U)
  have eq : D = Subtype.val ⁻¹' (A ∩ F) := by
    ext x
    change (x.val ∈ A ∧ x.val ∈ U) ↔ (x.val ∈ A ∧ x.val ∈ F)
    by_cases hx : x.val ∈ A
    · have hh := Set.ext_iff.mp (eU.trans eF.symm) (⟨x.val,hx⟩ : A)
      exact and_congr_right fun _ => hh
    · simp [hx]
  have hD : IsClopen D := by
    constructor
    · rw [eq]
      exact hA.isClosed.inter (hF.preimage continuous_subtype_val)
    · exact hA.isOpen.inter (hU.preimage continuous_subtype_val)
  obtain ⟨H,hH,eH⟩ := hB D hD
  refine ⟨H,hH,?_⟩
  rw [← eU]
  ext x
  have hh := Set.ext_iff.mp eH (⟨x.val,h x.property⟩ : B)
  change x.val ∈ H ↔ x.val ∈ A ∧ x.val ∈ U at hh
  simpa [x.property] using hh

theorem OMA.solution : type_of% @OMA.S_mo_303995.main := by
  intro X _ _ _ Y Z hY _ lY lZ oY
  have cY : IsClopen Y := ⟨hY,oY⟩
  constructor
  · apply pullLift inter_subset_right _ lZ
    have eq : (Subtype.val ⁻¹' (Y ∩ Z) : Set Z) = Subtype.val ⁻¹' Y := by
      ext x
      simp
    rw [eq]
    exact cY.preimage continuous_subtype_val
  · intro L hL
    let f : Y → (Y ∪ Z : Set X) := fun x => ⟨x.val, Or.inl x.property⟩
    let g : Z → (Y ∪ Z : Set X) := fun x => ⟨x.val, Or.inr x.property⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have hg : Continuous g := continuous_subtype_val.subtype_mk _
    obtain ⟨H,hH,eH⟩ := lY _ (hL.preimage hf)
    obtain ⟨K,hK,eK⟩ := lZ _ (hL.preimage hg)
    refine ⟨(Y ∩ H) ∪ (Yᶜ ∩ K), (cY.inter hH).union (cY.compl.inter hK), ?_⟩
    ext x
    change ((x.val ∈ Y ∧ x.val ∈ H) ∨ (x.val ∉ Y ∧ x.val ∈ K)) ↔ x ∈ L
    by_cases hx : x.val ∈ Y
    · simp only [hx, true_and, not_true_eq_false, false_and, or_false]
      exact Set.ext_iff.mp eH (⟨x.val,hx⟩ : Y)
    · obtain hz : x.val ∈ Z := x.property.resolve_left hx
      simp only [hx, false_and, not_false_eq_true, true_and, false_or]
      exact Set.ext_iff.mp eK (⟨x.val,hz⟩ : Z)

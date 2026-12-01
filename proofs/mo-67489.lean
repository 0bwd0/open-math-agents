import OMAStatements.S_mo_67489
import Mathlib

open OMA.S_mo_67489

theorem OMA.solution : type_of% @OMA.S_mo_67489.main := by
  intro G X _ _ _ _ _ _ H Y hsurj hinj
  have hcont : Continuous (naturalMap H Y) :=
    (continuous_quotient_mk'.comp continuous_subtype_val).quotient_lift _
  have hbij : Function.Bijective (naturalMap H Y) := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun y₁ y₂ h => ?_) hq
      rcases Quotient.exact h with ⟨g, hg⟩
      have hg' : g • (y₂ : X) = (y₁ : X) := hg
      have hmem : g • (y₂ : X) ∈ Y := hg' ▸ y₁.2
      rcases hinj y₂ g hmem with ⟨k, hk⟩
      exact Quotient.sound ⟨k, Subtype.ext (hk.trans hg')⟩
    · intro q
      refine Quotient.inductionOn q fun x => ?_
      rcases hsurj x with ⟨g, hg⟩
      refine ⟨Quotient.mk (MulAction.orbitRel H Y) ⟨g • x, hg⟩, ?_⟩
      exact Quotient.sound ⟨g, rfl⟩
  have hsat : ∀ U : Set Y,
      Quotient.mk (MulAction.orbitRel G X) ⁻¹'
        (naturalMap H Y '' (Quotient.mk (MulAction.orbitRel H Y) '' U)) =
      {x : X | ∃ g : G, ∃ y ∈ U, g • (y : X) = x} := by
    intro U
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hq⟩
      rcases Quotient.exact hq with ⟨g, hg⟩
      have hg' : g • x = (y : X) := hg
      exact ⟨g⁻¹, y, hy, by rw [← hg', inv_smul_smul]⟩
    · rintro ⟨g, y, hy, rfl⟩
      refine ⟨Quotient.mk (MulAction.orbitRel H Y) y, ⟨y, hy, rfl⟩, ?_⟩
      exact Quotient.sound ⟨g⁻¹, by dsimp only; rw [inv_smul_smul]⟩
  constructor
  · intro hhomeo U hU
    have : ContinuousConstSMul H Y :=
      ⟨fun h => ((continuous_const_smul (h : G)).comp continuous_subtype_val).subtype_mk _⟩
    have hU' : IsOpen (Quotient.mk (MulAction.orbitRel H Y) '' U) :=
      (MulAction.isOpenQuotientMap_quotientMk (Γ := H) (T := Y)).isOpenMap U hU
    have hU'' : IsOpen (naturalMap H Y '' (Quotient.mk (MulAction.orbitRel H Y) '' U)) :=
      hhomeo.isOpenMap _ hU'
    rw [← hsat U]
    exact hU''.preimage continuous_quotient_mk'
  · intro hopen
    refine ⟨hcont, ?_, hbij⟩
    intro W hW
    rw [isOpen_coinduced]
    let U : Set Y := Quotient.mk (MulAction.orbitRel H Y) ⁻¹' W
    have hU : IsOpen U := hW.preimage continuous_quotient_mk'
    have hUW : Quotient.mk (MulAction.orbitRel H Y) '' U = W :=
      Set.image_preimage_eq W (Quotient.mk_surjective)
    rw [← hUW]
    change IsOpen (Quotient.mk (MulAction.orbitRel G X) ⁻¹'
      (naturalMap H Y '' (Quotient.mk (MulAction.orbitRel H Y) '' U)))
    rw [hsat U]
    exact hopen U hU

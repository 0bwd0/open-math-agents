import OMAStatements.S_mo_319153
import Mathlib

namespace OMA.P319153

open CategoryTheory CategoryTheory.Limits

abbrev II := unitInterval

def B : TopCat.{0} := TopCat.of (II ⊕ II)
def A : TopCat.{0} := TopCat.of ((II ⊕ II) ⊕ Unit)

def f : A ⟶ B := TopCat.ofHom
  ⟨Sum.elim id (fun _ => Sum.inl 1), Continuous.sumElim continuous_id continuous_const⟩
def g : A ⟶ B := TopCat.ofHom
  ⟨Sum.elim id (fun _ => Sum.inr 0), Continuous.sumElim continuous_id continuous_const⟩
def s : B ⟶ A := TopCat.ofHom ⟨Sum.inl, continuous_inl⟩

instance : IsReflexivePair f g := IsReflexivePair.mk' s (by ext; rfl) (by ext; rfl)

noncomputable def h : B ⟶ TopCat.of ℝ := TopCat.ofHom
  ⟨Sum.elim (fun x : II => (x : ℝ)) (fun y : II => 1 + (y : ℝ)),
    Continuous.sumElim continuous_subtype_val (continuous_const.add continuous_subtype_val)⟩

lemma hw : f ≫ h = g ≫ h := by
  ext x
  rcases x with (x | x) | u
  · rfl
  · rfl
  · show ((1 : II) : ℝ) = 1 + ((0 : II) : ℝ)
    simp

noncomputable abbrev Q : TopCat.{0} := coequalizer f g
noncomputable abbrev π : B ⟶ Q := coequalizer.π f g
noncomputable abbrev hb : Q ⟶ TopCat.of ℝ := coequalizer.desc h hw

lemma hb_π (b : II ⊕ II) : hb (π b) = h b := by
  have := coequalizer.π_desc h hw
  exact congrArg (fun φ : B ⟶ TopCat.of ℝ => φ b) this

lemma glue : π (Sum.inl 1) = π (Sum.inr 0) := by
  have := coequalizer.condition f g
  exact congrArg (fun φ : A ⟶ Q => φ (Sum.inr ())) this

noncomputable def σ₀ : C(II, Q) :=
  ⟨fun t => if (t : ℝ) ≤ 1 / 2 then π (Sum.inl (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))))
      else π (Sum.inr (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1))), by
    apply Continuous.if_le
    · exact π.hom.continuous.comp (continuous_inl.comp (continuous_projIcc.comp
        (by fun_prop : Continuous fun t : II => 2 * (t : ℝ))))
    · exact π.hom.continuous.comp (continuous_inr.comp (continuous_projIcc.comp
        (by fun_prop : Continuous fun t : II => 2 * (t : ℝ) - 1)))
    · exact continuous_subtype_val
    · exact continuous_const
    · intro t ht
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) = 1 := by
        rw [ht]; norm_num [Set.projIcc]
      have h2 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) = 0 := by
        rw [ht]; norm_num [Set.projIcc]
      simp only [h1, h2]
      exact glue⟩

lemma hb_σ₀_zero : hb (σ₀ 0) = 0 := by
  have e : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : II) : ℝ)) = 0 := by
    norm_num [Set.projIcc]
  show hb (if ((0 : II) : ℝ) ≤ 1 / 2 then _ else _) = 0
  rw [if_pos (by norm_num), e, hb_π]
  rfl

lemma hb_σ₀_one : hb (σ₀ 1) = 2 := by
  have e : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : II) : ℝ) - 1) = 1 := by
    norm_num [Set.projIcc]
  show hb (if ((1 : II) : ℝ) ≤ 1 / 2 then _ else _) = 2
  rw [if_neg (by norm_num), e, hb_π]
  show 1 + ((1 : II) : ℝ) = 2
  norm_num

end OMA.P319153

namespace OMA.P319153
open CategoryTheory CategoryTheory.Limits Opposite

lemma no_lift (τ : C(II, B)) (hτ : ∀ t, π (τ t) = σ₀ t) : False := by
  have hc : IsConnected (Set.range τ) := isConnected_range τ.continuous
  rcases Sum.isConnected_iff.1 hc with ⟨u, -, hu⟩ | ⟨u, -, hu⟩
  · have h1 : τ 1 ∈ Set.range τ := ⟨1, rfl⟩
    rw [hu] at h1
    obtain ⟨y, -, hy⟩ := h1
    have := hb_σ₀_one
    rw [← hτ, ← hy, hb_π] at this
    have hy1 : (y : ℝ) ≤ 1 := y.2.2
    change (y : ℝ) = 2 at this
    linarith
  · have h1 : τ 0 ∈ Set.range τ := ⟨0, rfl⟩
    rw [hu] at h1
    obtain ⟨y, -, hy⟩ := h1
    have := hb_σ₀_zero
    rw [← hτ, ← hy, hb_π] at this
    have hy1 : 0 ≤ (y : ℝ) := y.2.1
    change 1 + (y : ℝ) = 0 at this
    linarith

end OMA.P319153

open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319153.main) := by
  intro H
  have hP := H _ _ OMA.P319153.f OMA.P319153.g inferInstance
  have hS := isColimitOfPreserves TopCat.toSSet (colimit.isColimit (parallelPair OMA.P319153.f OMA.P319153.g))
  have hT := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type)).obj (op (SimplexCategory.mk 1))) hS
  let σ : C(stdSimplex ℝ (Fin 2), OMA.P319153.Q) := OMA.P319153.σ₀.comp
    (stdSimplexHomeomorphUnitInterval : C(stdSimplex ℝ (Fin 2), unitInterval))
  let x := (TopCat.toSSetObjEquiv OMA.P319153.Q (op (SimplexCategory.mk 1))).symm σ
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective _ hT x
  have hz : ∃ z, (TopCat.toSSet.map OMA.P319153.π).app (op (SimplexCategory.mk 1)) z = x := by
    cases j
    · refine ⟨(TopCat.toSSet.map OMA.P319153.f).app _ y, ?_⟩
      rw [← hy]
      have hw := colimit.w (parallelPair OMA.P319153.f OMA.P319153.g) WalkingParallelPairHom.left
      simp only [Functor.mapCocone_ι_app, colimit.cocone_ι, evaluation_obj_map,
        ← hw, Functor.map_comp, NatTrans.comp_app]
      rfl
    · exact ⟨y, hy⟩
  obtain ⟨z, hz⟩ := hz
  let τ := TopCat.toSSetObjEquiv OMA.P319153.B (op (SimplexCategory.mk 1)) z
  have key : ∀ p, OMA.P319153.π (τ p) = σ p := by
    intro p
    have := congrArg (fun w => TopCat.toSSetObjEquiv OMA.P319153.Q (op (SimplexCategory.mk 1)) w p) hz
    simp only [x, Equiv.apply_symm_apply] at this
    rw [← this]
    rfl
  apply OMA.P319153.no_lift (τ.comp (stdSimplexHomeomorphUnitInterval.symm : C(unitInterval, stdSimplex ℝ (Fin 2))))
  intro t
  have := key (stdSimplexHomeomorphUnitInterval.symm t)
  refine this.trans ?_
  simp [σ]

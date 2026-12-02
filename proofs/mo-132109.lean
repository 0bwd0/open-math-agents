import OMAStatements.S_mo_132109
import Mathlib

namespace W281B

open CategoryTheory Limits

lemma pres (A : Type) [Category.{0} A] [Abelian A] (P : A) [Projective P] :
    (preadditiveCoyoneda.obj (Opposite.op P)).PreservesHomology := by
  have : PreservesFiniteLimits (preadditiveCoyoneda.obj (Opposite.op P)) := by
    change PreservesFiniteLimits (preadditiveCoyonedaObj P ⋙ forget₂ _ _)
    infer_instance
  have : PreservesFiniteColimits (preadditiveCoyoneda.obj (Opposite.op P)) := by
    change PreservesFiniteColimits (preadditiveCoyonedaObj P ⋙ forget₂ _ _)
    infer_instance
  exact Functor.preservesHomologyOfExact _

lemma detect (A : Type) [Category.{0} A] [Abelian A] [EnoughProjectives A] {M N : A}
    (g : M ⟶ N)
    (hg : ∀ P : A, Projective P → IsIso ((preadditiveCoyoneda.obj (Opposite.op P)).map g)) :
    IsIso g := by
  have hb : ∀ P : A, Projective P →
      Function.Bijective (fun u : P ⟶ M => u ≫ g) := by
    intro P hP
    have := hg P hP
    have h := (ConcreteCategory.isIso_iff_bijective
      ((preadditiveCoyoneda.obj (Opposite.op P)).map g)).1 this
    exact h
  have hm : Mono g := by
    constructor
    intro Z u v huv
    have h := (hb (Projective.over Z) inferInstance).1
    have : Projective.π Z ≫ u = Projective.π Z ≫ v := by
      apply h
      simp only [Category.assoc, huv]
    exact (cancel_epi _).1 this
  have he : Epi g := by
    obtain ⟨l, hl⟩ := (hb (Projective.over N) inferInstance).2 (Projective.π N)
    exact epi_of_epi_fac hl
  exact isIso_of_mono_of_epi g

end W281B

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_132109.main := by
  intro A _ _ _ ι c X Y f
  constructor
  · intro hf P hP
    have := W281B.pres A P
    infer_instance
  · intro h
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff]
    let φ := (HomologicalComplex.shortComplexFunctor A c i).map f
    have γ : ShortComplex.LeftHomologyMapData φ (X.sc i).leftHomologyData
        (Y.sc i).leftHomologyData := default
    rw [γ.quasiIso_iff]
    apply W281B.detect A
    intro P hP
    have := W281B.pres A P
    have hq := h P hP
    rw [quasiIso_iff] at hq
    have hqi := hq i
    rw [quasiIsoAt_iff] at hqi
    let F := preadditiveCoyoneda.obj (Opposite.op P)
    have hq2 : ShortComplex.QuasiIso (F.mapShortComplex.map φ) := hqi
    rw [(γ.map F).quasiIso_iff, ShortComplex.LeftHomologyMapData.map_φH] at hq2
    exact hq2

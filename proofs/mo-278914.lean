import OMAStatements.S_mo_278914
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite Topology

private lemma nonempty_of_preserves_initial (X : TopCat.{0})
    (h : PreservesColimit (Functor.empty.{0} TopCat.{0}) (coyoneda.obj (op X))) :
    Nonempty X := by
  obtain ⟨hc⟩ := PreservesColimit.preserves (F := coyoneda.obj (op X)) (self := h)
    TopCat.isInitialPEmpty.{0}
  let s : Cocone (Functor.empty.{0} TopCat.{0} ⋙ coyoneda.obj (op X)) :=
    Cocone.mk PEmpty.{1} ⟨fun j => j.as.elim, fun j => j.as.elim⟩
  by_contra hne
  rw [not_nonempty_iff] at hne
  exact ((hc.desc s) (TopCat.ofHom ⟨fun x => (hne.false x).elim, continuous_of_discreteTopology⟩)).elim

private lemma preserves_initial_of_nonempty (X : TopCat.{0}) [Nonempty X] :
    PreservesColimit (Functor.empty.{0} TopCat.{0}) (coyoneda.obj (op X)) := by
  apply preservesColimit_of_preserves_colimit_cocone TopCat.isInitialPEmpty.{0}
  refine IsColimit.mk
    (fun _ => TypeCat.ofHom fun (f : X ⟶ TopCat.of PEmpty.{1}) =>
      PEmpty.elim (f (Classical.arbitrary X)))
    (fun _ j => j.as.elim) ?_
  intro s m _
  ext f
  let f' : X ⟶ TopCat.of PEmpty.{1} := f
  exact PEmpty.elim (f' (Classical.arbitrary X))

private noncomputable def closed_union_pushout_isColimit {X : TopCat.{0}} {F₁ F₂ : Set X}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hcov : (Set.univ : Set X) ⊆ F₁ ∪ F₂) :
    IsColimit (PushoutCocone.mk
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of F₁ ⟶ X)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of F₂ ⟶ X)
      (by ext ⟨x, hx⟩; rfl) :
      PushoutCocone
        (TopCat.ofHom ⟨fun x : TopCat.of (F₁ ∩ F₂ : Set X) => ⟨x.1, x.2.1⟩,
          continuous_subtype_val.subtype_mk _⟩ :
          TopCat.of (F₁ ∩ F₂ : Set X) ⟶ TopCat.of F₁)
        (TopCat.ofHom ⟨fun x : TopCat.of (F₁ ∩ F₂ : Set X) => ⟨x.1, x.2.2⟩,
          continuous_subtype_val.subtype_mk _⟩ :
          TopCat.of (F₁ ∩ F₂ : Set X) ⟶ TopCat.of F₂)) := by
  classical
  refine PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_
  · intro s
    refine TopCat.ofHom ⟨fun x =>
      if hx : x ∈ F₁ then s.inl ⟨x, hx⟩ else s.inr ⟨x, (hcov (Set.mem_univ x)).resolve_left hx⟩,
      ?_⟩
    rw [← continuousOn_univ]
    have hsub : (Set.univ : Set X) = F₁ ∪ F₂ := (Set.univ_subset_iff.mp hcov).symm
    rw [hsub]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hF₁ hF₂
    · rw [continuousOn_iff_continuous_domRestrict]
      have h_eq : (F₁.domRestrict fun x =>
          if hx : x ∈ F₁ then s.inl ⟨x, hx⟩ else s.inr ⟨x, (hcov (Set.mem_univ x)).resolve_left hx⟩) =
          s.inl := by
        ext ⟨x, hx⟩
        simp [hx]
      rw [h_eq]
      exact s.inl.hom.continuous
    · rw [continuousOn_iff_continuous_domRestrict]
      have h_eq : (F₂.domRestrict fun x =>
          if hx : x ∈ F₁ then s.inl ⟨x, hx⟩ else s.inr ⟨x, (hcov (Set.mem_univ x)).resolve_left hx⟩) =
          s.inr := by
        ext ⟨x, hx⟩
        by_cases hx₁ : x ∈ F₁
        · simp only [Set.domRestrict_apply, dif_pos hx₁]
          simpa using ConcreteCategory.congr_hom s.condition ⟨x, hx₁, hx⟩
        · simp [hx₁]
      rw [h_eq]
      exact s.inr.hom.continuous
  · intro s
    ext ⟨x, hx⟩
    simp [hx]
  · intro s
    ext ⟨x, hx⟩
    by_cases hx₁ : x ∈ F₁
    · simp only [TopCat.hom_comp, ContinuousMap.comp_apply, TopCat.hom_ofHom,
        ContinuousMap.coe_mk, dif_pos hx₁]
      exact ConcreteCategory.congr_hom s.condition ⟨x, hx₁, hx⟩
    · simp [hx₁]
  · intro s m hm₁ hm₂
    ext x
    rcases hcov (Set.mem_univ x) with hx₁ | hx₂
    · simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk, dif_pos hx₁]
      exact ConcreteCategory.congr_hom hm₁ ⟨x, hx₁⟩
    · by_cases hx₁ : x ∈ F₁
      · simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk, dif_pos hx₁]
        exact ConcreteCategory.congr_hom hm₁ ⟨x, hx₁⟩
      · simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk, dif_neg hx₁]
        exact ConcreteCategory.congr_hom hm₂ ⟨x, hx₂⟩

private lemma factor_through_isEmbedding {X Y Z : TopCat.{0}} (j : Y ⟶ Z)
    (hj : IsEmbedding j) (h : X ⟶ Z) (hrange : Set.range h ⊆ Set.range j) :
    ∃! g : X ⟶ Y, g ≫ j = h := by
  classical
  have hex : ∀ x : X, ∃ y : Y, j y = h x := fun x => hrange (Set.mem_range_self x)
  choose g hg using hex
  have hg_cont : Continuous g := by
    rw [hj.continuous_iff]
    have : (j ∘ g) = h := funext hg
    rw [this]
    exact h.hom.continuous
  refine ⟨TopCat.ofHom ⟨g, hg_cont⟩, ?_, ?_⟩
  · ext x
    exact hg x
  · intro g' hg'
    ext x
    apply hj.injective
    have h1 := ConcreteCategory.congr_hom hg' x
    exact h1.trans (hg x).symm

theorem OMA.solution : type_of% @OMA.S_mo_278914.main := by
  classical
  intro X
  constructor
  · intro hX
    refine ⟨preserves_initial_of_nonempty X, ?_⟩
    intro C A B f g hf hg
    apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit (span f g))
    let c : Cocone (span f g) := colimit.cocone (span f g)
    let Y : TopCat.{0} := c.pt
    let inl : A ⟶ Y := c.ι.app WalkingSpan.left
    let inr : B ⟶ Y := c.ι.app WalkingSpan.right
    have hc_top : IsColimit c := colimit.isColimit (span f g)
    have hc_set : IsColimit ((forget TopCat.{0}).mapCocone c) :=
      isColimitOfPreserves (forget TopCat.{0}) hc_top
    have hnat_set : (forget TopCat.{0}).map f ≫ (forget TopCat.{0}).map inl =
        (forget TopCat.{0}).map g ≫ (forget TopCat.{0}).map inr := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg ((forget TopCat.{0}).map)
        ((c.ι.naturality WalkingSpan.Hom.fst).trans (c.ι.naturality WalkingSpan.Hom.snd).symm)
    let pc_set := PushoutCocone.mk ((forget TopCat.{0}).map inl) ((forget TopCat.{0}).map inr) hnat_set
    have hpc_set : IsColimit pc_set := by
      refine PushoutCocone.IsColimit.mk _
        (fun s => hc_set.desc (Cocone.mk s.pt
          ⟨fun j => match j with
            | .zero => (forget TopCat.{0}).map f ≫ s.inl
            | .some .left => s.inl
            | .some .right => s.inr,
           by
             rintro j j' (h | ⟨_ | _⟩)
             · rfl
             · simp
             · exact s.condition.symm⟩))
        (fun s => hc_set.fac _ WalkingSpan.left)
        (fun s => hc_set.fac _ WalkingSpan.right)
        (fun s m hm₁ hm₂ => hc_set.uniq (Cocone.mk s.pt _) m fun j => by
          rcases j with _ | _ | _
          · dsimp
            rw [← hm₁, ← Category.assoc]
            have hnat := ((forget TopCat.{0}).mapCocone c).ι.naturality WalkingSpan.Hom.fst
            dsimp at hnat
            rw [Category.comp_id] at hnat
            exact congrArg (· ≫ m) hnat.symm
          · exact hm₁
          · exact hm₂)
    have hinj_inl : Function.Injective inl := by
      have hflip : IsColimit pc_set.flip :=
        PushoutCocone.isColimitOfFlip (t := pc_set.flip)
          (IsColimit.ofIsoColimit hpc_set (Cocone.ext (Iso.refl _) (fun j => by
            rcases j with _ | _ | _ <;> rfl)))
      exact Types.pushoutCocone_inr_injective_of_isColimit hflip hg.injective
    have hinj_inr : Function.Injective inr :=
      Types.pushoutCocone_inr_injective_of_isColimit hpc_set hf.injective
    have heq_iff : ∀ a b, inl a = inr b ↔ ∃ z : C, f z = a ∧ g z = b :=
      fun a b => Types.pushoutCocone_inl_eq_inr_iff_of_isColimit hpc_set hf.injective a b
    have hcov : (Set.univ : Set Y) ⊆ Set.range inl ∪ Set.range inr := by
      intro y _
      obtain ⟨j, x, hjx⟩ := Types.jointly_surjective_of_isColimit hc_set y
      rcases j with _ | _ | _
      · left
        refine ⟨f x, ?_⟩
        have h1 : (c.ι.app WalkingSpan.left) (f x) = (c.ι.app WalkingSpan.zero) x :=
          ConcreteCategory.congr_hom (c.ι.naturality WalkingSpan.Hom.fst) x
        exact h1.trans hjx
      · left; exact ⟨x, hjx⟩
      · right; exact ⟨x, hjx⟩
    have hclosed_inl_map : IsClosedMap inl := by
      intro K hK
      rw [← isOpen_compl_iff, TopCat.colimit_isOpen_iff]
      intro j
      rw [Set.preimage_compl, isOpen_compl_iff]
      rcases j with _ | _ | _
      · have hpre : (c.ι.app WalkingSpan.zero) ⁻¹' (inl '' K) = f ⁻¹' K := by
          ext z
          simp only [Set.mem_preimage, Set.mem_image]
          have h1 : (c.ι.app WalkingSpan.zero) z = inl (f z) :=
            (ConcreteCategory.congr_hom (c.ι.naturality WalkingSpan.Hom.fst) z).symm
          rw [h1]
          constructor
          · rintro ⟨a, ha, hae⟩
            have ha' : a = f z := hinj_inl hae
            change f z ∈ K
            rwa [← ha']
          · intro hz
            exact ⟨f z, hz, rfl⟩
        change IsClosed ((c.ι.app WalkingSpan.zero) ⁻¹' (inl '' K))
        rw [hpre]
        exact hK.preimage f.hom.continuous
      · have hpre : inl ⁻¹' (inl '' K) = K := hinj_inl.preimage_image K
        change IsClosed (inl ⁻¹' (inl '' K))
        rw [hpre]
        exact hK
      · have hpre : inr ⁻¹' (inl '' K) = g '' (f ⁻¹' K) := by
          ext b
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · rintro ⟨a, ha, hae⟩
            obtain ⟨z, rfl, rfl⟩ := (heq_iff a b).mp hae
            exact ⟨z, ha, rfl⟩
          · rintro ⟨z, hz, rfl⟩
            exact ⟨f z, hz, (heq_iff (f z) (g z)).mpr ⟨z, rfl, rfl⟩⟩
        change IsClosed (inr ⁻¹' (inl '' K))
        rw [hpre]
        exact hg.isClosedMap _ (hK.preimage f.hom.continuous)
    have hclosed_inr_map : IsClosedMap inr := by
      intro K hK
      rw [← isOpen_compl_iff, TopCat.colimit_isOpen_iff]
      intro j
      rw [Set.preimage_compl, isOpen_compl_iff]
      rcases j with _ | _ | _
      · have hpre : (c.ι.app WalkingSpan.zero) ⁻¹' (inr '' K) = g ⁻¹' K := by
          ext z
          simp only [Set.mem_preimage, Set.mem_image]
          have h1 : (c.ι.app WalkingSpan.zero) z = inr (g z) :=
            (ConcreteCategory.congr_hom (c.ι.naturality WalkingSpan.Hom.snd) z).symm
          rw [h1]
          constructor
          · rintro ⟨b, hb, hbe⟩
            have hb' : b = g z := hinj_inr hbe
            change g z ∈ K
            rwa [← hb']
          · intro hz
            exact ⟨g z, hz, rfl⟩
        change IsClosed ((c.ι.app WalkingSpan.zero) ⁻¹' (inr '' K))
        rw [hpre]
        exact hK.preimage g.hom.continuous
      · have hpre : inl ⁻¹' (inr '' K) = f '' (g ⁻¹' K) := by
          ext a
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · rintro ⟨b, hb, hbe⟩
            obtain ⟨z, rfl, rfl⟩ := (heq_iff a b).mp hbe.symm
            exact ⟨z, hb, rfl⟩
          · rintro ⟨z, hz, rfl⟩
            exact ⟨g z, hz, ((heq_iff (f z) (g z)).mpr ⟨z, rfl, rfl⟩).symm⟩
        change IsClosed (inl ⁻¹' (inr '' K))
        rw [hpre]
        exact hf.isClosedMap _ (hK.preimage g.hom.continuous)
      · have hpre : inr ⁻¹' (inr '' K) = K := hinj_inr.preimage_image K
        change IsClosed (inr ⁻¹' (inr '' K))
        rw [hpre]
        exact hK
    have hemb_inl : IsClosedEmbedding inl :=
      IsClosedEmbedding.of_continuous_injective_isClosedMap inl.hom.continuous hinj_inl hclosed_inl_map
    have hemb_inr : IsClosedEmbedding inr :=
      IsClosedEmbedding.of_continuous_injective_isClosedMap inr.hom.continuous hinj_inr hclosed_inr_map
    have hclosed_inl : IsClosed (Set.range inl) := hemb_inl.isClosed_range
    have hclosed_inr : IsClosed (Set.range inr) := hemb_inr.isClosed_range
    let F := coyoneda.obj (op X)
    have hsplit : ∀ h : X ⟶ Y,
        (∃ hA : X ⟶ A, hA ≫ inl = h) ∨ (∃ hB : X ⟶ B, hB ≫ inr = h) := by
      intro h
      have hsub : (Set.univ : Set X) ⊆ h ⁻¹' Set.range inl ∪ h ⁻¹' Set.range inr := by
        intro x _
        exact hcov (Set.mem_univ (h x))
      have hpir : IsPreirreducible (Set.univ : Set X) := hX.isIrreducible_univ.isPreirreducible
      rw [isPreirreducible_iff_isClosed_union_isClosed] at hpir
      rcases hpir (h ⁻¹' Set.range inl) (h ⁻¹' Set.range inr)
          (hclosed_inl.preimage h.hom.continuous) (hclosed_inr.preimage h.hom.continuous) hsub with
        hL | hR
      · left
        have hr : Set.range h ⊆ Set.range inl := by
          rintro _ ⟨x, rfl⟩
          exact hL (Set.mem_univ x)
        exact (factor_through_isEmbedding inl hemb_inl.isEmbedding h hr).exists
      · right
        have hr : Set.range h ⊆ Set.range inr := by
          rintro _ ⟨x, rfl⟩
          exact hR (Set.mem_univ x)
        exact (factor_through_isEmbedding inr hemb_inr.isEmbedding h hr).exists
    let hdesc_val (s : Cocone (span f g ⋙ F)) (h : X ⟶ Y) : s.pt :=
      if hA : ∃ hA : X ⟶ A, hA ≫ inl = h then
        (s.ι.app WalkingSpan.left) (Classical.choose hA : (span f g ⋙ F).obj WalkingSpan.left)
      else
        (s.ι.app WalkingSpan.right)
          (Classical.choose ((hsplit h).resolve_left hA) : (span f g ⋙ F).obj WalkingSpan.right)
    have hdesc_inl (s : Cocone (span f g ⋙ F)) (hA : X ⟶ A) :
        hdesc_val s (hA ≫ inl) =
          (s.ι.app WalkingSpan.left) (hA : (span f g ⋙ F).obj WalkingSpan.left) := by
      have hex : ∃ hA' : X ⟶ A, hA' ≫ inl = hA ≫ inl := ⟨hA, rfl⟩
      dsimp only [hdesc_val]
      rw [dif_pos hex]
      congr 1
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      apply hinj_inl
      exact ConcreteCategory.congr_hom (Classical.choose_spec hex) x
    have hdesc_inr (s : Cocone (span f g ⋙ F)) (hB : X ⟶ B) :
        hdesc_val s (hB ≫ inr) =
          (s.ι.app WalkingSpan.right) (hB : (span f g ⋙ F).obj WalkingSpan.right) := by
      dsimp only [hdesc_val]
      by_cases hex : ∃ hA : X ⟶ A, hA ≫ inl = hB ≫ inr
      · rw [dif_pos hex]
        let hA := Classical.choose hex
        have hAB : hA ≫ inl = hB ≫ inr := Classical.choose_spec hex
        have hr : Set.range (hA ≫ inl) ⊆ Set.range (f ≫ inl) := by
          rintro _ ⟨x, rfl⟩
          have h1 : inl (hA x) = inr (hB x) := ConcreteCategory.congr_hom hAB x
          obtain ⟨z, hz1, hz2⟩ := (heq_iff (hA x) (hB x)).mp h1
          exact ⟨z, by simp [hz1]⟩
        have hemb_fi : IsEmbedding (f ≫ inl) := hemb_inl.isEmbedding.comp hf.isEmbedding
        obtain ⟨hC, hhC, _⟩ := factor_through_isEmbedding (f ≫ inl) hemb_fi (hA ≫ inl) hr
        have hhCA : hC ≫ f = hA := by
          ext x
          apply hinj_inl
          exact ConcreteCategory.congr_hom hhC x
        have hhCB : hC ≫ g = hB := by
          ext x
          apply hinj_inr
          have h1 : (hC ≫ f ≫ inl) x = (hB ≫ inr) x :=
            ConcreteCategory.congr_hom (hhC.trans hAB) x
          have h2 : (f ≫ inl) (hC x) = (g ≫ inr) (hC x) :=
            ConcreteCategory.congr_hom
              ((c.ι.naturality WalkingSpan.Hom.fst).trans (c.ι.naturality WalkingSpan.Hom.snd).symm)
              (hC x)
          exact h2.symm.trans h1
        change (s.ι.app WalkingSpan.left) (hA : (span f g ⋙ F).obj WalkingSpan.left) =
          (s.ι.app WalkingSpan.right) (hB : (span f g ⋙ F).obj WalkingSpan.right)
        rw [← hhCA, ← hhCB]
        have hs1 := ConcreteCategory.congr_hom (s.ι.naturality WalkingSpan.Hom.fst) hC
        have hs2 := ConcreteCategory.congr_hom (s.ι.naturality WalkingSpan.Hom.snd) hC
        exact hs1.trans hs2.symm
      · rw [dif_neg hex]
        congr 1
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        apply hinj_inr
        exact ConcreteCategory.congr_hom
          (Classical.choose_spec ((hsplit (hB ≫ inr)).resolve_left hex)) x
    refine IsColimit.mk (fun s => TypeCat.ofHom (hdesc_val s)) ?_ ?_
    · intro s j
      rcases j with _ | _ | _
      · ext hC
        change X ⟶ C at hC
        have hn : c.ι.app WalkingSpan.zero = f ≫ inl :=
          (c.ι.naturality WalkingSpan.Hom.fst).symm
        have h1 : (F.mapCocone c).ι.app WalkingSpan.zero hC = hC ≫ f ≫ inl := by
          change F.map (c.ι.app WalkingSpan.zero) hC = _
          rw [hn]
          rfl
        change hdesc_val s ((F.mapCocone c).ι.app WalkingSpan.zero hC) =
          (s.ι.app WalkingSpan.zero) (hC : (span f g ⋙ F).obj WalkingSpan.zero)
        rw [h1, ← Category.assoc, hdesc_inl]
        exact ConcreteCategory.congr_hom (s.ι.naturality WalkingSpan.Hom.fst) hC
      · ext hA
        change X ⟶ A at hA
        exact hdesc_inl s hA
      · ext hB
        change X ⟶ B at hB
        exact hdesc_inr s hB
    · intro s m hm
      ext h
      change X ⟶ Y at h
      rcases hsplit h with ⟨hA, rfl⟩ | ⟨hB, rfl⟩
      · have hm1 := ConcreteCategory.congr_hom (hm WalkingSpan.left) hA
        exact hm1.trans (hdesc_inl s hA).symm
      · have hm2 := ConcreteCategory.congr_hom (hm WalkingSpan.right) hB
        exact hm2.trans (hdesc_inr s hB).symm
  · rintro ⟨hinit, hpush⟩
    have hne : Nonempty X := nonempty_of_preserves_initial X hinit
    refine { isPreirreducible_univ := ?_, toNonempty := hne }
    rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro F₁ F₂ hF₁ hF₂ hcov
    let C : TopCat.{0} := TopCat.of (F₁ ∩ F₂ : Set X)
    let A : TopCat.{0} := TopCat.of F₁
    let B : TopCat.{0} := TopCat.of F₂
    let f : C ⟶ A := TopCat.ofHom ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
    let g : C ⟶ B := TopCat.ofHom ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hf : IsClosedEmbedding f := by
      apply IsClosedEmbedding.of_continuous_injective_isClosedMap f.hom.continuous
      · intro x y hxy
        ext
        exact congrArg (fun z : A => (z : X)) hxy
      · intro K hK
        have hK' : IsClosed (Subtype.val '' K : Set X) :=
          (IsClosed.isClosedEmbedding_subtypeVal (hF₁.inter hF₂)).isClosedMap K hK
        have himg : f '' K = Subtype.val ⁻¹' (Subtype.val '' K) := by
          ext ⟨x, hx⟩
          simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨y, hy, hyx⟩
            exact ⟨y, hy, congrArg (fun z : A => (z : X)) hyx⟩
          · rintro ⟨y, hy, hyx⟩
            exact ⟨y, hy, Subtype.ext hyx⟩
        rw [himg]
        exact hK'.preimage continuous_subtype_val
    have hg : IsClosedEmbedding g := by
      apply IsClosedEmbedding.of_continuous_injective_isClosedMap g.hom.continuous
      · intro x y hxy
        ext
        exact congrArg (fun z : B => (z : X)) hxy
      · intro K hK
        have hK' : IsClosed (Subtype.val '' K : Set X) :=
          (IsClosed.isClosedEmbedding_subtypeVal (hF₁.inter hF₂)).isClosedMap K hK
        have himg : g '' K = Subtype.val ⁻¹' (Subtype.val '' K) := by
          ext ⟨x, hx⟩
          simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨y, hy, hyx⟩
            exact ⟨y, hy, congrArg (fun z : B => (z : X)) hyx⟩
          · rintro ⟨y, hy, hyx⟩
            exact ⟨y, hy, Subtype.ext hyx⟩
        rw [himg]
        exact hK'.preimage continuous_subtype_val
    have hc := closed_union_pushout_isColimit hF₁ hF₂ hcov
    obtain ⟨hcc⟩ := PreservesColimit.preserves (F := coyoneda.obj (op X))
      (self := hpush f g hf hg) hc
    obtain ⟨j, h, hh⟩ := Types.jointly_surjective_of_isColimit hcc (𝟙 X)
    rcases j with _ | _ | _
    · left
      change X ⟶ C at h
      intro x _
      have hx : ((h ≫ f) ≫ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) x = x := by
        have h1 : (h ≫ f ≫ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) = 𝟙 X := hh
        exact ConcreteCategory.congr_hom h1 x
      have hx' : (h x).1 ∈ F₁ := (h x).2.1
      rwa [← hx]
    · left
      change X ⟶ A at h
      intro x _
      have hx : (h x).1 = x := ConcreteCategory.congr_hom hh x
      rw [← hx]
      exact (h x).2
    · right
      change X ⟶ B at h
      intro x _
      have hx : (h x).1 = x := ConcreteCategory.congr_hom hh x
      rw [← hx]
      exact (h x).2

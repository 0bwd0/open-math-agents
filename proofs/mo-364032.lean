import OMAStatements.S_mo_364032
import Mathlib

open CategoryTheory OMA.S_mo_364032

universe u

private lemma kpospHom_ext {X Y : KPoSp.{u}} {f g : KPoSpHom X Y} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f
  cases g
  congr 1
  exact funext h

private lemma kposp_t2Space (X : KPoSp.{u}) : T2Space X.carrier := by
  rw [t2_iff_isClosed_diagonal]
  have hdiag : Set.diagonal X.carrier =
      {p : X.carrier × X.carrier | p.1 ≤ p.2} ∩ {p : X.carrier × X.carrier | p.2 ≤ p.1} := by
    ext ⟨x, y⟩
    simp [Set.mem_diagonal_iff, le_antisymm_iff]
  rw [hdiag]
  exact isClosed_le_prod.inter isClosed_le_prod'

private def mkDiscreteKPoSp (α : Type u) [TopologicalSpace α] [CompactSpace α] [T2Space α] :
    KPoSp.{u} :=
  let po : PartialOrder α :=
    { le := (· = ·)
      lt := fun _ _ => False
      le_refl := fun _ => rfl
      le_trans := fun _ _ _ h1 h2 => h1.trans h2
      lt_iff_le_not_ge := fun _ _ => ⟨False.elim, fun ⟨h1, h2⟩ => h2 h1.symm⟩
      le_antisymm := fun _ _ h _ => h }
  { carrier := α
    topologicalSpace := inferInstance
    compactSpace := inferInstance
    partialOrder := po
    orderClosedTopology := @OrderClosedTopology.mk α _ po.toPreorder (isClosed_diagonal (X := α)) }

private lemma epi_of_surjective {Y Z : KPoSp.{u}} (e : Y ⟶ Z)
    (he : Function.Surjective e.toFun) : Epi e := by
  refine ⟨fun {W} g h hgh => kpospHom_ext fun z => ?_⟩
  obtain ⟨y, rfl⟩ := he z
  exact congrFun (congrArg KPoSpHom.toFun hgh) y

private def amalgamSetoid {Z : Type u} (K : Set Z) : Setoid (Z × Bool) where
  r p q := p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1 ∈ K)
  iseqv :=
    ⟨fun _ => ⟨rfl, Or.inl rfl⟩,
     fun h => ⟨h.1.symm, h.2.imp Eq.symm (fun hk => h.1 ▸ hk)⟩,
     fun h1 h2 => ⟨h1.1.trans h2.1, by
       rcases h1.2 with h12 | h1K
       · rcases h2.2 with h22 | h2K
         · exact Or.inl (h12.trans h22)
         · exact Or.inr (by rwa [h1.1])
       · exact Or.inr h1K⟩⟩

private def amalgamRel {Z : Type u} [PartialOrder Z] (K : Set Z) (p q : Z × Bool) : Prop :=
  (p.2 = q.2 ∧ p.1 ≤ q.1) ∨ (∃ k ∈ K, p.1 ≤ k ∧ k ≤ q.1)

private lemma amalgamRel_respect {Z : Type u} [PartialOrder Z] (K : Set Z)
    {p₁ p₂ q₁ q₂ : Z × Bool}
    (hp : (amalgamSetoid K).r p₁ p₂) (hq : (amalgamSetoid K).r q₁ q₂) :
    amalgamRel K p₁ q₁ = amalgamRel K p₂ q₂ := by
  have fwd : ∀ {a₁ a₂ b₁ b₂ : Z × Bool},
      (amalgamSetoid K).r a₁ a₂ → (amalgamSetoid K).r b₁ b₂ →
      amalgamRel K a₁ b₁ → amalgamRel K a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb h
    rcases h with ⟨h2, hle⟩ | ⟨k, hk, h1, h2⟩
    · rcases ha.2 with ha2 | haK
      · rcases hb.2 with hb2 | hbK
        · exact Or.inl ⟨ha2.symm.trans (h2.trans hb2), by rwa [← ha.1, ← hb.1]⟩
        · exact Or.inr ⟨b₁.1, hbK, by rwa [← ha.1], by rw [← hb.1]⟩
      · exact Or.inr ⟨a₁.1, haK, by rw [← ha.1], by rwa [← hb.1]⟩
    · exact Or.inr ⟨k, hk, by rwa [← ha.1], by rwa [← hb.1]⟩
  exact propext ⟨fwd hp hq, fwd ((amalgamSetoid K).iseqv.symm hp) ((amalgamSetoid K).iseqv.symm hq)⟩

private lemma surjective_of_epi {Y Z : KPoSp.{u}} (e : Y ⟶ Z) [Epi e] :
    Function.Surjective e.toFun := by
  have : T2Space Z.carrier := kposp_t2Space Z
  let K : Set Z.carrier := Set.range e.toFun
  have hK_compact : IsCompact K := isCompact_range e.continuous_toFun
  have hK_closed : IsClosed K := hK_compact.isClosed
  let s : Setoid (Z.carrier × Bool) := amalgamSetoid K
  let W : Type u := Quotient s
  let topW : TopologicalSpace W := instTopologicalSpaceQuotient
  have hW_compact : CompactSpace W := by
    have hcomp : IsCompact (Set.univ : Set W) := by
      rw [← Set.range_eq_univ.mpr Quotient.exists_rep]
      exact isCompact_range continuous_quotient_mk'
    exact ⟨hcomp⟩
  have hW_t2 : T2Space W := by
    refine ⟨fun x y hxy => ?_⟩
    obtain ⟨⟨z₁, b₁⟩, rfl⟩ := Quotient.exists_rep x
    obtain ⟨⟨z₂, b₂⟩, rfl⟩ := Quotient.exists_rep y
    by_cases hz : z₁ = z₂
    · subst hz
      have hK1 : z₁ ∉ K := fun hK1 => hxy (Quotient.sound ⟨rfl, Or.inr hK1⟩)
      have hb : b₁ ≠ b₂ := fun hb => hxy (Quotient.sound ⟨rfl, Or.inl hb⟩)
      let P (b : Bool) : W → Prop :=
        Quotient.lift (fun p => p.1 ∉ K ∧ p.2 = b) fun p q hpq => propext <| by
          constructor
          · rintro ⟨hpK, hpb⟩
            refine ⟨by rwa [← hpq.1], ?_⟩
            rcases hpq.2 with h2 | hK'
            · exact h2.symm.trans hpb
            · exact absurd hK' hpK
          · rintro ⟨hqK, hqb⟩
            refine ⟨by rwa [hpq.1], ?_⟩
            rcases hpq.2 with h2 | hK'
            · exact h2.trans hqb
            · exact absurd (by rwa [← hpq.1]) hqK
      have hP_open : ∀ b, IsOpen {w : W | P b w} := fun b => by
        rw [isOpen_coinduced]
        have heq : Quotient.mk' ⁻¹' {w : W | P b w} = Kᶜ ×ˢ {b} := by
          ext ⟨z, c⟩
          rfl
        rw [heq]
        exact hK_closed.isOpen_compl.prod (isOpen_discrete _)
      refine ⟨{w | P b₁ w}, {w | P b₂ w}, hP_open b₁, hP_open b₂, ⟨hK1, rfl⟩, ⟨hK1, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      intro w hw1 hw2
      obtain ⟨p, rfl⟩ := Quotient.exists_rep w
      exact hb (hw1.2.symm.trans hw2.2)
    · obtain ⟨U₁, U₂, hU₁, hU₂, hz₁, hz₂, hdisj⟩ := t2_separation hz
      let P (U : Set Z.carrier) : W → Prop :=
        Quotient.lift (fun p => p.1 ∈ U) fun p q hpq => by simp [hpq.1]
      have hP_open : ∀ U, IsOpen U → IsOpen {w : W | P U w} := fun U hU => by
        rw [isOpen_coinduced]
        exact hU.preimage continuous_fst
      refine ⟨{w | P U₁ w}, {w | P U₂ w}, hP_open U₁ hU₁, hP_open U₂ hU₂, hz₁, hz₂, ?_⟩
      rw [Set.disjoint_left]
      intro w hw1 hw2
      obtain ⟨p, rfl⟩ := Quotient.exists_rep w
      exact Set.disjoint_left.mp hdisj hw1 hw2
  let leW : W → W → Prop :=
    Quotient.lift₂ (amalgamRel K) fun _ _ _ _ hp hq => amalgamRel_respect K hp hq
  let poW : PartialOrder W :=
    { le := leW
      lt := fun a b => leW a b ∧ ¬ leW b a
      le_refl := fun x => by
        obtain ⟨p, rfl⟩ := Quotient.exists_rep x
        exact Or.inl ⟨rfl, le_rfl⟩
      le_trans := fun x y z hxy hyz => by
        obtain ⟨p, rfl⟩ := Quotient.exists_rep x
        obtain ⟨q, rfl⟩ := Quotient.exists_rep y
        obtain ⟨r, rfl⟩ := Quotient.exists_rep z
        rcases hxy with ⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩
        · rcases hyz with ⟨h3, h4⟩ | ⟨k, hk, h3, h4⟩
          · exact Or.inl ⟨h1.trans h3, h2.trans h4⟩
          · exact Or.inr ⟨k, hk, h2.trans h3, h4⟩
        · rcases hyz with ⟨_, h4⟩ | ⟨k', _, h3, h4⟩
          · exact Or.inr ⟨k, hk, h1, h2.trans h4⟩
          · exact Or.inr ⟨k, hk, h1, h2.trans (h3.trans h4)⟩
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := fun x y hxy hyx => by
        obtain ⟨p, rfl⟩ := Quotient.exists_rep x
        obtain ⟨q, rfl⟩ := Quotient.exists_rep y
        have hpq : p.1 ≤ q.1 := by
          rcases hxy with ⟨_, h⟩ | ⟨k, _, h1, h2⟩
          · exact h
          · exact h1.trans h2
        have hqp : q.1 ≤ p.1 := by
          rcases hyx with ⟨_, h⟩ | ⟨k, _, h1, h2⟩
          · exact h
          · exact h1.trans h2
        have heq : p.1 = q.1 := le_antisymm hpq hqp
        apply Quotient.sound
        refine ⟨heq, ?_⟩
        rcases hxy with ⟨h2, _⟩ | ⟨k, hk, h1, h2⟩
        · exact Or.inl h2
        · have hk_eq : p.1 = k := le_antisymm h1 (heq ▸ h2)
          exact Or.inr (hk_eq ▸ hk) }
  have hW_closed : @OrderClosedTopology W topW poW.toPreorder := by
    refine @OrderClosedTopology.mk W topW poW.toPreorder ?_
    let S₁ : Set ((Z.carrier × Bool) × (Z.carrier × Bool)) :=
      {pq | pq.1.2 = pq.2.2 ∧ pq.1.1 ≤ pq.2.1}
    let S₂ : Set ((Z.carrier × Bool) × (Z.carrier × Bool)) :=
      {pq | ∃ k ∈ K, pq.1.1 ≤ k ∧ k ≤ pq.2.1}
    have hS₁ : IsClosed S₁ :=
      (isClosed_eq (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)).inter
        (isClosed_le (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd))
    have hS₂ : IsClosed S₂ := by
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
      let T : Set (((Z.carrier × Bool) × (Z.carrier × Bool)) × K) :=
        {x | x.1.1.1 ≤ x.2.1 ∧ x.2.1 ≤ x.1.2.1}
      have hT : IsClosed T :=
        (isClosed_le (continuous_fst.comp (continuous_fst.comp continuous_fst))
            (continuous_subtype_val.comp continuous_snd)).inter
          (isClosed_le (continuous_subtype_val.comp continuous_snd)
            (continuous_fst.comp (continuous_snd.comp continuous_fst)))
      have hS₂_eq : S₂ = Prod.fst '' T := by
        ext pq
        constructor
        · rintro ⟨k, hk, h1, h2⟩
          exact ⟨⟨pq, ⟨k, hk⟩⟩, ⟨h1, h2⟩, rfl⟩
        · rintro ⟨⟨_, ⟨k, hk⟩⟩, ⟨h1, h2⟩, rfl⟩
          exact ⟨k, hk, h1, h2⟩
      rw [hS₂_eq]
      exact (hT.isCompact.image continuous_fst).isClosed
    have hR_compact : IsCompact (S₁ ∪ S₂) := (hS₁.union hS₂).isCompact
    have himg : {w : W × W | leW w.1 w.2} =
        Prod.map (Quotient.mk s) (Quotient.mk s) '' (S₁ ∪ S₂) := by
      ext ⟨x, y⟩
      obtain ⟨p, rfl⟩ := Quotient.exists_rep x
      obtain ⟨q, rfl⟩ := Quotient.exists_rep y
      constructor
      · intro h
        exact ⟨⟨p, q⟩, h, rfl⟩
      · rintro ⟨⟨p', q'⟩, h, hEq⟩
        have hp' : Quotient.mk s p' = Quotient.mk s p := congrArg Prod.fst hEq
        have hq' : Quotient.mk s q' = Quotient.mk s q := congrArg Prod.snd hEq
        change leW (Quotient.mk s p) (Quotient.mk s q)
        rw [← hp', ← hq']
        exact h
    change IsClosed {w : W × W | leW w.1 w.2}
    rw [himg]
    exact (hR_compact.image (continuous_quotient_mk'.prodMap continuous_quotient_mk')).isClosed
  let Wobj : KPoSp.{u} := ⟨W, topW, hW_compact, poW, hW_closed⟩
  let g : Z ⟶ Wobj :=
    ⟨fun z => Quotient.mk s (z, false),
     continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const),
     fun _ _ h => Or.inl ⟨rfl, h⟩⟩
  let h : Z ⟶ Wobj :=
    ⟨fun z => Quotient.mk s (z, true),
     continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const),
     fun _ _ h => Or.inl ⟨rfl, h⟩⟩
  have hegh : e ≫ g = e ≫ h := kpospHom_ext fun y =>
    Quotient.sound ⟨rfl, Or.inr ⟨y, rfl⟩⟩
  have hgh : g = h := (cancel_epi e).mp hegh
  intro z
  have hz : g.toFun z = h.toFun z := congrFun (congrArg KPoSpHom.toFun hgh) z
  have hrel : s.r (z, false) (z, true) := Quotient.exact hz
  rcases hrel.2 with hft | hzK
  · exact absurd hft Bool.false_ne_true
  · exact hzK

theorem OMA.solution : type_of% @OMA.S_mo_364032.main := by
  intro X
  have : T2Space X.carrier := kposp_t2Space X
  constructor
  · intro hP
    have hdisc : ∀ x y : X.carrier, x ≤ y → x = y := by
      let Xd := mkDiscreteKPoSp X.carrier
      let e : Xd ⟶ X := ⟨id, continuous_id, fun _ _ h => le_of_eq h⟩
      have : Epi e := epi_of_surjective e Function.surjective_id
      obtain ⟨s, hs⟩ := hP.factors (𝟙 X) e
      intro x y hxy
      have hsx : ∀ a : X.carrier, s.toFun a = a := fun a =>
        congrFun (congrArg KPoSpHom.toFun hs) a
      have hle : s.toFun x = s.toFun y := s.monotone_toFun hxy
      rwa [hsx x, hsx y] at hle
    refine ⟨?_, hdisc⟩
    apply CompactT2.Projective.extremallyDisconnected
    intro Y Z _ _ _ _ _ _ f e hf he he_surj
    let Yd := mkDiscreteKPoSp Y
    let Zd := mkDiscreteKPoSp Z
    let fHom : X ⟶ Zd := ⟨f, hf, fun _ _ h => congrArg f (hdisc _ _ h)⟩
    let eHom : Yd ⟶ Zd := ⟨e, he, fun _ _ h => congrArg e h⟩
    have : Epi eHom := epi_of_surjective eHom he_surj
    obtain ⟨g, hg⟩ := hP.factors fHom eHom
    exact ⟨g.toFun, g.continuous_toFun, congrArg KPoSpHom.toFun hg⟩
  · rintro ⟨hED, hdisc⟩
    refine ⟨fun {Y Z} f e _ => ?_⟩
    have : T2Space Y.carrier := kposp_t2Space Y
    have : T2Space Z.carrier := kposp_t2Space Z
    have he_surj : Function.Surjective e.toFun := surjective_of_epi e
    have hproj : CompactT2.Projective X.carrier :=
      CompactT2.ExtremallyDisconnected.projective
    obtain ⟨g, hg_cont, hg_eq⟩ :=
      hproj f.continuous_toFun e.continuous_toFun he_surj
    refine ⟨⟨g, hg_cont, fun x y hxy => by rw [hdisc x y hxy]⟩, ?_⟩
    exact kpospHom_ext fun x => congrFun hg_eq x

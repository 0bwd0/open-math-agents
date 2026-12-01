import OMAStatements.S_mo_474055
import Mathlib

open OMA.S_mo_474055
open scoped Topology

private lemma quotient_isClosedMap_of_isClosed {K : Type} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (s : Setoid K)
    (hs : IsClosed {p : K × K | s.r p.1 p.2}) :
    IsClosedMap (Quotient.mk s) := by
  intro F hF
  rw [isClosed_coinduced]
  have heq : Quotient.mk' ⁻¹' (Quotient.mk s '' F) =
      Prod.snd '' ({p : K × K | s.r p.1 p.2} ∩ (F ×ˢ Set.univ)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_univ, and_true]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨(x, y), ⟨Quotient.exact hxy, hx⟩, rfl⟩
    · rintro ⟨p, ⟨hr, hx⟩, rfl⟩
      exact ⟨p.1, hx, Quotient.sound hr⟩
  rw [heq]
  have hc : IsCompact ({p : K × K | s.r p.1 p.2} ∩ (F ×ˢ Set.univ)) :=
    (hs.inter (hF.prod isClosed_univ)).isCompact
  exact (hc.image continuous_snd).isClosed

private lemma quotient_t2Space_of_isClosed {K : Type} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (s : Setoid K)
    (hs : IsClosed {p : K × K | s.r p.1 p.2}) :
    T2Space (Quotient s) := by
  have hclosed := quotient_isClosedMap_of_isClosed s hs
  refine ⟨fun {q₁ q₂} hne => ?_⟩
  induction q₁, q₂ using Quotient.inductionOn₂ with
  | h x y =>
    let A : Set K := {z : K | s.r x z}
    let B : Set K := {z : K | s.r y z}
    have hA : IsClosed A := hs.preimage (continuous_const.prodMk continuous_id)
    have hB : IsClosed B := hs.preimage (continuous_const.prodMk continuous_id)
    have hAB : Disjoint A B := by
      rw [Set.disjoint_iff]
      intro z ⟨hzA, hzB⟩
      exact hne (Quotient.sound (s.trans hzA (s.symm hzB)))
    have hsep : Disjoint (𝓝ˢ A) (𝓝ˢ B) :=
      separatedNhds_iff_disjoint.mp (SeparatedNhds.of_isCompact_isCompact hA.isCompact hB.isCompact hAB)
    obtain ⟨U₀, hU₀, V₀, hV₀, hUV₀⟩ := Filter.disjoint_iff.mp hsep
    obtain ⟨U, hUo, hAU, hUU₀⟩ := mem_nhdsSet_iff_exists.mp hU₀
    obtain ⟨V, hVo, hBV, hVV₀⟩ := mem_nhdsSet_iff_exists.mp hV₀
    have hUV : Disjoint U V := hUV₀.mono hUU₀ hVV₀
    refine ⟨(Quotient.mk s '' Uᶜ)ᶜ, (Quotient.mk s '' Vᶜ)ᶜ, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hclosed Uᶜ hUo.isClosed_compl).isOpen_compl
    · exact (hclosed Vᶜ hVo.isClosed_compl).isOpen_compl
    · intro hx
      obtain ⟨z, hzU, hzx⟩ := hx
      exact hzU (hAU (s.symm (Quotient.exact hzx)))
    · intro hy
      obtain ⟨z, hzV, hzy⟩ := hy
      exact hzV (hBV (s.symm (Quotient.exact hzy)))
    · rw [Set.disjoint_iff]
      intro q ⟨hqU, hqV⟩
      obtain ⟨z, rfl⟩ := Quotient.exists_rep q
      have hzU : z ∈ U := by_contra fun h => hqU ⟨z, h, rfl⟩
      have hzV : z ∈ V := by_contra fun h => hqV ⟨z, h, rfl⟩
      exact Set.disjoint_iff.mp hUV ⟨hzU, hzV⟩

theorem OMA.solution : type_of% @OMA.S_mo_474055.main := by
  intro X _ _ P _
  constructor
  · rintro ⟨R, hTrans, hRclosed, ⟨e⟩⟩
    let K : Set X := {x : X | R x x}
    have hK : IsClosed K := hRclosed.preimage (continuous_id.prodMk continuous_id)
    have hKcomp : CompactSpace {x : X // R x x} := isCompact_iff_compactSpace.mp hK.isCompact
    let s := diagSetoid R hTrans
    let _ : PartialOrder (Quotient s) := quotientPoset R hTrans
    have hsClosed : IsClosed {p : {x : X // R x x} × {x : X // R x x} | s.r p.1 p.2} := by
      have h1 : IsClosed {p : {x : X // R x x} × {x : X // R x x} | R p.1.1 p.2.1} :=
        hRclosed.preimage (continuous_subtype_val.prodMap continuous_subtype_val)
      have h2 : IsClosed {p : {x : X // R x x} × {x : X // R x x} | R p.2.1 p.1.1} :=
        hRclosed.preimage ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))
      exact h1.inter h2
    have hQcomp : CompactSpace (Quotient s) :=
      ⟨by rw [← Set.range_eq_univ.mpr Quotient.mk'_surjective]
          exact isCompact_range continuous_quotient_mk'⟩
    have hQt2 : T2Space (Quotient s) := quotient_t2Space_of_isClosed s hsClosed
    have hleQ : IsClosed {q : Quotient s × Quotient s | q.1 ≤ q.2} := by
      have himg : {q : Quotient s × Quotient s | q.1 ≤ q.2} =
          (Prod.map (Quotient.mk s) (Quotient.mk s)) ''
            {p : {x : X // R x x} × {x : X // R x x} | R p.1.1 p.2.1} := by
        ext ⟨q₁, q₂⟩
        simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
        constructor
        · intro hq
          obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
          obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
          exact ⟨x, y, hq, rfl, rfl⟩
        · rintro ⟨x, y, hxy, rfl, rfl⟩
          exact hxy
      rw [himg]
      have hR_K : IsClosed {p : {x : X // R x x} × {x : X // R x x} | R p.1.1 p.2.1} :=
        hRclosed.preimage (continuous_subtype_val.prodMap continuous_subtype_val)
      have hmap : IsClosedMap (Prod.map (Quotient.mk s) (Quotient.mk s)) :=
        (continuous_quotient_mk'.prodMap continuous_quotient_mk').isClosedMap
      exact hmap _ hR_K
    let τ : TopologicalSpace P :=
      TopologicalSpace.induced e (inferInstanceAs (TopologicalSpace (Quotient s)))
    letI : TopologicalSpace P := τ
    have he_cont : Continuous e := continuous_induced_dom
    have hes_cont : Continuous e.symm := by
      rw [continuous_def]
      intro U hU
      rw [isOpen_induced_iff] at hU
      obtain ⟨V, hVo, rfl⟩ := hU
      have : e.symm ⁻¹' (e ⁻¹' V) = V := by
        ext q
        simp
      rw [this]
      exact hVo
    have hPcomp : CompactSpace P :=
      ⟨by rw [← Set.range_eq_univ.mpr e.symm.surjective]
          exact isCompact_range hes_cont⟩
    have hPt2 : T2Space P := by
      refine ⟨fun {a b} hab => ?_⟩
      obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ := hQt2.t2 (e.injective.ne hab)
      exact ⟨e ⁻¹' U, e ⁻¹' V, hUo.preimage he_cont, hVo.preimage he_cont, haU, hbV,
        hUV.preimage e⟩
    refine ⟨τ, hPcomp, hPt2, ?_, K, hK, fun x => e.symm (Quotient.mk s x), ?_, ?_⟩
    · have hpre : {p : P × P | p.1 ≤ p.2} =
          (Prod.map e e) ⁻¹' {q : Quotient s × Quotient s | q.1 ≤ q.2} := by
        ext ⟨a, b⟩
        exact e.map_rel_iff.symm
      rw [hpre]
      exact hleQ.preimage (he_cont.prodMap he_cont)
    · exact hes_cont.comp (@continuous_quotient_mk' {x : X // R x x} inferInstance s)
    · exact e.symm.surjective.comp (@Quotient.mk'_surjective {x : X // R x x} s)
  · rintro ⟨τ, hComp, hT2, hle, K, hK, f, hf_cont, hf_surj⟩
    letI : TopologicalSpace P := τ
    let R : X → X → Prop := fun x y => ∃ (hx : x ∈ K) (hy : y ∈ K), f ⟨x, hx⟩ ≤ f ⟨y, hy⟩
    have hTrans : ∀ x y z, R x y → R y z → R x z := by
      rintro x y z ⟨hx, hy, hxy⟩ ⟨_, hz, hyz⟩
      exact ⟨hx, hz, le_trans hxy hyz⟩
    have hRclosed : IsClosed {p : X × X | R p.1 p.2} := by
      have hKcomp : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
      have hsub : IsClosed {p : K × K | f p.1 ≤ f p.2} :=
        hle.preimage (hf_cont.prodMap hf_cont)
      have himg : {p : X × X | R p.1 p.2} =
          (Prod.map Subtype.val Subtype.val) '' {p : K × K | f p.1 ≤ f p.2} := by
        ext ⟨x, y⟩
        simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq,
          Subtype.exists, R]
        constructor
        · rintro ⟨hx, hy, hxy⟩
          exact ⟨x, hx, y, hy, hxy, rfl, rfl⟩
        · rintro ⟨x', hx', y', hy', hxy, rfl, rfl⟩
          exact ⟨hx', hy', hxy⟩
      rw [himg]
      exact (continuous_subtype_val.prodMap continuous_subtype_val).isClosedMap _ hsub
    refine ⟨R, hTrans, hRclosed, ⟨?_⟩⟩
    letI := quotientPoset R hTrans
    let g : {x : X // R x x} → P := fun x => f ⟨x.1, x.2.1⟩
    have hg_resp : ∀ x y : {x : X // R x x},
        (diagSetoid R hTrans).r x y → g x = g y := by
      intro x y ⟨hxy, hyx⟩
      obtain ⟨_, _, h1⟩ := hxy
      obtain ⟨_, _, h2⟩ := hyx
      exact le_antisymm h1 h2
    let toP : Quotient (diagSetoid R hTrans) → P := Quotient.lift g hg_resp
    have htoP_inj : Function.Injective toP := by
      intro q₁ q₂ h
      induction q₁, q₂ using Quotient.inductionOn₂ with
      | h x y =>
        apply Quotient.sound
        change R x.1 y.1 ∧ R y.1 x.1
        have h' : f ⟨x.1, x.2.1⟩ = f ⟨y.1, y.2.1⟩ := h
        exact ⟨⟨x.2.1, y.2.1, le_of_eq h'⟩, ⟨y.2.1, x.2.1, le_of_eq h'.symm⟩⟩
    have htoP_surj : Function.Surjective toP := by
      intro p
      obtain ⟨⟨x, hx⟩, rfl⟩ := hf_surj p
      have hxx : R x x := ⟨hx, hx, le_rfl⟩
      exact ⟨Quotient.mk (diagSetoid R hTrans) ⟨x, hxx⟩, rfl⟩
    let eqv : Quotient (diagSetoid R hTrans) ≃ P := Equiv.ofBijective toP ⟨htoP_inj, htoP_surj⟩
    refine OrderIso.symm
      { toEquiv := eqv
        map_rel_iff' := by
          intro q₁ q₂
          induction q₁, q₂ using Quotient.inductionOn₂ with
          | h x y =>
            change f ⟨x.1, x.2.1⟩ ≤ f ⟨y.1, y.2.1⟩ ↔ R x.1 y.1
            constructor
            · intro hxy
              exact ⟨x.2.1, y.2.1, hxy⟩
            · rintro ⟨_, _, hxy⟩
              exact hxy }

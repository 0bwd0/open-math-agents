import OMAStatements.S_mo_343762
import Mathlib

open OMA.S_mo_343762

private theorem single {Y : Type*} {p q : I → Y} (hq : Regular q)
    {R : I → I → Prop} (onto : ∀ t, ∃ s, R s t)
    (eqv : ∀ s t, R s t → p s = q t)
    (ord : ∀ a b c d, R a b → R c d → a < c → b ≤ d)
    {s b d : I} (hb : R s b) (hd : R s d) : ¬ b < d := by
  intro h
  obtain ⟨u, hu, hne⟩ := hq b d h
  obtain ⟨v, hv⟩ := onto u
  rcases lt_trichotomy v s with hvs | rfl | hsv
  · have he := le_antisymm (ord v u s b hv hb hvs) hu.1
    exact hne (congrArg q he)
  · exact hne ((eqv v u hv).symm.trans (eqv v b hb))
  · have he := le_antisymm hu.2 (ord s d v u hd hv hsv)
    exact hne ((congrArg q he).trans ((eqv s d hd).symm.trans (eqv s b hb)))

theorem OMA.solution : type_of% @OMA.S_mo_343762.main := by
  classical
  intro Y _ _ p q hp hq h0 h1
  constructor
  · intro pi qi hr
    let P := (hp.isClosedEmbedding pi).isEmbedding.toHomeomorph
    let Q := (hq.isClosedEmbedding qi).isEmbedding.toHomeomorph
    let C := Homeomorph.setCongr hr
    let e := (P.trans C).trans Q.symm
    have he (s : I) : p s = q (e s) := by
      have h := Q.apply_symm_apply (C (P s))
      exact (congrArg Subtype.val h).symm
    exact ⟨e, qi ((he 0).symm.trans h0), qi ((he 1).symm.trans h1), he⟩
  · intro rp rq
    constructor
    · rintro ⟨R, ht, ho, he, hm⟩
      choose f hf using ht
      have uniq {s t : I} (h : R s t) : f s = t := by
        exact le_antisymm (le_of_not_gt (single rq ho he hm h (hf s)))
          (le_of_not_gt (single rq ho he hm (hf s) h))
      have mono : Monotone f := by
        intro s t h
        rcases h.eq_or_lt with rfl | h
        · rfl
        · exact hm s _ t _ (hf s) (hf t) h
      have strict : StrictMono f := by
        intro s t h
        refine lt_of_le_of_ne (mono h.le) ?_
        intro hab
        obtain ⟨u, hu, hn⟩ := rp s t h
        have hh : f u = f s := le_antisymm ((mono hu.2).trans hab.ge) (mono hu.1)
        exact hn ((he u _ (hf u)).trans ((congrArg q hh).trans (he s _ (hf s)).symm))
      have surj : Function.Surjective f := by
        intro t
        obtain ⟨s, hs⟩ := ho t
        exact ⟨s, uniq hs⟩
      exact ⟨(strict.orderIsoOfSurjective f surj).toHomeomorph, strict, fun s => he s _ (hf s)⟩
    · rintro ⟨e, hm, he⟩
      refine ⟨fun s t => e s = t, fun s => ⟨_, rfl⟩, e.surjective, ?_, ?_⟩
      · rintro s _ rfl
        exact he s
      · rintro a _ c _ rfl rfl hac
        exact (hm hac).le

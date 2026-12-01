import OMAStatements.S_mo_372794
import Mathlib

open Set TopologicalSpace MeasureTheory OMA.S_mo_372794

private abbrev X := Baire × Baire

private lemma closedProj {s : Set Baire} (hs : MeasurableSet s) (hne : s.Nonempty) :
    ∃ C : Set X, IsClosed C ∧ Prod.fst '' C = s := by
  obtain ⟨β, t, hP, f, hf, hr⟩ := analyticSet_iff_exists_polishSpace_range.mp hs.analyticSet
  have : Nonempty β := by
    rw [← hr] at hne
    obtain ⟨_,b,_⟩ := hne
    exact ⟨b⟩
  obtain ⟨g, hg, hgs⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  let k : Baire → Baire := fun z => f (g z)
  have hk : Continuous k := hf.comp hg
  refine ⟨{p | p.1 = k p.2}, isClosed_eq continuous_fst (hk.comp continuous_snd), ?_⟩
  rw [← hr]
  ext x
  constructor
  · rintro ⟨⟨a,b⟩, hab, rfl⟩
    exact ⟨g b, hab.symm⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨y,rfl⟩ := hgs b
    exact ⟨(f (g y),y), rfl, rfl⟩

private lemma projMem (x : Baire) (D : Set X) : x ∈ Prod.fst '' D ↔ ∃ y, (x,y) ∈ D := by
  constructor
  · rintro ⟨⟨a,y⟩,h,rfl⟩
    exact ⟨y,h⟩
  · rintro ⟨y,h⟩
    exact ⟨(_,y),h,rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_372794.main := by
  classical
  let b := countableBasis X
  have hb : IsTopologicalBasis b := isBasis_countableBasis X
  let : Encodable b := (countable_countableBasis X).toEncodable
  let D : Set X := {p | ∀ v : b, p.1 (Encodable.encode v) = 0 ∨ p ∉ v.val}
  have hd : IsClosed D := by
    rw [show D = ⋂ v : b, {p : X | p.1 (Encodable.encode v) = 0} ∪ (v.val)ᶜ by
      ext p
      simp [D]]
    apply isClosed_iInter
    intro v
    exact (isClosed_eq ((continuous_apply _).comp continuous_fst) continuous_const).union
      (hb.isOpen v.property).isClosed_compl
  refine ⟨D, hd, ?_⟩
  intro hm
  let s := (Prod.fst '' D)ᶜ
  have hrep : ∃ C : Set X, IsClosed C ∧ Prod.fst '' C = s := by
    rcases s.eq_empty_or_nonempty with he | hn
    · exact ⟨∅, isClosed_empty, by simp [he]⟩
    · exact closedProj hm.compl hn
  obtain ⟨C,hC,hr⟩ := hrep
  let a : Baire := fun n => if ∃ v : b, Encodable.encode v = n ∧ v.val ⊆ Cᶜ then 1 else 0
  have ha (y : Baire) : (a,y) ∈ D ↔ (a,y) ∈ C := by
    constructor
    · intro h
      by_contra hc
      obtain ⟨v,hv,hp,hsub⟩ := hb.exists_subset_of_mem_open hc hC.isOpen_compl
      let w : b := ⟨v,hv⟩
      have hw : a (Encodable.encode w) = 1 := if_pos ⟨w, rfl, hsub⟩
      rcases h w with hz | hh
      · exact Nat.one_ne_zero (hw.symm.trans hz)
      · exact hh hp
    · intro hc v
      by_cases H : ∃ w : b, Encodable.encode w = Encodable.encode v ∧ w.val ⊆ Cᶜ
      · obtain ⟨w,hw,hsub⟩ := H
        obtain rfl := Encodable.encode_injective hw
        exact Or.inr (fun hp => hsub hp hc)
      · exact Or.inl (if_neg H)
  have he : a ∈ Prod.fst '' D ↔ a ∈ Prod.fst '' C := by
    rw [projMem,projMem]
    exact exists_congr ha
  rw [hr] at he
  exact iff_not_self he

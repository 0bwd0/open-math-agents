import OMAStatements.S_mo_470520
import Mathlib
open Set MeasureTheory OMA.S_mo_470520
open scoped ENNReal
private def cell {P : Type*} [SemilatticeInf P] (p : P) (qs : List P) : Set P :=
  {x | x ≤ p ∧ ∀ q ∈ qs, ¬ x ≤ q}
private theorem cellMeas {P : Type*} [SemilatticeInf P] [MeasurableSpace P]
    (h : ∀ p : P, MeasurableSet (Iic p)) (p : P) (qs : List P) : MeasurableSet (cell p qs) := by
  induction qs with
  | nil => simpa [cell, Iic] using h p
  | cons q qs ih =>
    have he : cell p (q :: qs) = cell p qs \ Iic q := by ext x; simp [cell]; tauto
    rw [he]; exact ih.diff (h q)
private theorem calcRes {P : Type*} [SemilatticeInf P] [MeasurableSpace P]
    (h : ∀ p : P, MeasurableSet (Iic p)) (μ : Measure P) [IsProbabilityMeasure μ]
    (p : P) (qs : List P) : OMA.S_mo_470520.residual (fun x => μ (Iic x)) p qs = μ (cell p qs) := by
  induction qs generalizing p with
  | nil => simp [cell, OMA.S_mo_470520.residual, Iic]
  | cons q qs ih =>
    have he : cell p (q :: qs) = cell p qs \ cell (p ⊓ q) qs := by ext x; simp [cell, le_inf_iff]; tauto
    have hs : cell (p ⊓ q) qs ⊆ cell p qs := fun x hx => ⟨le_trans hx.1 inf_le_left, hx.2⟩
    rw [OMA.S_mo_470520.residual, ih, ih, he, measure_diff hs (cellMeas h _ _).nullMeasurableSet (measure_ne_top _ _)]
private theorem cellInter {P : Type*} [SemilatticeInf P] (p : P) :
    (⋂ qs : List {q : P // q < p}, cell p (qs.map Subtype.val)) = {p} := by
  ext x
  simp only [mem_iInter, mem_singleton_iff]
  constructor
  · intro hx
    have hp := (hx []).1
    by_contra hn
    let q : {q : P // q < p} := ⟨x, lt_of_le_of_ne hp hn⟩
    exact (hx [q]).2 x (by simp [q]) le_rfl
  · rintro rfl qs
    refine ⟨le_rfl, ?_⟩
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact not_le_of_gt y.property
private theorem calcAtom {P : Type*} [SemilatticeInf P] [Countable P] [MeasurableSpace P]
    (h : ∀ p : P, MeasurableSet (Iic p)) (μ : Measure P) [IsProbabilityMeasure μ]
    (p : P) : atom (fun x => μ (Iic x)) p = μ {p} := by
  classical
  let C := fun qs : List {q : P // q < p} => cell p (qs.map Subtype.val)
  have hd : Directed (· ⊇ ·) C := by
    intro a b
    refine ⟨a ++ b, ?_, ?_⟩ <;> intro x hx <;> refine ⟨hx.1, fun q hq => hx.2 q ?_⟩ <;> simp_all [List.map_append]
  rw [← cellInter p, Directed.measure_iInter (s := C) (fun i => (cellMeas h _ _).nullMeasurableSet) hd ⟨[], measure_ne_top _ _⟩]
  simp [atom, C, calcRes h μ]
theorem OMA.solution : type_of% @OMA.S_mo_470520.main := by
  classical
  intro P _ _ _ f
  letI : MeasurableSpace P := MeasurableSpace.generateFrom (Set.range (Set.Iic : P → Set P))
  have h : ∀ p : P, MeasurableSet (Iic p) := fun p => MeasurableSpace.measurableSet_generateFrom ⟨p,rfl⟩
  have hm : ∀ p : P, MeasurableSet ({p} : Set P) := by
    intro p
    rw [← cellInter p]
    exact MeasurableSet.iInter (fun i => cellMeas h _ _)
  constructor
  · rintro ⟨μ, hμ, hf⟩
    have ha : ∀ p, atom f p = μ {p} := by rw [← funext hf]; exact calcAtom h μ
    simp only [ha]
    constructor
    · rw [← measure_iUnion (f := fun p : P => ({p} : Set P)) (fun i j hij => Set.disjoint_singleton.mpr hij) hm, iUnion_of_singleton, measure_univ]
    · intro p
      simpa using (tsum_measure_preimage_singleton (μ := μ) (f := id) (Set.to_countable (Iic p)) (fun x _ => hm x)).trans (hf p)
  · rintro ⟨ht, hf⟩
    let μ := Measure.sum (fun p => atom f p • Measure.dirac p)
    refine ⟨μ, ⟨?_⟩, ?_⟩
    · simpa [μ, Measure.sum_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ] using ht
    · intro p
      rw [← hf, Measure.sum_apply _ (h p), tsum_subtype]
      congr 1
      ext q
      by_cases hq : q ∈ Iic p <;> simp [Measure.smul_apply, Measure.dirac_apply' _ (h p), Set.indicator, hq]

import OMAStatements.S_mo_381907
import Mathlib

open OMA.S_mo_381907

private lemma inBlock {V : Type*} (b : Fin 4 ↪ V) (i : Fin 4) : b i ∈ block b :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

private lemma extendMap {V : Type*} (b : Fin 4 ↪ V) (f : Fin 4 → Fin 4) (c : V → Fin 4) :
    ∃ d : V → Fin 4, (∀ i, d (b i) = f i) ∧ ∀ v, v ∉ block b → d v = c v := by
  classical
  let d (v : V) := if h : ∃ i, b i = v then f h.choose else c v
  refine ⟨d, ?_, ?_⟩
  · intro i
    simp [d]
  · intro v hv
    have h : ¬ ∃ i, b i = v := by
      rintro ⟨i,rfl⟩
      exact hv (inBlock b i)
    simp [d,h]

private lemma oneEach {V : Type*} [DecidableEq V] (b : Fin 4 ↪ V) (d : V → Fin 4)
    (h : Function.Bijective (d ∘ b)) (i : Fin 4) :
    ((block b).filter (fun v => d v = i)).card = 1 := by
  obtain ⟨j,hj⟩ := h.2 i
  change d (b j) = i at hj
  apply Finset.card_eq_one.mpr
  refine ⟨b j, ?_⟩
  ext v
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hv,he⟩
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hv
    exact congrArg b (h.1 (he.trans hj.symm))
  · rintro rfl
    exact ⟨inBlock b j,hj⟩

private lemma build {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s : Finset V}
    (hs : Layered G s) : ∃ c : V → Fin 4,
      (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v) ∧ ∀ i j : Fin 4,
      (s.filter (fun v => c v = i)).card = (s.filter (fun v => c v = j)).card := by
  classical
  induction hs with
  | seed b cl =>
    obtain ⟨d,hd,_⟩ := extendMap b id (fun _ => 0)
    have hh : d ∘ b = id := funext hd
    refine ⟨d, ?_, fun i j => (oneEach b d (hh ▸ Function.bijective_id) i).trans (oneEach b d (hh ▸ Function.bijective_id) j).symm⟩
    intro u hu v hv huv he
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hv
    have e : k = l := (hd k).symm.trans (he.trans (hd l))
    exact huv.ne (congrArg b e)
  | @grow s old a b within cl fresh newcl boundary ih =>
    obtain ⟨c,hc,eqc⟩ := ih
    have inj : Function.Injective (c ∘ a) := by
      intro k l he
      by_contra hn
      exact hc _ (within (inBlock a k)) _ (within (inBlock a l)) (cl k l hn) he
    obtain ⟨d,hd,hout⟩ := extendMap b (c ∘ a) c
    have hag : ∀ v ∈ s, d v = c v := fun v hv => hout v (Finset.disjoint_left.mp fresh hv)
    have hh : d ∘ b = c ∘ a := funext hd
    have bij : Function.Bijective (d ∘ b) := hh ▸ (Finite.injective_iff_bijective.mp inj)
    have cross : ∀ u ∈ block b, ∀ v ∈ s, G.Adj u v → d u ≠ d v := by
      intro u hu v hv huv he
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨l,hn,rfl⟩ := boundary k v hv huv
      exact hn (inj (((hd k).symm.trans (he.trans (hag _ hv))).symm))
    refine ⟨d, ?_, ?_⟩
    · intro u hu v hv huv
      rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hv with hv|hv
      · simpa only [hag u hu,hag v hv] using hc u hu v hv huv
      · exact Ne.symm (cross v hv u hu huv.symm)
      · exact cross u hu v hv huv
      · obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hv
        exact fun he => huv.ne (congrArg b (bij.1 he))
    · have count (i : Fin 4) : ((s ∪ block b).filter (fun v => d v = i)).card =
          (s.filter (fun v => c v = i)).card + 1 := by
        rw [Finset.filter_union, Finset.card_union_of_disjoint (fresh.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), oneEach b d bij]
        congr 2
        apply Finset.filter_congr
        intro v hv
        rw [hag v hv]
      intro i j
      rw [count,count,eqc i j]

theorem OMA.solution : type_of% @OMA.S_mo_381907.main := by
  intro V _ _ G h
  obtain ⟨c,hc,eqc⟩ := build h
  let d : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk c (fun h => hc _ (Finset.mem_univ _) _ (Finset.mem_univ _) h)
  refine ⟨d, fun i j => ?_⟩
  change (Finset.univ.filter (fun v => c v = i)).card ≤ (Finset.univ.filter (fun v => c v = j)).card + 1
  rw [eqc i j]
  omega

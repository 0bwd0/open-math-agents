import OMAStatements.S_mo_306781
import Mathlib

open OMA.S_mo_306781

private theorem liftChain {α : Type*} [DecidableEq α] (x : α) (L : List (Finset α))
    (h : ∀ a ∈ L, x ∉ a) (c : L.IsChain Exchange) : (L.map (insert x)).IsChain Exchange := by
  induction L with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      obtain ⟨hab, hc⟩ := List.isChain_cons_cons.mp c
      obtain ⟨u, hu, v, hv, e⟩ := hab
      simp only [List.map_cons, List.isChain_cons_cons]
      refine ⟨?_, ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) hc⟩
      have ha := h a (by simp)
      have hb := h b (by simp)
      have hvx : v ≠ x := by rintro rfl; exact hb (e ▸ Finset.mem_insert_self _ _)
      have hux : u ≠ x := by rintro rfl; exact ha hu
      refine ⟨u, Finset.mem_insert_of_mem hu, v, by simp [hvx,hv], ?_⟩
      rw [e, Finset.erase_insert_of_ne hux.symm, Finset.insert_comm]

private theorem build {α : Type*} [DecidableEq α] (s t : Finset α) (ht : t ⊆ s) :
    ∃ L : List (Finset α), L.head? = some t ∧ L.Nodup ∧
      (∀ a, a ∈ L ↔ a ⊆ s ∧ a.card = t.card) ∧ L.IsChain Exchange := by
  classical
  by_cases easy : t = ∅ ∨ t = s
  · refine ⟨[t], rfl, by simp, ?_, by simp⟩
    intro a
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨ht,rfl⟩
    · rintro ⟨has,he⟩
      rcases easy with rfl | rfl
      · simpa using he
      · exact Finset.eq_of_subset_of_card_le has he.ge
  · obtain ⟨x,hxs,hxt⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht,fun e => easy (Or.inr e)⟩))
    let r := s.erase x
    have hr : r.card < s.card := Finset.card_erase_lt_of_mem hxs
    have htr : t ⊆ r := fun z hz => Finset.mem_erase.mpr ⟨fun e => hxt (e ▸ hz),ht hz⟩
    obtain ⟨A,hA,ndA,mA,cA⟩ := build r t htr
    have hne : A ≠ [] := by rintro rfl; contradiction
    let q := A.getLast hne
    have hq := (mA q).mp (List.getLast_mem hne)
    have qpos : 0 < q.card := hq.2 ▸ Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun e => easy (Or.inl e)))
    obtain ⟨y,hy⟩ := Finset.card_pos.mp qpos
    let p := q.erase y
    have hp : p.card + 1 = t.card := by simp [p,Finset.card_erase_of_mem hy]; omega
    obtain ⟨B,hB,ndB,mB,cB⟩ := build r p (Finset.Subset.trans (Finset.erase_subset _ _) hq.1)
    have fresh : ∀ a, a ⊆ r → x ∉ a := fun a ha hx => Finset.notMem_erase x s (ha hx)
    have fA := fun a (h : a ∈ A) => fresh a ((mA a).mp h).1
    have fB := fun a (h : a ∈ B) => fresh a ((mB a).mp h).1
    refine ⟨A ++ B.map (insert x), ?_, ?_, ?_, ?_⟩
    · simp [List.head?_append,hA]
    · apply List.nodup_append.mpr
      refine ⟨ndA, List.Nodup.map_on (fun a ha b hb e => ?_) ndB, ?_⟩
      · simpa [Finset.erase_insert, fB a ha, fB b hb] using congrArg (fun z : Finset α => z.erase x) e
      · intro a ha b hb e
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
        exact fA a ha (e ▸ Finset.mem_insert_self _ _)
    · intro a
      simp only [List.mem_append,List.mem_map,mA]
      constructor
      · rintro (⟨har,hc⟩ | ⟨b,hb,rfl⟩)
        · exact ⟨har.trans (Finset.erase_subset _ _),hc⟩
        · obtain ⟨hbr,hc⟩ := (mB b).mp hb
          exact ⟨Finset.insert_subset hxs (hbr.trans (Finset.erase_subset _ _)), by rw [Finset.card_insert_of_notMem (fB b hb),hc,hp]⟩
      · rintro ⟨has,hc⟩
        by_cases hx : x ∈ a
        · right
          refine ⟨a.erase x,(mB _).mpr ⟨?_,?_⟩,Finset.insert_erase hx⟩
          · exact Finset.erase_subset_erase _ has
          · rw [Finset.card_erase_of_mem hx]; omega
        · left
          exact ⟨fun z hz => Finset.mem_erase.mpr ⟨fun e => hx (e ▸ hz),has hz⟩,hc⟩
    · apply cA.append (liftChain x B fB cB)
      simp [List.getLast?_eq_some_getLast hne,List.head?_map,hB]
      exact ⟨y,hy,x,fresh q hq.1,rfl⟩
termination_by s.card

theorem OMA.solution : type_of% @OMA.S_mo_306781.main := by
  intro α _ s k
  classical
  by_cases h : ∃ t : Finset α, t ⊆ s ∧ t.card = k
  · obtain ⟨t,ht,rfl⟩ := h
    obtain ⟨L,_,nd,m,c⟩ := build s t ht
    exact ⟨L,nd,m,c⟩
  · exact ⟨[],by simp,fun a => by simp [show ¬ (a ⊆ s ∧ a.card = k) from fun e => h ⟨a,e⟩],by simp⟩

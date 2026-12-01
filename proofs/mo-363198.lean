import OMAStatements.S_mo_363198
import Mathlib

open Finset OMA.S_mo_363198

theorem OMA.solution : type_of% @OMA.S_mo_363198.main := by
  classical
  intro n k hn f hf
  let p : Fin n := ⟨0, by omega⟩
  let U := (univ : Finset (Fin n)).erase p
  have hU : U.card = n - 1 := by simp [U, card_erase_of_mem]
  let T := U.powersetCard 3
  have info (t) (h : t ∈ T) : t ⊆ U ∧ t.card = 3 := mem_powersetCard.mp h
  have absent (t) (h : t ∈ T) : p ∉ t := fun hp => (notMem_erase p univ) ((info t h).1 hp)
  let v (t) (h : t ∈ T) : Vertex n := ⟨insert p t, by simp [absent t h, (info t h).2]⟩
  let F (i : Fin k) := T.filter (fun t => ∃ h : t ∈ T, f (v t h) = i)
  have bound (i : Fin k) : (F i).card ≤ (n-1)/3 := by
    have dis : (↑(F i) : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro a ha b hb hnab
      obtain ⟨ha', ea⟩ := (mem_filter.mp ha).2
      obtain ⟨hb', eb⟩ := (mem_filter.mp hb).2
      apply Finset.disjoint_left.mpr
      intro x hx hy
      change x ∈ a at hx
      change x ∈ b at hy
      have hxp : x ≠ p := by intro h; subst x; exact absent a ha' hx
      have hab : v a ha' ≠ v b hb' := by
        intro e
        have he := congrArg (fun w : Vertex n => w.val.erase p) e
        apply hnab
        simpa [v, absent a ha', absent b hb'] using he
      have H := hf (v a ha') (v b hb') hab (ea.trans eb.symm)
      have sub : ({x,p} : Finset (Fin n)) ⊆ (v a ha').val ∩ (v b hb').val := by
        intro y hy'
        simp only [mem_insert, mem_singleton] at hy'
        rcases hy' with rfl | rfl <;> simp [v, hx, hy]
      have L := card_le_card sub
      simp [hxp] at L
      omega
    have sub : (F i).biUnion id ⊆ U := by
      intro x hx
      obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
      exact (info a (mem_filter.mp ha).1).1 hx
    have H := card_le_card sub
    rw [card_biUnion dis, hU] at H
    have he : (∑ a ∈ F i, (id a).card) = (F i).card * 3 := by
      calc
        _ = ∑ _a ∈ F i, (3 : ℕ) := sum_congr rfl (fun a ha => (info a (mem_filter.mp ha).1).2)
        _ = _ := by simp
    rw [he] at H
    omega
  have cover : T ⊆ univ.biUnion F := by
    intro t ht
    exact mem_biUnion.mpr ⟨f (v t ht), mem_univ _, mem_filter.mpr ⟨ht, ht, rfl⟩⟩
  have H := (card_le_card cover).trans card_biUnion_le
  have H' := H.trans (sum_le_sum (fun i _ => bound i))
  simpa [T, hU, card_powersetCard] using H'

import OMAStatements.S_mo_141377
import Mathlib

open OMA.S_mo_141377

theorem OMA.solution : type_of% @OMA.S_mo_141377.main := by
  classical
  intro p k w N hp hk hw S hN hwt hdeg
  let r := 2*w^k
  let A := S.powerset.filter (separated r)
  have memA (U : Finset (Word (p^k))) : U ∈ A ↔ U ⊆ S ∧ separated r U := by simp [A]
  have he : ∅ ∈ A := (memA _).2 (by simp [separated])
  obtain ⟨T,hT,hm⟩ := A.exists_max_image Finset.card ⟨_,he⟩
  obtain ⟨hTS,hs⟩ := (memA _).1 hT
  refine ⟨T,hTS,hs,?_⟩
  let B := fun x : Word (p^k) => insert x (S.filter (fun y => y ≠ x ∧ hammingDist x y < r))
  have cover : S ⊆ T.biUnion B := by
    intro x hx
    by_contra hn
    have hnot (y) (hy : y ∈ T) : x ∉ B y := fun h => hn (Finset.mem_biUnion.mpr ⟨y,hy,h⟩)
    have hxt : x ∉ T := fun h => hnot x h (Finset.mem_insert_self _ _)
    have hd (y) (hy : y ∈ T) : r ≤ hammingDist y x := by
      by_contra! h
      exact hnot y hy (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx,fun e => hxt (e ▸ hy),h⟩))
    have hi : separated r (insert x T) := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with ea | hat <;> rcases Finset.mem_insert.mp hb with eb | hbt
      · exact (hab (ea.trans eb.symm)).elim
      · rw [ea,hammingDist_comm]; exact hd b hbt
      · rw [eb]; exact hd a hat
      · exact hs a hat b hbt hab
    have hle := hm _ ((memA _).2 ⟨Finset.insert_subset hx hTS,hi⟩)
    simp [Finset.card_insert_of_notMem hxt] at hle
  have hpos : 0 < (2*w-1)^k := pow_pos (by omega) _
  calc N = S.card := hN.symm
       _ ≤ (T.biUnion B).card := Finset.card_le_card cover
       _ ≤ ∑ x ∈ T, (B x).card := Finset.card_biUnion_le
       _ ≤ ∑ _x ∈ T, (2*w-1)^k := by
         apply Finset.sum_le_sum
         intro x hx
         dsimp [B,r]
         exact (Finset.card_insert_le _ _).trans (by rw [hdeg x (hTS hx)]; omega)
       _ = _ := by simp

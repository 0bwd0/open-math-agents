import OMAStatements.S_arxiv_2607_22196

open Finset
open scoped Function

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main := by
  classical
  intro X F
  have hex (s : Finset X) : ∃ n, ¬ F n ⊆ s := by
    by_contra! h
    let e : ℕ → s.powerset := fun n => ⟨F n, mem_powerset.mpr (h n)⟩
    have he : Function.Injective e := fun _ _ he => F.injective (congrArg Subtype.val he)
    haveI : Finite ℕ := Finite.of_injective e he
    exact not_finite ℕ
  let b (s : Finset X) := F (Nat.find (hex s)) \ s
  have hb (s : Finset X) : (b s).Nonempty :=
    sdiff_nonempty.mpr (Nat.find_spec (hex s))
  let S : ℕ → Finset X := Nat.rec ∅ (fun _ s => s ∪ b s)
  have hS (n : ℕ) : S n ⊆ S (n + 1) := subset_union_left
  have hmono : Monotone S := monotone_nat_of_le_succ hS
  refine ⟨fun n => b (S n), fun n => hb _, ?_⟩
  intro i j hij
  have hdis (i j : ℕ) (hij : i < j) : Disjoint (b (S i)) (b (S j)) := by
    refine disjoint_left.mpr (fun x hxi hxj => ?_)
    have hxi' : x ∈ S (i + 1) := mem_union_right _ hxi
    exact (mem_sdiff.mp hxj).2 (hmono (by omega : i + 1 ≤ j) hxi')
  rcases lt_or_gt_of_ne hij with h | h
  · exact hdis i j h
  · exact (hdis j i h).symm

import Mathlib

open Set Topology

namespace OMA.S_mo_405182

abbrev Column := Set.Ioo (0 : ℝ) 1

/-- The left endpoint and middle of every positive row, and the bottom row. -/
inductive Plank
  | left (n : ℕ)
  | middle (x : Column) (n : ℕ)
  | bottom (x : Column)

instance : TopologicalSpace Plank where
  IsOpen U :=
    (∀ n, Plank.left n ∈ U → {x | Plank.middle x n ∉ U}.Finite) ∧
    (∀ x, Plank.bottom x ∈ U → ∃ N : ℕ, ∀ n ≥ N, Plank.middle x n ∈ U)
  isOpen_univ := by simp
  isOpen_inter U V hU hV := by
    constructor
    · intro n hn
      have h := (hU.1 n hn.1).union (hV.1 n hn.2)
      apply h.subset
      intro x hx
      change ¬ (Plank.middle x n ∈ U ∧ Plank.middle x n ∈ V) at hx
      exact not_and_or.mp hx
    · intro x hx
      obtain ⟨m, hm⟩ := hU.2 x hx.1
      obtain ⟨n, hn⟩ := hV.2 x hx.2
      exact ⟨max m n, fun k hk => ⟨hm k ((le_max_left _ _).trans hk),
        hn k ((le_max_right _ _).trans hk)⟩⟩
  isOpen_sUnion US hUS := by
    constructor
    · intro n hn
      obtain ⟨U, hU, hnU⟩ := Set.mem_sUnion.1 hn
      exact ((hUS U hU).1 n hnU).subset fun x hx hxU => hx (Set.mem_sUnion.2 ⟨U, hU, hxU⟩)
    · intro x hx
      obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.1 hx
      obtain ⟨N, hN⟩ := (hUS U hU).2 x hxU
      exact ⟨N, fun n hn => Set.mem_sUnion.2 ⟨U, hU, hN n hn⟩⟩

/--
https://mathoverflow.net/questions/405182

Can one adjoin exactly two points to Steen and Seebach's Thomas plank to
obtain a regular space that is not completely regular? The open interval
indexes the columns that have bottom points, with the left endpoints indexed
separately. Natural numbers index the positive rows starting at the first.
Left endpoints have cofinite neighborhoods in their row, bottom points have
tail neighborhoods in their column, and the remaining points are isolated.
The topology on the disjoint union is arbitrary, requires the inclusion of
the plank to be an embedding, and uses the regular T₁ convention of the book.

The question was answered on MathOverflow by K. P. Hart.
Credit: @mjkang-estrella
-/
theorem main : ∃ t : TopologicalSpace (Plank ⊕ Bool),
    letI := t
    IsEmbedding (Sum.inl : Plank → Plank ⊕ Bool) ∧
      T3Space (Plank ⊕ Bool) ∧ ¬ CompletelyRegularSpace (Plank ⊕ Bool) := by
  sorry

end OMA.S_mo_405182

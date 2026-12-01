import OMAStatements.S_mo_308423
import Mathlib

open OMA.S_mo_308423

private def gr (n : ℕ) : SimpleGraph (Fin n ⊕ Bool) where
  Adj x y := x ≠ y ∧ (x.isLeft ∨ y.isLeft)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma hub {V : Type*} {G : SimpleGraph V} (v : V)
    (h : ∀ u, u ≠ v → G.Adj u v) : G.Connected := by
  letI : Nonempty V := ⟨v⟩
  have aux (u : V) : G.Reachable u v := by
    by_cases he : u = v
    · subst u; exact .refl _
    · exact (h u he).reachable
  exact ⟨fun u w => (aux u).trans (aux w).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_308423.main := by
  classical
  intro n hn
  let A : Finset (Fin n ⊕ Bool) := Finset.univ.map (Function.Embedding.inl)
  let B : Finset (Fin n ⊕ Bool) := {Sum.inr false, Sum.inr true}
  have ha (i : Fin n) : Sum.inl i ∈ A := by simp [A]
  have hcA : A.card = n := by simp [A]
  have hcB : B.card = 2 := by simp [B]
  have left {x} (hx : x ∈ A) : x.isLeft := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    rfl
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hb
    have hh := left hx
    simp [B] at hb
    rcases hb with rfl | rfl <;> contradiction
  let i : Fin n := ⟨0, by omega⟩
  refine ⟨gr n, A, B, hub (.inl i) (fun u hu => ⟨hu, Or.inr rfl⟩), hcA, hcB, ab, ?_, ?_⟩
  · rintro ⟨X, Y, AX, BY, dis, _, T, hT, tree⟩
    have yr (b : Bool) : Sum.inr b ∈ Y := by
      apply BY
      cases b <;> simp [B]
    let p : Y := ⟨Sum.inr false, yr false⟩
    let q : Y := ⟨Sum.inr true, yr true⟩
    haveI : Nontrivial Y := ⟨⟨p,q, by intro h; have := congrArg Subtype.val h; simp [p,q] at this⟩⟩
    obtain ⟨z, hz⟩ := tree.connected.preconnected.exists_adj_of_nontrivial p
    have hh := (SimpleGraph.induce_adj.mp (hT hz)).2
    rcases z with ⟨z,hz'⟩
    cases z with
    | inl j => exact Set.disjoint_left.mp dis (AX (ha j)) hz'
    | inr b => simpa [p] using hh
  · intro C hC D hD he
    have hlt : C.card < A.card := by have := Finset.card_le_card hD; omega
    obtain ⟨x,hx,hxc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    let X : Set (Fin n ⊕ Bool) := {v | v ∈ A ∧ v ≠ x}
    let Y : Set (Fin n ⊕ Bool) := {v | v ∈ B ∨ v = x}
    have xx : X.Nonempty := by
      obtain ⟨y,hy,hy'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {x}) (t := A) (by simpa [hcA] using (show 1 < n by omega))
      exact ⟨y,hy,by simpa using hy'⟩
    obtain ⟨r,hr⟩ := xx
    refine ⟨X,Y,fun v hv => ⟨hC hv, fun h => hxc (h ▸ hv)⟩,fun v hv => Or.inl (hD hv), ?_, ?_, ?_⟩
    · apply Set.disjoint_left.mpr
      rintro v ⟨hv,hnv⟩ (hb | heq)
      · exact Finset.disjoint_left.mp ab hv hb
      · exact hnv heq
    · apply SimpleGraph.Connected.exists_isTree_le
      apply hub (⟨r,hr⟩ : X)
      intro u hu
      exact ⟨fun h => hu (Subtype.ext h), Or.inl (left u.property.1)⟩
    · apply SimpleGraph.Connected.exists_isTree_le
      apply hub (⟨x,Or.inr rfl⟩ : Y)
      intro u hu
      exact ⟨fun h => hu (Subtype.ext h), Or.inr (left hx)⟩

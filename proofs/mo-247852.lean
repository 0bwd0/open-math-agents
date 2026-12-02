import OMAStatements.S_mo_247852

open OMA.S_mo_247852 Finset

namespace ContractionDP

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {G : Hypergraph V E} {W : ℕ}

private theorem mem_splits_iff {V : Type*} [DecidableEq V] {S A : Finset V} :
    A ∈ splits S ↔ A ⊆ S ∧ A.Nonempty ∧ A ≠ S := by
  simp [splits]

private theorem split_left_lt {V : Type*} [DecidableEq V] {S A : Finset V} (h : A ∈ splits S) :
    A ⊂ S := by
  obtain ⟨hsub, _, hne⟩ := mem_splits_iff.mp h
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩

private theorem split_right_lt {V : Type*} [DecidableEq V] {S A : Finset V} (h : A ∈ splits S) :
    S \ A ⊂ S := by
  obtain ⟨hsub, ⟨v, hv⟩, _⟩ := mem_splits_iff.mp h
  refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
  intro heq
  have hh : v ∈ S \ A := heq.symm ▸ hsub hv
  exact (mem_sdiff.mp hh).2 hv

private theorem charge_identity (G : Hypergraph V E) (parts selected : Finset (Finset V))
    (hd : disjointBlocks parts) (hs : selected ⊆ parts) :
    charged G parts selected = selected.biUnion (boundary G) := by
  ext e
  simp only [charged, boundary, mem_filter, mem_univ, true_and, mem_biUnion]
  constructor
  · rintro ⟨⟨A, ha, he⟩, hn⟩
    exact ⟨A, ha, he, hn A (hs ha)⟩
  · rintro ⟨A, ha, he, hne⟩
    refine ⟨⟨A, ha, he⟩, ?_⟩
    intro B hb hB
    by_cases heq : A = B
    · exact hne (heq ▸ hB)
    · obtain ⟨v, hv⟩ := he
      obtain ⟨hg, hvA⟩ := mem_inter.mp hv
      exact (disjoint_left.mp (hd A (hs ha) B hb heq)) hvA (hB hg)

private theorem boundary_union_subset (G : Hypergraph V E) (children : Finset (Finset V)) :
    boundary G (children.biUnion id) ⊆ children.biUnion (boundary G) := by
  intro e he
  obtain ⟨he', hnot⟩ := (mem_filter.mp he).2
  obtain ⟨v, hv⟩ := he'
  obtain ⟨hvg, hvu⟩ := mem_inter.mp hv
  obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvu
  refine mem_biUnion.mpr ⟨A, hA, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
  · exact ⟨v, mem_inter.mpr ⟨hvg, hvA⟩⟩
  · intro h
    exact hnot (fun w hw => mem_biUnion.mpr ⟨A, hA, h hw⟩)

private theorem fold_binary (children : Finset (Finset V)) :
    children.Nonempty → disjointBlocks children →
    (∀ S ∈ children, BinaryFeasible G W S) →
    (children.biUnion (boundary G)).card ≤ W →
    BinaryFeasible G W (children.biUnion id) := by
  induction children using Finset.induction_on with
  | empty => simp
  | @insert A C hnot ih =>
    intro _ hd hsub hwidth
    by_cases hc : C.Nonempty
    · have hdisj : Disjoint A (C.biUnion id) := by
        refine disjoint_left.mpr ?_
        intro v hv hu
        obtain ⟨B, hb, hvb⟩ := mem_biUnion.mp hu
        have hab : A ≠ B := fun he => hnot (he ▸ hb)
        exact (disjoint_left.mp (hd A (mem_insert_self _ _) B (mem_insert_of_mem hb) hab)) hv hvb
      have hCdisj : disjointBlocks C := fun B hb D hd' =>
        hd B (mem_insert_of_mem hb) D (mem_insert_of_mem hd')
      have hCsub : ∀ S ∈ C, BinaryFeasible G W S :=
        fun S hS => hsub S (mem_insert_of_mem hS)
      have hCedge : C.biUnion (boundary G) ⊆ (insert A C).biUnion (boundary G) :=
        fun e he => by
          obtain ⟨B, hB, heB⟩ := mem_biUnion.mp he
          exact mem_biUnion.mpr ⟨B, mem_insert_of_mem hB, heB⟩
      have hAedge : boundary G A ⊆ (insert A C).biUnion (boundary G) :=
        fun e he => mem_biUnion.mpr ⟨A, mem_insert_self _ _, he⟩
      have hUedge : boundary G (C.biUnion id) ⊆ (insert A C).biUnion (boundary G) :=
        (boundary_union_subset G C).trans hCedge
      have hCwidth := (card_le_card hCedge).trans hwidth
      have hmerge := (card_le_card (union_subset hAedge hUedge)).trans hwidth
      rw [biUnion_insert]
      exact BinaryFeasible.merge A (C.biUnion id) hdisj
        (hsub A (mem_insert_self _ _)) (ih hc hCdisj hCsub hCwidth) hmerge
    · have hEmpty : C = ∅ := not_nonempty_iff_eq_empty.mp hc
      simpa [hEmpty] using (hsub A (mem_insert_self _ _))

private theorem batch_to_binary {S : Finset V} (h : BatchFeasible G W S) :
    BinaryFeasible G W S := by
  induction h with
  | leaf v hv => exact .leaf v hv
  | merge children hn hd sub hwidth ih =>
    exact fold_binary children hn hd ih hwidth

private theorem binary_to_batch {S : Finset V} (h : BinaryFeasible G W S) :
    BatchFeasible G W S := by
  induction h with
  | leaf v hv => exact .leaf v hv
  | merge A B hd left right hwidth leftIH rightIH =>
    let C : Finset (Finset V) := {A, B}
    have hne : C.Nonempty := ⟨A, by simp [C]⟩
    have hdis : disjointBlocks C := by
      intro A' ha B' hb hab
      have ha' : A' = A ∨ A' = B := by simpa [C] using ha
      have hb' : B' = A ∨ B' = B := by simpa [C] using hb
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact False.elim (hab rfl)
      · exact hd
      · exact hd.symm
      · exact False.elim (hab rfl)
    have hsub : ∀ S ∈ C, BatchFeasible G W S := by
      intro S hS
      have hS' : S = A ∨ S = B := by simpa [C] using hS
      rcases hS' with rfl | rfl
      · exact leftIH
      · exact rightIH
    have hcost : (C.biUnion (boundary G)).card ≤ W := by
      simpa [C, biUnion_insert] using hwidth
    have hstep := BatchFeasible.merge C hne hdis hsub hcost
    simpa [C, biUnion_insert] using hstep

private theorem binary_nonempty {S : Finset V} (h : BinaryFeasible G W S) : S.Nonempty := by
  induction h with
  | leaf v _ => exact ⟨v, mem_singleton_self _⟩
  | merge A B _ _ _ _ leftIH _ =>
    obtain ⟨v, hv⟩ := leftIH
    exact ⟨v, mem_union_left B hv⟩

private theorem small_binary {S : Finset V} (hcard : S.card ≤ 1) :
    BinaryFeasible G W S ↔ ∃ v : V, S = {v} ∧ degree G v ≤ W := by
  constructor
  · intro h
    cases h with
    | leaf v hv => exact ⟨v, rfl, hv⟩
    | merge A B hd hA hB _ =>
      have ha := card_pos.mpr (binary_nonempty hA)
      have hb := card_pos.mpr (binary_nonempty hB)
      rw [card_union_of_disjoint hd] at hcard
      omega
  · rintro ⟨v, rfl, hv⟩
    exact .leaf v hv

private theorem split_binary {S : Finset V} (hcard : 1 < S.card) :
    BinaryFeasible G W S ↔ ∃ A ∈ splits S,
      BinaryFeasible G W A ∧ BinaryFeasible G W (S \ A) ∧
        (boundary G A ∪ boundary G (S \ A)).card ≤ W := by
  constructor
  · intro h
    cases h with
    | leaf v _ => simp at hcard
    | merge A B hd hA hB hcost =>
      have h_Asub : A ⊆ A ∪ B := fun _ hv => mem_union_left _ hv
      obtain ⟨v, hvB⟩ := binary_nonempty hB
      have h_Ane : A ≠ A ∪ B := by
        intro he
        exact disjoint_left.mp hd (he.symm ▸ mem_union_right A hvB) hvB
      have hsplit : A ∈ splits (A ∪ B) :=
        mem_splits_iff.mpr ⟨h_Asub, binary_nonempty hA, h_Ane⟩
      have hcomp : (A ∪ B) \ A = B := by
        ext v
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hv | hv, hn⟩
          · exact False.elim (hn hv)
          · exact hv
        · intro hv
          exact ⟨Or.inr hv, fun ha => disjoint_left.mp hd ha hv⟩
      exact ⟨A, hsplit, hA, hcomp.symm ▸ hB, hcomp.symm ▸ hcost⟩
  · rintro ⟨A, hsplit, hA, hB, hcost⟩
    have hu : A ∪ (S \ A) = S := union_sdiff_of_subset (mem_splits_iff.mp hsplit).1
    exact hu ▸ BinaryFeasible.merge A (S \ A) disjoint_sdiff hA hB hcost

private theorem sup_true_iff {α : Type*} (s : Finset α) (f : α → Bool) :
    s.sup f = true ↔ ∃ a ∈ s, f a = true := by
  constructor
  · intro hs
    by_cases h : s.Nonempty
    · obtain ⟨a, ha, heq⟩ := exists_mem_eq_sup s h f
      exact ⟨a, ha, heq.symm.trans hs⟩
    · have he := not_nonempty_iff_eq_empty.mp h
      simp [he] at hs
  · rintro ⟨a, ha, hfa⟩
    exact Bool.eq_true_of_true_le (by simpa only [hfa] using (le_sup (f := f) ha))

private theorem width_binary (G : Hypergraph V E) (W : ℕ) (S : Finset V) :
    widthOK G W S = true ↔ BinaryFeasible G W S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [widthOK]
    by_cases hs : S.card ≤ 1
    · rw [if_pos hs, small_binary hs]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨hne, hdeg⟩
        have hcard : S.card = 1 := by
          have := card_pos.mpr hne
          omega
        obtain ⟨v, rfl⟩ := card_eq_one.mp hcard
        exact ⟨v, rfl, hdeg _ (mem_singleton_self _)⟩
      · rintro ⟨v, rfl, hdeg⟩
        refine ⟨⟨v, mem_singleton_self _⟩, ?_⟩
        intro x hx
        simpa only [mem_singleton.mp hx] using hdeg
    · rw [if_neg hs, split_binary (by omega : 1 < S.card)]
      simp only [sup_true_iff, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨A, -, ⟨hA, hB⟩, hcost⟩
        have hleft := (ih A.val (split_left_lt A.property)).mp hA
        have hright := (ih (S \ A.val) (split_right_lt A.property)).mp hB
        exact ⟨A.val, A.property, hleft, hright, hcost⟩
      · rintro ⟨A, hA, hleft, hright, hcost⟩
        refine ⟨⟨A, hA⟩, mem_attach _ _, ⟨?_, ?_⟩, hcost⟩
        · exact (ih A (split_left_lt hA)).mpr hleft
        · exact (ih (S \ A) (split_right_lt hA)).mpr hright

private theorem all_edges_bound (G : Hypergraph V E) (S : Finset V) (hS : S.Nonempty) :
    BatchFeasible G (Fintype.card E) S := by
  let C := S.image (fun v => ({v} : Finset V))
  have hC : C.Nonempty := hS.image _
  have hd : disjointBlocks C := by
    intro A hA B hB hne
    obtain ⟨a, _, rfl⟩ := mem_image.mp hA
    obtain ⟨b, _, rfl⟩ := mem_image.mp hB
    have h : a ≠ b := fun h => hne (h ▸ rfl)
    exact disjoint_singleton.mpr (by simpa using h)
  have hchild : ∀ A ∈ C, BatchFeasible G (Fintype.card E) A := by
    intro A hA
    obtain ⟨a, _, rfl⟩ := mem_image.mp hA
    exact BatchFeasible.leaf a ((univ.filter fun e => a ∈ G.support e).card_le_univ)
  have hu : C.biUnion id = S := by
    ext v
    simp [C]
  exact hu ▸ BatchFeasible.merge C hC hd hchild ((C.biUnion (boundary G)).card_le_univ)

private theorem minimum_correct (G : Hypergraph V E) (S : Finset V) (hS : S.Nonempty) :
    ∃ W : ℕ, minimumWidth G S = some W ∧ BatchFeasible G W S ∧
      ∀ B < W, ¬BatchFeasible G B S := by
  have hw (W : ℕ) : widthOK G W S = true ↔ BatchFeasible G W S :=
    (width_binary G W S).trans ⟨binary_to_batch, batch_to_binary⟩
  have hr : (minimumWidth G S).isSome := by
    unfold minimumWidth
    rw [List.find?_isSome]
    exact ⟨Fintype.card E, List.self_mem_range_succ, (hw _).mpr (all_edges_bound G S hS)⟩
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.mp hr
  have hspec := List.find?_range_eq_some.mp hW
  refine ⟨W, hW, (hw W).mp hspec.1, ?_⟩
  intro B hB hFeas
  have hfalse := hspec.2.2 B hB
  rw [(hw B).mpr hFeas] at hfalse
  simp at hfalse

theorem full_result (G : Hypergraph V E) :
    (∀ parts selected, disjointBlocks parts → selected ⊆ parts →
      charged G parts selected = selected.biUnion (boundary G)) ∧
    (∀ W S, BatchFeasible G W S ↔ BinaryFeasible G W S) ∧
    (∀ W S, widthOK G W S = true ↔ BatchFeasible G W S) ∧
    (∀ S : Finset V, S.Nonempty → ∃ W : ℕ,
      minimumWidth G S = some W ∧ BatchFeasible G W S ∧
        ∀ B < W, ¬BatchFeasible G B S) :=
  ⟨charge_identity G, fun _ _ => ⟨batch_to_binary, binary_to_batch⟩,
    fun W S => (width_binary G W S).trans ⟨binary_to_batch, batch_to_binary⟩,
    minimum_correct G⟩

end ContractionDP

theorem OMA.solution : type_of% @OMA.S_mo_247852.main :=
  by intro V E _ _ _; exact ContractionDP.full_result

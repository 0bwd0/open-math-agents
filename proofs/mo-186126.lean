import OMAStatements.S_mo_186126

open scoped Classical
open OMA.S_mo_186126
open CorridorCount CorridorGrid CorridorSampling

namespace OMA.P_mo_186126

private lemma card_filter_add_not {α : Type*} (A : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬p x)] :
    (A.filter p).card + (A.filter fun x => ¬p x).card = A.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_filter]
    intro x _ hx hnx
    exact hnx hx

private lemma card_filter_sub {α : Type*} (A : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬p x)] :
    ((A.filter fun x => ¬p x).card : ℤ) =
      (A.card : ℤ) - ((A.filter p).card : ℤ) := by
  have h := card_filter_add_not A p
  omega

section InclusionExclusion

variable {E : Type*}

private lemma force_eq (S : Finset (Finset E)) (oracle : List E → ℤ)
    (horacle : ∀ deleted, oracle deleted = ((S.filter fun T => ∀ e ∈ deleted, e ∉ T).card : ℤ)) :
    ∀ required deleted,
      force oracle required deleted = ((S.filter fun T => fits T required deleted).card : ℤ)
  | [], deleted => by
    rw [force, horacle]
    congr 2
    ext T
    simp [fits]
  | e :: required, deleted => by
    rw [force, force_eq S oracle horacle required deleted,
      force_eq S oracle horacle required (e :: deleted)]
    set A := S.filter fun T => fits T required deleted
    have h₁ : S.filter (fun T => fits T (e :: required) deleted) = A.filter (fun T => e ∈ T) := by
      ext T
      dsimp only [A]
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [fits, List.mem_cons, forall_eq_or_imp]
      tauto
    have h₂ : S.filter (fun T => fits T required (e :: deleted)) = A.filter (fun T => e ∉ T) := by
      ext T
      dsimp only [A]
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [fits, List.mem_cons, forall_eq_or_imp]
      tauto
    have hcard := card_filter_add_not A (fun T => e ∈ T)
    rw [h₁, h₂]
    omega

private lemma avoid_eq (S : Finset (Finset E)) (oracle : List E → ℤ)
    (horacle : ∀ deleted, oracle deleted = ((S.filter fun T => ∀ e ∈ deleted, e ∉ T).card : ℤ)) :
    ∀ pats required deleted,
      avoid oracle pats required deleted =
        ((S.filter fun T => fits T required deleted ∧ ∀ p ∈ pats, ¬fits T p.1 p.2).card : ℤ)
  | [], required, deleted => by
    rw [avoid, force_eq S oracle horacle]
    congr 2
    ext T
    simp
  | b :: rest, required, deleted => by
    rw [avoid, avoid_eq S oracle horacle rest required deleted,
      avoid_eq S oracle horacle rest (b.1 ++ required) (b.2 ++ deleted)]
    set A := S.filter fun T => fits T required deleted ∧ ∀ p ∈ rest, ¬fits T p.1 p.2
    have h₁ : S.filter (fun T => fits T required deleted ∧ ∀ p ∈ b :: rest, ¬fits T p.1 p.2) =
        A.filter (fun T => ¬fits T b.1 b.2) := by
      ext T
      dsimp only [A]
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto
    have h₂ : S.filter (fun T =>
          fits T (b.1 ++ required) (b.2 ++ deleted) ∧ ∀ p ∈ rest, ¬fits T p.1 p.2) =
        A.filter (fun T => fits T b.1 b.2) := by
      ext T
      dsimp only [A]
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [fits, List.mem_append]
      constructor
      · rintro ⟨hT, ⟨hr, hd⟩, hrest⟩
        exact ⟨⟨hT, ⟨fun e he => hr e (Or.inr he), fun e he => hd e (Or.inr he)⟩, hrest⟩,
          ⟨fun e he => hr e (Or.inl he), fun e he => hd e (Or.inl he)⟩⟩
      · rintro ⟨⟨hT, ⟨hr, hd⟩, hrest⟩, ⟨hbr, hbd⟩⟩
        refine ⟨hT, ⟨fun e he => ?_, fun e he => ?_⟩, hrest⟩
        · rcases he with he | he
          · exact hbr e he
          · exact hr e he
        · rcases he with he | he
          · exact hbd e he
          · exact hd e he
    rw [h₁, h₂, card_filter_sub A (fun T => fits T b.1 b.2)]

end InclusionExclusion

section GridSpec

private lemma ordinaryTreeCount_eq (r c : ℕ) (deleted : List (Edge r c)) :
    ordinaryTreeCount r c deleted =
      (((trees r c).filter fun T => ∀ e ∈ deleted, e ∉ T).card : ℤ) := by
  unfold ordinaryTreeCount
  congr 2
  ext T
  simp only [trees, Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff,
    Finset.disjoint_right, List.mem_toFinset]
  tauto

private lemma edgeGraph_adj_iff {r c : ℕ} {T : Finset (Edge r c)}
    (hT : T ⊆ gridEdges r c) {v w : Cell r c} :
    (edgeGraph T).Adj v w ↔ s(v, w) ∈ T := by
  simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, and_iff_left_iff_imp]
  intro hmem
  have hgrid : s(v, w) ∈ (grid r c).edgeFinset := hT hmem
  exact (grid r c).ne_of_adj ((SimpleGraph.mem_edgeFinset).mp hgrid)

private lemma fits_pattern_iff {r c : ℕ} {T : Finset (Edge r c)}
    (hT : T ⊆ gridEdges r c) (v a b : Cell r c) :
    fits T (pattern v a b).1 (pattern v a b).2 ↔
      ∀ w, (edgeGraph T).Adj v w ↔ w = a ∨ w = b := by
  simp only [fits, pattern, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    forall_exists_index, and_imp]
  constructor
  · rintro ⟨⟨ha, hb⟩, hforb⟩ w
    rw [edgeGraph_adj_iff hT]
    constructor
    · intro hmem
      have hadj : (grid r c).Adj v w := SimpleGraph.mem_edgeFinset.mp (hT hmem)
      by_cases hwa : w = a
      · exact Or.inl hwa
      · by_cases hwb : w = b
        · exact Or.inr hwb
        · exact absurd hmem (hforb (s(v, w)) w hadj hwa hwb rfl)
    · rintro (rfl | rfl)
      · exact ha
      · exact hb
  · intro h
    refine ⟨⟨(edgeGraph_adj_iff hT).mp ((h a).mpr (Or.inl rfl)),
      (edgeGraph_adj_iff hT).mp ((h b).mpr (Or.inr rfl))⟩, ?_⟩
    rintro _ w _ hwa hwb rfl hmem
    rcases (h w).mp ((edgeGraph_adj_iff hT).mpr hmem) with rfl | rfl
    · exact hwa rfl
    · exact hwb rfl

private lemma hasCorridor_iff_exists_pattern {r c : ℕ} {T : Finset (Edge r c)}
    (hT : T ⊆ gridEdges r c) :
    hasCorridor T ↔ ∃ p ∈ patterns r c, fits T p.1 p.2 := by
  simp only [hasCorridor, patterns, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, a, b, hopp, hadj⟩
    exact ⟨pattern v a b, ⟨(v, a, b), hopp, rfl⟩, (fits_pattern_iff hT v a b).mpr hadj⟩
  · rintro ⟨_, ⟨⟨v, a, b⟩, hopp, rfl⟩, hfits⟩
    exact ⟨v, a, b, hopp, (fits_pattern_iff hT v a b).mp hfits⟩

private lemma corridorCount_eq (r c : ℕ) (required deleted : List (Edge r c)) :
    corridorCount r c required deleted =
      (((corridorFreeTrees r c).filter fun T => fits T required deleted).card : ℤ) := by
  rw [corridorCount, avoid_eq (trees r c) (ordinaryTreeCount r c) (fun del => by
    convert ordinaryTreeCount_eq r c del)]
  congr 2
  ext T
  simp only [corridorFreeTrees, Finset.mem_filter]
  constructor
  · rintro ⟨hT, hfits, hno⟩
    have hsub : T ⊆ gridEdges r c := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    refine ⟨⟨hT, ?_⟩, hfits⟩
    rw [hasCorridor_iff_exists_pattern hsub]
    rintro ⟨p, hp, hpf⟩
    exact hno p hp hpf
  · rintro ⟨⟨hT, hnc⟩, hfits⟩
    have hsub : T ⊆ gridEdges r c := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    refine ⟨hT, hfits, fun p hp hpf => hnc ?_⟩
    exact (hasCorridor_iff_exists_pattern hsub).mpr ⟨p, hp, hpf⟩

end GridSpec

section Decoding

variable {E : Type*} [DecidableEq E]

private noncomputable def filt (U : Finset (Finset E)) (req del : List E) : Finset (Finset E) :=
  U.filter fun T => fits T req del

private noncomputable def waysOf (U : Finset (Finset E)) (req del : List E) : ℕ :=
  (filt U req del).card

private lemma decode_spec (U : Finset (Finset E)) :
    ∀ (es req del : List E),
      (∀ T ∈ filt U req del, T ⊆ req.toFinset ∪ es.toFinset) →
      (∀ i < waysOf U req del, decode (waysOf U) es req del i ∈ filt U req del) ∧
      (∀ i < waysOf U req del, ∀ j < waysOf U req del,
        decode (waysOf U) es req del i = decode (waysOf U) es req del j → i = j) ∧
      (∀ T ∈ filt U req del, ∃ i < waysOf U req del, decode (waysOf U) es req del i = T)
  | [], req, del, hsub => by
    have huniq : ∀ T ∈ filt U req del, T = req.toFinset := by
      intro T hT
      have hTsub : T ⊆ req.toFinset := by
        simpa using hsub T hT
      have hfits : fits T req del := (Finset.mem_filter.mp hT).2
      ext x
      constructor
      · intro hx
        exact hTsub hx
      · intro hx
        exact hfits.1 x (List.mem_toFinset.mp hx)
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨T, hT⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
      rw [decode, ← huniq T hT]
      exact hT
    · intro i hi j hj _
      have hle : waysOf U req del ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
        (huniq a ha).trans (huniq b hb).symm
      omega
    · intro T hT
      exact ⟨0, Finset.card_pos.mpr ⟨T, hT⟩, (huniq T hT).symm⟩
  | e :: es, req, del, hsub => by
    have hF₀ : filt U req (e :: del) = (filt U req del).filter (fun T => e ∉ T) := by
      ext T
      dsimp only [filt]
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [fits, List.mem_cons, forall_eq_or_imp]
      tauto
    have hF₁ : filt U (e :: req) del = (filt U req del).filter (fun T => e ∈ T) := by
      ext T
      dsimp only [filt]
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [fits, List.mem_cons, forall_eq_or_imp]
      tauto
    have hcard : waysOf U req (e :: del) + waysOf U (e :: req) del = waysOf U req del := by
      unfold waysOf
      rw [hF₀, hF₁, add_comm]
      exact card_filter_add_not (filt U req del) (fun T => e ∈ T)
    have hsub₀ : ∀ T ∈ filt U req (e :: del), T ⊆ req.toFinset ∪ es.toFinset := by
      intro T hT x hx
      rw [hF₀, Finset.mem_filter] at hT
      have hmem := hsub T hT.1 hx
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hmem ⊢
      rcases hmem with hmem | rfl | hmem
      · exact Or.inl hmem
      · exact absurd hx hT.2
      · exact Or.inr hmem
    have hsub₁ : ∀ T ∈ filt U (e :: req) del, T ⊆ (e :: req).toFinset ∪ es.toFinset := by
      intro T hT x hx
      rw [hF₁, Finset.mem_filter] at hT
      have hmem := hsub T hT.1 hx
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hmem ⊢
      tauto
    obtain ⟨hmem₀, hinj₀, hsurj₀⟩ := decode_spec U es req (e :: del) hsub₀
    obtain ⟨hmem₁, hinj₁, hsurj₁⟩ := decode_spec U es (e :: req) del hsub₁
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [decode]
      split_ifs with hlt
      · have h := hmem₀ i hlt
        rw [hF₀, Finset.mem_filter] at h
        exact h.1
      · have h := hmem₁ (i - waysOf U req (e :: del)) (by omega)
        rw [hF₁, Finset.mem_filter] at h
        exact h.1
    · intro i hi j hj heq
      rw [decode, decode] at heq
      split_ifs at heq with hi₀ hj₀ hj₀
      · exact hinj₀ i hi₀ j hj₀ heq
      · have h₁ := hmem₀ i hi₀
        have h₂ := hmem₁ (j - waysOf U req (e :: del)) (by omega)
        rw [hF₀, Finset.mem_filter] at h₁
        rw [hF₁, Finset.mem_filter] at h₂
        exact absurd (heq ▸ h₂.2) h₁.2
      · have h₁ := hmem₁ (i - waysOf U req (e :: del)) (by omega)
        have h₂ := hmem₀ j hj₀
        rw [hF₁, Finset.mem_filter] at h₁
        rw [hF₀, Finset.mem_filter] at h₂
        exact absurd (heq ▸ h₁.2) h₂.2
      · have hsub_eq := hinj₁ (i - waysOf U req (e :: del)) (by omega)
          (j - waysOf U req (e :: del)) (by omega) heq
        omega
    · intro T hT
      by_cases he : e ∈ T
      · have hT₁ : T ∈ filt U (e :: req) del := by
          rw [hF₁, Finset.mem_filter]
          exact ⟨hT, he⟩
        obtain ⟨j, hj, hdec⟩ := hsurj₁ T hT₁
        refine ⟨waysOf U req (e :: del) + j, by omega, ?_⟩
        rw [decode, if_neg (by omega)]
        simpa [Nat.add_sub_cancel_left] using hdec
      · have hT₀ : T ∈ filt U req (e :: del) := by
          rw [hF₀, Finset.mem_filter]
          exact ⟨hT, he⟩
        obtain ⟨i, hi, hdec⟩ := hsurj₀ T hT₀
        refine ⟨i, by omega, ?_⟩
        rw [decode, if_pos hi]
        exact hdec

end Decoding

end OMA.P_mo_186126

theorem OMA.solution : type_of% @OMA.S_mo_186126.main := by
  intro r c
  refine ⟨OMA.P_mo_186126.corridorCount_eq r c, ?_⟩
  let U := corridorFreeTrees r c
  have hways : (fun required deleted => (corridorCount r c required deleted).toNat) =
      OMA.P_mo_186126.waysOf U := by
    funext required deleted
    rw [OMA.P_mo_186126.corridorCount_eq]
    exact Int.toNat_natCast _
  have hUeq : OMA.P_mo_186126.filt U [] [] = U := by
    ext T
    simp [OMA.P_mo_186126.filt, fits]
  have hcardU : OMA.P_mo_186126.waysOf U [] [] = U.card := by
    rw [OMA.P_mo_186126.waysOf, hUeq]
  have hsub : ∀ T ∈ OMA.P_mo_186126.filt U [] [],
      T ⊆ ([] : List (Edge r c)).toFinset ∪ (gridEdges r c).toList.toFinset := by
    intro T hT
    rw [hUeq] at hT
    have hT' : T ∈ trees r c := (Finset.mem_filter.mp hT).1
    have hTsub : T ⊆ gridEdges r c := Finset.mem_powerset.mp (Finset.mem_filter.mp hT').1
    simpa [Finset.toList_toFinset] using hTsub
  obtain ⟨hmem, hinj, hsurj⟩ :=
    OMA.P_mo_186126.decode_spec U (gridEdges r c).toList [] [] hsub
  rw [hUeq] at hmem hsurj
  rw [hcardU] at hmem hinj hsurj
  let f : Fin U.card → ↥U := fun i =>
    ⟨decode (OMA.P_mo_186126.waysOf U) (gridEdges r c).toList [] [] i.val, hmem i.val i.isLt⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      exact Fin.ext (hinj i.val i.isLt j.val j.isLt (congrArg Subtype.val hij))
    · rintro ⟨T, hT⟩
      obtain ⟨i, hi, hdec⟩ := hsurj T hT
      exact ⟨⟨i, hi⟩, Subtype.ext hdec⟩
  refine ⟨Equiv.ofBijective f hbij, fun i => ?_⟩
  rw [hways]
  rfl

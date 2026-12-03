import OMAStatements.S_arxiv_2411_16307
import Mathlib

open OMA.S_arxiv_2411_16307

private def hasTripleB (T : List (Fin 19 × Fin 19 × Fin 19)) (a b c : Fin 19) : Bool :=
  T.any fun t =>
    (t.1 == a && t.2.1 == b && t.2.2 == c) ||
    (t.1 == a && t.2.1 == c && t.2.2 == b) ||
    (t.1 == b && t.2.1 == a && t.2.2 == c) ||
    (t.1 == b && t.2.1 == c && t.2.2 == a) ||
    (t.1 == c && t.2.1 == a && t.2.2 == b) ||
    (t.1 == c && t.2.1 == b && t.2.2 == a)

private lemma hasTripleB_eq_true_iff (T : List (Fin 19 × Fin 19 × Fin 19)) (a b c : Fin 19) :
    hasTripleB T a b c = true ↔ IsTriple T a b c := by
  unfold hasTripleB IsTriple
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨x, y, z⟩, hmem, h⟩
    rcases h with (((((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) |
      ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩)
    · exact Or.inl hmem
    · exact Or.inr (Or.inl hmem)
    · exact Or.inr (Or.inr (Or.inl hmem))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmem))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmem))))
  · rintro (h | h | h | h | h | h)
    · exact ⟨(a, b, c), h, by simp⟩
    · exact ⟨(a, c, b), h, by simp⟩
    · exact ⟨(b, a, c), h, by simp⟩
    · exact ⟨(b, c, a), h, by simp⟩
    · exact ⟨(c, a, b), h, by simp⟩
    · exact ⟨(c, b, a), h, by simp⟩

private def findThird (T : List (Fin 19 × Fin 19 × Fin 19)) (a b : Fin 19) : Fin 19 :=
  match T.find? fun t =>
      (t.1 == a && t.2.1 == b) || (t.1 == b && t.2.1 == a) ||
      (t.1 == a && t.2.2 == b) || (t.1 == b && t.2.2 == a) ||
      (t.2.1 == a && t.2.2 == b) || (t.2.1 == b && t.2.2 == a) with
  | none => 0
  | some t =>
    if (t.1 == a && t.2.1 == b) || (t.1 == b && t.2.1 == a) then t.2.2
    else if (t.1 == a && t.2.2 == b) || (t.1 == b && t.2.2 == a) then t.2.1
    else t.1

private def checkDistinctB (T : List (Fin 19 × Fin 19 × Fin 19)) : Bool :=
  T.all fun t => t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2

private def checkSTSB (T : List (Fin 19 × Fin 19 × Fin 19)) : Bool :=
  checkDistinctB T &&
  (List.finRange 19).all fun a =>
    (List.finRange 19).all fun b =>
      if a == b then true
      else
        let c := findThird T a b
        hasTripleB T a b c &&
        T.all fun t =>
          if (t.1 == a && t.2.1 == b) || (t.1 == b && t.2.1 == a) then t.2.2 == c
          else if (t.1 == a && t.2.2 == b) || (t.1 == b && t.2.2 == a) then t.2.1 == c
          else if (t.2.1 == a && t.2.2 == b) || (t.2.1 == b && t.2.2 == a) then t.1 == c
          else true

private lemma isSTS_of_checkSTSB {T : List (Fin 19 × Fin 19 × Fin 19)} (h : checkSTSB T = true) :
    IsSTS T := by
  unfold checkSTSB checkDistinctB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_imp_iff,
    bne_iff_ne] at h
  rcases h with ⟨hdist, hpair⟩
  refine ⟨fun t ht => ?_, fun a b hab => ?_⟩
  · have := hdist t ht
    exact ⟨this.1.1, this.1.2, this.2⟩
  · have hpb := hpair a b
    have hab_b : (a == b) = false := beq_false_of_ne hab
    rw [hab_b] at hpb
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hpb
    refine ⟨findThird T a b, (hasTripleB_eq_true_iff T a b _).mp hpb.1, ?_⟩
    intro c hc
    rw [← hasTripleB_eq_true_iff] at hc
    unfold hasTripleB at hc
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨t, ht, hcase⟩ := hc
    have ht_eq := hpb.2 t ht
    rcases hcase with (((((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) |
      ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;>
      subst h1 <;> subst h2 <;> subst h3 <;>
      simp only [beq_self_eq_true, Bool.and_self, Bool.true_or, Bool.or_true,
        ↓reduceIte, beq_iff_eq] at ht_eq
    · exact ht_eq
    · have hba : (t.1 == t.2.2) = false := beq_false_of_ne (hdist t ht).1.2
      have hab' : (t.2.1 == t.2.2) = false := beq_false_of_ne (hdist t ht).2
      simp only [hba, hab', Bool.and_false, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at ht_eq
      exact ht_eq
    · exact ht_eq
    · have h12 : (t.1 == t.2.1) = false := beq_false_of_ne (hdist t ht).1.1
      have h13 : (t.1 == t.2.2) = false := beq_false_of_ne (hdist t ht).1.2
      simp only [h12, h13, Bool.and_false, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at ht_eq
      exact ht_eq
    · have h21 : (t.2.1 == t.1) = false := beq_false_of_ne (hdist t ht).1.1.symm
      have h23 : (t.2.1 == t.2.2) = false := beq_false_of_ne (hdist t ht).2
      simp only [h21, h23, Bool.and_false, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at ht_eq
      exact ht_eq
    · have h12 : (t.1 == t.2.1) = false := beq_false_of_ne (hdist t ht).1.1
      have h13 : (t.1 == t.2.2) = false := beq_false_of_ne (hdist t ht).1.2
      simp only [h12, h13, Bool.and_false, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at ht_eq
      exact ht_eq

private def checkVeblenZeroB (T : List (Fin 19 × Fin 19 × Fin 19)) : Bool :=
  (List.finRange 19).all fun a =>
    if a == 0 then true
    else
      let b := findThird T 0 a
      (List.finRange 19).all fun c =>
        if c == 0 || c == a then true
        else
          let d := findThird T 0 c
          let t := findThird T a c
          hasTripleB T t b d

private lemma isTriple_ne {T : List (Fin 19 × Fin 19 × Fin 19)} (hsts : IsSTS T)
    {a b c : Fin 19} (h : IsTriple T a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rcases h with h | h | h | h | h | h <;> have hd := hsts.1 _ h
  · exact ⟨hd.1, hd.2.1, hd.2.2⟩
  · exact ⟨hd.2.1, hd.1, hd.2.2.symm⟩
  · exact ⟨hd.1.symm, hd.2.2, hd.2.1⟩
  · exact ⟨hd.2.2, hd.1.symm, hd.2.1.symm⟩
  · exact ⟨hd.2.1.symm, hd.2.2.symm, hd.1⟩
  · exact ⟨hd.2.2.symm, hd.2.1.symm, hd.1.symm⟩

private lemma isTriple_symm_132 {T : List (Fin 19 × Fin 19 × Fin 19)} {a b c : Fin 19}
    (h : IsTriple T a b c) : IsTriple T a c b := by
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

private lemma isTriple_symm_213 {T : List (Fin 19 × Fin 19 × Fin 19)} {a b c : Fin 19}
    (h : IsTriple T a b c) : IsTriple T b a c := by
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

private lemma isVeblenZero_of_check {T : List (Fin 19 × Fin 19 × Fin 19)}
    (hsts_b : checkSTSB T = true) (hveb_b : checkVeblenZeroB T = true) :
    IsVeblenPoint T 0 := by
  have hsts : IsSTS T := isSTS_of_checkSTSB hsts_b
  have huniq : ∀ x y z : Fin 19, x ≠ y → IsTriple T x y z → z = findThird T x y := by
    intro x y z hxy htr
    unfold checkSTSB at hsts_b
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_imp_iff] at hsts_b
    have hxy_b : (x == y) = false := beq_false_of_ne hxy
    have hpb := hsts_b.2 x y
    rw [hxy_b] at hpb
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpb
    have hft : IsTriple T x y (findThird T x y) := (hasTripleB_eq_true_iff T x y _).mp hpb.1
    obtain ⟨c₀, _, hc₀⟩ := hsts.2 x y hxy
    exact (hc₀ z htr).trans (hc₀ (findThird T x y) hft).symm
  intro a b c d t h1 h2 h3
  have ha0 : a ≠ 0 := (isTriple_ne hsts h1).1.symm
  have hc0 : c ≠ 0 := (isTriple_ne hsts h2).1.symm
  have hac : c ≠ a := (isTriple_ne hsts h3).2.2.symm
  have hb : b = findThird T 0 a := huniq 0 a b ha0.symm h1
  have hd : d = findThird T 0 c := huniq 0 c d hc0.symm h2
  have ht : t = findThird T a c :=
    huniq a c t hac.symm (isTriple_symm_132 (isTriple_symm_213 (isTriple_symm_132 h3)))
  unfold checkVeblenZeroB at hveb_b
  simp only [List.all_eq_true, List.mem_finRange, true_imp_iff] at hveb_b
  have hstep := hveb_b a
  rw [beq_false_of_ne ha0] at hstep
  simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_finRange,
    true_imp_iff] at hstep
  have hstep2 := hstep c
  rw [beq_false_of_ne hc0, beq_false_of_ne hac] at hstep2
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep2
  rw [hb, hd, ht]
  exact (hasTripleB_eq_true_iff T _ _ _).mp hstep2

private def nonVeblenWitness : Fin 19 → Fin 19 × Fin 19 × Fin 19 × Fin 19 × Fin 19 :=
  ![(0, 0, 0, 0, 0),
    (2, 3, 4, 7, 9), (1, 3, 4, 9, 7), (1, 2, 4, 8, 7), (1, 7, 2, 9, 3),
    (1, 9, 2, 8, 3), (1, 8, 2, 7, 3), (1, 4, 2, 6, 3), (1, 6, 2, 5, 3),
    (1, 5, 2, 4, 3), (2, 12, 4, 16, 9), (1, 12, 4, 18, 7), (1, 11, 4, 17, 7),
    (1, 16, 2, 18, 3), (1, 18, 2, 17, 3), (1, 17, 2, 16, 3), (1, 13, 2, 15, 3),
    (1, 15, 2, 14, 3), (1, 14, 2, 13, 3)]

private def checkNonVeblenB (T : List (Fin 19 × Fin 19 × Fin 19)) : Bool :=
  (List.finRange 19).all fun x =>
    if x == 0 then true
    else
      let w := nonVeblenWitness x
      hasTripleB T x w.1 w.2.1 &&
      hasTripleB T x w.2.2.1 w.2.2.2.1 &&
      hasTripleB T w.2.2.2.2 w.1 w.2.2.1 &&
      !(hasTripleB T w.2.2.2.2 w.2.1 w.2.2.2.1)

private lemma not_veblen_of_check {T : List (Fin 19 × Fin 19 × Fin 19)}
    (h : checkNonVeblenB T = true) {x : Fin 19} (hx : x ≠ 0) :
    ¬ IsVeblenPoint T x := by
  unfold checkNonVeblenB at h
  simp only [List.all_eq_true, List.mem_finRange, true_imp_iff] at h
  have hx' := h x
  rw [beq_false_of_ne hx] at hx'
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hx'
  intro hveb
  let w := nonVeblenWitness x
  have hres := hveb w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
    ((hasTripleB_eq_true_iff T _ _ _).mp hx'.1.1.1)
    ((hasTripleB_eq_true_iff T _ _ _).mp hx'.1.1.2)
    ((hasTripleB_eq_true_iff T _ _ _).mp hx'.1.2)
  have htrue := (hasTripleB_eq_true_iff T _ _ _).mpr hres
  rw [hx'.2] at htrue
  exact Bool.false_ne_true htrue

private lemma verify_table (T : List (Fin 19 × Fin 19 × Fin 19))
    (h1 : checkSTSB T = true) (h2 : T.length = 57)
    (h3 : checkVeblenZeroB T = true) (h4 : checkNonVeblenB T = true) :
    IsSTS T ∧ T.length = 57 ∧ ∀ x : Fin 19, IsVeblenPoint T x ↔ x = 0 := by
  refine ⟨isSTS_of_checkSTSB h1, h2, fun x => ?_⟩
  constructor
  · intro hv
    by_contra hx0
    exact not_veblen_of_check h4 hx0 hv
  · rintro rfl
    exact isVeblenZero_of_check h1 h3

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_16307.main := by
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl
  · exact verify_table S0 (by decide) (by decide) (by decide) (by decide)
  · exact verify_table S1 (by decide) (by decide) (by decide) (by decide)
  · exact verify_table S2 (by decide) (by decide) (by decide) (by decide)

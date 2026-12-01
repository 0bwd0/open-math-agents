import OMAStatements.S_mo_66390
import Mathlib

open OMA.S_mo_66390

private lemma isSigma_props :
    ∀ n : ℕ, 0 < n →
      IsSigma n ∅ ∧
      IsSigma n Set.univ ∧
      (∀ s t, IsSigma n s → IsSigma n t → IsSigma n (s ∪ t)) ∧
      (∀ s t, IsSigma n s → IsSigma n t → IsSigma n (s ∩ t)) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero =>
      refine ⟨isOpen_empty, isOpen_univ, ?_, ?_⟩
      · intro s t hs ht; exact hs.union ht
      · intro s t hs ht; exact hs.inter ht
    | succ k =>
      obtain ⟨hempty, huniv, hunion, _⟩ := ih (Nat.succ_pos k)
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact ⟨fun _ => ∅, fun _ => by simpa using huniv, by simp⟩
      · exact ⟨fun _ => Set.univ, fun _ => by simpa using hempty, (Set.iUnion_const Set.univ).symm⟩
      · rintro s t ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        refine ⟨fun m => if m % 2 = 0 then f (m / 2) else g (m / 2), ?_, ?_⟩
        · intro m
          by_cases hm : m % 2 = 0
          · simp [hm, hf]
          · simp [hm, hg]
        · ext x
          simp only [Set.mem_union, Set.mem_iUnion]
          constructor
          · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
            · refine ⟨2 * i, ?_⟩
              have h1 : (2 * i) % 2 = 0 := by omega
              have h2 : (2 * i) / 2 = i := by omega
              simp [h1, h2, hi]
            · refine ⟨2 * j + 1, ?_⟩
              have h2 : (2 * j + 1) / 2 = j := by omega
              simp [h2, hj]
          · rintro ⟨m, hm⟩
            by_cases h1 : m % 2 = 0
            · simp only [h1, ↓reduceIte] at hm
              exact Or.inl ⟨m / 2, hm⟩
            · simp only [h1, ↓reduceIte] at hm
              exact Or.inr ⟨m / 2, hm⟩
      · rintro s t ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        refine ⟨fun m => f (Nat.unpair m).1 ∩ g (Nat.unpair m).2, ?_, ?_⟩
        · intro m
          rw [Set.compl_inter]
          exact hunion _ _ (hf _) (hg _)
        · ext x
          simp only [Set.mem_inter_iff, Set.mem_iUnion]
          constructor
          · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
            exact ⟨Nat.pair i j, by simpa [Nat.unpair_pair] using ⟨hi, hj⟩⟩
          · rintro ⟨m, hm1, hm2⟩
            exact ⟨⟨_, hm1⟩, ⟨_, hm2⟩⟩

private lemma isDelta_empty {n : ℕ} (hn : 0 < n) : IsDelta n ∅ := by
  have h := isSigma_props n hn
  exact ⟨h.1, by simpa [IsPi] using h.2.1⟩

private lemma isDelta_univ {n : ℕ} (hn : 0 < n) : IsDelta n Set.univ := by
  have h := isSigma_props n hn
  exact ⟨h.2.1, by simpa [IsPi] using h.1⟩

private lemma isDelta_compl {n : ℕ} {s : Set BaireSpace} (hs : IsDelta n s) :
    IsDelta n sᶜ :=
  ⟨hs.2, by simpa [IsPi] using hs.1⟩

private lemma isDelta_union {n : ℕ} (hn : 0 < n) {s t : Set BaireSpace}
    (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s ∪ t) := by
  have h := isSigma_props n hn
  refine ⟨h.2.2.1 _ _ hs.1 ht.1, ?_⟩
  rw [IsPi, Set.compl_union]
  exact h.2.2.2 _ _ hs.2 ht.2

private lemma isDelta_inter {n : ℕ} (hn : 0 < n) {s t : Set BaireSpace}
    (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s ∩ t) := by
  have h := isSigma_props n hn
  refine ⟨h.2.2.2 _ _ hs.1 ht.1, ?_⟩
  rw [IsPi, Set.compl_inter]
  exact h.2.2.1 _ _ hs.2 ht.2

private lemma isDelta_sdiff {n : ℕ} (hn : 0 < n) {s t : Set BaireSpace}
    (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s \ t) :=
  isDelta_inter hn hs (isDelta_compl ht)

private lemma isDelta_biUnion_finset {n : ℕ} (hn : 0 < n) {ι : Type*}
    (I : Finset ι) (f : ι → Set BaireSpace) (hf : ∀ i ∈ I, IsDelta n (f i)) :
    IsDelta n (⋃ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using isDelta_empty hn
  | @insert a I ha ih =>
    rw [Finset.set_biUnion_insert]
    exact isDelta_union hn (hf a (Finset.mem_insert_self a I))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isDelta_biInter_finset {n : ℕ} (hn : 0 < n) {ι : Type*}
    (I : Finset ι) (f : ι → Set BaireSpace) (hf : ∀ i ∈ I, IsDelta n (f i)) :
    IsDelta n (⋂ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using isDelta_univ hn
  | @insert a I ha ih =>
    rw [Finset.set_biInter_insert]
    exact isDelta_inter hn (hf a (Finset.mem_insert_self a I))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem OMA.solution : type_of% @OMA.S_mo_66390.main := by
  intro n hn S X Y hX hY hSX hSY
  let F : ℕ → ℕ → Set BaireSpace := fun i k => ⋂ j ∈ Finset.range (k + 1), X i j
  let H : ℕ → ℕ → Set BaireSpace := fun i k => ⋂ j ∈ Finset.range (k + 1), (Y i j)ᶜ
  let A : ℕ → Set BaireSpace := fun k =>
    ⋃ i ∈ Finset.range (k + 1), (F i k \ ⋃ i' ∈ Finset.range i, H i' k)
  let Z : ℕ → ℕ → Set BaireSpace := fun i j => A (i + j)
  have hA_delta : ∀ k, IsDelta n (A k) := by
    intro k
    refine isDelta_biUnion_finset hn _ _ fun i _ => ?_
    refine isDelta_sdiff hn ?_ ?_
    · exact isDelta_biInter_finset hn _ _ fun j _ => hX i j
    · refine isDelta_biUnion_finset hn _ _ fun i' _ => ?_
      exact isDelta_biInter_finset hn _ _ fun j _ => isDelta_compl (hY i' j)
  have h_in : ∀ x ∈ S, ∃ K, ∀ k ≥ K, x ∈ A k := by
    intro x hx
    have hxX : x ∈ ⋃ i, ⋂ j, X i j := hSX ▸ hx
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hxX
    simp only [Set.mem_iInter] at hi₀
    have hxY : ∀ i, ∃ j, x ∈ Y i j := by
      have h' : x ∈ ⋂ i, ⋃ j, Y i j := hSY ▸ hx
      simpa only [Set.mem_iInter, Set.mem_iUnion] using h'
    choose J hJ using hxY
    refine ⟨max i₀ ((Finset.range i₀).sup J), fun k hk => ?_⟩
    simp only [A, Set.mem_iUnion, Set.mem_sdiff]
    refine ⟨i₀, Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · simp only [F, Set.mem_iInter]
      intro j _
      exact hi₀ j
    · simp only [not_exists]
      intro i' hi' hH
      have hJle : J i' ≤ (Finset.range i₀).sup J := Finset.le_sup hi'
      simp only [H, Set.mem_iInter, Set.mem_compl_iff] at hH
      exact hH (J i') (Finset.mem_range.mpr (by omega)) (hJ i')
  have h_out : ∀ x, x ∉ S → ∃ K, ∀ k ≥ K, x ∉ A k := by
    intro x hx
    have hxY : x ∉ ⋂ i, ⋃ j, Y i j := by rwa [← hSY]
    simp only [Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hxY
    obtain ⟨i₁, hi₁⟩ := hxY
    have hxX : ∀ i, ∃ j, x ∉ X i j := by
      have h' : x ∉ ⋃ i, ⋂ j, X i j := by rwa [← hSX]
      simpa only [Set.mem_iUnion, Set.mem_iInter, not_exists, not_forall] using h'
    choose J hJ using hxX
    refine ⟨max i₁ ((Finset.range (i₁ + 1)).sup J), fun k hk hAk => ?_⟩
    simp only [A, Set.mem_iUnion, Set.mem_sdiff] at hAk
    obtain ⟨i, _, hF, hnotH⟩ := hAk
    rcases le_or_gt i i₁ with hle | hgt
    · have hi_mem : i ∈ Finset.range (i₁ + 1) := Finset.mem_range.mpr (by omega)
      have hJle : J i ≤ (Finset.range (i₁ + 1)).sup J := Finset.le_sup hi_mem
      simp only [F, Set.mem_iInter] at hF
      exact hJ i (hF (J i) (Finset.mem_range.mpr (by omega)))
    · simp only [not_exists] at hnotH
      apply hnotH i₁ (Finset.mem_range.mpr hgt)
      simp only [H, Set.mem_iInter, Set.mem_compl_iff]
      intro j _
      exact hi₁ j
  refine ⟨Z, fun i j => hA_delta (i + j), ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_iInter, Z]
    constructor
    · intro hx
      obtain ⟨K, hK⟩ := h_in x hx
      exact ⟨K, fun j => hK (K + j) (by omega)⟩
    · rintro ⟨i, hi⟩
      by_contra hx
      obtain ⟨K, hK⟩ := h_out x hx
      exact hK (i + K) (by omega) (hi K)
  · ext x
    simp only [Set.mem_iInter, Set.mem_iUnion, Z]
    constructor
    · intro hx i
      obtain ⟨K, hK⟩ := h_in x hx
      exact ⟨K, hK (i + K) (by omega)⟩
    · intro h
      by_contra hx
      obtain ⟨K, hK⟩ := h_out x hx
      obtain ⟨j, hj⟩ := h K
      exact hK (K + j) (by omega) hj

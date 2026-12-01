import OMAStatements.S_mo_497814
import Mathlib

open OMA.S_mo_497814

private noncomputable abbrev Sq : ℕ → SteenrodAlgebra := OMA.S_mo_497814.sq

private lemma Sq_zero : Sq 0 = 1 := by
  have h := RingQuot.mkAlgHom_rel (ZMod 2) AdemRel.sq_zero
  simpa [Sq, OMA.S_mo_497814.sq] using h

private lemma Sq_adem (a b : ℕ) (ha : 0 < a) (hab : a < 2 * b) :
    Sq a * Sq b =
      ∑ c ∈ Finset.range (a / 2 + 1),
        ((Nat.choose (b - c - 1) (a - 2 * c) : ℕ) : ZMod 2) •
          (Sq (a + b - c) * Sq c) := by
  have h := RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.adem a b ha hab)
  simpa [Sq, OMA.S_mo_497814.sq, map_mul, map_sum, map_smul] using h

private lemma sqSeq_nil : sqSeq [] = 1 := by
  simp [sqSeq]

private lemma sqSeq_cons (a : ℕ) (I : List ℕ) : sqSeq (a :: I) = Sq a * sqSeq I := by
  simp [sqSeq, Sq]

private lemma add_self_steenrod (x : SteenrodAlgebra) : x + x = 0 := by
  have h : ((1 : ZMod 2) + (1 : ZMod 2)) • x = 0 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, zero_smul]
  simpa [add_smul] using h

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma finset_sum_symmDiff (A B : Finset (List ℕ)) :
    (∑ J ∈ A, sqSeq J) + (∑ J ∈ B, sqSeq J) = ∑ J ∈ symmDiff A B, sqSeq J := by
  classical
  have hA : ∑ J ∈ A, sqSeq J = (∑ J ∈ A \ B, sqSeq J) + (∑ J ∈ A ∩ B, sqSeq J) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∑ J ∈ B, sqSeq J = (∑ J ∈ B \ A, sqSeq J) + (∑ J ∈ A ∩ B, sqSeq J) := by
    rw [Finset.inter_comm A B, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hU : ∑ J ∈ symmDiff A B, sqSeq J = (∑ J ∈ A \ B, sqSeq J) + (∑ J ∈ B \ A, sqSeq J) := by
    rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
  rw [hA, hB, hU]
  calc
    (∑ J ∈ A \ B, sqSeq J) + (∑ J ∈ A ∩ B, sqSeq J) +
        ((∑ J ∈ B \ A, sqSeq J) + (∑ J ∈ A ∩ B, sqSeq J))
      = (∑ J ∈ A \ B, sqSeq J) + (∑ J ∈ B \ A, sqSeq J) +
          ((∑ J ∈ A ∩ B, sqSeq J) + (∑ J ∈ A ∩ B, sqSeq J)) := by abel
    _ = (∑ J ∈ A \ B, sqSeq J) + (∑ J ∈ B \ A, sqSeq J) := by
        rw [add_self_steenrod, add_zero]

private lemma collapse_finset_sum {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (S : ι → Finset (List ℕ)) :
    ∃ T : Finset (List ℕ),
      (∑ i ∈ t, ∑ J ∈ S i, sqSeq J) = ∑ J ∈ T, sqSeq J ∧
      ∀ J ∈ T, ∃ i ∈ t, J ∈ S i := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp, by simp⟩
  | @insert a s has ih =>
    obtain ⟨T', hsum, hmem⟩ := ih
    refine ⟨symmDiff (S a) T', ?_, ?_⟩
    · rw [Finset.sum_insert has, hsum, finset_sum_symmDiff]
    · intro J hJ
      rw [Finset.mem_symmDiff] at hJ
      rcases hJ with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · obtain ⟨i, hi, hJi⟩ := hmem J h2
        exact ⟨i, Finset.mem_insert_of_mem hi, hJi⟩

private lemma admissible_head_pos {a : ℕ} {I : List ℕ} (h : IsAdmissible (a :: I)) : 0 < a := by
  induction I generalizing a with
  | nil => exact h
  | cons b rest ih =>
    obtain ⟨hab, hb⟩ := h
    have hbpos : 0 < b := ih hb
    omega

private lemma admissible_last_pos {I : List ℕ} (h : IsAdmissible I) (hne : I ≠ []) :
    0 < I.getLast hne := by
  induction I with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => exact h
    | cons b tail =>
      exact ih h.2 (List.cons_ne_nil b tail)

private lemma admissible_sum_le :
    ∀ {a : ℕ} {I : List ℕ}, IsAdmissible (a :: I) →
      (a :: I).sum + (a :: I).getLast (List.cons_ne_nil a I) ≤ 2 * a := by
  intro a I
  induction I generalizing a with
  | nil =>
    intro _
    simp
    omega
  | cons b rest ih =>
    intro h
    obtain ⟨hab, hb⟩ := h
    have hrec := ih hb
    simp only [List.sum_cons, List.getLast_cons (List.cons_ne_nil b rest)] at hrec ⊢
    omega

private lemma strong_adem_expansion :
    ∀ (m : ℕ), 1 ≤ m →
    ∀ (s : ℕ) (a : ℕ) (J : List ℕ),
      IsAdmissible J →
      (hJne : J ≠ []) →
      J.length = m →
      J.sum = s →
      J.sum ≤ a →
      ∃ S : Finset (List ℕ),
        (∀ L ∈ S, IsAdmissible L) ∧
        Sq a * sqSeq J = ∑ L ∈ S, sqSeq L ∧
        (∀ L ∈ S, L.length = m + 1) ∧
        (∀ L ∈ S, L.sum = a + J.sum) ∧
        (∀ L ∈ S, ∀ (hL : L ≠ []), min (J.getLast hJne) (a - J.sum + 1) ≤ L.getLast hL) := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ihm =>
    intro s
    induction s using Nat.strong_induction_on with
    | h s ihs =>
      intro a J hJ hJne hlen hsum ha
      cases J with
      | nil => exact absurd rfl hJne
      | cons j₁ J' =>
        have hj₁_pos : 0 < j₁ := admissible_head_pos hJ
        have hlast_pos : 0 < (j₁ :: J').getLast hJne := admissible_last_pos hJ hJne
        by_cases h2 : 2 * j₁ ≤ a
        · refine ⟨{a :: j₁ :: J'}, ?_, ?_, ?_, ?_, ?_⟩
          · intro L hL
            rw [Finset.mem_singleton] at hL
            subst hL
            exact ⟨h2, hJ⟩
          · simp [sqSeq_cons]
          · intro L hL
            rw [Finset.mem_singleton] at hL
            subst hL
            simp [hlen]
          · intro L hL
            rw [Finset.mem_singleton] at hL
            subst hL
            simp
          · intro L hL hLne
            rw [Finset.mem_singleton] at hL
            subst hL
            simp only [List.getLast_cons hJne]
            exact Nat.min_le_left _ _
        · push Not at h2
          have ha_pos : 0 < a := by
            simp only [List.sum_cons] at ha
            omega
          have hadem := Sq_adem a j₁ ha_pos h2
          have hmul : Sq a * sqSeq (j₁ :: J') =
              ∑ c ∈ Finset.range (a / 2 + 1),
                ((Nat.choose (j₁ - c - 1) (a - 2 * c) : ℕ) : ZMod 2) •
                  (Sq (a + j₁ - c) * (Sq c * sqSeq J')) := by
            rw [sqSeq_cons, ← mul_assoc, hadem, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [smul_mul_assoc, mul_assoc]
          have hterm : ∀ c ∈ Finset.range (a / 2 + 1),
              ∃ Sc : Finset (List ℕ),
                (∀ L ∈ Sc, IsAdmissible L) ∧
                ((Nat.choose (j₁ - c - 1) (a - 2 * c) : ℕ) : ZMod 2) •
                  (Sq (a + j₁ - c) * (Sq c * sqSeq J')) = ∑ L ∈ Sc, sqSeq L ∧
                (∀ L ∈ Sc, L.length = m + 1) ∧
                (∀ L ∈ Sc, L.sum = a + (j₁ :: J').sum) ∧
                (∀ L ∈ Sc, ∀ (hL : L ≠ []),
                  min ((j₁ :: J').getLast hJne) (a - (j₁ :: J').sum + 1) ≤ L.getLast hL) := by
            intro c hc
            rw [Finset.mem_range] at hc
            by_cases hch : ((Nat.choose (j₁ - c - 1) (a - 2 * c) : ℕ) : ZMod 2) = 0
            · refine ⟨∅, by simp, ?_, by simp, by simp, by simp⟩
              rw [hch, zero_smul, Finset.sum_empty]
            · have hch1 : ((Nat.choose (j₁ - c - 1) (a - 2 * c) : ℕ) : ZMod 2) = 1 :=
                zmod2_eq_one_of_ne_zero hch
              have hch_ne : Nat.choose (j₁ - c - 1) (a - 2 * c) ≠ 0 := by
                intro hz
                apply hch
                simp [hz]
              have hle_choose : a - 2 * c ≤ j₁ - c - 1 := by
                by_contra hgt
                push Not at hgt
                exact hch_ne (Nat.choose_eq_zero_of_lt hgt)
              have hc2 : 2 * c ≤ a := by omega
              have hcj₁ : c < j₁ := by omega
              have hj₁_le_a : j₁ ≤ a := by
                simp only [List.sum_cons] at ha
                omega
              have hc_lb : a - j₁ + 1 ≤ c := by omega
              rw [hch1, one_smul]
              cases J' with
              | nil =>
                have hm1 : m = 1 := by simpa using hlen.symm
                have hc_pos : 0 < c := by omega
                refine ⟨{[a + j₁ - c, c]}, ?_, ?_, ?_, ?_, ?_⟩
                · intro L hL
                  rw [Finset.mem_singleton] at hL
                  subst hL
                  exact ⟨by omega, hc_pos⟩
                · simp [sqSeq_cons, sqSeq_nil]
                · intro L hL
                  rw [Finset.mem_singleton] at hL
                  subst hL
                  simp [hm1]
                · intro L hL
                  rw [Finset.mem_singleton] at hL
                  subst hL
                  simp
                  omega
                · intro L hL hLne
                  rw [Finset.mem_singleton] at hL
                  subst hL
                  simp only [List.getLast_cons (List.cons_ne_nil c []), List.getLast_singleton,
                    List.sum_cons, List.sum_nil, add_zero]
                  exact le_trans (Nat.min_le_right _ _) hc_lb
              | cons j₂ tail =>
                have hJ''ne : j₂ :: tail ≠ [] := List.cons_ne_nil j₂ tail
                have hJ''_adm : IsAdmissible (j₂ :: tail) := hJ.2
                have h2j₂ : 2 * j₂ ≤ j₁ := hJ.1
                have hlen'' : (j₂ :: tail).length = m - 1 := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                have hm_ge2 : 2 ≤ m := by
                  simp only [List.length_cons] at hlen
                  omega
                have hJ''_sum_le : (j₂ :: tail).sum + (j₂ :: tail).getLast hJ''ne ≤ j₁ := by
                  have h1 := admissible_sum_le hJ''_adm
                  omega
                have hJ''_le_c : (j₂ :: tail).sum ≤ c := by
                  simp only [List.sum_cons] at ha ⊢
                  omega
                obtain ⟨SK, hSK_adm, hSK_eq, hSK_len, hSK_sum, hSK_last⟩ :=
                  ihm (m - 1) (by omega) (by omega) (j₂ :: tail).sum c (j₂ :: tail)
                    hJ''_adm hJ''ne hlen'' rfl hJ''_le_c
                have hmulK : Sq (a + j₁ - c) * (Sq c * sqSeq (j₂ :: tail)) =
                    ∑ K ∈ SK, Sq (a + j₁ - c) * sqSeq K := by
                  rw [hSK_eq, Finset.mul_sum]
                have hKterm : ∀ K ∈ SK,
                    ∃ SL : Finset (List ℕ),
                      (∀ L ∈ SL, IsAdmissible L) ∧
                      Sq (a + j₁ - c) * sqSeq K = ∑ L ∈ SL, sqSeq L ∧
                      (∀ L ∈ SL, L.length = m + 1) ∧
                      (∀ L ∈ SL, L.sum = a + (j₁ :: j₂ :: tail).sum) ∧
                      (∀ L ∈ SL, ∀ (hL : L ≠ []),
                        min ((j₁ :: j₂ :: tail).getLast hJne) (a - (j₁ :: j₂ :: tail).sum + 1) ≤
                          L.getLast hL) := by
                  intro K hK
                  have hK_adm := hSK_adm K hK
                  have hK_len : K.length = m := by
                    have := hSK_len K hK
                    omega
                  have hK_ne : K ≠ [] := by
                    intro hnil
                    rw [hnil] at hK_len
                    simp at hK_len
                    omega
                  have hK_sum : K.sum = c + (j₂ :: tail).sum := hSK_sum K hK
                  have hK_sum_lt : K.sum < s := by
                    rw [hK_sum, ← hsum]
                    simp only [List.sum_cons]
                    omega
                  have hK_sum_le_a' : K.sum ≤ a + j₁ - c := by
                    rw [hK_sum]
                    omega
                  obtain ⟨SL, hSL_adm, hSL_eq, hSL_len, hSL_sum, hSL_last⟩ :=
                    ihs K.sum hK_sum_lt (a + j₁ - c) K hK_adm hK_ne hK_len rfl hK_sum_le_a'
                  refine ⟨SL, hSL_adm, hSL_eq, hSL_len, ?_, ?_⟩
                  · intro L hL
                    have hLs := hSL_sum L hL
                    rw [hK_sum] at hLs
                    simp only [List.sum_cons] at hLs ⊢
                    omega
                  · intro L hL hLne
                    have hLl := hSL_last L hL hLne
                    have hKl := hSK_last K hK hK_ne
                    have hlast_eq : (j₁ :: j₂ :: tail).getLast hJne = (j₂ :: tail).getLast hJ''ne :=
                      List.getLast_cons hJ''ne
                    rw [hlast_eq]
                    have h1 : min ((j₂ :: tail).getLast hJ''ne) (a - (j₁ :: j₂ :: tail).sum + 1) ≤
                        K.getLast hK_ne := by
                      refine le_trans ?_ hKl
                      apply min_le_min_left
                      simp only [List.sum_cons]
                      omega
                    have h2' : min ((j₂ :: tail).getLast hJ''ne) (a - (j₁ :: j₂ :: tail).sum + 1) ≤
                        (a + j₁ - c) - K.sum + 1 := by
                      refine le_trans (Nat.min_le_left _ _) ?_
                      rw [hK_sum]
                      omega
                    exact le_trans (le_min h1 h2') hLl
                choose SL hSL using hKterm
                have hmulK2 : Sq (a + j₁ - c) * (Sq c * sqSeq (j₂ :: tail)) =
                    ∑ K ∈ SK.attach, ∑ L ∈ SL K.1 K.2, sqSeq L := by
                  rw [hmulK, ← Finset.sum_attach SK (fun K => Sq (a + j₁ - c) * sqSeq K)]
                  refine Finset.sum_congr rfl fun K _ => (hSL K.1 K.2).2.1
                obtain ⟨Sc, hSc_eq, hSc_mem⟩ :=
                  collapse_finset_sum SK.attach (fun K => SL K.1 K.2)
                refine ⟨Sc, ?_, ?_, ?_, ?_, ?_⟩
                · intro L hL
                  obtain ⟨K, _, hLK⟩ := hSc_mem L hL
                  exact (hSL K.1 K.2).1 L hLK
                · rw [hmulK2, hSc_eq]
                · intro L hL
                  obtain ⟨K, _, hLK⟩ := hSc_mem L hL
                  exact (hSL K.1 K.2).2.2.1 L hLK
                · intro L hL
                  obtain ⟨K, _, hLK⟩ := hSc_mem L hL
                  exact (hSL K.1 K.2).2.2.2.1 L hLK
                · intro L hL hLne
                  obtain ⟨K, _, hLK⟩ := hSc_mem L hL
                  exact (hSL K.1 K.2).2.2.2.2 L hLK hLne
          choose Sc hSc using hterm
          have hmul2 : Sq a * sqSeq (j₁ :: J') =
              ∑ c ∈ (Finset.range (a / 2 + 1)).attach, ∑ L ∈ Sc c.1 c.2, sqSeq L := by
            rw [hmul, ← Finset.sum_attach (Finset.range (a / 2 + 1))]
            refine Finset.sum_congr rfl fun c _ => (hSc c.1 c.2).2.1
          obtain ⟨S, hS_eq, hS_mem⟩ :=
            collapse_finset_sum (Finset.range (a / 2 + 1)).attach (fun c => Sc c.1 c.2)
          refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
          · intro L hL
            obtain ⟨c, _, hLc⟩ := hS_mem L hL
            exact (hSc c.1 c.2).1 L hLc
          · rw [hmul2, hS_eq]
          · intro L hL
            obtain ⟨c, _, hLc⟩ := hS_mem L hL
            exact (hSc c.1 c.2).2.2.1 L hLc
          · intro L hL
            obtain ⟨c, _, hLc⟩ := hS_mem L hL
            exact (hSc c.1 c.2).2.2.2.1 L hLc
          · intro L hL hLne
            obtain ⟨c, _, hLc⟩ := hS_mem L hL
            exact (hSc c.1 c.2).2.2.2.2 L hLc hLne

private lemma main_aux :
    ∀ (k : ℕ), 1 ≤ k →
    ∀ (n : ℕ) (I : List ℕ),
      IsAdmissible I →
      (hne : I ≠ []) →
      I.length = k →
      ∃ S : Finset (List ℕ),
        (∀ J ∈ S, IsAdmissible J) ∧
        Sq n * sqSeq I = ∑ J ∈ S, sqSeq J ∧
        (∀ J ∈ S, J.length = k ∨ J.length = k + 1) ∧
        (∀ J ∈ S, J.sum = n + I.sum) ∧
        (∀ J ∈ S, J.length = k → ∀ (hJ : J ≠ []), I.getLast hne ≤ J.getLast hJ) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro n I hI hne hlen
    cases I with
    | nil => exact absurd rfl hne
    | cons i₁ I' =>
      have hi₁_pos : 0 < i₁ := admissible_head_pos hI
      by_cases hn0 : n = 0
      · subst hn0
        refine ⟨{i₁ :: I'}, ?_, ?_, ?_, ?_, ?_⟩
        · intro J hJ
          rw [Finset.mem_singleton] at hJ
          subst hJ
          exact hI
        · simp [Sq_zero]
        · intro J hJ
          rw [Finset.mem_singleton] at hJ
          subst hJ
          exact Or.inl hlen
        · intro J hJ
          rw [Finset.mem_singleton] at hJ
          subst hJ
          simp
        · intro J hJ _ hJne
          rw [Finset.mem_singleton] at hJ
          subst hJ
          exact le_rfl
      · by_cases h2 : 2 * i₁ ≤ n
        · refine ⟨{n :: i₁ :: I'}, ?_, ?_, ?_, ?_, ?_⟩
          · intro J hJ
            rw [Finset.mem_singleton] at hJ
            subst hJ
            exact ⟨h2, hI⟩
          · simp [sqSeq_cons]
          · intro J hJ
            rw [Finset.mem_singleton] at hJ
            subst hJ
            exact Or.inr (by simp [hlen])
          · intro J hJ
            rw [Finset.mem_singleton] at hJ
            subst hJ
            simp
          · intro J hJ hJlen _
            rw [Finset.mem_singleton] at hJ
            subst hJ
            simp [hlen] at hJlen
        · push Not at h2
          have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          have hadem := Sq_adem n i₁ hn_pos h2
          have hmul : Sq n * sqSeq (i₁ :: I') =
              ∑ c ∈ Finset.range (n / 2 + 1),
                ((Nat.choose (i₁ - c - 1) (n - 2 * c) : ℕ) : ZMod 2) •
                  (Sq (n + i₁ - c) * (Sq c * sqSeq I')) := by
            rw [sqSeq_cons, ← mul_assoc, hadem, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [smul_mul_assoc, mul_assoc]
          have hterm : ∀ c ∈ Finset.range (n / 2 + 1),
              ∃ Sc : Finset (List ℕ),
                (∀ J ∈ Sc, IsAdmissible J) ∧
                ((Nat.choose (i₁ - c - 1) (n - 2 * c) : ℕ) : ZMod 2) •
                  (Sq (n + i₁ - c) * (Sq c * sqSeq I')) = ∑ J ∈ Sc, sqSeq J ∧
                (∀ J ∈ Sc, J.length = k ∨ J.length = k + 1) ∧
                (∀ J ∈ Sc, J.sum = n + (i₁ :: I').sum) ∧
                (∀ J ∈ Sc, J.length = k → ∀ (hJ : J ≠ []),
                  (i₁ :: I').getLast hne ≤ J.getLast hJ) := by
            intro c hc
            rw [Finset.mem_range] at hc
            by_cases hch : ((Nat.choose (i₁ - c - 1) (n - 2 * c) : ℕ) : ZMod 2) = 0
            · refine ⟨∅, by simp, ?_, by simp, by simp, by simp⟩
              rw [hch, zero_smul, Finset.sum_empty]
            · have hch1 : ((Nat.choose (i₁ - c - 1) (n - 2 * c) : ℕ) : ZMod 2) = 1 :=
                zmod2_eq_one_of_ne_zero hch
              have hc2 : 2 * c ≤ n := by omega
              have hci₁ : c < i₁ := by omega
              rw [hch1, one_smul]
              cases I' with
              | nil =>
                have hk1 : k = 1 := by simpa using hlen.symm
                by_cases hc0 : c = 0
                · subst hc0
                  refine ⟨{[n + i₁]}, ?_, ?_, ?_, ?_, ?_⟩
                  · intro J hJ
                    rw [Finset.mem_singleton] at hJ
                    subst hJ
                    show 0 < n + i₁
                    omega
                  · simp [Sq_zero, sqSeq_cons, sqSeq_nil]
                  · intro J hJ
                    rw [Finset.mem_singleton] at hJ
                    subst hJ
                    exact Or.inl (by simp [hk1])
                  · intro J hJ
                    rw [Finset.mem_singleton] at hJ
                    subst hJ
                    simp
                  · intro J hJ _ hJne
                    rw [Finset.mem_singleton] at hJ
                    subst hJ
                    simp
                · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
                  refine ⟨{[n + i₁ - c, c]}, ?_, ?_, ?_, ?_, ?_⟩
                  · intro J hJ
                    rw [Finset.mem_singleton] at hJ
                    subst hJ
                    exact ⟨by omega, hc_pos⟩
                  · simp [sqSeq_cons, sqSeq_nil]
                  · intro J hJ
                    rw [Finset.mem_singleton] at hJ
                    subst hJ
                    exact Or.inr (by simp [hk1])
                  · intro J hJ
                    rw [Finset.mem_singleton] at hJ
                    subst hJ
                    simp
                    omega
                  · intro J hJ hJlen _
                    rw [Finset.mem_singleton] at hJ
                    subst hJ
                    simp [hk1] at hJlen
              | cons i₂ tail =>
                have hI''ne : i₂ :: tail ≠ [] := List.cons_ne_nil i₂ tail
                have hI''_adm : IsAdmissible (i₂ :: tail) := hI.2
                have h2i₂ : 2 * i₂ ≤ i₁ := hI.1
                have hlen'' : (i₂ :: tail).length = k - 1 := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                have hk_ge2 : 2 ≤ k := by
                  simp only [List.length_cons] at hlen
                  omega
                by_cases hc0 : c = 0
                · subst hc0
                  refine ⟨{(n + i₁) :: i₂ :: tail}, ?_, ?_, ?_, ?_, ?_⟩
                  · intro J hJ
                    rw [Finset.mem_singleton] at hJ
                    subst hJ
                    exact ⟨by omega, hI''_adm⟩
                  · simp [Sq_zero, sqSeq_cons]
                  · intro J hJ
                    rw [Finset.mem_singleton] at hJ
                    subst hJ
                    exact Or.inl (by simpa using hlen)
                  · intro J hJ
                    rw [Finset.mem_singleton] at hJ
                    subst hJ
                    simp
                    omega
                  · intro J hJ _ hJne
                    rw [Finset.mem_singleton] at hJ
                    subst hJ
                    simp [List.getLast_cons hI''ne]
                · have hI''_sum_le : (i₂ :: tail).sum + (i₂ :: tail).getLast hI''ne ≤ i₁ := by
                    have h1 := admissible_sum_le hI''_adm
                    omega
                  obtain ⟨SJ, hSJ_adm, hSJ_eq, hSJ_len, hSJ_sum, hSJ_last⟩ :=
                    ihk (k - 1) (by omega) (by omega) c (i₂ :: tail) hI''_adm hI''ne hlen''
                  have hmulJ : Sq (n + i₁ - c) * (Sq c * sqSeq (i₂ :: tail)) =
                      ∑ J ∈ SJ, Sq (n + i₁ - c) * sqSeq J := by
                    rw [hSJ_eq, Finset.mul_sum]
                  have hJterm : ∀ J ∈ SJ,
                      ∃ SL : Finset (List ℕ),
                        (∀ L ∈ SL, IsAdmissible L) ∧
                        Sq (n + i₁ - c) * sqSeq J = ∑ L ∈ SL, sqSeq L ∧
                        (∀ L ∈ SL, L.length = k ∨ L.length = k + 1) ∧
                        (∀ L ∈ SL, L.sum = n + (i₁ :: i₂ :: tail).sum) ∧
                        (∀ L ∈ SL, L.length = k → ∀ (hL : L ≠ []),
                          (i₁ :: i₂ :: tail).getLast hne ≤ L.getLast hL) := by
                    intro J hJ
                    have hJ_adm := hSJ_adm J hJ
                    have hJ_len_or := hSJ_len J hJ
                    have hJ_len_pos : 1 ≤ J.length := by omega
                    have hJ_ne : J ≠ [] := by
                      intro hnil
                      rw [hnil] at hJ_len_pos
                      simp at hJ_len_pos
                    have hJ_sum : J.sum = c + (i₂ :: tail).sum := hSJ_sum J hJ
                    have hJ_sum_le : J.sum ≤ n + i₁ - c := by
                      rw [hJ_sum]
                      omega
                    obtain ⟨SL, hSL_adm, hSL_eq, hSL_len, hSL_sum, hSL_last⟩ :=
                      strong_adem_expansion J.length hJ_len_pos J.sum (n + i₁ - c) J
                        hJ_adm hJ_ne rfl rfl hJ_sum_le
                    refine ⟨SL, hSL_adm, hSL_eq, ?_, ?_, ?_⟩
                    · intro L hL
                      have hLl := hSL_len L hL
                      omega
                    · intro L hL
                      have hLs := hSL_sum L hL
                      rw [hJ_sum] at hLs
                      simp only [List.sum_cons] at hLs ⊢
                      omega
                    · intro L hL hLlen hLne
                      have hLl := hSL_len L hL
                      have hJlen_eq : J.length = k - 1 := by omega
                      have hJl := hSJ_last J hJ hJlen_eq hJ_ne
                      have hLlast := hSL_last L hL hLne
                      have hlast_eq : (i₁ :: i₂ :: tail).getLast hne = (i₂ :: tail).getLast hI''ne :=
                        List.getLast_cons hI''ne
                      rw [hlast_eq]
                      have hbound : (i₂ :: tail).getLast hI''ne ≤ (n + i₁ - c) - J.sum + 1 := by
                        rw [hJ_sum]
                        omega
                      exact le_trans (le_min hJl hbound) hLlast
                  choose SL hSL using hJterm
                  have hmulJ2 : Sq (n + i₁ - c) * (Sq c * sqSeq (i₂ :: tail)) =
                      ∑ J ∈ SJ.attach, ∑ L ∈ SL J.1 J.2, sqSeq L := by
                    rw [hmulJ, ← Finset.sum_attach SJ (fun J => Sq (n + i₁ - c) * sqSeq J)]
                    refine Finset.sum_congr rfl fun J _ => (hSL J.1 J.2).2.1
                  obtain ⟨Sc, hSc_eq, hSc_mem⟩ :=
                    collapse_finset_sum SJ.attach (fun J => SL J.1 J.2)
                  refine ⟨Sc, ?_, ?_, ?_, ?_, ?_⟩
                  · intro L hL
                    obtain ⟨J, _, hLJ⟩ := hSc_mem L hL
                    exact (hSL J.1 J.2).1 L hLJ
                  · rw [hmulJ2, hSc_eq]
                  · intro L hL
                    obtain ⟨J, _, hLJ⟩ := hSc_mem L hL
                    exact (hSL J.1 J.2).2.2.1 L hLJ
                  · intro L hL
                    obtain ⟨J, _, hLJ⟩ := hSc_mem L hL
                    exact (hSL J.1 J.2).2.2.2.1 L hLJ
                  · intro L hL hLlen hLne
                    obtain ⟨J, _, hLJ⟩ := hSc_mem L hL
                    exact (hSL J.1 J.2).2.2.2.2 L hLJ hLlen hLne
          choose Sc hSc using hterm
          have hmul2 : Sq n * sqSeq (i₁ :: I') =
              ∑ c ∈ (Finset.range (n / 2 + 1)).attach, ∑ J ∈ Sc c.1 c.2, sqSeq J := by
            rw [hmul, ← Finset.sum_attach (Finset.range (n / 2 + 1))]
            refine Finset.sum_congr rfl fun c _ => (hSc c.1 c.2).2.1
          obtain ⟨S, hS_eq, hS_mem⟩ :=
            collapse_finset_sum (Finset.range (n / 2 + 1)).attach (fun c => Sc c.1 c.2)
          refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
          · intro J hJ
            obtain ⟨c, _, hJc⟩ := hS_mem J hJ
            exact (hSc c.1 c.2).1 J hJc
          · rw [hmul2, hS_eq]
          · intro J hJ
            obtain ⟨c, _, hJc⟩ := hS_mem J hJ
            exact (hSc c.1 c.2).2.2.1 J hJc
          · intro J hJ
            obtain ⟨c, _, hJc⟩ := hS_mem J hJ
            exact (hSc c.1 c.2).2.2.2.1 J hJc
          · intro J hJ hJlen hJne
            obtain ⟨c, _, hJc⟩ := hS_mem J hJ
            exact (hSc c.1 c.2).2.2.2.2 J hJc hJlen hJne

theorem OMA.solution : type_of% @OMA.S_mo_497814.main := by
  intro n I hI hne
  have hlen : 1 ≤ I.length := List.length_pos_of_ne_nil hne
  obtain ⟨S, h1, h2, h3, _, h5⟩ := main_aux I.length hlen n I hI hne rfl
  exact ⟨S, h1, h2, h3, h5⟩

import OMAStatements.S_mo_308107

open Polynomial Finset

namespace OMA.S_mo_308107

def gv {k : ℕ} (w : Fin (2 * k) → Fin k) (i : ℕ) : ℕ :=
  if h : i < 2 * k then (w ⟨i, h⟩).val + 1 else 0

lemma gv_le {k : ℕ} (w : Fin (2 * k) → Fin k) (i : ℕ) : gv w i ≤ k := by
  unfold gv
  split_ifs with h
  · have := (w ⟨i, h⟩).isLt; omega
  · omega

lemma gv_pos {k : ℕ} (w : Fin (2 * k) → Fin k) (i : ℕ) (hi : i < 2 * k) : 1 ≤ gv w i := by
  unfold gv; rw [dif_pos hi]; omega

lemma gv_zero {k : ℕ} (w : Fin (2 * k) → Fin k) (i : ℕ) (hi : 2 * k ≤ i) : gv w i = 0 := by
  unfold gv; rw [dif_neg (by omega)]

lemma gv_inj {k : ℕ} (w w' : Fin (2 * k) → Fin k) (h : ∀ i, gv w i = gv w' i) : w = w' := by
  funext x
  have := h x.val
  simp only [gv, x.isLt, dif_pos, Fin.eta] at this
  exact Fin.ext (by omega)

lemma gv_real {k : ℕ} (h : ℕ → ℕ) (hh : ∀ i < 2 * k, 1 ≤ h i ∧ h i ≤ k) :
    ∃ w : Fin (2 * k) → Fin k, ∀ i < 2 * k, gv w i = h i := by
  refine ⟨fun i => ⟨h i.val - 1, by have := hh i.val i.isLt; omega⟩, fun i hi => ?_⟩
  simp only [gv, dif_pos hi]
  have := hh i hi; omega

def Dset (h : ℕ → ℕ) (n : ℕ) : Finset ℕ := (range (n + 1)).filter (fun q => h q < h (q - 1))

def IsIns (h : ℕ → ℕ) (p K : ℕ) (h' : ℕ → ℕ) : Prop :=
  ∀ i, h' i = if i < p then h i else if i < p + 2 then K else h (i - 2)

lemma count_ins {h h' : ℕ → ℕ} {p K n v : ℕ} (hI : IsIns h p K h') (hp : p ≤ n) (hv : v ≠ K) :
    ((range (n + 2)).filter (fun i => h' i = v)).card = ((range n).filter (fun i => h i = v)).card := by
  symm
  apply Finset.card_bij (fun j _ => if j < p then j else j + 2)
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    rw [hI]
    split_ifs with h1 h2 h3 <;> first | omega | exact ⟨by omega, hj.2⟩
  · intro a ha b hb hab
    split_ifs at hab <;> omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    rw [hI] at hi
    by_cases h1 : i < p
    · refine ⟨i, ?_, by simp [h1]⟩
      simp only [mem_filter, mem_range]; rw [if_pos h1] at hi; exact ⟨by omega, hi.2⟩
    · by_cases h2 : i < p + 2
      · rw [if_neg h1, if_pos h2] at hi; exact absurd hi.2.symm hv
      · rw [if_neg h1, if_neg h2] at hi
        refine ⟨i - 2, ?_, by rw [if_neg (by omega)]; omega⟩
        simp only [mem_filter, mem_range]; exact ⟨by omega, hi.2⟩

lemma ins_eq_K {h h' : ℕ → ℕ} {p K : ℕ} (hI : IsIns h p K h') (hlt : ∀ i, h i < K) (i : ℕ) :
    h' i = K ↔ p ≤ i ∧ i < p + 2 := by
  rw [hI]
  split_ifs with h1 h2
  · have := hlt i; constructor <;> intro <;> omega
  · constructor <;> intro <;> omega
  · have := hlt (i - 2); constructor <;> intro <;> omega

lemma D_ins {h h' : ℕ → ℕ} {p K n : ℕ} (hI : IsIns h p K h') (hp : p ≤ n) (hlt : ∀ i, h i < K) :
    (Dset h' (n + 2)).card + (if p ∈ Dset h n then 1 else 0) = (Dset h n).card + 1 := by
  have key : Dset h' (n + 2) = insert (p + 2) (((Dset h n).erase p).image
      (fun j => if j < p then j else j + 2)) := by
    ext q
    simp only [Dset, mem_filter, mem_range, mem_insert, mem_image, mem_erase]
    rw [hI q, hI (q - 1)]
    constructor
    · rintro ⟨hq, hd⟩
      by_cases h1 : q < p
      · right; refine ⟨q, ⟨by omega, by omega, ?_⟩, by simp [h1]⟩
        rw [if_pos h1, if_pos (by omega)] at hd; exact hd
      · by_cases h2 : q < p + 2
        · rw [if_neg h1, if_pos h2] at hd
          split_ifs at hd with h3 h4
          · have := hlt (q - 1); omega
          · omega
          · omega
        · by_cases h3 : q = p + 2
          · left; exact h3
          · right
            refine ⟨q - 2, ⟨by omega, by omega, ?_⟩, by rw [if_neg (by omega)]; omega⟩
            rw [if_neg h1, if_neg h2, if_neg (by omega), if_neg (by omega)] at hd
            have e : q - 1 - 2 = q - 2 - 1 := by omega
            rw [e] at hd; exact hd
    · rintro (h3 | ⟨j, ⟨hjp, hjn, hjd⟩, rfl⟩)
      · subst h3
        refine ⟨by omega, ?_⟩
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp only [Nat.add_sub_cancel]
        exact hlt p
      · by_cases h1 : j < p
        · rw [if_pos h1]
          refine ⟨by omega, ?_⟩
          rw [if_pos h1, if_pos (by omega)]; exact hjd
        · rw [if_neg h1]
          refine ⟨by omega, ?_⟩
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have e : j + 2 - 1 - 2 = j - 1 := by omega
          rw [e, Nat.add_sub_cancel]; exact hjd
  rw [key, card_insert_of_notMem]
  · rw [card_image_of_injOn]
    · split_ifs with hm
      · have := card_erase_add_one hm; omega
      · rw [erase_eq_of_notMem hm]
    · intro a _ b _ hab
      simp only at hab
      split_ifs at hab <;> omega
  · simp only [mem_image, mem_erase, not_exists, not_and]
    intro j hj hj2
    split_ifs at hj2 <;> omega

def StirN (h : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ v, 1 ≤ v → v ≤ k → ((range (2 * k)).filter (fun i => h i = v)).card = 2) ∧
  (∀ i j l, i < j → j < l → l < 2 * k → h i = h l → h i < h j)

lemma ins_val {h h' : ℕ → ℕ} {p K : ℕ} (hI : IsIns h p K h') (x : ℕ) (hx : ¬(p ≤ x ∧ x < p + 2)) :
    h' x = h (if x < p then x else x - 2) := by
  rw [hI x]; split_ifs <;> first | rfl | omega

lemma stirN_ins {h h' : ℕ → ℕ} {p k : ℕ} (hI : IsIns h p (k + 1) h') (hp : p ≤ 2 * k)
    (hle : ∀ i, h i ≤ k) (hs : StirN h k) : StirN h' (k + 1) := by
  have hlt : ∀ i, h i < k + 1 := fun i => Nat.lt_succ_of_le (hle i)
  have hK := ins_eq_K hI hlt
  have hle' : ∀ i, h' i ≤ k + 1 := by
    intro i; rw [hI i]; split_ifs
    · exact (hlt _).le
    · exact le_rfl
    · exact (hlt _).le
  constructor
  · intro v hv1 hv2
    rcases Nat.lt_or_ge v (k + 1) with hv | hv
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring, count_ins hI hp (by omega)]
      exact hs.1 v hv1 (by omega)
    · have hv' : v = k + 1 := by omega
      subst hv'
      rw [show (range (2 * (k + 1))).filter (fun i => h' i = k + 1) = {p, p + 1} by
        ext i; simp only [mem_filter, mem_range, hK, mem_insert, mem_singleton]; omega]
      simp
  · intro i j l hij hjl hl heq
    by_cases hiK : p ≤ i ∧ i < p + 2
    · have h1 : h' i = k + 1 := (hK i).2 hiK
      have h2 : h' l = k + 1 := heq ▸ h1
      have := (hK l).1 h2
      omega
    · have hlK : ¬(p ≤ l ∧ l < p + 2) := by
        intro hc; have := (hK l).2 hc; have h1 := heq ▸ this
        exact hiK ((hK i).1 h1)
      have hiv : h' i ≠ k + 1 := fun hc => hiK ((hK i).1 hc)
      by_cases hjK : p ≤ j ∧ j < p + 2
      · rw [(hK j).2 hjK]; have := hle' i; omega
      · rw [ins_val hI i hiK, ins_val hI j hjK]
        rw [ins_val hI i hiK, ins_val hI l hlK] at heq
        apply hs.2 _ _ _ _ _ _ heq
        · split_ifs <;> omega
        · split_ifs <;> omega
        · split_ifs <;> omega

lemma stirN_remove {h' : ℕ → ℕ} {k : ℕ} (hs : StirN h' (k + 1))
    (hb : ∀ i < 2 * k + 2, 1 ≤ h' i ∧ h' i ≤ k + 1) (hz : ∀ i, 2 * k + 2 ≤ i → h' i = 0) :
    ∃ p h, p ≤ 2 * k ∧ IsIns h p (k + 1) h' ∧ StirN h k ∧ (∀ i < 2 * k, 1 ≤ h i ∧ h i ≤ k) ∧
      (∀ i, 2 * k ≤ i → h i = 0) := by
  set F := (range (2 * k + 2)).filter (fun i => h' i = k + 1) with hF
  have hc : F.card = 2 := by
    have := hs.1 (k + 1) (by omega) le_rfl
    rwa [show 2 * (k + 1) = 2 * k + 2 by ring] at this
  have hne : F.Nonempty := by rw [← card_pos]; omega
  set p := F.min' hne with hpdef
  have hpF : p ∈ F := min'_mem F hne
  obtain ⟨q, hqF, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < F.card) p
  have hpq : p ≤ q := min'_le F q hqF
  have hFm : ∀ x, x ∈ F ↔ x < 2 * k + 2 ∧ h' x = k + 1 := by
    intro x; simp [hF]
  have hq1 : q = p + 1 := by
    by_contra hcon
    have h1 := (hFm p).1 hpF
    have h2 := (hFm q).1 hqF
    have := hs.2 p (p + 1) q (by omega) (by omega) (by omega) (by rw [h1.2, h2.2])
    have := (hb (p + 1) (by omega)).2
    omega
  have hall : ∀ x, x ∈ F → x = p ∨ x = p + 1 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hsub : ({p, p + 1, x} : Finset ℕ) ⊆ F := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hpF
      · rw [← hq1]; exact hqF
      · exact hx
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega)] at this
    simp at this; omega
  have hp2 : p ≤ 2 * k := by have := (hFm q).1 hqF; omega
  have hval : ∀ x, x < 2 * k + 2 → x ≠ p → x ≠ p + 1 → 1 ≤ h' x ∧ h' x ≤ k := by
    intro x hx h1 h2
    have := hb x hx
    have hn : h' x ≠ k + 1 := by
      intro hc; rcases hall x ((hFm x).2 ⟨hx, hc⟩) with h | h <;> contradiction
    omega
  refine ⟨p, fun i => if i < p then h' i else h' (i + 2), hp2, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h1 : i < p
    · simp [h1]
    · by_cases h2 : i < p + 2
      · rw [if_neg h1, if_pos h2]
        rcases (show i = p ∨ i = p + 1 by omega) with rfl | rfl
        · exact ((hFm _).1 hpF).2
        · rw [← hq1]; exact ((hFm _).1 hqF).2
      · rw [if_neg h1, if_neg h2]; simp only
        rw [if_neg (by omega)]; congr 1; omega
  · have hI : IsIns (fun i => if i < p then h' i else h' (i + 2)) p (k + 1) h' := by
      intro i
      by_cases h1 : i < p
      · simp [h1]
      · by_cases h2 : i < p + 2
        · rw [if_neg h1, if_pos h2]
          rcases (show i = p ∨ i = p + 1 by omega) with rfl | rfl
          · exact ((hFm _).1 hpF).2
          · rw [← hq1]; exact ((hFm _).1 hqF).2
        · rw [if_neg h1, if_neg h2]; simp only
          rw [if_neg (by omega)]; congr 1; omega
    constructor
    · intro v hv1 hv2
      rw [← count_ins hI hp2 (by omega), ← show 2 * (k + 1) = 2 * k + 2 by ring]
      exact hs.1 v hv1 (by omega)
    · intro i j l hij hjl hl heq
      simp only at heq ⊢
      have := hs.2 (if i < p then i else i + 2) (if j < p then j else j + 2)
        (if l < p then l else l + 2)
      split_ifs at this heq ⊢ <;> omega
  · intro i hi
    simp only
    split_ifs with h1
    · exact hval i (by omega) (by omega) (by omega)
    · exact hval (i + 2) (by omega) (by omega) (by omega)
  · intro i hi
    simp only
    rw [if_neg (by omega)]; exact hz _ (by omega)

def ins {k : ℕ} (w : Fin (2 * k) → Fin k) (p : ℕ) : Fin (2 * (k + 1)) → Fin (k + 1) := fun i =>
  if h1 : i.val < p ∧ i.val < 2 * k then (w ⟨i.val, h1.2⟩).castSucc
  else if h2 : p + 2 ≤ i.val ∧ i.val - 2 < 2 * k then (w ⟨i.val - 2, h2.2⟩).castSucc
  else Fin.last k

lemma gv_ins {k : ℕ} (w : Fin (2 * k) → Fin k) {p : ℕ} (hp : p ≤ 2 * k) :
    IsIns (gv w) p (k + 1) (gv (ins w p)) := by
  intro i
  by_cases hi : i < 2 * (k + 1)
  · unfold gv; rw [dif_pos hi]; simp only [ins]
    by_cases h1 : i < p
    · rw [dif_pos ⟨h1, by omega⟩, if_pos h1, dif_pos (by omega : i < 2 * k)]; simp
    · by_cases h2 : i < p + 2
      · rw [dif_neg (by omega), dif_neg (by omega), if_neg h1, if_pos h2]; simp
      · rw [dif_neg (by omega), dif_pos ⟨by omega, by omega⟩, if_neg h1, if_neg h2,
          dif_pos (by omega)]; simp
  · rw [gv_zero _ _ (by omega), if_neg (by omega), if_neg (by omega), gv_zero _ _ (by omega)]

lemma count_eq {k : ℕ} (w : Fin (2 * k) → Fin k) (x : Fin k) :
    (univ.filter (fun i => w i = x)).card =
      ((range (2 * k)).filter (fun i => gv w i = x.val + 1)).card := by
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [mem_filter, mem_range]; refine ⟨i.isLt, ?_⟩
    simp only [gv, dif_pos i.isLt, Fin.eta, hi]
  · intro a _ b _ hab; exact Fin.ext hab
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
    have := hj.2
    simp only [gv, dif_pos hj.1] at this
    simp only [mem_filter, mem_univ, true_and]
    exact Fin.ext (by omega)

lemma stir_iff {k : ℕ} (w : Fin (2 * k) → Fin k) :
    IsStirlingPermutation w ↔ StirN (gv w) k := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro v hv1 hv2
      have := h1 ⟨v - 1, by omega⟩
      rw [count_eq] at this
      simp only at this
      rwa [show v - 1 + 1 = v by omega] at this
    · intro i j l hij hjl hl heq
      have := h2 ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨l, hl⟩ hij hjl
      simp only [gv, dif_pos (show i < 2 * k by omega), dif_pos (show j < 2 * k by omega),
        dif_pos hl] at heq ⊢
      have := this (Fin.ext (by omega))
      rw [Fin.lt_def] at this; omega
  · rintro ⟨h1, h2⟩
    constructor
    · intro x
      rw [count_eq]
      exact h1 _ (by omega) (by omega)
    · intro i j l hij hjl heq
      have := h2 i j l hij hjl l.isLt
      simp only [gv, i.isLt, j.isLt, l.isLt, dif_pos, Fin.eta] at this
      rw [Fin.lt_def]
      have := this (by rw [heq])
      omega

lemma descents_eq {k : ℕ} (w : Fin (2 * k) → Fin k) :
    descents w = (Dset (gv w) (2 * k)).card := by
  unfold descents Dset
  rw [range_add_one, filter_insert]
  have hpair : ((Finset.univ : Finset (Fin (2 * k) × Fin (2 * k))).filter fun ij =>
      ij.2.val = ij.1.val + 1 ∧ w ij.2 < w ij.1).card =
      ((range (2 * k)).filter (fun q => gv w q < gv w (q - 1))).card := by
    apply Finset.card_bij (fun ij _ => ij.2.val)
    · intro ij hij
      simp only [mem_filter, mem_univ, true_and] at hij
      simp only [mem_filter, mem_range, ij.2.isLt, true_and]
      have e : ij.2.val - 1 = ij.1.val := by omega
      rw [e]
      simp only [gv, ij.1.isLt, ij.2.isLt, dif_pos, Fin.eta]
      have := hij.2; rw [Fin.lt_def] at this; omega
    · intro a ha b hb hab
      simp only [mem_filter, mem_univ, true_and] at ha hb
      have h2 : a.2 = b.2 := Fin.ext hab
      have h1 : a.1 = b.1 := Fin.ext (by omega)
      exact Prod.ext h1 h2
    · intro q hq
      simp only [mem_filter, mem_range] at hq
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · subst h; simp at hq
        · exact h
      refine ⟨(⟨q - 1, by omega⟩, ⟨q, hq.1⟩), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨by show q = q - 1 + 1; omega, ?_⟩
      have := hq.2
      simp only [gv, dif_pos hq.1, dif_pos (show q - 1 < 2 * k by omega)] at this
      rw [Fin.lt_def]; omega
  rw [hpair]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk, if_pos, card_insert_of_notMem (by simp)]
    · ring
    · rw [gv_zero _ _ le_rfl]; exact gv_pos _ _ (by omega)

noncomputable def SS (k : ℕ) : Finset (Fin (2 * k) → Fin k) := by
  classical exact univ.filter IsStirlingPermutation

lemma P_def (k : ℕ) : descentPolynomial k = ∑ w ∈ SS k, (X : ℝ[X]) ^ (descents w) := rfl

lemma mem_SS {k : ℕ} (w : Fin (2 * k) → Fin k) : w ∈ SS k ↔ IsStirlingPermutation w := by
  unfold SS; simp

lemma P_sum_ins (k : ℕ) : descentPolynomial (k + 1) =
    ∑ w ∈ SS k, ∑ p ∈ range (2 * k + 1), (X : ℝ[X]) ^ (descents (ins w p)) := by
  rw [P_def, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun x _ => ins x.1 x.2)
  · intro x hx
    rw [mem_product, mem_SS, mem_range] at hx
    rw [mem_SS, stir_iff]
    exact stirN_ins (gv_ins x.1 (by omega)) (by omega) (gv_le x.1) ((stir_iff _).1 hx.1)
  · intro a ha b hb hab
    rw [mem_product, mem_range] at ha hb
    have I1 := gv_ins a.1 (show a.2 ≤ 2 * k by omega)
    have I2 := gv_ins b.1 (show b.2 ≤ 2 * k by omega)
    rw [hab] at I1
    have K1 := ins_eq_K I1 (fun i => Nat.lt_succ_of_le (gv_le a.1 i))
    have K2 := ins_eq_K I2 (fun i => Nat.lt_succ_of_le (gv_le b.1 i))
    have hp : a.2 = b.2 := by
      have e1 := (K2 a.2).1 ((K1 a.2).2 ⟨le_rfl, by omega⟩)
      have e2 := (K1 b.2).1 ((K2 b.2).2 ⟨le_rfl, by omega⟩)
      omega
    have hw : a.1 = b.1 := by
      apply gv_inj
      intro i
      by_cases hi : i < a.2
      · have := I1 i; have := I2 i
        rw [if_pos hi] at *; rw [if_pos (by omega)] at *; omega
      · have h1 := I1 (i + 2); have h2 := I2 (i + 2)
        rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel] at h1 h2
        omega
    exact Prod.ext hw hp
  · intro w' hw'
    rw [mem_SS, stir_iff] at hw'
    obtain ⟨p, h, hp, hI, hs, hb, hz⟩ := stirN_remove hw'
      (fun i hi => ⟨gv_pos _ _ (by omega), gv_le _ _⟩) (fun i hi => gv_zero _ _ (by omega))
    obtain ⟨w, hw⟩ := gv_real h hb
    have hw2 : gv w = h := by
      funext i
      by_cases hi : i < 2 * k
      · exact hw i hi
      · rw [gv_zero _ _ (by omega), hz i (by omega)]
    refine ⟨(w, p), ?_, ?_⟩
    · rw [mem_product, mem_SS, mem_range, stir_iff, hw2]; exact ⟨hs, by omega⟩
    · apply gv_inj
      intro i
      have := gv_ins w hp i
      rw [this, hI i, hw2]
  · intro x _; rfl

lemma descents_ins {k : ℕ} (w : Fin (2 * k) → Fin k) {p : ℕ} (hp : p ≤ 2 * k) :
    descents (ins w p) = if p ∈ Dset (gv w) (2 * k) then descents w else descents w + 1 := by
  have := D_ins (gv_ins w hp) hp (fun i => Nat.lt_succ_of_le (gv_le w i))
  rw [descents_eq, descents_eq, show 2 * (k + 1) = 2 * k + 2 by ring]
  split_ifs at this ⊢ <;> omega

lemma Dset_sub (h : ℕ → ℕ) (n : ℕ) : Dset h n ⊆ range (n + 1) := filter_subset _ _

lemma inner_sum {k : ℕ} (w : Fin (2 * k) → Fin k) :
    ∑ p ∈ range (2 * k + 1), (X : ℝ[X]) ^ (descents (ins w p)) =
      C (descents w : ℝ) * X ^ descents w +
        C ((2 * k + 1 : ℝ) - descents w) * X ^ (descents w + 1) := by
  set D := Dset (gv w) (2 * k) with hD
  have hcard : descents w = D.card := descents_eq w
  have hsum : ∑ p ∈ range (2 * k + 1), (X : ℝ[X]) ^ (descents (ins w p)) =
      ∑ p ∈ range (2 * k + 1), (if p ∈ D then (X : ℝ[X]) ^ descents w else X ^ (descents w + 1)) := by
    apply sum_congr rfl
    intro p hp
    rw [mem_range] at hp
    rw [descents_ins w (by omega)]
    split_ifs <;> rfl
  rw [hsum, sum_ite, sum_const, sum_const, filter_mem_eq_inter,
    inter_eq_right.mpr (Dset_sub _ _)]
  have hc := card_filter_add_card_filter_not (s := range (2 * k + 1)) (fun p => p ∈ D)
  rw [filter_mem_eq_inter, inter_eq_right.mpr (Dset_sub _ _), card_range, ← hD] at hc
  have e : ((range (2 * k + 1)).filter (fun p => p ∉ D)).card = 2 * k + 1 - D.card := by omega
  rw [e, nsmul_eq_mul, nsmul_eq_mul, ← hD, ← hcard]
  have hle : descents w ≤ 2 * k + 1 := by
    rw [hcard]; have := card_le_card (Dset_sub (gv w) (2 * k)); simpa using this
  rw [Nat.cast_sub hle]
  simp
  left; exact (map_ofNat C 2).symm

lemma X_mul_deriv_pow (d : ℕ) : (X : ℝ[X]) * derivative (X ^ d) = C (d : ℝ) * X ^ d := by
  rcases d with _ | d
  · simp
  · rw [derivative_X_pow]; simp only [Nat.add_sub_cancel]; push_cast; ring

lemma P_rec (k : ℕ) : descentPolynomial (k + 1) =
    X * derivative (descentPolynomial k) - X * (X * derivative (descentPolynomial k)) +
      C (2 * k + 1 : ℝ) * (X * descentPolynomial k) := by
  rw [P_sum_ins, P_def k, derivative_sum]
  simp only [mul_sum]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rw [inner_sum, X_mul_deriv_pow]
  rw [C_sub, pow_succ]; ring

lemma P_zero : descentPolynomial 0 = 1 := by
  rw [P_def]
  have h0 : ∀ w ∈ SS 0, descents w = 0 := by
    intro w _
    rw [descents_eq]
    apply card_eq_zero.mpr
    ext q
    simp only [Dset, mem_filter, mem_range, notMem_empty, iff_false]
    rintro ⟨h1, h2⟩
    have : q = 0 := by omega
    subst this; simp at h2
  rw [sum_congr rfl (fun w hw => by rw [h0 w hw]), sum_const, pow_zero]
  have : SS 0 = univ :=
    Finset.eq_univ_iff_forall.mpr (fun w => (mem_SS w).2 ⟨fun x => x.elim0, fun i => i.elim0⟩)
  rw [this, card_univ]
  simp

noncomputable abbrev cc (k j : ℕ) : ℝ := (descentPolynomial k).coeff j

lemma cc_succ_zero (k : ℕ) : cc (k + 1) 0 = 0 := by
  simp [cc, P_rec]

lemma cc_succ_succ (k j : ℕ) :
    cc (k + 1) (j + 1) = (j + 1) * cc k (j + 1) + (2 * k + 1 - j) * cc k j := by
  simp only [cc, P_rec, coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_derivative]
  rcases j with _ | j
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma cc_deg (k j : ℕ) (h : k < j) : cc k j = 0 := by
  induction k generalizing j with
  | zero => simp [cc, P_zero, coeff_one]; omega
  | succ k ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [cc_succ_succ, ih _ (by omega), ih _ (by omega)]; ring

lemma cc_zero_zero : cc 0 0 = 1 := by simp [cc, P_zero]

noncomputable def Gf (m : ℕ) (y : ℝ) : ℝ := (∏ r ∈ range (2 * m), (y + (r + 1))) / (2 * m).factorial

noncomputable def Kf (m : ℕ) (y : ℝ) : ℝ :=
  (∏ r ∈ range (2 * m + 1), (y + (r + 1))) / (2 * m + 1).factorial

noncomputable def FF (k : ℕ) (x : ℝ) : ℝ := ∑ d ∈ range (k + 1), cc k d * Gf k (x - d)

lemma diag_eval (k : ℕ) (x : ℝ) : (diagonalPolynomial k).eval x = FF k x := by
  unfold diagonalPolynomial FF Gf
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro d _
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  congr 2
  apply prod_congr rfl; intro r _; ring

lemma G1 (m : ℕ) (y : ℝ) : Gf (m + 1) y - Gf (m + 1) (y - 1) = Kf m y := by
  unfold Gf Kf
  have hA : ∏ r ∈ range (2 * (m + 1)), (y + (r + 1)) =
      (∏ r ∈ range (2 * m + 1), (y + (r + 1))) * (y + ((2 * m + 1 : ℕ) + 1)) := by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, prod_range_succ]
  have hB : ∏ r ∈ range (2 * (m + 1)), (y - 1 + (r + 1)) =
      (∏ r ∈ range (2 * m + 1), (y + (r + 1))) * y := by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, prod_range_succ']
    congr 1
    · apply prod_congr rfl; intro r _; push_cast; ring
    · simp
  rw [hA, hB, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ]
  have hf : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma G2 (k j : ℕ) (y : ℝ) :
    j * Kf k y + (2 * k + 1 - j) * Kf k (y - 1) = (y + j) * Gf k y := by
  unfold Gf Kf
  have hA : ∏ r ∈ range (2 * k + 1), (y + (r + 1)) =
      (∏ r ∈ range (2 * k), (y + (r + 1))) * (y + ((2 * k : ℕ) + 1)) := by
    rw [prod_range_succ]
  have hB : ∏ r ∈ range (2 * k + 1), (y - 1 + (r + 1)) =
      (∏ r ∈ range (2 * k), (y + (r + 1))) * y := by
    rw [prod_range_succ']
    congr 1
    · apply prod_congr rfl; intro r _; push_cast; ring
    · simp
  rw [hA, hB, Nat.factorial_succ]
  have hf : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma FF_diff (k : ℕ) (x : ℝ) : FF (k + 1) x - FF (k + 1) (x - 1) = x * FF k x := by
  unfold FF
  rw [← sum_sub_distrib]
  have h1 : ∀ d ∈ range (k + 1 + 1), cc (k + 1) d * Gf (k + 1) (x - d) -
      cc (k + 1) d * Gf (k + 1) (x - 1 - d) = cc (k + 1) d * Kf k (x - d) := by
    intro d _
    rw [← mul_sub, ← G1]; ring_nf
  rw [sum_congr rfl h1, sum_range_succ', cc_succ_zero, zero_mul, add_zero]
  have hB : ∑ d ∈ range (k + 1), cc (k + 1) (d + 1) * Kf k (x - ((d + 1 : ℕ) : ℝ)) =
      ∑ d ∈ range (k + 1), ((d : ℝ) + 1) * cc k (d + 1) * Kf k (x - ((d + 1 : ℕ) : ℝ)) +
      ∑ d ∈ range (k + 1), (2 * k + 1 - d) * cc k d * Kf k (x - ((d + 1 : ℕ) : ℝ)) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro d _; rw [cc_succ_succ]; ring
  rw [hB]
  have hA : ∑ d ∈ range (k + 1), ((d : ℝ) + 1) * cc k (d + 1) * Kf k (x - ((d + 1 : ℕ) : ℝ)) =
      ∑ d ∈ range (k + 1), (d : ℝ) * cc k d * Kf k (x - d) := by
    have := sum_range_succ' (fun d => (d : ℝ) * cc k d * Kf k (x - d)) (k + 1)
    rw [sum_range_succ, cc_deg k (k + 1) (by omega)] at this
    simp only [mul_zero, zero_mul, add_zero, Nat.cast_zero] at this
    rw [this]; apply sum_congr rfl; intro d _; push_cast; ring
  rw [hA, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  have := G2 k d (x - d)
  have e : x - ((d + 1 : ℕ) : ℝ) = x - d - 1 := by push_cast; ring
  rw [e]
  rw [show x - d + d = x by ring] at this
  linear_combination cc k d * this

lemma FF_zero (x : ℝ) : FF 0 x = 1 := by
  simp [FF, Gf, cc_zero_zero]

lemma FF_succ_zero (k : ℕ) : FF (k + 1) 0 = 0 := by
  unfold FF
  apply sum_eq_zero
  intro d hd
  rcases d with _ | d
  · rw [cc_succ_zero, zero_mul]
  · rw [mem_range] at hd
    unfold Gf
    rw [prod_eq_zero (i := d) (mem_range.mpr (by omega)) (by push_cast; ring)]
    simp

lemma part1 (k n : ℕ) : FF k n = (Nat.stirlingSecond (n + k) n : ℝ) := by
  induction k generalizing n with
  | zero => simp [FF_zero, Nat.stirlingSecond_self]
  | succ k ih =>
    induction n with
    | zero => simp [FF_succ_zero, Nat.stirlingSecond_succ_zero]
    | succ n ihn =>
      have := FF_diff k ((n : ℝ) + 1)
      rw [show (n : ℝ) + 1 - 1 = n by ring, ihn] at this
      have h2 := ih (n + 1)
      push_cast at h2
      have e1 : n + 1 + (k + 1) = (n + (k + 1)) + 1 := by ring
      have e2 : n + 1 + k = n + (k + 1) := by ring
      rw [e2] at h2
      rw [h2] at this
      rw [e1, Nat.stirlingSecond_succ_succ]
      push_cast
      linarith

lemma prod_choose (e M : ℕ) :
    (∏ r ∈ range M, ((e : ℝ) + (r + 1))) / (M.factorial : ℝ) = ((e + M).choose M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [prod_range_succ, Nat.factorial_succ]
    have hf : (M.factorial : ℝ) ≠ 0 := by positivity
    have h1 := Nat.choose_succ_right_eq (e + M + 1) M
    have h2 := Nat.choose_mul_succ_eq (e + M) M
    have hc : (e + M).choose M * (e + M + 1) = (e + M + 1).choose (M + 1) * (M + 1) := by
      rw [h1, h2]
    have hc' : ((e + M + 1 : ℕ) : ℝ) * ((e + M).choose M : ℝ) =
        ((e + M + 1).choose (M + 1) : ℝ) * ((M + 1 : ℕ) : ℝ) := by
      rw [mul_comm]; exact_mod_cast hc
    rw [← ih] at hc'
    rw [show e + (M + 1) = e + M + 1 by ring]
    push_cast at hc' ⊢
    field_simp at hc' ⊢
    linear_combination hc'

lemma Gf_nat (m e : ℕ) : Gf m (e : ℝ) = ((e + 2 * m).choose (2 * m) : ℝ) := prod_choose e (2 * m)

lemma Gf_neg (m d n : ℕ) (hn : n < d) (hd : d ≤ 2 * m) : Gf m ((n : ℝ) - d) = 0 := by
  unfold Gf
  rw [prod_eq_zero (i := d - n - 1) (mem_range.mpr (by omega))]
  · simp
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

lemma hs_d (k d : ℕ) (hd : d ≤ 2 * k) (t : ℝ) (ht : |t| < 1) :
    HasSum (fun n : ℕ => Gf k ((n : ℝ) - d) * t ^ n) (t ^ d / (1 - t) ^ (2 * k + 1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (2 * k) (r := t)
    (by rwa [Real.norm_eq_abs])
  have h2 := h.mul_right (t ^ d)
  have h3 := HasSum.sum_range_add (f := fun n : ℕ => Gf k ((n : ℝ) - d) * t ^ n) (k := d)
    (m := 1 / (1 - t) ^ (2 * k + 1) * t ^ d) (by
      have e : (fun n : ℕ => Gf k (((n + d : ℕ) : ℝ) - d) * t ^ (n + d)) =
          fun i => ((i + 2 * k).choose (2 * k) : ℝ) * t ^ i * t ^ d := by
        funext n
        rw [show ((n + d : ℕ) : ℝ) - d = (n : ℝ) by push_cast; ring, Gf_nat, pow_add]; ring
      rw [e]; exact h2)
  rw [sum_eq_zero (fun i hi => by rw [Gf_neg k d i (mem_range.mp hi) hd, zero_mul]),
    zero_add] at h3
  rw [show t ^ d / (1 - t) ^ (2 * k + 1) = 1 / (1 - t) ^ (2 * k + 1) * t ^ d by ring]
  exact h3

lemma part2 (k : ℕ) (t : ℝ) (ht : |t| < 1) :
    HasSum (fun n : ℕ => (Nat.stirlingSecond (n + k) n : ℝ) * t ^ n)
      ((descentPolynomial k).eval t / (1 - t) ^ (2 * k + 1)) := by
  have := hasSum_sum (s := range (k + 1))
    (fun d hd => (hs_d k d (by rw [mem_range] at hd; omega) t ht).mul_left (cc k d))
  have e1 : (fun n : ℕ => (Nat.stirlingSecond (n + k) n : ℝ) * t ^ n) =
      fun b : ℕ => ∑ i ∈ range (k + 1), cc k i * (Gf k ((b : ℝ) - (i : ℝ)) * t ^ b) := by
    funext n
    rw [← part1, FF, sum_mul]
    apply sum_congr rfl; intro d _; ring
  have e2 : (descentPolynomial k).eval t / (1 - t) ^ (2 * k + 1) =
      ∑ i ∈ range (k + 1), cc k i * (t ^ i / (1 - t) ^ (2 * k + 1)) := by
    have hdeg : (descentPolynomial k).natDegree < k + 1 :=
      Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr (fun N hN => cc_deg k N hN))
    rw [eval_eq_sum_range' hdeg, sum_div]
    apply sum_congr rfl; intro d _; ring
  rw [e1, e2]; exact this

lemma half_eval (N : ℕ) :
    (Polynomial.bernoulli N).eval (1 / 2 : ℚ) = (2 / 2 ^ N - 1) * _root_.bernoulli N := by
  have h := bernoulliFun_eval_half N
  have e : bernoulliFun N 2⁻¹ = (((Polynomial.bernoulli N).eval (1 / 2 : ℚ) : ℚ) : ℝ) := by
    unfold bernoulliFun
    rw [Polynomial.eval_map_algebraMap, show (2⁻¹ : ℝ) = algebraMap ℚ ℝ (1 / 2) by simp,
      Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  rw [e] at h
  have h' : (((Polynomial.bernoulli N).eval (1 / 2 : ℚ) : ℚ) : ℝ) =
      (((2 / 2 ^ N - 1) * _root_.bernoulli N : ℚ) : ℝ) := by rw [h]; push_cast; ring
  exact_mod_cast h'

lemma alpha_id (N : ℕ) :
    ∑ i ∈ range (N + 1), (N.choose i : ℚ) * 2 ^ i * bernoulli' i =
      (2 - 2 ^ N) * _root_.bernoulli N + 2 * N := by
  have hB : ∀ i, bernoulli' i = _root_.bernoulli i + if i = 1 then 1 else 0 := by
    intro i
    by_cases hi : i = 1
    · subst hi; simp [bernoulli'_one, _root_.bernoulli_one]; norm_num
    · rw [if_neg hi, bernoulli_eq_bernoulli'_of_ne_one hi, add_zero]
  simp only [hB, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' (range (N + 1)) 1]
  have h2 : ∑ i ∈ range (N + 1), (N.choose i : ℚ) * 2 ^ i * _root_.bernoulli i =
      2 ^ N * (Polynomial.bernoulli N).eval (1 / 2 : ℚ) := by
    rw [Polynomial.bernoulli, eval_finsetSum, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [eval_monomial]
    have : (2 : ℚ) ^ N = 2 ^ i * 2 ^ (N - i) := by rw [← pow_add]; congr 1; omega
    rw [this, one_div, inv_pow]
    field_simp
  rw [h2, half_eval]
  by_cases hN : 1 ∈ range (N + 1)
  · rw [if_pos hN, Nat.choose_one_right]; field_simp
  · rw [if_neg hN]
    have : N = 0 := by simp at hN; omega
    subst this; norm_num

noncomputable def eq_ (j : ℕ) : ℚ := (2 ^ (j + 1) - 1) * bernoulli' (j + 1) / (j + 1)

lemma eta_eq (j : ℕ) : etaValue j = (eq_ j : ℝ) := by
  unfold etaValue eq_
  rw [riemannZeta_neg_nat_eq_bernoulli']
  have : (1 - (2 : ℂ) ^ (j + 1)) * (-(bernoulli' (j + 1) : ℂ) / ((j : ℂ) + 1)) =
      (((2 ^ (j + 1) - 1) * bernoulli' (j + 1) / (j + 1) : ℚ) : ℝ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

lemma eq_rec (m : ℕ) : eq_ m + ∑ j ∈ range (m + 1), (m.choose j : ℚ) * eq_ j = 1 := by
  have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hch : ∀ j, (m.choose j : ℚ) * ((m : ℚ) + 1) = ((m + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) := by
    intro j
    have h1 := Nat.choose_succ_right_eq (m + 1) j
    have h2 := Nat.choose_mul_succ_eq m j
    have hc : m.choose j * (m + 1) = (m + 1).choose (j + 1) * (j + 1) := by rw [h1, h2]
    exact_mod_cast hc
  have key : ((m : ℚ) + 1) * (eq_ m + ∑ j ∈ range (m + 1), (m.choose j : ℚ) * eq_ j) =
      (2 ^ (m + 1) - 1) * bernoulli' (m + 1) +
      ∑ j ∈ range (m + 1), ((m + 1).choose (j + 1) : ℚ) * ((2 ^ (j + 1) - 1) * bernoulli' (j + 1)) := by
    rw [mul_add, mul_sum]
    congr 1
    · unfold eq_; field_simp
    · apply sum_congr rfl; intro j _
      unfold eq_
      have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
      rw [show ((m : ℚ) + 1) * ((m.choose j : ℚ) * ((2 ^ (j + 1) - 1) * bernoulli' (j + 1) / (j + 1)))
        = ((m.choose j : ℚ) * ((m : ℚ) + 1)) * ((2 ^ (j + 1) - 1) * bernoulli' (j + 1) / (j + 1)) by ring,
        hch j]
      field_simp
  have hs : ∑ j ∈ range (m + 1), ((m + 1).choose (j + 1) : ℚ) * ((2 ^ (j + 1) - 1) * bernoulli' (j + 1)) =
      ∑ i ∈ range (m + 1 + 1), ((m + 1).choose i : ℚ) * 2 ^ i * bernoulli' i -
      ∑ i ∈ range (m + 1 + 1), ((m + 1).choose i : ℚ) * bernoulli' i := by
    rw [← sum_sub_distrib, sum_range_succ' _ (m + 1)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, sub_self, add_zero]
    apply sum_congr rfl; intro j _; ring
  rw [hs, alpha_id, sum_range_succ (fun i => ((m + 1).choose i : ℚ) * bernoulli' i),
    sum_bernoulli', Nat.choose_self] at key
  have hfin : (2 ^ (m + 1) - 1) * bernoulli' (m + 1) +
      ((2 - 2 ^ (m + 1)) * _root_.bernoulli (m + 1) + 2 * ((m + 1 : ℕ) : ℚ) -
        (((m + 1 : ℕ) : ℚ) + ((1 : ℕ) : ℚ) * bernoulli' (m + 1))) = (m : ℚ) + 1 := by
    by_cases h1 : m + 1 = 1
    · have : m = 0 := by omega
      subst this; simp [bernoulli'_one, _root_.bernoulli_one]; norm_num
    · rw [bernoulli_eq_bernoulli'_of_ne_one h1]; push_cast; ring
  rw [hfin] at key
  have := mul_left_cancel₀ hm (key.trans (mul_one _).symm)
  exact this

lemma eta_rec (m : ℕ) : etaValue m + ∑ j ∈ range (m + 1), (m.choose j : ℝ) * etaValue j = 1 := by
  simp only [eta_eq]
  exact_mod_cast eq_rec m

noncomputable def E (p : ℝ[X]) : ℝ := ∑ j ∈ range (p.natDegree + 1), p.coeff j * etaValue j

lemma E_eq (p : ℝ[X]) (N : ℕ) (h : p.natDegree < N) :
    E p = ∑ j ∈ range N, p.coeff j * etaValue j := by
  unfold E
  apply sum_subset (range_subset_range.mpr (by omega))
  intro j _ hj'
  rw [mem_range] at hj'
  rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

lemma E_add (p q : ℝ[X]) : E (p + q) = E p + E q := by
  set N := p.natDegree + q.natDegree + (p + q).natDegree + 1
  rw [E_eq p N (by omega), E_eq q N (by omega), E_eq (p + q) N (by omega), ← sum_add_distrib]
  apply sum_congr rfl; intro j _; rw [coeff_add]; ring

lemma E_smul (c : ℝ) (p : ℝ[X]) : E (C c * p) = c * E p := by
  set N := p.natDegree + (C c * p).natDegree + 1
  rw [E_eq p N (by omega), E_eq (C c * p) N (by omega), mul_sum]
  apply sum_congr rfl; intro j _; rw [coeff_C_mul]; ring

lemma E_zero : E 0 = 0 := by simp [E]

lemma E_sum (s : Finset ℕ) (f : ℕ → ℝ[X]) : E (∑ d ∈ s, f d) = ∑ d ∈ s, E (f d) := by
  induction s using Finset.induction_on with
  | empty => simp [E_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, E_add, ih]

lemma FE (p : ℝ[X]) : E p + E (p.comp (X + 1)) = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, E_add, E_add, eval_add]; linarith
  | monomial n a =>
    have h1 : E (monomial n a) = a * etaValue n := by
      rw [E_eq _ (n + 1) (Nat.lt_succ_of_le (natDegree_monomial_le a))]
      simp only [coeff_monomial, ite_mul, zero_mul]
      rw [sum_ite_eq, if_pos (mem_range.mpr (by omega))]
    have h2 : (monomial n a).comp (X + 1) = C a * (X + 1) ^ n := by
      rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp]
    have hdeg : ((X + 1 : ℝ[X]) ^ n).natDegree < n + 1 := by
      apply Nat.lt_succ_of_le
      have h1' : (X + 1 : ℝ[X]).natDegree ≤ 1 := by
        rw [show (X + 1 : ℝ[X]) = X + C 1 by simp, natDegree_X_add_C]
      have := natDegree_pow_le_of_le n h1'
      simpa using this
    rw [h1, h2, E_smul, E_eq _ (n + 1) hdeg]
    simp only [coeff_X_add_one_pow]
    have := eta_rec n
    simp only [eval_monomial, one_pow, mul_one]
    rw [← mul_add, this, mul_one]

lemma FE' (p q : ℝ[X]) (h : ∀ x, q.eval x = p.eval (x + 1)) : E p + E q = p.eval 1 := by
  have : q = p.comp (X + 1) := Polynomial.funext (fun x => by rw [h, eval_comp]; simp)
  rw [this]; exact FE p

noncomputable def Rf (m : ℕ) (y : ℝ) : ℝ := (∏ r ∈ range m, (y + (r + 1))) / m.factorial

noncomputable def Rp (m : ℕ) (s : ℝ) : ℝ[X] :=
  C (1 / (m.factorial : ℝ)) * ∏ r ∈ range m, (X + C (s + (r + 1)))

lemma Rp_eval (m : ℕ) (s x : ℝ) : (Rp m s).eval x = Rf m (x + s) := by
  unfold Rp Rf
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  rw [one_div_mul_eq_div]
  congr 1
  apply prod_congr rfl; intro r _; ring

lemma R1 (M : ℕ) (y : ℝ) : Rf (M + 1) (y + 1) = Rf (M + 1) y + Rf M (y + 1) := by
  unfold Rf
  have hA : ∏ r ∈ range (M + 1), (y + 1 + (r + 1)) =
      (∏ r ∈ range M, (y + 1 + (r + 1))) * (y + 1 + ((M : ℕ) + 1)) := by
    rw [prod_range_succ]
  have hB : ∏ r ∈ range (M + 1), (y + (r + 1)) =
      (∏ r ∈ range M, (y + 1 + (r + 1))) * (y + 1) := by
    rw [prod_range_succ']
    congr 1
    · apply prod_congr rfl; intro r _; push_cast; ring
    · simp
  rw [hA, hB, Nat.factorial_succ]
  have hf : (M.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma Rf_one (m : ℕ) : Rf m 1 = m + 1 := by
  have := prod_choose 1 m
  unfold Rf
  push_cast at this
  rw [this, add_comm 1 m, Nat.choose_succ_self_right]; push_cast; ring

lemma Rf_zero (m : ℕ) : Rf m 0 = 1 := by
  have := prod_choose 0 m
  unfold Rf
  push_cast at this
  rw [this]; simp

lemma eta_zero : etaValue 0 = 1 / 2 := by
  have := eta_rec 0
  simp at this; linarith

lemma E_b (m : ℕ) : E (Rp m 0) = 1 - 1 / 2 ^ (m + 1) := by
  induction m with
  | zero =>
    have : Rp 0 0 = 1 := by simp [Rp]
    rw [this, E_eq 1 1 (by simp)]
    simp [eta_zero]; norm_num
  | succ m ih =>
    have h1 := FE' (Rp (m + 1) 0) (Rp (m + 1) 1) (fun x => by
      rw [Rp_eval, Rp_eval]; congr 1; ring)
    have h2 := FE' (Rp m 0) (Rp m 1) (fun x => by
      rw [Rp_eval, Rp_eval]; congr 1; ring)
    have h3 : Rp (m + 1) 1 = Rp (m + 1) 0 + Rp m 1 := Polynomial.funext (fun x => by
      rw [eval_add, Rp_eval, Rp_eval, Rp_eval, add_zero, R1])
    rw [h3, E_add] at h1
    rw [Rp_eval, add_zero, Rf_one] at h1 h2
    push_cast at h1 h2
    have : E (Rp (m + 1) 0) = (1 + E (Rp m 0)) / 2 := by linarith
    rw [this, ih, pow_succ]
    field_simp
    ring

lemma E_H1 (k : ℕ) : E (Rp (2 * k) (-1)) = 1 / 2 ^ (2 * k + 1) := by
  have h := FE' (Rp (2 * k) (-1)) (Rp (2 * k) 0) (fun x => by
    rw [Rp_eval, Rp_eval]; congr 1; ring)
  rw [Rp_eval, show (1 : ℝ) + -1 = 0 by ring, Rf_zero, E_b] at h
  linarith

lemma E_Hd (k : ℕ) : ∀ e : ℕ, e ≤ 2 * k →
    E (Rp (2 * k) (-((e + 1 : ℕ) : ℝ))) = -(-1) ^ (e + 1) / 2 ^ (2 * k + 1) := by
  intro e
  induction e with
  | zero => intro _; rw [show -(((0 + 1 : ℕ)) : ℝ) = -1 by simp, E_H1]; ring
  | succ e ih =>
    intro he
    have h := FE' (Rp (2 * k) (-((e + 1 + 1 : ℕ) : ℝ))) (Rp (2 * k) (-((e + 1 : ℕ) : ℝ)))
      (fun x => by rw [Rp_eval, Rp_eval]; congr 1; push_cast; ring)
    rw [Rp_eval, ih (by omega)] at h
    have hz : Rf (2 * k) (1 + -((e + 1 + 1 : ℕ) : ℝ)) = 0 := by
      have := Gf_neg k (e + 1) 0 (by omega) (by omega)
      unfold Gf at this; unfold Rf
      rw [← this]; congr 1; push_cast; ring
    rw [hz] at h
    rw [pow_succ]
    linear_combination h

lemma diag_as (k : ℕ) : diagonalPolynomial k =
    ∑ d ∈ range (k + 1), C (cc k d) * Rp (2 * k) (-(d : ℝ)) := by
  unfold diagonalPolynomial Rp
  apply sum_congr rfl
  intro d _
  rw [← mul_assoc, ← C_mul, div_eq_mul_one_div]
  congr 1
  apply prod_congr rfl; intro r _; congr 2; ring

lemma Rp_deg (m : ℕ) (s : ℝ) : (Rp m s).natDegree ≤ m := by
  unfold Rp
  refine (natDegree_C_mul_le _ _).trans (le_trans (natDegree_prod_le _ _) ?_)
  rw [sum_congr rfl (fun r _ => natDegree_X_add_C _)]
  simp

lemma part3 (k : ℕ) (hk : 0 < k) :
    (descentPolynomial k).eval (-1) =
      -(2 : ℝ) ^ (2 * k + 1) *
        (∑ j ∈ Finset.range (2 * k + 1), (diagonalPolynomial k).coeff j * etaValue j) := by
  have hdegD : (diagonalPolynomial k).natDegree < 2 * k + 1 := by
    rw [diag_as]
    apply Nat.lt_succ_of_le
    apply natDegree_sum_le_of_forall_le
    intro d _
    exact (natDegree_C_mul_le _ _).trans (Rp_deg _ _)
  rw [← E_eq _ _ hdegD, diag_as, E_sum]
  have hdeg : (descentPolynomial k).natDegree < k + 1 :=
    Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr (fun N hN => cc_deg k N hN))
  rw [eval_eq_sum_range' hdeg, mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [mem_range] at hd
  rw [E_smul]
  rcases d with _ | e
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [cc_succ_zero]
  · rw [E_Hd k e (by omega)]
    have hp : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
    field_simp

end OMA.S_mo_308107

theorem OMA.solution : type_of% @OMA.S_mo_308107.main := by
  intro k hk
  refine ⟨fun n => ?_, fun t ht => OMA.S_mo_308107.part2 k t ht, OMA.S_mo_308107.part3 k hk⟩
  rw [OMA.S_mo_308107.diag_eval, OMA.S_mo_308107.part1]

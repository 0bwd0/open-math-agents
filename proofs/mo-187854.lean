import OMAStatements.S_mo_187854

/-!
# Proof of mo-187854: Simplest form for a sum of binomial expressions

We prove the conjecture by:
1. Showing `equivalent xs ys` is decidable (`equivCheck`) via Pascal-triangle reduction
   to the L-shaped boundary `{(A, d) : d < A} ∪ {(c, A) : c ≤ A}` where
   `A = max (maxCoord xs) (maxCoord ys)`, followed by triangular back-substitution on
   `(A + k, A)` and `(A, A + k)` for `k ≤ A`.
2. Translating equivalence into the polynomial identity
   `∑ p ∈ xs, X^p.2 * (1 - X)^(A + p.1 - p.2) = ∑ q ∈ ys, X^q.2 * (1 - X)^(A + q.1 - q.2)`
   in `Polynomial ℚ`, cancelling `(1 - X)^(A - B)` where `B = maxCoord xs`, and bounding
   the coordinates of any equivalent list `ys` of length `≤ xs.length` by an explicit
   primitive-recursive bound `stepBound B xs.length xs.length`.
3. Building a primitive-recursive (hence `Computable`) search `optShift` over all
   lists of length `0 .. xs.length` with coordinates bounded by `stepBound`.
-/

namespace OMA.P_mo_187854

open OMA.S_mo_187854 Polynomial

/-! ### 1. Basic helpers for `maxCoord` and `boundsShifts` -/

private def maxCoord (l : List (ℕ × ℕ)) : ℕ :=
  l.foldl (fun m p => max m (max p.1 p.2)) 0

private lemma le_foldl_max {l : List (ℕ × ℕ)} {a : ℕ} :
    a ≤ l.foldl (fun m p => max m (max p.1 p.2)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left _ _) ih

private lemma mem_le_foldl_max {l : List (ℕ × ℕ)} {a : ℕ} {p : ℕ × ℕ} (hp : p ∈ l) :
    p.1 ≤ l.foldl (fun m q => max m (max q.1 q.2)) a ∧
      p.2 ≤ l.foldl (fun m q => max m (max q.1 q.2)) a := by
  induction l generalizing a with
  | nil => cases hp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hp with rfl | htl
    · exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) le_foldl_max,
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) le_foldl_max⟩
    · exact ih htl

private lemma mem_le_maxCoord {l : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ l) :
    p.1 ≤ maxCoord l ∧ p.2 ≤ maxCoord l :=
  mem_le_foldl_max hp

private lemma boundsShifts_of_le {l : List (ℕ × ℕ)} {s r : ℕ}
    (hs : maxCoord l ≤ s) (hr : maxCoord l ≤ r) : boundsShifts l s r := by
  intro p hp
  obtain ⟨h1, h2⟩ := mem_le_maxCoord hp
  exact ⟨le_trans h1 hs, le_trans h2 hs, le_trans h1 hr, le_trans h2 hr⟩

private lemma maxCoord_le_of_boundsShifts {l : List (ℕ × ℕ)} {s r : ℕ}
    (hb : boundsShifts l s r) : maxCoord l ≤ s ∧ maxCoord l ≤ r := by
  suffices ∀ (m : List (ℕ × ℕ)) (a : ℕ), boundsShifts m s r → a ≤ s → a ≤ r →
      m.foldl (fun acc p => max acc (max p.1 p.2)) a ≤ s ∧
        m.foldl (fun acc p => max acc (max p.1 p.2)) a ≤ r from
    this l 0 hb (Nat.zero_le _) (Nat.zero_le _)
  intro m a hm has har
  induction m generalizing a with
  | nil => exact ⟨has, har⟩
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    have hhd := hm hd (by simp)
    exact ih _ (fun q hq => hm q (by simp [hq]))
      (max_le has (max_le hhd.1 hhd.2.1))
      (max_le har (max_le hhd.2.2.1 hhd.2.2.2))

/-! ### 2. Boundary reduction and equivalence decision procedure -/

private def reducePair (A a b : ℕ) : List (ℕ × ℕ) :=
  if a < A ∧ b < A then
    reducePair A (a + 1) b ++ reducePair A (a + 1) (b + 1)
  else
    [(a, b)]
termination_by A - a

private lemma mem_reducePair {A a b : ℕ} (ha : a ≤ A) (hb : b ≤ A) :
    ∀ p ∈ reducePair A a b, p.1 ≤ A ∧ p.2 ≤ A ∧ (p.1 = A ∨ p.2 = A) := by
  fun_induction reducePair A a b with
  | case1 a b h ih1 ih2 =>
    intro p hp
    rcases List.mem_append.1 hp with hp1 | hp2
    · exact ih1 (by omega) hb p hp1
    · exact ih2 (by omega) (by omega) p hp2
  | case2 a b h =>
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨ha, hb, ?_⟩
    by_cases ha' : a < A
    · right; omega
    · left; omega

private lemma reducePair_choose {A a b s r : ℕ} (ha : a ≤ A) (hb : b ≤ A)
    (hs : A ≤ s) (hr : A ≤ r) :
    ((reducePair A a b).map fun p => Nat.choose (s - p.1) (r - p.2)).sum =
      Nat.choose (s - a) (r - b) := by
  fun_induction reducePair A a b with
  | case1 a b h ih1 ih2 =>
    simp only [List.map_append, List.sum_append]
    rw [ih1 (by omega) hb, ih2 (by omega) (by omega)]
    have hs1 : s - a = (s - (a + 1)) + 1 := by omega
    have hr1 : r - b = (r - (b + 1)) + 1 := by omega
    rw [hs1, hr1, Nat.choose_succ_succ, Nat.succ_eq_add_one]
    exact Nat.add_comm _ _
  | case2 a b h =>
    simp

private noncomputable def termPoly (A : ℕ) (p : ℕ × ℕ) : Polynomial ℚ :=
  X ^ p.2 * (1 - X) ^ (A + p.1 - p.2)

private lemma reducePair_termPoly {A a b : ℕ} (ha : a ≤ A) (hb : b ≤ A) :
    ((reducePair A a b).map (termPoly A)).sum = termPoly A (a, b) := by
  fun_induction reducePair A a b with
  | case1 a b h ih1 ih2 =>
    simp only [List.map_append, List.sum_append]
    rw [ih1 (by omega) hb, ih2 (by omega) (by omega)]
    simp only [termPoly]
    have h1 : A + (a + 1) - b = (A + a - b) + 1 := by omega
    have h2 : A + (a + 1) - (b + 1) = A + a - b := by omega
    rw [h1, h2, pow_succ (1 - X), pow_succ X]
    ring
  | case2 a b h =>
    simp

private def redList (A : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.flatMap fun p => reducePair A p.1 p.2

private lemma mem_redList {A : ℕ} {l : List (ℕ × ℕ)} (hA : maxCoord l ≤ A) :
    ∀ p ∈ redList A l, p.1 ≤ A ∧ p.2 ≤ A ∧ (p.1 = A ∨ p.2 = A) := by
  intro p hp
  simp only [redList, List.mem_flatMap] at hp
  obtain ⟨q, hq, hpq⟩ := hp
  have hqb := mem_le_maxCoord hq
  exact mem_reducePair (le_trans hqb.1 hA) (le_trans hqb.2 hA) p hpq

private lemma redList_choose {A s r : ℕ} {l : List (ℕ × ℕ)} (hA : maxCoord l ≤ A)
    (hs : A ≤ s) (hr : A ≤ r) :
    ((redList A l).map fun p => Nat.choose (s - p.1) (r - p.2)).sum = binomialSum l s r := by
  simp only [redList, binomialSum]
  induction l with
  | nil => simp
  | cons hd tl ih =>
    have hhd := mem_le_maxCoord (l := hd :: tl) (p := hd) (by simp)
    have htl : maxCoord tl ≤ A := by
      have hb := boundsShifts_of_le (l := hd :: tl) hA hA
      exact (maxCoord_le_of_boundsShifts fun q hq => hb q (by simp [hq])).1
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [reducePair_choose (le_trans hhd.1 hA) (le_trans hhd.2 hA) hs hr, ih htl]

private lemma redList_termPoly {A : ℕ} {l : List (ℕ × ℕ)} (hA : maxCoord l ≤ A) :
    ((redList A l).map (termPoly A)).sum = (l.map (termPoly A)).sum := by
  simp only [redList]
  induction l with
  | nil => simp
  | cons hd tl ih =>
    have hhd := mem_le_maxCoord (l := hd :: tl) (p := hd) (by simp)
    have htl : maxCoord tl ≤ A := by
      have hb := boundsShifts_of_le (l := hd :: tl) hA hA
      exact (maxCoord_le_of_boundsShifts fun q hq => hb q (by simp [hq])).1
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [reducePair_termPoly (le_trans hhd.1 hA) (le_trans hhd.2 hA), ih htl]

private lemma sum_map_boundary {M : Type*} [AddCommMonoid M]
    (l : List (ℕ × ℕ)) (A : ℕ) (h : ∀ p ∈ l, p.1 ≤ A ∧ p.2 ≤ A ∧ (p.1 = A ∨ p.2 = A))
    (g : ℕ × ℕ → M) :
    (l.map g).sum =
      (∑ d ∈ Finset.range A, l.count (A, d) • g (A, d)) +
        ∑ c ∈ Finset.range (A + 1), l.count (c, A) • g (c, A) := by
  induction l with
  | nil => simp
  | cons p tl ih =>
    have hp := h p (by simp)
    have htl : ∀ q ∈ tl, q.1 ≤ A ∧ q.2 ≤ A ∧ (q.1 = A ∨ q.2 = A) :=
      fun q hq => h q (by simp [hq])
    rw [List.map_cons, List.sum_cons, ih htl]
    rcases hp with ⟨hp1, hp2, hp1A | hp2A⟩
    · by_cases h2 : p.2 = A
      · have hp_eq : p = (A, A) := Prod.ext hp1A h2
        rw [hp_eq]
        have hc1 : ∀ d ∈ Finset.range A, List.count (A, d) ((A, A) :: tl) = List.count (A, d) tl := by
          intro d hd
          simp only [List.count_cons, Prod.ext_iff, beq_iff_eq]
          rw [if_neg (by intro heq; exact (Finset.mem_range.1 hd).ne heq.2.symm), add_zero]
        have hc2 : ∀ c ∈ Finset.range (A + 1),
            List.count (c, A) ((A, A) :: tl) =
              List.count (c, A) tl + if c = A then 1 else 0 := by
          intro c _
          rw [List.count_cons]
          by_cases hc : c = A
          · subst hc; simp
          · simp [Prod.ext_iff, hc, Ne.symm hc]
        rw [show (∑ d ∈ Finset.range A, List.count (A, d) ((A, A) :: tl) • g (A, d)) =
              ∑ d ∈ Finset.range A, List.count (A, d) tl • g (A, d) from
            Finset.sum_congr rfl (fun d hd => by rw [hc1 d hd]),
          show (∑ c ∈ Finset.range (A + 1), List.count (c, A) ((A, A) :: tl) • g (c, A)) =
              ∑ c ∈ Finset.range (A + 1), (List.count (c, A) tl + if c = A then 1 else 0) • g (c, A) from
            Finset.sum_congr rfl (fun c hc => by rw [hc2 c hc])]
        simp only [add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]
        abel
      · have hd_lt : p.2 ∈ Finset.range A := Finset.mem_range.2 (lt_of_le_of_ne hp2 h2)
        have hp_eq : p = (A, p.2) := Prod.ext hp1A rfl
        rw [hp_eq]
        have hc1 : ∀ d ∈ Finset.range A,
            List.count (A, d) ((A, p.2) :: tl) =
              List.count (A, d) tl + if d = p.2 then 1 else 0 := by
          intro d _
          rw [List.count_cons]
          by_cases hd : d = p.2
          · subst hd; simp
          · simp [Prod.ext_iff, hd, Ne.symm hd]
        have hc2 : ∀ c ∈ Finset.range (A + 1), List.count (c, A) ((A, p.2) :: tl) = List.count (c, A) tl := by
          intro c _
          simp only [List.count_cons, Prod.ext_iff, beq_iff_eq]
          rw [if_neg (by intro heq; exact h2 heq.2), add_zero]
        rw [show (∑ d ∈ Finset.range A, List.count (A, d) ((A, p.2) :: tl) • g (A, d)) =
              ∑ d ∈ Finset.range A, (List.count (A, d) tl + if d = p.2 then 1 else 0) • g (A, d) from
            Finset.sum_congr rfl (fun d hd => by rw [hc1 d hd]),
          show (∑ c ∈ Finset.range (A + 1), List.count (c, A) ((A, p.2) :: tl) • g (c, A)) =
              ∑ c ∈ Finset.range (A + 1), List.count (c, A) tl • g (c, A) from
            Finset.sum_congr rfl (fun c hc => by rw [hc2 c hc])]
        simp only [add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', hd_lt, ↓reduceIte]
        abel
    · have hc_le : p.1 ∈ Finset.range (A + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hp1)
      have hp_eq : p = (p.1, A) := Prod.ext rfl hp2A
      rw [hp_eq]
      have hc1 : ∀ d ∈ Finset.range A, List.count (A, d) ((p.1, A) :: tl) = List.count (A, d) tl := by
        intro d hd
        simp only [List.count_cons, Prod.ext_iff, beq_iff_eq]
        rw [if_neg (by intro heq; exact (Finset.mem_range.1 hd).ne heq.2.symm), add_zero]
      have hc2 : ∀ c ∈ Finset.range (A + 1),
          List.count (c, A) ((p.1, A) :: tl) =
            List.count (c, A) tl + if c = p.1 then 1 else 0 := by
        intro c _
        rw [List.count_cons]
        by_cases hc : c = p.1
        · subst hc; simp
        · simp [Prod.ext_iff, hc, Ne.symm hc]
      rw [show (∑ d ∈ Finset.range A, List.count (A, d) ((p.1, A) :: tl) • g (A, d)) =
            ∑ d ∈ Finset.range A, List.count (A, d) tl • g (A, d) from
          Finset.sum_congr rfl (fun d hd => by rw [hc1 d hd]),
        show (∑ c ∈ Finset.range (A + 1), List.count (c, A) ((p.1, A) :: tl) • g (c, A)) =
            ∑ c ∈ Finset.range (A + 1), (List.count (c, A) tl + if c = p.1 then 1 else 0) • g (c, A) from
          Finset.sum_congr rfl (fun c hc => by rw [hc2 c hc])]
      simp only [add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', hc_le, ↓reduceIte]
      abel

private def allRange (n : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range n).foldl (fun b k => b && p k) true

private lemma allRange_eq_true {n : ℕ} {p : ℕ → Bool} :
    allRange n p = true ↔ ∀ k < n, p k = true := by
  unfold allRange
  suffices ∀ (l : List ℕ) (b : Bool),
      l.foldl (fun acc k => acc && p k) b = true ↔ b = true ∧ ∀ k ∈ l, p k = true by
    simpa [List.mem_range] using this (List.range n) true
  intro l b
  induction l generalizing b with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih (b && p hd)]
    cases b <;> cases h : p hd <;> simp

private def equivCheck (xs ys : List (ℕ × ℕ)) : Bool :=
  let A := max (maxCoord xs) (maxCoord ys)
  allRange (A + 1) (fun k => binomialSum xs (A + k) A == binomialSum ys (A + k) A) &&
    allRange (A + 1) (fun k => binomialSum xs A (A + k) == binomialSum ys A (A + k))

private lemma equivCheck_counts {xs ys : List (ℕ × ℕ)} (h : equivCheck xs ys = true) :
    let A := max (maxCoord xs) (maxCoord ys)
    (∀ d < A, (redList A xs).count (A, d) = (redList A ys).count (A, d)) ∧
      (∀ c ≤ A, (redList A xs).count (c, A) = (redList A ys).count (c, A)) := by
  intro A
  simp only [equivCheck, Bool.and_eq_true, allRange_eq_true, beq_iff_eq] at h
  rcases h with ⟨hRow, hCol⟩
  have hAx : maxCoord xs ≤ A := le_max_left _ _
  have hAy : maxCoord ys ≤ A := le_max_right _ _
  let α : ℕ → ℤ := fun d => ((redList A xs).count (A, d) : ℤ) - ((redList A ys).count (A, d) : ℤ)
  let β : ℕ → ℤ := fun c => ((redList A xs).count (c, A) : ℤ) - ((redList A ys).count (c, A) : ℤ)
  have hDiff : ∀ s r, A ≤ s → A ≤ r →
      (binomialSum xs s r : ℤ) - (binomialSum ys s r : ℤ) =
        (∑ d ∈ Finset.range A, α d * (Nat.choose (s - A) (r - d) : ℤ)) +
          ∑ c ∈ Finset.range (A + 1), β c * (Nat.choose (s - c) (r - A) : ℤ) := by
    intro s r hs hr
    rw [← redList_choose hAx hs hr, ← redList_choose hAy hs hr]
    rw [sum_map_boundary _ A (mem_redList hAx), sum_map_boundary _ A (mem_redList hAy)]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
    simp only [α, β, sub_mul, Finset.sum_sub_distrib]
    abel
  have hSumBeta : ∑ c ∈ Finset.range (A + 1), β c = 0 := by
    have h0 := hCol 0 (Nat.zero_lt_succ A)
    simp only [Nat.add_zero] at h0
    have hD0 := hDiff A A le_rfl le_rfl
    rw [h0, sub_self] at hD0
    have hZ : ∑ d ∈ Finset.range A, α d * (Nat.choose (A - A) (A - d) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdlt : 0 < A - d := Nat.sub_pos_of_lt (Finset.mem_range.1 hd)
      simp [Nat.choose_eq_zero_of_lt hdlt]
    have hO : ∑ c ∈ Finset.range (A + 1), β c * (Nat.choose (A - c) (A - A) : ℤ) =
        ∑ c ∈ Finset.range (A + 1), β c := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp
    rw [hZ, zero_add, hO] at hD0
    exact hD0.symm
  have hAlpha : ∀ k, 1 ≤ k → k ≤ A → α (A - k) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk1 hkA
      have hDk := hDiff (A + k) A (by omega) le_rfl
      rw [hRow k (Nat.lt_succ_of_le hkA), sub_self] at hDk
      have hB : ∑ c ∈ Finset.range (A + 1), β c * (Nat.choose (A + k - c) (A - A) : ℤ) = 0 := by
        simpa [Nat.sub_self] using hSumBeta
      rw [hB, add_zero] at hDk
      have hSplit : ∑ d ∈ Finset.range A, α d * (Nat.choose (A + k - A) (A - d) : ℤ) =
          α (A - k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : A - k < A))]
        have hTerm : α (A - k) * (Nat.choose (A + k - A) (A - (A - k)) : ℤ) = α (A - k) := by
          have : A + k - A = k := by omega
          have h2 : A - (A - k) = k := by omega
          rw [this, h2, Nat.choose_self]; simp
        have hRest : ∑ d ∈ (Finset.range A).erase (A - k),
            α d * (Nat.choose (A + k - A) (A - d) : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun d hd => ?_
          have hne : d ≠ A - k := (Finset.mem_erase.1 hd).1
          have hdA : d < A := Finset.mem_range.1 (Finset.mem_erase.1 hd).2
          by_cases hlt : d < A - k
          · have : A + k - A < A - d := by omega
            rw [Nat.choose_eq_zero_of_lt this]; simp
          · have hj1 : 1 ≤ A - d := by omega
            have hjk : A - d < k := by omega
            have hEq : d = A - (A - d) := by omega
            rw [hEq, ih (A - d) hjk hj1 (by omega), zero_mul]
        rw [hTerm, hRest, add_zero]
      rw [hSplit] at hDk
      exact hDk.symm
  have hAlphaAll : ∀ d < A, α d = 0 := by
    intro d hd
    have hEq : d = A - (A - d) := by omega
    rw [hEq]
    exact hAlpha (A - d) (by omega) (by omega)
  have hBeta : ∀ m ≤ A, β m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmA
      have hDm := hDiff A (A + (A - m)) le_rfl (by omega)
      rw [hCol (A - m) (by omega), sub_self] at hDm
      have hZ : ∑ d ∈ Finset.range A, α d * (Nat.choose (A - A) (A + (A - m) - d) : ℤ) = 0 :=
        Finset.sum_eq_zero fun d hd => by rw [hAlphaAll d (Finset.mem_range.1 hd), zero_mul]
      rw [hZ, zero_add] at hDm
      have hSplit : ∑ c ∈ Finset.range (A + 1), β c * (Nat.choose (A - c) (A + (A - m) - A) : ℤ) =
          β m := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (Nat.lt_succ_of_le hmA))]
        have hTerm : β m * (Nat.choose (A - m) (A + (A - m) - A) : ℤ) = β m := by
          have : A + (A - m) - A = A - m := by omega
          rw [this, Nat.choose_self]; simp
        have hRest : ∑ c ∈ (Finset.range (A + 1)).erase m,
            β c * (Nat.choose (A - c) (A + (A - m) - A) : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          have hne : c ≠ m := (Finset.mem_erase.1 hc).1
          have hcA : c ≤ A := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_erase.1 hc).2)
          by_cases hlt : c < m
          · rw [ih c hlt (by omega), zero_mul]
          · have : A - c < A + (A - m) - A := by omega
            rw [Nat.choose_eq_zero_of_lt this]; simp
        rw [hTerm, hRest, add_zero]
      rw [hSplit] at hDm
      exact hDm.symm
  refine ⟨fun d hd => ?_, fun c hc => ?_⟩
  · have := hAlphaAll d hd
    dsimp only [α] at this
    omega
  · have := hBeta c hc
    dsimp only [β] at this
    omega

private lemma equivCheck_iff {xs ys : List (ℕ × ℕ)} :
    equivCheck xs ys = true ↔ equivalent xs ys := by
  constructor
  · intro h s r hbs hby
    have hxs := (maxCoord_le_of_boundsShifts hbs)
    have hys := (maxCoord_le_of_boundsShifts hby)
    set A := max (maxCoord xs) (maxCoord ys)
    have hsA : A ≤ s := max_le hxs.1 hys.1
    have hrA : A ≤ r := max_le hxs.2 hys.2
    have hAx : maxCoord xs ≤ A := le_max_left _ _
    have hAy : maxCoord ys ≤ A := le_max_right _ _
    obtain ⟨hc1, hc2⟩ := equivCheck_counts h
    rw [← redList_choose hAx hsA hrA, ← redList_choose hAy hsA hrA]
    rw [sum_map_boundary _ A (mem_redList hAx), sum_map_boundary _ A (mem_redList hAy)]
    congr 1
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [hc1 d (Finset.mem_range.1 hd)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      rw [hc2 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))]
  · intro heq
    set A := max (maxCoord xs) (maxCoord ys)
    have hAx : maxCoord xs ≤ A := le_max_left _ _
    have hAy : maxCoord ys ≤ A := le_max_right _ _
    simp only [equivCheck, Bool.and_eq_true, allRange_eq_true, beq_iff_eq]
    constructor
    · intro k _
      exact heq (A + k) A
        (boundsShifts_of_le (le_trans hAx (Nat.le_add_right _ _)) hAx)
        (boundsShifts_of_le (le_trans hAy (Nat.le_add_right _ _)) hAy)
    · intro k _
      exact heq A (A + k)
        (boundsShifts_of_le hAx (le_trans hAx (Nat.le_add_right _ _)))
        (boundsShifts_of_le hAy (le_trans hAy (Nat.le_add_right _ _)))

/-! ### 3. Polynomial identity and coordinate bound for short equivalent lists -/

private lemma poly_eq_of_equivalent {xs ys : List (ℕ × ℕ)} (heq : equivalent xs ys) :
    let A := max (maxCoord xs) (maxCoord ys)
    (xs.map (termPoly A)).sum = (ys.map (termPoly A)).sum := by
  intro A
  have hAx : maxCoord xs ≤ A := le_max_left _ _
  have hAy : maxCoord ys ≤ A := le_max_right _ _
  obtain ⟨hc1, hc2⟩ := equivCheck_counts (equivCheck_iff.2 heq)
  rw [← redList_termPoly hAx, ← redList_termPoly hAy]
  rw [sum_map_boundary _ A (mem_redList hAx), sum_map_boundary _ A (mem_redList hAy)]
  congr 1
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [hc1 d (Finset.mem_range.1 hd)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [hc2 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))]

private lemma termPoly_factor {A B : ℕ} (hBA : B ≤ A) {p : ℕ × ℕ} (_hp1 : p.1 ≤ B) (hp2 : p.2 ≤ B) :
    termPoly A p = (1 - X) ^ (A - B) * termPoly B p := by
  simp only [termPoly]
  have hEq : A + p.1 - p.2 = (A - B) + (B + p.1 - p.2) := by omega
  rw [hEq, pow_add]
  ring

private lemma one_sub_X_pow_coeff_zero (e : ℕ) :
    ((1 - X : Polynomial ℚ) ^ e).coeff 0 = 1 := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X_zero, sub_zero, ih]

private lemma coeff_one_sub_X_pow_one (e : ℕ) :
    ((1 - X : Polynomial ℚ) ^ e).coeff 1 = - (e : ℚ) := by
  induction e with
  | zero => rw [pow_zero, coeff_one]; simp
  | succ e ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X, ih, one_sub_X_pow_coeff_zero]
    push_cast; ring

private lemma abs_coeff_one_sub_X_pow (e k : ℕ) :
    |((1 - X : Polynomial ℚ) ^ e).coeff k| ≤ (2 : ℚ) ^ e := by
  induction e generalizing k with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ e ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    cases k with
    | zero =>
      simp only [coeff_mul_X_zero, sub_zero]
      exact le_trans (ih 0) (by norm_num [pow_succ])
    | succ k =>
      rw [coeff_mul_X]
      calc |((1 - X : Polynomial ℚ) ^ e).coeff (k + 1) - ((1 - X : Polynomial ℚ) ^ e).coeff k|
          ≤ |((1 - X : Polynomial ℚ) ^ e).coeff (k + 1)| + |((1 - X : Polynomial ℚ) ^ e).coeff k| :=
            abs_sub _ _
        _ ≤ 2 ^ e + 2 ^ e := add_le_add (ih (k + 1)) (ih k)
        _ = 2 ^ (e + 1) := by ring

private lemma abs_coeff_X_pow_mul_one_sub_X_pow (d e k : ℕ) :
    |(X ^ d * (1 - X : Polynomial ℚ) ^ e).coeff k| ≤ (2 : ℚ) ^ e := by
  by_cases hdk : d ≤ k
  · rw [coeff_X_pow_mul']
    split_ifs
    exact abs_coeff_one_sub_X_pow e (k - d)
  · rw [coeff_X_pow_mul']
    simp only [hdk, ↓reduceIte, abs_zero]
    positivity

private lemma X_pow_mul_one_sub_X_pow_coeff_succ (d e : ℕ) :
    (X ^ d * (1 - X : Polynomial ℚ) ^ e).coeff (d + 1) = - (e : ℚ) := by
  rw [coeff_X_pow_mul']
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  exact coeff_one_sub_X_pow_one e

private lemma X_pow_mul_one_sub_X_pow_coeff_self (d e : ℕ) :
    (X ^ d * (1 - X : Polynomial ℚ) ^ e).coeff d = 1 := by
  rw [coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self]
  exact one_sub_X_pow_coeff_zero e

private lemma X_pow_mul_one_sub_X_pow_coeff_of_lt {d e k : ℕ} (hkd : k < d) :
    (X ^ d * (1 - X : Polynomial ℚ) ^ e).coeff k = 0 := by
  rw [coeff_X_pow_mul']
  simp [not_le.2 hkd]

private lemma X_pow_mul_one_sub_X_pow_natDegree_le (d e : ℕ) :
    (X ^ d * (1 - X : Polynomial ℚ) ^ e).natDegree ≤ d + e := by
  refine le_trans natDegree_mul_le (add_le_add ?_ ?_)
  · simp
  · refine le_trans natDegree_pow_le ?_
    have hdeg : (1 - X : Polynomial ℚ).natDegree ≤ 1 := by
      compute_degree!
    nlinarith

private lemma natDegree_sum_le {α : Type*} (l : List α) (f : α → Polynomial ℚ) (N : ℕ)
    (h : ∀ a ∈ l, (f a).natDegree ≤ N) : (l.map f).sum.natDegree ≤ N := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (natDegree_add_le _ _)
      (max_le (h a (by simp)) (ih fun b hb => h b (by simp [hb])))

private lemma abs_coeff_sum_le {α : Type*} (l : List α) (f : α → Polynomial ℚ) (C : ℕ)
    (h : ∀ a ∈ l, ∀ k, |(f a).coeff k| ≤ C) (k : ℕ) :
    |(l.map f).sum.coeff k| ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, coeff_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc |(f a).coeff k + (tl.map f).sum.coeff k|
        ≤ |(f a).coeff k| + |(tl.map f).sum.coeff k| := abs_add_le _ _
      _ ≤ C + (tl.length : ℚ) * C := add_le_add (h a (by simp) k) (ih fun b hb => h b (by simp [hb]))
      _ = ((tl.length : ℚ) + 1) * C := by ring

private lemma mul_sum_list {R : Type*} [Semiring R] {α : Type*} (c : R) (l : List α) (f : α → R) :
    c * (l.map f).sum = (l.map fun x => c * f x).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [mul_add, ih]

private lemma eval_one_sum_ge_one (l : List (ℕ × ℕ)) (A k : ℕ) (p₁ : ℕ × ℕ)
    (hp₁ : p₁ ∈ l) (hp₁eq : A + p₁.1 - p₁.2 = k) :
    (1 : ℚ) ≤ (l.map fun p : ℕ × ℕ => X ^ p.2 * (1 - X : Polynomial ℚ) ^ (A + p.1 - p.2 - k)).sum.eval 1 := by
  have hNonneg : ∀ (m : List (ℕ × ℕ)),
      (0 : ℚ) ≤ (m.map fun p : ℕ × ℕ => X ^ p.2 * (1 - X : Polynomial ℚ) ^ (A + p.1 - p.2 - k)).sum.eval 1 := by
    intro m
    induction m with
    | nil => simp
    | cons w r ihr =>
      simp only [List.map_cons, List.sum_cons, eval_add]
      refine add_nonneg ?_ ihr
      simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, one_pow, one_mul, sub_self]
      positivity
  induction l with
  | nil => cases hp₁
  | cons q tl ih =>
    simp only [List.map_cons, List.sum_cons, eval_add]
    rcases List.mem_cons.1 hp₁ with rfl | htl
    · have hMem1 : (X ^ p₁.2 * (1 - X : Polynomial ℚ) ^ (A + p₁.1 - p₁.2 - k)).eval 1 = 1 := by
        simp [hp₁eq]
      linarith [hMem1, hNonneg tl]
    · have hq0 : (0 : ℚ) ≤ (X ^ q.2 * (1 - X : Polynomial ℚ) ^ (A + q.1 - q.2 - k)).eval 1 := by
        simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, one_pow, one_mul, sub_self]
        positivity
      linarith [ih htl, hq0]

private lemma foldl_min_exp_le_init (A : ℕ) (l : List (ℕ × ℕ)) (m : ℕ) :
    l.foldl (fun acc q => min acc (A + q.1 - q.2)) m ≤ m := by
  induction l generalizing m with
  | nil => exact le_rfl
  | cons q r ihr => exact le_trans (ihr _) (min_le_left _ _)

private lemma cancel_one_sub_X_pow {xs ys : List (ℕ × ℕ)} (heq : equivalent xs ys) :
    let B := maxCoord xs
    (∀ p ∈ ys, p.2 ≤ B + p.1) ∧
      (xs.map (termPoly B)).sum =
        (ys.map fun p => X ^ p.2 * (1 - X : Polynomial ℚ) ^ (B + p.1 - p.2)).sum := by
  intro B
  set A := max (maxCoord xs) (maxCoord ys)
  have hBA : B ≤ A := le_max_left _ _
  have hPoly := poly_eq_of_equivalent heq
  change (xs.map (termPoly A)).sum = (ys.map (termPoly A)).sum at hPoly
  have hLHS : (xs.map (termPoly A)).sum = (1 - X) ^ (A - B) * (xs.map (termPoly B)).sum := by
    rw [mul_sum_list]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have hpB := mem_le_maxCoord hp
    exact termPoly_factor hBA hpB.1 hpB.2
  rw [hLHS] at hPoly
  have hExp : ∀ p ∈ ys, A - B ≤ A + p.1 - p.2 := by
    by_contra hNot
    push Not at hNot
    obtain ⟨p₀, hp₀, hp₀lt⟩ := hNot
    let k := ys.foldl (fun m p => min m (A + p.1 - p.2)) (A - B)
    have hk_le_AB : k ≤ A - B := by
      suffices ∀ (l : List (ℕ × ℕ)) (a : ℕ), l.foldl (fun m p => min m (A + p.1 - p.2)) a ≤ a from
        this ys (A - B)
      intro l a
      induction l generalizing a with
      | nil => exact le_rfl
      | cons hd tl ih =>
        simp only [List.foldl_cons]
        exact le_trans (ih _) (min_le_left _ _)
    have hk_le : ∀ p ∈ ys, k ≤ A + p.1 - p.2 := by
      suffices ∀ (l : List (ℕ × ℕ)) (a : ℕ),
          ∀ p ∈ l, l.foldl (fun m q => min m (A + q.1 - q.2)) a ≤ A + p.1 - p.2 from
        this ys (A - B)
      intro l a p hp
      induction l generalizing a with
      | nil => cases hp
      | cons hd tl ih =>
        simp only [List.foldl_cons]
        rcases List.mem_cons.1 hp with rfl | htl
        · exact le_trans (foldl_min_exp_le_init A tl _) (min_le_right _ _)
        · exact ih _ htl
    have hk_lt : k < A - B := lt_of_le_of_lt (hk_le p₀ hp₀) hp₀lt
    have hk_mem : ∃ p ∈ ys, A + p.1 - p.2 = k := by
      have hk_or : k = A - B ∨ ∃ p ∈ ys, A + p.1 - p.2 = k := by
        suffices ∀ (l : List (ℕ × ℕ)) (a : ℕ),
            l.foldl (fun m p => min m (A + p.1 - p.2)) a = a ∨
              ∃ p ∈ l, A + p.1 - p.2 = l.foldl (fun m p => min m (A + p.1 - p.2)) a from
          this ys (A - B)
        intro l a
        induction l generalizing a with
        | nil => left; rfl
        | cons hd tl ih =>
          simp only [List.foldl_cons]
          rcases ih (min a (A + hd.1 - hd.2)) with h1 | ⟨q, hq, hqeq⟩
          · rw [h1]
            rcases min_cases a (A + hd.1 - hd.2) with ⟨hm, _⟩ | ⟨hm, _⟩
            · left; exact hm
            · right; exact ⟨hd, by simp, hm.symm⟩
          · right; exact ⟨q, by simp [hq], hqeq⟩
      rcases hk_or with hAB | hmem
      · omega
      · exact hmem
    have hFactorL : (1 - X : Polynomial ℚ) ^ (A - B) * (xs.map (termPoly B)).sum =
        (1 - X) ^ k * ((1 - X) ^ (A - B - k) * (xs.map (termPoly B)).sum) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk_le_AB]
    have hFactorR : (ys.map (termPoly A)).sum =
        (1 - X : Polynomial ℚ) ^ k *
          (ys.map fun p : ℕ × ℕ => X ^ p.2 * (1 - X) ^ (A + p.1 - p.2 - k)).sum := by
      rw [mul_sum_list]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      simp only [termPoly]
      have hpk := hk_le p hp
      rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hpk]
    rw [hFactorL, hFactorR] at hPoly
    have hne : (1 - X : Polynomial ℚ) ^ k ≠ 0 := pow_ne_zero k (by
      intro h0
      have := congrArg (eval 0) h0
      simp at this)
    have hCancel := mul_left_cancel₀ hne hPoly
    have hEval := congrArg (eval 1) hCancel
    have hABk : 1 ≤ A - B - k := by omega
    have hEvalL : ((1 - X : Polynomial ℚ) ^ (A - B - k) * (xs.map (termPoly B)).sum).eval 1 = 0 := by
      simp [eval_pow, sub_self, zero_pow (by omega : A - B - k ≠ 0)]
    rw [hEvalL] at hEval
    obtain ⟨p₁, hp₁, hp₁eq⟩ := hk_mem
    have hEvalR := eval_one_sum_ge_one ys A k p₁ hp₁ hp₁eq
    linarith
  have hBound : ∀ p ∈ ys, p.2 ≤ B + p.1 := by
    intro p hp
    have := hExp p hp
    have hpA := mem_le_maxCoord hp
    have : p.2 ≤ A + p.1 := le_trans (le_trans hpA.2 (le_max_right _ _)) (Nat.le_add_right _ _)
    omega
  refine ⟨hBound, ?_⟩
  have hRHS : (ys.map (termPoly A)).sum =
      (1 - X : Polynomial ℚ) ^ (A - B) *
        (ys.map fun p : ℕ × ℕ => X ^ p.2 * (1 - X : Polynomial ℚ) ^ (B + p.1 - p.2)).sum := by
    rw [mul_sum_list]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    simp only [termPoly]
    have hpA := mem_le_maxCoord hp
    have hpB := hBound p hp
    have hEq : A + p.1 - p.2 = (A - B) + (B + p.1 - p.2) := by omega
    rw [hEq, pow_add]; ring
  rw [hRHS] at hPoly
  have hne : (1 - X : Polynomial ℚ) ^ (A - B) ≠ 0 := pow_ne_zero (A - B) (by
    intro h0
    have := congrArg (eval 0) h0
    simp at this)
  exact mul_left_cancel₀ hne hPoly

private def stepBound (B L : ℕ) : ℕ → ℕ
  | 0 => 2 * B
  | i + 1 =>
    let M := stepBound B L i
    M + L + L * 2 ^ (2 * B) + L * 2 ^ M

private lemma stepBound_mono (B L : ℕ) : Monotone (stepBound B L) := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    refine le_trans ih ?_
    dsimp [stepBound]
    omega

private lemma foldl_min_le_init (l : List (ℕ × ℕ)) (a : ℕ) :
    l.foldl (fun m q => min m q.1) a ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons q r ih => exact le_trans (ih _) (min_le_left _ _)

private lemma split_filter_sum (l : List (ℕ × ℕ)) (D : ℕ) :
    (l.map fun p : ℕ × ℕ => X ^ p.1 * (1 - X : Polynomial ℚ) ^ p.2).sum =
      ((l.filter fun p => decide (p.1 < D)).map fun p : ℕ × ℕ => X ^ p.1 * (1 - X : Polynomial ℚ) ^ p.2).sum +
        ((l.filter fun p => decide (D ≤ p.1)).map fun p : ℕ × ℕ => X ^ p.1 * (1 - X : Polynomial ℚ) ^ p.2).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons, List.filter_cons]
    by_cases hlt : hd.1 < D
    · have hge : ¬ (D ≤ hd.1) := by omega
      rw [if_pos (by simp [hlt]), if_neg (by simp [hge]), List.map_cons, List.sum_cons, ih]
      ring
    · have hge : D ≤ hd.1 := by omega
      rw [if_neg (by simp [hlt]), if_pos (by simp [hge]), List.map_cons, List.sum_cons, ih]
      ring

private lemma above_coeff_zero (l : List (ℕ × ℕ)) (dStar k : ℕ)
    (hle : ∀ p ∈ l, dStar ≤ p.1) (hk : k < dStar) :
    (l.map fun p : ℕ × ℕ => X ^ p.1 * (1 - X : Polynomial ℚ) ^ p.2).sum.coeff k = 0 := by
  induction l with
  | nil => simp
  | cons q tl ih =>
    rw [List.map_cons, List.sum_cons, coeff_add]
    have hqd := hle q (by simp)
    rw [X_pow_mul_one_sub_X_pow_coeff_of_lt (by omega : k < q.1), zero_add]
    exact ih fun z hz => hle z (by simp [hz])

private lemma above_eval_pos (l : List (ℕ × ℕ)) (hne : l ≠ []) :
    (0 : ℚ) < (l.map fun p : ℕ × ℕ => X ^ p.1 * (1 - X : Polynomial ℚ) ^ p.2).sum.eval (1 / 2 : ℚ) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons q tl ih =>
    rw [List.map_cons, List.sum_cons, eval_add]
    have hPosTerm : (0 : ℚ) < (X ^ q.1 * (1 - X : Polynomial ℚ) ^ q.2).eval (1 / 2 : ℚ) := by
      simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
      positivity
    by_cases htl : tl = []
    · subst htl; simpa using hPosTerm
    · exact add_pos hPosTerm (ih htl)

private lemma above_coeff_succ (l : List (ℕ × ℕ)) (dStar : ℕ) (hle : ∀ p ∈ l, dStar ≤ p.1) :
    (l.map fun p : ℕ × ℕ => X ^ p.1 * (1 - X : Polynomial ℚ) ^ p.2).sum.coeff (dStar + 1) =
      ((l.filter fun p => decide (p.1 = dStar + 1)).length : ℚ) -
        ((l.filter fun p => decide (p.1 = dStar)).map fun p => (p.2 : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons q tl ih =>
    rw [List.map_cons, List.sum_cons, coeff_add, List.filter_cons, List.filter_cons]
    have ih' := ih fun z hz => hle z (by simp [hz])
    have hqd := hle q (by simp)
    by_cases hq0 : q.1 = dStar
    · have hq1 : q.1 ≠ dStar + 1 := by omega
      rw [if_neg (by simp [hq1]), if_pos (by simp [hq0]),
        hq0, X_pow_mul_one_sub_X_pow_coeff_succ, ih']
      simp only [List.map_cons, List.sum_cons]
      ring
    · by_cases hq1 : q.1 = dStar + 1
      · rw [if_pos (by simp [hq1]), if_neg (by simp [hq0]),
          hq1, X_pow_mul_one_sub_X_pow_coeff_self, ih']
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      · have hqgt : dStar + 1 < q.1 := by omega
        rw [if_neg (by simp [hq1]), if_neg (by simp [hq0]),
          X_pow_mul_one_sub_X_pow_coeff_of_lt hqgt, zero_add]
        exact ih'

private lemma mem_snd_le_sum (l : List (ℕ × ℕ)) (p : ℕ × ℕ) (hp : p ∈ l) :
    (p.2 : ℚ) ≤ (l.map fun q => (q.2 : ℚ)).sum := by
  induction l with
  | nil => cases hp
  | cons q tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hp with rfl | htl
    · exact le_add_of_nonneg_right (List.sum_nonneg fun x hx => by
        obtain ⟨q', _, rfl⟩ := List.mem_map.1 hx
        exact Nat.cast_nonneg _)
    · exact le_trans (ih htl) (le_add_of_nonneg_left (Nat.cast_nonneg _))

private lemma length_filter_lt_of_false {α : Type*} (l : List α) (P : α → Bool) (a : α)
    (ha : a ∈ l) (hPa : P a = false) : (l.filter P).length < l.length := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.1 ha with rfl | htl
    · simp only [hPa, Bool.false_eq_true, ↓reduceIte]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · cases P hd <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · exact Nat.succ_lt_succ (ih htl)

private lemma bound_pairs_step (Q : Polynomial ℚ) (B L : ℕ)
    (hDeg : Q.natDegree ≤ 2 * B)
    (hCoeff : ∀ k, |Q.coeff k| ≤ (L : ℚ) * (2 : ℚ) ^ (2 * B))
    (pairs : List (ℕ × ℕ)) (hLen : pairs.length ≤ L)
    (hQ : Q = (pairs.map fun p => X ^ p.1 * (1 - X : Polynomial ℚ) ^ p.2).sum) :
    ∀ i : ℕ, ∃ D : ℕ,
      (∀ p ∈ pairs, p.1 < D → p.1 + p.2 ≤ stepBound B L i) ∧
        (pairs.filter (fun p => decide (D ≤ p.1))).length ≤ pairs.length - i := by
  intro i
  induction i with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · intro p _ hp0; cases hp0
    · simp
  | succ i ih =>
    obtain ⟨D, hSmall, hRem⟩ := ih
    let above := pairs.filter fun p => decide (D ≤ p.1)
    by_cases hEmpty : above = []
    · refine ⟨D, ?_, ?_⟩
      · intro p hp hlt
        exact le_trans (hSmall p hp hlt) (stepBound_mono B L (Nat.le_succ i))
      · change above.length ≤ pairs.length - (i + 1)
        rw [hEmpty]; simp
    · let dStar := above.foldl (fun m p => min m p.1) (above.head hEmpty).1
      have hdStar_mem : ∃ p ∈ above, p.1 = dStar := by
        suffices ∀ (l : List (ℕ × ℕ)) (a : ℕ),
            l.foldl (fun m p => min m p.1) a = a ∨
              ∃ p ∈ l, p.1 = l.foldl (fun m p => min m p.1) a by
          rcases this above (above.head hEmpty).1 with h1 | h2
          · refine ⟨above.head hEmpty, List.head_mem hEmpty, ?_⟩
            exact h1.symm
          · exact h2
        intro l a
        induction l generalizing a with
        | nil => left; rfl
        | cons hd tl ihL =>
          simp only [List.foldl_cons]
          rcases ihL (min a hd.1) with h1 | ⟨q, hq, hqeq⟩
          · rw [h1]
            rcases min_cases a hd.1 with ⟨hm, _⟩ | ⟨hm, _⟩
            · left; exact hm
            · right; exact ⟨hd, by simp, hm.symm⟩
          · right; exact ⟨q, by simp [hq], hqeq⟩
      have hdStar_le : ∀ p ∈ above, dStar ≤ p.1 := by
        suffices ∀ (l : List (ℕ × ℕ)) (a : ℕ) (p : ℕ × ℕ), p ∈ l →
            l.foldl (fun m q => min m q.1) a ≤ p.1 from
          this above (above.head hEmpty).1
        intro l a p hp
        induction l generalizing a with
        | nil => cases hp
        | cons hd tl ihL =>
          simp only [List.foldl_cons]
          rcases List.mem_cons.1 hp with rfl | htl
          · exact le_trans (foldl_min_le_init tl (min a p.1)) (min_le_right _ _)
          · exact ihL _ htl
      obtain ⟨pStar, hpStar, hpStarEq⟩ := hdStar_mem
      have hD_le_dStar : D ≤ dStar := by
        have := (List.mem_filter.1 hpStar).2
        simp only [decide_eq_true_eq] at this
        omega
      let S := pairs.filter fun p => decide (p.1 < D)
      have hSplitSum : Q =
          (S.map fun p => X ^ p.1 * (1 - X : Polynomial ℚ) ^ p.2).sum +
            (above.map fun p => X ^ p.1 * (1 - X : Polynomial ℚ) ^ p.2).sum := by
        rw [hQ]
        exact split_filter_sum pairs D
      let M := stepBound B L i
      let R := Q - (S.map fun p => X ^ p.1 * (1 - X : Polynomial ℚ) ^ p.2).sum
      have hR_eq : R = (above.map fun p => X ^ p.1 * (1 - X : Polynomial ℚ) ^ p.2).sum := by
        dsimp [R]; rw [hSplitSum]; ring
      have hR_deg : R.natDegree ≤ M := by
        dsimp [R]
        refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans hDeg (by
            have : stepBound B L 0 ≤ stepBound B L i := stepBound_mono B L (Nat.zero_le i)
            simpa [stepBound] using this)
        · refine natDegree_sum_le S _ M fun p hp => ?_
          have hpM := hSmall p (List.mem_filter.1 hp).1 (by
            have := (List.mem_filter.1 hp).2
            simpa using this)
          exact le_trans (X_pow_mul_one_sub_X_pow_natDegree_le p.1 p.2) hpM
      have hdStar_le_M : dStar ≤ M := by
        by_contra hBig
        have hMlt : M < dStar := by omega
        have hR_zero_coeff : ∀ k ≤ M, R.coeff k = 0 := by
          intro k hk
          rw [hR_eq]
          exact above_coeff_zero above dStar k hdStar_le (lt_of_le_of_lt hk hMlt)
        have hR_zero : R = 0 := by
          ext k
          by_cases hk : k ≤ M
          · simp [hR_zero_coeff k hk]
          · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR_deg (by omega)), coeff_zero]
        have hEvalR : R.eval (1 / 2 : ℚ) = 0 := by rw [hR_zero, eval_zero]
        have hPos : (0 : ℚ) < R.eval (1 / 2 : ℚ) := by
          rw [hR_eq]
          exact above_eval_pos above hEmpty
        linarith
      -- Bound |R.coeff (dStar + 1)|
      have hS_len : S.length ≤ L := le_trans (List.length_filter_le _ _) hLen
      have hR_coeff : |R.coeff (dStar + 1)| ≤ (L : ℚ) * (2 : ℚ) ^ (2 * B) + (L : ℚ) * (2 : ℚ) ^ M := by
        dsimp [R]
        rw [coeff_sub]
        refine le_trans (abs_sub _ _) (add_le_add (hCoeff _) ?_)
        refine le_trans (abs_coeff_sum_le S _ (2 ^ M) (fun p hp k => ?_) (dStar + 1)) ?_
        · have hpM := hSmall p (List.mem_filter.1 hp).1 (by
            have := (List.mem_filter.1 hp).2
            simpa using this)
          have hpe : p.2 ≤ M := by omega
          refine le_trans (abs_coeff_X_pow_mul_one_sub_X_pow p.1 p.2 k) ?_
          exact_mod_cast Nat.pow_le_pow_right (by omega) hpe
        · push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS_len) (by positivity)
      -- Express R.coeff (dStar + 1) using `above`
      have hR_coeff_eq : R.coeff (dStar + 1) =
          ((above.filter fun p => decide (p.1 = dStar + 1)).length : ℚ) -
            ((above.filter fun p => decide (p.1 = dStar)).map fun p => (p.2 : ℚ)).sum := by
        rw [hR_eq]
        exact above_coeff_succ above dStar hdStar_le
      -- Bound every `p.2` for `p ∈ above` with `p.1 = dStar`
      have h_above_len : above.length ≤ L := le_trans (List.length_filter_le _ _) hLen
      have hSum_e : ((above.filter fun p => decide (p.1 = dStar)).map fun p => (p.2 : ℚ)).sum ≤
          (L : ℚ) + (L : ℚ) * (2 : ℚ) ^ (2 * B) + (L : ℚ) * (2 : ℚ) ^ M := by
        have h1 : ((above.filter fun p => decide (p.1 = dStar + 1)).length : ℚ) ≤ L := by
          exact_mod_cast le_trans (List.length_filter_le _ _) h_above_len
        have h2 : - R.coeff (dStar + 1) ≤ |R.coeff (dStar + 1)| := neg_le_abs _
        linarith
      have h_e_le : ∀ p ∈ above, p.1 = dStar →
          p.2 ≤ L + L * 2 ^ (2 * B) + L * 2 ^ M := by
        intro p hp hp1
        have hpm : p ∈ above.filter fun q => decide (q.1 = dStar) :=
          List.mem_filter.2 ⟨hp, by simp [hp1]⟩
        have hp_le_sum : (p.2 : ℚ) ≤
            ((above.filter fun q => decide (q.1 = dStar)).map fun q => (q.2 : ℚ)).sum :=
          mem_snd_le_sum _ p hpm
        have h_rat : (p.2 : ℚ) ≤ ((L + L * 2 ^ (2 * B) + L * 2 ^ M : ℕ) : ℚ) := by
          push_cast; linarith
        exact_mod_cast h_rat
      refine ⟨dStar + 1, ?_, ?_⟩
      · intro p hp hlt
        by_cases hD : p.1 < D
        · exact le_trans (hSmall p hp hD) (stepBound_mono B L (Nat.le_succ i))
        · have hpAbove : p ∈ above := List.mem_filter.2 ⟨hp, by simp; omega⟩
          have hpd : dStar ≤ p.1 := hdStar_le p hpAbove
          have hpeq : p.1 = dStar := by omega
          have he := h_e_le p hpAbove hpeq
          dsimp [stepBound]
          change p.1 + p.2 ≤ M + L + L * 2 ^ (2 * B) + L * 2 ^ M
          omega
      · have hSub : pairs.filter (fun p => decide (dStar + 1 ≤ p.1)) =
            above.filter (fun p => decide (dStar + 1 ≤ p.1)) := by
          rw [List.filter_filter]
          congr 1; funext p
          by_cases h1 : dStar + 1 ≤ p.1
          · have h2 : D ≤ p.1 := by omega
            simp [h1, h2]
          · simp [h1]
        rw [hSub]
        have hStrict : (above.filter fun p => decide (dStar + 1 ≤ p.1)).length < above.length :=
          length_filter_lt_of_false above (fun p => decide (dStar + 1 ≤ p.1)) pStar hpStar
            (by simp [hpStarEq])
        change above.length ≤ pairs.length - i at hRem
        omega

private lemma coord_bound_of_equivalent {xs ys : List (ℕ × ℕ)} (heq : equivalent xs ys)
    (hlen : ys.length ≤ xs.length) :
    ∀ p ∈ ys, p.1 ≤ stepBound (maxCoord xs) xs.length xs.length ∧
      p.2 ≤ stepBound (maxCoord xs) xs.length xs.length := by
  set B := maxCoord xs
  set L := xs.length
  obtain ⟨hExp, hPoly⟩ := cancel_one_sub_X_pow heq
  let Q : Polynomial ℚ := (xs.map (termPoly B)).sum
  have hDeg : Q.natDegree ≤ 2 * B := by
    refine natDegree_sum_le xs (termPoly B) (2 * B) fun p hp => ?_
    have hpB := mem_le_maxCoord hp
    refine le_trans (X_pow_mul_one_sub_X_pow_natDegree_le p.2 (B + p.1 - p.2)) ?_
    omega
  have hCoeff : ∀ k, |Q.coeff k| ≤ (L : ℚ) * (2 : ℚ) ^ (2 * B) := by
    intro k
    have h := abs_coeff_sum_le xs (termPoly B) (2 ^ (2 * B)) (fun p hp j => by
      have hpB := mem_le_maxCoord hp
      refine le_trans (abs_coeff_X_pow_mul_one_sub_X_pow p.2 (B + p.1 - p.2) j) ?_
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : B + p.1 - p.2 ≤ 2 * B)) k
    simpa [L] using h
  let pairs := ys.map fun p => (p.2, B + p.1 - p.2)
  have hPairsLen : pairs.length ≤ L := by simpa [pairs, L] using hlen
  have hQ : Q = (pairs.map fun q => X ^ q.1 * (1 - X : Polynomial ℚ) ^ q.2).sum := by
    dsimp [Q, pairs]
    rw [hPoly, List.map_map]
    rfl
  obtain ⟨D, hSmall, hRem⟩ := bound_pairs_step Q B L hDeg hCoeff pairs hPairsLen hQ pairs.length
  have hEmpty : pairs.filter (fun q => decide (D ≤ q.1)) = [] := by
    rw [Nat.sub_self, Nat.le_zero, List.length_eq_zero_iff] at hRem
    exact hRem
  intro p hp
  have hq : (p.2, B + p.1 - p.2) ∈ pairs := List.mem_map.2 ⟨p, hp, rfl⟩
  have hq_lt : p.2 < D := by
    by_contra hge
    have hm : (p.2, B + p.1 - p.2) ∈ pairs.filter (fun q => decide (D ≤ q.1)) :=
      List.mem_filter.2 ⟨hq, by simp; omega⟩
    rw [hEmpty] at hm
    cases hm
  have hqBound := hSmall (p.2, B + p.1 - p.2) hq hq_lt
  have hUB : stepBound B L pairs.length ≤ stepBound B L L := stepBound_mono B L hPairsLen
  have hpExp := hExp p hp
  dsimp at hqBound
  constructor <;> omega

/-! ### 4. Computable search algorithm and `Primrec` proof -/

private def pairsUpTo (U : ℕ) : List (ℕ × ℕ) :=
  (List.range (U + 1)).flatMap fun c => (List.range (U + 1)).map fun d => (c, d)

private lemma mem_pairsUpTo {U : ℕ} {p : ℕ × ℕ} :
    p ∈ pairsUpTo U ↔ p.1 ≤ U ∧ p.2 ≤ U := by
  simp [pairsUpTo, Prod.ext_iff]

private def listsOfLen (cands : List (ℕ × ℕ)) : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | n + 1 => (listsOfLen cands n).flatMap fun l => cands.map fun p => p :: l

private lemma mem_listsOfLen {cands : List (ℕ × ℕ)} {n : ℕ} {l : List (ℕ × ℕ)} :
    l ∈ listsOfLen cands n ↔ l.length = n ∧ ∀ p ∈ l, p ∈ cands := by
  induction n generalizing l with
  | zero =>
    simp [listsOfLen]
    aesop
  | succ n ih =>
    simp only [listsOfLen, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨tl, htl, p, hp, rfl⟩
      obtain ⟨hlen, hmem⟩ := ih.1 htl
      refine ⟨by simp [hlen], fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hqtl
      · exact hp
      · exact hmem q hqtl
    · rintro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons hd tl =>
        refine ⟨tl, ih.2 ⟨by simpa using hlen, fun q hq => hmem q (by simp [hq])⟩,
          hd, hmem hd (by simp), rfl⟩

private def optU (xs : List (ℕ × ℕ)) : ℕ :=
  stepBound (maxCoord xs) xs.length xs.length

private def optFiltLists (xs : List (ℕ × ℕ)) (len : ℕ) : List (List (ℕ × ℕ)) :=
  (listsOfLen (pairsUpTo (optU xs)) len).filter (equivCheck xs)

private def optHasLen (xs : List (ℕ × ℕ)) (len : ℕ) : Bool :=
  !(optFiltLists xs len).isEmpty

private def optMinLen (xs : List (ℕ × ℕ)) : ℕ :=
  ((List.range (xs.length + 1)).filter (optHasLen xs)).head?.getD xs.length

private def optShift (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (optFiltLists xs (optMinLen xs)).head?.getD xs

private lemma range'_le_of_head? (a b : ℕ) (p : ℕ → Bool) (m k : ℕ)
    (hm : ((List.range' a b).filter p).head? = some m)
    (hk : k ∈ (List.range' a b).filter p) : m ≤ k := by
  induction b generalizing a with
  | zero => simp at hk
  | succ b ih =>
    rw [List.range'_succ, List.filter_cons] at hm hk
    cases hpa : p a with
    | true =>
      simp only [hpa, ↓reduceIte] at hm hk
      simp only [List.head?_cons, Option.some.injEq] at hm
      subst hm
      rcases List.mem_cons.1 hk with rfl | htl
      · exact le_rfl
      · obtain ⟨j, _, rfl⟩ := List.mem_range'.1 (List.mem_filter.1 htl).1
        omega
    | false =>
      simp only [hpa, Bool.false_eq_true, ↓reduceIte] at hm hk
      exact ih (a + 1) hm hk

private lemma optShift_spec (xs : List (ℕ × ℕ)) :
    equivalent xs (optShift xs) ∧ ∀ ys, equivalent xs ys → (optShift xs).length ≤ ys.length := by
  let U := optU xs
  let cands := pairsUpTo U
  let hasLen := optHasLen xs
  let minLen := optMinLen xs
  have hxs_le_U : maxCoord xs ≤ U := by
    have h0 : 2 * maxCoord xs ≤ U := by
      simpa [U, optU, stepBound] using stepBound_mono (maxCoord xs) xs.length (Nat.zero_le xs.length)
    omega
  have hxs_cands : xs ∈ listsOfLen cands xs.length := by
    refine mem_listsOfLen.2 ⟨rfl, fun p hp => mem_pairsUpTo.2 ?_⟩
    have hpB := mem_le_maxCoord hp
    exact ⟨le_trans hpB.1 hxs_le_U, le_trans hpB.2 hxs_le_U⟩
  have hxs_hasLen : hasLen xs.length = true := by
    simp only [hasLen, optHasLen, optFiltLists, Bool.not_eq_true',
      List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨xs, List.mem_filter.2 ⟨hxs_cands, equivCheck_iff.2 fun _ _ _ _ => rfl⟩⟩
  have hFilterNonempty : ((List.range (xs.length + 1)).filter hasLen) ≠ [] := by
    intro hEmpty
    have hm : xs.length ∈ (List.range (xs.length + 1)).filter hasLen :=
      List.mem_filter.2 ⟨List.mem_range.2 (Nat.lt_succ_self _), hxs_hasLen⟩
    rw [hEmpty] at hm
    cases hm
  cases hList : (List.range (xs.length + 1)).filter hasLen with
  | nil => exact absurd hList hFilterNonempty
  | cons m mtl =>
    have hmHead : ((List.range (xs.length + 1)).filter hasLen).head? = some m := by
      rw [hList]; rfl
    have hm_minLen : minLen = m := by
      dsimp only [minLen, optMinLen]
      change ((List.range (xs.length + 1)).filter hasLen).head?.getD xs.length = m
      rw [hmHead]; rfl
    have hm_mem : m ∈ (List.range (xs.length + 1)).filter hasLen := by
      rw [hList]; simp
    have hm_hasLen : hasLen m = true := (List.mem_filter.1 hm_mem).2
    have hm_nonempty : (listsOfLen cands m).filter (equivCheck xs) ≠ [] := by
      simpa [hasLen, optHasLen, optFiltLists, cands, U, List.isEmpty_eq_false_iff_exists_mem] using hm_hasLen
    cases hResList : (listsOfLen cands m).filter (equivCheck xs) with
    | nil => exact absurd hResList hm_nonempty
    | cons res rrtl =>
      have hresHead : ((listsOfLen cands m).filter (equivCheck xs)).head? = some res := by
        rw [hResList]; rfl
      have hres_eq : optShift xs = res := by
        change ((listsOfLen cands minLen).filter (equivCheck xs)).head?.getD xs = res
        rw [hm_minLen, hresHead]
        rfl
      have hres_mem : res ∈ (listsOfLen cands m).filter (equivCheck xs) := by
        rw [hResList]; simp
      have hres_equiv : equivalent xs res := equivCheck_iff.1 (List.mem_filter.1 hres_mem).2
      have hres_len : res.length = m := (mem_listsOfLen.1 (List.mem_filter.1 hres_mem).1).1
      refine ⟨hres_eq ▸ hres_equiv, fun ys hy => ?_⟩
      rw [hres_eq, hres_len]
      by_cases hylen : ys.length ≤ xs.length
      · have hys_cands : ys ∈ listsOfLen cands ys.length := by
          refine mem_listsOfLen.2 ⟨rfl, fun p hp => mem_pairsUpTo.2 ?_⟩
          exact coord_bound_of_equivalent hy hylen p hp
        have hys_hasLen : hasLen ys.length = true := by
          simp only [hasLen, optHasLen, optFiltLists, Bool.not_eq_true',
            List.isEmpty_eq_false_iff_exists_mem]
          exact ⟨ys, List.mem_filter.2 ⟨hys_cands, equivCheck_iff.2 hy⟩⟩
        have hys_mem : ys.length ∈ (List.range (xs.length + 1)).filter hasLen :=
          List.mem_filter.2 ⟨List.mem_range.2 (Nat.lt_succ_of_le hylen), hys_hasLen⟩
        rw [List.range_eq_range'] at hmHead hys_mem
        exact range'_le_of_head? 0 (xs.length + 1) hasLen m ys.length hmHead hys_mem
      · have hm_le : m ≤ xs.length :=
          Nat.lt_succ_iff.1 (List.mem_range.1 (List.mem_filter.1 hm_mem).1)
        omega

/-! ### 5. Primitive recursiveness of `optShift` -/

private def nextChooseRow (row : List ℕ) : List ℕ :=
  (List.range (row.length + 1)).map fun k =>
    if k = 0 then 1 else row.getD (k - 1) 0 + row.getD k 0

private def chooseRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nextChooseRow (chooseRow n)

private lemma chooseRow_length (n : ℕ) : (chooseRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chooseRow, nextChooseRow, ih]

private lemma chooseRow_getD (n k : ℕ) : (chooseRow n).getD k 0 = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [chooseRow]
  | succ n ih =>
    simp only [chooseRow, nextChooseRow, chooseRow_length]
    by_cases hk : k < n + 2
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
      simp only [Option.map_some, Option.getD_some]
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, ih k, ih (k + 1), Nat.choose_succ_succ]
    · have hge : (List.map (fun k => if k = 0 then 1 else (chooseRow n).getD (k - 1) 0 +
          (chooseRow n).getD k 0) (List.range (n + 1 + 1))).length ≤ k := by
        simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      symm
      exact Nat.choose_eq_zero_of_lt (by omega)

private lemma filterMap_cond_some {α : Type*} (l : List α) (q : α → Bool) :
    l.filterMap (fun x => cond (q x) (some x) none) = l.filter q := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases q hd <;> simp [ih]

private lemma foldl_add_eq (a : ℕ) (l : List ℕ) :
    l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons hd tl ih => simp [List.foldl_cons, List.sum_cons, ih, Nat.add_assoc]

private lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have hStep : Primrec₂ (fun (a : ℕ) (ih : ℕ × ℕ) => ih.2 * a) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  have hRec : Primrec₂ (fun (a : ℕ) (n : ℕ) =>
      n.rec (motive := fun _ => ℕ) 1 fun _ IH => IH * a) :=
    Primrec.nat_rec (Primrec.const 1) hStep
  refine hRec.of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp [Nat.pow_succ, ih]

private lemma primrec_choose : Primrec₂ Nat.choose := by
  have hNextElem : Primrec₂ (fun (row : List ℕ) (k : ℕ) =>
      if k = 0 then 1 else row.getD (k - 1) 0 + row.getD k 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 1)
      (Primrec.nat_add.comp
        ((Primrec.list_getD 0).comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
        ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd))
  have hNext : Primrec nextChooseRow :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length)) hNextElem
  have hRow : Primrec chooseRow :=
    (Primrec.nat_rec₁ [1] (Primrec.to₂ (hNext.comp Primrec.snd))).of_eq fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp [chooseRow, ih]
  exact ((Primrec.list_getD 0).comp (hRow.comp Primrec.fst) Primrec.snd).to₂.of_eq
    fun n k => chooseRow_getD n k

private lemma primrec_maxCoord : Primrec maxCoord :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.to₂ <| Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

private lemma primrec_stepBound_fn : Primrec₂ (fun (bl : ℕ × ℕ) (i : ℕ) => stepBound bl.1 bl.2 i) := by
  have hStepFn : Primrec₂ (fun (p : ℕ × ℕ) (ih : ℕ × ℕ) =>
      ih.2 + p.2 + p.2 * 2 ^ (2 * p.1) + p.2 * 2 ^ ih.2) := by
    have hB : Primrec fun a : (ℕ × ℕ) × (ℕ × ℕ) => a.1.1 := Primrec.fst.comp Primrec.fst
    have hL : Primrec fun a : (ℕ × ℕ) × (ℕ × ℕ) => a.1.2 := Primrec.snd.comp Primrec.fst
    have hM : Primrec fun a : (ℕ × ℕ) × (ℕ × ℕ) => a.2.2 := Primrec.snd.comp Primrec.snd
    have h2B : Primrec fun a : (ℕ × ℕ) × (ℕ × ℕ) => 2 ^ (2 * a.1.1) :=
      primrec_nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) hB)
    have h2M : Primrec fun a : (ℕ × ℕ) × (ℕ × ℕ) => 2 ^ a.2.2 :=
      primrec_nat_pow.comp (Primrec.const 2) hM
    exact Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp hM hL) (Primrec.nat_mul.comp hL h2B))
      (Primrec.nat_mul.comp hL h2M)
  refine (Primrec.nat_rec (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) hStepFn).of_eq fun p i => ?_
  induction i with
  | zero => rfl
  | succ i ih => simp [stepBound, ih]

private lemma primrec_binomialSum :
    Primrec (fun x : List (ℕ × ℕ) × ℕ × ℕ => binomialSum x.1 x.2.1 x.2.2) := by
  unfold binomialSum
  have hElem : Primrec₂ (fun (x : List (ℕ × ℕ) × ℕ × ℕ) (p : ℕ × ℕ) =>
      Nat.choose (x.2.1 - p.1) (x.2.2 - p.2)) :=
    primrec_choose.comp
      (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
  have hMap : Primrec fun x : List (ℕ × ℕ) × ℕ × ℕ =>
      x.1.map fun p => Nat.choose (x.2.1 - p.1) (x.2.2 - p.2) :=
    Primrec.list_map Primrec.fst hElem
  have hSum : Primrec (List.sum : List ℕ → ℕ) :=
    (Primrec.list_foldl (σ := ℕ) Primrec.id (Primrec.const 0)
      (Primrec.to₂ <| Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))).of_eq fun l => by
      simpa using foldl_add_eq 0 l
  exact hSum.comp hMap

private lemma primrec_allRange {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Primrec n) (hp : Primrec₂ p) : Primrec fun a => allRange (n a) (p a) := by
  have hStep : Primrec₂ (fun (a : α) (sb : Bool × ℕ) => sb.1 && p a sb.2) :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd) (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldl (Primrec.list_range.comp hn) (Primrec.const true) hStep).of_eq fun a => rfl

private lemma primrec_equivCheck : Primrec₂ equivCheck := by
  unfold equivCheck
  have hA_len : Primrec fun p : List (ℕ × ℕ) × List (ℕ × ℕ) =>
      max (maxCoord p.1) (maxCoord p.2) + 1 :=
    Primrec.succ.comp (Primrec.nat_max.comp (primrec_maxCoord.comp Primrec.fst)
      (primrec_maxCoord.comp Primrec.snd))
  have hA : Primrec fun p : (List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ =>
      max (maxCoord p.1.1) (maxCoord p.1.2) :=
    Primrec.nat_max.comp (primrec_maxCoord.comp (Primrec.fst.comp Primrec.fst))
      (primrec_maxCoord.comp (Primrec.snd.comp Primrec.fst))
  have hAdd : Primrec fun p : (List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ =>
      max (maxCoord p.1.1) (maxCoord p.1.2) + p.2 :=
    Primrec.nat_add.comp hA Primrec.snd
  have hRowPred : Primrec₂ (fun (p : List (ℕ × ℕ) × List (ℕ × ℕ)) (k : ℕ) =>
      binomialSum p.1 (max (maxCoord p.1) (maxCoord p.2) + k) (max (maxCoord p.1) (maxCoord p.2)) ==
      binomialSum p.2 (max (maxCoord p.1) (maxCoord p.2) + k) (max (maxCoord p.1) (maxCoord p.2))) :=
    Primrec.beq.comp
      (primrec_binomialSum.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair hAdd hA)))
      (primrec_binomialSum.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.pair hAdd hA)))
  have hColPred : Primrec₂ (fun (p : List (ℕ × ℕ) × List (ℕ × ℕ)) (k : ℕ) =>
      binomialSum p.1 (max (maxCoord p.1) (maxCoord p.2)) (max (maxCoord p.1) (maxCoord p.2) + k) ==
      binomialSum p.2 (max (maxCoord p.1) (maxCoord p.2)) (max (maxCoord p.1) (maxCoord p.2) + k)) :=
    Primrec.beq.comp
      (primrec_binomialSum.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair hA hAdd)))
      (primrec_binomialSum.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.pair hA hAdd)))
  exact Primrec.and.comp (primrec_allRange hA_len hRowPred) (primrec_allRange hA_len hColPred)

private lemma primrec_pairsUpTo : Primrec pairsUpTo := by
  unfold pairsUpTo
  have hInner : Primrec₂ (fun (U c : ℕ) => (List.range (U + 1)).map fun d => (c, d)) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ) hInner

private lemma primrec_listsOfLen : Primrec₂ listsOfLen := by
  have hElem : Primrec₂ (fun (x : (List (ℕ × ℕ) × (ℕ × List (List (ℕ × ℕ)))) × List (ℕ × ℕ))
      (p : ℕ × ℕ) => p :: x.2) :=
    Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hInner : Primrec₂ (fun (x : List (ℕ × ℕ) × (ℕ × List (List (ℕ × ℕ)))) (l : List (ℕ × ℕ)) =>
      x.1.map fun p => p :: l) :=
    Primrec.list_map (Primrec.fst.comp Primrec.fst) hElem
  have hStep : Primrec₂ (fun (cands : List (ℕ × ℕ)) (ih : ℕ × List (List (ℕ × ℕ))) =>
      ih.2.flatMap fun l => cands.map fun p => p :: l) :=
    Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) hInner
  refine (Primrec.nat_rec (Primrec.const [[]]) hStep).of_eq fun cands n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [listsOfLen, ih]

private lemma primrec_optU : Primrec optU :=
  primrec_stepBound_fn.comp (Primrec.pair primrec_maxCoord Primrec.list_length) Primrec.list_length

private lemma primrec_optFiltLists : Primrec₂ optFiltLists := by
  have hBase : Primrec fun p : List (ℕ × ℕ) × ℕ => listsOfLen (pairsUpTo (optU p.1)) p.2 :=
    primrec_listsOfLen.comp (primrec_pairsUpTo.comp (primrec_optU.comp Primrec.fst)) Primrec.snd
  have hElem : Primrec₂ (fun (p : List (ℕ × ℕ) × ℕ) (x : List (ℕ × ℕ)) =>
      cond (equivCheck p.1 x) (some x) none) :=
    Primrec.cond (primrec_equivCheck.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact (Primrec.listFilterMap hBase hElem).of_eq fun p => filterMap_cond_some _ _

private lemma primrec_optHasLen : Primrec₂ optHasLen := by
  have hZero : Primrec fun p : List (ℕ × ℕ) × ℕ => (optFiltLists p.1 p.2).length == 0 :=
    Primrec.beq.comp (Primrec.list_length.comp primrec_optFiltLists) (Primrec.const 0)
  exact (Primrec.not.comp hZero).of_eq fun p => by
    dsimp [optHasLen]
    cases optFiltLists p.1 p.2 <;> rfl

private lemma primrec_optMinLen : Primrec optMinLen := by
  have hElem : Primrec₂ (fun (xs : List (ℕ × ℕ)) (len : ℕ) =>
      cond (optHasLen xs len) (some len) none) :=
    Primrec.cond primrec_optHasLen (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  have hFilt : Primrec fun xs : List (ℕ × ℕ) =>
      (List.range (xs.length + 1)).filter (optHasLen xs) :=
    (Primrec.listFilterMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length)) hElem).of_eq
      fun xs => filterMap_cond_some _ _
  exact Primrec.option_getD.comp (Primrec.list_head?.comp hFilt) Primrec.list_length

private lemma primrec_optShift : Primrec optShift :=
  Primrec.option_getD.comp (Primrec.list_head?.comp (primrec_optFiltLists.comp Primrec.id primrec_optMinLen))
    Primrec.id

end OMA.P_mo_187854

theorem OMA.solution : type_of% @OMA.S_mo_187854.main := by
  refine ⟨OMA.P_mo_187854.optShift, OMA.P_mo_187854.primrec_optShift.to_comp,
    OMA.P_mo_187854.optShift_spec⟩

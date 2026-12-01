import OMAStatements.S_mo_267836
import Mathlib

open OMA.S_mo_267836

namespace OMA.P_mo_267836

private lemma realGT_ext {n : ℕ} {T₁ T₂ : RealGT n} (h : T₁.val = T₂.val) : T₁ = T₂ := by
  cases T₁; cases T₂; simp only [RealGT.mk.injEq]; exact h

private lemma realTableauxPair_ext {n : ℕ} {x y : RealTableauxPair n}
    (hP : x.P = y.P) (hQ : x.Q = y.Q) : x = y := by
  cases x; cases y; simp only [RealTableauxPair.mk.injEq]; exact ⟨hP, hQ⟩

/-! ### Local forward and backward Fomin-RSK rules -/

private noncomputable def localFwd {n : ℕ} (mu nu kap : Fin n → ℝ) (a : ℝ) : Fin n → ℝ
  | ⟨0, h⟩ => max (nu ⟨0, h⟩) (kap ⟨0, h⟩) + a
  | ⟨m + 1, h⟩ =>
      max (nu ⟨m + 1, h⟩) (kap ⟨m + 1, h⟩) +
      min (nu ⟨m, by omega⟩) (kap ⟨m, by omega⟩) -
      mu ⟨m, by omega⟩

private noncomputable def localBwdVal {n : ℕ} (hn : 0 < n) (lam nu kap : Fin n → ℝ) : ℝ :=
  lam ⟨0, hn⟩ - max (nu ⟨0, hn⟩) (kap ⟨0, hn⟩)

private noncomputable def localBwdVec {n : ℕ} (lam nu kap : Fin n → ℝ) : Fin n → ℝ :=
  fun k =>
    if h : k.val + 1 < n then
      max (nu ⟨k.val + 1, h⟩) (kap ⟨k.val + 1, h⟩) + min (nu k) (kap k) - lam ⟨k.val + 1, h⟩
    else
      0

private lemma localFwd_comm {n : ℕ} (mu nu kap : Fin n → ℝ) (a : ℝ) :
    localFwd mu kap nu a = localFwd mu nu kap a := by
  ext ⟨k, hk⟩
  cases k with
  | zero => simp [localFwd, max_comm]
  | succ m => simp [localFwd, max_comm, min_comm]

private lemma localBwdVec_comm {n : ℕ} (lam nu kap : Fin n → ℝ) :
    localBwdVec lam kap nu = localBwdVec lam nu kap := by
  ext k
  simp [localBwdVec, max_comm, min_comm]

private lemma localFwd_interlaces_left {n : ℕ} {mu nu kap : Fin n → ℝ} {a : ℝ}
    (hnu : Interlaces nu mu) (hkap : Interlaces kap mu) (ha : 0 ≤ a) :
    Interlaces (localFwd mu nu kap a) nu := by
  refine ⟨?_, ?_⟩
  · intro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [localFwd]
      have h1 : nu ⟨0, hk⟩ ≤ max (nu ⟨0, hk⟩) (kap ⟨0, hk⟩) := le_max_left _ _
      linarith
    | succ m =>
      simp only [localFwd]
      have h1 : nu ⟨m + 1, hk⟩ ≤ max (nu ⟨m + 1, hk⟩) (kap ⟨m + 1, hk⟩) := le_max_left _ _
      have h2 : mu ⟨m, by omega⟩ ≤ min (nu ⟨m, by omega⟩) (kap ⟨m, by omega⟩) :=
        le_min (hnu.1 ⟨m, by omega⟩) (hkap.1 ⟨m, by omega⟩)
      linarith
  · intro m hm
    simp only [localFwd]
    have h1 : max (nu ⟨m + 1, hm⟩) (kap ⟨m + 1, hm⟩) ≤ mu ⟨m, by omega⟩ :=
      max_le (hnu.2 m hm) (hkap.2 m hm)
    have h2 : min (nu ⟨m, by omega⟩) (kap ⟨m, by omega⟩) ≤ nu ⟨m, by omega⟩ := min_le_left _ _
    linarith

private lemma localFwd_interlaces_right {n : ℕ} {mu nu kap : Fin n → ℝ} {a : ℝ}
    (hnu : Interlaces nu mu) (hkap : Interlaces kap mu) (ha : 0 ≤ a) :
    Interlaces (localFwd mu nu kap a) kap := by
  rw [← localFwd_comm]
  exact localFwd_interlaces_left hkap hnu ha

private lemma localFwd_nonneg {n : ℕ} {mu nu kap : Fin n → ℝ} {a : ℝ}
    (hnu : Interlaces nu mu) (hkap : Interlaces kap mu) (ha : 0 ≤ a)
    (hnu0 : ∀ k, 0 ≤ nu k) : ∀ k, 0 ≤ localFwd mu nu kap a k := by
  intro k
  exact le_trans (hnu0 k) ((localFwd_interlaces_left hnu hkap ha).1 k)

private lemma localBwdVal_nonneg {n : ℕ} (hn : 0 < n) {lam nu kap : Fin n → ℝ}
    (hnu : Interlaces lam nu) (hkap : Interlaces lam kap) :
    0 ≤ localBwdVal hn lam nu kap := by
  simp only [localBwdVal]
  have : max (nu ⟨0, hn⟩) (kap ⟨0, hn⟩) ≤ lam ⟨0, hn⟩ := max_le (hnu.1 ⟨0, hn⟩) (hkap.1 ⟨0, hn⟩)
  linarith

private lemma localBwdVec_interlaces_left {n : ℕ} {lam nu kap : Fin n → ℝ}
    (hnu : Interlaces lam nu) (hkap : Interlaces lam kap)
    (hnu0 : ∀ k, 0 ≤ nu k) :
    Interlaces nu (localBwdVec lam nu kap) := by
  refine ⟨?_, ?_⟩
  · intro k
    simp only [localBwdVec]
    split_ifs with h
    · have h1 : max (nu ⟨k.val + 1, h⟩) (kap ⟨k.val + 1, h⟩) ≤ lam ⟨k.val + 1, h⟩ :=
        max_le (hnu.1 ⟨k.val + 1, h⟩) (hkap.1 ⟨k.val + 1, h⟩)
      have h2 : min (nu k) (kap k) ≤ nu k := min_le_left _ _
      linarith
    · exact hnu0 k
  · intro m hm
    simp only [localBwdVec]
    rw [dif_pos hm]
    have h1 : nu ⟨m + 1, hm⟩ ≤ max (nu ⟨m + 1, hm⟩) (kap ⟨m + 1, hm⟩) := le_max_left _ _
    have h2 : lam ⟨m + 1, hm⟩ ≤ min (nu ⟨m, by omega⟩) (kap ⟨m, by omega⟩) :=
      le_min (hnu.2 m hm) (hkap.2 m hm)
    linarith

private lemma localBwdVec_interlaces_right {n : ℕ} {lam nu kap : Fin n → ℝ}
    (hnu : Interlaces lam nu) (hkap : Interlaces lam kap)
    (hkap0 : ∀ k, 0 ≤ kap k) :
    Interlaces kap (localBwdVec lam nu kap) := by
  rw [← localBwdVec_comm]
  exact localBwdVec_interlaces_left hkap hnu hkap0

private lemma localBwdVec_nonneg {n : ℕ} {lam nu kap : Fin n → ℝ}
    (hnu : Interlaces lam nu) (hkap : Interlaces lam kap)
    (hnu0 : ∀ k, 0 ≤ nu k) : ∀ k, 0 ≤ localBwdVec lam nu kap k := by
  intro k
  simp only [localBwdVec]
  split_ifs with h
  · have h1 : nu ⟨k.val + 1, h⟩ ≤ max (nu ⟨k.val + 1, h⟩) (kap ⟨k.val + 1, h⟩) := le_max_left _ _
    have h2 : lam ⟨k.val + 1, h⟩ ≤ min (nu k) (kap k) :=
      le_min (hnu.2 k.val h) (hkap.2 k.val h)
    have h3 : 0 ≤ nu ⟨k.val + 1, h⟩ := hnu0 ⟨k.val + 1, h⟩
    linarith
  · exact le_refl 0

private lemma localBwdVal_localFwd {n : ℕ} (hn : 0 < n) (mu nu kap : Fin n → ℝ) (a : ℝ) :
    localBwdVal hn (localFwd mu nu kap a) nu kap = a := by
  simp [localBwdVal, localFwd]

private lemma localBwdVec_localFwd {n : ℕ} (hn : 0 < n) {mu nu kap : Fin n → ℝ} (a : ℝ)
    (hmu_last : mu ⟨n - 1, by omega⟩ = 0) :
    localBwdVec (localFwd mu nu kap a) nu kap = mu := by
  ext ⟨k, hk⟩
  simp only [localBwdVec]
  split_ifs with h
  · simp only [localFwd]
    ring
  · have hkeq : k = n - 1 := by omega
    subst hkeq
    exact hmu_last.symm

private lemma localFwd_localBwd {n : ℕ} (hn : 0 < n) (lam nu kap : Fin n → ℝ) :
    localFwd (localBwdVec lam nu kap) nu kap (localBwdVal hn lam nu kap) = lam := by
  ext ⟨k, hk⟩
  cases k with
  | zero =>
    simp only [localFwd, localBwdVal]
    ring
  | succ m =>
    simp only [localFwd, localBwdVec]
    rw [dif_pos hk]
    ring

private lemma localFwd_nat {n : ℕ} {mu nu kap : Fin n → ℝ} {a : ℝ}
    (hnu : Interlaces nu mu) (hkap : Interlaces kap mu)
    (ha : ∃ m : ℕ, a = m)
    (hmuN : ∀ k, ∃ m : ℕ, mu k = m)
    (hnuN : ∀ k, ∃ m : ℕ, nu k = m)
    (hkapN : ∀ k, ∃ m : ℕ, kap k = m) :
    ∀ k, ∃ m : ℕ, localFwd mu nu kap a k = m := by
  intro ⟨k, hk⟩
  cases k with
  | zero =>
    obtain ⟨m1, hm1⟩ := hnuN ⟨0, hk⟩
    obtain ⟨m2, hm2⟩ := hkapN ⟨0, hk⟩
    obtain ⟨ma, hma⟩ := ha
    refine ⟨max m1 m2 + ma, ?_⟩
    simp only [localFwd, hm1, hm2, hma, Nat.cast_add, Nat.cast_max]
  | succ r =>
    obtain ⟨m1, hm1⟩ := hnuN ⟨r + 1, hk⟩
    obtain ⟨m2, hm2⟩ := hkapN ⟨r + 1, hk⟩
    obtain ⟨p1, hp1⟩ := hnuN ⟨r, by omega⟩
    obtain ⟨p2, hp2⟩ := hkapN ⟨r, by omega⟩
    obtain ⟨q, hq⟩ := hmuN ⟨r, by omega⟩
    have hle : q ≤ min p1 p2 := by
      have h1 : (q : ℝ) ≤ p1 := by rw [← hq, ← hp1]; exact hnu.1 ⟨r, by omega⟩
      have h2 : (q : ℝ) ≤ p2 := by rw [← hq, ← hp2]; exact hkap.1 ⟨r, by omega⟩
      exact le_min (Nat.cast_le.mp h1) (Nat.cast_le.mp h2)
    refine ⟨max m1 m2 + (min p1 p2 - q), ?_⟩
    simp only [localFwd, hm1, hm2, hp1, hp2, hq]
    rw [Nat.cast_add, Nat.cast_max, Nat.cast_sub hle, Nat.cast_min]
    ring

private lemma localFwd_sum {n : ℕ} (hn : 0 < n) {mu nu kap : Fin n → ℝ} (a : ℝ)
    (hmu_last : mu ⟨n - 1, by omega⟩ = 0)
    (hnu_last : nu ⟨n - 1, by omega⟩ = 0)
    (hkap_last : kap ⟨n - 1, by omega⟩ = 0) :
    (∑ k : Fin n, localFwd mu nu kap a k) + (∑ k : Fin n, mu k) =
      (∑ k : Fin n, nu k) + (∑ k : Fin n, kap k) + a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmu_last' : mu (Fin.last m) = 0 := hmu_last
  have hnu_last' : nu (Fin.last m) = 0 := hnu_last
  have hkap_last' : kap (Fin.last m) = 0 := hkap_last
  rw [Fin.sum_univ_succ (f := localFwd mu nu kap a)]
  have h0 : localFwd mu nu kap a 0 = max (nu 0) (kap 0) + a := rfl
  have hsucc : ∀ i : Fin m, localFwd mu nu kap a i.succ =
      max (nu i.succ) (kap i.succ) + min (nu i.castSucc) (kap i.castSucc) - mu i.castSucc := by
    intro i; rfl
  simp_rw [h0, hsucc]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hmax : max (nu 0) (kap 0) + ∑ i : Fin m, max (nu i.succ) (kap i.succ) =
      ∑ i : Fin (m + 1), max (nu i) (kap i) := by
    rw [Fin.sum_univ_succ]
  have hmax_cast : ∑ i : Fin (m + 1), max (nu i) (kap i) =
      ∑ i : Fin m, max (nu i.castSucc) (kap i.castSucc) := by
    rw [Fin.sum_univ_castSucc, hnu_last', hkap_last', max_self, add_zero]
  have hmu_cast : ∑ i : Fin (m + 1), mu i = ∑ i : Fin m, mu i.castSucc := by
    rw [Fin.sum_univ_castSucc, hmu_last', add_zero]
  have hnu_cast : ∑ i : Fin (m + 1), nu i = ∑ i : Fin m, nu i.castSucc := by
    rw [Fin.sum_univ_castSucc, hnu_last', add_zero]
  have hkap_cast : ∑ i : Fin (m + 1), kap i = ∑ i : Fin m, kap i.castSucc := by
    rw [Fin.sum_univ_castSucc, hkap_last', add_zero]
  have hmaxmin : (∑ i : Fin m, max (nu i.castSucc) (kap i.castSucc)) +
      (∑ i : Fin m, min (nu i.castSucc) (kap i.castSucc)) =
      (∑ i : Fin m, nu i.castSucc) + (∑ i : Fin m, kap i.castSucc) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact max_add_min (nu i.castSucc) (kap i.castSucc)
  linarith

/-! ### Forward Fomin growth diagram -/

private noncomputable def fwdGrid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → ℕ → Fin n → ℝ
  | 0, _ => fun _ => 0
  | _, 0 => fun _ => 0
  | i + 1, j + 1 =>
      if h : i < n ∧ j < n then
        localFwd (fwdGrid A i j) (fwdGrid A (i + 1) j) (fwdGrid A i (j + 1)) (A ⟨i, h.1⟩ ⟨j, h.2⟩)
      else
        fun _ => 0

private lemma fwdGrid_zero_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    fwdGrid A 0 j = fun _ => 0 := by
  simp [fwdGrid]

private lemma fwdGrid_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    fwdGrid A i 0 = fun _ => 0 := by
  cases i <;> simp [fwdGrid]

private lemma fwdGrid_succ_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    fwdGrid A (i + 1) (j + 1) =
      localFwd (fwdGrid A i j) (fwdGrid A (i + 1) j) (fwdGrid A i (j + 1)) (A ⟨i, hi⟩ ⟨j, hj⟩) := by
  simp [fwdGrid, hi, hj]

private lemma fwdGrid_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ i j, fwdGrid A.transpose i j = fwdGrid A j i := by
  intro i
  induction i with
  | zero =>
    intro j
    rw [fwdGrid_zero_left, fwdGrid_zero_right]
  | succ i ih_i =>
    intro j
    induction j with
    | zero =>
      rw [fwdGrid_zero_right, fwdGrid_zero_left]
    | succ j ih_j =>
      by_cases h : i < n ∧ j < n
      · rw [fwdGrid_succ_succ A.transpose h.1 h.2, fwdGrid_succ_succ A h.2 h.1]
        rw [ih_i j, ih_j, ih_i (j + 1), localFwd_comm]
        rfl
      · have h' : ¬ (j < n ∧ i < n) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
        simp [fwdGrid, h, h']

private lemma interlaces_zero {n : ℕ} : Interlaces (fun _ : Fin n => (0 : ℝ)) (fun _ => 0) :=
  ⟨fun _ => le_refl 0, fun _ _ => le_refl 0⟩

private lemma fwdGrid_invariants {n : ℕ} (A : NonnegMatrix n) :
    ∀ s i j, i + j = s → i ≤ n → j ≤ n →
      (∀ k, 0 ≤ fwdGrid A.1 i j k) ∧
      (∀ hi : 0 < i, Interlaces (fwdGrid A.1 i j) (fwdGrid A.1 (i - 1) j)) ∧
      (∀ hj : 0 < j, Interlaces (fwdGrid A.1 i j) (fwdGrid A.1 i (j - 1))) := by
  intro s
  induction s with
  | zero =>
    intro i j hs _ _
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    refine ⟨fun _ => by simp [fwdGrid_zero_left], fun h => by omega, fun h => by omega⟩
  | succ s ih =>
    intro i j hs hi hj
    cases i with
    | zero =>
      refine ⟨fun _ => by simp [fwdGrid_zero_left], fun h => by omega, fun _ => ?_⟩
      rw [fwdGrid_zero_left, fwdGrid_zero_left]
      exact interlaces_zero
    | succ i' =>
      cases j with
      | zero =>
        refine ⟨fun _ => by simp [fwdGrid_zero_right], fun _ => ?_, fun h => by omega⟩
        rw [fwdGrid_zero_right, fwdGrid_zero_right]
        exact interlaces_zero
      | succ j' =>
        have hi' : i' < n := by omega
        have hj' : j' < n := by omega
        have hnu_all := ih (i' + 1) j' (by omega) (by omega) (by omega)
        have hkap_all := ih i' (j' + 1) (by omega) (by omega) (by omega)
        have hnu : Interlaces (fwdGrid A.1 (i' + 1) j') (fwdGrid A.1 i' j') := hnu_all.2.1 (by omega)
        have hkap : Interlaces (fwdGrid A.1 i' (j' + 1)) (fwdGrid A.1 i' j') := hkap_all.2.2 (by omega)
        have ha : 0 ≤ A.1 ⟨i', hi'⟩ ⟨j', hj'⟩ := A.2 _ _
        rw [fwdGrid_succ_succ A.1 hi' hj']
        refine ⟨localFwd_nonneg hnu hkap ha hnu_all.1, fun _ => ?_, fun _ => ?_⟩
        · simpa using localFwd_interlaces_right hnu hkap ha
        · simpa using localFwd_interlaces_left hnu hkap ha

private lemma fwdGrid_nonneg {n : ℕ} (A : NonnegMatrix n) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) (k : Fin n) : 0 ≤ fwdGrid A.1 i j k :=
  (fwdGrid_invariants A (i + j) i j rfl hi hj).1 k

private lemma fwdGrid_interlace_i {n : ℕ} (A : NonnegMatrix n) {i j : ℕ}
    (hi : i < n) (hj : j ≤ n) :
    Interlaces (fwdGrid A.1 (i + 1) j) (fwdGrid A.1 i j) := by
  simpa using (fwdGrid_invariants A (i + 1 + j) (i + 1) j rfl (by omega) hj).2.1 (by omega)

private lemma fwdGrid_interlace_j {n : ℕ} (A : NonnegMatrix n) {i j : ℕ}
    (hi : i ≤ n) (hj : j < n) :
    Interlaces (fwdGrid A.1 i (j + 1)) (fwdGrid A.1 i j) := by
  simpa using (fwdGrid_invariants A (i + (j + 1)) i (j + 1) rfl hi (by omega)).2.2 (by omega)

private lemma fwdGrid_zero_of_le_i {n : ℕ} (A : NonnegMatrix n) :
    ∀ i, i ≤ n → ∀ j, j ≤ n → ∀ k : Fin n, i ≤ k.val → fwdGrid A.1 i j k = 0 := by
  intro i
  induction i with
  | zero =>
    intro _ _ _ _ _
    simp [fwdGrid_zero_left]
  | succ i ih =>
    intro hi j hj ⟨k, hk⟩ hik
    simp only at hik
    cases k with
    | zero => omega
    | succ m =>
      have hle : fwdGrid A.1 (i + 1) j ⟨m + 1, hk⟩ ≤ fwdGrid A.1 i j ⟨m, by omega⟩ :=
        (fwdGrid_interlace_i A (by omega) hj).2 m hk
      have h0 : fwdGrid A.1 i j ⟨m, by omega⟩ = 0 := ih (by omega) j hj ⟨m, by omega⟩ (by dsimp; omega)
      have hnn : 0 ≤ fwdGrid A.1 (i + 1) j ⟨m + 1, hk⟩ := fwdGrid_nonneg A hi hj ⟨m + 1, hk⟩
      linarith

private lemma fwdGrid_zero_of_le_j {n : ℕ} (A : NonnegMatrix n)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (k : Fin n) (hjk : j ≤ k.val) :
    fwdGrid A.1 i j k = 0 := by
  let AT : NonnegMatrix n := ⟨A.1.transpose, fun x y => A.2 y x⟩
  have := fwdGrid_zero_of_le_i AT j hj i hi k hjk
  rw [fwdGrid_transpose] at this
  exact this

private noncomputable def fwdMap {n : ℕ} (A : NonnegMatrix n) : RealTableauxPair n where
  P :=
    { val := fun r => fwdGrid A.1 n r.val
      zero_row := fun k => by simp [fwdGrid_zero_right]
      nonneg := fun r k => fwdGrid_nonneg A le_rfl (by omega) k
      interlace := fun r => fwdGrid_interlace_j A le_rfl r.isLt }
  Q :=
    { val := fun r => fwdGrid A.1 r.val n
      zero_row := fun k => by simp [fwdGrid_zero_left]
      nonneg := fun r k => fwdGrid_nonneg A (by omega) le_rfl k
      interlace := fun r => fwdGrid_interlace_i A r.isLt le_rfl }
  same_shape := rfl

/-! ### Backward Fomin growth diagram (inverse map) -/

private lemma realGT_zero_of_le {n : ℕ} (T : RealGT n) :
    ∀ r : ℕ, (hr : r ≤ n) → ∀ k : Fin n, r ≤ k.val → T.val ⟨r, by omega⟩ k = 0 := by
  intro r
  induction r with
  | zero =>
    intro _ k _
    exact T.zero_row k
  | succ r ih =>
    intro hr ⟨k, hk⟩ hrk
    simp only at hrk
    cases k with
    | zero => omega
    | succ m =>
      have hle : T.val ⟨r + 1, by omega⟩ ⟨m + 1, hk⟩ ≤ T.val ⟨r, by omega⟩ ⟨m, by omega⟩ :=
        (T.interlace ⟨r, by omega⟩).2 m hk
      have h0 : T.val ⟨r, by omega⟩ ⟨m, by omega⟩ = 0 := ih (by omega) ⟨m, by omega⟩ (by dsimp; omega)
      have hnn : 0 ≤ T.val ⟨r + 1, by omega⟩ ⟨m + 1, hk⟩ := T.nonneg ⟨r + 1, by omega⟩ ⟨m + 1, hk⟩
      linarith

private noncomputable def bwdGridRev {n : ℕ} (pq : RealTableauxPair n) : ℕ → ℕ → Fin n → ℝ
  | 0, dj => if h : dj ≤ n then pq.P.val ⟨n - dj, by omega⟩ else fun _ => 0
  | di + 1, 0 => if h : di + 1 ≤ n then pq.Q.val ⟨n - (di + 1), by omega⟩ else fun _ => 0
  | di + 1, dj + 1 =>
      if di + 1 ≤ n ∧ dj + 1 ≤ n then
        localBwdVec (bwdGridRev pq di dj) (bwdGridRev pq di (dj + 1)) (bwdGridRev pq (di + 1) dj)
      else
        fun _ => 0

private lemma bwdGridRev_zero_left {n : ℕ} (pq : RealTableauxPair n) {dj : ℕ} (hdj : dj ≤ n) :
    bwdGridRev pq 0 dj = pq.P.val ⟨n - dj, by omega⟩ := by
  simp [bwdGridRev, hdj]

private lemma bwdGridRev_zero_right {n : ℕ} (pq : RealTableauxPair n) {di : ℕ} (hdi : di ≤ n) :
    bwdGridRev pq di 0 = pq.Q.val ⟨n - di, by omega⟩ := by
  cases di with
  | zero =>
    simp only [bwdGridRev, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
    exact pq.same_shape
  | succ di' =>
    simp [bwdGridRev, hdi]

private lemma bwdGridRev_succ_succ {n : ℕ} (pq : RealTableauxPair n)
    {di dj : ℕ} (hdi : di + 1 ≤ n) (hdj : dj + 1 ≤ n) :
    bwdGridRev pq (di + 1) (dj + 1) =
      localBwdVec (bwdGridRev pq di dj) (bwdGridRev pq di (dj + 1)) (bwdGridRev pq (di + 1) dj) := by
  simp [bwdGridRev, hdi, hdj]

private lemma bwdGridRev_invariants {n : ℕ} (pq : RealTableauxPair n) :
    ∀ s di dj, di + dj = s → di ≤ n → dj ≤ n →
      (∀ k, 0 ≤ bwdGridRev pq di dj k) ∧
      (∀ hdi : 0 < di, Interlaces (bwdGridRev pq (di - 1) dj) (bwdGridRev pq di dj)) ∧
      (∀ hdj : 0 < dj, Interlaces (bwdGridRev pq di (dj - 1)) (bwdGridRev pq di dj)) := by
  intro s
  induction s with
  | zero =>
    intro di dj hs _ _
    have hdi : di = 0 := by omega
    have hdj : dj = 0 := by omega
    subst hdi; subst hdj
    rw [bwdGridRev_zero_left pq (Nat.zero_le n)]
    exact ⟨fun k => pq.P.nonneg _ k, fun h => by omega, fun h => by omega⟩
  | succ s ih =>
    intro di dj hs hdi hdj
    cases di with
    | zero =>
      cases dj with
      | zero => omega
      | succ dj' =>
        rw [bwdGridRev_zero_left pq hdj]
        refine ⟨fun k => pq.P.nonneg _ k, fun h => by omega, fun _ => ?_⟩
        simp only [Nat.add_sub_cancel]
        rw [bwdGridRev_zero_left pq (by omega)]
        have hstep := pq.P.interlace ⟨n - (dj' + 1), by omega⟩
        have hsucc : (⟨n - (dj' + 1), by omega⟩ : Fin n).succ = ⟨n - dj', by omega⟩ := by
          ext; simp; omega
        have hcast : (⟨n - (dj' + 1), by omega⟩ : Fin n).castSucc = ⟨n - (dj' + 1), by omega⟩ := rfl
        rw [hsucc, hcast] at hstep
        exact hstep
    | succ di' =>
      cases dj with
      | zero =>
        rw [bwdGridRev_zero_right pq hdi]
        refine ⟨fun k => pq.Q.nonneg _ k, fun _ => ?_, fun h => by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [bwdGridRev_zero_right pq (by omega)]
        have hstep := pq.Q.interlace ⟨n - (di' + 1), by omega⟩
        have hsucc : (⟨n - (di' + 1), by omega⟩ : Fin n).succ = ⟨n - di', by omega⟩ := by
          ext; simp; omega
        have hcast : (⟨n - (di' + 1), by omega⟩ : Fin n).castSucc = ⟨n - (di' + 1), by omega⟩ := rfl
        rw [hsucc, hcast] at hstep
        exact hstep
      | succ dj' =>
        have hnu_all := ih di' (dj' + 1) (by omega) (by omega) hdj
        have hkap_all := ih (di' + 1) dj' (by omega) hdi (by omega)
        have hnu : Interlaces (bwdGridRev pq di' dj') (bwdGridRev pq di' (dj' + 1)) := by
          simpa using hnu_all.2.2 (by omega)
        have hkap : Interlaces (bwdGridRev pq di' dj') (bwdGridRev pq (di' + 1) dj') := by
          simpa using hkap_all.2.1 (by omega)
        rw [bwdGridRev_succ_succ pq hdi hdj]
        refine ⟨localBwdVec_nonneg hnu hkap hnu_all.1, fun _ => ?_, fun _ => ?_⟩
        · simpa using localBwdVec_interlaces_left hnu hkap hnu_all.1
        · simpa using localBwdVec_interlaces_right hnu hkap hkap_all.1

private lemma bwdGridRev_nonneg {n : ℕ} (pq : RealTableauxPair n) {di dj : ℕ}
    (hdi : di ≤ n) (hdj : dj ≤ n) (k : Fin n) : 0 ≤ bwdGridRev pq di dj k :=
  (bwdGridRev_invariants pq (di + dj) di dj rfl hdi hdj).1 k

private lemma bwdGridRev_interlace_di {n : ℕ} (pq : RealTableauxPair n) {di dj : ℕ}
    (hdi : di + 1 ≤ n) (hdj : dj ≤ n) :
    Interlaces (bwdGridRev pq di dj) (bwdGridRev pq (di + 1) dj) := by
  simpa using (bwdGridRev_invariants pq (di + 1 + dj) (di + 1) dj rfl hdi hdj).2.1 (by omega)

private lemma bwdGridRev_interlace_dj {n : ℕ} (pq : RealTableauxPair n) {di dj : ℕ}
    (hdi : di ≤ n) (hdj : dj + 1 ≤ n) :
    Interlaces (bwdGridRev pq di dj) (bwdGridRev pq di (dj + 1)) := by
  simpa using (bwdGridRev_invariants pq (di + (dj + 1)) di (dj + 1) rfl hdi hdj).2.2 (by omega)

private lemma bwdGridRev_zero_of_di {n : ℕ} (pq : RealTableauxPair n) :
    ∀ dj, dj ≤ n → ∀ di, di ≤ n → ∀ k : Fin n, n - di ≤ k.val → bwdGridRev pq di dj k = 0 := by
  intro dj
  induction dj with
  | zero =>
    intro _ di hdi k hk
    rw [bwdGridRev_zero_right pq hdi]
    exact realGT_zero_of_le pq.Q (n - di) (by omega) k hk
  | succ dj ih =>
    intro hdj di hdi k hk
    have hle : bwdGridRev pq di (dj + 1) k ≤ bwdGridRev pq di dj k :=
      (bwdGridRev_interlace_dj pq hdi hdj).1 k
    have h0 : bwdGridRev pq di dj k = 0 := ih (by omega) di hdi k hk
    have hnn : 0 ≤ bwdGridRev pq di (dj + 1) k := bwdGridRev_nonneg pq hdi hdj k
    linarith

private lemma bwdGridRev_zero_of_dj {n : ℕ} (pq : RealTableauxPair n) :
    ∀ di, di ≤ n → ∀ dj, dj ≤ n → ∀ k : Fin n, n - dj ≤ k.val → bwdGridRev pq di dj k = 0 := by
  intro di
  induction di with
  | zero =>
    intro _ dj hdj k hk
    rw [bwdGridRev_zero_left pq hdj]
    exact realGT_zero_of_le pq.P (n - dj) (by omega) k hk
  | succ di ih =>
    intro hdi dj hdj k hk
    have hle : bwdGridRev pq (di + 1) dj k ≤ bwdGridRev pq di dj k :=
      (bwdGridRev_interlace_di pq hdi hdj).1 k
    have h0 : bwdGridRev pq di dj k = 0 := ih (by omega) dj hdj k hk
    have hnn : 0 ≤ bwdGridRev pq (di + 1) dj k := bwdGridRev_nonneg pq hdi hdj k
    linarith

private noncomputable def bwdMap {n : ℕ} (hn : 0 < n) (pq : RealTableauxPair n) : NonnegMatrix n :=
  ⟨fun i j =>
      localBwdVal hn
        (bwdGridRev pq (n - 1 - i.val) (n - 1 - j.val))
        (bwdGridRev pq (n - 1 - i.val) (n - j.val))
        (bwdGridRev pq (n - i.val) (n - 1 - j.val)),
   fun i j => by
     have h1 : Interlaces
         (bwdGridRev pq (n - 1 - i.val) (n - 1 - j.val))
         (bwdGridRev pq (n - 1 - i.val) (n - j.val)) := by
       have heq : n - j.val = (n - 1 - j.val) + 1 := by omega
       rw [heq]
       exact bwdGridRev_interlace_dj pq (by omega) (by omega)
     have h2 : Interlaces
         (bwdGridRev pq (n - 1 - i.val) (n - 1 - j.val))
         (bwdGridRev pq (n - i.val) (n - 1 - j.val)) := by
       have heq : n - i.val = (n - 1 - i.val) + 1 := by omega
       rw [heq]
       exact bwdGridRev_interlace_di pq (by omega) (by omega)
     exact localBwdVal_nonneg hn h1 h2⟩

/-! ### Bijection proofs: `bwdMap (fwdMap A) = A` and `fwdMap (bwdMap pq) = pq` -/

private lemma bwdGridRev_fwdMap {n : ℕ} (hn : 0 < n) (A : NonnegMatrix n) :
    ∀ s di dj, di + dj = s → di ≤ n → dj ≤ n →
      bwdGridRev (fwdMap A) di dj = fwdGrid A.1 (n - di) (n - dj) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro di dj hs hdi hdj
    cases di with
    | zero =>
      rw [bwdGridRev_zero_left _ hdj]
      rfl
    | succ di' =>
      cases dj with
      | zero =>
        rw [bwdGridRev_zero_right _ hdi]
        rfl
      | succ dj' =>
        rw [bwdGridRev_succ_succ _ hdi hdj]
        have h00 := ih (di' + dj') (by omega) di' dj' rfl (by omega) (by omega)
        have h01 := ih (di' + (dj' + 1)) (by omega) di' (dj' + 1) rfl (by omega) hdj
        have h10 := ih ((di' + 1) + dj') (by omega) (di' + 1) dj' rfl hdi (by omega)
        rw [h00, h01, h10]
        have hi : n - di' = (n - (di' + 1)) + 1 := by omega
        have hj : n - dj' = (n - (dj' + 1)) + 1 := by omega
        rw [hi, hj, fwdGrid_succ_succ A.1 (by omega) (by omega)]
        have hlast : fwdGrid A.1 (n - (di' + 1)) (n - (dj' + 1)) ⟨n - 1, by omega⟩ = 0 :=
          fwdGrid_zero_of_le_i A (n - (di' + 1)) (by omega) (n - (dj' + 1)) (by omega)
            ⟨n - 1, by omega⟩ (by dsimp; omega)
        exact localBwdVec_localFwd hn _ hlast

private lemma bwdMap_fwdMap {n : ℕ} (hn : 0 < n) (A : NonnegMatrix n) :
    bwdMap hn (fwdMap A) = A := by
  apply Subtype.ext
  ext i j
  change localBwdVal hn
      (bwdGridRev (fwdMap A) (n - 1 - i.val) (n - 1 - j.val))
      (bwdGridRev (fwdMap A) (n - 1 - i.val) (n - j.val))
      (bwdGridRev (fwdMap A) (n - i.val) (n - 1 - j.val)) = A.1 i j
  rw [bwdGridRev_fwdMap hn A _ _ _ rfl (by omega) (by omega),
      bwdGridRev_fwdMap hn A _ _ _ rfl (by omega) (by omega),
      bwdGridRev_fwdMap hn A _ _ _ rfl (by omega) (by omega)]
  have hi1 : n - (n - 1 - i.val) = i.val + 1 := by omega
  have hj1 : n - (n - 1 - j.val) = j.val + 1 := by omega
  have hi0 : n - (n - i.val) = i.val := by omega
  have hj0 : n - (n - j.val) = j.val := by omega
  rw [hi1, hj1, hi0, hj0, fwdGrid_succ_succ A.1 i.isLt j.isLt]
  exact localBwdVal_localFwd hn _ _ _ _

private lemma fwdGrid_bwdMap {n : ℕ} (hn : 0 < n) (pq : RealTableauxPair n) :
    ∀ s i j, i + j = s → i ≤ n → j ≤ n →
      fwdGrid (bwdMap hn pq).1 i j = bwdGridRev pq (n - i) (n - j) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro i j hs hi hj
    cases i with
    | zero =>
      ext k
      rw [fwdGrid_zero_left]
      symm
      exact bwdGridRev_zero_of_di pq (n - j) (by omega) n le_rfl k (by omega)
    | succ i' =>
      cases j with
      | zero =>
        ext k
        rw [fwdGrid_zero_right]
        symm
        exact bwdGridRev_zero_of_dj pq (n - (i' + 1)) (by omega) n le_rfl k (by omega)
      | succ j' =>
        rw [fwdGrid_succ_succ (bwdMap hn pq).1 (by omega) (by omega)]
        rw [ih (i' + j') (by omega) i' j' rfl (by omega) (by omega),
            ih ((i' + 1) + j') (by omega) (i' + 1) j' rfl hi (by omega),
            ih (i' + (j' + 1)) (by omega) i' (j' + 1) rfl (by omega) hj]
        have hdi : n - i' = (n - (i' + 1)) + 1 := by omega
        have hdj : n - j' = (n - (j' + 1)) + 1 := by omega
        have ha : (bwdMap hn pq).1 ⟨i', by omega⟩ ⟨j', by omega⟩ =
            localBwdVal hn
              (bwdGridRev pq (n - (i' + 1)) (n - (j' + 1)))
              (bwdGridRev pq (n - (i' + 1)) (n - j'))
              (bwdGridRev pq (n - i') (n - (j' + 1))) := by
          change localBwdVal hn
              (bwdGridRev pq (n - 1 - i') (n - 1 - j'))
              (bwdGridRev pq (n - 1 - i') (n - j'))
              (bwdGridRev pq (n - i') (n - 1 - j')) = _
          have e1 : n - 1 - i' = n - (i' + 1) := by omega
          have e2 : n - 1 - j' = n - (j' + 1) := by omega
          rw [e1, e2]
        rw [ha, hdi, hdj, bwdGridRev_succ_succ pq (by omega) (by omega)]
        exact localFwd_localBwd hn _ _ _

private lemma fwdMap_bwdMap {n : ℕ} (hn : 0 < n) (pq : RealTableauxPair n) :
    fwdMap (bwdMap hn pq) = pq := by
  apply realTableauxPair_ext
  · apply realGT_ext
    ext r k
    change fwdGrid (bwdMap hn pq).1 n r.val k = pq.P.val r k
    rw [fwdGrid_bwdMap hn pq (n + r.val) n r.val rfl le_rfl (by omega)]
    rw [Nat.sub_self, bwdGridRev_zero_left pq (by omega)]
    congr 1
    ext; simp; omega
  · apply realGT_ext
    ext r k
    change fwdGrid (bwdMap hn pq).1 r.val n k = pq.Q.val r k
    rw [fwdGrid_bwdMap hn pq (r.val + n) r.val n rfl (by omega) le_rfl]
    rw [Nat.sub_self, bwdGridRev_zero_right pq (by omega)]
    congr 1
    ext; simp; omega

private noncomputable def rskEquiv {n : ℕ} (hn : 0 < n) : NonnegMatrix n ≃ RealTableauxPair n where
  toFun := fwdMap
  invFun := bwdMap hn
  left_inv := bwdMap_fwdMap hn
  right_inv := fwdMap_bwdMap hn

/-! ### Property 1: Maximal up-right path weight -/

private lemma pathWeight_le_topRow {n : ℕ} (hn : 0 < n) (A : NonnegMatrix n)
    (p : UpRightPath n hn) :
    pathWeight A.1 p ≤ (fwdMap A).P.val (Fin.last n) ⟨0, hn⟩ := by
  have hmain : ∀ (t : ℕ) (ht : t < 2 * n - 1),
      (∑ s : Fin (t + 1), A.1 (p.pos ⟨s.val, by omega⟩).1 (p.pos ⟨s.val, by omega⟩).2) ≤
        fwdGrid A.1 ((p.pos ⟨t, ht⟩).1.val + 1) ((p.pos ⟨t, ht⟩).2.val + 1) ⟨0, hn⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [Fin.sum_univ_one]
      have h0 : p.pos ⟨0, by omega⟩ = (⟨0, hn⟩, ⟨0, hn⟩) := p.start_eq
      simp only [Fin.val_zero, h0]
      rw [fwdGrid_succ_succ A.1 hn hn]
      simp [localFwd, fwdGrid_zero_left, fwdGrid_zero_right]
    | succ t ih =>
      intro ht
      rw [Fin.sum_univ_castSucc]
      have hih := ih (by omega)
      have hstep := p.step t ht
      set cur := p.pos ⟨t, by omega⟩
      set nxt := p.pos ⟨t + 1, ht⟩
      have hnxt_eq : fwdGrid A.1 (nxt.1.val + 1) (nxt.2.val + 1) ⟨0, hn⟩ =
          max (fwdGrid A.1 (nxt.1.val + 1) nxt.2.val ⟨0, hn⟩)
              (fwdGrid A.1 nxt.1.val (nxt.2.val + 1) ⟨0, hn⟩) + A.1 nxt.1 nxt.2 := by
        rw [fwdGrid_succ_succ A.1 nxt.1.isLt nxt.2.isLt]
        rfl
      rw [hnxt_eq]
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hle : fwdGrid A.1 (cur.1.val + 1) (cur.2.val + 1) ⟨0, hn⟩ ≤
            max (fwdGrid A.1 (nxt.1.val + 1) nxt.2.val ⟨0, hn⟩)
                (fwdGrid A.1 nxt.1.val (nxt.2.val + 1) ⟨0, hn⟩) := by
          rw [h1, h2]
          exact le_max_right _ _
        change (∑ x : Fin (t + 1), A.1 (p.pos ⟨x.val, by omega⟩).1 (p.pos ⟨x.val, by omega⟩).2) +
            A.1 nxt.1 nxt.2 ≤ _
        linarith
      · have hle : fwdGrid A.1 (cur.1.val + 1) (cur.2.val + 1) ⟨0, hn⟩ ≤
            max (fwdGrid A.1 (nxt.1.val + 1) nxt.2.val ⟨0, hn⟩)
                (fwdGrid A.1 nxt.1.val (nxt.2.val + 1) ⟨0, hn⟩) := by
          rw [h1, h2]
          exact le_max_left _ _
        change (∑ x : Fin (t + 1), A.1 (p.pos ⟨x.val, by omega⟩).1 (p.pos ⟨x.val, by omega⟩).2) +
            A.1 nxt.1 nxt.2 ≤ _
        linarith
  have hlast := hmain (2 * n - 2) (by omega)
  have hend : p.pos ⟨2 * n - 2, by omega⟩ = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := p.end_eq
  rw [hend] at hlast
  have hn1 : n - 1 + 1 = n := by omega
  have hlen : 2 * n - 2 + 1 = 2 * n - 1 := by omega
  change (∑ t : Fin (2 * n - 1), A.1 (p.pos t).1 (p.pos t).2) ≤ fwdGrid A.1 n n ⟨0, hn⟩
  have hsum_eq : (∑ t : Fin (2 * n - 1), A.1 (p.pos t).1 (p.pos t).2) =
      ∑ s : Fin (2 * n - 2 + 1), A.1 (p.pos ⟨s.val, by omega⟩).1 (p.pos ⟨s.val, by omega⟩).2 := by
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ ?_
    intro s
    rfl
  rw [hsum_eq]
  simpa [hn1] using hlast

private lemma exists_partial_path {n : ℕ} (hn : 0 < n) (A : NonnegMatrix n) :
    ∀ s i j, i + j = s → (hi : i < n) → (hj : j < n) →
      ∃ (pos : Fin (i + j + 1) → Fin n × Fin n),
        pos ⟨0, by omega⟩ = (⟨0, hn⟩, ⟨0, hn⟩) ∧
        pos ⟨i + j, by omega⟩ = (⟨i, hi⟩, ⟨j, hj⟩) ∧
        (∀ (t : ℕ) (ht : t + 1 < i + j + 1),
          ((pos ⟨t + 1, ht⟩).1.val = (pos ⟨t, by omega⟩).1.val + 1 ∧
            (pos ⟨t + 1, ht⟩).2 = (pos ⟨t, by omega⟩).2) ∨
          ((pos ⟨t + 1, ht⟩).1 = (pos ⟨t, by omega⟩).1 ∧
            (pos ⟨t + 1, ht⟩).2.val = (pos ⟨t, by omega⟩).2.val + 1)) ∧
        (∑ t : Fin (i + j + 1), A.1 (pos t).1 (pos t).2) = fwdGrid A.1 (i + 1) (j + 1) ⟨0, hn⟩ := by
  intro s
  induction s with
  | zero =>
    intro i j hs hi hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    refine ⟨fun _ => (⟨0, hn⟩, ⟨0, hn⟩), rfl, rfl, fun t ht => by omega, ?_⟩
    rw [Fin.sum_univ_one, fwdGrid_succ_succ A.1 hn hn]
    simp [localFwd, fwdGrid_zero_left, fwdGrid_zero_right]
  | succ s ih =>
    intro i j hs hi hj
    have hcell : fwdGrid A.1 (i + 1) (j + 1) ⟨0, hn⟩ =
        max (fwdGrid A.1 (i + 1) j ⟨0, hn⟩) (fwdGrid A.1 i (j + 1) ⟨0, hn⟩) +
        A.1 ⟨i, hi⟩ ⟨j, hj⟩ := by
      rw [fwdGrid_succ_succ A.1 hi hj]; rfl
    have extend_from : ∀ (i' j' : ℕ) (hi' : i' < n) (hj' : j' < n),
        i' + j' + 1 = i + j →
        ((i = i' + 1 ∧ j = j') ∨ (i = i' ∧ j = j' + 1)) →
        fwdGrid A.1 (i' + 1) (j' + 1) ⟨0, hn⟩ =
          max (fwdGrid A.1 (i + 1) j ⟨0, hn⟩) (fwdGrid A.1 i (j + 1) ⟨0, hn⟩) →
        ∃ (pos : Fin (i + j + 1) → Fin n × Fin n),
          pos ⟨0, by omega⟩ = (⟨0, hn⟩, ⟨0, hn⟩) ∧
          pos ⟨i + j, by omega⟩ = (⟨i, hi⟩, ⟨j, hj⟩) ∧
          (∀ (t : ℕ) (ht : t + 1 < i + j + 1),
            ((pos ⟨t + 1, ht⟩).1.val = (pos ⟨t, by omega⟩).1.val + 1 ∧
              (pos ⟨t + 1, ht⟩).2 = (pos ⟨t, by omega⟩).2) ∨
            ((pos ⟨t + 1, ht⟩).1 = (pos ⟨t, by omega⟩).1 ∧
              (pos ⟨t + 1, ht⟩).2.val = (pos ⟨t, by omega⟩).2.val + 1)) ∧
          (∑ t : Fin (i + j + 1), A.1 (pos t).1 (pos t).2) =
            fwdGrid A.1 (i + 1) (j + 1) ⟨0, hn⟩ := by
      intro i' j' hi' hj' hsum hdir hmax
      obtain ⟨pos', hstart', hend', hstep', hwt'⟩ := ih i' j' (by omega) hi' hj'
      let pos : Fin (i + j + 1) → Fin n × Fin n := fun t =>
        if ht : t.val < i + j then pos' ⟨t.val, by omega⟩ else (⟨i, hi⟩, ⟨j, hj⟩)
      refine ⟨pos, ?_, ?_, ?_, ?_⟩
      · simp only [pos, show 0 < i + j by omega, ↓reduceDIte]
        exact hstart'
      · simp [pos]
      · intro t ht
        by_cases ht2 : t + 1 < i + j
        · simp only [pos, ht2, show t < i + j by omega, ↓reduceDIte]
          exact hstep' t (by omega)
        · have ht_eq : t = i' + j' := by omega
          have hcur : pos ⟨t, by omega⟩ = (⟨i', hi'⟩, ⟨j', hj'⟩) := by
            simp only [pos, show t < i + j by omega, ↓reduceDIte]
            convert hend' using 2
            ext; exact ht_eq
          have hnxt : pos ⟨t + 1, ht⟩ = (⟨i, hi⟩, ⟨j, hj⟩) := by
            simp only [pos, ht2, ↓reduceDIte]
          rw [hcur, hnxt]
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
      · rw [Fin.sum_univ_castSucc]
        have hlast_term : pos (Fin.last (i + j)) = (⟨i, hi⟩, ⟨j, hj⟩) := by
          simp [pos]
        rw [hlast_term]
        have hinit : (∑ t : Fin (i + j), A.1 (pos t.castSucc).1 (pos t.castSucc).2) =
            ∑ t : Fin (i' + j' + 1), A.1 (pos' t).1 (pos' t).2 := by
          refine Fintype.sum_equiv (finCongr hsum.symm) _ _ ?_
          intro t
          simp only [pos, Fin.val_castSucc, t.isLt, ↓reduceDIte]
          rfl
        rw [hinit, hwt', hcell, hmax]
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        apply extend_from 0 j' hn (by omega) (by omega) (Or.inr ⟨rfl, rfl⟩)
        rw [fwdGrid_zero_left]
        exact (max_eq_left (fwdGrid_nonneg A (by omega) (by omega) ⟨0, hn⟩)).symm
    | succ i' =>
      cases j with
      | zero =>
        apply extend_from i' 0 (by omega) hn (by omega) (Or.inl ⟨rfl, rfl⟩)
        rw [fwdGrid_zero_right]
        exact (max_eq_right (fwdGrid_nonneg A (by omega) (by omega) ⟨0, hn⟩)).symm
      | succ j' =>
        by_cases hcmp : fwdGrid A.1 (i' + 1) (j' + 2) ⟨0, hn⟩ ≤ fwdGrid A.1 (i' + 2) (j' + 1) ⟨0, hn⟩
        · apply extend_from (i' + 1) j' hi (by omega) (by omega) (Or.inr ⟨rfl, rfl⟩)
          exact (max_eq_left hcmp).symm
        · apply extend_from i' (j' + 1) (by omega) hj (by omega) (Or.inl ⟨rfl, rfl⟩)
          exact (max_eq_right (le_of_not_ge hcmp)).symm

private lemma exists_path_eq_topRow {n : ℕ} (hn : 0 < n) (A : NonnegMatrix n) :
    ∃ p : UpRightPath n hn, pathWeight A.1 p = (fwdMap A).P.val (Fin.last n) ⟨0, hn⟩ := by
  obtain ⟨pos, hstart, hend, hstep, hwt⟩ :=
    exists_partial_path hn A (n - 1 + (n - 1)) (n - 1) (n - 1) rfl (by omega) (by omega)
  have hlen : n - 1 + (n - 1) + 1 = 2 * n - 1 := by omega
  let p : UpRightPath n hn :=
    { pos := fun t => pos ⟨t.val, by omega⟩
      start_eq := hstart
      end_eq := by convert hend using 2; ext; simp; omega
      step := fun t ht => hstep t (by omega) }
  refine ⟨p, ?_⟩
  change (∑ t : Fin (2 * n - 1), A.1 (p.pos t).1 (p.pos t).2) = fwdGrid A.1 n n ⟨0, hn⟩
  have hsum : (∑ t : Fin (2 * n - 1), A.1 (p.pos t).1 (p.pos t).2) =
      ∑ t : Fin (n - 1 + (n - 1) + 1), A.1 (pos t).1 (pos t).2 := by
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ ?_
    intro t; rfl
  rw [hsum, hwt]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]

/-! ### Property 2: Integrality -/

private lemma fwdGrid_nat {n : ℕ} (A : NonnegMatrix n)
    (hA : ∀ i j, ∃ m : ℕ, A.1 i j = m) :
    ∀ s i j, i + j = s → i ≤ n → j ≤ n → ∀ k, ∃ m : ℕ, fwdGrid A.1 i j k = m := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro i j hs hi hj k
    cases i with
    | zero => exact ⟨0, by simp [fwdGrid_zero_left]⟩
    | succ i' =>
      cases j with
      | zero => exact ⟨0, by simp [fwdGrid_zero_right]⟩
      | succ j' =>
        rw [fwdGrid_succ_succ A.1 (by omega) (by omega)]
        exact localFwd_nat
          (fwdGrid_interlace_i A (by omega) (by omega))
          (fwdGrid_interlace_j A (by omega) (by omega))
          (hA ⟨i', by omega⟩ ⟨j', by omega⟩)
          (ih (i' + j') (by omega) i' j' rfl (by omega) (by omega))
          (ih ((i' + 1) + j') (by omega) (i' + 1) j' rfl hi (by omega))
          (ih (i' + (j' + 1)) (by omega) i' (j' + 1) rfl (by omega) hj)
          k

/-! ### Property 3: Content (row and column sum) preservation -/

private lemma fwdGrid_col_sum {n : ℕ} (hn : 0 < n) (A : NonnegMatrix n) (j : Fin n) :
    ∀ m, (hm : m ≤ n) →
      (∑ k : Fin n, fwdGrid A.1 m (j.val + 1) k) - (∑ k : Fin n, fwdGrid A.1 m j.val k) =
        ∑ i : Fin m, A.1 ⟨i.val, by omega⟩ j := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [fwdGrid_zero_left]
  | succ m ih =>
    intro hm
    rw [Fin.sum_univ_castSucc]
    have hih := ih (by omega)
    rw [fwdGrid_succ_succ A.1 (by omega) j.isLt]
    have hmu : fwdGrid A.1 m j.val ⟨n - 1, by omega⟩ = 0 :=
      fwdGrid_zero_of_le_i A m (by omega) j.val (by omega) ⟨n - 1, by omega⟩ (by dsimp; omega)
    have hnu : fwdGrid A.1 (m + 1) j.val ⟨n - 1, by omega⟩ = 0 :=
      fwdGrid_zero_of_le_j A hm (by omega) ⟨n - 1, by omega⟩ (by dsimp; omega)
    have hkap : fwdGrid A.1 m (j.val + 1) ⟨n - 1, by omega⟩ = 0 :=
      fwdGrid_zero_of_le_i A m (by omega) (j.val + 1) (by omega) ⟨n - 1, by omega⟩ (by dsimp; omega)
    have hcell := localFwd_sum hn (A.1 ⟨m, by omega⟩ j) hmu hnu hkap
    simp only [Fin.eta, Fin.val_castSucc, Fin.val_last]
    linarith

private lemma fwdMap_content {n : ℕ} (hn : 0 < n) (A : NonnegMatrix n) :
    (∀ j : Fin n,
      (∑ k : Fin n, (fwdMap A).P.val j.succ k) - (∑ k : Fin n, (fwdMap A).P.val j.castSucc k) =
        ∑ i : Fin n, A.1 i j) ∧
    (∀ i : Fin n,
      (∑ k : Fin n, (fwdMap A).Q.val i.succ k) - (∑ k : Fin n, (fwdMap A).Q.val i.castSucc k) =
        ∑ j : Fin n, A.1 i j) := by
  refine ⟨fun j => ?_, fun i => ?_⟩
  · simpa [fwdMap] using fwdGrid_col_sum hn A j n le_rfl
  · let AT : NonnegMatrix n := ⟨A.1.transpose, fun x y => A.2 y x⟩
    have hcol := fwdGrid_col_sum hn AT i n le_rfl
    have h1 : ∀ k, fwdGrid AT.1 n (i.val + 1) k = fwdGrid A.1 (i.val + 1) n k := by
      intro k; rw [fwdGrid_transpose]
    have h2 : ∀ k, fwdGrid AT.1 n i.val k = fwdGrid A.1 i.val n k := by
      intro k; rw [fwdGrid_transpose]
    simpa [fwdMap, h1, h2, AT] using hcol

/-! ### Property 4: Transpose symmetry -/

private lemma fwdMap_transpose {n : ℕ} (A : NonnegMatrix n) :
    let AT : NonnegMatrix n := ⟨A.1.transpose, fun i j => A.2 j i⟩
    (fwdMap AT).P = (fwdMap A).Q ∧ (fwdMap AT).Q = (fwdMap A).P := by
  dsimp only
  refine ⟨realGT_ext ?_, realGT_ext ?_⟩
  · ext r k
    exact congrFun (fwdGrid_transpose A.1 n r.val) k
  · ext r k
    exact congrFun (fwdGrid_transpose A.1 r.val n) k

end OMA.P_mo_267836

theorem OMA.solution : type_of% @OMA.S_mo_267836.main := by
  intro n hn
  refine ⟨OMA.P_mo_267836.rskEquiv hn, ?_, ?_, ?_, ?_⟩
  · intro A
    exact ⟨OMA.P_mo_267836.pathWeight_le_topRow hn A,
      OMA.P_mo_267836.exists_path_eq_topRow hn A⟩
  · intro A hA
    refine ⟨fun r k => ?_, fun r k => ?_⟩
    · exact OMA.P_mo_267836.fwdGrid_nat A hA (n + r.val) n r.val rfl le_rfl (by omega) k
    · exact OMA.P_mo_267836.fwdGrid_nat A hA (r.val + n) r.val n rfl (by omega) le_rfl k
  · intro A
    exact OMA.P_mo_267836.fwdMap_content hn A
  · intro A
    exact OMA.P_mo_267836.fwdMap_transpose A

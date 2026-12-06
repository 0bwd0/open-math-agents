import OMAReductions.R_oeis_a242441_R1
import Mathlib

open OMA.R_oeis_a242441_R1

namespace OMA.P_oeis_a242441_R1_H1

/-- Mod-6 trial division for `n < 2809`. -/
def noDiv6 (n k fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    let d := 6 * k - 1
    if d * d > n then true
    else if n % d == 0 then false
    else if (d + 2) * (d + 2) ≤ n && n % (d + 2) == 0 then false
    else noDiv6 n (k + 1) fuel

/-- Sound primality checker for `n < 2809`. -/
def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 || n % 3 == 0 then false
  else noDiv6 n 1 8

private lemma noDiv6_sound (n : ℕ) : ∀ fuel k d : ℕ, 1 ≤ k →
    6 * k - 1 ≤ d → d * d ≤ n → d ∣ n → ¬ 2 ∣ d → ¬ 3 ∣ d →
    noDiv6 n k fuel = true → 6 * (k + fuel) - 1 ≤ d := by
  intro fuel
  induction fuel with
  | zero =>
      intro k d _ hkd _ _ _ _ _
      simpa using hkd
  | succ fuel ih =>
      intro k d hk1 hkd hd2 hdvd h2 h3 hres
      dsimp only [noDiv6] at hres
      split_ifs at hres with hgt hm0 hm2
      · have hlt : d < 6 * k - 1 := by nlinarith
        omega
      · have hne0 : n % (6 * k - 1) ≠ 0 := fun he => hm0 (by simp [he])
        have hne2 : ¬ ((6 * k - 1 + 2) * (6 * k - 1 + 2) ≤ n ∧ n % (6 * k - 1 + 2) = 0) :=
          fun ⟨ha, hb⟩ => hm2 (by simp [ha, hb])
        have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hne_lo : d ≠ 6 * k - 1 := fun he => hne0 (he ▸ hmod)
        have hne_hi : d ≠ 6 * k + 1 := by
          intro he
          apply hne2
          have hsq : (6 * k - 1 + 2) * (6 * k - 1 + 2) ≤ n := by
            rw [show 6 * k - 1 + 2 = 6 * k + 1 by omega, ← he]; exact hd2
          have hmd : n % (6 * k - 1 + 2) = 0 := by
            rw [show 6 * k - 1 + 2 = 6 * k + 1 by omega, ← he]; exact hmod
          exact ⟨hsq, hmd⟩
        have hstep : 6 * (k + 1) - 1 ≤ d := by
          rcases (by omega : d = 6 * k - 1 ∨ d = 6 * k ∨ d = 6 * k + 1 ∨
            d = 6 * k + 2 ∨ d = 6 * k + 3 ∨ d = 6 * k + 4 ∨ 6 * (k + 1) - 1 ≤ d) with
            h | h | h | h | h | h | h
          · exact absurd h hne_lo
          · exact absurd ⟨3 * k, by omega⟩ h2
          · exact absurd h hne_hi
          · exact absurd ⟨3 * k + 1, by omega⟩ h2
          · exact absurd ⟨2 * k + 1, by omega⟩ h3
          · exact absurd ⟨3 * k + 2, by omega⟩ h2
          · exact h
        have hrec := ih (k + 1) d (by omega) hstep hd2 hdvd h2 h3 hres
        omega

private lemma isPrimeSmall_sound {n : ℕ} (hn : n < 2809) (hp : isPrimeSmall n = true) :
    n.Prime := by
  dsimp only [isPrimeSmall] at hp
  split_ifs at hp with hlt2 hsm hdiv
  · simp only [Bool.or_eq_true, beq_iff_eq] at hsm
    rcases hsm with rfl | rfl <;> decide
  · have hn2 : 2 ≤ n := by omega
    by_contra hnp
    have hm_sq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hm_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm2 : ¬ 2 ∣ n.minFac := fun hd => hdiv (by
      have : 2 ∣ n := hd.trans hm_dvd
      simp [Nat.dvd_iff_mod_eq_zero.mp this])
    have hm3 : ¬ 3 ∣ n.minFac := fun hd => hdiv (by
      have : 3 ∣ n := hd.trans hm_dvd
      simp [Nat.dvd_iff_mod_eq_zero.mp this])
    have hm_ge2 := hm_pr.two_le
    have hm2mod : n.minFac % 2 ≠ 0 := fun h => hm2 (Nat.dvd_of_mod_eq_zero h)
    have hm3mod : n.minFac % 3 ≠ 0 := fun h => hm3 (Nat.dvd_of_mod_eq_zero h)
    have hm_ge5 : 5 ≤ n.minFac := by omega
    have hbig := noDiv6_sound n 8 1 n.minFac le_rfl (by omega) hm_sq hm_dvd hm2 hm3 hp
    nlinarith

def S_list : List ℕ :=
  [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 21, 24, 28, 30, 32, 39, 40,
   48, 50, 56, 60, 63, 70, 72, 80, 88, 102, 110, 112, 120, 126, 156, 168,
   204, 213, 220, 232, 240, 252, 272, 273, 280, 312, 372, 378, 408, 520,
   527, 546, 760, 765, 780, 813, 840, 968, 1320, 1715, 1848]

def memList (n : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => n == x || memList n xs

private lemma memList_iff (n : ℕ) : ∀ l : List ℕ, memList n l = true ↔ n ∈ l := by
  intro l
  induction l with
  | nil => simp [memList]
  | cons x xs ih =>
      simp [memList, ih]

private lemma memList_S_iff (n : ℕ) :
    memList n S_list = true ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 21, 24, 28, 30, 32, 39, 40, 48, 50, 56,
        60, 63, 70, 72, 80, 88, 102, 110, 112, 120, 126, 156, 168, 204, 213, 220, 232, 240, 252,
        272, 273, 280, 312, 372, 378, 408, 520, 527, 546, 760, 765, 780, 813, 840, 968, 1320,
        1715, 1848} : Set ℕ) := by
  rw [memList_iff]
  simp [S_list]

/-- Negative-case checker over `k = start, start + 1, ...` while `k * k < n`. -/
def checkNoList (n k : ℕ) : List (ℕ × ℕ) → Bool
  | [] => n ≤ k * k
  | (p, d) :: rest =>
    (if d == 0 then 1 < Nat.gcd (k * k) n
     else p < n && (k * k * p) % n == 1 && (p < 2 || (1 < d && d < p && p % d == 0))) &&
    checkNoList n (k + 1) rest

private lemma coprime_of_mul_mod_one {a p n : ℕ} (_hn1 : 1 < n) (hm : (a * p) % n = 1) :
    Nat.Coprime a n := by
  refine Nat.coprime_of_dvd' ?_
  intro q _ hqa hqn
  have h1 : q ∣ a * p := hqa.mul_right p
  have hmod_div := Nat.mod_add_div (a * p) n
  have h2 : q ∣ n * (a * p / n) := hqn.mul_right _
  have hdvd1 : q ∣ 1 := by
    have heq : 1 + n * (a * p / n) = a * p := by
      have hmd := Nat.mod_add_div (a * p) n
      rwa [hm] at hmd
    exact (Nat.dvd_add_left h2).mp (heq.symm ▸ h1)
  exact hdvd1

private lemma unique_inv_mod {a p p' n : ℕ} (hn1 : 1 < n)
    (hp : p < n) (hp' : p' < n)
    (hm : (a * p) % n = 1) (hm' : (a * p') % n = 1) : p = p' := by
  have hcop : Nat.Coprime a n := coprime_of_mul_mod_one hn1 hm
  have hdvd_diff : ∀ x y : ℕ, x < n → y < n → x ≤ y → (a * x) % n = 1 → (a * y) % n = 1 → x = y := by
    intro x y hx_lt hy_lt hxy hx hy
    have hmul : a * x ≤ a * y := Nat.mul_le_mul_left a hxy
    have hx_eq := Nat.div_add_mod (a * x) n
    have hy_eq := Nat.div_add_mod (a * y) n
    have hdiv_le : a * x / n ≤ a * y / n := Nat.div_le_div_right hmul
    have hd_sub : n ∣ a * y - a * x :=
      ⟨a * y / n - a * x / n, by zify [hmul, hdiv_le]; linarith [hx_eq, hy_eq, hx, hy]⟩
    rw [← Nat.mul_sub] at hd_sub
    have hnyx : n ∣ y - x := hcop.symm.dvd_of_dvd_mul_left hd_sub
    rcases eq_or_lt_of_le (Nat.zero_le (y - x)) with h0 | hpos
    · omega
    · exfalso
      have hle : n ≤ y - x := Nat.le_of_dvd hpos hnyx
      omega
  rcases le_total p p' with hle | hle
  · exact hdvd_diff p p' hp hp' hle hm hm'
  · exact (hdvd_diff p' p hp' hp hle hm' hm).symm

private lemma checkNoList_sound {n : ℕ} (hn1 : 1 < n) :
    ∀ (l : List (ℕ × ℕ)) (start : ℕ), checkNoList n start l = true →
      ∀ k p' : ℕ, start ≤ k → k ^ 2 < n → p'.Prime → p' < n → ¬ (k ^ 2 * p' ≡ 1 [MOD n]) := by
  intro l
  induction l with
  | nil =>
      intro start hc k p' hsk hksq _ _ _
      dsimp only [checkNoList] at hc
      simp only [decide_eq_true_eq] at hc
      have h1 : start * start ≤ k * k := Nat.mul_le_mul hsk hsk
      rw [sq] at hksq
      omega
  | cons hd rest ih =>
      rcases hd with ⟨p, d⟩
      intro start hc k p' hsk hksq hp' hp'n hmod
      dsimp only [checkNoList] at hc
      simp only [Bool.and_eq_true] at hc
      rcases hc with ⟨hcur, hrest⟩
      rcases eq_or_lt_of_le hsk with rfl | hlt
      · change (start ^ 2 * p') % n = 1 % n at hmod
        rw [Nat.mod_eq_of_lt hn1, sq] at hmod
        by_cases hd0 : d = 0
        · subst hd0
          simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hcur
          have hcop : Nat.Coprime (start * start) n := coprime_of_mul_mod_one hn1 hmod
          rw [Nat.Coprime] at hcop
          omega
        · have hdne : (d == 0) = false := by simp [hd0]
          simp only [hdne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at hcur
          rcases hcur with ⟨⟨hpn, hkp⟩, hnotp⟩
          have heq : p = p' := unique_inv_mod hn1 hpn hp'n hkp hmod
          subst heq
          rcases hnotp with hp2 | ⟨⟨hd1, hdp⟩, hdvd⟩
          · have := hp'.two_le
            omega
          · have hdv : d ∣ p := Nat.dvd_of_mod_eq_zero hdvd
            rcases hp'.eq_one_or_self_of_dvd d hdv with h1 | hself <;> omega
      · exact ih (start + 1) hrest k p' (by omega) hksq hp' hp'n hmod

abbrev Entry := ℕ × Sum (ℕ × ℕ) (List (ℕ × ℕ))

def checkEntry (n : ℕ) (e : Entry) : Bool :=
  let (wn, body) := e
  (wn == n) &&
  match body with
  | .inl (k, p) =>
    !memList n S_list && 0 < k && k * k < n && p < n && n < 2809 &&
    isPrimeSmall p && (k * k * p) % n == 1 % n
  | .inr noList =>
    memList n S_list &&
    if n ≤ 1 then true else checkNoList n 1 noList

def checkBlk (start : ℕ) : List Entry → Bool
  | [] => true
  | e :: rest => checkEntry start e && checkBlk (start + 1) rest

private lemma checkEntry_sound {n : ℕ} (hn0 : 0 < n) (e : Entry)
    (hc : checkEntry n e = true) :
    (¬ ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 21, 24, 28, 30, 32, 39, 40, 48, 50, 56,
        60, 63, 70, 72, 80, 88, 102, 110, 112, 120, 126, 156, 168, 204, 213, 220, 232, 240, 252,
        272, 273, 280, 312, 372, 378, 408, 520, 527, 546, 760, 765, 780, 813, 840, 968, 1320,
        1715, 1848} : Set ℕ) := by
  rcases e with ⟨wn, body⟩
  dsimp only [checkEntry] at hc
  rw [Bool.and_eq_true] at hc
  rcases hc with ⟨_, hbody⟩
  cases body with
  | inl kp =>
      rcases kp with ⟨k, p⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hbody
      rcases hbody with ⟨⟨⟨⟨⟨⟨hnotmem, hk0⟩, hksq⟩, hpn⟩, hn28⟩, hps⟩, hmod⟩
      have hp_pr : p.Prime := isPrimeSmall_sound (by omega) hps
      have hex : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
        refine ⟨k, p, hk0, by rwa [sq], hp_pr, hpn, ?_⟩
        change (k ^ 2 * p) % n = 1 % n
        rwa [sq]
      have hnS : n ∉ ({1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 21, 24, 28, 30, 32, 39, 40,
          48, 50, 56, 60, 63, 70, 72, 80, 88, 102, 110, 112, 120, 126, 156, 168, 204, 213, 220,
          232, 240, 252, 272, 273, 280, 312, 372, 378, 408, 520, 527, 546, 760, 765, 780, 813,
          840, 968, 1320, 1715, 1848} : Set ℕ) := by
        rw [← memList_S_iff]
        simp [hnotmem]
      exact ⟨fun hno => False.elim (hno hex), fun hmem => False.elim (hnS hmem)⟩
  | inr noList =>
      simp only [Bool.and_eq_true] at hbody
      rcases hbody with ⟨hmem, hchk⟩
      have hnS : n ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 21, 24, 28, 30, 32, 39, 40,
          48, 50, 56, 60, 63, 70, 72, 80, 88, 102, 110, 112, 120, 126, 156, 168, 204, 213, 220,
          232, 240, 252, 272, 273, 280, 312, 372, 378, 408, 520, 527, 546, 760, 765, 780, 813,
          840, 968, 1320, 1715, 1848} : Set ℕ) := (memList_S_iff n).mp hmem
      have hno : ¬ ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
        by_cases hn1 : n ≤ 1
        · rintro ⟨k, _, hk0, hksq, _, _, _⟩
          have : 1 ≤ k ^ 2 := by nlinarith
          omega
        · rw [if_neg hn1] at hchk
          rintro ⟨k, p, hk0, hksq, hpp, hpn, hmod⟩
          exact checkNoList_sound (by omega) noList 1 hchk k p hk0 hksq hpp hpn hmod
      exact iff_of_true hno hnS

private lemma checkBlk_sound : ∀ (l : List Entry) (start n : ℕ),
    0 < start → start ≤ n → n < start + l.length → checkBlk start l = true →
    ((¬ ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 21, 24, 28, 30, 32, 39, 40, 48, 50, 56,
        60, 63, 70, 72, 80, 88, 102, 110, 112, 120, 126, 156, 168, 204, 213, 220, 232, 240, 252,
        272, 273, 280, 312, 372, 378, 408, 520, 527, 546, 760, 765, 780, 813, 840, 968, 1320,
        1715, 1848} : Set ℕ)) := by
  intro l
  induction l with
  | nil =>
      intro start n _ _ hn _
      simp at hn
      omega
  | cons e rest ih =>
      intro start n hs hn_lo hn_hi hc
      dsimp only [checkBlk] at hc
      simp only [Bool.and_eq_true] at hc
      rcases hc with ⟨he, hrest⟩
      rcases eq_or_lt_of_le hn_lo with rfl | hlt
      · exact checkEntry_sound hs e he
      · exact ih (start + 1) n (by omega) (by omega) (by simp [List.length_cons] at hn_hi; omega) hrest

private def blk_0 : List Entry := [(1, Sum.inr []), (2, Sum.inr [(1, 1)]), (3, Sum.inr [(1, 1)]), (4, Sum.inr [(1, 1)]), (5, Sum.inr [(1, 1), (4, 2)]), (6, Sum.inr [(1, 1), (0, 0)]), (7, Sum.inl (2, 2)), (8, Sum.inr [(1, 1), (0, 0)]), (9, Sum.inl (2, 7)), (10, Sum.inr [(1, 1), (0, 0), (9, 3)]), (11, Sum.inl (2, 3)), (12, Sum.inr [(1, 1), (0, 0), (0, 0)]), (13, Sum.inl (3, 3)), (14, Sum.inl (3, 11)), (15, Sum.inr [(1, 1), (4, 2), (0, 0)]), (16, Sum.inr [(1, 1), (0, 0), (9, 3)]), (17, Sum.inl (2, 13)), (18, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0)]), (19, Sum.inl (2, 5)), (20, Sum.inr [(1, 1), (0, 0), (9, 3), (0, 0)]), (21, Sum.inr [(1, 1), (16, 2), (0, 0), (4, 2)]), (22, Sum.inl (3, 5)), (23, Sum.inl (4, 13)), (24, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0)]), (25, Sum.inl (2, 19))]
private lemma blkOK_0 : checkBlk 1 blk_0 = true := by rfl
private lemma blkLen_0 : blk_0.length = 25 := by rfl
private def blk_1 : List Entry := [(26, Sum.inl (3, 3)), (27, Sum.inl (2, 7)), (28, Sum.inr [(1, 1), (0, 0), (25, 5), (0, 0), (9, 3)]), (29, Sum.inl (3, 13)), (30, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (0, 0)]), (31, Sum.inl (3, 7)), (32, Sum.inr [(1, 1), (0, 0), (25, 5), (0, 0), (9, 3)]), (33, Sum.inl (4, 31)), (34, Sum.inl (3, 19)), (35, Sum.inl (4, 11)), (36, Sum.inl (5, 13)), (37, Sum.inl (4, 7)), (38, Sum.inl (3, 17)), (39, Sum.inr [(1, 1), (10, 2), (0, 0), (22, 2), (25, 5), (0, 0)]), (40, Sum.inr [(1, 1), (0, 0), (9, 3), (0, 0), (0, 0), (0, 0)]), (41, Sum.inl (2, 31)), (42, Sum.inl (5, 37)), (43, Sum.inl (2, 11)), (44, Sum.inl (3, 5)), (45, Sum.inl (4, 31)), (46, Sum.inl (3, 41)), (47, Sum.inl (4, 3)), (48, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (25, 5), (0, 0)]), (49, Sum.inl (2, 37)), (50, Sum.inr [(1, 1), (0, 0), (39, 3), (0, 0), (0, 0), (0, 0), (49, 7)])]
private lemma blkOK_1 : checkBlk 26 blk_1 = true := by rfl
private lemma blkLen_1 : blk_1.length = 25 := by rfl
private def blk_2 : List Entry := [(51, Sum.inl (2, 13)), (52, Sum.inl (3, 29)), (53, Sum.inl (5, 17)), (54, Sum.inl (5, 13)), (55, Sum.inl (4, 31)), (56, Sum.inr [(1, 1), (0, 0), (25, 5), (0, 0), (9, 3), (0, 0), (0, 0)]), (57, Sum.inl (2, 43)), (58, Sum.inl (3, 13)), (59, Sum.inl (6, 41)), (60, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (49, 7)]), (61, Sum.inl (7, 5)), (62, Sum.inl (3, 7)), (63, Sum.inr [(1, 1), (16, 2), (0, 0), (4, 2), (58, 2), (0, 0), (0, 0)]), (64, Sum.inl (5, 41)), (65, Sum.inl (3, 29)), (66, Sum.inl (5, 37)), (67, Sum.inl (2, 17)), (68, Sum.inl (3, 53)), (69, Sum.inl (4, 13)), (70, Sum.inr [(1, 1), (0, 0), (39, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]), (71, Sum.inl (6, 2)), (72, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (49, 7), (0, 0), (25, 5), (0, 0)]), (73, Sum.inl (6, 71)), (74, Sum.inl (5, 3)), (75, Sum.inl (2, 19))]
private lemma blkOK_2 : checkBlk 51 blk_2 = true := by rfl
private lemma blkLen_2 : blk_2.length = 25 := by rfl
private def blk_3 : List Entry := [(76, Sum.inl (3, 17)), (77, Sum.inl (4, 53)), (78, Sum.inl (7, 43)), (79, Sum.inl (4, 5)), (80, Sum.inr [(1, 1), (0, 0), (9, 3), (0, 0), (0, 0), (0, 0), (49, 7), (0, 0)]), (81, Sum.inl (2, 61)), (82, Sum.inl (3, 73)), (83, Sum.inl (3, 37)), (84, Sum.inl (5, 37)), (85, Sum.inl (3, 19)), (86, Sum.inl (3, 67)), (87, Sum.inl (5, 7)), (88, Sum.inr [(1, 1), (0, 0), (49, 7), (0, 0), (81, 3), (0, 0), (9, 3), (0, 0), (25, 5)]), (89, Sum.inl (2, 67)), (90, Sum.inl (7, 79)), (91, Sum.inl (2, 23)), (92, Sum.inl (3, 41)), (93, Sum.inl (5, 67)), (94, Sum.inl (5, 79)), (95, Sum.inl (9, 61)), (96, Sum.inl (5, 73)), (97, Sum.inl (2, 73)), (98, Sum.inl (3, 11)), (99, Sum.inl (4, 31)), (100, Sum.inl (3, 89))]
private lemma blkOK_3 : checkBlk 76 blk_3 = true := by rfl
private lemma blkLen_3 : blk_3.length = 25 := by rfl
private def blk_4 : List Entry := [(101, Sum.inl (4, 19)), (102, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (49, 7), (0, 0), (25, 5), (0, 0), (0, 0), (0, 0)]), (103, Sum.inl (3, 23)), (104, Sum.inl (7, 17)), (105, Sum.inl (2, 79)), (106, Sum.inl (3, 59)), (107, Sum.inl (6, 3)), (108, Sum.inl (5, 13)), (109, Sum.inl (3, 97)), (110, Sum.inr [(1, 1), (0, 0), (49, 7), (0, 0), (0, 0), (0, 0), (9, 3), (0, 0), (91, 7), (0, 0)]), (111, Sum.inl (4, 7)), (112, Sum.inr [(1, 1), (0, 0), (25, 5), (0, 0), (9, 3), (0, 0), (0, 0), (0, 0), (65, 5), (0, 0)]), (113, Sum.inl (8, 83)), (114, Sum.inl (5, 73)), (115, Sum.inl (2, 29)), (116, Sum.inl (3, 13)), (117, Sum.inl (5, 103)), (118, Sum.inl (7, 53)), (119, Sum.inl (3, 53)), (120, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (49, 7), (0, 0), (0, 0), (0, 0)]), (121, Sum.inl (4, 53)), (122, Sum.inl (5, 83)), (123, Sum.inl (2, 31)), (124, Sum.inl (5, 5)), (125, Sum.inl (9, 71))]
private lemma blkOK_4 : checkBlk 101 blk_4 = true := by rfl
private lemma blkLen_4 : blk_4.length = 25 := by rfl
private def blk_5 : List Entry := [(126, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (121, 11), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, 5)]), (127, Sum.inl (3, 113)), (128, Sum.inl (5, 41)), (129, Sum.inl (2, 97)), (130, Sum.inl (3, 29)), (131, Sum.inl (4, 41)), (132, Sum.inl (5, 37)), (133, Sum.inl (9, 23)), (134, Sum.inl (5, 59)), (135, Sum.inl (8, 19)), (136, Sum.inl (9, 89)), (137, Sum.inl (2, 103)), (138, Sum.inl (5, 127)), (139, Sum.inl (3, 31)), (140, Sum.inl (3, 109)), (141, Sum.inl (4, 97)), (142, Sum.inl (3, 79)), (143, Sum.inl (5, 103)), (144, Sum.inl (7, 97)), (145, Sum.inl (2, 109)), (146, Sum.inl (7, 3)), (147, Sum.inl (2, 37)), (148, Sum.inl (9, 53)), (149, Sum.inl (6, 29)), (150, Sum.inl (11, 31))]
private lemma blkOK_5 : checkBlk 126 blk_5 = true := by rfl
private lemma blkLen_5 : blk_5.length = 25 := by rfl
private def blk_6 : List Entry := [(151, Sum.inl (7, 37)), (152, Sum.inl (3, 17)), (153, Sum.inl (4, 67)), (154, Sum.inl (3, 137)), (155, Sum.inl (7, 19)), (156, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (25, 5), (0, 0), (121, 11), (0, 0), (0, 0), (0, 0), (49, 7), (0, 0)]), (157, Sum.inl (10, 11)), (158, Sum.inl (5, 19)), (159, Sum.inl (7, 13)), (160, Sum.inl (3, 89)), (161, Sum.inl (4, 151)), (162, Sum.inl (5, 13)), (163, Sum.inl (2, 41)), (164, Sum.inl (3, 73)), (165, Sum.inl (4, 31)), (166, Sum.inl (3, 37)), (167, Sum.inl (8, 107)), (168, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (121, 11), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, 5), (0, 0)]), (169, Sum.inl (2, 127)), (170, Sum.inl (3, 19)), (171, Sum.inl (2, 43)), (172, Sum.inl (9, 17)), (173, Sum.inl (6, 149)), (174, Sum.inl (5, 7)), (175, Sum.inl (4, 11))]
private lemma blkOK_6 : checkBlk 151 blk_6 = true := by rfl
private lemma blkLen_6 : blk_6.length = 25 := by rfl
private def blk_7 : List Entry := [(176, Sum.inl (3, 137)), (177, Sum.inl (11, 79)), (178, Sum.inl (7, 109)), (179, Sum.inl (5, 43)), (180, Sum.inl (11, 61)), (181, Sum.inl (5, 29)), (182, Sum.inl (11, 179)), (183, Sum.inl (4, 103)), (184, Sum.inl (3, 41)), (185, Sum.inl (2, 139)), (186, Sum.inl (5, 67)), (187, Sum.inl (2, 47)), (188, Sum.inl (5, 173)), (189, Sum.inl (8, 127)), (190, Sum.inl (9, 61)), (191, Sum.inl (5, 107)), (192, Sum.inl (11, 73)), (193, Sum.inl (3, 43)), (194, Sum.inl (3, 151)), (195, Sum.inl (4, 61)), (196, Sum.inl (3, 109)), (197, Sum.inl (4, 37)), (198, Sum.inl (5, 103)), (199, Sum.inl (10, 2)), (200, Sum.inl (3, 89))]
private lemma blkOK_7 : checkBlk 176 blk_7 = true := by rfl
private lemma blkLen_7 : blk_7.length = 25 := by rfl
private def blk_8 : List Entry := [(201, Sum.inl (2, 151)), (202, Sum.inl (5, 97)), (203, Sum.inl (10, 67)), (204, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (49, 7), (0, 0), (25, 5), (0, 0), (0, 0), (0, 0), (145, 5), (0, 0), (169, 13), (0, 0)]), (205, Sum.inl (6, 131)), (206, Sum.inl (3, 23)), (207, Sum.inl (4, 13)), (208, Sum.inl (7, 17)), (209, Sum.inl (2, 157)), (210, Sum.inl (11, 151)), (211, Sum.inl (2, 53)), (212, Sum.inl (5, 17)), (213, Sum.inr [(1, 1), (160, 2), (0, 0), (40, 2), (196, 2), (0, 0), (100, 2), (10, 2), (0, 0), (49, 7), (169, 13), (0, 0), (121, 11), (25, 5)]), (214, Sum.inl (5, 137)), (215, Sum.inl (7, 79)), (216, Sum.inl (7, 97)), (217, Sum.inl (2, 163)), (218, Sum.inl (3, 97)), (219, Sum.inl (11, 181)), (220, Sum.inr [(1, 1), (0, 0), (49, 7), (0, 0), (0, 0), (0, 0), (9, 3), (0, 0), (201, 3), (0, 0), (0, 0), (0, 0), (69, 3), (0, 0)]), (221, Sum.inl (6, 43)), (222, Sum.inl (5, 151)), (223, Sum.inl (6, 31)), (224, Sum.inl (11, 137)), (225, Sum.inl (4, 211))]
private lemma blkOK_8 : checkBlk 201 blk_8 = true := by rfl
private lemma blkLen_8 : blk_8.length = 25 := by rfl
private def blk_9 : List Entry := [(226, Sum.inl (9, 173)), (227, Sum.inl (3, 101)), (228, Sum.inl (5, 73)), (229, Sum.inl (4, 43)), (230, Sum.inl (3, 179)), (231, Sum.inl (5, 37)), (232, Sum.inr [(1, 1), (0, 0), (129, 3), (0, 0), (65, 5), (0, 0), (161, 7), (0, 0), (169, 13), (0, 0), (209, 11), (0, 0), (81, 3), (0, 0), (33, 3)]), (233, Sum.inl (10, 7)), (234, Sum.inl (5, 103)), (235, Sum.inl (2, 59)), (236, Sum.inl (7, 53)), (237, Sum.inl (4, 163)), (238, Sum.inl (3, 53)), (239, Sum.inl (15, 17)), (240, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (49, 7), (0, 0), (0, 0), (0, 0), (121, 11), (0, 0), (169, 13), (0, 0), (0, 0)]), (241, Sum.inl (2, 181)), (242, Sum.inl (7, 163)), (243, Sum.inl (2, 61)), (244, Sum.inl (7, 5)), (245, Sum.inl (3, 109)), (246, Sum.inl (7, 241)), (247, Sum.inl (4, 139)), (248, Sum.inl (3, 193)), (249, Sum.inl (4, 109)), (250, Sum.inl (3, 139))]
private lemma blkOK_9 : checkBlk 226 blk_9 = true := by rfl
private lemma blkLen_9 : blk_9.length = 25 := by rfl
private def blk_10 : List Entry := [(251, Sum.inl (5, 241)), (252, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (121, 11), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, 5), (0, 0), (85, 5), (0, 0), (0, 0)]), (253, Sum.inl (7, 31)), (254, Sum.inl (3, 113)), (255, Sum.inl (7, 229)), (256, Sum.inl (5, 41)), (257, Sum.inl (2, 193)), (258, Sum.inl (5, 31)), (259, Sum.inl (11, 137)), (260, Sum.inl (3, 29)), (261, Sum.inl (11, 151)), (262, Sum.inl (3, 233)), (263, Sum.inl (8, 37)), (264, Sum.inl (7, 97)), (265, Sum.inl (2, 199)), (266, Sum.inl (5, 149)), (267, Sum.inl (2, 67)), (268, Sum.inl (3, 149)), (269, Sum.inl (7, 11)), (270, Sum.inl (11, 241)), (271, Sum.inl (3, 241)), (272, Sum.inr [(1, 1), (0, 0), (121, 11), (0, 0), (185, 5), (0, 0), (161, 7), (0, 0), (225, 3), (0, 0), (9, 3), (0, 0), (169, 13), (0, 0), (81, 3), (0, 0)]), (273, Sum.inr [(1, 1), (205, 5), (0, 0), (256, 2), (142, 2), (0, 0), (0, 0), (64, 2), (0, 0), (172, 2), (88, 2), (0, 0), (0, 0), (0, 0), (0, 0), (16, 2)]), (274, Sum.inl (3, 61)), (275, Sum.inl (6, 191))]
private lemma blkOK_10 : checkBlk 251 blk_10 = true := by rfl
private lemma blkLen_10 : blk_10.length = 25 := by rfl
private def blk_11 : List Entry := [(276, Sum.inl (11, 73)), (277, Sum.inl (8, 13)), (278, Sum.inl (3, 31)), (279, Sum.inl (4, 157)), (280, Sum.inr [(1, 1), (0, 0), (249, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (121, 11), (0, 0), (81, 3), (0, 0), (169, 13), (0, 0), (0, 0), (0, 0)]), (281, Sum.inl (2, 211)), (282, Sum.inl (5, 79)), (283, Sum.inl (2, 71)), (284, Sum.inl (7, 29)), (285, Sum.inl (13, 199)), (286, Sum.inl (5, 103)), (287, Sum.inl (5, 23)), (288, Sum.inl (7, 241)), (289, Sum.inl (3, 257)), (290, Sum.inl (11, 151)), (291, Sum.inl (2, 73)), (292, Sum.inl (5, 257)), (293, Sum.inl (5, 211)), (294, Sum.inl (11, 277)), (295, Sum.inl (6, 41)), (296, Sum.inl (11, 137)), (297, Sum.inl (2, 223)), (298, Sum.inl (7, 73)), (299, Sum.inl (10, 3)), (300, Sum.inl (11, 181))]
private lemma blkOK_11 : checkBlk 276 blk_11 = true := by rfl
private lemma blkLen_11 : blk_11.length = 25 := by rfl
private def blk_12 : List Entry := [(301, Sum.inl (3, 67)), (302, Sum.inl (7, 37)), (303, Sum.inl (4, 19)), (304, Sum.inl (5, 73)), (305, Sum.inl (2, 229)), (306, Sum.inl (11, 43)), (307, Sum.inl (12, 113)), (308, Sum.inl (3, 137)), (309, Sum.inl (17, 139)), (310, Sum.inl (7, 19)), (311, Sum.inl (8, 277)), (312, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (25, 5), (0, 0), (121, 11), (0, 0), (0, 0), (0, 0), (49, 7), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (217, 7)]), (313, Sum.inl (4, 137)), (314, Sum.inl (9, 283)), (315, Sum.inl (2, 79)), (316, Sum.inl (3, 281)), (317, Sum.inl (9, 227)), (318, Sum.inl (5, 229)), (319, Sum.inl (3, 71)), (320, Sum.inl (9, 241)), (321, Sum.inl (2, 241)), (322, Sum.inl (3, 179)), (323, Sum.inl (4, 101)), (324, Sum.inl (5, 13)), (325, Sum.inl (4, 61))]
private lemma blkOK_12 : checkBlk 301 blk_12 = true := by rfl
private lemma blkLen_12 : blk_12.length = 25 := by rfl
private def blk_13 : List Entry := [(326, Sum.inl (5, 313)), (327, Sum.inl (5, 157)), (328, Sum.inl (3, 73)), (329, Sum.inl (5, 79)), (330, Sum.inl (7, 229)), (331, Sum.inl (2, 83)), (332, Sum.inl (3, 37)), (333, Sum.inl (4, 229)), (334, Sum.inl (13, 251)), (335, Sum.inl (3, 149)), (336, Sum.inl (17, 193)), (337, Sum.inl (6, 103)), (338, Sum.inl (3, 263)), (339, Sum.inl (10, 139)), (340, Sum.inl (7, 229)), (341, Sum.inl (5, 191)), (342, Sum.inl (7, 7)), (343, Sum.inl (4, 193)), (344, Sum.inl (7, 337)), (345, Sum.inl (4, 151)), (346, Sum.inl (5, 263)), (347, Sum.inl (6, 241)), (348, Sum.inl (5, 181)), (349, Sum.inl (6, 223)), (350, Sum.inl (13, 29))]
private lemma blkOK_13 : checkBlk 326 blk_13 = true := by rfl
private lemma blkLen_13 : blk_13.length = 25 := by rfl
private def blk_14 : List Entry := [(351, Sum.inl (5, 337)), (352, Sum.inl (3, 313)), (353, Sum.inl (3, 157)), (354, Sum.inl (11, 79)), (355, Sum.inl (2, 89)), (356, Sum.inl (3, 277)), (357, Sum.inl (4, 67)), (358, Sum.inl (3, 199)), (359, Sum.inl (13, 17)), (360, Sum.inl (11, 241)), (361, Sum.inl (2, 271)), (362, Sum.inl (5, 29)), (363, Sum.inl (7, 163)), (364, Sum.inl (5, 233)), (365, Sum.inl (4, 251)), (366, Sum.inl (7, 127)), (367, Sum.inl (4, 23)), (368, Sum.inl (3, 41)), (369, Sum.inl (2, 277)), (370, Sum.inl (11, 211)), (371, Sum.inl (8, 29)), (372, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (253, 11), (0, 0), (205, 5), (0, 0), (0, 0), (0, 0), (289, 17), (0, 0), (361, 19), (0, 0), (0, 0), (0, 0), (121, 11), (0, 0), (169, 13)]), (373, Sum.inl (3, 83)), (374, Sum.inl (7, 229)), (375, Sum.inl (4, 211))]
private lemma blkOK_14 : checkBlk 351 blk_14 = true := by rfl
private lemma blkLen_14 : blk_14.length = 25 := by rfl
private def blk_15 : List Entry := [(376, Sum.inl (7, 353)), (377, Sum.inl (2, 283)), (378, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (121, 11), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, 5), (0, 0), (85, 5), (0, 0), (0, 0), (0, 0), (361, 19), (0, 0), (289, 17)]), (379, Sum.inl (3, 337)), (380, Sum.inl (7, 349)), (381, Sum.inl (5, 61)), (382, Sum.inl (5, 107)), (383, Sum.inl (9, 331)), (384, Sum.inl (7, 337)), (385, Sum.inl (8, 379)), (386, Sum.inl (3, 43)), (387, Sum.inl (2, 97)), (388, Sum.inl (7, 293)), (389, Sum.inl (3, 173)), (390, Sum.inl (7, 199)), (391, Sum.inl (11, 349)), (392, Sum.inl (17, 137)), (393, Sum.inl (5, 283)), (394, Sum.inl (5, 331)), (395, Sum.inl (6, 11)), (396, Sum.inl (7, 97)), (397, Sum.inl (3, 353)), (398, Sum.inl (15, 23)), (399, Sum.inl (11, 277)), (400, Sum.inl (3, 89))]
private lemma blkOK_15 : checkBlk 376 blk_15 = true := by rfl
private lemma blkLen_15 : blk_15.length = 25 := by rfl
private def blk_16 : List Entry := [(401, Sum.inl (7, 311)), (402, Sum.inl (5, 193)), (403, Sum.inl (2, 101)), (404, Sum.inl (5, 97)), (405, Sum.inl (8, 19)), (406, Sum.inl (9, 401)), (407, Sum.inl (3, 181)), (408, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (49, 7), (0, 0), (25, 5), (0, 0), (0, 0), (0, 0), (145, 5), (0, 0), (169, 13), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (217, 7), (0, 0)]), (409, Sum.inl (2, 307)), (410, Sum.inl (11, 61)), (411, Sum.inl (2, 103)), (412, Sum.inl (3, 229)), (413, Sum.inl (8, 71)), (414, Sum.inl (11, 349)), (415, Sum.inl (9, 41)), (416, Sum.inl (5, 233)), (417, Sum.inl (2, 313)), (418, Sum.inl (13, 47)), (419, Sum.inl (4, 131)), (420, Sum.inl (17, 109)), (421, Sum.inl (4, 79)), (422, Sum.inl (3, 47)), (423, Sum.inl (8, 271)), (424, Sum.inl (5, 17)), (425, Sum.inl (11, 281))]
private lemma blkOK_16 : checkBlk 401 blk_16 = true := by rfl
private lemma blkLen_16 : blk_16.length = 25 := by rfl
private def blk_17 : List Entry := [(426, Sum.inl (5, 409)), (427, Sum.inl (2, 107)), (428, Sum.inl (5, 137)), (429, Sum.inl (5, 103)), (430, Sum.inl (3, 239)), (431, Sum.inl (9, 149)), (432, Sum.inl (7, 97)), (433, Sum.inl (6, 421)), (434, Sum.inl (3, 193)), (435, Sum.inl (2, 109)), (436, Sum.inl (3, 97)), (437, Sum.inl (8, 239)), (438, Sum.inl (11, 181)), (439, Sum.inl (5, 281)), (440, Sum.inl (19, 401)), (441, Sum.inl (2, 331)), (442, Sum.inl (5, 389)), (443, Sum.inl (3, 197)), (444, Sum.inl (5, 373)), (445, Sum.inl (7, 109)), (446, Sum.inl (3, 347)), (447, Sum.inl (7, 73)), (448, Sum.inl (5, 233)), (449, Sum.inl (2, 337)), (450, Sum.inl (7, 349))]
private lemma blkOK_17 : checkBlk 426 blk_17 = true := by rfl
private lemma blkLen_17 : blk_17.length = 25 := by rfl
private def blk_18 : List Entry := [(451, Sum.inl (2, 113)), (452, Sum.inl (9, 173)), (453, Sum.inl (7, 37)), (454, Sum.inl (3, 101)), (455, Sum.inl (9, 191)), (456, Sum.inl (5, 73)), (457, Sum.inl (9, 79)), (458, Sum.inl (9, 311)), (459, Sum.inl (4, 373)), (460, Sum.inl (3, 409)), (461, Sum.inl (4, 317)), (462, Sum.inl (5, 37)), (463, Sum.inl (3, 103)), (464, Sum.inl (9, 401)), (465, Sum.inl (2, 349)), (466, Sum.inl (9, 443)), (467, Sum.inl (6, 13)), (468, Sum.inl (5, 337)), (469, Sum.inl (9, 359)), (470, Sum.inl (11, 101)), (471, Sum.inl (11, 109)), (472, Sum.inl (11, 433)), (473, Sum.inl (7, 251)), (474, Sum.inl (5, 19)), (475, Sum.inl (7, 349))]
private lemma blkOK_18 : checkBlk 451 blk_18 = true := by rfl
private lemma blkLen_18 : blk_18.length = 25 := by rfl
private def blk_19 : List Entry := [(476, Sum.inl (3, 53)), (477, Sum.inl (5, 229)), (478, Sum.inl (7, 439)), (479, Sum.inl (6, 173)), (480, Sum.inl (13, 409)), (481, Sum.inl (3, 107)), (482, Sum.inl (19, 239)), (483, Sum.inl (4, 151)), (484, Sum.inl (3, 269)), (485, Sum.inl (13, 419)), (486, Sum.inl (7, 367)), (487, Sum.inl (3, 433)), (488, Sum.inl (5, 449)), (489, Sum.inl (2, 367)), (490, Sum.inl (3, 109)), (491, Sum.inl (9, 97)), (492, Sum.inl (5, 433)), (493, Sum.inl (11, 383)), (494, Sum.inl (9, 61)), (495, Sum.inl (4, 31)), (496, Sum.inl (11, 41)), (497, Sum.inl (2, 373)), (498, Sum.inl (7, 61)), (499, Sum.inl (10, 5)), (500, Sum.inl (3, 389))]
private lemma blkOK_19 : checkBlk 476 blk_19 = true := by rfl
private lemma blkLen_19 : blk_19.length = 25 := by rfl
private def blk_20 : List Entry := [(501, Sum.inl (7, 409)), (502, Sum.inl (5, 241)), (503, Sum.inl (4, 283)), (504, Sum.inl (13, 337)), (505, Sum.inl (2, 379)), (506, Sum.inl (7, 31)), (507, Sum.inl (2, 127)), (508, Sum.inl (3, 113)), (509, Sum.inl (18, 11)), (510, Sum.inl (7, 229)), (511, Sum.inl (6, 71)), (512, Sum.inl (5, 41)), (513, Sum.inl (22, 283)), (514, Sum.inl (3, 457)), (515, Sum.inl (3, 229)), (516, Sum.inl (7, 337)), (517, Sum.inl (4, 97)), (518, Sum.inl (5, 373)), (519, Sum.inl (8, 73)), (520, Sum.inr [(1, 1), (0, 0), (289, 17), (0, 0), (0, 0), (0, 0), (329, 7), (0, 0), (321, 3), (0, 0), (361, 19), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (9, 3), (0, 0), (121, 11), (0, 0), (441, 3), (0, 0)]), (521, Sum.inl (12, 199)), (522, Sum.inl (7, 277)), (523, Sum.inl (2, 131)), (524, Sum.inl (3, 233)), (525, Sum.inl (13, 379))]
private lemma blkOK_20 : checkBlk 501 blk_20 = true := by rfl
private lemma blkLen_20 : blk_20.length = 25 := by rfl
private def blk_21 : List Entry := [(526, Sum.inl (9, 13)), (527, Sum.inr [(1, 1), (132, 2), (410, 2), (33, 3), (253, 11), (366, 2), (484, 2), (140, 2), (514, 2), (195, 3), (196, 2), (355, 5), (237, 3), (121, 11), (438, 2), (35, 5), (0, 0), (392, 2), (200, 2), (444, 2), (288, 2), (49, 7)]), (528, Sum.inl (7, 97)), (529, Sum.inl (2, 397)), (530, Sum.inl (3, 59)), (531, Sum.inl (8, 307)), (532, Sum.inl (5, 149)), (533, Sum.inl (19, 251)), (534, Sum.inl (7, 109)), (535, Sum.inl (6, 431)), (536, Sum.inl (5, 193)), (537, Sum.inl (5, 43)), (538, Sum.inl (7, 11)), (539, Sum.inl (8, 379)), (540, Sum.inl (11, 241)), (541, Sum.inl (10, 211)), (542, Sum.inl (3, 241)), (543, Sum.inl (23, 349)), (544, Sum.inl (5, 457)), (545, Sum.inl (2, 409)), (546, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (415, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (361, 19), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (529, 23), (0, 0), (121, 11), (0, 0), (0, 0), (0, 0), (289, 17)]), (547, Sum.inl (2, 137)), (548, Sum.inl (3, 61)), (549, Sum.inl (4, 103)), (550, Sum.inl (7, 449))]
private lemma blkOK_21 : checkBlk 526 blk_21 = true := by rfl
private lemma blkLen_21 : blk_21.length = 25 := by rfl
private def blk_22 : List Entry := [(551, Sum.inl (6, 199)), (552, Sum.inl (11, 73)), (553, Sum.inl (8, 337)), (554, Sum.inl (3, 431)), (555, Sum.inl (2, 139)), (556, Sum.inl (5, 89)), (557, Sum.inl (4, 383)), (558, Sum.inl (5, 67)), (559, Sum.inl (7, 251)), (560, Sum.inl (9, 401)), (561, Sum.inl (2, 421)), (562, Sum.inl (11, 353)), (563, Sum.inl (7, 23)), (564, Sum.inl (7, 541)), (565, Sum.inl (21, 41)), (566, Sum.inl (5, 317)), (567, Sum.inl (5, 499)), (568, Sum.inl (5, 409)), (569, Sum.inl (9, 281)), (570, Sum.inl (7, 349)), (571, Sum.inl (3, 127)), (572, Sum.inl (5, 389)), (573, Sum.inl (7, 421)), (574, Sum.inl (5, 23)), (575, Sum.inl (9, 71))]
private lemma blkOK_22 : checkBlk 551 blk_22 = true := by rfl
private lemma blkLen_22 : blk_22.length = 25 := by rfl
private def blk_23 : List Entry := [(576, Sum.inl (11, 457)), (577, Sum.inl (2, 433)), (578, Sum.inl (3, 257)), (579, Sum.inl (4, 181)), (580, Sum.inl (7, 509)), (581, Sum.inl (4, 109)), (582, Sum.inl (5, 163)), (583, Sum.inl (14, 467)), (584, Sum.inl (5, 257)), (585, Sum.inl (2, 439)), (586, Sum.inl (3, 521)), (587, Sum.inl (5, 47)), (588, Sum.inl (5, 541)), (589, Sum.inl (3, 131)), (590, Sum.inl (13, 199)), (591, Sum.inl (4, 37)), (592, Sum.inl (5, 521)), (593, Sum.inl (6, 313)), (594, Sum.inl (5, 499)), (595, Sum.inl (2, 149)), (596, Sum.inl (7, 73)), (597, Sum.inl (7, 463)), (598, Sum.inl (5, 311)), (599, Sum.inl (4, 337)), (600, Sum.inl (17, 409))]
private lemma blkOK_23 : checkBlk 576 blk_23 = true := by rfl
private lemma blkLen_23 : blk_23.length = 25 := by rfl
private def blk_24 : List Entry := [(601, Sum.inl (4, 263)), (602, Sum.inl (3, 67)), (603, Sum.inl (2, 151)), (604, Sum.inl (7, 37)), (605, Sum.inl (3, 269)), (606, Sum.inl (5, 97)), (607, Sum.inl (7, 223)), (608, Sum.inl (5, 73)), (609, Sum.inl (2, 457)), (610, Sum.inl (9, 241)), (611, Sum.inl (4, 191)), (612, Sum.inl (11, 349)), (613, Sum.inl (12, 149)), (614, Sum.inl (7, 401)), (615, Sum.inl (11, 61)), (616, Sum.inl (3, 137)), (617, Sum.inl (2, 463)), (618, Sum.inl (13, 373)), (619, Sum.inl (4, 503)), (620, Sum.inl (9, 421)), (621, Sum.inl (11, 349)), (622, Sum.inl (7, 457)), (623, Sum.inl (3, 277)), (624, Sum.inl (7, 433)), (625, Sum.inl (3, 139))]
private lemma blkOK_24 : checkBlk 601 blk_24 = true := by rfl
private lemma blkLen_24 : blk_24.length = 25 := by rfl
private def blk_25 : List Entry := [(626, Sum.inl (3, 487)), (627, Sum.inl (2, 157)), (628, Sum.inl (3, 349)), (629, Sum.inl (5, 151)), (630, Sum.inl (11, 151)), (631, Sum.inl (5, 101)), (632, Sum.inl (3, 281)), (633, Sum.inl (4, 277)), (634, Sum.inl (9, 227)), (635, Sum.inl (12, 269)), (636, Sum.inl (5, 229)), (637, Sum.inl (11, 179)), (638, Sum.inl (3, 71)), (639, Sum.inl (5, 409)), (640, Sum.inl (3, 569)), (641, Sum.inl (4, 601)), (642, Sum.inl (13, 19)), (643, Sum.inl (5, 463)), (644, Sum.inl (5, 541)), (645, Sum.inl (7, 79)), (646, Sum.inl (3, 359)), (647, Sum.inl (14, 307)), (648, Sum.inl (5, 337)), (649, Sum.inl (2, 487)), (650, Sum.inl (7, 199))]
private lemma blkOK_25 : checkBlk 626 blk_25 = true := by rfl
private lemma blkLen_25 : blk_25.length = 25 := by rfl
private def blk_26 : List Entry := [(651, Sum.inl (2, 163)), (652, Sum.inl (5, 313)), (653, Sum.inl (4, 449)), (654, Sum.inl (5, 157)), (655, Sum.inl (4, 41)), (656, Sum.inl (3, 73)), (657, Sum.inl (11, 619)), (658, Sum.inl (5, 79)), (659, Sum.inl (3, 293)), (660, Sum.inl (7, 229)), (661, Sum.inl (8, 31)), (662, Sum.inl (5, 53)), (663, Sum.inl (4, 373)), (664, Sum.inl (9, 41)), (665, Sum.inl (2, 499)), (666, Sum.inl (5, 373)), (667, Sum.inl (2, 167)), (668, Sum.inl (7, 409)), (669, Sum.inl (23, 43)), (670, Sum.inl (3, 149)), (671, Sum.inl (10, 463)), (672, Sum.inl (5, 457)), (673, Sum.inl (4, 631)), (674, Sum.inl (7, 619)), (675, Sum.inl (4, 211))]
private lemma blkOK_26 : checkBlk 651 blk_26 = true := by rfl
private lemma blkLen_26 : blk_26.length = 25 := by rfl
private def blk_27 : List Entry := [(676, Sum.inl (3, 601)), (677, Sum.inl (4, 127)), (678, Sum.inl (13, 337)), (679, Sum.inl (3, 151)), (680, Sum.inl (7, 569)), (681, Sum.inl (5, 109)), (682, Sum.inl (3, 379)), (683, Sum.inl (6, 19)), (684, Sum.inl (7, 349)), (685, Sum.inl (12, 509)), (686, Sum.inl (13, 617)), (687, Sum.inl (4, 43)), (688, Sum.inl (7, 337)), (689, Sum.inl (23, 211)), (690, Sum.inl (11, 211)), (691, Sum.inl (2, 173)), (692, Sum.inl (7, 113)), (693, Sum.inl (5, 499)), (694, Sum.inl (3, 617)), (695, Sum.inl (6, 251)), (696, Sum.inl (11, 673)), (697, Sum.inl (2, 523)), (698, Sum.inl (9, 293)), (699, Sum.inl (10, 7)), (700, Sum.inl (3, 389))]
private lemma blkOK_27 : checkBlk 676 blk_27 = true := by rfl
private lemma blkLen_27 : blk_27.length = 25 := by rfl
private def blk_28 : List Entry := [(701, Sum.inl (5, 673)), (702, Sum.inl (5, 337)), (703, Sum.inl (8, 11)), (704, Sum.inl (3, 313)), (705, Sum.inl (4, 661)), (706, Sum.inl (3, 157)), (707, Sum.inl (6, 491)), (708, Sum.inl (11, 433)), (709, Sum.inl (15, 271)), (710, Sum.inl (3, 79)), (711, Sum.inl (17, 433)), (712, Sum.inl (13, 257)), (713, Sum.inl (3, 317)), (714, Sum.inl (5, 457)), (715, Sum.inl (2, 179)), (716, Sum.inl (3, 557)), (717, Sum.inl (5, 631)), (718, Sum.inl (9, 523)), (719, Sum.inl (8, 191)), (720, Sum.inl (11, 601)), (721, Sum.inl (2, 541)), (722, Sum.inl (5, 491)), (723, Sum.inl (2, 181)), (724, Sum.inl (5, 29)), (725, Sum.inl (18, 499))]
private lemma blkOK_28 : checkBlk 701 blk_28 = true := by rfl
private lemma blkLen_28 : blk_28.length = 25 := by rfl
private def blk_29 : List Entry := [(726, Sum.inl (7, 163)), (727, Sum.inl (4, 409)), (728, Sum.inl (5, 233)), (729, Sum.inl (2, 547)), (730, Sum.inl (7, 149)), (731, Sum.inl (15, 13)), (732, Sum.inl (13, 13)), (733, Sum.inl (3, 163)), (734, Sum.inl (3, 571)), (735, Sum.inl (8, 379)), (736, Sum.inl (3, 409)), (737, Sum.inl (4, 691)), (738, Sum.inl (7, 241)), (739, Sum.inl (6, 349)), (740, Sum.inl (19, 41)), (741, Sum.inl (4, 139)), (742, Sum.inl (5, 653)), (743, Sum.inl (10, 691)), (744, Sum.inl (7, 577)), (745, Sum.inl (11, 431)), (746, Sum.inl (3, 83)), (747, Sum.inl (4, 607)), (748, Sum.inl (5, 389)), (749, Sum.inl (9, 37)), (750, Sum.inl (7, 199))]
private lemma blkOK_29 : checkBlk 726 blk_29 = true := by rfl
private lemma blkLen_29 : blk_29.length = 25 := by rfl
private def blk_30 : List Entry := [(751, Sum.inl (3, 167)), (752, Sum.inl (7, 353)), (753, Sum.inl (5, 241)), (754, Sum.inl (3, 419)), (755, Sum.inl (8, 59)), (756, Sum.inl (23, 373)), (757, Sum.inl (3, 673)), (758, Sum.inl (3, 337)), (759, Sum.inl (7, 31)), (760, Sum.inr [(1, 1), (0, 0), (169, 13), (0, 0), (0, 0), (0, 0), (729, 3), (0, 0), (441, 3), (0, 0), (201, 3), (0, 0), (9, 3), (0, 0), (0, 0), (0, 0), (689, 13), (0, 0), (0, 0), (0, 0), (81, 3), (0, 0), (329, 7), (0, 0), (0, 0), (0, 0), (49, 7)]), (761, Sum.inl (2, 571)), (762, Sum.inl (5, 61)), (763, Sum.inl (2, 191)), (764, Sum.inl (7, 421)), (765, Sum.inr [(1, 1), (574, 2), (0, 0), (526, 2), (0, 0), (0, 0), (484, 2), (514, 2), (0, 0), (0, 0), (196, 2), (0, 0), (679, 7), (121, 11), (0, 0), (511, 7), (0, 0), (0, 0), (676, 2), (0, 0), (0, 0), (49, 7), (94, 2), (0, 0), (0, 0), (361, 19), (0, 0)]), (766, Sum.inl (9, 331)), (767, Sum.inl (6, 277)), (768, Sum.inl (11, 457)), (769, Sum.inl (2, 577)), (770, Sum.inl (3, 599)), (771, Sum.inl (2, 193)), (772, Sum.inl (7, 709)), (773, Sum.inl (9, 439)), (774, Sum.inl (5, 31)), (775, Sum.inl (8, 109))]
private lemma blkOK_30 : checkBlk 751 blk_30 = true := by rfl
private lemma blkLen_30 : blk_30.length = 25 := by rfl
private def blk_31 : List Entry := [(776, Sum.inl (21, 593)), (777, Sum.inl (5, 373)), (778, Sum.inl (3, 173)), (779, Sum.inl (6, 541)), (780, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (589, 19), (0, 0), (0, 0), (0, 0), (361, 19), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (529, 23), (0, 0), (121, 11), (0, 0), (0, 0), (0, 0), (289, 17), (0, 0), (0, 0), (0, 0), (0, 0)]), (781, Sum.inl (6, 499)), (782, Sum.inl (11, 349)), (783, Sum.inl (11, 673)), (784, Sum.inl (13, 617)), (785, Sum.inl (3, 349)), (786, Sum.inl (5, 283)), (787, Sum.inl (2, 197)), (788, Sum.inl (3, 613)), (789, Sum.inl (8, 37)), (790, Sum.inl (3, 439)), (791, Sum.inl (5, 443)), (792, Sum.inl (7, 97)), (793, Sum.inl (4, 347)), (794, Sum.inl (3, 353)), (795, Sum.inl (2, 199)), (796, Sum.inl (15, 421)), (797, Sum.inl (8, 137)), (798, Sum.inl (11, 277)), (799, Sum.inl (11, 383)), (800, Sum.inl (3, 89))]
private lemma blkOK_31 : checkBlk 776 blk_31 = true := by rfl
private lemma blkLen_31 : blk_31.length = 25 := by rfl
private def blk_32 : List Entry := [(801, Sum.inl (2, 601)), (802, Sum.inl (7, 311)), (803, Sum.inl (4, 251)), (804, Sum.inl (5, 193)), (805, Sum.inl (3, 179)), (806, Sum.inl (9, 607)), (807, Sum.inl (11, 787)), (808, Sum.inl (3, 449)), (809, Sum.inl (2, 607)), (810, Sum.inl (11, 241)), (811, Sum.inl (4, 659)), (812, Sum.inl (9, 401)), (813, Sum.inr [(1, 1), (610, 2), (0, 0), (559, 13), (748, 2), (0, 0), (448, 2), (343, 7), (0, 0), (187, 11), (598, 2), (0, 0), (178, 2), (112, 2), (0, 0), (289, 17), (256, 2), (0, 0), (268, 2), (250, 2), (0, 0), (556, 2), (667, 23), (0, 0), (160, 2), (451, 11), (0, 0), (28, 2)]), (814, Sum.inl (3, 181)), (815, Sum.inl (7, 499)), (816, Sum.inl (5, 457)), (817, Sum.inl (2, 613)), (818, Sum.inl (7, 601)), (819, Sum.inl (20, 43)), (820, Sum.inl (7, 569)), (821, Sum.inl (8, 449)), (822, Sum.inl (7, 151)), (823, Sum.inl (4, 463)), (824, Sum.inl (3, 641)), (825, Sum.inl (2, 619))]
private lemma blkOK_32 : checkBlk 801 blk_32 = true := by rfl
private lemma blkLen_32 : blk_32.length = 25 := by rfl
private def blk_33 : List Entry := [(826, Sum.inl (15, 547)), (827, Sum.inl (5, 397)), (828, Sum.inl (11, 349)), (829, Sum.inl (5, 199)), (830, Sum.inl (9, 41)), (831, Sum.inl (8, 13)), (832, Sum.inl (5, 233)), (833, Sum.inl (11, 179)), (834, Sum.inl (5, 367)), (835, Sum.inl (7, 409)), (836, Sum.inl (25, 313)), (837, Sum.inl (4, 157)), (838, Sum.inl (9, 269)), (839, Sum.inl (3, 373)), (840, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (361, 19), (0, 0), (169, 13), (0, 0), (0, 0), (0, 0), (529, 23), (0, 0), (121, 11), (0, 0), (0, 0), (0, 0), (289, 17), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]), (841, Sum.inl (2, 631)), (842, Sum.inl (7, 653)), (843, Sum.inl (2, 211)), (844, Sum.inl (5, 709)), (845, Sum.inl (17, 269)), (846, Sum.inl (5, 643)), (847, Sum.inl (4, 53)), (848, Sum.inl (13, 281)), (849, Sum.inl (8, 199)), (850, Sum.inl (11, 281))]
private lemma blkOK_33 : checkBlk 826 blk_33 = true := by rfl
private lemma blkLen_33 : blk_33.length = 25 := by rfl
private def blk_34 : List Entry := [(851, Sum.inl (11, 211)), (852, Sum.inl (5, 409)), (853, Sum.inl (7, 383)), (854, Sum.inl (11, 487)), (855, Sum.inl (7, 349)), (856, Sum.inl (3, 761)), (857, Sum.inl (2, 643)), (858, Sum.inl (5, 103)), (859, Sum.inl (3, 191)), (860, Sum.inl (7, 509)), (861, Sum.inl (16, 37)), (862, Sum.inl (3, 479)), (863, Sum.inl (22, 337)), (864, Sum.inl (11, 457)), (865, Sum.inl (3, 769)), (866, Sum.inl (9, 139)), (867, Sum.inl (4, 271)), (868, Sum.inl (3, 193)), (869, Sum.inl (4, 163)), (870, Sum.inl (11, 151)), (871, Sum.inl (10, 601)), (872, Sum.inl (3, 97)), (873, Sum.inl (13, 31)), (874, Sum.inl (11, 809)), (875, Sum.inl (3, 389))]
private lemma blkOK_34 : checkBlk 851 blk_34 = true := by rfl
private lemma blkLen_34 : blk_34.length = 25 := by rfl
private def blk_35 : List Entry := [(876, Sum.inl (7, 733)), (877, Sum.inl (5, 421)), (878, Sum.inl (3, 683)), (879, Sum.inl (5, 211)), (880, Sum.inl (7, 449)), (881, Sum.inl (2, 661)), (882, Sum.inl (11, 277)), (883, Sum.inl (11, 613)), (884, Sum.inl (5, 389)), (885, Sum.inl (13, 199)), (886, Sum.inl (3, 197)), (887, Sum.inl (4, 499)), (888, Sum.inl (11, 433)), (889, Sum.inl (4, 389)), (890, Sum.inl (7, 109)), (891, Sum.inl (2, 223)), (892, Sum.inl (9, 881)), (893, Sum.inl (3, 397)), (894, Sum.inl (5, 751)), (895, Sum.inl (3, 199)), (896, Sum.inl (13, 281)), (897, Sum.inl (2, 673)), (898, Sum.inl (3, 499)), (899, Sum.inl (4, 281)), (900, Sum.inl (7, 349))]
private lemma blkOK_35 : checkBlk 876 blk_35 = true := by rfl
private lemma blkLen_35 : blk_35.length = 25 := by rfl
private def blk_36 : List Entry := [(901, Sum.inl (7, 331)), (902, Sum.inl (3, 401)), (903, Sum.inl (8, 127)), (904, Sum.inl (13, 337)), (905, Sum.inl (13, 739)), (906, Sum.inl (7, 37)), (907, Sum.inl (2, 227)), (908, Sum.inl (3, 101)), (909, Sum.inl (11, 601)), (910, Sum.inl (3, 809)), (911, Sum.inl (18, 239)), (912, Sum.inl (5, 73)), (913, Sum.inl (13, 443)), (914, Sum.inl (9, 79)), (915, Sum.inl (2, 229)), (916, Sum.inl (3, 509)), (917, Sum.inl (8, 43)), (918, Sum.inl (5, 661)), (919, Sum.inl (8, 359)), (920, Sum.inl (3, 409)), (921, Sum.inl (2, 691)), (922, Sum.inl (13, 431)), (923, Sum.inl (6, 641)), (924, Sum.inl (5, 37)), (925, Sum.inl (9, 571))]
private lemma blkOK_36 : checkBlk 901 blk_36 = true := by rfl
private lemma blkLen_36 : blk_36.length = 25 := by rfl
private def blk_37 : List Entry := [(926, Sum.inl (3, 103)), (927, Sum.inl (13, 373)), (928, Sum.inl (9, 401)), (929, Sum.inl (5, 223)), (930, Sum.inl (7, 19)), (931, Sum.inl (2, 233)), (932, Sum.inl (13, 557)), (933, Sum.inl (7, 457)), (934, Sum.inl (13, 829)), (935, Sum.inl (7, 229)), (936, Sum.inl (5, 337)), (937, Sum.inl (6, 911)), (938, Sum.inl (5, 863)), (939, Sum.inl (5, 601)), (940, Sum.inl (11, 101)), (941, Sum.inl (4, 647)), (942, Sum.inl (5, 829)), (943, Sum.inl (4, 59)), (944, Sum.inl (9, 641)), (945, Sum.inl (2, 709)), (946, Sum.inl (5, 719)), (947, Sum.inl (3, 421)), (948, Sum.inl (17, 433)), (949, Sum.inl (3, 211)), (950, Sum.inl (3, 739))]
private lemma blkOK_37 : checkBlk 926 blk_37 = true := by rfl
private lemma blkLen_37 : blk_37.length = 25 := by rfl
private def blk_38 : List Entry := [(951, Sum.inl (13, 619)), (952, Sum.inl (5, 457)), (953, Sum.inl (6, 503)), (954, Sum.inl (5, 229)), (955, Sum.inl (2, 239)), (956, Sum.inl (11, 877)), (957, Sum.inl (8, 643)), (958, Sum.inl (11, 863)), (959, Sum.inl (24, 641)), (960, Sum.inl (13, 409)), (961, Sum.inl (23, 109)), (962, Sum.inl (3, 107)), (963, Sum.inl (2, 241)), (964, Sum.inl (3, 857)), (965, Sum.inl (4, 181)), (966, Sum.inl (5, 541)), (967, Sum.inl (13, 103)), (968, Sum.inr [(1, 1), (0, 0), (753, 3), (0, 0), (697, 17), (0, 0), (889, 7), (0, 0), (729, 3), (0, 0), (0, 0), (0, 0), (905, 5), (0, 0), (185, 5), (0, 0), (345, 3), (0, 0), (665, 5), (0, 0), (529, 23), (0, 0), (441, 3), (0, 0), (841, 29), (0, 0), (81, 3), (0, 0), (625, 5), (0, 0), (553, 7)]), (969, Sum.inl (2, 727)), (970, Sum.inl (9, 491)), (971, Sum.inl (18, 3)), (972, Sum.inl (5, 661)), (973, Sum.inl (10, 613)), (974, Sum.inl (3, 433)), (975, Sum.inl (4, 61))]
private lemma blkOK_38 : checkBlk 951 blk_38 = true := by rfl
private lemma blkLen_38 : blk_38.length = 25 := by rfl
private def blk_39 : List Entry := [(976, Sum.inl (5, 937)), (977, Sum.inl (2, 733)), (978, Sum.inl (5, 313)), (979, Sum.inl (14, 5)), (980, Sum.inl (3, 109)), (981, Sum.inl (5, 157)), (982, Sum.inl (9, 97)), (983, Sum.inl (10, 521)), (984, Sum.inl (5, 433)), (985, Sum.inl (2, 739)), (986, Sum.inl (11, 383)), (987, Sum.inl (5, 79)), (988, Sum.inl (9, 61)), (989, Sum.inl (14, 439)), (990, Sum.inl (17, 829)), (991, Sum.inl (3, 881)), (992, Sum.inl (11, 41)), (993, Sum.inl (17, 859)), (994, Sum.inl (13, 547)), (995, Sum.inl (4, 311)), (996, Sum.inl (5, 757)), (997, Sum.inl (12, 907)), (998, Sum.inl (19, 47)), (999, Sum.inl (7, 367)), (1000, Sum.inl (7, 449))]
private lemma blkOK_39 : checkBlk 976 blk_39 = true := by rfl
private lemma blkLen_39 : blk_39.length = 25 := by rfl
private def blk_40 : List Entry := [(1001, Sum.inl (2, 751)), (1002, Sum.inl (7, 409)), (1003, Sum.inl (2, 251)), (1004, Sum.inl (5, 241)), (1005, Sum.inl (4, 691)), (1006, Sum.inl (13, 881)), (1007, Sum.inl (12, 7)), (1008, Sum.inl (31, 193)), (1009, Sum.inl (2, 757)), (1010, Sum.inl (3, 449)), (1011, Sum.inl (7, 619)), (1012, Sum.inl (13, 509)), (1013, Sum.inl (6, 197)), (1014, Sum.inl (17, 607)), (1015, Sum.inl (4, 571)), (1016, Sum.inl (3, 113)), (1017, Sum.inl (13, 337)), (1018, Sum.inl (5, 733)), (1019, Sum.inl (11, 859)), (1020, Sum.inl (7, 229)), (1021, Sum.inl (3, 227)), (1022, Sum.inl (13, 127)), (1023, Sum.inl (29, 163)), (1024, Sum.inl (3, 569)), (1025, Sum.inl (2, 769))]
private lemma blkOK_40 : checkBlk 1001 blk_40 = true := by rfl
private lemma blkLen_40 : blk_40.length = 25 := by rfl
private def blk_41 : List Entry := [(1026, Sum.inl (7, 691)), (1027, Sum.inl (2, 257)), (1028, Sum.inl (3, 457)), (1029, Sum.inl (4, 193)), (1030, Sum.inl (3, 229)), (1031, Sum.inl (11, 409)), (1032, Sum.inl (7, 337)), (1033, Sum.inl (8, 113)), (1034, Sum.inl (7, 823)), (1035, Sum.inl (22, 139)), (1036, Sum.inl (5, 373)), (1037, Sum.inl (3, 461)), (1038, Sum.inl (11, 163)), (1039, Sum.inl (17, 151)), (1040, Sum.inl (3, 809)), (1041, Sum.inl (11, 499)), (1042, Sum.inl (11, 887)), (1043, Sum.inl (5, 751)), (1044, Sum.inl (5, 877)), (1045, Sum.inl (3, 929)), (1046, Sum.inl (7, 491)), (1047, Sum.inl (8, 409)), (1048, Sum.inl (3, 233)), (1049, Sum.inl (2, 787)), (1050, Sum.inl (13, 379))]
private lemma blkOK_41 : checkBlk 1026 blk_41 = true := by rfl
private lemma blkLen_41 : blk_41.length = 25 := by rfl
private def blk_42 : List Entry := [(1051, Sum.inl (2, 263)), (1052, Sum.inl (9, 13)), (1053, Sum.inl (5, 337)), (1054, Sum.inl (3, 937)), (1055, Sum.inl (9, 521)), (1056, Sum.inl (19, 313)), (1057, Sum.inl (4, 991)), (1058, Sum.inl (3, 823)), (1059, Sum.inl (4, 331)), (1060, Sum.inl (17, 1049)), (1061, Sum.inl (4, 199)), (1062, Sum.inl (7, 997)), (1063, Sum.inl (14, 461)), (1064, Sum.inl (11, 809)), (1065, Sum.inl (7, 739)), (1066, Sum.inl (11, 881)), (1067, Sum.inl (16, 521)), (1068, Sum.inl (5, 769)), (1069, Sum.inl (6, 683)), (1070, Sum.inl (9, 251)), (1071, Sum.inl (4, 67)), (1072, Sum.inl (3, 953)), (1073, Sum.inl (9, 53)), (1074, Sum.inl (5, 43)), (1075, Sum.inl (2, 269))]
private lemma blkOK_42 : checkBlk 1051 blk_42 = true := by rfl
private lemma blkLen_42 : blk_42.length = 25 := by rfl
private def blk_43 : List Entry := [(1076, Sum.inl (5, 1033)), (1077, Sum.inl (10, 937)), (1078, Sum.inl (3, 599)), (1079, Sum.inl (4, 607)), (1080, Sum.inl (11, 241)), (1081, Sum.inl (2, 811)), (1082, Sum.inl (19, 3)), (1083, Sum.inl (2, 271)), (1084, Sum.inl (3, 241)), (1085, Sum.inl (6, 211)), (1086, Sum.inl (11, 727)), (1087, Sum.inl (6, 151)), (1088, Sum.inl (7, 977)), (1089, Sum.inl (4, 1021)), (1090, Sum.inl (7, 89)), (1091, Sum.inl (10, 971)), (1092, Sum.inl (29, 757)), (1093, Sum.inl (5, 787)), (1094, Sum.inl (5, 919)), (1095, Sum.inl (11, 181)), (1096, Sum.inl (9, 433)), (1097, Sum.inl (2, 823)), (1098, Sum.inl (5, 571)), (1099, Sum.inl (3, 977)), (1100, Sum.inl (7, 449))]
private lemma blkOK_43 : checkBlk 1076 blk_43 = true := by rfl
private lemma blkLen_43 : blk_43.length = 25 := by rfl
private def blk_44 : List Entry := [(1101, Sum.inl (4, 757)), (1102, Sum.inl (13, 313)), (1103, Sum.inl (5, 353)), (1104, Sum.inl (11, 73)), (1105, Sum.inl (2, 829)), (1106, Sum.inl (9, 751)), (1107, Sum.inl (2, 277)), (1108, Sum.inl (7, 701)), (1109, Sum.inl (16, 13)), (1110, Sum.inl (11, 211)), (1111, Sum.inl (18, 1087)), (1112, Sum.inl (5, 89)), (1113, Sum.inl (4, 487)), (1114, Sum.inl (3, 619)), (1115, Sum.inl (6, 31)), (1116, Sum.inl (11, 1033)), (1117, Sum.inl (5, 983)), (1118, Sum.inl (7, 251)), (1119, Sum.inl (8, 577)), (1120, Sum.inl (9, 401)), (1121, Sum.inl (4, 1051)), (1122, Sum.inl (7, 229)), (1123, Sum.inl (2, 281)), (1124, Sum.inl (7, 757)), (1125, Sum.inl (4, 211))]
private lemma blkOK_44 : checkBlk 1101 blk_44 = true := by rfl
private lemma blkLen_44 : blk_44.length = 25 := by rfl
private def blk_45 : List Entry := [(1126, Sum.inl (7, 23)), (1127, Sum.inl (5, 541)), (1128, Sum.inl (25, 601)), (1129, Sum.inl (3, 251)), (1130, Sum.inl (17, 739)), (1131, Sum.inl (2, 283)), (1132, Sum.inl (5, 317)), (1133, Sum.inl (19, 929)), (1134, Sum.inl (5, 499)), (1135, Sum.inl (3, 1009)), (1136, Sum.inl (5, 409)), (1137, Sum.inl (2, 853)), (1138, Sum.inl (7, 929)), (1139, Sum.inl (8, 89)), (1140, Sum.inl (7, 349)), (1141, Sum.inl (15, 71)), (1142, Sum.inl (3, 127)), (1143, Sum.inl (4, 643)), (1144, Sum.inl (9, 113)), (1145, Sum.inl (2, 859)), (1146, Sum.inl (7, 421)), (1147, Sum.inl (8, 233)), (1148, Sum.inl (11, 389)), (1149, Sum.inl (11, 19)), (1150, Sum.inl (9, 71))]
private lemma blkOK_45 : checkBlk 1126 blk_45 = true := by rfl
private lemma blkLen_45 : blk_45.length = 25 := by rfl
private def blk_46 : List Entry := [(1151, Sum.inl (7, 47)), (1152, Sum.inl (11, 457)), (1153, Sum.inl (15, 41)), (1154, Sum.inl (5, 277)), (1155, Sum.inl (8, 379)), (1156, Sum.inl (3, 257)), (1157, Sum.inl (16, 809)), (1158, Sum.inl (5, 139)), (1159, Sum.inl (8, 163)), (1160, Sum.inl (9, 401)), (1161, Sum.inl (7, 853)), (1162, Sum.inl (3, 1033)), (1163, Sum.inl (20, 503)), (1164, Sum.inl (7, 1069)), (1165, Sum.inl (11, 751)), (1166, Sum.inl (3, 907)), (1167, Sum.inl (4, 73)), (1168, Sum.inl (13, 857)), (1169, Sum.inl (2, 877)), (1170, Sum.inl (17, 919)), (1171, Sum.inl (2, 293)), (1172, Sum.inl (3, 521)), (1173, Sum.inl (10, 739)), (1174, Sum.inl (5, 47)), (1175, Sum.inl (4, 661))]
private lemma blkOK_46 : checkBlk 1151 blk_46 = true := by rfl
private lemma blkLen_46 : blk_46.length = 25 := by rfl
private def blk_47 : List Entry := [(1176, Sum.inl (5, 1129)), (1177, Sum.inl (2, 883)), (1178, Sum.inl (3, 131)), (1179, Sum.inl (5, 283)), (1180, Sum.inl (3, 1049)), (1181, Sum.inl (11, 937)), (1182, Sum.inl (5, 331)), (1183, Sum.inl (3, 263)), (1184, Sum.inl (5, 521)), (1185, Sum.inl (7, 919)), (1186, Sum.inl (3, 659)), (1187, Sum.inl (8, 983)), (1188, Sum.inl (5, 1093)), (1189, Sum.inl (4, 223)), (1190, Sum.inl (9, 191)), (1191, Sum.inl (14, 79)), (1192, Sum.inl (5, 1049)), (1193, Sum.inl (5, 859)), (1194, Sum.inl (7, 463)), (1195, Sum.inl (4, 971)), (1196, Sum.inl (11, 257)), (1197, Sum.inl (4, 823)), (1198, Sum.inl (21, 853)), (1199, Sum.inl (6, 433)), (1200, Sum.inl (13, 1129))]
private lemma blkOK_47 : checkBlk 1176 blk_47 = true := by rfl
private lemma blkLen_47 : blk_47.length = 25 := by rfl
private def blk_48 : List Entry := [(1201, Sum.inl (5, 1153)), (1202, Sum.inl (5, 577)), (1203, Sum.inl (10, 397)), (1204, Sum.inl (9, 877)), (1205, Sum.inl (8, 659)), (1206, Sum.inl (5, 193)), (1207, Sum.inl (7, 739)), (1208, Sum.inl (7, 641)), (1209, Sum.inl (2, 907)), (1210, Sum.inl (3, 269)), (1211, Sum.inl (10, 109)), (1212, Sum.inl (5, 97)), (1213, Sum.inl (11, 401)), (1214, Sum.inl (7, 223)), (1215, Sum.inl (8, 19)), (1216, Sum.inl (9, 1201)), (1217, Sum.inl (3, 541)), (1218, Sum.inl (5, 877)), (1219, Sum.inl (3, 271)), (1220, Sum.inl (9, 241)), (1221, Sum.inl (4, 229)), (1222, Sum.inl (7, 823)), (1223, Sum.inl (9, 151)), (1224, Sum.inl (29, 457)), (1225, Sum.inl (2, 919))]
private lemma blkOK_48 : checkBlk 1201 blk_48 = true := by rfl
private lemma blkLen_48 : blk_48.length = 25 := by rfl
private def blk_49 : List Entry := [(1226, Sum.inl (7, 1201)), (1227, Sum.inl (2, 307)), (1228, Sum.inl (7, 401)), (1229, Sum.inl (6, 239)), (1230, Sum.inl (11, 61)), (1231, Sum.inl (5, 197)), (1232, Sum.inl (3, 137)), (1233, Sum.inl (7, 151)), (1234, Sum.inl (3, 1097)), (1235, Sum.inl (7, 1109)), (1236, Sum.inl (7, 1009)), (1237, Sum.inl (7, 101)), (1238, Sum.inl (7, 379)), (1239, Sum.inl (20, 127)), (1240, Sum.inl (11, 41)), (1241, Sum.inl (14, 19)), (1242, Sum.inl (5, 1093)), (1243, Sum.inl (2, 311)), (1244, Sum.inl (7, 457)), (1245, Sum.inl (22, 409)), (1246, Sum.inl (3, 277)), (1247, Sum.inl (7, 509)), (1248, Sum.inl (7, 433)), (1249, Sum.inl (2, 937)), (1250, Sum.inl (3, 139))]
private lemma blkOK_49 : checkBlk 1226 blk_49 = true := by rfl
private lemma blkLen_49 : blk_49.length = 25 := by rfl
private def blk_50 : List Entry := [(1251, Sum.inl (2, 313)), (1252, Sum.inl (5, 601)), (1253, Sum.inl (3, 557)), (1254, Sum.inl (7, 691)), (1255, Sum.inl (9, 31)), (1256, Sum.inl (3, 977)), (1257, Sum.inl (23, 499)), (1258, Sum.inl (5, 151)), (1259, Sum.inl (12, 953)), (1260, Sum.inl (17, 109)), (1261, Sum.inl (11, 1063)), (1262, Sum.inl (5, 101)), (1263, Sum.inl (4, 79)), (1264, Sum.inl (3, 281)), (1265, Sum.inl (8, 929)), (1266, Sum.inl (5, 709)), (1267, Sum.inl (2, 317)), (1268, Sum.inl (7, 1061)), (1269, Sum.inl (19, 1153)), (1270, Sum.inl (3, 1129)), (1271, Sum.inl (10, 877)), (1272, Sum.inl (13, 1129)), (1273, Sum.inl (3, 283)), (1274, Sum.inl (3, 991)), (1275, Sum.inl (7, 1249))]
private lemma blkOK_50 : checkBlk 1251 blk_50 = true := by rfl
private lemma blkLen_50 : blk_50.length = 25 := by rfl
private def blk_51 : List Entry := [(1276, Sum.inl (3, 709)), (1277, Sum.inl (5, 613)), (1278, Sum.inl (5, 409)), (1279, Sum.inl (5, 307)), (1280, Sum.inl (3, 569)), (1281, Sum.inl (4, 1201)), (1282, Sum.inl (5, 359)), (1283, Sum.inl (4, 401)), (1284, Sum.inl (7, 1153)), (1285, Sum.inl (4, 241)), (1286, Sum.inl (5, 463)), (1287, Sum.inl (5, 103)), (1288, Sum.inl (9, 1129)), (1289, Sum.inl (2, 967)), (1290, Sum.inl (7, 79)), (1291, Sum.inl (4, 1049)), (1292, Sum.inl (15, 557)), (1293, Sum.inl (11, 919)), (1294, Sum.inl (3, 719)), (1295, Sum.inl (13, 659)), (1296, Sum.inl (17, 1009)), (1297, Sum.inl (3, 1153)), (1298, Sum.inl (3, 577)), (1299, Sum.inl (8, 751)), (1300, Sum.inl (11, 881))]
private lemma blkOK_51 : checkBlk 1276 blk_51 = true := by rfl
private lemma blkLen_51 : blk_51.length = 25 := by rfl
private def blk_52 : List Entry := [(1301, Sum.inl (5, 1249)), (1302, Sum.inl (11, 1033)), (1303, Sum.inl (4, 733)), (1304, Sum.inl (5, 313)), (1305, Sum.inl (4, 571)), (1306, Sum.inl (15, 1039)), (1307, Sum.inl (8, 919)), (1308, Sum.inl (5, 157)), (1309, Sum.inl (13, 883)), (1310, Sum.inl (3, 1019)), (1311, Sum.inl (17, 499)), (1312, Sum.inl (7, 241)), (1313, Sum.inl (4, 1231)), (1314, Sum.inl (11, 619)), (1315, Sum.inl (16, 601)), (1316, Sum.inl (11, 1229)), (1317, Sum.inl (10, 619)), (1318, Sum.inl (3, 293)), (1319, Sum.inl (10, 277)), (1320, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (889, 7), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (289, 17), (0, 0), (0, 0), (0, 0), (169, 13), (0, 0), (841, 29), (0, 0), (0, 0), (0, 0), (529, 23), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (361, 19), (0, 0), (1081, 23), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]), (1321, Sum.inl (2, 991)), (1322, Sum.inl (9, 457)), (1323, Sum.inl (2, 331)), (1324, Sum.inl (5, 53)), (1325, Sum.inl (4, 911))]
private lemma blkOK_52 : checkBlk 1301 blk_52 = true := by rfl
private lemma blkLen_52 : blk_52.length = 25 := by rfl
private def blk_53 : List Entry := [(1326, Sum.inl (7, 433)), (1327, Sum.inl (4, 83)), (1328, Sum.inl (3, 1033)), (1329, Sum.inl (2, 997)), (1330, Sum.inl (3, 739)), (1331, Sum.inl (6, 37)), (1332, Sum.inl (5, 373)), (1333, Sum.inl (11, 661)), (1334, Sum.inl (3, 593)), (1335, Sum.inl (4, 751)), (1336, Sum.inl (7, 409)), (1337, Sum.inl (5, 107)), (1338, Sum.inl (5, 1231)), (1339, Sum.inl (5, 857)), (1340, Sum.inl (3, 149)), (1341, Sum.inl (5, 751)), (1342, Sum.inl (3, 1193)), (1343, Sum.inl (5, 967)), (1344, Sum.inl (5, 1129)), (1345, Sum.inl (2, 1009)), (1346, Sum.inl (7, 467)), (1347, Sum.inl (2, 337)), (1348, Sum.inl (5, 701)), (1349, Sum.inl (7, 881)), (1350, Sum.inl (17, 1009))]
private lemma blkOK_53 : checkBlk 1326 blk_53 = true := by rfl
private lemma blkLen_53 : blk_53.length = 25 := by rfl
private def blk_54 : List Entry := [(1351, Sum.inl (3, 1201)), (1352, Sum.inl (3, 601)), (1353, Sum.inl (5, 433)), (1354, Sum.inl (7, 829)), (1355, Sum.inl (6, 941)), (1356, Sum.inl (13, 337)), (1357, Sum.inl (7, 997)), (1358, Sum.inl (3, 151)), (1359, Sum.inl (10, 829)), (1360, Sum.inl (7, 1249)), (1361, Sum.inl (2, 1021)), (1362, Sum.inl (5, 109)), (1363, Sum.inl (11, 383)), (1364, Sum.inl (3, 1061)), (1365, Sum.inl (29, 211)), (1366, Sum.inl (13, 97)), (1367, Sum.inl (4, 769)), (1368, Sum.inl (7, 1033)), (1369, Sum.inl (3, 1217)), (1370, Sum.inl (21, 991)), (1371, Sum.inl (14, 7)), (1372, Sum.inl (13, 617)), (1373, Sum.inl (16, 59)), (1374, Sum.inl (7, 673)), (1375, Sum.inl (6, 191))]
private lemma blkOK_54 : checkBlk 1351 blk_54 = true := by rfl
private lemma blkLen_54 : blk_54.length = 25 := by rfl
private def blk_55 : List Entry := [(1376, Sum.inl (5, 1321)), (1377, Sum.inl (2, 1033)), (1378, Sum.inl (9, 1361)), (1379, Sum.inl (3, 613)), (1380, Sum.inl (31, 1021)), (1381, Sum.inl (3, 307)), (1382, Sum.inl (15, 43)), (1383, Sum.inl (7, 1129)), (1384, Sum.inl (3, 769)), (1385, Sum.inl (2, 1039)), (1386, Sum.inl (5, 499)), (1387, Sum.inl (2, 347)), (1388, Sum.inl (3, 617)), (1389, Sum.inl (14, 163)), (1390, Sum.inl (17, 1289)), (1391, Sum.inl (11, 23)), (1392, Sum.inl (13, 313)), (1393, Sum.inl (10, 599)), (1394, Sum.inl (5, 1171)), (1395, Sum.inl (2, 349)), (1396, Sum.inl (5, 1061)), (1397, Sum.inl (16, 191)), (1398, Sum.inl (5, 727)), (1399, Sum.inl (3, 311)), (1400, Sum.inl (17, 809))]
private lemma blkOK_55 : checkBlk 1376 blk_55 = true := by rfl
private lemma blkLen_55 : blk_55.length = 25 := by rfl
private def blk_56 : List Entry := [(1401, Sum.inl (2, 1051)), (1402, Sum.inl (5, 673)), (1403, Sum.inl (5, 449)), (1404, Sum.inl (5, 337)), (1405, Sum.inl (3, 1249)), (1406, Sum.inl (7, 1033)), (1407, Sum.inl (11, 907)), (1408, Sum.inl (3, 313)), (1409, Sum.inl (4, 1321)), (1410, Sum.inl (11, 571)), (1411, Sum.inl (2, 353)), (1412, Sum.inl (3, 157)), (1413, Sum.inl (11, 1051)), (1414, Sum.inl (13, 1163)), (1415, Sum.inl (8, 199)), (1416, Sum.inl (11, 433)), (1417, Sum.inl (2, 1063)), (1418, Sum.inl (3, 1103)), (1419, Sum.inl (4, 1153)), (1420, Sum.inl (7, 29)), (1421, Sum.inl (4, 977)), (1422, Sum.inl (5, 967)), (1423, Sum.inl (4, 89)), (1424, Sum.inl (17, 1153)), (1425, Sum.inl (2, 1069))]
private lemma blkOK_56 : checkBlk 1401 blk_56 = true := by rfl
private lemma blkLen_56 : blk_56.length = 25 := by rfl
private def blk_57 : List Entry := [(1426, Sum.inl (3, 317)), (1427, Sum.inl (6, 991)), (1428, Sum.inl (5, 457)), (1429, Sum.inl (8, 67)), (1430, Sum.inl (7, 1109)), (1431, Sum.inl (5, 229)), (1432, Sum.inl (5, 401)), (1433, Sum.inl (10, 43)), (1434, Sum.inl (5, 631)), (1435, Sum.inl (2, 359)), (1436, Sum.inl (3, 1117)), (1437, Sum.inl (16, 421)), (1438, Sum.inl (9, 1367)), (1439, Sum.inl (14, 859)), (1440, Sum.inl (11, 1321)), (1441, Sum.inl (7, 647)), (1442, Sum.inl (3, 641)), (1443, Sum.inl (5, 1039)), (1444, Sum.inl (5, 1213)), (1445, Sum.inl (4, 271)), (1446, Sum.inl (29, 337)), (1447, Sum.inl (13, 137)), (1448, Sum.inl (7, 857)), (1449, Sum.inl (2, 1087)), (1450, Sum.inl (3, 1289))]
private lemma blkOK_57 : checkBlk 1426 blk_57 = true := by rfl
private lemma blkLen_57 : blk_57.length = 25 := by rfl
private def blk_58 : List Entry := [(1451, Sum.inl (9, 1039)), (1452, Sum.inl (13, 421)), (1453, Sum.inl (8, 613)), (1454, Sum.inl (5, 349)), (1455, Sum.inl (7, 1069)), (1456, Sum.inl (3, 809)), (1457, Sum.inl (2, 1093)), (1458, Sum.inl (11, 241)), (1459, Sum.inl (3, 1297)), (1460, Sum.inl (7, 149)), (1461, Sum.inl (19, 1117)), (1462, Sum.inl (7, 1283)), (1463, Sum.inl (4, 823)), (1464, Sum.inl (5, 937)), (1465, Sum.inl (4, 641)), (1466, Sum.inl (3, 163)), (1467, Sum.inl (2, 367)), (1468, Sum.inl (17, 1021)), (1469, Sum.inl (3, 653)), (1470, Sum.inl (11, 571)), (1471, Sum.inl (8, 23)), (1472, Sum.inl (11, 73)), (1473, Sum.inl (4, 1381)), (1474, Sum.inl (5, 59)), (1475, Sum.inl (4, 461))]
private lemma blkOK_58 : checkBlk 1451 blk_58 = true := by rfl
private lemma blkLen_58 : blk_58.length = 25 := by rfl
private def blk_59 : List Entry := [(1476, Sum.inl (7, 241)), (1477, Sum.inl (4, 277)), (1478, Sum.inl (7, 181)), (1479, Sum.inl (20, 1039)), (1480, Sum.inl (11, 1321)), (1481, Sum.inl (17, 41)), (1482, Sum.inl (23, 367)), (1483, Sum.inl (24, 569)), (1484, Sum.inl (5, 653)), (1485, Sum.inl (4, 1021)), (1486, Sum.inl (3, 1321)), (1487, Sum.inl (3, 661)), (1488, Sum.inl (7, 577)), (1489, Sum.inl (2, 1117)), (1490, Sum.inl (11, 431)), (1491, Sum.inl (2, 373)), (1492, Sum.inl (3, 829)), (1493, Sum.inl (12, 197)), (1494, Sum.inl (7, 61)), (1495, Sum.inl (17, 269)), (1496, Sum.inl (7, 977)), (1497, Sum.inl (2, 1123)), (1498, Sum.inl (9, 37)), (1499, Sum.inl (11, 223)), (1500, Sum.inl (13, 1429))]
private lemma blkOK_59 : checkBlk 1476 blk_59 = true := by rfl
private lemma blkLen_59 : blk_59.length = 25 := by rfl
private def blk_60 : List Entry := [(1501, Sum.inl (7, 919)), (1502, Sum.inl (3, 167)), (1503, Sum.inl (16, 1321)), (1504, Sum.inl (13, 89)), (1505, Sum.inl (2, 1129)), (1506, Sum.inl (5, 241)), (1507, Sum.inl (10, 859)), (1508, Sum.inl (5, 181)), (1509, Sum.inl (4, 283)), (1510, Sum.inl (3, 839)), (1511, Sum.inl (14, 1087)), (1512, Sum.inl (23, 1129)), (1513, Sum.inl (6, 1471)), (1514, Sum.inl (3, 673)), (1515, Sum.inl (2, 379)), (1516, Sum.inl (3, 337)), (1517, Sum.inl (33, 599)), (1518, Sum.inl (5, 1093)), (1519, Sum.inl (6, 211)), (1520, Sum.inl (7, 1489)), (1521, Sum.inl (8, 1117)), (1522, Sum.inl (11, 239)), (1523, Sum.inl (3, 677)), (1524, Sum.inl (5, 61)), (1525, Sum.inl (13, 379))]
private lemma blkOK_60 : checkBlk 1501 blk_60 = true := by rfl
private lemma blkLen_60 : blk_60.length = 25 := by rfl
private def blk_61 : List Entry := [(1526, Sum.inl (3, 1187)), (1527, Sum.inl (4, 859)), (1528, Sum.inl (19, 673)), (1529, Sum.inl (5, 367)), (1530, Sum.inl (7, 1249)), (1531, Sum.inl (2, 383)), (1532, Sum.inl (9, 1097)), (1533, Sum.inl (13, 127)), (1534, Sum.inl (9, 1231)), (1535, Sum.inl (11, 1091)), (1536, Sum.inl (11, 457)), (1537, Sum.inl (2, 1153)), (1538, Sum.inl (9, 19)), (1539, Sum.inl (7, 691)), (1540, Sum.inl (17, 389)), (1541, Sum.inl (5, 863)), (1542, Sum.inl (13, 73)), (1543, Sum.inl (21, 7)), (1544, Sum.inl (3, 1201)), (1545, Sum.inl (7, 1009)), (1546, Sum.inl (3, 859)), (1547, Sum.inl (6, 43)), (1548, Sum.inl (7, 853)), (1549, Sum.inl (12, 1151)), (1550, Sum.inl (9, 421))]
private lemma blkOK_61 : checkBlk 1526 blk_61 = true := by rfl
private lemma blkLen_61 : blk_61.length = 25 := by rfl
private def blk_62 : List Entry := [(1551, Sum.inl (4, 97)), (1552, Sum.inl (19, 1049)), (1553, Sum.inl (9, 997)), (1554, Sum.inl (5, 373)), (1555, Sum.inl (2, 389)), (1556, Sum.inl (3, 173)), (1557, Sum.inl (8, 73)), (1558, Sum.inl (15, 367)), (1559, Sum.inl (4, 877)), (1560, Sum.inl (29, 601)), (1561, Sum.inl (2, 1171)), (1562, Sum.inl (7, 1307)), (1563, Sum.inl (13, 37)), (1564, Sum.inl (7, 1181)), (1565, Sum.inl (8, 269)), (1566, Sum.inl (5, 877)), (1567, Sum.inl (9, 503)), (1568, Sum.inl (5, 1129)), (1569, Sum.inl (4, 1471)), (1570, Sum.inl (3, 349)), (1571, Sum.inl (4, 491)), (1572, Sum.inl (5, 1069)), (1573, Sum.inl (8, 467)), (1574, Sum.inl (7, 257)), (1575, Sum.inl (8, 1009))]
private lemma blkOK_62 : checkBlk 1551 blk_62 = true := by rfl
private lemma blkLen_62 : blk_62.length = 25 := by rfl
private def blk_63 : List Entry := [(1576, Sum.inl (7, 193)), (1577, Sum.inl (3, 701)), (1578, Sum.inl (11, 313)), (1579, Sum.inl (4, 1283)), (1580, Sum.inl (3, 1229)), (1581, Sum.inl (4, 1087)), (1582, Sum.inl (5, 443)), (1583, Sum.inl (10, 839)), (1584, Sum.inl (7, 97)), (1585, Sum.inl (3, 1409)), (1586, Sum.inl (5, 571)), (1587, Sum.inl (2, 397)), (1588, Sum.inl (3, 353)), (1589, Sum.inl (15, 113)), (1590, Sum.inl (13, 1129)), (1591, Sum.inl (13, 659)), (1592, Sum.inl (15, 1217)), (1593, Sum.inl (11, 79)), (1594, Sum.inl (15, 503)), (1595, Sum.inl (3, 709)), (1596, Sum.inl (5, 1213)), (1597, Sum.inl (9, 1459)), (1598, Sum.inl (9, 1381)), (1599, Sum.inl (22, 1153)), (1600, Sum.inl (11, 1481))]
private lemma blkOK_63 : checkBlk 1576 blk_63 = true := by rfl
private lemma blkLen_63 : blk_63.length = 25 := by rfl
private def blk_64 : List Entry := [(1601, Sum.inl (2, 1201)), (1602, Sum.inl (5, 769)), (1603, Sum.inl (2, 401)), (1604, Sum.inl (13, 541)), (1605, Sum.inl (8, 1279)), (1606, Sum.inl (5, 257)), (1607, Sum.inl (14, 41)), (1608, Sum.inl (5, 193)), (1609, Sum.inl (11, 1117)), (1610, Sum.inl (3, 179)), (1611, Sum.inl (13, 877)), (1612, Sum.inl (3, 1433)), (1613, Sum.inl (4, 1109)), (1614, Sum.inl (5, 1033)), (1615, Sum.inl (3, 359)), (1616, Sum.inl (9, 1217)), (1617, Sum.inl (2, 1213)), (1618, Sum.inl (17, 823)), (1619, Sum.inl (13, 479)), (1620, Sum.inl (11, 241)), (1621, Sum.inl (7, 397)), (1622, Sum.inl (5, 1103)), (1623, Sum.inl (10, 211)), (1624, Sum.inl (9, 401)), (1625, Sum.inl (7, 199))]
private lemma blkOK_64 : checkBlk 1601 blk_64 = true := by rfl
private lemma blkLen_64 : blk_64.length = 25 := by rfl
private def blk_65 : List Entry := [(1626, Sum.inl (13, 991)), (1627, Sum.inl (18, 929)), (1628, Sum.inl (3, 181)), (1629, Sum.inl (11, 727)), (1630, Sum.inl (7, 499)), (1631, Sum.inl (9, 443)), (1632, Sum.inl (5, 457)), (1633, Sum.inl (4, 1531)), (1634, Sum.inl (5, 719)), (1635, Sum.inl (2, 409)), (1636, Sum.inl (7, 601)), (1637, Sum.inl (4, 307)), (1638, Sum.inl (11, 907)), (1639, Sum.inl (5, 1049)), (1640, Sum.inl (7, 569)), (1641, Sum.inl (2, 1231)), (1642, Sum.inl (9, 223)), (1643, Sum.inl (16, 1213)), (1644, Sum.inl (5, 1381)), (1645, Sum.inl (6, 1051)), (1646, Sum.inl (7, 907)), (1647, Sum.inl (4, 103)), (1648, Sum.inl (5, 857)), (1649, Sum.inl (2, 1237)), (1650, Sum.inl (7, 1549))]
private lemma blkOK_65 : checkBlk 1626 blk_65 = true := by rfl
private lemma blkLen_65 : blk_65.length = 25 := by rfl
private def blk_66 : List Entry := [(1651, Sum.inl (3, 367)), (1652, Sum.inl (9, 877)), (1653, Sum.inl (13, 313)), (1654, Sum.inl (3, 919)), (1655, Sum.inl (11, 1231)), (1656, Sum.inl (25, 673)), (1657, Sum.inl (17, 1571)), (1658, Sum.inl (5, 199)), (1659, Sum.inl (8, 337)), (1660, Sum.inl (9, 41)), (1661, Sum.inl (15, 251)), (1662, Sum.inl (19, 709)), (1663, Sum.inl (19, 691)), (1664, Sum.inl (11, 1609)), (1665, Sum.inl (2, 1249)), (1666, Sum.inl (3, 1481)), (1667, Sum.inl (4, 521)), (1668, Sum.inl (5, 1201)), (1669, Sum.inl (4, 313)), (1670, Sum.inl (7, 409)), (1671, Sum.inl (10, 1153)), (1672, Sum.inl (3, 929)), (1673, Sum.inl (6, 883)), (1674, Sum.inl (5, 67)), (1675, Sum.inl (2, 419))]
private lemma blkOK_66 : checkBlk 1651 blk_66 = true := by rfl
private lemma blkLen_66 : blk_66.length = 25 := by rfl
private def blk_67 : List Entry := [(1676, Sum.inl (5, 1609)), (1677, Sum.inl (4, 1153)), (1678, Sum.inl (3, 373)), (1679, Sum.inl (9, 1451)), (1680, Sum.inl (31, 1201)), (1681, Sum.inl (5, 269)), (1682, Sum.inl (7, 103)), (1683, Sum.inl (2, 421)), (1684, Sum.inl (7, 653)), (1685, Sum.inl (6, 1451)), (1686, Sum.inl (5, 607)), (1687, Sum.inl (8, 659)), (1688, Sum.inl (5, 1553)), (1689, Sum.inl (4, 739)), (1690, Sum.inl (9, 1231)), (1691, Sum.inl (5, 947)), (1692, Sum.inl (5, 1489)), (1693, Sum.inl (14, 1097)), (1694, Sum.inl (5, 1423)), (1695, Sum.inl (17, 739)), (1696, Sum.inl (5, 1289)), (1697, Sum.inl (7, 1039)), (1698, Sum.inl (5, 883)), (1699, Sum.inl (10, 17)), (1700, Sum.inl (7, 1249))]
private lemma blkOK_67 : checkBlk 1676 blk_67 = true := by rfl
private lemma blkLen_67 : blk_67.length = 25 := by rfl
private def blk_68 : List Entry := [(1701, Sum.inl (13, 463)), (1702, Sum.inl (7, 1181)), (1703, Sum.inl (3, 757)), (1704, Sum.inl (5, 409)), (1705, Sum.inl (2, 1279)), (1706, Sum.inl (3, 1327)), (1707, Sum.inl (8, 1627)), (1708, Sum.inl (17, 1117)), (1709, Sum.inl (9, 211)), (1710, Sum.inl (7, 349)), (1711, Sum.inl (4, 107)), (1712, Sum.inl (3, 761)), (1713, Sum.inl (11, 991)), (1714, Sum.inl (5, 1097)), (1715, Sum.inr [(1, 1), (429, 3), (1334, 2), (536, 2), (0, 0), (1191, 3), (0, 0), (134, 2), (1101, 3), (0, 0), (326, 2), (1584, 2), (274, 2), (0, 0), (0, 0), (891, 3), (1264, 2), (704, 2), (1696, 2), (0, 0), (0, 0), (939, 3), (1514, 2), (396, 2), (0, 0), (926, 2), (694, 2), (0, 0), (1611, 3), (0, 0), (116, 2), (1509, 3), (989, 23), (316, 2), (0, 0), (176, 2), (114, 2), (424, 2), (221, 13), (0, 0), (1261, 13)]), (1716, Sum.inl (17, 1621)), (1717, Sum.inl (5, 1511)), (1718, Sum.inl (3, 191)), (1719, Sum.inl (4, 967)), (1720, Sum.inl (23, 569)), (1721, Sum.inl (2, 1291)), (1722, Sum.inl (5, 1171)), (1723, Sum.inl (2, 431)), (1724, Sum.inl (9, 149)), (1725, Sum.inl (7, 1549))]
private lemma blkOK_68 : checkBlk 1701 blk_68 = true := by rfl
private lemma blkLen_68 : blk_68.length = 25 := by rfl
private def blk_69 : List Entry := [(1726, Sum.inl (5, 1657)), (1727, Sum.inl (5, 829)), (1728, Sum.inl (11, 457)), (1729, Sum.inl (2, 1297)), (1730, Sum.inl (3, 769)), (1731, Sum.inl (2, 433)), (1732, Sum.inl (13, 41)), (1733, Sum.inl (6, 337)), (1734, Sum.inl (11, 43)), (1735, Sum.inl (6, 241)), (1736, Sum.inl (3, 193)), (1737, Sum.inl (2, 1303)), (1738, Sum.inl (9, 751)), (1739, Sum.inl (3, 773)), (1740, Sum.inl (7, 1669)), (1741, Sum.inl (9, 43)), (1742, Sum.inl (7, 1031)), (1743, Sum.inl (4, 109)), (1744, Sum.inl (21, 1657)), (1745, Sum.inl (8, 409)), (1746, Sum.inl (5, 1327)), (1747, Sum.inl (3, 1553)), (1748, Sum.inl (11, 809)), (1749, Sum.inl (20, 223)), (1750, Sum.inl (3, 389))]
private lemma blkOK_69 : checkBlk 1726 blk_69 = true := by rfl
private lemma blkLen_69 : blk_69.length = 25 := by rfl
private def blk_70 : List Entry := [(1751, Sum.inl (13, 373)), (1752, Sum.inl (7, 1609)), (1753, Sum.inl (15, 1231)), (1754, Sum.inl (5, 421)), (1755, Sum.inl (2, 439)), (1756, Sum.inl (5, 281)), (1757, Sum.inl (27, 617)), (1758, Sum.inl (5, 211)), (1759, Sum.inl (7, 359)), (1760, Sum.inl (19, 1721)), (1761, Sum.inl (2, 1321)), (1762, Sum.inl (11, 233)), (1763, Sum.inl (22, 907)), (1764, Sum.inl (5, 1129)), (1765, Sum.inl (4, 331)), (1766, Sum.inl (9, 1657)), (1767, Sum.inl (7, 577)), (1768, Sum.inl (7, 433)), (1769, Sum.inl (2, 1327)), (1770, Sum.inl (13, 199)), (1771, Sum.inl (2, 443)), (1772, Sum.inl (3, 197)), (1773, Sum.inl (10, 1117)), (1774, Sum.inl (5, 71)), (1775, Sum.inl (6, 641))]
private lemma blkOK_70 : checkBlk 1751 blk_70 = true := by rfl
private lemma blkLen_70 : blk_70.length = 25 := by rfl
private def blk_71 : List Entry := [(1776, Sum.inl (11, 1321)), (1777, Sum.inl (5, 853)), (1778, Sum.inl (5, 569)), (1779, Sum.inl (8, 139)), (1780, Sum.inl (7, 109)), (1781, Sum.inl (20, 797)), (1782, Sum.inl (5, 499)), (1783, Sum.inl (16, 397)), (1784, Sum.inl (9, 881)), (1785, Sum.inl (26, 1381)), (1786, Sum.inl (3, 397)), (1787, Sum.inl (9, 353)), (1788, Sum.inl (7, 73)), (1789, Sum.inl (12, 733)), (1790, Sum.inl (3, 199)), (1791, Sum.inl (16, 7)), (1792, Sum.inl (11, 1481)), (1793, Sum.inl (3, 797)), (1794, Sum.inl (11, 1453)), (1795, Sum.inl (2, 449)), (1796, Sum.inl (7, 953)), (1797, Sum.inl (4, 337)), (1798, Sum.inl (7, 1321)), (1799, Sum.inl (22, 197)), (1800, Sum.inl (7, 1249))]
private lemma blkOK_71 : checkBlk 1776 blk_71 = true := by rfl
private lemma blkLen_71 : blk_71.length = 25 := by rfl
private def blk_72 : List Entry := [(1801, Sum.inl (3, 1601)), (1802, Sum.inl (7, 331)), (1803, Sum.inl (5, 577)), (1804, Sum.inl (3, 401)), (1805, Sum.inl (13, 769)), (1806, Sum.inl (19, 1801)), (1807, Sum.inl (4, 113)), (1808, Sum.inl (19, 601)), (1809, Sum.inl (10, 199)), (1810, Sum.inl (3, 1609)), (1811, Sum.inl (10, 163)), (1812, Sum.inl (7, 37)), (1813, Sum.inl (16, 1381)), (1814, Sum.inl (7, 1777)), (1815, Sum.inl (4, 1021)), (1816, Sum.inl (3, 1009)), (1817, Sum.inl (8, 653)), (1818, Sum.inl (7, 1447)), (1819, Sum.inl (6, 859)), (1820, Sum.inl (3, 809)), (1821, Sum.inl (7, 223)), (1822, Sum.inl (11, 1039)), (1823, Sum.inl (7, 1637)), (1824, Sum.inl (5, 73)), (1825, Sum.inl (7, 149))]
private lemma blkOK_72 : checkBlk 1801 blk_72 = true := by rfl
private lemma blkLen_72 : blk_72.length = 25 := by rfl
private def blk_73 : List Entry := [(1826, Sum.inl (5, 1753)), (1827, Sum.inl (2, 457)), (1828, Sum.inl (19, 1033)), (1829, Sum.inl (5, 439)), (1830, Sum.inl (7, 859)), (1831, Sum.inl (5, 293)), (1832, Sum.inl (7, 673)), (1833, Sum.inl (7, 823)), (1834, Sum.inl (3, 1019)), (1835, Sum.inl (13, 1759)), (1836, Sum.inl (5, 661)), (1837, Sum.inl (16, 653)), (1838, Sum.inl (21, 1217)), (1839, Sum.inl (7, 1201)), (1840, Sum.inl (3, 409)), (1841, Sum.inl (2, 1381)), (1842, Sum.inl (5, 1621)), (1843, Sum.inl (2, 461)), (1844, Sum.inl (5, 1549)), (1845, Sum.inl (8, 1009)), (1846, Sum.inl (7, 1733)), (1847, Sum.inl (3, 821)), (1848, Sum.inr [(1, 1), (0, 0), (0, 0), (0, 0), (961, 31), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1345, 5), (0, 0), (0, 0), (0, 0), (697, 17), (0, 0), (1633, 23), (0, 0), (0, 0), (0, 0), (793, 13), (0, 0), (1369, 37), (0, 0), (0, 0), (0, 0), (1681, 41), (0, 0), (25, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (625, 5), (0, 0), (0, 0), (0, 0), (841, 29), (0, 0)])]
private lemma blkOK_73 : checkBlk 1826 blk_73 = true := by rfl
private lemma blkLen_73 : blk_73.length = 23 := by rfl

private lemma blkGroup_0 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 500) :
    (¬ ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 21, 24, 28, 30, 32, 39, 40, 48, 50, 56,
        60, 63, 70, 72, 80, 88, 102, 110, 112, 120, 126, 156, 168, 204, 213, 220, 232, 240, 252,
        272, 273, 280, 312, 372, 378, 408, 520, 527, 546, 760, 765, 780, 813, 840, 968, 1320,
        1715, 1848} : Set ℕ) := by
  by_cases h_0 : n ≤ 25
  · exact checkBlk_sound blk_0 1 n (by omega) (by omega) (by rw [blkLen_0]; omega) blkOK_0
  by_cases h_1 : n ≤ 50
  · exact checkBlk_sound blk_1 26 n (by omega) (by omega) (by rw [blkLen_1]; omega) blkOK_1
  by_cases h_2 : n ≤ 75
  · exact checkBlk_sound blk_2 51 n (by omega) (by omega) (by rw [blkLen_2]; omega) blkOK_2
  by_cases h_3 : n ≤ 100
  · exact checkBlk_sound blk_3 76 n (by omega) (by omega) (by rw [blkLen_3]; omega) blkOK_3
  by_cases h_4 : n ≤ 125
  · exact checkBlk_sound blk_4 101 n (by omega) (by omega) (by rw [blkLen_4]; omega) blkOK_4
  by_cases h_5 : n ≤ 150
  · exact checkBlk_sound blk_5 126 n (by omega) (by omega) (by rw [blkLen_5]; omega) blkOK_5
  by_cases h_6 : n ≤ 175
  · exact checkBlk_sound blk_6 151 n (by omega) (by omega) (by rw [blkLen_6]; omega) blkOK_6
  by_cases h_7 : n ≤ 200
  · exact checkBlk_sound blk_7 176 n (by omega) (by omega) (by rw [blkLen_7]; omega) blkOK_7
  by_cases h_8 : n ≤ 225
  · exact checkBlk_sound blk_8 201 n (by omega) (by omega) (by rw [blkLen_8]; omega) blkOK_8
  by_cases h_9 : n ≤ 250
  · exact checkBlk_sound blk_9 226 n (by omega) (by omega) (by rw [blkLen_9]; omega) blkOK_9
  by_cases h_10 : n ≤ 275
  · exact checkBlk_sound blk_10 251 n (by omega) (by omega) (by rw [blkLen_10]; omega) blkOK_10
  by_cases h_11 : n ≤ 300
  · exact checkBlk_sound blk_11 276 n (by omega) (by omega) (by rw [blkLen_11]; omega) blkOK_11
  by_cases h_12 : n ≤ 325
  · exact checkBlk_sound blk_12 301 n (by omega) (by omega) (by rw [blkLen_12]; omega) blkOK_12
  by_cases h_13 : n ≤ 350
  · exact checkBlk_sound blk_13 326 n (by omega) (by omega) (by rw [blkLen_13]; omega) blkOK_13
  by_cases h_14 : n ≤ 375
  · exact checkBlk_sound blk_14 351 n (by omega) (by omega) (by rw [blkLen_14]; omega) blkOK_14
  by_cases h_15 : n ≤ 400
  · exact checkBlk_sound blk_15 376 n (by omega) (by omega) (by rw [blkLen_15]; omega) blkOK_15
  by_cases h_16 : n ≤ 425
  · exact checkBlk_sound blk_16 401 n (by omega) (by omega) (by rw [blkLen_16]; omega) blkOK_16
  by_cases h_17 : n ≤ 450
  · exact checkBlk_sound blk_17 426 n (by omega) (by omega) (by rw [blkLen_17]; omega) blkOK_17
  by_cases h_18 : n ≤ 475
  · exact checkBlk_sound blk_18 451 n (by omega) (by omega) (by rw [blkLen_18]; omega) blkOK_18
  exact checkBlk_sound blk_19 476 n (by omega) (by omega) (by rw [blkLen_19]; omega) blkOK_19

private lemma blkGroup_1 {n : ℕ} (hn1 : 501 ≤ n) (hn2 : n ≤ 1000) :
    (¬ ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 21, 24, 28, 30, 32, 39, 40, 48, 50, 56,
        60, 63, 70, 72, 80, 88, 102, 110, 112, 120, 126, 156, 168, 204, 213, 220, 232, 240, 252,
        272, 273, 280, 312, 372, 378, 408, 520, 527, 546, 760, 765, 780, 813, 840, 968, 1320,
        1715, 1848} : Set ℕ) := by
  by_cases h_20 : n ≤ 525
  · exact checkBlk_sound blk_20 501 n (by omega) (by omega) (by rw [blkLen_20]; omega) blkOK_20
  by_cases h_21 : n ≤ 550
  · exact checkBlk_sound blk_21 526 n (by omega) (by omega) (by rw [blkLen_21]; omega) blkOK_21
  by_cases h_22 : n ≤ 575
  · exact checkBlk_sound blk_22 551 n (by omega) (by omega) (by rw [blkLen_22]; omega) blkOK_22
  by_cases h_23 : n ≤ 600
  · exact checkBlk_sound blk_23 576 n (by omega) (by omega) (by rw [blkLen_23]; omega) blkOK_23
  by_cases h_24 : n ≤ 625
  · exact checkBlk_sound blk_24 601 n (by omega) (by omega) (by rw [blkLen_24]; omega) blkOK_24
  by_cases h_25 : n ≤ 650
  · exact checkBlk_sound blk_25 626 n (by omega) (by omega) (by rw [blkLen_25]; omega) blkOK_25
  by_cases h_26 : n ≤ 675
  · exact checkBlk_sound blk_26 651 n (by omega) (by omega) (by rw [blkLen_26]; omega) blkOK_26
  by_cases h_27 : n ≤ 700
  · exact checkBlk_sound blk_27 676 n (by omega) (by omega) (by rw [blkLen_27]; omega) blkOK_27
  by_cases h_28 : n ≤ 725
  · exact checkBlk_sound blk_28 701 n (by omega) (by omega) (by rw [blkLen_28]; omega) blkOK_28
  by_cases h_29 : n ≤ 750
  · exact checkBlk_sound blk_29 726 n (by omega) (by omega) (by rw [blkLen_29]; omega) blkOK_29
  by_cases h_30 : n ≤ 775
  · exact checkBlk_sound blk_30 751 n (by omega) (by omega) (by rw [blkLen_30]; omega) blkOK_30
  by_cases h_31 : n ≤ 800
  · exact checkBlk_sound blk_31 776 n (by omega) (by omega) (by rw [blkLen_31]; omega) blkOK_31
  by_cases h_32 : n ≤ 825
  · exact checkBlk_sound blk_32 801 n (by omega) (by omega) (by rw [blkLen_32]; omega) blkOK_32
  by_cases h_33 : n ≤ 850
  · exact checkBlk_sound blk_33 826 n (by omega) (by omega) (by rw [blkLen_33]; omega) blkOK_33
  by_cases h_34 : n ≤ 875
  · exact checkBlk_sound blk_34 851 n (by omega) (by omega) (by rw [blkLen_34]; omega) blkOK_34
  by_cases h_35 : n ≤ 900
  · exact checkBlk_sound blk_35 876 n (by omega) (by omega) (by rw [blkLen_35]; omega) blkOK_35
  by_cases h_36 : n ≤ 925
  · exact checkBlk_sound blk_36 901 n (by omega) (by omega) (by rw [blkLen_36]; omega) blkOK_36
  by_cases h_37 : n ≤ 950
  · exact checkBlk_sound blk_37 926 n (by omega) (by omega) (by rw [blkLen_37]; omega) blkOK_37
  by_cases h_38 : n ≤ 975
  · exact checkBlk_sound blk_38 951 n (by omega) (by omega) (by rw [blkLen_38]; omega) blkOK_38
  exact checkBlk_sound blk_39 976 n (by omega) (by omega) (by rw [blkLen_39]; omega) blkOK_39

private lemma blkGroup_2 {n : ℕ} (hn1 : 1001 ≤ n) (hn2 : n ≤ 1500) :
    (¬ ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 21, 24, 28, 30, 32, 39, 40, 48, 50, 56,
        60, 63, 70, 72, 80, 88, 102, 110, 112, 120, 126, 156, 168, 204, 213, 220, 232, 240, 252,
        272, 273, 280, 312, 372, 378, 408, 520, 527, 546, 760, 765, 780, 813, 840, 968, 1320,
        1715, 1848} : Set ℕ) := by
  by_cases h_40 : n ≤ 1025
  · exact checkBlk_sound blk_40 1001 n (by omega) (by omega) (by rw [blkLen_40]; omega) blkOK_40
  by_cases h_41 : n ≤ 1050
  · exact checkBlk_sound blk_41 1026 n (by omega) (by omega) (by rw [blkLen_41]; omega) blkOK_41
  by_cases h_42 : n ≤ 1075
  · exact checkBlk_sound blk_42 1051 n (by omega) (by omega) (by rw [blkLen_42]; omega) blkOK_42
  by_cases h_43 : n ≤ 1100
  · exact checkBlk_sound blk_43 1076 n (by omega) (by omega) (by rw [blkLen_43]; omega) blkOK_43
  by_cases h_44 : n ≤ 1125
  · exact checkBlk_sound blk_44 1101 n (by omega) (by omega) (by rw [blkLen_44]; omega) blkOK_44
  by_cases h_45 : n ≤ 1150
  · exact checkBlk_sound blk_45 1126 n (by omega) (by omega) (by rw [blkLen_45]; omega) blkOK_45
  by_cases h_46 : n ≤ 1175
  · exact checkBlk_sound blk_46 1151 n (by omega) (by omega) (by rw [blkLen_46]; omega) blkOK_46
  by_cases h_47 : n ≤ 1200
  · exact checkBlk_sound blk_47 1176 n (by omega) (by omega) (by rw [blkLen_47]; omega) blkOK_47
  by_cases h_48 : n ≤ 1225
  · exact checkBlk_sound blk_48 1201 n (by omega) (by omega) (by rw [blkLen_48]; omega) blkOK_48
  by_cases h_49 : n ≤ 1250
  · exact checkBlk_sound blk_49 1226 n (by omega) (by omega) (by rw [blkLen_49]; omega) blkOK_49
  by_cases h_50 : n ≤ 1275
  · exact checkBlk_sound blk_50 1251 n (by omega) (by omega) (by rw [blkLen_50]; omega) blkOK_50
  by_cases h_51 : n ≤ 1300
  · exact checkBlk_sound blk_51 1276 n (by omega) (by omega) (by rw [blkLen_51]; omega) blkOK_51
  by_cases h_52 : n ≤ 1325
  · exact checkBlk_sound blk_52 1301 n (by omega) (by omega) (by rw [blkLen_52]; omega) blkOK_52
  by_cases h_53 : n ≤ 1350
  · exact checkBlk_sound blk_53 1326 n (by omega) (by omega) (by rw [blkLen_53]; omega) blkOK_53
  by_cases h_54 : n ≤ 1375
  · exact checkBlk_sound blk_54 1351 n (by omega) (by omega) (by rw [blkLen_54]; omega) blkOK_54
  by_cases h_55 : n ≤ 1400
  · exact checkBlk_sound blk_55 1376 n (by omega) (by omega) (by rw [blkLen_55]; omega) blkOK_55
  by_cases h_56 : n ≤ 1425
  · exact checkBlk_sound blk_56 1401 n (by omega) (by omega) (by rw [blkLen_56]; omega) blkOK_56
  by_cases h_57 : n ≤ 1450
  · exact checkBlk_sound blk_57 1426 n (by omega) (by omega) (by rw [blkLen_57]; omega) blkOK_57
  by_cases h_58 : n ≤ 1475
  · exact checkBlk_sound blk_58 1451 n (by omega) (by omega) (by rw [blkLen_58]; omega) blkOK_58
  exact checkBlk_sound blk_59 1476 n (by omega) (by omega) (by rw [blkLen_59]; omega) blkOK_59

private lemma blkGroup_3 {n : ℕ} (hn1 : 1501 ≤ n) (hn2 : n ≤ 1848) :
    (¬ ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 21, 24, 28, 30, 32, 39, 40, 48, 50, 56,
        60, 63, 70, 72, 80, 88, 102, 110, 112, 120, 126, 156, 168, 204, 213, 220, 232, 240, 252,
        272, 273, 280, 312, 372, 378, 408, 520, 527, 546, 760, 765, 780, 813, 840, 968, 1320,
        1715, 1848} : Set ℕ) := by
  by_cases h_60 : n ≤ 1525
  · exact checkBlk_sound blk_60 1501 n (by omega) (by omega) (by rw [blkLen_60]; omega) blkOK_60
  by_cases h_61 : n ≤ 1550
  · exact checkBlk_sound blk_61 1526 n (by omega) (by omega) (by rw [blkLen_61]; omega) blkOK_61
  by_cases h_62 : n ≤ 1575
  · exact checkBlk_sound blk_62 1551 n (by omega) (by omega) (by rw [blkLen_62]; omega) blkOK_62
  by_cases h_63 : n ≤ 1600
  · exact checkBlk_sound blk_63 1576 n (by omega) (by omega) (by rw [blkLen_63]; omega) blkOK_63
  by_cases h_64 : n ≤ 1625
  · exact checkBlk_sound blk_64 1601 n (by omega) (by omega) (by rw [blkLen_64]; omega) blkOK_64
  by_cases h_65 : n ≤ 1650
  · exact checkBlk_sound blk_65 1626 n (by omega) (by omega) (by rw [blkLen_65]; omega) blkOK_65
  by_cases h_66 : n ≤ 1675
  · exact checkBlk_sound blk_66 1651 n (by omega) (by omega) (by rw [blkLen_66]; omega) blkOK_66
  by_cases h_67 : n ≤ 1700
  · exact checkBlk_sound blk_67 1676 n (by omega) (by omega) (by rw [blkLen_67]; omega) blkOK_67
  by_cases h_68 : n ≤ 1725
  · exact checkBlk_sound blk_68 1701 n (by omega) (by omega) (by rw [blkLen_68]; omega) blkOK_68
  by_cases h_69 : n ≤ 1750
  · exact checkBlk_sound blk_69 1726 n (by omega) (by omega) (by rw [blkLen_69]; omega) blkOK_69
  by_cases h_70 : n ≤ 1775
  · exact checkBlk_sound blk_70 1751 n (by omega) (by omega) (by rw [blkLen_70]; omega) blkOK_70
  by_cases h_71 : n ≤ 1800
  · exact checkBlk_sound blk_71 1776 n (by omega) (by omega) (by rw [blkLen_71]; omega) blkOK_71
  by_cases h_72 : n ≤ 1825
  · exact checkBlk_sound blk_72 1801 n (by omega) (by omega) (by rw [blkLen_72]; omega) blkOK_72
  exact checkBlk_sound blk_73 1826 n (by omega) (by omega) (by rw [blkLen_73]; omega) blkOK_73

end OMA.P_oeis_a242441_R1_H1

theorem OMA.solution : OMA.R_oeis_a242441_R1.H1 := by
  intro n hn0 hnmax
  by_cases hg_0 : n ≤ 500
  · exact OMA.P_oeis_a242441_R1_H1.blkGroup_0 (by omega) hg_0
  by_cases hg_1 : n ≤ 1000
  · exact OMA.P_oeis_a242441_R1_H1.blkGroup_1 (by omega) hg_1
  by_cases hg_2 : n ≤ 1500
  · exact OMA.P_oeis_a242441_R1_H1.blkGroup_2 (by omega) hg_2
  exact OMA.P_oeis_a242441_R1_H1.blkGroup_3 (by omega) hnmax

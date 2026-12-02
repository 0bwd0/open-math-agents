import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `Erdos542.erdos_542.variants.one_add_little_o.R1.H2.R1.H1.R1.H1`

We prove the fixed-prime case `7 ∈ A` of Erdős 542: for every `n ≥ 50000` and every lcm-free
`A ⊆ [1, n]` with `7 ∈ A`, we have `∑ a ∈ A, 1 / a ≤ 1`. Every `a ∈ A.erase 7` satisfies
`7 ∤ a` and `n < 7 * a`, so the disjoint multiple sets `M(a) = {j * a ≤ n | 1 ≤ j ≤ 6}` lie in
`[1, n]` avoiding multiples of `7`. Using the parity-aware weight `w` supported on `(n / 7, n]` and
saving the factor `6 / 7` on `(n / 3, n]` yields `1 / 7 + ∑_{m ≤ n, 7 ∤ m} w(m) ≤ 1`.
-/

namespace OMAProof.Erdos542P7

open Finset
open OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1 (tail_le_log)
open OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1
  (log_succ_sub_le_inv log_le_tail log_div_bound)

private lemma log_div_bound2 (x y : ℕ) (c : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 0 < c)
    (hxy : (x : ℝ) ≤ c * ((y : ℝ) + 2)) :
    Real.log x - Real.log y ≤ Real.log c + 2 * (1 / (y : ℝ)) := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have hypos : (0 : ℝ) < y := by exact_mod_cast hy
  have h1 : Real.log x ≤ Real.log c + Real.log ((y : ℝ) + 2) := by
    rw [← Real.log_mul hc.ne' (by linarith)]; exact Real.log_le_log hxpos hxy
  have h2 := log_succ_sub_le_inv hy
  have h3 := log_succ_sub_le_inv (k := y + 1) (by omega)
  push_cast at h3
  have h4 : (1 : ℝ) / ((y : ℝ) + 1) ≤ 1 / y := one_div_le_one_div_of_le hypos (by linarith)
  have h5 : Real.log ((y : ℝ) + 2) - Real.log ((y : ℝ) + 1) ≤ 1 / y := by
    rw [show (y : ℝ) + 2 = (y : ℝ) + 1 + 1 by ring]; linarith
  linarith

private lemma not_dvd_seven_tail (a b : ℕ) (ha : 7 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ (Ioc a b).filter (fun m => m % 7 ≠ 0), (1 : ℝ) / m ≤
      (6 / 7 : ℝ) * (Real.log b - Real.log a) + 1 / a := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Ioc a b) (fun m => m % 7 ≠ 0) (fun m => (1 : ℝ) / m)
  have htot := tail_le_log a (by omega) b hab
  have hfilt : (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)) = (Ioc (a / 7) (b / 7)).image (fun k => 7 * k) := by
    ext m; simp only [mem_filter, mem_Ioc, mem_image, not_not]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨m / 7, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hsum7 : ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)), (1 : ℝ) / m =
      (1 / 7 : ℝ) * ∑ k ∈ Ioc (a / 7) (b / 7), (1 : ℝ) / k := by
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; push_cast; rw [← one_div_mul_one_div]
  have hlow := log_le_tail (a / 7) (b / 7) (by omega) (Nat.div_le_div_right hab)
  have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have ha7 : ((a / 7 : ℕ) : ℝ) + 1 ≤ ((a : ℝ) + 7) / 7 := by
    have : (7 : ℝ) * (a / 7 : ℕ) ≤ a := by exact_mod_cast (Nat.mul_div_le a 7)
    linarith
  have hb7 : (b : ℝ) / 7 ≤ ((b / 7 : ℕ) : ℝ) + 1 := by
    have : (b : ℝ) < 7 * ((b / 7 : ℕ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ b (by omega))
    linarith
  have hlogb := Real.log_le_log (by positivity) hb7
  have hloga := Real.log_le_log (by positivity) ha7
  rw [Real.log_div hbpos.ne' (by norm_num)] at hlogb
  rw [Real.log_div (by linarith) (by norm_num)] at hloga
  have hlog_err : Real.log ((a : ℝ) + 7) - Real.log a ≤ 7 * (1 / (a : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((a : ℝ) + 7) / a by positivity)
    rw [Real.log_div (by linarith) hapos.ne'] at h
    have e : ((a : ℝ) + 7) / a - 1 = 7 * (1 / (a : ℝ)) := by field_simp; ring
    linarith
  linarith

private lemma even_not_dvd_seven_tail (a b : ℕ) (ha : 14 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 0 ∧ m % 7 ≠ 0), (1 : ℝ) / m ≤
      (1 / 2 : ℝ) * ((6 / 7 : ℝ) * (Real.log (b / 2 : ℕ) - Real.log (a / 2 : ℕ)) +
        1 / ((a / 2 : ℕ) : ℝ)) := by
  have hfilt : (Ioc a b).filter (fun m => m % 2 = 0 ∧ m % 7 ≠ 0) =
      ((Ioc (a / 2) (b / 2)).filter (fun k => k % 7 ≠ 0)).image (fun k => 2 * k) := by
    ext m; simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨m / 2, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · rintro ⟨k, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h => by omega)]
  have hrew : ∑ k ∈ (Ioc (a / 2) (b / 2)).filter (fun k => k % 7 ≠ 0), (1 : ℝ) / ((2 * k : ℕ) : ℝ) =
      (1 / 2 : ℝ) * ∑ k ∈ (Ioc (a / 2) (b / 2)).filter (fun k => k % 7 ≠ 0), (1 : ℝ) / k := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; push_cast; rw [← one_div_mul_one_div]
  rw [hrew]; linarith [not_dvd_seven_tail (a / 2) (b / 2) (by omega) (Nat.div_le_div_right hab)]

private lemma sum_odd_Ioc_le (a b : ℕ) (ha : 4 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 1), (1 : ℝ) / m ≤
      (1 / 2 : ℝ) * (Real.log (b / 2 : ℕ) - Real.log ((a - 1) / 2 : ℕ)) := by
  set S := (Ioc a b).filter (fun m => m % 2 = 1)
  have hstep : ∑ m ∈ S, (1 : ℝ) / m ≤ ∑ m ∈ S, (1 / 2 : ℝ) * (1 / (((m - 1) / 2 : ℕ) : ℝ)) := by
    apply Finset.sum_le_sum; intro m hm; simp only [S, mem_filter, mem_Ioc] at hm
    have hkpos : (0 : ℝ) < ((m - 1) / 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ (m - 1) / 2)
    have hle : (2 : ℝ) * (((m - 1) / 2 : ℕ) : ℝ) ≤ m := by
      exact_mod_cast (by omega : 2 * ((m - 1) / 2) ≤ m)
    rw [one_div_mul_one_div]; exact one_div_le_one_div_of_le (by positivity) hle
  have himg : ∑ k ∈ S.image (fun m : ℕ => ((m - 1) / 2 : ℕ)), (1 : ℝ) / (k : ℝ) =
      ∑ m ∈ S, (1 : ℝ) / (((m - 1) / 2 : ℕ) : ℝ) := by
    rw [Finset.sum_image]
    intro m1 hm1 m2 hm2 h; simp only [S, Finset.mem_coe, mem_filter, mem_Ioc] at hm1 hm2; dsimp only at h; omega
  have hsub : S.image (fun m : ℕ => ((m - 1) / 2 : ℕ)) ⊆ Ioc ((a - 1) / 2) (b / 2) := by
    intro k hk; simp only [S, mem_image, mem_filter, mem_Ioc] at hk ⊢
    obtain ⟨m, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hk; exact ⟨by omega, by omega⟩
  have hsub_le : ∑ k ∈ S.image (fun m : ℕ => ((m - 1) / 2 : ℕ)), (1 : ℝ) / (k : ℝ) ≤
      ∑ k ∈ Ioc ((a - 1) / 2) (b / 2), (1 : ℝ) / (k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
  have hlog := tail_le_log ((a - 1) / 2) (by omega) (b / 2) (by omega)
  rw [← Finset.mul_sum, ← himg] at hstep; linarith

private lemma log_bounds :
    Real.log (3 / 2 : ℝ) < 406 / 1000 ∧
      Real.log (5 / 4 : ℝ) < 224 / 1000 ∧ Real.log (7 / 6 : ℝ) < 155 / 1000 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 406 / 1000 by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 224 / 1000 by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 155 / 1000 by norm_num) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith

theorem seven_mem_le_one (n : ℕ) (hn : 50000 ≤ n) (A : Finset ℕ) (hA : Erdos542.IsLcmFree n A)
    (h7 : 7 ∈ A) : ∑ a ∈ A, (1 : ℝ) / a ≤ 1 := by
  obtain ⟨hAsub, hpair⟩ := hA
  have hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n := fun a ha => mem_Icc.mp (hAsub ha)
  have hprop : ∀ a ∈ A.erase 7, 1 ≤ a ∧ a ≤ n ∧ a % 7 ≠ 0 ∧ n < 7 * a := by
    intro a ha; rw [mem_erase] at ha; obtain ⟨hne, haA⟩ := ha; obtain ⟨ha1, haN⟩ := hmem a haA
    have hlcm : n < Nat.lcm 7 a := hpair h7 haA (Ne.symm hne)
    have hndvd : ¬ 7 ∣ a := fun hd => by
      have hle := Nat.le_of_dvd (by omega) (Nat.lcm_dvd hd dvd_rfl); omega
    have hle7 := Nat.le_of_dvd (by omega) (Nat.lcm_dvd (dvd_mul_right 7 a) (dvd_mul_left a 7))
    exact ⟨ha1, haN, fun hmod => hndvd (Nat.dvd_of_mod_eq_zero hmod), by omega⟩
  let w1 : ℕ → ℝ := fun m => if n / 2 < m ∧ m ≤ n then (1 : ℝ) / m else 0
  let w1e : ℕ → ℝ := fun m => if n / 2 < m ∧ m ≤ n ∧ m % 2 = 0 then (1 / 2 : ℝ) * (1 / m) else 0
  let w2 : ℕ → ℝ := fun m => if n / 3 < m ∧ m ≤ n / 2 then (1 / 4 : ℝ) * (1 / m) else 0
  let w4o : ℕ → ℝ := fun m => if n / 5 < m ∧ m ≤ n / 4 ∧ m % 2 = 1 then (1 / 6 : ℝ) * (1 / m) else 0
  let w6o : ℕ → ℝ := fun m => if n / 7 < m ∧ m ≤ n / 6 ∧ m % 2 = 1 then (1 / 10 : ℝ) * (1 / m) else 0
  let w : ℕ → ℝ := fun m => w1 m + w1e m + w2 m + w4o m + w6o m
  have hw_parts : ∀ m, 0 ≤ w1 m ∧ 0 ≤ w1e m ∧ 0 ≤ w2 m ∧ 0 ≤ w4o m ∧ 0 ≤ w6o m := fun m => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [w1, w1e, w2, w4o, w6o] <;> split_ifs <;> positivity
  have hw_nn : ∀ m, 0 ≤ w m := fun m => by obtain ⟨h1, h1e, h2, h4, h6⟩ := hw_parts m; dsimp [w]; linarith
  have hw1 : ∀ m, n / 2 < m → m ≤ n → (1 : ℝ) / m ≤ w m := fun m h1 h2 => by
    obtain ⟨_, h1e, h2', h4, h6⟩ := hw_parts m; have : w1 m = (1 : ℝ) / m := if_pos ⟨h1, h2⟩; dsimp [w]; linarith
  have hw1e : ∀ m, n / 2 < m → m ≤ n → m % 2 = 0 → (3 / 2 : ℝ) * (1 / m) ≤ w m := fun m h1 h2 he => by
    obtain ⟨_, _, h2', h4, h6⟩ := hw_parts m
    have : w1 m = (1 : ℝ) / m := if_pos ⟨h1, h2⟩
    have : w1e m = (1 / 2 : ℝ) * (1 / m) := if_pos ⟨h1, h2, he⟩; dsimp [w]; linarith
  have hw2 : ∀ m, n / 3 < m → m ≤ n / 2 → (1 / 4 : ℝ) * (1 / m) ≤ w m := fun m h1 h2 => by
    obtain ⟨h1', h1e, _, h4, h6⟩ := hw_parts m; have : w2 m = (1 / 4 : ℝ) * (1 / m) := if_pos ⟨h1, h2⟩; dsimp [w]; linarith
  have hw4o : ∀ m, n / 5 < m → m ≤ n / 4 → m % 2 = 1 → (1 / 6 : ℝ) * (1 / m) ≤ w m := fun m h1 h2 ho => by
    obtain ⟨h1', h1e, h2', _, h6⟩ := hw_parts m; have : w4o m = (1 / 6 : ℝ) * (1 / m) := if_pos ⟨h1, h2, ho⟩; dsimp [w]; linarith
  have hw6o : ∀ m, n / 7 < m → m ≤ n / 6 → m % 2 = 1 → (1 / 10 : ℝ) * (1 / m) ≤ w m := fun m h1 h2 ho => by
    obtain ⟨h1', h1e, h2', h4, _⟩ := hw_parts m; have : w6o m = (1 / 10 : ℝ) * (1 / m) := if_pos ⟨h1, h2, ho⟩; dsimp [w]; linarith
  let M : ℕ → Finset ℕ := fun a => ((Icc 1 6).image (fun j => j * a)).filter (· ≤ n)
  let U : Finset ℕ := (Icc 1 n).filter (fun m => m % 7 ≠ 0)
  have hM_sub : ∀ a ∈ A.erase 7, M a ⊆ U := by
    intro a ha m hm; obtain ⟨ha1, _, ha7m, _⟩ := hprop a ha
    simp only [M, mem_filter, mem_image, mem_Icc] at hm
    obtain ⟨⟨j, ⟨hj1, hj6⟩, rfl⟩, hmn⟩ := hm
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, hmn⟩, ?_⟩; interval_cases j <;> omega
  have hM_disj : ((A.erase 7 : Finset ℕ) : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab; change Disjoint (M a) (M b); rw [Finset.disjoint_left]
    intro m hma hmb; simp only [M, mem_filter, mem_image, mem_Icc] at hma hmb
    obtain ⟨⟨ja, ⟨hja1, _⟩, rfl⟩, hmn⟩ := hma; obtain ⟨⟨jb, _, hjb⟩, _⟩ := hmb
    have hpos : 0 < ja * a := by have := (hprop a ha).1; nlinarith
    have hle := Nat.le_of_dvd hpos (Nat.lcm_dvd (dvd_mul_left a ja) (hjb ▸ dvd_mul_left b jb))
    have hlcm := hpair (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab; omega
  have hM_cover : ∀ a ∈ A.erase 7, (1 : ℝ) / a ≤ ∑ m ∈ M a, w m := by
    intro a ha; obtain ⟨ha1, haN, _, ha7⟩ := hprop a ha
    have hinv_nn : (0 : ℝ) ≤ (a : ℝ)⁻¹ := by positivity
    have b1 : ∀ j : ℕ, n / 2 < j * a → j * a ≤ n → (1 / (j : ℝ)) * (1 / a) ≤ w (j * a) := fun j h1 h2 => by
      have h := hw1 (j * a) h1 h2; push_cast at h; rw [← one_div_mul_one_div] at h; exact h
    have b1e : ∀ j : ℕ, n / 2 < j * a → j * a ≤ n → (j * a) % 2 = 0 →
        ((3 / 2 : ℝ) * (1 / (j : ℝ))) * (1 / a) ≤ w (j * a) := fun j h1 h2 he => by
      have h := hw1e (j * a) h1 h2 he; push_cast at h; rw [← one_div_mul_one_div, ← mul_assoc] at h; exact h
    have b2 : ∀ j : ℕ, n / 3 < j * a → j * a ≤ n / 2 →
        ((1 / 4 : ℝ) * (1 / (j : ℝ))) * (1 / a) ≤ w (j * a) := fun j h1 h2 => by
      have h := hw2 (j * a) h1 h2; push_cast at h; rw [← one_div_mul_one_div, ← mul_assoc] at h; exact h
    have hsum_J : ∑ m ∈ M a, w m = ∑ j ∈ (Icc 1 6).filter (fun j => j * a ≤ n), w (j * a) := by
      have hM_eq : M a = ((Icc 1 6).filter (fun j => j * a ≤ n)).image (fun j => j * a) := by
        ext m; simp only [M, mem_filter, mem_image]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, h⟩; exact ⟨j, ⟨hj, h⟩, rfl⟩
        · rintro ⟨j, ⟨hj, h⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, h⟩
      rw [hM_eq, Finset.sum_image (fun _ _ _ _ h => Nat.mul_right_cancel (by omega) h)]
    have hsubJ : ∀ s : Finset ℕ, s ⊆ Icc 1 6 → (∀ j ∈ s, j * a ≤ n) →
        ∑ j ∈ s, w (j * a) ≤ ∑ m ∈ M a, w m := fun s hs hle => by
      rw [hsum_J]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr ⟨hs hj, hle j hj⟩)
        (fun j _ _ => hw_nn (j * a))
    by_cases h2 : n < 2 * a
    · have hle := hsubJ {1} (by decide) (fun j hj => by rw [mem_singleton.mp hj]; omega)
      rw [Finset.sum_singleton, one_mul] at hle; linarith [hw1 a (by omega) haN]
    · by_cases h3 : n < 3 * a
      · have hle := hsubJ {1, 2} (by decide) (fun j hj => by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl <;> omega)
        rw [Finset.sum_pair (by decide), one_mul] at hle
        have c1 := hw2 a (by omega) (by omega); have c2 := b1e 2 (by omega) (by omega) (by omega); norm_num at c1 c2 ⊢; linarith [hinv_nn]
      · by_cases h4 : n < 4 * a
        · have hle := hsubJ {2, 3} (by decide) (fun j hj => by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl <;> omega)
          rw [Finset.sum_pair (by decide)] at hle
          have c2 := b1e 2 (by omega) (by omega) (by omega); have c3 := b1 3 (by omega) (by omega); norm_num at c2 c3 ⊢; linarith [hinv_nn]
        · by_cases h5 : n < 5 * a
          · by_cases hev : a % 2 = 0
            · have hle := hsubJ {2, 3, 4} (by decide) (fun j hj => by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl | rfl <;> omega)
              rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hle
              have c2 := b2 2 (by omega) (by omega); have c3 := b1e 3 (by omega) (by omega) (by omega)
              have c4 := b1e 4 (by omega) (by omega) (by omega); norm_num at c2 c3 c4 ⊢; linarith [hinv_nn]
            · have hle := hsubJ {1, 2, 3, 4} (by decide) (fun j hj => by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl | rfl | rfl <;> omega)
              rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide), one_mul] at hle
              have c1 := hw4o a (by omega) (by omega) (by omega); have c2 := b2 2 (by omega) (by omega)
              have c3 := b1 3 (by omega) (by omega); have c4 := b1e 4 (by omega) (by omega) (by omega); norm_num at c1 c2 c3 c4 ⊢; linarith [hinv_nn]
          · by_cases h6 : n < 6 * a
            · have hle := hsubJ {2, 3, 4, 5} (by decide) (fun j hj => by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl | rfl | rfl <;> omega)
              rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hle
              have c2 := b2 2 (by omega) (by omega); have c3 := b1 3 (by omega) (by omega)
              have c4 := b1e 4 (by omega) (by omega) (by omega); have c5 := b1 5 (by omega) (by omega); norm_num at c2 c3 c4 c5 ⊢; linarith [hinv_nn]
            · by_cases hev : a % 2 = 0
              · have hle := hsubJ {3, 4, 5, 6} (by decide) (fun j hj => by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl | rfl | rfl <;> omega)
                rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hle
                have c3 := b2 3 (by omega) (by omega); have c4 := b1e 4 (by omega) (by omega) (by omega)
                have c5 := b1e 5 (by omega) (by omega) (by omega); have c6 := b1e 6 (by omega) (by omega) (by omega); norm_num at c3 c4 c5 c6 ⊢; linarith [hinv_nn]
              · have hle := hsubJ {1, 3, 4, 5, 6} (by decide) (fun j hj => by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> omega)
                rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide), one_mul] at hle
                have c1 := hw6o a (by omega) (by omega) (by omega); have c3 := b2 3 (by omega) (by omega)
                have c4 := b1e 4 (by omega) (by omega) (by omega); have c5 := b1 5 (by omega) (by omega)
                have c6 := b1e 6 (by omega) (by omega) (by omega); norm_num at c1 c3 c4 c5 c6 ⊢; linarith [hinv_nn]
  have hsum_erase : ∑ a ∈ A.erase 7, (1 : ℝ) / a ≤ ∑ m ∈ U, w m :=
    calc ∑ a ∈ A.erase 7, (1 : ℝ) / a
        ≤ ∑ a ∈ A.erase 7, ∑ m ∈ M a, w m := Finset.sum_le_sum hM_cover
      _ = ∑ m ∈ (A.erase 7).biUnion M, w m := (Finset.sum_biUnion hM_disj).symm
      _ ≤ ∑ m ∈ U, w m := Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hM_sub) (fun m _ _ => hw_nn m)
  have hsplit : ∑ m ∈ U, w m = (∑ m ∈ U, w1 m) + (∑ m ∈ U, w1e m) + (∑ m ∈ U, w2 m) +
      (∑ m ∈ U, w4o m) + (∑ m ∈ U, w6o m) := by simp only [w, Finset.sum_add_distrib]
  have hs1 : ∑ m ∈ U, w1 m ≤ (6 / 7 : ℝ) * (Real.log 2 + 1 / ((n / 2 : ℕ) : ℝ)) + 1 / ((n / 2 : ℕ) : ℝ) := by
    dsimp only [w1]; rw [← Finset.sum_filter]
    have hset : U.filter (fun m => n / 2 < m ∧ m ≤ n) = (Ioc (n / 2) n).filter (fun m => m % 7 ≠ 0) := by
      ext m; simp only [U, mem_filter, mem_Icc, mem_Ioc]
      exact ⟨fun ⟨⟨_, h7⟩, h1, h2⟩ => ⟨⟨h1, h2⟩, h7⟩, fun ⟨⟨h1, h2⟩, h7⟩ => ⟨⟨⟨by omega, h2⟩, h7⟩, h1, h2⟩⟩
    rw [hset]; have h1 := not_dvd_seven_tail (n / 2) n (by omega) (by omega)
    have h2 : Real.log n - Real.log (n / 2 : ℕ) ≤ Real.log 2 + 1 / ((n / 2 : ℕ) : ℝ) :=
      log_div_bound n (n / 2) 2 (by omega) (by omega) (by norm_num) (by exact_mod_cast (by omega : n ≤ 2 * (n / 2 + 1)))
    linarith
  have hs1e : ∑ m ∈ U, w1e m ≤ (1 / 4 : ℝ) * ((6 / 7 : ℝ) * (Real.log 2 + 1 / ((n / 4 : ℕ) : ℝ)) + 1 / ((n / 4 : ℕ) : ℝ)) := by
    dsimp only [w1e]; rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hset : U.filter (fun m => n / 2 < m ∧ m ≤ n ∧ m % 2 = 0) = (Ioc (n / 2) n).filter (fun m => m % 2 = 0 ∧ m % 7 ≠ 0) := by
      ext m; simp only [U, mem_filter, mem_Icc, mem_Ioc]
      exact ⟨fun ⟨⟨_, h7⟩, h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3, h7⟩, fun ⟨⟨h1, h2⟩, h3, h7⟩ => ⟨⟨⟨by omega, h2⟩, h7⟩, h1, h2, h3⟩⟩
    rw [hset]; have h1 := even_not_dvd_seven_tail (n / 2) n (by omega) (by omega)
    rw [show (n / 2) / 2 = n / 4 by omega] at h1
    have h2 : Real.log (n / 2 : ℕ) - Real.log (n / 4 : ℕ) ≤ Real.log 2 + 1 / ((n / 4 : ℕ) : ℝ) :=
      log_div_bound (n / 2) (n / 4) 2 (by omega) (by omega) (by norm_num) (by exact_mod_cast (by omega : n / 2 ≤ 2 * (n / 4 + 1)))
    linarith
  have hs2 : ∑ m ∈ U, w2 m ≤ (1 / 4 : ℝ) * ((6 / 7 : ℝ) * (Real.log (3 / 2 : ℝ) + 1 / ((n / 3 : ℕ) : ℝ)) + 1 / ((n / 3 : ℕ) : ℝ)) := by
    dsimp only [w2]; rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hset : U.filter (fun m => n / 3 < m ∧ m ≤ n / 2) = (Ioc (n / 3) (n / 2)).filter (fun m => m % 7 ≠ 0) := by
      ext m; simp only [U, mem_filter, mem_Icc, mem_Ioc]
      exact ⟨fun ⟨⟨_, h7⟩, h1, h2⟩ => ⟨⟨h1, h2⟩, h7⟩, fun ⟨⟨h1, h2⟩, h7⟩ => ⟨⟨⟨by omega, by omega⟩, h7⟩, h1, h2⟩⟩
    rw [hset]; have h1 := not_dvd_seven_tail (n / 3) (n / 2) (by omega) (by omega)
    have h2 : Real.log (n / 2 : ℕ) - Real.log (n / 3 : ℕ) ≤ Real.log (3 / 2 : ℝ) + 1 / ((n / 3 : ℕ) : ℝ) := by
      apply log_div_bound (n / 2) (n / 3) (3 / 2) (by omega) (by omega) (by norm_num)
      have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ 3 * (((n / 3 : ℕ) : ℝ) + 1) := by exact_mod_cast (by omega : 2 * (n / 2) ≤ 3 * (n / 3 + 1))
      linarith
    linarith
  have hs4o : ∑ m ∈ U, w4o m ≤ (1 / 12 : ℝ) * (Real.log (5 / 4 : ℝ) + 2 * (1 / (((n / 5 - 1) / 2 : ℕ) : ℝ))) := by
    have hdrop : ∑ m ∈ U, w4o m ≤ ∑ m ∈ Icc 1 n, w4o m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun m _ _ => (hw_parts m).2.2.2.1)
    have hIcc : ∑ m ∈ Icc 1 n, w4o m ≤ (1 / 12 : ℝ) * (Real.log (5 / 4 : ℝ) + 2 * (1 / (((n / 5 - 1) / 2 : ℕ) : ℝ))) := by
      dsimp only [w4o]; rw [← Finset.sum_filter, ← Finset.mul_sum]
      have hset : (Icc 1 n).filter (fun m => n / 5 < m ∧ m ≤ n / 4 ∧ m % 2 = 1) = (Ioc (n / 5) (n / 4)).filter (fun m => m % 2 = 1) := by
        ext m; simp only [mem_filter, mem_Icc, mem_Ioc]
        exact ⟨fun ⟨_, h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, by omega⟩, h1, h2, h3⟩⟩
      rw [hset]; have h1 := sum_odd_Ioc_le (n / 5) (n / 4) (by omega) (by omega)
      have h2 : Real.log ((n / 4) / 2 : ℕ) - Real.log ((n / 5 - 1) / 2 : ℕ) ≤ Real.log (5 / 4 : ℝ) + 2 * (1 / (((n / 5 - 1) / 2 : ℕ) : ℝ)) := by
        apply log_div_bound2 ((n / 4) / 2) ((n / 5 - 1) / 2) (5 / 4) (by omega) (by omega) (by norm_num)
        have : (4 : ℝ) * (((n / 4) / 2 : ℕ) : ℝ) ≤ 5 * ((((n / 5 - 1) / 2 : ℕ) : ℝ) + 2) := by
          exact_mod_cast (by omega : 4 * ((n / 4) / 2) ≤ 5 * ((n / 5 - 1) / 2 + 2))
        linarith
      linarith
    linarith
  have hs6o : ∑ m ∈ U, w6o m ≤ (1 / 20 : ℝ) * (Real.log (7 / 6 : ℝ) + 2 * (1 / (((n / 7 - 1) / 2 : ℕ) : ℝ))) := by
    have hdrop : ∑ m ∈ U, w6o m ≤ ∑ m ∈ Icc 1 n, w6o m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun m _ _ => (hw_parts m).2.2.2.2)
    have hIcc : ∑ m ∈ Icc 1 n, w6o m ≤ (1 / 20 : ℝ) * (Real.log (7 / 6 : ℝ) + 2 * (1 / (((n / 7 - 1) / 2 : ℕ) : ℝ))) := by
      dsimp only [w6o]; rw [← Finset.sum_filter, ← Finset.mul_sum]
      have hset : (Icc 1 n).filter (fun m => n / 7 < m ∧ m ≤ n / 6 ∧ m % 2 = 1) = (Ioc (n / 7) (n / 6)).filter (fun m => m % 2 = 1) := by
        ext m; simp only [mem_filter, mem_Icc, mem_Ioc]
        exact ⟨fun ⟨_, h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by omega, by omega⟩, h1, h2, h3⟩⟩
      rw [hset]; have h1 := sum_odd_Ioc_le (n / 7) (n / 6) (by omega) (by omega)
      have h2 : Real.log ((n / 6) / 2 : ℕ) - Real.log ((n / 7 - 1) / 2 : ℕ) ≤ Real.log (7 / 6 : ℝ) + 2 * (1 / (((n / 7 - 1) / 2 : ℕ) : ℝ)) := by
        apply log_div_bound2 ((n / 6) / 2) ((n / 7 - 1) / 2) (7 / 6) (by omega) (by omega) (by norm_num)
        have : (6 : ℝ) * (((n / 6) / 2 : ℕ) : ℝ) ≤ 7 * ((((n / 7 - 1) / 2 : ℕ) : ℝ) + 2) := by
          exact_mod_cast (by omega : 6 * ((n / 6) / 2) ≤ 7 * ((n / 7 - 1) / 2 + 2))
        linarith
      linarith
    linarith
  have hi1 : 1 / ((n / 2 : ℕ) : ℝ) ≤ 1 / 25000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 25000 ≤ n / 2))
  have hi1e : 1 / ((n / 4 : ℕ) : ℝ) ≤ 1 / 12500 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 12500 ≤ n / 4))
  have hi2 : 1 / ((n / 3 : ℕ) : ℝ) ≤ 1 / 16666 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 16666 ≤ n / 3))
  have hi4o : 1 / (((n / 5 - 1) / 2 : ℕ) : ℝ) ≤ 1 / 4999 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 4999 ≤ (n / 5 - 1) / 2))
  have hi6o : 1 / (((n / 7 - 1) / 2 : ℕ) : ℝ) ≤ 1 / 3570 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 3570 ≤ (n / 7 - 1) / 2))
  have hl2 := Real.log_two_lt_d9; obtain ⟨hl32, hl54, hl76⟩ := log_bounds
  have hsplitA : ∑ a ∈ A, (1 : ℝ) / a = 1 / 7 + ∑ a ∈ A.erase 7, (1 : ℝ) / a := by
    rw [← Finset.add_sum_erase A _ h7]; norm_num
  linarith

end OMAProof.Erdos542P7

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1.H1 := by
  refine ⟨fun n => if n < 50000 then (n : ℝ) else 0, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 50000] with n hn; simp [show ¬ n < 50000 by omega]
  · intro n A hA h7
    by_cases hn : n < 50000
    · simp only [hn, if_true]
      have hcard : A.card ≤ n := by simpa using Finset.card_le_card hA.1
      have hs : ∑ a ∈ A, (1 : ℝ) / a ≤ A.card := by
        have hterm : ∀ a ∈ A, (1 : ℝ) / a ≤ 1 := fun a ha => by
          have h1 : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.mp (hA.1 ha)).1
          rw [div_le_one (by linarith)]; exact h1
        simpa using Finset.sum_le_sum hterm
      have hc : (A.card : ℝ) ≤ n := by exact_mod_cast hcard
      linarith
    · simp only [hn, if_false, add_zero]
      exact OMAProof.Erdos542P7.seven_mem_le_one n (by omega) A hA h7

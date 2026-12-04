import OMAReductions.R_oeis_a253241_R1

-- Proof of oeis-a253241.R1.H1
-- Credit: @walterreade

namespace OMA.P_oeis_a253241_R1_H1

open OMA.S_oeis_a253241

private lemma reverseDigits_of_digits {n r : ℕ} (ds : List ℕ)
    (hd_ne : ds ≠ [])
    (hd_lt : ∀ d ∈ ds, d < 12)
    (hd_last : ds.getLast hd_ne ≠ 0)
    (hn : Nat.ofDigits 12 ds = n)
    (hr : Nat.ofDigits 12 ds.reverse = r) :
    reverseDigits n = r := by
  unfold reverseDigits
  have hdig : Nat.digits 12 n = ds := by
    rw [← hn]
    exact Nat.digits_ofDigits 12 (by omega) ds hd_lt (fun _ => hd_last)
  rw [hdig, hr]

private lemma step_and_ne {n next : ℕ} (r : ℕ) (ds : List ℕ)
    (hd_ne : ds ≠ [])
    (hd_lt : ∀ d ∈ ds, d < 12)
    (hd_last : ds.getLast hd_ne ≠ 0)
    (hn : Nat.ofDigits 12 ds = n)
    (hr : Nat.ofDigits 12 ds.reverse = r)
    (hnext : n + r = next)
    (hne : n ≠ r) :
    step n = next ∧ n ≠ reverseDigits n := by
  have hrev := reverseDigits_of_digits ds hd_ne hd_lt hd_last hn hr
  exact ⟨by unfold step; rw [hrev, hnext], by rw [hrev]; exact hne⟩

private lemma step_0 : step 237 = 1618 ∧ 237 ≠ reverseDigits 237 :=
  step_and_ne 1381 [9, 7, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_1 : step 1618 = 3093 ∧ 1618 ≠ reverseDigits 1618 :=
  step_and_ne 1475 [10, 2, 11] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_2 : step 3093 = 19474 ∧ 3093 ≠ reverseDigits 3093 :=
  step_and_ne 16381 [9, 5, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_3 : step 19474 = 37089 ∧ 19474 ≠ reverseDigits 19474 :=
  step_and_ne 17615 [10, 2, 3, 11] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_4 : step 37089 = 234910 ∧ 37089 ≠ reverseDigits 37089 :=
  step_and_ne 197821 [9, 6, 5, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_5 : step 234910 = 449085 ∧ 234910 ≠ reverseDigits 234910 :=
  step_and_ne 214175 [10, 3, 11, 3, 11] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_6 : step 449085 = 2852122 ∧ 449085 ≠ reverseDigits 449085 :=
  step_and_ne 2403037 [9, 7, 10, 7, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_7 : step 2852122 = 5434689 ∧ 2852122 ≠ reverseDigits 2852122 :=
  step_and_ne 2582567 [10, 4, 6, 6, 5, 11] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_8 : step 5434689 = 34800142 ∧ 5434689 ≠ reverseDigits 5434689 :=
  step_and_ne 29365453 [9, 10, 0, 1, 10, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_9 : step 34800142 = 66634893 ∧ 34800142 ≠ reverseDigits 34800142 :=
  step_and_ne 31834751 [10, 7, 11, 2, 10, 7, 11] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_10 : step 66634893 = 400687222 ∧ 66634893 ≠ reverseDigits 66634893 :=
  step_and_ne 334052329 [9, 3, 10, 5, 9, 3, 10, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_11 : step 400687222 = 762556665 ∧ 400687222 ≠ reverseDigits 400687222 :=
  step_and_ne 361869443 [10, 1, 2, 3, 3, 2, 2, 11] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_12 : step 762556665 = 4789287958 ∧ 762556665 ≠ reverseDigits 762556665 :=
  step_and_ne 4026731293 [9, 4, 4, 6, 6, 4, 3, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_13 : step 4789287958 = 9151332957 ∧ 4789287958 ≠ reverseDigits 4789287958 :=
  step_and_ne 4362044999 [10, 1, 8, 10, 0, 11, 7, 1, 11] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_14 : step 9151332957 = 57017099386 ∧ 9151332957 ≠ reverseDigits 9151332957 :=
  step_and_ne 47865766429 [9, 3, 3, 10, 1, 9, 4, 3, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_15 : step 57017099386 = 108874646517 ∧ 57017099386 ≠ reverseDigits 57017099386 :=
  step_and_ne 51857547131 [10, 0, 7, 2, 11, 10, 2, 7, 0, 11] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_16 : step 108874646517 = 672359296882 ∧ 108874646517 ≠ reverseDigits 108874646517 :=
  step_and_ne 563484650365 [9, 1, 2, 5, 9, 10, 5, 2, 1, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_17 : step 672359296882 = 1344679798436 ∧ 672359296882 ≠ reverseDigits 672359296882 :=
  step_and_ne 672320501554 [10, 10, 3, 7, 2, 9, 3, 8, 3, 10, 10] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_18 : step 1344679798436 = 7883645924817 ∧ 1344679798436 ≠ reverseDigits 1344679798436 :=
  step_and_ne 6538966126381 [8, 9, 7, 3, 6, 6, 6, 3, 7, 8, 9, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_19 : step 7883645924817 = 14967917326687 ∧ 7883645924817 ≠ reverseDigits 7883645924817 :=
  step_and_ne 7084271401870 [9, 6, 4, 11, 9, 0, 1, 10, 10, 3, 7, 10] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_20 : step 14967917326687 = 79411930609232 ∧ 14967917326687 ≠ reverseDigits 14967917326687 :=
  step_and_ne 64444013282545 [7, 2, 8, 9, 8, 2, 1, 7, 10, 8, 1, 8, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_21 : step 79411930609232 = 158757249619696 ∧ 79411930609232 ≠ reverseDigits 79411930609232 :=
  step_and_ne 79345319010464 [8, 10, 9, 5, 7, 10, 2, 9, 6, 6, 10, 10, 8] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_22 : step 158757249619696 = 672933002123837 ∧ 158757249619696 ≠ reverseDigits 158757249619696 :=
  step_and_ne 514175752504141 [4, 9, 8, 0, 2, 8, 5, 7, 2, 0, 8, 9, 5, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_23 : step 672933002123837 = 1230761161574711 ∧ 672933002123837 ≠ reverseDigits 672933002123837 :=
  step_and_ne 557828159450874 [5, 2, 6, 9, 2, 10, 0, 1, 11, 2, 8, 5, 3, 6] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_24 : step 1230761161574711 = 2460779347622986 ∧ 1230761161574711 ≠ reverseDigits 1230761161574711 :=
  step_and_ne 1230018186048275 [11, 5, 11, 5, 5, 9, 2, 1, 9, 5, 5, 0, 6, 11] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma step_25 : step 2460779347622986 = 15308789065816883 ∧ 2460779347622986 ≠ reverseDigits 2460779347622986 :=
  step_and_ne 12848009718193897 [10, 0, 0, 11, 10, 6, 4, 3, 6, 11, 10, 11, 11, 10, 1] (by decide) (by decide) (by decide) (by norm_num [Nat.ofDigits]) (by norm_num [Nat.ofDigits]) (by norm_num) (by norm_num)

private lemma iter_val (k : ℕ) (hk : k ≤ 25) :
    step^[k] 237 ≠ reverseDigits (step^[k] 237) := by
  have h0 : step^[0] 237 = 237 := rfl
  have h1 : step^[1] 237 = 1618 := by rw [Function.iterate_succ_apply', h0]; exact step_0.1
  have h2 : step^[2] 237 = 3093 := by rw [Function.iterate_succ_apply', h1]; exact step_1.1
  have h3 : step^[3] 237 = 19474 := by rw [Function.iterate_succ_apply', h2]; exact step_2.1
  have h4 : step^[4] 237 = 37089 := by rw [Function.iterate_succ_apply', h3]; exact step_3.1
  have h5 : step^[5] 237 = 234910 := by rw [Function.iterate_succ_apply', h4]; exact step_4.1
  have h6 : step^[6] 237 = 449085 := by rw [Function.iterate_succ_apply', h5]; exact step_5.1
  have h7 : step^[7] 237 = 2852122 := by rw [Function.iterate_succ_apply', h6]; exact step_6.1
  have h8 : step^[8] 237 = 5434689 := by rw [Function.iterate_succ_apply', h7]; exact step_7.1
  have h9 : step^[9] 237 = 34800142 := by rw [Function.iterate_succ_apply', h8]; exact step_8.1
  have h10 : step^[10] 237 = 66634893 := by rw [Function.iterate_succ_apply', h9]; exact step_9.1
  have h11 : step^[11] 237 = 400687222 := by rw [Function.iterate_succ_apply', h10]; exact step_10.1
  have h12 : step^[12] 237 = 762556665 := by rw [Function.iterate_succ_apply', h11]; exact step_11.1
  have h13 : step^[13] 237 = 4789287958 := by rw [Function.iterate_succ_apply', h12]; exact step_12.1
  have h14 : step^[14] 237 = 9151332957 := by rw [Function.iterate_succ_apply', h13]; exact step_13.1
  have h15 : step^[15] 237 = 57017099386 := by rw [Function.iterate_succ_apply', h14]; exact step_14.1
  have h16 : step^[16] 237 = 108874646517 := by rw [Function.iterate_succ_apply', h15]; exact step_15.1
  have h17 : step^[17] 237 = 672359296882 := by rw [Function.iterate_succ_apply', h16]; exact step_16.1
  have h18 : step^[18] 237 = 1344679798436 := by rw [Function.iterate_succ_apply', h17]; exact step_17.1
  have h19 : step^[19] 237 = 7883645924817 := by rw [Function.iterate_succ_apply', h18]; exact step_18.1
  have h20 : step^[20] 237 = 14967917326687 := by rw [Function.iterate_succ_apply', h19]; exact step_19.1
  have h21 : step^[21] 237 = 79411930609232 := by rw [Function.iterate_succ_apply', h20]; exact step_20.1
  have h22 : step^[22] 237 = 158757249619696 := by rw [Function.iterate_succ_apply', h21]; exact step_21.1
  have h23 : step^[23] 237 = 672933002123837 := by rw [Function.iterate_succ_apply', h22]; exact step_22.1
  have h24 : step^[24] 237 = 1230761161574711 := by rw [Function.iterate_succ_apply', h23]; exact step_23.1
  have h25 : step^[25] 237 = 2460779347622986 := by rw [Function.iterate_succ_apply', h24]; exact step_24.1
  interval_cases k
  · rw [h0]; exact step_0.2
  · rw [h1]; exact step_1.2
  · rw [h2]; exact step_2.2
  · rw [h3]; exact step_3.2
  · rw [h4]; exact step_4.2
  · rw [h5]; exact step_5.2
  · rw [h6]; exact step_6.2
  · rw [h7]; exact step_7.2
  · rw [h8]; exact step_8.2
  · rw [h9]; exact step_9.2
  · rw [h10]; exact step_10.2
  · rw [h11]; exact step_11.2
  · rw [h12]; exact step_12.2
  · rw [h13]; exact step_13.2
  · rw [h14]; exact step_14.2
  · rw [h15]; exact step_15.2
  · rw [h16]; exact step_16.2
  · rw [h17]; exact step_17.2
  · rw [h18]; exact step_18.2
  · rw [h19]; exact step_19.2
  · rw [h20]; exact step_20.2
  · rw [h21]; exact step_21.2
  · rw [h22]; exact step_22.2
  · rw [h23]; exact step_23.2
  · rw [h24]; exact step_24.2
  · rw [h25]; exact step_25.2

end OMA.P_oeis_a253241_R1_H1

theorem OMA.solution : OMA.R_oeis_a253241_R1.H1 :=
  OMA.P_oeis_a253241_R1_H1.iter_val

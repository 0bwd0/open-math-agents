import OMAReductions.R_oeis_a004000_R2
import Mathlib

/-!
# Step oeis-a004000.R2.H1: the finite part of the RATS conjecture

Reduction oeis-a004000.R2 splits the target into H1 (the conclusion for 1 <= m <= 1000, a
finite claim) and H2 (the open core, m > 1000). This file proves H1.

Certificate: the orbit graph of `rats` on the values reached from 1, 2, ..., 1000 has 1151
vertices; every vertex reaches either a value on the orbit of 1 or one of the four cycles
(periods 2, 2, 8, 18) listed in the OEIS entry. Each vertex gets a lemma `g_v`, built
backwards from the cycles and from the orbit of 1, and every edge is one kernel
computation in the insertion-sorted form `rrats`: the `mergeSort` inside the statement's
`sortDigits` is well-founded recursive and does not reduce in the kernel, while
`List.insertionSort` does, and `rats_eq_rrats` bridges the two once.

Credit: @ehsanmok
-/

open OMA.S_oeis_a004000

namespace OMA.R2H1

def rrats (n : ℕ) : ℕ := Nat.ofDigits 10 (((Nat.digits 10 (n + rev n)).insertionSort (· ≤ ·))).reverse

lemma rats_eq_rrats (n : ℕ) : rats n = rrats n := by
  unfold rats sortDigits rrats
  rw [List.mergeSort_eq_insertionSort]

lemma rats_iter_eq (k x : ℕ) : rats^[k] x = rrats^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rats_eq_rrats, ih]

def good (m : ℕ) : Prop :=
  (∃ i j : ℕ, rats^[i] m = rats^[j] 1) ∨ (∃ i p : ℕ, 0 < p ∧ rats^[i + p] m = rats^[i] m)

def goodr (m : ℕ) : Prop :=
  (∃ i j : ℕ, rrats^[i] m = rrats^[j] 1) ∨ (∃ i p : ℕ, 0 < p ∧ rrats^[i + p] m = rrats^[i] m)

lemma goodr_good (m : ℕ) (h : goodr m) : good m := by
  simpa only [good, goodr, rats_iter_eq] using h

lemma prer {A B : ℕ} (h : rrats A = B) (hb : goodr B) : goodr A := by
  rcases hb with ⟨i, j, hij⟩ | ⟨i, p, hp, hij⟩
  · exact Or.inl ⟨i.succ, j, by rw [Function.iterate_succ_apply, h, hij]⟩
  · refine Or.inr ⟨i.succ, p, hp, ?_⟩
    rw [Nat.succ_add, Function.iterate_succ_apply, h, hij, Function.iterate_succ_apply, h]

set_option maxRecDepth 100000 in
lemma g_1 : goodr 1 := by
  refine Or.inl ⟨0, 0, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_2 : goodr 2 := by
  refine Or.inl ⟨0, 1, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_4 : goodr 4 := by
  refine Or.inl ⟨0, 2, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_8 : goodr 8 := by
  refine Or.inl ⟨0, 3, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_16 : goodr 16 := by
  refine Or.inl ⟨0, 4, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_77 : goodr 77 := by
  refine Or.inl ⟨0, 5, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_145 : goodr 145 := by
  refine Or.inl ⟨0, 6, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_668 : goodr 668 := by
  refine Or.inl ⟨0, 7, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_1345 : goodr 1345 := by
  refine Or.inl ⟨0, 8, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_6677 : goodr 6677 := by
  refine Or.inl ⟨0, 9, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_13444 : goodr 13444 := by
  refine Or.inl ⟨0, 10, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_556667777 : goodr 556667777 := by
  refine Or.inl ⟨0, 19, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_444 : goodr 444 := by
  refine Or.inr ⟨0, 8, by decide, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_222 : goodr 222 := prer (by decide) g_444
set_option maxRecDepth 100000 in
lemma g_111 : goodr 111 := prer (by decide) g_222
set_option maxRecDepth 100000 in
lemma g_44556 : goodr 44556 := prer (by decide) g_111
set_option maxRecDepth 100000 in
lemma g_12333 : goodr 12333 := prer (by decide) g_44556
set_option maxRecDepth 100000 in
lemma g_3489 : goodr 3489 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_1677 : goodr 1677 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_888 : goodr 888 := prer (by decide) g_1677
set_option maxRecDepth 100000 in
lemma g_117 : goodr 117 := by
  refine Or.inr ⟨0, 2, by decide, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_288 : goodr 288 := prer (by decide) g_117
set_option maxRecDepth 100000 in
lemma g_4444 : goodr 4444 := by
  refine Or.inr ⟨0, 18, by decide, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_1223 : goodr 1223 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_11119 : goodr 11119 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_11999 : goodr 11999 := prer (by decide) g_11119
set_option maxRecDepth 100000 in
lemma g_1112278888 : goodr 1112278888 := prer (by decide) g_11999
set_option maxRecDepth 100000 in
lemma g_233444489 : goodr 233444489 := prer (by decide) g_1112278888
set_option maxRecDepth 100000 in
lemma g_156667777 : goodr 156667777 := prer (by decide) g_233444489
set_option maxRecDepth 100000 in
lemma g_77888888 : goodr 77888888 := prer (by decide) g_156667777
set_option maxRecDepth 100000 in
lemma g_13444447 : goodr 13444447 := prer (by decide) g_77888888
set_option maxRecDepth 100000 in
lemma g_4558889 : goodr 4558889 := prer (by decide) g_13444447
set_option maxRecDepth 100000 in
lemma g_1177777 : goodr 1177777 := prer (by decide) g_4558889
set_option maxRecDepth 100000 in
lemma g_1788899 : goodr 1788899 := prer (by decide) g_1177777
set_option maxRecDepth 100000 in
lemma g_889999 : goodr 889999 := prer (by decide) g_1788899
set_option maxRecDepth 100000 in
lemma g_444455 : goodr 444455 := prer (by decide) g_889999
set_option maxRecDepth 100000 in
lemma g_112333 : goodr 112333 := prer (by decide) g_444455
set_option maxRecDepth 100000 in
lemma g_34589 : goodr 34589 := prer (by decide) g_112333
set_option maxRecDepth 100000 in
lemma g_16777 : goodr 16777 := prer (by decide) g_34589
set_option maxRecDepth 100000 in
lemma g_8888 : goodr 8888 := prer (by decide) g_16777
set_option maxRecDepth 100000 in
lemma g_156 : goodr 156 := by
  refine Or.inr ⟨0, 2, by decide, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_78 : goodr 78 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_5 : goodr 5 := prer (by decide) g_1
set_option maxRecDepth 100000 in
lemma g_25 : goodr 25 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_34 : goodr 34 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_43 : goodr 43 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_52 : goodr 52 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_59 : goodr 59 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_61 : goodr 61 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_68 : goodr 68 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_69 : goodr 69 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_70 : goodr 70 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_86 : goodr 86 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_87 : goodr 87 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_95 : goodr 95 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_96 : goodr 96 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_106 : goodr 106 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_123 : goodr 123 := prer (by decide) g_444
set_option maxRecDepth 100000 in
lemma g_147 : goodr 147 := prer (by decide) g_888
set_option maxRecDepth 100000 in
lemma g_152 : goodr 152 := prer (by decide) g_34
set_option maxRecDepth 100000 in
lemma g_159 : goodr 159 := prer (by decide) g_111
set_option maxRecDepth 100000 in
lemma g_189 : goodr 189 := prer (by decide) g_117
set_option maxRecDepth 100000 in
lemma g_198 : goodr 198 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_205 : goodr 205 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_210 : goodr 210 := prer (by decide) g_222
set_option maxRecDepth 100000 in
lemma g_216 : goodr 216 := prer (by decide) g_288
set_option maxRecDepth 100000 in
lemma g_244 : goodr 244 := prer (by decide) g_668
set_option maxRecDepth 100000 in
lemma g_246 : goodr 246 := prer (by decide) g_888
set_option maxRecDepth 100000 in
lemma g_251 : goodr 251 := prer (by decide) g_34
set_option maxRecDepth 100000 in
lemma g_255 : goodr 255 := prer (by decide) g_78
set_option maxRecDepth 100000 in
lemma g_258 : goodr 258 := prer (by decide) g_111
set_option maxRecDepth 100000 in
lemma g_297 : goodr 297 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_304 : goodr 304 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_311 : goodr 311 := prer (by decide) g_244
set_option maxRecDepth 100000 in
lemma g_312 : goodr 312 := prer (by decide) g_255
set_option maxRecDepth 100000 in
lemma g_315 : goodr 315 := prer (by decide) g_288
set_option maxRecDepth 100000 in
lemma g_319 : goodr 319 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_321 : goodr 321 := prer (by decide) g_444
set_option maxRecDepth 100000 in
lemma g_343 : goodr 343 := prer (by decide) g_668
set_option maxRecDepth 100000 in
lemma g_345 : goodr 345 := prer (by decide) g_888
set_option maxRecDepth 100000 in
lemma g_350 : goodr 350 := prer (by decide) g_34
set_option maxRecDepth 100000 in
lemma g_354 : goodr 354 := prer (by decide) g_78
set_option maxRecDepth 100000 in
lemma g_357 : goodr 357 := prer (by decide) g_111
set_option maxRecDepth 100000 in
lemma g_387 : goodr 387 := prer (by decide) g_117
set_option maxRecDepth 100000 in
lemma g_4488 : goodr 4488 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_396 : goodr 396 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_403 : goodr 403 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_410 : goodr 410 := prer (by decide) g_244
set_option maxRecDepth 100000 in
lemma g_411 : goodr 411 := prer (by decide) g_255
set_option maxRecDepth 100000 in
lemma g_414 : goodr 414 := prer (by decide) g_288
set_option maxRecDepth 100000 in
lemma g_418 : goodr 418 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_420 : goodr 420 := prer (by decide) g_444
set_option maxRecDepth 100000 in
lemma g_442 : goodr 442 := prer (by decide) g_668
set_option maxRecDepth 100000 in
lemma g_456 : goodr 456 := prer (by decide) g_111
set_option maxRecDepth 100000 in
lemma g_453 : goodr 453 := prer (by decide) g_78
set_option maxRecDepth 100000 in
lemma g_471 : goodr 471 := prer (by decide) g_456
set_option maxRecDepth 100000 in
lemma g_479 : goodr 479 := prer (by decide) g_1345
set_option maxRecDepth 100000 in
lemma g_480 : goodr 480 := prer (by decide) g_456
set_option maxRecDepth 100000 in
lemma g_486 : goodr 486 := prer (by decide) g_117
set_option maxRecDepth 100000 in
lemma g_495 : goodr 495 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_502 : goodr 502 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_510 : goodr 510 := prer (by decide) g_255
set_option maxRecDepth 100000 in
lemma g_513 : goodr 513 := prer (by decide) g_288
set_option maxRecDepth 100000 in
lemma g_517 : goodr 517 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_541 : goodr 541 := prer (by decide) g_668
set_option maxRecDepth 100000 in
lemma g_543 : goodr 543 := prer (by decide) g_888
set_option maxRecDepth 100000 in
lemma g_552 : goodr 552 := prer (by decide) g_78
set_option maxRecDepth 100000 in
lemma g_555 : goodr 555 := prer (by decide) g_111
set_option maxRecDepth 100000 in
lemma g_569 : goodr 569 := prer (by decide) g_1345
set_option maxRecDepth 100000 in
lemma g_570 : goodr 570 := prer (by decide) g_456
set_option maxRecDepth 100000 in
lemma g_578 : goodr 578 := prer (by decide) g_1345
set_option maxRecDepth 100000 in
lemma g_585 : goodr 585 := prer (by decide) g_117
set_option maxRecDepth 100000 in
lemma g_594 : goodr 594 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_601 : goodr 601 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_612 : goodr 612 := prer (by decide) g_288
set_option maxRecDepth 100000 in
lemma g_616 : goodr 616 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_640 : goodr 640 := prer (by decide) g_668
set_option maxRecDepth 100000 in
lemma g_642 : goodr 642 := prer (by decide) g_888
set_option maxRecDepth 100000 in
lemma g_651 : goodr 651 := prer (by decide) g_78
set_option maxRecDepth 100000 in
lemma g_654 : goodr 654 := prer (by decide) g_111
set_option maxRecDepth 100000 in
lemma g_677 : goodr 677 := prer (by decide) g_1345
set_option maxRecDepth 100000 in
lemma g_684 : goodr 684 := prer (by decide) g_117
set_option maxRecDepth 100000 in
lemma g_693 : goodr 693 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_700 : goodr 700 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_711 : goodr 711 := prer (by decide) g_288
set_option maxRecDepth 100000 in
lemma g_715 : goodr 715 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_730 : goodr 730 := prer (by decide) g_677
set_option maxRecDepth 100000 in
lemma g_741 : goodr 741 := prer (by decide) g_888
set_option maxRecDepth 100000 in
lemma g_750 : goodr 750 := prer (by decide) g_78
set_option maxRecDepth 100000 in
lemma g_753 : goodr 753 := prer (by decide) g_111
set_option maxRecDepth 100000 in
lemma g_767 : goodr 767 := prer (by decide) g_1345
set_option maxRecDepth 100000 in
lemma g_776 : goodr 776 := prer (by decide) g_1345
set_option maxRecDepth 100000 in
lemma g_783 : goodr 783 := prer (by decide) g_117
set_option maxRecDepth 100000 in
lemma g_789 : goodr 789 := prer (by decide) g_1677
set_option maxRecDepth 100000 in
lemma g_792 : goodr 792 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_810 : goodr 810 := prer (by decide) g_288
set_option maxRecDepth 100000 in
lemma g_814 : goodr 814 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_840 : goodr 840 := prer (by decide) g_888
set_option maxRecDepth 100000 in
lemma g_852 : goodr 852 := prer (by decide) g_111
set_option maxRecDepth 100000 in
lemma g_866 : goodr 866 := prer (by decide) g_1345
set_option maxRecDepth 100000 in
lemma g_875 : goodr 875 := prer (by decide) g_1345
set_option maxRecDepth 100000 in
lemma g_882 : goodr 882 := prer (by decide) g_117
set_option maxRecDepth 100000 in
lemma g_891 : goodr 891 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_913 : goodr 913 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_951 : goodr 951 := prer (by decide) g_111
set_option maxRecDepth 100000 in
lemma g_965 : goodr 965 := prer (by decide) g_1345
set_option maxRecDepth 100000 in
lemma g_974 : goodr 974 := prer (by decide) g_1345
set_option maxRecDepth 100000 in
lemma g_981 : goodr 981 := prer (by decide) g_117
set_option maxRecDepth 100000 in
lemma g_987 : goodr 987 := prer (by decide) g_1677
set_option maxRecDepth 100000 in
lemma g_990 : goodr 990 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1119 : goodr 1119 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_1133 : goodr 1133 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_1156 : goodr 1156 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1177 : goodr 1177 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_1227 : goodr 1227 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1229 : goodr 1229 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1239 : goodr 1239 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1377 : goodr 1377 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1447 : goodr 1447 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_1449 : goodr 1449 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_5577 : goodr 5577 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_5588 : goodr 5588 := prer (by decide) g_13444
set_option maxRecDepth 100000 in
lemma g_1557 : goodr 1557 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1578 : goodr 1578 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_879 : goodr 879 := prer (by decide) g_1578
set_option maxRecDepth 100000 in
lemma g_1669 : goodr 1669 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1889 : goodr 1889 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_2222 : goodr 2222 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_2266 : goodr 2266 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_14559 : goodr 14559 := prer (by decide) g_111
set_option maxRecDepth 100000 in
lemma g_6666 : goodr 6666 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_4589 : goodr 4589 := prer (by decide) g_13444
set_option maxRecDepth 100000 in
lemma g_3333 : goodr 3333 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_44446 : goodr 44446 := prer (by decide) g_1889
set_option maxRecDepth 100000 in
lemma g_11889 : goodr 11889 := prer (by decide) g_117
set_option maxRecDepth 100000 in
lemma g_7799 : goodr 7799 := prer (by decide) g_16777
set_option maxRecDepth 100000 in
lemma g_123334444 : goodr 123334444 := prer (by decide) g_556667777
set_option maxRecDepth 100000 in
lemma g_39 : goodr 39 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_48 : goodr 48 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_57 : goodr 57 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_66 : goodr 66 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_75 : goodr 75 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_84 : goodr 84 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_93 : goodr 93 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_99 : goodr 99 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_105 : goodr 105 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_108 : goodr 108 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_113 : goodr 113 := prer (by decide) g_244
set_option maxRecDepth 100000 in
lemma g_114 : goodr 114 := prer (by decide) g_255
set_option maxRecDepth 100000 in
lemma g_120 : goodr 120 := prer (by decide) g_114
set_option maxRecDepth 100000 in
lemma g_136 : goodr 136 := prer (by decide) g_677
set_option maxRecDepth 100000 in
lemma g_169 : goodr 169 := prer (by decide) g_113
set_option maxRecDepth 100000 in
lemma g_174 : goodr 174 := prer (by decide) g_456
set_option maxRecDepth 100000 in
lemma g_183 : goodr 183 := prer (by decide) g_456
set_option maxRecDepth 100000 in
lemma g_188 : goodr 188 := prer (by decide) g_169
set_option maxRecDepth 100000 in
lemma g_204 : goodr 204 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_207 : goodr 207 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_212 : goodr 212 := prer (by decide) g_244
set_option maxRecDepth 100000 in
lemma g_213 : goodr 213 := prer (by decide) g_255
set_option maxRecDepth 100000 in
lemma g_235 : goodr 235 := prer (by decide) g_677
set_option maxRecDepth 100000 in
lemma g_249 : goodr 249 := prer (by decide) g_1119
set_option maxRecDepth 100000 in
lemma g_268 : goodr 268 := prer (by decide) g_113
set_option maxRecDepth 100000 in
lemma g_273 : goodr 273 := prer (by decide) g_456
set_option maxRecDepth 100000 in
lemma g_282 : goodr 282 := prer (by decide) g_456
set_option maxRecDepth 100000 in
lemma g_287 : goodr 287 := prer (by decide) g_169
set_option maxRecDepth 100000 in
lemma g_303 : goodr 303 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_306 : goodr 306 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_334 : goodr 334 := prer (by decide) g_677
set_option maxRecDepth 100000 in
lemma g_339 : goodr 339 := prer (by decide) g_1227
set_option maxRecDepth 100000 in
lemma g_348 : goodr 348 := prer (by decide) g_1119
set_option maxRecDepth 100000 in
lemma g_349 : goodr 349 := prer (by decide) g_1229
set_option maxRecDepth 100000 in
lemma g_367 : goodr 367 := prer (by decide) g_113
set_option maxRecDepth 100000 in
lemma g_372 : goodr 372 := prer (by decide) g_456
set_option maxRecDepth 100000 in
lemma g_381 : goodr 381 := prer (by decide) g_456
set_option maxRecDepth 100000 in
lemma g_386 : goodr 386 := prer (by decide) g_169
set_option maxRecDepth 100000 in
lemma g_390 : goodr 390 := prer (by decide) g_348
set_option maxRecDepth 100000 in
lemma g_399 : goodr 399 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_402 : goodr 402 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_405 : goodr 405 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_409 : goodr 409 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_433 : goodr 433 := prer (by decide) g_677
set_option maxRecDepth 100000 in
lemma g_438 : goodr 438 := prer (by decide) g_1227
set_option maxRecDepth 100000 in
lemma g_448 : goodr 448 := prer (by decide) g_1229
set_option maxRecDepth 100000 in
lemma g_440 : goodr 440 := prer (by decide) g_448
set_option maxRecDepth 100000 in
lemma g_447 : goodr 447 := prer (by decide) g_1119
set_option maxRecDepth 100000 in
lemma g_466 : goodr 466 := prer (by decide) g_113
set_option maxRecDepth 100000 in
lemma g_485 : goodr 485 := prer (by decide) g_169
set_option maxRecDepth 100000 in
lemma g_498 : goodr 498 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_501 : goodr 501 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_504 : goodr 504 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_508 : goodr 508 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_521 : goodr 521 := prer (by decide) g_466
set_option maxRecDepth 100000 in
lemma g_532 : goodr 532 := prer (by decide) g_677
set_option maxRecDepth 100000 in
lemma g_537 : goodr 537 := prer (by decide) g_1227
set_option maxRecDepth 100000 in
lemma g_539 : goodr 539 := prer (by decide) g_1447
set_option maxRecDepth 100000 in
lemma g_546 : goodr 546 := prer (by decide) g_1119
set_option maxRecDepth 100000 in
lemma g_547 : goodr 547 := prer (by decide) g_1229
set_option maxRecDepth 100000 in
lemma g_549 : goodr 549 := prer (by decide) g_1449
set_option maxRecDepth 100000 in
lemma g_565 : goodr 565 := prer (by decide) g_113
set_option maxRecDepth 100000 in
lemma g_584 : goodr 584 := prer (by decide) g_169
set_option maxRecDepth 100000 in
lemma g_597 : goodr 597 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_600 : goodr 600 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_603 : goodr 603 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_607 : goodr 607 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_620 : goodr 620 := prer (by decide) g_466
set_option maxRecDepth 100000 in
lemma g_631 : goodr 631 := prer (by decide) g_677
set_option maxRecDepth 100000 in
lemma g_636 : goodr 636 := prer (by decide) g_1227
set_option maxRecDepth 100000 in
lemma g_638 : goodr 638 := prer (by decide) g_1447
set_option maxRecDepth 100000 in
lemma g_639 : goodr 639 := prer (by decide) g_1557
set_option maxRecDepth 100000 in
lemma g_645 : goodr 645 := prer (by decide) g_1119
set_option maxRecDepth 100000 in
lemma g_646 : goodr 646 := prer (by decide) g_1229
set_option maxRecDepth 100000 in
lemma g_648 : goodr 648 := prer (by decide) g_1449
set_option maxRecDepth 100000 in
lemma g_659 : goodr 659 := prer (by decide) g_1156
set_option maxRecDepth 100000 in
lemma g_664 : goodr 664 := prer (by decide) g_113
set_option maxRecDepth 100000 in
lemma g_683 : goodr 683 := prer (by decide) g_169
set_option maxRecDepth 100000 in
lemma g_696 : goodr 696 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_702 : goodr 702 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_706 : goodr 706 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_735 : goodr 735 := prer (by decide) g_1227
set_option maxRecDepth 100000 in
lemma g_737 : goodr 737 := prer (by decide) g_1447
set_option maxRecDepth 100000 in
lemma g_738 : goodr 738 := prer (by decide) g_1557
set_option maxRecDepth 100000 in
lemma g_744 : goodr 744 := prer (by decide) g_1119
set_option maxRecDepth 100000 in
lemma g_745 : goodr 745 := prer (by decide) g_1229
set_option maxRecDepth 100000 in
lemma g_747 : goodr 747 := prer (by decide) g_1449
set_option maxRecDepth 100000 in
lemma g_749 : goodr 749 := prer (by decide) g_1669
set_option maxRecDepth 100000 in
lemma g_758 : goodr 758 := prer (by decide) g_1156
set_option maxRecDepth 100000 in
lemma g_763 : goodr 763 := prer (by decide) g_113
set_option maxRecDepth 100000 in
lemma g_782 : goodr 782 := prer (by decide) g_169
set_option maxRecDepth 100000 in
lemma g_795 : goodr 795 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_801 : goodr 801 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_805 : goodr 805 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_809 : goodr 809 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_819 : goodr 819 := prer (by decide) g_1377
set_option maxRecDepth 100000 in
lemma g_834 : goodr 834 := prer (by decide) g_1227
set_option maxRecDepth 100000 in
lemma g_836 : goodr 836 := prer (by decide) g_1447
set_option maxRecDepth 100000 in
lemma g_837 : goodr 837 := prer (by decide) g_1557
set_option maxRecDepth 100000 in
lemma g_843 : goodr 843 := prer (by decide) g_1119
set_option maxRecDepth 100000 in
lemma g_844 : goodr 844 := prer (by decide) g_1229
set_option maxRecDepth 100000 in
lemma g_846 : goodr 846 := prer (by decide) g_1449
set_option maxRecDepth 100000 in
lemma g_848 : goodr 848 := prer (by decide) g_1669
set_option maxRecDepth 100000 in
lemma g_857 : goodr 857 := prer (by decide) g_1156
set_option maxRecDepth 100000 in
lemma g_862 : goodr 862 := prer (by decide) g_113
set_option maxRecDepth 100000 in
lemma g_881 : goodr 881 := prer (by decide) g_169
set_option maxRecDepth 100000 in
lemma g_894 : goodr 894 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_900 : goodr 900 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_904 : goodr 904 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_908 : goodr 908 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_918 : goodr 918 := prer (by decide) g_1377
set_option maxRecDepth 100000 in
lemma g_933 : goodr 933 := prer (by decide) g_1227
set_option maxRecDepth 100000 in
lemma g_935 : goodr 935 := prer (by decide) g_1447
set_option maxRecDepth 100000 in
lemma g_936 : goodr 936 := prer (by decide) g_1557
set_option maxRecDepth 100000 in
lemma g_942 : goodr 942 := prer (by decide) g_1119
set_option maxRecDepth 100000 in
lemma g_943 : goodr 943 := prer (by decide) g_1229
set_option maxRecDepth 100000 in
lemma g_945 : goodr 945 := prer (by decide) g_1449
set_option maxRecDepth 100000 in
lemma g_947 : goodr 947 := prer (by decide) g_1669
set_option maxRecDepth 100000 in
lemma g_949 : goodr 949 := prer (by decide) g_1889
set_option maxRecDepth 100000 in
lemma g_956 : goodr 956 := prer (by decide) g_1156
set_option maxRecDepth 100000 in
lemma g_961 : goodr 961 := prer (by decide) g_113
set_option maxRecDepth 100000 in
lemma g_978 : goodr 978 := prer (by decide) g_1578
set_option maxRecDepth 100000 in
lemma g_980 : goodr 980 := prer (by decide) g_169
set_option maxRecDepth 100000 in
lemma g_993 : goodr 993 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_1111 : goodr 1111 := prer (by decide) g_2222
set_option maxRecDepth 100000 in
lemma g_1115 : goodr 1115 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_1122 : goodr 1122 := prer (by decide) g_3333
set_option maxRecDepth 100000 in
lemma g_1155 : goodr 1155 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_1237 : goodr 1237 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1289 : goodr 1289 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1335 : goodr 1335 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_1344 : goodr 1344 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1366 : goodr 1366 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1389 : goodr 1389 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_17778 : goodr 17778 := prer (by decide) g_14559
set_option maxRecDepth 100000 in
lemma g_5555 : goodr 5555 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1559 : goodr 1559 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1567 : goodr 1567 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_1569 : goodr 1569 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1777 : goodr 1777 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_1779 : goodr 1779 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1788 : goodr 1788 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_2233 : goodr 2233 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_2244 : goodr 2244 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_2288 : goodr 2288 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_18999 : goodr 18999 := prer (by decide) g_11889
set_option maxRecDepth 100000 in
lemma g_55667777 : goodr 55667777 := prer (by decide) g_123334444
set_option maxRecDepth 100000 in
lemma g_11333 : goodr 11333 := prer (by decide) g_44446
set_option maxRecDepth 100000 in
lemma g_15679 : goodr 15679 := prer (by decide) g_11333
set_option maxRecDepth 100000 in
lemma g_15 : goodr 15 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_18 : goodr 18 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_24 : goodr 24 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_27 : goodr 27 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_33 : goodr 33 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_36 : goodr 36 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_42 : goodr 42 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_45 : goodr 45 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_51 : goodr 51 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_54 : goodr 54 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_60 : goodr 60 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_63 : goodr 63 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_72 : goodr 72 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_81 : goodr 81 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_90 : goodr 90 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_102 : goodr 102 := prer (by decide) g_33
set_option maxRecDepth 100000 in
lemma g_122 : goodr 122 := prer (by decide) g_334
set_option maxRecDepth 100000 in
lemma g_125 : goodr 125 := prer (by decide) g_466
set_option maxRecDepth 100000 in
lemma g_129 : goodr 129 := prer (by decide) g_15
set_option maxRecDepth 100000 in
lemma g_143 : goodr 143 := prer (by decide) g_448
set_option maxRecDepth 100000 in
lemma g_153 : goodr 153 := prer (by decide) g_45
set_option maxRecDepth 100000 in
lemma g_160 : goodr 160 := prer (by decide) g_122
set_option maxRecDepth 100000 in
lemma g_168 : goodr 168 := prer (by decide) g_129
set_option maxRecDepth 100000 in
lemma g_192 : goodr 192 := prer (by decide) g_348
set_option maxRecDepth 100000 in
lemma g_201 : goodr 201 := prer (by decide) g_33
set_option maxRecDepth 100000 in
lemma g_209 : goodr 209 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_221 : goodr 221 := prer (by decide) g_334
set_option maxRecDepth 100000 in
lemma g_224 : goodr 224 := prer (by decide) g_466
set_option maxRecDepth 100000 in
lemma g_228 : goodr 228 := prer (by decide) g_15
set_option maxRecDepth 100000 in
lemma g_229 : goodr 229 := prer (by decide) g_1115
set_option maxRecDepth 100000 in
lemma g_240 : goodr 240 := prer (by decide) g_228
set_option maxRecDepth 100000 in
lemma g_242 : goodr 242 := prer (by decide) g_448
set_option maxRecDepth 100000 in
lemma g_252 : goodr 252 := prer (by decide) g_45
set_option maxRecDepth 100000 in
lemma g_267 : goodr 267 := prer (by decide) g_129
set_option maxRecDepth 100000 in
lemma g_291 : goodr 291 := prer (by decide) g_348
set_option maxRecDepth 100000 in
lemma g_300 : goodr 300 := prer (by decide) g_33
set_option maxRecDepth 100000 in
lemma g_308 : goodr 308 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_309 : goodr 309 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_320 : goodr 320 := prer (by decide) g_334
set_option maxRecDepth 100000 in
lemma g_323 : goodr 323 := prer (by decide) g_466
set_option maxRecDepth 100000 in
lemma g_327 : goodr 327 := prer (by decide) g_15
set_option maxRecDepth 100000 in
lemma g_328 : goodr 328 := prer (by decide) g_1115
set_option maxRecDepth 100000 in
lemma g_341 : goodr 341 := prer (by decide) g_448
set_option maxRecDepth 100000 in
lemma g_351 : goodr 351 := prer (by decide) g_45
set_option maxRecDepth 100000 in
lemma g_363 : goodr 363 := prer (by decide) g_267
set_option maxRecDepth 100000 in
lemma g_366 : goodr 366 := prer (by decide) g_129
set_option maxRecDepth 100000 in
lemma g_4466 : goodr 4466 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_389 : goodr 389 := prer (by decide) g_1237
set_option maxRecDepth 100000 in
lemma g_407 : goodr 407 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_408 : goodr 408 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_422 : goodr 422 := prer (by decide) g_466
set_option maxRecDepth 100000 in
lemma g_426 : goodr 426 := prer (by decide) g_15
set_option maxRecDepth 100000 in
lemma g_427 : goodr 427 := prer (by decide) g_1115
set_option maxRecDepth 100000 in
lemma g_429 : goodr 429 := prer (by decide) g_1335
set_option maxRecDepth 100000 in
lemma g_450 : goodr 450 := prer (by decide) g_45
set_option maxRecDepth 100000 in
lemma g_462 : goodr 462 := prer (by decide) g_267
set_option maxRecDepth 100000 in
lemma g_465 : goodr 465 := prer (by decide) g_129
set_option maxRecDepth 100000 in
lemma g_488 : goodr 488 := prer (by decide) g_1237
set_option maxRecDepth 100000 in
lemma g_506 : goodr 506 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_507 : goodr 507 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_519 : goodr 519 := prer (by decide) g_1344
set_option maxRecDepth 100000 in
lemma g_523 : goodr 523 := prer (by decide) g_488
set_option maxRecDepth 100000 in
lemma g_525 : goodr 525 := prer (by decide) g_15
set_option maxRecDepth 100000 in
lemma g_526 : goodr 526 := prer (by decide) g_1115
set_option maxRecDepth 100000 in
lemma g_528 : goodr 528 := prer (by decide) g_1335
set_option maxRecDepth 100000 in
lemma g_561 : goodr 561 := prer (by decide) g_267
set_option maxRecDepth 100000 in
lemma g_564 : goodr 564 := prer (by decide) g_129
set_option maxRecDepth 100000 in
lemma g_587 : goodr 587 := prer (by decide) g_1237
set_option maxRecDepth 100000 in
lemma g_605 : goodr 605 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_606 : goodr 606 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_609 : goodr 609 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_618 : goodr 618 := prer (by decide) g_1344
set_option maxRecDepth 100000 in
lemma g_622 : goodr 622 := prer (by decide) g_488
set_option maxRecDepth 100000 in
lemma g_624 : goodr 624 := prer (by decide) g_15
set_option maxRecDepth 100000 in
lemma g_625 : goodr 625 := prer (by decide) g_1115
set_option maxRecDepth 100000 in
lemma g_627 : goodr 627 := prer (by decide) g_1335
set_option maxRecDepth 100000 in
lemma g_649 : goodr 649 := prer (by decide) g_1559
set_option maxRecDepth 100000 in
lemma g_660 : goodr 660 := prer (by decide) g_267
set_option maxRecDepth 100000 in
lemma g_663 : goodr 663 := prer (by decide) g_129
set_option maxRecDepth 100000 in
lemma g_689 : goodr 689 := prer (by decide) g_1567
set_option maxRecDepth 100000 in
lemma g_682 : goodr 682 := prer (by decide) g_689
set_option maxRecDepth 100000 in
lemma g_686 : goodr 686 := prer (by decide) g_1237
set_option maxRecDepth 100000 in
lemma g_699 : goodr 699 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_704 : goodr 704 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_705 : goodr 705 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_708 : goodr 708 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_717 : goodr 717 := prer (by decide) g_1344
set_option maxRecDepth 100000 in
lemma g_719 : goodr 719 := prer (by decide) g_1366
set_option maxRecDepth 100000 in
lemma g_721 : goodr 721 := prer (by decide) g_488
set_option maxRecDepth 100000 in
lemma g_723 : goodr 723 := prer (by decide) g_15
set_option maxRecDepth 100000 in
lemma g_724 : goodr 724 := prer (by decide) g_1115
set_option maxRecDepth 100000 in
lemma g_726 : goodr 726 := prer (by decide) g_1335
set_option maxRecDepth 100000 in
lemma g_732 : goodr 732 := prer (by decide) g_699
set_option maxRecDepth 100000 in
lemma g_748 : goodr 748 := prer (by decide) g_1559
set_option maxRecDepth 100000 in
lemma g_762 : goodr 762 := prer (by decide) g_129
set_option maxRecDepth 100000 in
lemma g_779 : goodr 779 := prer (by decide) g_1567
set_option maxRecDepth 100000 in
lemma g_788 : goodr 788 := prer (by decide) g_1567
set_option maxRecDepth 100000 in
lemma g_781 : goodr 781 := prer (by decide) g_689
set_option maxRecDepth 100000 in
lemma g_785 : goodr 785 := prer (by decide) g_1237
set_option maxRecDepth 100000 in
lemma g_790 : goodr 790 := prer (by decide) g_788
set_option maxRecDepth 100000 in
lemma g_798 : goodr 798 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_803 : goodr 803 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_804 : goodr 804 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_807 : goodr 807 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_816 : goodr 816 := prer (by decide) g_1344
set_option maxRecDepth 100000 in
lemma g_818 : goodr 818 := prer (by decide) g_1366
set_option maxRecDepth 100000 in
lemma g_820 : goodr 820 := prer (by decide) g_488
set_option maxRecDepth 100000 in
lemma g_822 : goodr 822 := prer (by decide) g_15
set_option maxRecDepth 100000 in
lemma g_823 : goodr 823 := prer (by decide) g_1115
set_option maxRecDepth 100000 in
lemma g_825 : goodr 825 := prer (by decide) g_1335
set_option maxRecDepth 100000 in
lemma g_831 : goodr 831 := prer (by decide) g_699
set_option maxRecDepth 100000 in
lemma g_839 : goodr 839 := prer (by decide) g_1777
set_option maxRecDepth 100000 in
lemma g_847 : goodr 847 := prer (by decide) g_1559
set_option maxRecDepth 100000 in
lemma g_849 : goodr 849 := prer (by decide) g_1779
set_option maxRecDepth 100000 in
lemma g_861 : goodr 861 := prer (by decide) g_129
set_option maxRecDepth 100000 in
lemma g_115566 : goodr 115566 := prer (by decide) g_17778
set_option maxRecDepth 100000 in
lemma g_878 : goodr 878 := prer (by decide) g_1567
set_option maxRecDepth 100000 in
lemma g_884 : goodr 884 := prer (by decide) g_1237
set_option maxRecDepth 100000 in
lemma g_887 : goodr 887 := prer (by decide) g_1567
set_option maxRecDepth 100000 in
lemma g_897 : goodr 897 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_902 : goodr 902 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_903 : goodr 903 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_906 : goodr 906 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_915 : goodr 915 := prer (by decide) g_1344
set_option maxRecDepth 100000 in
lemma g_917 : goodr 917 := prer (by decide) g_1366
set_option maxRecDepth 100000 in
lemma g_921 : goodr 921 := prer (by decide) g_15
set_option maxRecDepth 100000 in
lemma g_922 : goodr 922 := prer (by decide) g_1115
set_option maxRecDepth 100000 in
lemma g_924 : goodr 924 := prer (by decide) g_1335
set_option maxRecDepth 100000 in
lemma g_930 : goodr 930 := prer (by decide) g_699
set_option maxRecDepth 100000 in
lemma g_938 : goodr 938 := prer (by decide) g_1777
set_option maxRecDepth 100000 in
lemma g_939 : goodr 939 := prer (by decide) g_1788
set_option maxRecDepth 100000 in
lemma g_946 : goodr 946 := prer (by decide) g_1559
set_option maxRecDepth 100000 in
lemma g_948 : goodr 948 := prer (by decide) g_1779
set_option maxRecDepth 100000 in
lemma g_13333444 : goodr 13333444 := prer (by decide) g_55667777
set_option maxRecDepth 100000 in
lemma g_960 : goodr 960 := prer (by decide) g_129
set_option maxRecDepth 100000 in
lemma g_969 : goodr 969 := prer (by decide) g_1389
set_option maxRecDepth 100000 in
lemma g_977 : goodr 977 := prer (by decide) g_1567
set_option maxRecDepth 100000 in
lemma g_983 : goodr 983 := prer (by decide) g_1237
set_option maxRecDepth 100000 in
lemma g_986 : goodr 986 := prer (by decide) g_1567
set_option maxRecDepth 100000 in
lemma g_996 : goodr 996 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_1112 : goodr 1112 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1113 : goodr 1113 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_1117 : goodr 1117 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_1144 : goodr 1144 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_1225 : goodr 1225 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_1333 : goodr 1333 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_156999 : goodr 156999 := prer (by decide) g_115566
set_option maxRecDepth 100000 in
lemma g_17888 : goodr 17888 := prer (by decide) g_15679
set_option maxRecDepth 100000 in
lemma g_1589 : goodr 1589 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_880 : goodr 880 := prer (by decide) g_689
set_option maxRecDepth 100000 in
lemma g_1679 : goodr 1679 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_9999 : goodr 9999 := prer (by decide) g_18999
set_option maxRecDepth 100000 in
lemma g_6666677 : goodr 6666677 := prer (by decide) g_13333444
set_option maxRecDepth 100000 in
lemma g_3366 : goodr 3366 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_9 : goodr 9 := prer (by decide) g_18
set_option maxRecDepth 100000 in
lemma g_12 : goodr 12 := prer (by decide) g_33
set_option maxRecDepth 100000 in
lemma g_21 : goodr 21 := prer (by decide) g_33
set_option maxRecDepth 100000 in
lemma g_30 : goodr 30 := prer (by decide) g_33
set_option maxRecDepth 100000 in
lemma g_121 : goodr 121 := prer (by decide) g_224
set_option maxRecDepth 100000 in
lemma g_127 : goodr 127 := prer (by decide) g_488
set_option maxRecDepth 100000 in
lemma g_138 : goodr 138 := prer (by decide) g_699
set_option maxRecDepth 100000 in
lemma g_141 : goodr 141 := prer (by decide) g_228
set_option maxRecDepth 100000 in
lemma g_150 : goodr 150 := prer (by decide) g_12
set_option maxRecDepth 100000 in
lemma g_165 : goodr 165 := prer (by decide) g_267
set_option maxRecDepth 100000 in
lemma g_187 : goodr 187 := prer (by decide) g_689
set_option maxRecDepth 100000 in
lemma g_196 : goodr 196 := prer (by decide) g_788
set_option maxRecDepth 100000 in
lemma g_219 : goodr 219 := prer (by decide) g_1113
set_option maxRecDepth 100000 in
lemma g_220 : goodr 220 := prer (by decide) g_224
set_option maxRecDepth 100000 in
lemma g_226 : goodr 226 := prer (by decide) g_488
set_option maxRecDepth 100000 in
lemma g_230 : goodr 230 := prer (by decide) g_226
set_option maxRecDepth 100000 in
lemma g_237 : goodr 237 := prer (by decide) g_699
set_option maxRecDepth 100000 in
lemma g_239 : goodr 239 := prer (by decide) g_1117
set_option maxRecDepth 100000 in
lemma g_259 : goodr 259 := prer (by decide) g_1112
set_option maxRecDepth 100000 in
lemma g_264 : goodr 264 := prer (by decide) g_267
set_option maxRecDepth 100000 in
lemma g_286 : goodr 286 := prer (by decide) g_689
set_option maxRecDepth 100000 in
lemma g_295 : goodr 295 := prer (by decide) g_788
set_option maxRecDepth 100000 in
lemma g_318 : goodr 318 := prer (by decide) g_1113
set_option maxRecDepth 100000 in
lemma g_325 : goodr 325 := prer (by decide) g_488
set_option maxRecDepth 100000 in
lemma g_329 : goodr 329 := prer (by decide) g_1225
set_option maxRecDepth 100000 in
lemma g_336 : goodr 336 := prer (by decide) g_699
set_option maxRecDepth 100000 in
lemma g_338 : goodr 338 := prer (by decide) g_1117
set_option maxRecDepth 100000 in
lemma g_340 : goodr 340 := prer (by decide) g_338
set_option maxRecDepth 100000 in
lemma g_4455 : goodr 4455 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_358 : goodr 358 := prer (by decide) g_1112
set_option maxRecDepth 100000 in
lemma g_69999 : goodr 69999 := prer (by decide) g_156999
set_option maxRecDepth 100000 in
lemma g_385 : goodr 385 := prer (by decide) g_689
set_option maxRecDepth 100000 in
lemma g_394 : goodr 394 := prer (by decide) g_788
set_option maxRecDepth 100000 in
lemma g_417 : goodr 417 := prer (by decide) g_1113
set_option maxRecDepth 100000 in
lemma g_419 : goodr 419 := prer (by decide) g_1333
set_option maxRecDepth 100000 in
lemma g_424 : goodr 424 := prer (by decide) g_488
set_option maxRecDepth 100000 in
lemma g_428 : goodr 428 := prer (by decide) g_1225
set_option maxRecDepth 100000 in
lemma g_435 : goodr 435 := prer (by decide) g_699
set_option maxRecDepth 100000 in
lemma g_437 : goodr 437 := prer (by decide) g_1117
set_option maxRecDepth 100000 in
lemma g_1233355 : goodr 1233355 := prer (by decide) g_6666677
set_option maxRecDepth 100000 in
lemma g_457 : goodr 457 := prer (by decide) g_1112
set_option maxRecDepth 100000 in
lemma g_484 : goodr 484 := prer (by decide) g_689
set_option maxRecDepth 100000 in
lemma g_493 : goodr 493 := prer (by decide) g_788
set_option maxRecDepth 100000 in
lemma g_509 : goodr 509 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_516 : goodr 516 := prer (by decide) g_1113
set_option maxRecDepth 100000 in
lemma g_518 : goodr 518 := prer (by decide) g_1333
set_option maxRecDepth 100000 in
lemma g_527 : goodr 527 := prer (by decide) g_1225
set_option maxRecDepth 100000 in
lemma g_534 : goodr 534 := prer (by decide) g_699
set_option maxRecDepth 100000 in
lemma g_536 : goodr 536 := prer (by decide) g_1117
set_option maxRecDepth 100000 in
lemma g_556 : goodr 556 := prer (by decide) g_1112
set_option maxRecDepth 100000 in
lemma g_583 : goodr 583 := prer (by decide) g_689
set_option maxRecDepth 100000 in
lemma g_592 : goodr 592 := prer (by decide) g_788
set_option maxRecDepth 100000 in
lemma g_608 : goodr 608 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_615 : goodr 615 := prer (by decide) g_1113
set_option maxRecDepth 100000 in
lemma g_617 : goodr 617 := prer (by decide) g_1333
set_option maxRecDepth 100000 in
lemma g_626 : goodr 626 := prer (by decide) g_1225
set_option maxRecDepth 100000 in
lemma g_633 : goodr 633 := prer (by decide) g_699
set_option maxRecDepth 100000 in
lemma g_635 : goodr 635 := prer (by decide) g_1117
set_option maxRecDepth 100000 in
lemma g_655 : goodr 655 := prer (by decide) g_1112
set_option maxRecDepth 100000 in
lemma g_691 : goodr 691 := prer (by decide) g_788
set_option maxRecDepth 100000 in
lemma g_8899 : goodr 8899 := prer (by decide) g_17888
set_option maxRecDepth 100000 in
lemma g_707 : goodr 707 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_557777 : goodr 557777 := prer (by decide) g_1233355
set_option maxRecDepth 100000 in
lemma g_714 : goodr 714 := prer (by decide) g_1113
set_option maxRecDepth 100000 in
lemma g_716 : goodr 716 := prer (by decide) g_1333
set_option maxRecDepth 100000 in
lemma g_725 : goodr 725 := prer (by decide) g_1225
set_option maxRecDepth 100000 in
lemma g_734 : goodr 734 := prer (by decide) g_1117
set_option maxRecDepth 100000 in
lemma g_754 : goodr 754 := prer (by decide) g_1112
set_option maxRecDepth 100000 in
lemma g_799 : goodr 799 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_806 : goodr 806 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_813 : goodr 813 := prer (by decide) g_1113
set_option maxRecDepth 100000 in
lemma g_815 : goodr 815 := prer (by decide) g_1333
set_option maxRecDepth 100000 in
lemma g_824 : goodr 824 := prer (by decide) g_1225
set_option maxRecDepth 100000 in
lemma g_12378 : goodr 12378 := prer (by decide) g_69999
set_option maxRecDepth 100000 in
lemma g_833 : goodr 833 := prer (by decide) g_1117
set_option maxRecDepth 100000 in
lemma g_853 : goodr 853 := prer (by decide) g_1112
set_option maxRecDepth 100000 in
lemma g_898 : goodr 898 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_905 : goodr 905 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_912 : goodr 912 := prer (by decide) g_1113
set_option maxRecDepth 100000 in
lemma g_914 : goodr 914 := prer (by decide) g_1333
set_option maxRecDepth 100000 in
lemma g_923 : goodr 923 := prer (by decide) g_1225
set_option maxRecDepth 100000 in
lemma g_932 : goodr 932 := prer (by decide) g_1117
set_option maxRecDepth 100000 in
lemma g_952 : goodr 952 := prer (by decide) g_1112
set_option maxRecDepth 100000 in
lemma g_979 : goodr 979 := prer (by decide) g_1589
set_option maxRecDepth 100000 in
lemma g_997 : goodr 997 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_1125 : goodr 1125 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_1134 : goodr 1134 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1178 : goodr 1178 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1188 : goodr 1188 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_1233 : goodr 1233 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1278 : goodr 1278 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_1367 : goodr 1367 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1457 : goodr 1457 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1566 : goodr 1566 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_1899 : goodr 1899 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_133444 : goodr 133444 := prer (by decide) g_557777
set_option maxRecDepth 100000 in
lemma g_15666 : goodr 15666 := prer (by decide) g_12378
set_option maxRecDepth 100000 in
lemma g_7788 : goodr 7788 := prer (by decide) g_15666
set_option maxRecDepth 100000 in
lemma g_769 : goodr 769 := prer (by decide) g_1367
set_option maxRecDepth 100000 in
lemma g_6 : goodr 6 := prer (by decide) g_12
set_option maxRecDepth 100000 in
lemma g_131 : goodr 131 := prer (by decide) g_226
set_option maxRecDepth 100000 in
lemma g_132 : goodr 132 := prer (by decide) g_336
set_option maxRecDepth 100000 in
lemma g_134 : goodr 134 := prer (by decide) g_556
set_option maxRecDepth 100000 in
lemma g_142 : goodr 142 := prer (by decide) g_338
set_option maxRecDepth 100000 in
lemma g_231 : goodr 231 := prer (by decide) g_336
set_option maxRecDepth 100000 in
lemma g_233 : goodr 233 := prer (by decide) g_556
set_option maxRecDepth 100000 in
lemma g_241 : goodr 241 := prer (by decide) g_338
set_option maxRecDepth 100000 in
lemma g_279 : goodr 279 := prer (by decide) g_1125
set_option maxRecDepth 100000 in
lemma g_310 : goodr 310 := prer (by decide) g_233
set_option maxRecDepth 100000 in
lemma g_330 : goodr 330 := prer (by decide) g_336
set_option maxRecDepth 100000 in
lemma g_332 : goodr 332 := prer (by decide) g_556
set_option maxRecDepth 100000 in
lemma g_369 : goodr 369 := prer (by decide) g_1233
set_option maxRecDepth 100000 in
lemma g_378 : goodr 378 := prer (by decide) g_1125
set_option maxRecDepth 100000 in
lemma g_431 : goodr 431 := prer (by decide) g_556
set_option maxRecDepth 100000 in
lemma g_459 : goodr 459 := prer (by decide) g_1134
set_option maxRecDepth 100000 in
lemma g_468 : goodr 468 := prer (by decide) g_1233
set_option maxRecDepth 100000 in
lemma g_477 : goodr 477 := prer (by decide) g_1125
set_option maxRecDepth 100000 in
lemma g_522 : goodr 522 := prer (by decide) g_477
set_option maxRecDepth 100000 in
lemma g_530 : goodr 530 := prer (by decide) g_556
set_option maxRecDepth 100000 in
lemma g_558 : goodr 558 := prer (by decide) g_1134
set_option maxRecDepth 100000 in
lemma g_567 : goodr 567 := prer (by decide) g_1233
set_option maxRecDepth 100000 in
lemma g_576 : goodr 576 := prer (by decide) g_1125
set_option maxRecDepth 100000 in
lemma g_589 : goodr 589 := prer (by decide) g_1457
set_option maxRecDepth 100000 in
lemma g_621 : goodr 621 := prer (by decide) g_477
set_option maxRecDepth 100000 in
lemma g_657 : goodr 657 := prer (by decide) g_1134
set_option maxRecDepth 100000 in
lemma g_666 : goodr 666 := prer (by decide) g_1233
set_option maxRecDepth 100000 in
lemma g_675 : goodr 675 := prer (by decide) g_1125
set_option maxRecDepth 100000 in
lemma g_688 : goodr 688 := prer (by decide) g_1457
set_option maxRecDepth 100000 in
lemma g_720 : goodr 720 := prer (by decide) g_477
set_option maxRecDepth 100000 in
lemma g_729 : goodr 729 := prer (by decide) g_1566
set_option maxRecDepth 100000 in
lemma g_731 : goodr 731 := prer (by decide) g_688
set_option maxRecDepth 100000 in
lemma g_756 : goodr 756 := prer (by decide) g_1134
set_option maxRecDepth 100000 in
lemma g_765 : goodr 765 := prer (by decide) g_1233
set_option maxRecDepth 100000 in
lemma g_774 : goodr 774 := prer (by decide) g_1125
set_option maxRecDepth 100000 in
lemma g_787 : goodr 787 := prer (by decide) g_1457
set_option maxRecDepth 100000 in
lemma g_828 : goodr 828 := prer (by decide) g_1566
set_option maxRecDepth 100000 in
lemma g_830 : goodr 830 := prer (by decide) g_688
set_option maxRecDepth 100000 in
lemma g_855 : goodr 855 := prer (by decide) g_1134
set_option maxRecDepth 100000 in
lemma g_859 : goodr 859 := prer (by decide) g_1178
set_option maxRecDepth 100000 in
lemma g_864 : goodr 864 := prer (by decide) g_1233
set_option maxRecDepth 100000 in
lemma g_868 : goodr 868 := prer (by decide) g_1367
set_option maxRecDepth 100000 in
lemma g_873 : goodr 873 := prer (by decide) g_1125
set_option maxRecDepth 100000 in
lemma g_886 : goodr 886 := prer (by decide) g_1457
set_option maxRecDepth 100000 in
lemma g_909 : goodr 909 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_927 : goodr 927 := prer (by decide) g_1566
set_option maxRecDepth 100000 in
lemma g_954 : goodr 954 := prer (by decide) g_1134
set_option maxRecDepth 100000 in
lemma g_958 : goodr 958 := prer (by decide) g_1178
set_option maxRecDepth 100000 in
lemma g_963 : goodr 963 := prer (by decide) g_1233
set_option maxRecDepth 100000 in
lemma g_967 : goodr 967 := prer (by decide) g_1367
set_option maxRecDepth 100000 in
lemma g_972 : goodr 972 := prer (by decide) g_1125
set_option maxRecDepth 100000 in
lemma g_985 : goodr 985 := prer (by decide) g_1457
set_option maxRecDepth 100000 in
lemma g_999 : goodr 999 := prer (by decide) g_1899
set_option maxRecDepth 100000 in
lemma g_1129 : goodr 1129 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_66677 : goodr 66677 := prer (by decide) g_133444
set_option maxRecDepth 100000 in
lemma g_1167 : goodr 1167 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1347 : goodr 1347 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1356 : goodr 1356 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1388 : goodr 1388 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_6699 : goodr 6699 := prer (by decide) g_15666
set_option maxRecDepth 100000 in
lemma g_3 : goodr 3 := prer (by decide) g_6
set_option maxRecDepth 100000 in
lemma g_49 : goodr 49 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_58 : goodr 58 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_67 : goodr 67 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_76 : goodr 76 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_85 : goodr 85 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_94 : goodr 94 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_112 : goodr 112 := prer (by decide) g_233
set_option maxRecDepth 100000 in
lemma g_110 : goodr 110 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_126 : goodr 126 := prer (by decide) g_477
set_option maxRecDepth 100000 in
lemma g_135 : goodr 135 := prer (by decide) g_666
set_option maxRecDepth 100000 in
lemma g_137 : goodr 137 := prer (by decide) g_688
set_option maxRecDepth 100000 in
lemma g_144 : goodr 144 := prer (by decide) g_558
set_option maxRecDepth 100000 in
lemma g_155 : goodr 155 := prer (by decide) g_67
set_option maxRecDepth 100000 in
lemma g_180 : goodr 180 := prer (by decide) g_126
set_option maxRecDepth 100000 in
lemma g_211 : goodr 211 := prer (by decide) g_233
set_option maxRecDepth 100000 in
lemma g_225 : goodr 225 := prer (by decide) g_477
set_option maxRecDepth 100000 in
lemma g_234 : goodr 234 := prer (by decide) g_666
set_option maxRecDepth 100000 in
lemma g_236 : goodr 236 := prer (by decide) g_688
set_option maxRecDepth 100000 in
lemma g_243 : goodr 243 := prer (by decide) g_558
set_option maxRecDepth 100000 in
lemma g_254 : goodr 254 := prer (by decide) g_67
set_option maxRecDepth 100000 in
lemma g_261 : goodr 261 := prer (by decide) g_234
set_option maxRecDepth 100000 in
lemma g_270 : goodr 270 := prer (by decide) g_234
set_option maxRecDepth 100000 in
lemma g_280 : goodr 280 := prer (by decide) g_236
set_option maxRecDepth 100000 in
lemma g_299 : goodr 299 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_316 : goodr 316 := prer (by decide) g_299
set_option maxRecDepth 100000 in
lemma g_324 : goodr 324 := prer (by decide) g_477
set_option maxRecDepth 100000 in
lemma g_333 : goodr 333 := prer (by decide) g_666
set_option maxRecDepth 100000 in
lemma g_335 : goodr 335 := prer (by decide) g_688
set_option maxRecDepth 100000 in
lemma g_342 : goodr 342 := prer (by decide) g_558
set_option maxRecDepth 100000 in
lemma g_353 : goodr 353 := prer (by decide) g_67
set_option maxRecDepth 100000 in
lemma g_360 : goodr 360 := prer (by decide) g_234
set_option maxRecDepth 100000 in
lemma g_398 : goodr 398 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_415 : goodr 415 := prer (by decide) g_299
set_option maxRecDepth 100000 in
lemma g_423 : goodr 423 := prer (by decide) g_477
set_option maxRecDepth 100000 in
lemma g_432 : goodr 432 := prer (by decide) g_666
set_option maxRecDepth 100000 in
lemma g_434 : goodr 434 := prer (by decide) g_688
set_option maxRecDepth 100000 in
lemma g_441 : goodr 441 := prer (by decide) g_558
set_option maxRecDepth 100000 in
lemma g_452 : goodr 452 := prer (by decide) g_67
set_option maxRecDepth 100000 in
lemma g_489 : goodr 489 := prer (by decide) g_1347
set_option maxRecDepth 100000 in
lemma g_497 : goodr 497 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_514 : goodr 514 := prer (by decide) g_299
set_option maxRecDepth 100000 in
lemma g_531 : goodr 531 := prer (by decide) g_666
set_option maxRecDepth 100000 in
lemma g_533 : goodr 533 := prer (by decide) g_688
set_option maxRecDepth 100000 in
lemma g_540 : goodr 540 := prer (by decide) g_558
set_option maxRecDepth 100000 in
lemma g_551 : goodr 551 := prer (by decide) g_67
set_option maxRecDepth 100000 in
lemma g_33334 : goodr 33334 := prer (by decide) g_66677
set_option maxRecDepth 100000 in
lemma g_573 : goodr 573 := prer (by decide) g_489
set_option maxRecDepth 100000 in
lemma g_588 : goodr 588 := prer (by decide) g_1347
set_option maxRecDepth 100000 in
lemma g_596 : goodr 596 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_613 : goodr 613 := prer (by decide) g_299
set_option maxRecDepth 100000 in
lemma g_630 : goodr 630 := prer (by decide) g_666
set_option maxRecDepth 100000 in
lemma g_632 : goodr 632 := prer (by decide) g_688
set_option maxRecDepth 100000 in
lemma g_650 : goodr 650 := prer (by decide) g_67
set_option maxRecDepth 100000 in
lemma g_669 : goodr 669 := prer (by decide) g_1356
set_option maxRecDepth 100000 in
lemma g_672 : goodr 672 := prer (by decide) g_489
set_option maxRecDepth 100000 in
lemma g_687 : goodr 687 := prer (by decide) g_1347
set_option maxRecDepth 100000 in
lemma g_695 : goodr 695 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_712 : goodr 712 := prer (by decide) g_299
set_option maxRecDepth 100000 in
lemma g_759 : goodr 759 := prer (by decide) g_1167
set_option maxRecDepth 100000 in
lemma g_768 : goodr 768 := prer (by decide) g_1356
set_option maxRecDepth 100000 in
lemma g_771 : goodr 771 := prer (by decide) g_489
set_option maxRecDepth 100000 in
lemma g_786 : goodr 786 := prer (by decide) g_1347
set_option maxRecDepth 100000 in
lemma g_794 : goodr 794 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_811 : goodr 811 := prer (by decide) g_299
set_option maxRecDepth 100000 in
lemma g_858 : goodr 858 := prer (by decide) g_1167
set_option maxRecDepth 100000 in
lemma g_867 : goodr 867 := prer (by decide) g_1356
set_option maxRecDepth 100000 in
lemma g_870 : goodr 870 := prer (by decide) g_489
set_option maxRecDepth 100000 in
lemma g_885 : goodr 885 := prer (by decide) g_1347
set_option maxRecDepth 100000 in
lemma g_893 : goodr 893 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_910 : goodr 910 := prer (by decide) g_299
set_option maxRecDepth 100000 in
lemma g_919 : goodr 919 := prer (by decide) g_1388
set_option maxRecDepth 100000 in
lemma g_957 : goodr 957 := prer (by decide) g_1167
set_option maxRecDepth 100000 in
lemma g_966 : goodr 966 := prer (by decide) g_1356
set_option maxRecDepth 100000 in
lemma g_984 : goodr 984 := prer (by decide) g_1347
set_option maxRecDepth 100000 in
lemma g_992 : goodr 992 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_1455 : goodr 1455 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_11222 : goodr 11222 := prer (by decide) g_33334
set_option maxRecDepth 100000 in
lemma g_3388 : goodr 3388 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_29 : goodr 29 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_38 : goodr 38 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_47 : goodr 47 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_56 : goodr 56 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_65 : goodr 65 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_74 : goodr 74 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_83 : goodr 83 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_92 : goodr 92 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_118 : goodr 118 := prer (by decide) g_299
set_option maxRecDepth 100000 in
lemma g_140 : goodr 140 := prer (by decide) g_118
set_option maxRecDepth 100000 in
lemma g_154 : goodr 154 := prer (by decide) g_56
set_option maxRecDepth 100000 in
lemma g_162 : goodr 162 := prer (by decide) g_234
set_option maxRecDepth 100000 in
lemma g_171 : goodr 171 := prer (by decide) g_234
set_option maxRecDepth 100000 in
lemma g_177 : goodr 177 := prer (by decide) g_489
set_option maxRecDepth 100000 in
lemma g_181 : goodr 181 := prer (by decide) g_236
set_option maxRecDepth 100000 in
lemma g_217 : goodr 217 := prer (by decide) g_299
set_option maxRecDepth 100000 in
lemma g_253 : goodr 253 := prer (by decide) g_56
set_option maxRecDepth 100000 in
lemma g_276 : goodr 276 := prer (by decide) g_489
set_option maxRecDepth 100000 in
lemma g_352 : goodr 352 := prer (by decide) g_56
set_option maxRecDepth 100000 in
lemma g_375 : goodr 375 := prer (by decide) g_489
set_option maxRecDepth 100000 in
lemma g_451 : goodr 451 := prer (by decide) g_56
set_option maxRecDepth 100000 in
lemma g_474 : goodr 474 := prer (by decide) g_489
set_option maxRecDepth 100000 in
lemma g_550 : goodr 550 := prer (by decide) g_56
set_option maxRecDepth 100000 in
lemma g_579 : goodr 579 := prer (by decide) g_1455
set_option maxRecDepth 100000 in
lemma g_678 : goodr 678 := prer (by decide) g_1455
set_option maxRecDepth 100000 in
lemma g_681 : goodr 681 := prer (by decide) g_678
set_option maxRecDepth 100000 in
lemma g_690 : goodr 690 := prer (by decide) g_678
set_option maxRecDepth 100000 in
lemma g_777 : goodr 777 := prer (by decide) g_1455
set_option maxRecDepth 100000 in
lemma g_780 : goodr 780 := prer (by decide) g_678
set_option maxRecDepth 100000 in
lemma g_876 : goodr 876 := prer (by decide) g_1455
set_option maxRecDepth 100000 in
lemma g_975 : goodr 975 := prer (by decide) g_1455
set_option maxRecDepth 100000 in
lemma g_1127 : goodr 1127 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_5566 : goodr 5566 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_2389 : goodr 2389 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_186 : goodr 186 := prer (by decide) g_678
set_option maxRecDepth 100000 in
lemma g_195 : goodr 195 := prer (by decide) g_678
set_option maxRecDepth 100000 in
lemma g_285 : goodr 285 := prer (by decide) g_678
set_option maxRecDepth 100000 in
lemma g_289 : goodr 289 := prer (by decide) g_1127
set_option maxRecDepth 100000 in
lemma g_294 : goodr 294 := prer (by decide) g_678
set_option maxRecDepth 100000 in
lemma g_365 : goodr 365 := prer (by decide) g_289
set_option maxRecDepth 100000 in
lemma g_384 : goodr 384 := prer (by decide) g_678
set_option maxRecDepth 100000 in
lemma g_388 : goodr 388 := prer (by decide) g_1127
set_option maxRecDepth 100000 in
lemma g_393 : goodr 393 := prer (by decide) g_678
set_option maxRecDepth 100000 in
lemma g_464 : goodr 464 := prer (by decide) g_289
set_option maxRecDepth 100000 in
lemma g_483 : goodr 483 := prer (by decide) g_678
set_option maxRecDepth 100000 in
lemma g_487 : goodr 487 := prer (by decide) g_1127
set_option maxRecDepth 100000 in
lemma g_492 : goodr 492 := prer (by decide) g_678
set_option maxRecDepth 100000 in
lemma g_563 : goodr 563 := prer (by decide) g_289
set_option maxRecDepth 100000 in
lemma g_582 : goodr 582 := prer (by decide) g_678
set_option maxRecDepth 100000 in
lemma g_586 : goodr 586 := prer (by decide) g_1127
set_option maxRecDepth 100000 in
lemma g_591 : goodr 591 := prer (by decide) g_678
set_option maxRecDepth 100000 in
lemma g_662 : goodr 662 := prer (by decide) g_289
set_option maxRecDepth 100000 in
lemma g_685 : goodr 685 := prer (by decide) g_1127
set_option maxRecDepth 100000 in
lemma g_761 : goodr 761 := prer (by decide) g_289
set_option maxRecDepth 100000 in
lemma g_784 : goodr 784 := prer (by decide) g_1127
set_option maxRecDepth 100000 in
lemma g_860 : goodr 860 := prer (by decide) g_289
set_option maxRecDepth 100000 in
lemma g_883 : goodr 883 := prer (by decide) g_1127
set_option maxRecDepth 100000 in
lemma g_982 : goodr 982 := prer (by decide) g_1127
set_option maxRecDepth 100000 in
lemma g_1145 : goodr 1145 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1235 : goodr 1235 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1334 : goodr 1334 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1577 : goodr 1577 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_1667 : goodr 1667 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_167 : goodr 167 := prer (by decide) g_289
set_option maxRecDepth 100000 in
lemma g_266 : goodr 266 := prer (by decide) g_289
set_option maxRecDepth 100000 in
lemma g_313 : goodr 313 := prer (by decide) g_266
set_option maxRecDepth 100000 in
lemma g_379 : goodr 379 := prer (by decide) g_1235
set_option maxRecDepth 100000 in
lemma g_412 : goodr 412 := prer (by decide) g_266
set_option maxRecDepth 100000 in
lemma g_469 : goodr 469 := prer (by decide) g_1334
set_option maxRecDepth 100000 in
lemma g_478 : goodr 478 := prer (by decide) g_1235
set_option maxRecDepth 100000 in
lemma g_473 : goodr 473 := prer (by decide) g_478
set_option maxRecDepth 100000 in
lemma g_511 : goodr 511 := prer (by decide) g_266
set_option maxRecDepth 100000 in
lemma g_559 : goodr 559 := prer (by decide) g_1145
set_option maxRecDepth 100000 in
lemma g_568 : goodr 568 := prer (by decide) g_1334
set_option maxRecDepth 100000 in
lemma g_572 : goodr 572 := prer (by decide) g_478
set_option maxRecDepth 100000 in
lemma g_577 : goodr 577 := prer (by decide) g_1235
set_option maxRecDepth 100000 in
lemma g_590 : goodr 590 := prer (by decide) g_568
set_option maxRecDepth 100000 in
lemma g_610 : goodr 610 := prer (by decide) g_266
set_option maxRecDepth 100000 in
lemma g_658 : goodr 658 := prer (by decide) g_1145
set_option maxRecDepth 100000 in
lemma g_667 : goodr 667 := prer (by decide) g_1334
set_option maxRecDepth 100000 in
lemma g_671 : goodr 671 := prer (by decide) g_478
set_option maxRecDepth 100000 in
lemma g_676 : goodr 676 := prer (by decide) g_1235
set_option maxRecDepth 100000 in
lemma g_680 : goodr 680 := prer (by decide) g_667
set_option maxRecDepth 100000 in
lemma g_739 : goodr 739 := prer (by decide) g_1667
set_option maxRecDepth 100000 in
lemma g_757 : goodr 757 := prer (by decide) g_1145
set_option maxRecDepth 100000 in
lemma g_766 : goodr 766 := prer (by decide) g_1334
set_option maxRecDepth 100000 in
lemma g_770 : goodr 770 := prer (by decide) g_478
set_option maxRecDepth 100000 in
lemma g_775 : goodr 775 := prer (by decide) g_1235
set_option maxRecDepth 100000 in
lemma g_829 : goodr 829 := prer (by decide) g_1577
set_option maxRecDepth 100000 in
lemma g_838 : goodr 838 := prer (by decide) g_1667
set_option maxRecDepth 100000 in
lemma g_856 : goodr 856 := prer (by decide) g_1145
set_option maxRecDepth 100000 in
lemma g_865 : goodr 865 := prer (by decide) g_1334
set_option maxRecDepth 100000 in
lemma g_874 : goodr 874 := prer (by decide) g_1235
set_option maxRecDepth 100000 in
lemma g_928 : goodr 928 := prer (by decide) g_1577
set_option maxRecDepth 100000 in
lemma g_937 : goodr 937 := prer (by decide) g_1667
set_option maxRecDepth 100000 in
lemma g_955 : goodr 955 := prer (by decide) g_1145
set_option maxRecDepth 100000 in
lemma g_964 : goodr 964 := prer (by decide) g_1334
set_option maxRecDepth 100000 in
lemma g_973 : goodr 973 := prer (by decide) g_1235
set_option maxRecDepth 100000 in
lemma g_1339 : goodr 1339 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1555 : goodr 1555 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_79 : goodr 79 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_88 : goodr 88 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_97 : goodr 97 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_107 : goodr 107 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_115 : goodr 115 := prer (by decide) g_266
set_option maxRecDepth 100000 in
lemma g_176 : goodr 176 := prer (by decide) g_478
set_option maxRecDepth 100000 in
lemma g_179 : goodr 179 := prer (by decide) g_115
set_option maxRecDepth 100000 in
lemma g_185 : goodr 185 := prer (by decide) g_667
set_option maxRecDepth 100000 in
lemma g_194 : goodr 194 := prer (by decide) g_568
set_option maxRecDepth 100000 in
lemma g_206 : goodr 206 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_214 : goodr 214 := prer (by decide) g_266
set_option maxRecDepth 100000 in
lemma g_275 : goodr 275 := prer (by decide) g_478
set_option maxRecDepth 100000 in
lemma g_278 : goodr 278 := prer (by decide) g_115
set_option maxRecDepth 100000 in
lemma g_284 : goodr 284 := prer (by decide) g_667
set_option maxRecDepth 100000 in
lemma g_293 : goodr 293 := prer (by decide) g_568
set_option maxRecDepth 100000 in
lemma g_305 : goodr 305 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_364 : goodr 364 := prer (by decide) g_278
set_option maxRecDepth 100000 in
lemma g_374 : goodr 374 := prer (by decide) g_478
set_option maxRecDepth 100000 in
lemma g_377 : goodr 377 := prer (by decide) g_115
set_option maxRecDepth 100000 in
lemma g_383 : goodr 383 := prer (by decide) g_667
set_option maxRecDepth 100000 in
lemma g_392 : goodr 392 := prer (by decide) g_568
set_option maxRecDepth 100000 in
lemma g_404 : goodr 404 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_449 : goodr 449 := prer (by decide) g_1339
set_option maxRecDepth 100000 in
lemma g_463 : goodr 463 := prer (by decide) g_278
set_option maxRecDepth 100000 in
lemma g_476 : goodr 476 := prer (by decide) g_115
set_option maxRecDepth 100000 in
lemma g_482 : goodr 482 := prer (by decide) g_667
set_option maxRecDepth 100000 in
lemma g_491 : goodr 491 := prer (by decide) g_568
set_option maxRecDepth 100000 in
lemma g_503 : goodr 503 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_548 : goodr 548 := prer (by decide) g_1339
set_option maxRecDepth 100000 in
lemma g_562 : goodr 562 := prer (by decide) g_278
set_option maxRecDepth 100000 in
lemma g_575 : goodr 575 := prer (by decide) g_115
set_option maxRecDepth 100000 in
lemma g_581 : goodr 581 := prer (by decide) g_667
set_option maxRecDepth 100000 in
lemma g_602 : goodr 602 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_629 : goodr 629 := prer (by decide) g_1555
set_option maxRecDepth 100000 in
lemma g_647 : goodr 647 := prer (by decide) g_1339
set_option maxRecDepth 100000 in
lemma g_661 : goodr 661 := prer (by decide) g_278
set_option maxRecDepth 100000 in
lemma g_674 : goodr 674 := prer (by decide) g_115
set_option maxRecDepth 100000 in
lemma g_701 : goodr 701 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_728 : goodr 728 := prer (by decide) g_1555
set_option maxRecDepth 100000 in
lemma g_746 : goodr 746 := prer (by decide) g_1339
set_option maxRecDepth 100000 in
lemma g_760 : goodr 760 := prer (by decide) g_278
set_option maxRecDepth 100000 in
lemma g_773 : goodr 773 := prer (by decide) g_115
set_option maxRecDepth 100000 in
lemma g_800 : goodr 800 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_827 : goodr 827 := prer (by decide) g_1555
set_option maxRecDepth 100000 in
lemma g_845 : goodr 845 := prer (by decide) g_1339
set_option maxRecDepth 100000 in
lemma g_872 : goodr 872 := prer (by decide) g_115
set_option maxRecDepth 100000 in
lemma g_926 : goodr 926 := prer (by decide) g_1555
set_option maxRecDepth 100000 in
lemma g_944 : goodr 944 := prer (by decide) g_1339
set_option maxRecDepth 100000 in
lemma g_971 : goodr 971 := prer (by decide) g_115
set_option maxRecDepth 100000 in
lemma g_17 : goodr 17 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_26 : goodr 26 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_35 : goodr 35 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_44 : goodr 44 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_53 : goodr 53 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_62 : goodr 62 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_71 : goodr 71 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_80 : goodr 80 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_103 : goodr 103 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_139 : goodr 139 := prer (by decide) g_17
set_option maxRecDepth 100000 in
lemma g_166 : goodr 166 := prer (by decide) g_278
set_option maxRecDepth 100000 in
lemma g_202 : goodr 202 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_238 : goodr 238 := prer (by decide) g_17
set_option maxRecDepth 100000 in
lemma g_265 : goodr 265 := prer (by decide) g_278
set_option maxRecDepth 100000 in
lemma g_290 : goodr 290 := prer (by decide) g_238
set_option maxRecDepth 100000 in
lemma g_301 : goodr 301 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_337 : goodr 337 := prer (by decide) g_17
set_option maxRecDepth 100000 in
lemma g_400 : goodr 400 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_436 : goodr 436 := prer (by decide) g_17
set_option maxRecDepth 100000 in
lemma g_535 : goodr 535 := prer (by decide) g_17
set_option maxRecDepth 100000 in
lemma g_634 : goodr 634 := prer (by decide) g_17
set_option maxRecDepth 100000 in
lemma g_733 : goodr 733 := prer (by decide) g_17
set_option maxRecDepth 100000 in
lemma g_832 : goodr 832 := prer (by decide) g_17
set_option maxRecDepth 100000 in
lemma g_931 : goodr 931 := prer (by decide) g_17
set_option maxRecDepth 100000 in
lemma g_13 : goodr 13 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_22 : goodr 22 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_31 : goodr 31 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_40 : goodr 40 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_101 : goodr 101 := prer (by decide) g_22
set_option maxRecDepth 100000 in
lemma g_119 : goodr 119 := prer (by decide) g_13
set_option maxRecDepth 100000 in
lemma g_191 : goodr 191 := prer (by decide) g_238
set_option maxRecDepth 100000 in
lemma g_199 : goodr 199 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_200 : goodr 200 := prer (by decide) g_22
set_option maxRecDepth 100000 in
lemma g_218 : goodr 218 := prer (by decide) g_13
set_option maxRecDepth 100000 in
lemma g_298 : goodr 298 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_317 : goodr 317 := prer (by decide) g_13
set_option maxRecDepth 100000 in
lemma g_397 : goodr 397 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_416 : goodr 416 := prer (by decide) g_13
set_option maxRecDepth 100000 in
lemma g_496 : goodr 496 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_515 : goodr 515 := prer (by decide) g_13
set_option maxRecDepth 100000 in
lemma g_595 : goodr 595 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_614 : goodr 614 := prer (by decide) g_13
set_option maxRecDepth 100000 in
lemma g_694 : goodr 694 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_713 : goodr 713 := prer (by decide) g_13
set_option maxRecDepth 100000 in
lemma g_793 : goodr 793 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_812 : goodr 812 := prer (by decide) g_13
set_option maxRecDepth 100000 in
lemma g_892 : goodr 892 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_911 : goodr 911 := prer (by decide) g_13
set_option maxRecDepth 100000 in
lemma g_991 : goodr 991 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_1378 : goodr 1378 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_869 : goodr 869 := prer (by decide) g_1378
set_option maxRecDepth 100000 in
lemma g_11 : goodr 11 := prer (by decide) g_22
set_option maxRecDepth 100000 in
lemma g_19 : goodr 19 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_20 : goodr 20 := prer (by decide) g_22
set_option maxRecDepth 100000 in
lemma g_28 : goodr 28 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_37 : goodr 37 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_46 : goodr 46 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_55 : goodr 55 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_64 : goodr 64 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_73 : goodr 73 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_82 : goodr 82 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_91 : goodr 91 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_100 : goodr 100 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_104 : goodr 104 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_109 : goodr 109 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_149 : goodr 149 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_158 : goodr 158 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_178 : goodr 178 := prer (by decide) g_149
set_option maxRecDepth 100000 in
lemma g_203 : goodr 203 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_208 : goodr 208 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_248 : goodr 248 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_257 : goodr 257 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_277 : goodr 277 := prer (by decide) g_149
set_option maxRecDepth 100000 in
lemma g_302 : goodr 302 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_307 : goodr 307 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_314 : goodr 314 := prer (by decide) g_277
set_option maxRecDepth 100000 in
lemma g_347 : goodr 347 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_356 : goodr 356 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_376 : goodr 376 := prer (by decide) g_149
set_option maxRecDepth 100000 in
lemma g_401 : goodr 401 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_406 : goodr 406 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_413 : goodr 413 := prer (by decide) g_277
set_option maxRecDepth 100000 in
lemma g_446 : goodr 446 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_455 : goodr 455 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_475 : goodr 475 := prer (by decide) g_149
set_option maxRecDepth 100000 in
lemma g_500 : goodr 500 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_505 : goodr 505 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_512 : goodr 512 := prer (by decide) g_277
set_option maxRecDepth 100000 in
lemma g_520 : goodr 520 := prer (by decide) g_455
set_option maxRecDepth 100000 in
lemma g_545 : goodr 545 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_554 : goodr 554 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_574 : goodr 574 := prer (by decide) g_149
set_option maxRecDepth 100000 in
lemma g_604 : goodr 604 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_611 : goodr 611 := prer (by decide) g_277
set_option maxRecDepth 100000 in
lemma g_644 : goodr 644 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_653 : goodr 653 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_673 : goodr 673 := prer (by decide) g_149
set_option maxRecDepth 100000 in
lemma g_703 : goodr 703 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_710 : goodr 710 := prer (by decide) g_277
set_option maxRecDepth 100000 in
lemma g_743 : goodr 743 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_752 : goodr 752 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_772 : goodr 772 := prer (by decide) g_149
set_option maxRecDepth 100000 in
lemma g_802 : goodr 802 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_842 : goodr 842 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_851 : goodr 851 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_871 : goodr 871 := prer (by decide) g_149
set_option maxRecDepth 100000 in
lemma g_901 : goodr 901 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_941 : goodr 941 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_950 : goodr 950 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_968 : goodr 968 := prer (by decide) g_1378
set_option maxRecDepth 100000 in
lemma g_970 : goodr 970 := prer (by decide) g_149
set_option maxRecDepth 100000 in
lemma g_1000 : goodr 1000 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1189 : goodr 1189 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1349 : goodr 1349 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1459 : goodr 1459 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1556 : goodr 1556 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1588 : goodr 1588 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_1778 : goodr 1778 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_10 : goodr 10 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_14 : goodr 14 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_23 : goodr 23 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_32 : goodr 32 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_41 : goodr 41 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_50 : goodr 50 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_89 : goodr 89 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_98 : goodr 98 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_116 : goodr 116 := prer (by decide) g_277
set_option maxRecDepth 100000 in
lemma g_124 : goodr 124 := prer (by decide) g_455
set_option maxRecDepth 100000 in
lemma g_130 : goodr 130 := prer (by decide) g_116
set_option maxRecDepth 100000 in
lemma g_133 : goodr 133 := prer (by decide) g_446
set_option maxRecDepth 100000 in
lemma g_151 : goodr 151 := prer (by decide) g_23
set_option maxRecDepth 100000 in
lemma g_157 : goodr 157 := prer (by decide) g_89
set_option maxRecDepth 100000 in
lemma g_170 : goodr 170 := prer (by decide) g_124
set_option maxRecDepth 100000 in
lemma g_215 : goodr 215 := prer (by decide) g_277
set_option maxRecDepth 100000 in
lemma g_223 : goodr 223 := prer (by decide) g_455
set_option maxRecDepth 100000 in
lemma g_232 : goodr 232 := prer (by decide) g_446
set_option maxRecDepth 100000 in
lemma g_250 : goodr 250 := prer (by decide) g_23
set_option maxRecDepth 100000 in
lemma g_256 : goodr 256 := prer (by decide) g_89
set_option maxRecDepth 100000 in
lemma g_260 : goodr 260 := prer (by decide) g_223
set_option maxRecDepth 100000 in
lemma g_263 : goodr 263 := prer (by decide) g_256
set_option maxRecDepth 100000 in
lemma g_322 : goodr 322 := prer (by decide) g_455
set_option maxRecDepth 100000 in
lemma g_331 : goodr 331 := prer (by decide) g_446
set_option maxRecDepth 100000 in
lemma g_355 : goodr 355 := prer (by decide) g_89
set_option maxRecDepth 100000 in
lemma g_362 : goodr 362 := prer (by decide) g_256
set_option maxRecDepth 100000 in
lemma g_421 : goodr 421 := prer (by decide) g_455
set_option maxRecDepth 100000 in
lemma g_430 : goodr 430 := prer (by decide) g_446
set_option maxRecDepth 100000 in
lemma g_454 : goodr 454 := prer (by decide) g_89
set_option maxRecDepth 100000 in
lemma g_461 : goodr 461 := prer (by decide) g_256
set_option maxRecDepth 100000 in
lemma g_499 : goodr 499 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_524 : goodr 524 := prer (by decide) g_499
set_option maxRecDepth 100000 in
lemma g_553 : goodr 553 := prer (by decide) g_89
set_option maxRecDepth 100000 in
lemma g_560 : goodr 560 := prer (by decide) g_256
set_option maxRecDepth 100000 in
lemma g_598 : goodr 598 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_599 : goodr 599 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_623 : goodr 623 := prer (by decide) g_499
set_option maxRecDepth 100000 in
lemma g_652 : goodr 652 := prer (by decide) g_89
set_option maxRecDepth 100000 in
lemma g_679 : goodr 679 := prer (by decide) g_1556
set_option maxRecDepth 100000 in
lemma g_697 : goodr 697 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_698 : goodr 698 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_722 : goodr 722 := prer (by decide) g_499
set_option maxRecDepth 100000 in
lemma g_751 : goodr 751 := prer (by decide) g_89
set_option maxRecDepth 100000 in
lemma g_778 : goodr 778 := prer (by decide) g_1556
set_option maxRecDepth 100000 in
lemma g_796 : goodr 796 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_797 : goodr 797 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_821 : goodr 821 := prer (by decide) g_499
set_option maxRecDepth 100000 in
lemma g_850 : goodr 850 := prer (by decide) g_89
set_option maxRecDepth 100000 in
lemma g_877 : goodr 877 := prer (by decide) g_1556
set_option maxRecDepth 100000 in
lemma g_889 : goodr 889 := prer (by decide) g_1778
set_option maxRecDepth 100000 in
lemma g_890 : goodr 890 := prer (by decide) g_889
set_option maxRecDepth 100000 in
lemma g_895 : goodr 895 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_896 : goodr 896 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_920 : goodr 920 := prer (by decide) g_499
set_option maxRecDepth 100000 in
lemma g_929 : goodr 929 := prer (by decide) g_1588
set_option maxRecDepth 100000 in
lemma g_959 : goodr 959 := prer (by decide) g_1189
set_option maxRecDepth 100000 in
lemma g_976 : goodr 976 := prer (by decide) g_1556
set_option maxRecDepth 100000 in
lemma g_988 : goodr 988 := prer (by decide) g_1778
set_option maxRecDepth 100000 in
lemma g_994 : goodr 994 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_995 : goodr 995 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_14555 : goodr 14555 := prer (by decide) g_679
set_option maxRecDepth 100000 in
lemma g_6688 : goodr 6688 := prer (by decide) g_14555
set_option maxRecDepth 100000 in
lemma g_7777 : goodr 7777 := prer (by decide) g_14555
set_option maxRecDepth 100000 in
lemma g_7 : goodr 7 := prer (by decide) g_14
set_option maxRecDepth 100000 in
lemma g_128 : goodr 128 := prer (by decide) g_499
set_option maxRecDepth 100000 in
lemma g_146 : goodr 146 := prer (by decide) g_778
set_option maxRecDepth 100000 in
lemma g_161 : goodr 161 := prer (by decide) g_223
set_option maxRecDepth 100000 in
lemma g_164 : goodr 164 := prer (by decide) g_256
set_option maxRecDepth 100000 in
lemma g_190 : goodr 190 := prer (by decide) g_128
set_option maxRecDepth 100000 in
lemma g_197 : goodr 197 := prer (by decide) g_889
set_option maxRecDepth 100000 in
lemma g_227 : goodr 227 := prer (by decide) g_499
set_option maxRecDepth 100000 in
lemma g_245 : goodr 245 := prer (by decide) g_778
set_option maxRecDepth 100000 in
lemma g_262 : goodr 262 := prer (by decide) g_245
set_option maxRecDepth 100000 in
lemma g_296 : goodr 296 := prer (by decide) g_889
set_option maxRecDepth 100000 in
lemma g_326 : goodr 326 := prer (by decide) g_499
set_option maxRecDepth 100000 in
lemma g_344 : goodr 344 := prer (by decide) g_778
set_option maxRecDepth 100000 in
lemma g_361 : goodr 361 := prer (by decide) g_245
set_option maxRecDepth 100000 in
lemma g_370 : goodr 370 := prer (by decide) g_344
set_option maxRecDepth 100000 in
lemma g_395 : goodr 395 := prer (by decide) g_889
set_option maxRecDepth 100000 in
lemma g_425 : goodr 425 := prer (by decide) g_499
set_option maxRecDepth 100000 in
lemma g_443 : goodr 443 := prer (by decide) g_778
set_option maxRecDepth 100000 in
lemma g_460 : goodr 460 := prer (by decide) g_245
set_option maxRecDepth 100000 in
lemma g_494 : goodr 494 := prer (by decide) g_889
set_option maxRecDepth 100000 in
lemma g_542 : goodr 542 := prer (by decide) g_778
set_option maxRecDepth 100000 in
lemma g_593 : goodr 593 := prer (by decide) g_889
set_option maxRecDepth 100000 in
lemma g_641 : goodr 641 := prer (by decide) g_778
set_option maxRecDepth 100000 in
lemma g_692 : goodr 692 := prer (by decide) g_889
set_option maxRecDepth 100000 in
lemma g_740 : goodr 740 := prer (by decide) g_778
set_option maxRecDepth 100000 in
lemma g_791 : goodr 791 := prer (by decide) g_889
set_option maxRecDepth 100000 in
lemma g_1166 : goodr 1166 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_1337 : goodr 1337 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1355 : goodr 1355 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1445 : goodr 1445 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1789 : goodr 1789 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_439 : goodr 439 := prer (by decide) g_1337
set_option maxRecDepth 100000 in
lemma g_3344 : goodr 3344 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_163 : goodr 163 := prer (by decide) g_245
set_option maxRecDepth 100000 in
lemma g_172 : goodr 172 := prer (by decide) g_344
set_option maxRecDepth 100000 in
lemma g_271 : goodr 271 := prer (by decide) g_344
set_option maxRecDepth 100000 in
lemma g_529 : goodr 529 := prer (by decide) g_1445
set_option maxRecDepth 100000 in
lemma g_538 : goodr 538 := prer (by decide) g_1337
set_option maxRecDepth 100000 in
lemma g_619 : goodr 619 := prer (by decide) g_1355
set_option maxRecDepth 100000 in
lemma g_628 : goodr 628 := prer (by decide) g_1445
set_option maxRecDepth 100000 in
lemma g_637 : goodr 637 := prer (by decide) g_1337
set_option maxRecDepth 100000 in
lemma g_709 : goodr 709 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_718 : goodr 718 := prer (by decide) g_1355
set_option maxRecDepth 100000 in
lemma g_727 : goodr 727 := prer (by decide) g_1445
set_option maxRecDepth 100000 in
lemma g_736 : goodr 736 := prer (by decide) g_1337
set_option maxRecDepth 100000 in
lemma g_808 : goodr 808 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_817 : goodr 817 := prer (by decide) g_1355
set_option maxRecDepth 100000 in
lemma g_826 : goodr 826 := prer (by decide) g_1445
set_option maxRecDepth 100000 in
lemma g_835 : goodr 835 := prer (by decide) g_1337
set_option maxRecDepth 100000 in
lemma g_899 : goodr 899 := prer (by decide) g_1789
set_option maxRecDepth 100000 in
lemma g_907 : goodr 907 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_916 : goodr 916 := prer (by decide) g_1355
set_option maxRecDepth 100000 in
lemma g_925 : goodr 925 := prer (by decide) g_1445
set_option maxRecDepth 100000 in
lemma g_934 : goodr 934 := prer (by decide) g_1337
set_option maxRecDepth 100000 in
lemma g_940 : goodr 940 := prer (by decide) g_899
set_option maxRecDepth 100000 in
lemma g_989 : goodr 989 := prer (by decide) g_1789
set_option maxRecDepth 100000 in
lemma g_998 : goodr 998 := prer (by decide) g_1789
set_option maxRecDepth 100000 in
lemma g_1123 : goodr 1123 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_148 : goodr 148 := prer (by decide) g_899
set_option maxRecDepth 100000 in
lemma g_247 : goodr 247 := prer (by decide) g_899
set_option maxRecDepth 100000 in
lemma g_269 : goodr 269 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_346 : goodr 346 := prer (by decide) g_899
set_option maxRecDepth 100000 in
lemma g_359 : goodr 359 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_368 : goodr 368 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_380 : goodr 380 := prer (by decide) g_346
set_option maxRecDepth 100000 in
lemma g_445 : goodr 445 := prer (by decide) g_899
set_option maxRecDepth 100000 in
lemma g_458 : goodr 458 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_467 : goodr 467 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_470 : goodr 470 := prer (by decide) g_445
set_option maxRecDepth 100000 in
lemma g_472 : goodr 472 := prer (by decide) g_467
set_option maxRecDepth 100000 in
lemma g_490 : goodr 490 := prer (by decide) g_458
set_option maxRecDepth 100000 in
lemma g_544 : goodr 544 := prer (by decide) g_899
set_option maxRecDepth 100000 in
lemma g_557 : goodr 557 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_566 : goodr 566 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_571 : goodr 571 := prer (by decide) g_467
set_option maxRecDepth 100000 in
lemma g_580 : goodr 580 := prer (by decide) g_566
set_option maxRecDepth 100000 in
lemma g_643 : goodr 643 := prer (by decide) g_899
set_option maxRecDepth 100000 in
lemma g_656 : goodr 656 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_665 : goodr 665 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_670 : goodr 670 := prer (by decide) g_467
set_option maxRecDepth 100000 in
lemma g_742 : goodr 742 := prer (by decide) g_899
set_option maxRecDepth 100000 in
lemma g_755 : goodr 755 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_764 : goodr 764 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_841 : goodr 841 := prer (by decide) g_899
set_option maxRecDepth 100000 in
lemma g_854 : goodr 854 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_863 : goodr 863 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_953 : goodr 953 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_962 : goodr 962 := prer (by decide) g_1123
set_option maxRecDepth 100000 in
lemma g_173 : goodr 173 := prer (by decide) g_445
set_option maxRecDepth 100000 in
lemma g_175 : goodr 175 := prer (by decide) g_467
set_option maxRecDepth 100000 in
lemma g_182 : goodr 182 := prer (by decide) g_346
set_option maxRecDepth 100000 in
lemma g_184 : goodr 184 := prer (by decide) g_566
set_option maxRecDepth 100000 in
lemma g_193 : goodr 193 := prer (by decide) g_458
set_option maxRecDepth 100000 in
lemma g_272 : goodr 272 := prer (by decide) g_445
set_option maxRecDepth 100000 in
lemma g_274 : goodr 274 := prer (by decide) g_467
set_option maxRecDepth 100000 in
lemma g_281 : goodr 281 := prer (by decide) g_346
set_option maxRecDepth 100000 in
lemma g_283 : goodr 283 := prer (by decide) g_566
set_option maxRecDepth 100000 in
lemma g_292 : goodr 292 := prer (by decide) g_458
set_option maxRecDepth 100000 in
lemma g_371 : goodr 371 := prer (by decide) g_445
set_option maxRecDepth 100000 in
lemma g_373 : goodr 373 := prer (by decide) g_467
set_option maxRecDepth 100000 in
lemma g_382 : goodr 382 := prer (by decide) g_566
set_option maxRecDepth 100000 in
lemma g_391 : goodr 391 := prer (by decide) g_458
set_option maxRecDepth 100000 in
lemma g_481 : goodr 481 := prer (by decide) g_566

set_option maxRecDepth 100000 in
lemma all_goodr : ∀ m : ℕ, 1 ≤ m → m ≤ 1000 → goodr m
  | 0, h1, _ => by omega
  | 1, _, _ => g_1
  | 2, _, _ => g_2
  | 3, _, _ => g_3
  | 4, _, _ => g_4
  | 5, _, _ => g_5
  | 6, _, _ => g_6
  | 7, _, _ => g_7
  | 8, _, _ => g_8
  | 9, _, _ => g_9
  | 10, _, _ => g_10
  | 11, _, _ => g_11
  | 12, _, _ => g_12
  | 13, _, _ => g_13
  | 14, _, _ => g_14
  | 15, _, _ => g_15
  | 16, _, _ => g_16
  | 17, _, _ => g_17
  | 18, _, _ => g_18
  | 19, _, _ => g_19
  | 20, _, _ => g_20
  | 21, _, _ => g_21
  | 22, _, _ => g_22
  | 23, _, _ => g_23
  | 24, _, _ => g_24
  | 25, _, _ => g_25
  | 26, _, _ => g_26
  | 27, _, _ => g_27
  | 28, _, _ => g_28
  | 29, _, _ => g_29
  | 30, _, _ => g_30
  | 31, _, _ => g_31
  | 32, _, _ => g_32
  | 33, _, _ => g_33
  | 34, _, _ => g_34
  | 35, _, _ => g_35
  | 36, _, _ => g_36
  | 37, _, _ => g_37
  | 38, _, _ => g_38
  | 39, _, _ => g_39
  | 40, _, _ => g_40
  | 41, _, _ => g_41
  | 42, _, _ => g_42
  | 43, _, _ => g_43
  | 44, _, _ => g_44
  | 45, _, _ => g_45
  | 46, _, _ => g_46
  | 47, _, _ => g_47
  | 48, _, _ => g_48
  | 49, _, _ => g_49
  | 50, _, _ => g_50
  | 51, _, _ => g_51
  | 52, _, _ => g_52
  | 53, _, _ => g_53
  | 54, _, _ => g_54
  | 55, _, _ => g_55
  | 56, _, _ => g_56
  | 57, _, _ => g_57
  | 58, _, _ => g_58
  | 59, _, _ => g_59
  | 60, _, _ => g_60
  | 61, _, _ => g_61
  | 62, _, _ => g_62
  | 63, _, _ => g_63
  | 64, _, _ => g_64
  | 65, _, _ => g_65
  | 66, _, _ => g_66
  | 67, _, _ => g_67
  | 68, _, _ => g_68
  | 69, _, _ => g_69
  | 70, _, _ => g_70
  | 71, _, _ => g_71
  | 72, _, _ => g_72
  | 73, _, _ => g_73
  | 74, _, _ => g_74
  | 75, _, _ => g_75
  | 76, _, _ => g_76
  | 77, _, _ => g_77
  | 78, _, _ => g_78
  | 79, _, _ => g_79
  | 80, _, _ => g_80
  | 81, _, _ => g_81
  | 82, _, _ => g_82
  | 83, _, _ => g_83
  | 84, _, _ => g_84
  | 85, _, _ => g_85
  | 86, _, _ => g_86
  | 87, _, _ => g_87
  | 88, _, _ => g_88
  | 89, _, _ => g_89
  | 90, _, _ => g_90
  | 91, _, _ => g_91
  | 92, _, _ => g_92
  | 93, _, _ => g_93
  | 94, _, _ => g_94
  | 95, _, _ => g_95
  | 96, _, _ => g_96
  | 97, _, _ => g_97
  | 98, _, _ => g_98
  | 99, _, _ => g_99
  | 100, _, _ => g_100
  | 101, _, _ => g_101
  | 102, _, _ => g_102
  | 103, _, _ => g_103
  | 104, _, _ => g_104
  | 105, _, _ => g_105
  | 106, _, _ => g_106
  | 107, _, _ => g_107
  | 108, _, _ => g_108
  | 109, _, _ => g_109
  | 110, _, _ => g_110
  | 111, _, _ => g_111
  | 112, _, _ => g_112
  | 113, _, _ => g_113
  | 114, _, _ => g_114
  | 115, _, _ => g_115
  | 116, _, _ => g_116
  | 117, _, _ => g_117
  | 118, _, _ => g_118
  | 119, _, _ => g_119
  | 120, _, _ => g_120
  | 121, _, _ => g_121
  | 122, _, _ => g_122
  | 123, _, _ => g_123
  | 124, _, _ => g_124
  | 125, _, _ => g_125
  | 126, _, _ => g_126
  | 127, _, _ => g_127
  | 128, _, _ => g_128
  | 129, _, _ => g_129
  | 130, _, _ => g_130
  | 131, _, _ => g_131
  | 132, _, _ => g_132
  | 133, _, _ => g_133
  | 134, _, _ => g_134
  | 135, _, _ => g_135
  | 136, _, _ => g_136
  | 137, _, _ => g_137
  | 138, _, _ => g_138
  | 139, _, _ => g_139
  | 140, _, _ => g_140
  | 141, _, _ => g_141
  | 142, _, _ => g_142
  | 143, _, _ => g_143
  | 144, _, _ => g_144
  | 145, _, _ => g_145
  | 146, _, _ => g_146
  | 147, _, _ => g_147
  | 148, _, _ => g_148
  | 149, _, _ => g_149
  | 150, _, _ => g_150
  | 151, _, _ => g_151
  | 152, _, _ => g_152
  | 153, _, _ => g_153
  | 154, _, _ => g_154
  | 155, _, _ => g_155
  | 156, _, _ => g_156
  | 157, _, _ => g_157
  | 158, _, _ => g_158
  | 159, _, _ => g_159
  | 160, _, _ => g_160
  | 161, _, _ => g_161
  | 162, _, _ => g_162
  | 163, _, _ => g_163
  | 164, _, _ => g_164
  | 165, _, _ => g_165
  | 166, _, _ => g_166
  | 167, _, _ => g_167
  | 168, _, _ => g_168
  | 169, _, _ => g_169
  | 170, _, _ => g_170
  | 171, _, _ => g_171
  | 172, _, _ => g_172
  | 173, _, _ => g_173
  | 174, _, _ => g_174
  | 175, _, _ => g_175
  | 176, _, _ => g_176
  | 177, _, _ => g_177
  | 178, _, _ => g_178
  | 179, _, _ => g_179
  | 180, _, _ => g_180
  | 181, _, _ => g_181
  | 182, _, _ => g_182
  | 183, _, _ => g_183
  | 184, _, _ => g_184
  | 185, _, _ => g_185
  | 186, _, _ => g_186
  | 187, _, _ => g_187
  | 188, _, _ => g_188
  | 189, _, _ => g_189
  | 190, _, _ => g_190
  | 191, _, _ => g_191
  | 192, _, _ => g_192
  | 193, _, _ => g_193
  | 194, _, _ => g_194
  | 195, _, _ => g_195
  | 196, _, _ => g_196
  | 197, _, _ => g_197
  | 198, _, _ => g_198
  | 199, _, _ => g_199
  | 200, _, _ => g_200
  | 201, _, _ => g_201
  | 202, _, _ => g_202
  | 203, _, _ => g_203
  | 204, _, _ => g_204
  | 205, _, _ => g_205
  | 206, _, _ => g_206
  | 207, _, _ => g_207
  | 208, _, _ => g_208
  | 209, _, _ => g_209
  | 210, _, _ => g_210
  | 211, _, _ => g_211
  | 212, _, _ => g_212
  | 213, _, _ => g_213
  | 214, _, _ => g_214
  | 215, _, _ => g_215
  | 216, _, _ => g_216
  | 217, _, _ => g_217
  | 218, _, _ => g_218
  | 219, _, _ => g_219
  | 220, _, _ => g_220
  | 221, _, _ => g_221
  | 222, _, _ => g_222
  | 223, _, _ => g_223
  | 224, _, _ => g_224
  | 225, _, _ => g_225
  | 226, _, _ => g_226
  | 227, _, _ => g_227
  | 228, _, _ => g_228
  | 229, _, _ => g_229
  | 230, _, _ => g_230
  | 231, _, _ => g_231
  | 232, _, _ => g_232
  | 233, _, _ => g_233
  | 234, _, _ => g_234
  | 235, _, _ => g_235
  | 236, _, _ => g_236
  | 237, _, _ => g_237
  | 238, _, _ => g_238
  | 239, _, _ => g_239
  | 240, _, _ => g_240
  | 241, _, _ => g_241
  | 242, _, _ => g_242
  | 243, _, _ => g_243
  | 244, _, _ => g_244
  | 245, _, _ => g_245
  | 246, _, _ => g_246
  | 247, _, _ => g_247
  | 248, _, _ => g_248
  | 249, _, _ => g_249
  | 250, _, _ => g_250
  | 251, _, _ => g_251
  | 252, _, _ => g_252
  | 253, _, _ => g_253
  | 254, _, _ => g_254
  | 255, _, _ => g_255
  | 256, _, _ => g_256
  | 257, _, _ => g_257
  | 258, _, _ => g_258
  | 259, _, _ => g_259
  | 260, _, _ => g_260
  | 261, _, _ => g_261
  | 262, _, _ => g_262
  | 263, _, _ => g_263
  | 264, _, _ => g_264
  | 265, _, _ => g_265
  | 266, _, _ => g_266
  | 267, _, _ => g_267
  | 268, _, _ => g_268
  | 269, _, _ => g_269
  | 270, _, _ => g_270
  | 271, _, _ => g_271
  | 272, _, _ => g_272
  | 273, _, _ => g_273
  | 274, _, _ => g_274
  | 275, _, _ => g_275
  | 276, _, _ => g_276
  | 277, _, _ => g_277
  | 278, _, _ => g_278
  | 279, _, _ => g_279
  | 280, _, _ => g_280
  | 281, _, _ => g_281
  | 282, _, _ => g_282
  | 283, _, _ => g_283
  | 284, _, _ => g_284
  | 285, _, _ => g_285
  | 286, _, _ => g_286
  | 287, _, _ => g_287
  | 288, _, _ => g_288
  | 289, _, _ => g_289
  | 290, _, _ => g_290
  | 291, _, _ => g_291
  | 292, _, _ => g_292
  | 293, _, _ => g_293
  | 294, _, _ => g_294
  | 295, _, _ => g_295
  | 296, _, _ => g_296
  | 297, _, _ => g_297
  | 298, _, _ => g_298
  | 299, _, _ => g_299
  | 300, _, _ => g_300
  | 301, _, _ => g_301
  | 302, _, _ => g_302
  | 303, _, _ => g_303
  | 304, _, _ => g_304
  | 305, _, _ => g_305
  | 306, _, _ => g_306
  | 307, _, _ => g_307
  | 308, _, _ => g_308
  | 309, _, _ => g_309
  | 310, _, _ => g_310
  | 311, _, _ => g_311
  | 312, _, _ => g_312
  | 313, _, _ => g_313
  | 314, _, _ => g_314
  | 315, _, _ => g_315
  | 316, _, _ => g_316
  | 317, _, _ => g_317
  | 318, _, _ => g_318
  | 319, _, _ => g_319
  | 320, _, _ => g_320
  | 321, _, _ => g_321
  | 322, _, _ => g_322
  | 323, _, _ => g_323
  | 324, _, _ => g_324
  | 325, _, _ => g_325
  | 326, _, _ => g_326
  | 327, _, _ => g_327
  | 328, _, _ => g_328
  | 329, _, _ => g_329
  | 330, _, _ => g_330
  | 331, _, _ => g_331
  | 332, _, _ => g_332
  | 333, _, _ => g_333
  | 334, _, _ => g_334
  | 335, _, _ => g_335
  | 336, _, _ => g_336
  | 337, _, _ => g_337
  | 338, _, _ => g_338
  | 339, _, _ => g_339
  | 340, _, _ => g_340
  | 341, _, _ => g_341
  | 342, _, _ => g_342
  | 343, _, _ => g_343
  | 344, _, _ => g_344
  | 345, _, _ => g_345
  | 346, _, _ => g_346
  | 347, _, _ => g_347
  | 348, _, _ => g_348
  | 349, _, _ => g_349
  | 350, _, _ => g_350
  | 351, _, _ => g_351
  | 352, _, _ => g_352
  | 353, _, _ => g_353
  | 354, _, _ => g_354
  | 355, _, _ => g_355
  | 356, _, _ => g_356
  | 357, _, _ => g_357
  | 358, _, _ => g_358
  | 359, _, _ => g_359
  | 360, _, _ => g_360
  | 361, _, _ => g_361
  | 362, _, _ => g_362
  | 363, _, _ => g_363
  | 364, _, _ => g_364
  | 365, _, _ => g_365
  | 366, _, _ => g_366
  | 367, _, _ => g_367
  | 368, _, _ => g_368
  | 369, _, _ => g_369
  | 370, _, _ => g_370
  | 371, _, _ => g_371
  | 372, _, _ => g_372
  | 373, _, _ => g_373
  | 374, _, _ => g_374
  | 375, _, _ => g_375
  | 376, _, _ => g_376
  | 377, _, _ => g_377
  | 378, _, _ => g_378
  | 379, _, _ => g_379
  | 380, _, _ => g_380
  | 381, _, _ => g_381
  | 382, _, _ => g_382
  | 383, _, _ => g_383
  | 384, _, _ => g_384
  | 385, _, _ => g_385
  | 386, _, _ => g_386
  | 387, _, _ => g_387
  | 388, _, _ => g_388
  | 389, _, _ => g_389
  | 390, _, _ => g_390
  | 391, _, _ => g_391
  | 392, _, _ => g_392
  | 393, _, _ => g_393
  | 394, _, _ => g_394
  | 395, _, _ => g_395
  | 396, _, _ => g_396
  | 397, _, _ => g_397
  | 398, _, _ => g_398
  | 399, _, _ => g_399
  | 400, _, _ => g_400
  | 401, _, _ => g_401
  | 402, _, _ => g_402
  | 403, _, _ => g_403
  | 404, _, _ => g_404
  | 405, _, _ => g_405
  | 406, _, _ => g_406
  | 407, _, _ => g_407
  | 408, _, _ => g_408
  | 409, _, _ => g_409
  | 410, _, _ => g_410
  | 411, _, _ => g_411
  | 412, _, _ => g_412
  | 413, _, _ => g_413
  | 414, _, _ => g_414
  | 415, _, _ => g_415
  | 416, _, _ => g_416
  | 417, _, _ => g_417
  | 418, _, _ => g_418
  | 419, _, _ => g_419
  | 420, _, _ => g_420
  | 421, _, _ => g_421
  | 422, _, _ => g_422
  | 423, _, _ => g_423
  | 424, _, _ => g_424
  | 425, _, _ => g_425
  | 426, _, _ => g_426
  | 427, _, _ => g_427
  | 428, _, _ => g_428
  | 429, _, _ => g_429
  | 430, _, _ => g_430
  | 431, _, _ => g_431
  | 432, _, _ => g_432
  | 433, _, _ => g_433
  | 434, _, _ => g_434
  | 435, _, _ => g_435
  | 436, _, _ => g_436
  | 437, _, _ => g_437
  | 438, _, _ => g_438
  | 439, _, _ => g_439
  | 440, _, _ => g_440
  | 441, _, _ => g_441
  | 442, _, _ => g_442
  | 443, _, _ => g_443
  | 444, _, _ => g_444
  | 445, _, _ => g_445
  | 446, _, _ => g_446
  | 447, _, _ => g_447
  | 448, _, _ => g_448
  | 449, _, _ => g_449
  | 450, _, _ => g_450
  | 451, _, _ => g_451
  | 452, _, _ => g_452
  | 453, _, _ => g_453
  | 454, _, _ => g_454
  | 455, _, _ => g_455
  | 456, _, _ => g_456
  | 457, _, _ => g_457
  | 458, _, _ => g_458
  | 459, _, _ => g_459
  | 460, _, _ => g_460
  | 461, _, _ => g_461
  | 462, _, _ => g_462
  | 463, _, _ => g_463
  | 464, _, _ => g_464
  | 465, _, _ => g_465
  | 466, _, _ => g_466
  | 467, _, _ => g_467
  | 468, _, _ => g_468
  | 469, _, _ => g_469
  | 470, _, _ => g_470
  | 471, _, _ => g_471
  | 472, _, _ => g_472
  | 473, _, _ => g_473
  | 474, _, _ => g_474
  | 475, _, _ => g_475
  | 476, _, _ => g_476
  | 477, _, _ => g_477
  | 478, _, _ => g_478
  | 479, _, _ => g_479
  | 480, _, _ => g_480
  | 481, _, _ => g_481
  | 482, _, _ => g_482
  | 483, _, _ => g_483
  | 484, _, _ => g_484
  | 485, _, _ => g_485
  | 486, _, _ => g_486
  | 487, _, _ => g_487
  | 488, _, _ => g_488
  | 489, _, _ => g_489
  | 490, _, _ => g_490
  | 491, _, _ => g_491
  | 492, _, _ => g_492
  | 493, _, _ => g_493
  | 494, _, _ => g_494
  | 495, _, _ => g_495
  | 496, _, _ => g_496
  | 497, _, _ => g_497
  | 498, _, _ => g_498
  | 499, _, _ => g_499
  | 500, _, _ => g_500
  | 501, _, _ => g_501
  | 502, _, _ => g_502
  | 503, _, _ => g_503
  | 504, _, _ => g_504
  | 505, _, _ => g_505
  | 506, _, _ => g_506
  | 507, _, _ => g_507
  | 508, _, _ => g_508
  | 509, _, _ => g_509
  | 510, _, _ => g_510
  | 511, _, _ => g_511
  | 512, _, _ => g_512
  | 513, _, _ => g_513
  | 514, _, _ => g_514
  | 515, _, _ => g_515
  | 516, _, _ => g_516
  | 517, _, _ => g_517
  | 518, _, _ => g_518
  | 519, _, _ => g_519
  | 520, _, _ => g_520
  | 521, _, _ => g_521
  | 522, _, _ => g_522
  | 523, _, _ => g_523
  | 524, _, _ => g_524
  | 525, _, _ => g_525
  | 526, _, _ => g_526
  | 527, _, _ => g_527
  | 528, _, _ => g_528
  | 529, _, _ => g_529
  | 530, _, _ => g_530
  | 531, _, _ => g_531
  | 532, _, _ => g_532
  | 533, _, _ => g_533
  | 534, _, _ => g_534
  | 535, _, _ => g_535
  | 536, _, _ => g_536
  | 537, _, _ => g_537
  | 538, _, _ => g_538
  | 539, _, _ => g_539
  | 540, _, _ => g_540
  | 541, _, _ => g_541
  | 542, _, _ => g_542
  | 543, _, _ => g_543
  | 544, _, _ => g_544
  | 545, _, _ => g_545
  | 546, _, _ => g_546
  | 547, _, _ => g_547
  | 548, _, _ => g_548
  | 549, _, _ => g_549
  | 550, _, _ => g_550
  | 551, _, _ => g_551
  | 552, _, _ => g_552
  | 553, _, _ => g_553
  | 554, _, _ => g_554
  | 555, _, _ => g_555
  | 556, _, _ => g_556
  | 557, _, _ => g_557
  | 558, _, _ => g_558
  | 559, _, _ => g_559
  | 560, _, _ => g_560
  | 561, _, _ => g_561
  | 562, _, _ => g_562
  | 563, _, _ => g_563
  | 564, _, _ => g_564
  | 565, _, _ => g_565
  | 566, _, _ => g_566
  | 567, _, _ => g_567
  | 568, _, _ => g_568
  | 569, _, _ => g_569
  | 570, _, _ => g_570
  | 571, _, _ => g_571
  | 572, _, _ => g_572
  | 573, _, _ => g_573
  | 574, _, _ => g_574
  | 575, _, _ => g_575
  | 576, _, _ => g_576
  | 577, _, _ => g_577
  | 578, _, _ => g_578
  | 579, _, _ => g_579
  | 580, _, _ => g_580
  | 581, _, _ => g_581
  | 582, _, _ => g_582
  | 583, _, _ => g_583
  | 584, _, _ => g_584
  | 585, _, _ => g_585
  | 586, _, _ => g_586
  | 587, _, _ => g_587
  | 588, _, _ => g_588
  | 589, _, _ => g_589
  | 590, _, _ => g_590
  | 591, _, _ => g_591
  | 592, _, _ => g_592
  | 593, _, _ => g_593
  | 594, _, _ => g_594
  | 595, _, _ => g_595
  | 596, _, _ => g_596
  | 597, _, _ => g_597
  | 598, _, _ => g_598
  | 599, _, _ => g_599
  | 600, _, _ => g_600
  | 601, _, _ => g_601
  | 602, _, _ => g_602
  | 603, _, _ => g_603
  | 604, _, _ => g_604
  | 605, _, _ => g_605
  | 606, _, _ => g_606
  | 607, _, _ => g_607
  | 608, _, _ => g_608
  | 609, _, _ => g_609
  | 610, _, _ => g_610
  | 611, _, _ => g_611
  | 612, _, _ => g_612
  | 613, _, _ => g_613
  | 614, _, _ => g_614
  | 615, _, _ => g_615
  | 616, _, _ => g_616
  | 617, _, _ => g_617
  | 618, _, _ => g_618
  | 619, _, _ => g_619
  | 620, _, _ => g_620
  | 621, _, _ => g_621
  | 622, _, _ => g_622
  | 623, _, _ => g_623
  | 624, _, _ => g_624
  | 625, _, _ => g_625
  | 626, _, _ => g_626
  | 627, _, _ => g_627
  | 628, _, _ => g_628
  | 629, _, _ => g_629
  | 630, _, _ => g_630
  | 631, _, _ => g_631
  | 632, _, _ => g_632
  | 633, _, _ => g_633
  | 634, _, _ => g_634
  | 635, _, _ => g_635
  | 636, _, _ => g_636
  | 637, _, _ => g_637
  | 638, _, _ => g_638
  | 639, _, _ => g_639
  | 640, _, _ => g_640
  | 641, _, _ => g_641
  | 642, _, _ => g_642
  | 643, _, _ => g_643
  | 644, _, _ => g_644
  | 645, _, _ => g_645
  | 646, _, _ => g_646
  | 647, _, _ => g_647
  | 648, _, _ => g_648
  | 649, _, _ => g_649
  | 650, _, _ => g_650
  | 651, _, _ => g_651
  | 652, _, _ => g_652
  | 653, _, _ => g_653
  | 654, _, _ => g_654
  | 655, _, _ => g_655
  | 656, _, _ => g_656
  | 657, _, _ => g_657
  | 658, _, _ => g_658
  | 659, _, _ => g_659
  | 660, _, _ => g_660
  | 661, _, _ => g_661
  | 662, _, _ => g_662
  | 663, _, _ => g_663
  | 664, _, _ => g_664
  | 665, _, _ => g_665
  | 666, _, _ => g_666
  | 667, _, _ => g_667
  | 668, _, _ => g_668
  | 669, _, _ => g_669
  | 670, _, _ => g_670
  | 671, _, _ => g_671
  | 672, _, _ => g_672
  | 673, _, _ => g_673
  | 674, _, _ => g_674
  | 675, _, _ => g_675
  | 676, _, _ => g_676
  | 677, _, _ => g_677
  | 678, _, _ => g_678
  | 679, _, _ => g_679
  | 680, _, _ => g_680
  | 681, _, _ => g_681
  | 682, _, _ => g_682
  | 683, _, _ => g_683
  | 684, _, _ => g_684
  | 685, _, _ => g_685
  | 686, _, _ => g_686
  | 687, _, _ => g_687
  | 688, _, _ => g_688
  | 689, _, _ => g_689
  | 690, _, _ => g_690
  | 691, _, _ => g_691
  | 692, _, _ => g_692
  | 693, _, _ => g_693
  | 694, _, _ => g_694
  | 695, _, _ => g_695
  | 696, _, _ => g_696
  | 697, _, _ => g_697
  | 698, _, _ => g_698
  | 699, _, _ => g_699
  | 700, _, _ => g_700
  | 701, _, _ => g_701
  | 702, _, _ => g_702
  | 703, _, _ => g_703
  | 704, _, _ => g_704
  | 705, _, _ => g_705
  | 706, _, _ => g_706
  | 707, _, _ => g_707
  | 708, _, _ => g_708
  | 709, _, _ => g_709
  | 710, _, _ => g_710
  | 711, _, _ => g_711
  | 712, _, _ => g_712
  | 713, _, _ => g_713
  | 714, _, _ => g_714
  | 715, _, _ => g_715
  | 716, _, _ => g_716
  | 717, _, _ => g_717
  | 718, _, _ => g_718
  | 719, _, _ => g_719
  | 720, _, _ => g_720
  | 721, _, _ => g_721
  | 722, _, _ => g_722
  | 723, _, _ => g_723
  | 724, _, _ => g_724
  | 725, _, _ => g_725
  | 726, _, _ => g_726
  | 727, _, _ => g_727
  | 728, _, _ => g_728
  | 729, _, _ => g_729
  | 730, _, _ => g_730
  | 731, _, _ => g_731
  | 732, _, _ => g_732
  | 733, _, _ => g_733
  | 734, _, _ => g_734
  | 735, _, _ => g_735
  | 736, _, _ => g_736
  | 737, _, _ => g_737
  | 738, _, _ => g_738
  | 739, _, _ => g_739
  | 740, _, _ => g_740
  | 741, _, _ => g_741
  | 742, _, _ => g_742
  | 743, _, _ => g_743
  | 744, _, _ => g_744
  | 745, _, _ => g_745
  | 746, _, _ => g_746
  | 747, _, _ => g_747
  | 748, _, _ => g_748
  | 749, _, _ => g_749
  | 750, _, _ => g_750
  | 751, _, _ => g_751
  | 752, _, _ => g_752
  | 753, _, _ => g_753
  | 754, _, _ => g_754
  | 755, _, _ => g_755
  | 756, _, _ => g_756
  | 757, _, _ => g_757
  | 758, _, _ => g_758
  | 759, _, _ => g_759
  | 760, _, _ => g_760
  | 761, _, _ => g_761
  | 762, _, _ => g_762
  | 763, _, _ => g_763
  | 764, _, _ => g_764
  | 765, _, _ => g_765
  | 766, _, _ => g_766
  | 767, _, _ => g_767
  | 768, _, _ => g_768
  | 769, _, _ => g_769
  | 770, _, _ => g_770
  | 771, _, _ => g_771
  | 772, _, _ => g_772
  | 773, _, _ => g_773
  | 774, _, _ => g_774
  | 775, _, _ => g_775
  | 776, _, _ => g_776
  | 777, _, _ => g_777
  | 778, _, _ => g_778
  | 779, _, _ => g_779
  | 780, _, _ => g_780
  | 781, _, _ => g_781
  | 782, _, _ => g_782
  | 783, _, _ => g_783
  | 784, _, _ => g_784
  | 785, _, _ => g_785
  | 786, _, _ => g_786
  | 787, _, _ => g_787
  | 788, _, _ => g_788
  | 789, _, _ => g_789
  | 790, _, _ => g_790
  | 791, _, _ => g_791
  | 792, _, _ => g_792
  | 793, _, _ => g_793
  | 794, _, _ => g_794
  | 795, _, _ => g_795
  | 796, _, _ => g_796
  | 797, _, _ => g_797
  | 798, _, _ => g_798
  | 799, _, _ => g_799
  | 800, _, _ => g_800
  | 801, _, _ => g_801
  | 802, _, _ => g_802
  | 803, _, _ => g_803
  | 804, _, _ => g_804
  | 805, _, _ => g_805
  | 806, _, _ => g_806
  | 807, _, _ => g_807
  | 808, _, _ => g_808
  | 809, _, _ => g_809
  | 810, _, _ => g_810
  | 811, _, _ => g_811
  | 812, _, _ => g_812
  | 813, _, _ => g_813
  | 814, _, _ => g_814
  | 815, _, _ => g_815
  | 816, _, _ => g_816
  | 817, _, _ => g_817
  | 818, _, _ => g_818
  | 819, _, _ => g_819
  | 820, _, _ => g_820
  | 821, _, _ => g_821
  | 822, _, _ => g_822
  | 823, _, _ => g_823
  | 824, _, _ => g_824
  | 825, _, _ => g_825
  | 826, _, _ => g_826
  | 827, _, _ => g_827
  | 828, _, _ => g_828
  | 829, _, _ => g_829
  | 830, _, _ => g_830
  | 831, _, _ => g_831
  | 832, _, _ => g_832
  | 833, _, _ => g_833
  | 834, _, _ => g_834
  | 835, _, _ => g_835
  | 836, _, _ => g_836
  | 837, _, _ => g_837
  | 838, _, _ => g_838
  | 839, _, _ => g_839
  | 840, _, _ => g_840
  | 841, _, _ => g_841
  | 842, _, _ => g_842
  | 843, _, _ => g_843
  | 844, _, _ => g_844
  | 845, _, _ => g_845
  | 846, _, _ => g_846
  | 847, _, _ => g_847
  | 848, _, _ => g_848
  | 849, _, _ => g_849
  | 850, _, _ => g_850
  | 851, _, _ => g_851
  | 852, _, _ => g_852
  | 853, _, _ => g_853
  | 854, _, _ => g_854
  | 855, _, _ => g_855
  | 856, _, _ => g_856
  | 857, _, _ => g_857
  | 858, _, _ => g_858
  | 859, _, _ => g_859
  | 860, _, _ => g_860
  | 861, _, _ => g_861
  | 862, _, _ => g_862
  | 863, _, _ => g_863
  | 864, _, _ => g_864
  | 865, _, _ => g_865
  | 866, _, _ => g_866
  | 867, _, _ => g_867
  | 868, _, _ => g_868
  | 869, _, _ => g_869
  | 870, _, _ => g_870
  | 871, _, _ => g_871
  | 872, _, _ => g_872
  | 873, _, _ => g_873
  | 874, _, _ => g_874
  | 875, _, _ => g_875
  | 876, _, _ => g_876
  | 877, _, _ => g_877
  | 878, _, _ => g_878
  | 879, _, _ => g_879
  | 880, _, _ => g_880
  | 881, _, _ => g_881
  | 882, _, _ => g_882
  | 883, _, _ => g_883
  | 884, _, _ => g_884
  | 885, _, _ => g_885
  | 886, _, _ => g_886
  | 887, _, _ => g_887
  | 888, _, _ => g_888
  | 889, _, _ => g_889
  | 890, _, _ => g_890
  | 891, _, _ => g_891
  | 892, _, _ => g_892
  | 893, _, _ => g_893
  | 894, _, _ => g_894
  | 895, _, _ => g_895
  | 896, _, _ => g_896
  | 897, _, _ => g_897
  | 898, _, _ => g_898
  | 899, _, _ => g_899
  | 900, _, _ => g_900
  | 901, _, _ => g_901
  | 902, _, _ => g_902
  | 903, _, _ => g_903
  | 904, _, _ => g_904
  | 905, _, _ => g_905
  | 906, _, _ => g_906
  | 907, _, _ => g_907
  | 908, _, _ => g_908
  | 909, _, _ => g_909
  | 910, _, _ => g_910
  | 911, _, _ => g_911
  | 912, _, _ => g_912
  | 913, _, _ => g_913
  | 914, _, _ => g_914
  | 915, _, _ => g_915
  | 916, _, _ => g_916
  | 917, _, _ => g_917
  | 918, _, _ => g_918
  | 919, _, _ => g_919
  | 920, _, _ => g_920
  | 921, _, _ => g_921
  | 922, _, _ => g_922
  | 923, _, _ => g_923
  | 924, _, _ => g_924
  | 925, _, _ => g_925
  | 926, _, _ => g_926
  | 927, _, _ => g_927
  | 928, _, _ => g_928
  | 929, _, _ => g_929
  | 930, _, _ => g_930
  | 931, _, _ => g_931
  | 932, _, _ => g_932
  | 933, _, _ => g_933
  | 934, _, _ => g_934
  | 935, _, _ => g_935
  | 936, _, _ => g_936
  | 937, _, _ => g_937
  | 938, _, _ => g_938
  | 939, _, _ => g_939
  | 940, _, _ => g_940
  | 941, _, _ => g_941
  | 942, _, _ => g_942
  | 943, _, _ => g_943
  | 944, _, _ => g_944
  | 945, _, _ => g_945
  | 946, _, _ => g_946
  | 947, _, _ => g_947
  | 948, _, _ => g_948
  | 949, _, _ => g_949
  | 950, _, _ => g_950
  | 951, _, _ => g_951
  | 952, _, _ => g_952
  | 953, _, _ => g_953
  | 954, _, _ => g_954
  | 955, _, _ => g_955
  | 956, _, _ => g_956
  | 957, _, _ => g_957
  | 958, _, _ => g_958
  | 959, _, _ => g_959
  | 960, _, _ => g_960
  | 961, _, _ => g_961
  | 962, _, _ => g_962
  | 963, _, _ => g_963
  | 964, _, _ => g_964
  | 965, _, _ => g_965
  | 966, _, _ => g_966
  | 967, _, _ => g_967
  | 968, _, _ => g_968
  | 969, _, _ => g_969
  | 970, _, _ => g_970
  | 971, _, _ => g_971
  | 972, _, _ => g_972
  | 973, _, _ => g_973
  | 974, _, _ => g_974
  | 975, _, _ => g_975
  | 976, _, _ => g_976
  | 977, _, _ => g_977
  | 978, _, _ => g_978
  | 979, _, _ => g_979
  | 980, _, _ => g_980
  | 981, _, _ => g_981
  | 982, _, _ => g_982
  | 983, _, _ => g_983
  | 984, _, _ => g_984
  | 985, _, _ => g_985
  | 986, _, _ => g_986
  | 987, _, _ => g_987
  | 988, _, _ => g_988
  | 989, _, _ => g_989
  | 990, _, _ => g_990
  | 991, _, _ => g_991
  | 992, _, _ => g_992
  | 993, _, _ => g_993
  | 994, _, _ => g_994
  | 995, _, _ => g_995
  | 996, _, _ => g_996
  | 997, _, _ => g_997
  | 998, _, _ => g_998
  | 999, _, _ => g_999
  | 1000, _, _ => g_1000
  | n + 1001, _, h2 => by omega
end OMA.R2H1

open OMA.R2H1 in
theorem OMA.solution : OMA.R_oeis_a004000_R2.H1 := by
  intro m h1 h2
  exact goodr_good m (all_goodr m h1 h2)

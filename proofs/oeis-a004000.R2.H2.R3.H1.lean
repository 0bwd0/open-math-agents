import OMAReductions.R_oeis_a004000_R2_H2_R3
import Mathlib

/-!
# Step oeis-a004000.R2.H2.R3.H1: the finite part of the narrowed open core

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

namespace OMA.R2H1b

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
lemma g_77 : goodr 77 := by
  refine Or.inl ⟨0, 5, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_145 : goodr 145 := by
  refine Or.inl ⟨0, 6, ?_⟩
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
lemma g_666677 : goodr 666677 := by
  refine Or.inl ⟨0, 13, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_133333444 : goodr 133333444 := by
  refine Or.inl ⟨0, 18, ?_⟩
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
lemma g_111177 : goodr 111177 := by
  refine Or.inr ⟨0, 2, by decide, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_228888 : goodr 228888 := prer (by decide) g_111177
set_option maxRecDepth 100000 in
lemma g_11127 : goodr 11127 := by
  refine Or.inr ⟨0, 2, by decide, ?_⟩
  decide
set_option maxRecDepth 100000 in
lemma g_23388 : goodr 23388 := prer (by decide) g_11127
set_option maxRecDepth 100000 in
lemma g_123 : goodr 123 := prer (by decide) g_444
set_option maxRecDepth 100000 in
lemma g_159 : goodr 159 := prer (by decide) g_111
set_option maxRecDepth 100000 in
lemma g_189 : goodr 189 := prer (by decide) g_117
set_option maxRecDepth 100000 in
lemma g_11288889 : goodr 11288889 := prer (by decide) g_111177
set_option maxRecDepth 100000 in
lemma g_1006 : goodr 1006 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_1029 : goodr 1029 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_1043 : goodr 1043 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_1049 : goodr 1049 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1059 : goodr 1059 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1066 : goodr 1066 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1075 : goodr 1075 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1087 : goodr 1087 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_1089 : goodr 1089 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1119 : goodr 1119 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_1133 : goodr 1133 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_1139 : goodr 1139 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1149 : goodr 1149 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1156 : goodr 1156 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1165 : goodr 1165 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1177 : goodr 1177 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_1179 : goodr 1179 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1191 : goodr 1191 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_1193 : goodr 1193 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1194 : goodr 1194 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1197 : goodr 1197 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1209 : goodr 1209 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_1210 : goodr 1210 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1229 : goodr 1229 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1239 : goodr 1239 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1246 : goodr 1246 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1250 : goodr 1250 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_1255 : goodr 1255 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1267 : goodr 1267 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_1269 : goodr 1269 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1281 : goodr 1281 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_1283 : goodr 1283 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1284 : goodr 1284 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1287 : goodr 1287 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1291 : goodr 1291 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1295 : goodr 1295 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_1300 : goodr 1300 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1313 : goodr 1313 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_1319 : goodr 1319 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1329 : goodr 1329 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1336 : goodr 1336 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1340 : goodr 1340 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_1357 : goodr 1357 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_1359 : goodr 1359 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1371 : goodr 1371 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_1373 : goodr 1373 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1374 : goodr 1374 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1377 : goodr 1377 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1381 : goodr 1381 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1385 : goodr 1385 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_1390 : goodr 1390 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1398 : goodr 1398 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_1399 : goodr 1399 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1403 : goodr 1403 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_1409 : goodr 1409 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1419 : goodr 1419 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1426 : goodr 1426 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1430 : goodr 1430 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_1435 : goodr 1435 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1447 : goodr 1447 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_1449 : goodr 1449 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1461 : goodr 1461 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_1463 : goodr 1463 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1464 : goodr 1464 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1467 : goodr 1467 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1471 : goodr 1471 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1475 : goodr 1475 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_1480 : goodr 1480 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1488 : goodr 1488 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_1489 : goodr 1489 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1497 : goodr 1497 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_1509 : goodr 1509 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1516 : goodr 1516 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1520 : goodr 1520 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_1525 : goodr 1525 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1537 : goodr 1537 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_1539 : goodr 1539 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1551 : goodr 1551 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_1553 : goodr 1553 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1554 : goodr 1554 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1557 : goodr 1557 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1561 : goodr 1561 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1565 : goodr 1565 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_1570 : goodr 1570 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1578 : goodr 1578 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_1579 : goodr 1579 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1587 : goodr 1587 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_1606 : goodr 1606 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1610 : goodr 1610 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_1615 : goodr 1615 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1627 : goodr 1627 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_1629 : goodr 1629 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1641 : goodr 1641 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_1643 : goodr 1643 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1644 : goodr 1644 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1647 : goodr 1647 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1651 : goodr 1651 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1655 : goodr 1655 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_1660 : goodr 1660 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1668 : goodr 1668 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_1669 : goodr 1669 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1700 : goodr 1700 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_1705 : goodr 1705 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1717 : goodr 1717 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_1719 : goodr 1719 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1731 : goodr 1731 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_1733 : goodr 1733 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1734 : goodr 1734 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1737 : goodr 1737 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1741 : goodr 1741 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1745 : goodr 1745 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_1750 : goodr 1750 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1758 : goodr 1758 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_1759 : goodr 1759 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1767 : goodr 1767 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_1790 : goodr 1790 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_1795 : goodr 1795 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1799 : goodr 1799 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_1807 : goodr 1807 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_1809 : goodr 1809 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1821 : goodr 1821 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_1823 : goodr 1823 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1824 : goodr 1824 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1827 : goodr 1827 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1831 : goodr 1831 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1835 : goodr 1835 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_1840 : goodr 1840 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1848 : goodr 1848 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_1849 : goodr 1849 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1857 : goodr 1857 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_1880 : goodr 1880 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_1885 : goodr 1885 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1889 : goodr 1889 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_1911 : goodr 1911 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_1913 : goodr 1913 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_1914 : goodr 1914 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_1917 : goodr 1917 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_1921 : goodr 1921 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1925 : goodr 1925 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_1930 : goodr 1930 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_1938 : goodr 1938 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_1939 : goodr 1939 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1947 : goodr 1947 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_1970 : goodr 1970 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_1975 : goodr 1975 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_1979 : goodr 1979 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_1992 : goodr 1992 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_2005 : goodr 2005 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_2011 : goodr 2011 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_2015 : goodr 2015 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_2028 : goodr 2028 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_2042 : goodr 2042 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_2048 : goodr 2048 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2058 : goodr 2058 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2065 : goodr 2065 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2074 : goodr 2074 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2086 : goodr 2086 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_2088 : goodr 2088 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2101 : goodr 2101 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_2105 : goodr 2105 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_2118 : goodr 2118 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_2132 : goodr 2132 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_2138 : goodr 2138 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2148 : goodr 2148 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2155 : goodr 2155 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2164 : goodr 2164 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2176 : goodr 2176 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_2178 : goodr 2178 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2190 : goodr 2190 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_2192 : goodr 2192 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2193 : goodr 2193 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2196 : goodr 2196 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2208 : goodr 2208 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_2222 : goodr 2222 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_2228 : goodr 2228 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2238 : goodr 2238 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2245 : goodr 2245 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2254 : goodr 2254 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2266 : goodr 2266 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_2268 : goodr 2268 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2280 : goodr 2280 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_2282 : goodr 2282 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2283 : goodr 2283 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2286 : goodr 2286 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2290 : goodr 2290 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_2294 : goodr 2294 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_2312 : goodr 2312 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_2318 : goodr 2318 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2328 : goodr 2328 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2330 : goodr 2330 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_2335 : goodr 2335 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2344 : goodr 2344 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2356 : goodr 2356 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_2358 : goodr 2358 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2370 : goodr 2370 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_2372 : goodr 2372 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2373 : goodr 2373 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2376 : goodr 2376 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2380 : goodr 2380 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_2384 : goodr 2384 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_2393 : goodr 2393 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_2397 : goodr 2397 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_2398 : goodr 2398 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_2402 : goodr 2402 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_2408 : goodr 2408 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2418 : goodr 2418 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2420 : goodr 2420 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_2425 : goodr 2425 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2434 : goodr 2434 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2446 : goodr 2446 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_2448 : goodr 2448 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2460 : goodr 2460 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_2462 : goodr 2462 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2463 : goodr 2463 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2466 : goodr 2466 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2470 : goodr 2470 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_2474 : goodr 2474 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_2483 : goodr 2483 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_2487 : goodr 2487 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_2488 : goodr 2488 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_2496 : goodr 2496 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_2508 : goodr 2508 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2510 : goodr 2510 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_2515 : goodr 2515 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2524 : goodr 2524 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2536 : goodr 2536 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_2538 : goodr 2538 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2550 : goodr 2550 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_2552 : goodr 2552 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2553 : goodr 2553 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2556 : goodr 2556 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2560 : goodr 2560 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_2564 : goodr 2564 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_2573 : goodr 2573 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_2577 : goodr 2577 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_2578 : goodr 2578 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_2586 : goodr 2586 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_2600 : goodr 2600 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_2605 : goodr 2605 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2614 : goodr 2614 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2626 : goodr 2626 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_2628 : goodr 2628 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2640 : goodr 2640 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_2642 : goodr 2642 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2643 : goodr 2643 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2646 : goodr 2646 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2650 : goodr 2650 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_2654 : goodr 2654 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_2663 : goodr 2663 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_2667 : goodr 2667 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_2668 : goodr 2668 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_2676 : goodr 2676 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_2690 : goodr 2690 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_2704 : goodr 2704 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2716 : goodr 2716 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_2718 : goodr 2718 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2730 : goodr 2730 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_2732 : goodr 2732 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2733 : goodr 2733 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2736 : goodr 2736 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2740 : goodr 2740 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_2744 : goodr 2744 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_2753 : goodr 2753 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_2757 : goodr 2757 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_2758 : goodr 2758 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_2766 : goodr 2766 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_2780 : goodr 2780 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_2794 : goodr 2794 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2798 : goodr 2798 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_2806 : goodr 2806 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_2808 : goodr 2808 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2820 : goodr 2820 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_2822 : goodr 2822 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2823 : goodr 2823 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2826 : goodr 2826 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2830 : goodr 2830 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_2834 : goodr 2834 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_2843 : goodr 2843 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_2847 : goodr 2847 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_2848 : goodr 2848 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_2856 : goodr 2856 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_2870 : goodr 2870 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_2884 : goodr 2884 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2888 : goodr 2888 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_2910 : goodr 2910 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_2912 : goodr 2912 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_2913 : goodr 2913 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_2916 : goodr 2916 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_2920 : goodr 2920 := prer (by decide) g_1223
set_option maxRecDepth 100000 in
lemma g_2924 : goodr 2924 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_2933 : goodr 2933 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_2937 : goodr 2937 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_2938 : goodr 2938 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_2946 : goodr 2946 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_2960 : goodr 2960 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_2974 : goodr 2974 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_2978 : goodr 2978 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_2991 : goodr 2991 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_3004 : goodr 3004 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_3010 : goodr 3010 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_3014 : goodr 3014 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_3023 : goodr 3023 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_3027 : goodr 3027 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_3041 : goodr 3041 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_3047 : goodr 3047 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3057 : goodr 3057 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3064 : goodr 3064 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3073 : goodr 3073 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3085 : goodr 3085 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_3087 : goodr 3087 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3099 : goodr 3099 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_3100 : goodr 3100 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_3104 : goodr 3104 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_3113 : goodr 3113 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_3117 : goodr 3117 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_3131 : goodr 3131 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_3137 : goodr 3137 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3147 : goodr 3147 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3154 : goodr 3154 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3163 : goodr 3163 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3175 : goodr 3175 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_3177 : goodr 3177 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3189 : goodr 3189 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_3191 : goodr 3191 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3192 : goodr 3192 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3195 : goodr 3195 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3203 : goodr 3203 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_3207 : goodr 3207 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_3221 : goodr 3221 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_3227 : goodr 3227 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3237 : goodr 3237 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3244 : goodr 3244 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3253 : goodr 3253 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3265 : goodr 3265 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_3267 : goodr 3267 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3279 : goodr 3279 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_3281 : goodr 3281 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3282 : goodr 3282 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3285 : goodr 3285 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3293 : goodr 3293 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_3311 : goodr 3311 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_3317 : goodr 3317 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3327 : goodr 3327 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3334 : goodr 3334 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3343 : goodr 3343 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3355 : goodr 3355 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_3357 : goodr 3357 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3369 : goodr 3369 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_3371 : goodr 3371 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3372 : goodr 3372 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3375 : goodr 3375 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3383 : goodr 3383 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_3399 : goodr 3399 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_3392 : goodr 3392 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_3396 : goodr 3396 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_3397 : goodr 3397 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_3401 : goodr 3401 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_3407 : goodr 3407 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3410 : goodr 3410 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_3417 : goodr 3417 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3424 : goodr 3424 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3433 : goodr 3433 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3445 : goodr 3445 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_3447 : goodr 3447 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3450 : goodr 3450 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3459 : goodr 3459 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_3461 : goodr 3461 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3462 : goodr 3462 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3465 : goodr 3465 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3473 : goodr 3473 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_3482 : goodr 3482 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_3486 : goodr 3486 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_3487 : goodr 3487 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_3491 : goodr 3491 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_3495 : goodr 3495 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_3500 : goodr 3500 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_3507 : goodr 3507 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3514 : goodr 3514 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3523 : goodr 3523 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3535 : goodr 3535 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_3537 : goodr 3537 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3540 : goodr 3540 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3549 : goodr 3549 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_3551 : goodr 3551 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3552 : goodr 3552 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3555 : goodr 3555 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3563 : goodr 3563 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_3572 : goodr 3572 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_3576 : goodr 3576 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_3577 : goodr 3577 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_3579 : goodr 3579 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_3581 : goodr 3581 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_3585 : goodr 3585 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_3590 : goodr 3590 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_3604 : goodr 3604 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3613 : goodr 3613 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3625 : goodr 3625 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_3627 : goodr 3627 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3630 : goodr 3630 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3639 : goodr 3639 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_3641 : goodr 3641 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3642 : goodr 3642 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3645 : goodr 3645 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3653 : goodr 3653 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_3662 : goodr 3662 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_3666 : goodr 3666 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_3667 : goodr 3667 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_3669 : goodr 3669 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_3671 : goodr 3671 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_3675 : goodr 3675 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_3680 : goodr 3680 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_3703 : goodr 3703 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3715 : goodr 3715 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_3717 : goodr 3717 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3720 : goodr 3720 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3729 : goodr 3729 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_3731 : goodr 3731 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3732 : goodr 3732 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3735 : goodr 3735 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3743 : goodr 3743 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_3752 : goodr 3752 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_3756 : goodr 3756 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_3757 : goodr 3757 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_3759 : goodr 3759 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_3761 : goodr 3761 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_3765 : goodr 3765 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_3770 : goodr 3770 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_3793 : goodr 3793 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3797 : goodr 3797 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_3805 : goodr 3805 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_3807 : goodr 3807 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3810 : goodr 3810 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3819 : goodr 3819 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_3821 : goodr 3821 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3822 : goodr 3822 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3825 : goodr 3825 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3833 : goodr 3833 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_3842 : goodr 3842 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_3846 : goodr 3846 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_3847 : goodr 3847 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_3849 : goodr 3849 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_3851 : goodr 3851 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_3855 : goodr 3855 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_3860 : goodr 3860 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_3883 : goodr 3883 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3887 : goodr 3887 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_3900 : goodr 3900 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3909 : goodr 3909 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_3911 : goodr 3911 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_3912 : goodr 3912 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_3915 : goodr 3915 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3923 : goodr 3923 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_3932 : goodr 3932 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_3936 : goodr 3936 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_3937 : goodr 3937 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_3939 : goodr 3939 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_3941 : goodr 3941 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_3945 : goodr 3945 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_3950 : goodr 3950 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_3973 : goodr 3973 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_3977 : goodr 3977 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_3990 : goodr 3990 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_4003 : goodr 4003 := prer (by decide) g_77
set_option maxRecDepth 100000 in
lemma g_4009 : goodr 4009 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_4013 : goodr 4013 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_4022 : goodr 4022 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_4026 : goodr 4026 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_4029 : goodr 4029 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_4035 : goodr 4035 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_4040 : goodr 4040 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_4046 : goodr 4046 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4056 : goodr 4056 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4063 : goodr 4063 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4072 : goodr 4072 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4084 : goodr 4084 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_4086 : goodr 4086 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4098 : goodr 4098 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_4103 : goodr 4103 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_4112 : goodr 4112 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_4116 : goodr 4116 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_4119 : goodr 4119 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_4121 : goodr 4121 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_4125 : goodr 4125 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_4130 : goodr 4130 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_4136 : goodr 4136 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4146 : goodr 4146 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4153 : goodr 4153 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4162 : goodr 4162 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4174 : goodr 4174 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_4176 : goodr 4176 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4188 : goodr 4188 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_4190 : goodr 4190 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4191 : goodr 4191 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4194 : goodr 4194 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4202 : goodr 4202 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_4206 : goodr 4206 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_4209 : goodr 4209 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_4211 : goodr 4211 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_4215 : goodr 4215 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_4220 : goodr 4220 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_4226 : goodr 4226 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4236 : goodr 4236 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4243 : goodr 4243 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4252 : goodr 4252 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4264 : goodr 4264 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_4266 : goodr 4266 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4278 : goodr 4278 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_4280 : goodr 4280 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4281 : goodr 4281 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4284 : goodr 4284 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4292 : goodr 4292 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_4301 : goodr 4301 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_4305 : goodr 4305 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_4310 : goodr 4310 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_4316 : goodr 4316 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4326 : goodr 4326 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4333 : goodr 4333 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4342 : goodr 4342 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4354 : goodr 4354 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_4356 : goodr 4356 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4368 : goodr 4368 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_4370 : goodr 4370 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4374 : goodr 4374 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4382 : goodr 4382 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_4391 : goodr 4391 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_4395 : goodr 4395 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_4396 : goodr 4396 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_4398 : goodr 4398 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_4400 : goodr 4400 := prer (by decide) g_4444
set_option maxRecDepth 100000 in
lemma g_4406 : goodr 4406 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4416 : goodr 4416 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4423 : goodr 4423 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4432 : goodr 4432 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4446 : goodr 4446 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4458 : goodr 4458 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_4460 : goodr 4460 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4461 : goodr 4461 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4464 : goodr 4464 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4472 : goodr 4472 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_4488 : goodr 4488 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_4481 : goodr 4481 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_4485 : goodr 4485 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_4486 : goodr 4486 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_4490 : goodr 4490 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_4499 : goodr 4499 := prer (by decide) g_13444
set_option maxRecDepth 100000 in
lemma g_4494 : goodr 4494 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_4506 : goodr 4506 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4513 : goodr 4513 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4522 : goodr 4522 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4530 : goodr 4530 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4534 : goodr 4534 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_4536 : goodr 4536 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4540 : goodr 4540 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4548 : goodr 4548 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_4550 : goodr 4550 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4551 : goodr 4551 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4554 : goodr 4554 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4562 : goodr 4562 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_4578 : goodr 4578 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_4571 : goodr 4571 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_4575 : goodr 4575 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_4576 : goodr 4576 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_4580 : goodr 4580 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_4589 : goodr 4589 := prer (by decide) g_13444
set_option maxRecDepth 100000 in
lemma g_4584 : goodr 4584 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_4593 : goodr 4593 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_4594 : goodr 4594 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_4603 : goodr 4603 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4612 : goodr 4612 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4620 : goodr 4620 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4624 : goodr 4624 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_4626 : goodr 4626 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4630 : goodr 4630 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4638 : goodr 4638 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_4640 : goodr 4640 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4641 : goodr 4641 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4644 : goodr 4644 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4652 : goodr 4652 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_4661 : goodr 4661 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_4665 : goodr 4665 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_4666 : goodr 4666 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_4668 : goodr 4668 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_4670 : goodr 4670 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_4674 : goodr 4674 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_4679 : goodr 4679 := prer (by decide) g_13444
set_option maxRecDepth 100000 in
lemma g_4683 : goodr 4683 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_4684 : goodr 4684 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_4702 : goodr 4702 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4710 : goodr 4710 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4714 : goodr 4714 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_4716 : goodr 4716 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4720 : goodr 4720 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4728 : goodr 4728 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_4730 : goodr 4730 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4731 : goodr 4731 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4734 : goodr 4734 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4742 : goodr 4742 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_4751 : goodr 4751 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_4755 : goodr 4755 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_4756 : goodr 4756 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_4758 : goodr 4758 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_4760 : goodr 4760 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_4764 : goodr 4764 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_4769 : goodr 4769 := prer (by decide) g_13444
set_option maxRecDepth 100000 in
lemma g_4773 : goodr 4773 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_4774 : goodr 4774 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_4792 : goodr 4792 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4796 : goodr 4796 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_4800 : goodr 4800 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4804 : goodr 4804 := prer (by decide) g_8888
set_option maxRecDepth 100000 in
lemma g_4806 : goodr 4806 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4810 : goodr 4810 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4818 : goodr 4818 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_4820 : goodr 4820 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4821 : goodr 4821 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4824 : goodr 4824 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4832 : goodr 4832 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_4841 : goodr 4841 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_4845 : goodr 4845 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_4846 : goodr 4846 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_4848 : goodr 4848 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_4850 : goodr 4850 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_4854 : goodr 4854 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_4859 : goodr 4859 := prer (by decide) g_13444
set_option maxRecDepth 100000 in
lemma g_4863 : goodr 4863 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_4864 : goodr 4864 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_4882 : goodr 4882 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4886 : goodr 4886 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_4890 : goodr 4890 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_4900 : goodr 4900 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4908 : goodr 4908 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_4910 : goodr 4910 := prer (by decide) g_145
set_option maxRecDepth 100000 in
lemma g_4911 : goodr 4911 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_4914 : goodr 4914 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_4922 : goodr 4922 := prer (by decide) g_1267
set_option maxRecDepth 100000 in
lemma g_4931 : goodr 4931 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_4935 : goodr 4935 := prer (by decide) g_1239
set_option maxRecDepth 100000 in
lemma g_4936 : goodr 4936 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_4938 : goodr 4938 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_4940 : goodr 4940 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_4944 : goodr 4944 := prer (by decide) g_3489
set_option maxRecDepth 100000 in
lemma g_4949 : goodr 4949 := prer (by decide) g_13444
set_option maxRecDepth 100000 in
lemma g_4953 : goodr 4953 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_4954 : goodr 4954 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_4972 : goodr 4972 := prer (by decide) g_6677
set_option maxRecDepth 100000 in
lemma g_4976 : goodr 4976 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_4980 : goodr 4980 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_4990 : goodr 4990 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_5577 : goodr 5577 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_5588 : goodr 5588 := prer (by decide) g_13444
set_option maxRecDepth 100000 in
lemma g_4371 : goodr 4371 := prer (by decide) g_156
set_option maxRecDepth 100000 in
lemma g_5667 : goodr 5667 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_5678 : goodr 5678 := prer (by decide) g_13444
set_option maxRecDepth 100000 in
lemma g_2889999 : goodr 2889999 := prer (by decide) g_11288889
set_option maxRecDepth 100000 in
lemma g_6666 : goodr 6666 := prer (by decide) g_12333
set_option maxRecDepth 100000 in
lemma g_7799 : goodr 7799 := prer (by decide) g_16777
set_option maxRecDepth 100000 in
lemma g_7889 : goodr 7889 := prer (by decide) g_16777
set_option maxRecDepth 100000 in
lemma g_55666688 : goodr 55666688 := prer (by decide) g_133333444
set_option maxRecDepth 100000 in
lemma g_11289 : goodr 11289 := prer (by decide) g_159
set_option maxRecDepth 100000 in
lemma g_44446 : goodr 44446 := prer (by decide) g_1889
set_option maxRecDepth 100000 in
lemma g_11889 : goodr 11889 := prer (by decide) g_117
set_option maxRecDepth 100000 in
lemma g_123334444 : goodr 123334444 := prer (by decide) g_556667777
set_option maxRecDepth 100000 in
lemma g_12399 : goodr 12399 := prer (by decide) g_11127
set_option maxRecDepth 100000 in
lemma g_12333337 : goodr 12333337 := prer (by decide) g_55666688
set_option maxRecDepth 100000 in
lemma g_45555 : goodr 45555 := prer (by decide) g_1119
set_option maxRecDepth 100000 in
lemma g_13389 : goodr 13389 := prer (by decide) g_11127
set_option maxRecDepth 100000 in
lemma g_1111788 : goodr 1111788 := prer (by decide) g_2889999
set_option maxRecDepth 100000 in
lemma g_112555 : goodr 112555 := prer (by decide) g_666677
set_option maxRecDepth 100000 in
lemma g_14559 : goodr 14559 := prer (by decide) g_111
set_option maxRecDepth 100000 in
lemma g_47777 : goodr 47777 := prer (by decide) g_112555
set_option maxRecDepth 100000 in
lemma g_4031 : goodr 4031 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_66 : goodr 66 := prer (by decide) g_123
set_option maxRecDepth 100000 in
lemma g_99 : goodr 99 := prer (by decide) g_189
set_option maxRecDepth 100000 in
lemma g_3324 : goodr 3324 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1005 : goodr 1005 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_1008 : goodr 1008 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_1012 : goodr 1012 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1016 : goodr 1016 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_1021 : goodr 1021 := prer (by decide) g_2222
set_option maxRecDepth 100000 in
lemma g_1025 : goodr 1025 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_1030 : goodr 1030 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1034 : goodr 1034 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_1038 : goodr 1038 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1047 : goodr 1047 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1048 : goodr 1048 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1052 : goodr 1052 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_1056 : goodr 1056 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1057 : goodr 1057 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1061 : goodr 1061 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_1065 : goodr 1065 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_1070 : goodr 1070 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_1074 : goodr 1074 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1078 : goodr 1078 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1083 : goodr 1083 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1084 : goodr 1084 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1092 : goodr 1092 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1093 : goodr 1093 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1096 : goodr 1096 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1102 : goodr 1102 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1106 : goodr 1106 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_1111 : goodr 1111 := prer (by decide) g_2222
set_option maxRecDepth 100000 in
lemma g_1115 : goodr 1115 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_1120 : goodr 1120 := prer (by decide) g_1133
set_option maxRecDepth 100000 in
lemma g_1124 : goodr 1124 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_1128 : goodr 1128 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1137 : goodr 1137 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1138 : goodr 1138 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1142 : goodr 1142 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_1146 : goodr 1146 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1147 : goodr 1147 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1151 : goodr 1151 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_1155 : goodr 1155 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_1160 : goodr 1160 := prer (by decide) g_1177
set_option maxRecDepth 100000 in
lemma g_1164 : goodr 1164 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1168 : goodr 1168 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1173 : goodr 1173 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1174 : goodr 1174 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1182 : goodr 1182 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1183 : goodr 1183 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1186 : goodr 1186 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1199 : goodr 1199 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1201 : goodr 1201 := prer (by decide) g_2222
set_option maxRecDepth 100000 in
lemma g_1205 : goodr 1205 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_1214 : goodr 1214 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_1218 : goodr 1218 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1227 : goodr 1227 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1228 : goodr 1228 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1230 : goodr 1230 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1232 : goodr 1232 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_1236 : goodr 1236 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1237 : goodr 1237 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1241 : goodr 1241 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_1245 : goodr 1245 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_1254 : goodr 1254 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1258 : goodr 1258 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1263 : goodr 1263 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1264 : goodr 1264 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1270 : goodr 1270 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_1272 : goodr 1272 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1273 : goodr 1273 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1276 : goodr 1276 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1289 : goodr 1289 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1293 : goodr 1293 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_1297 : goodr 1297 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_1304 : goodr 1304 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_1308 : goodr 1308 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1317 : goodr 1317 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1318 : goodr 1318 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1320 : goodr 1320 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1322 : goodr 1322 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_1326 : goodr 1326 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1327 : goodr 1327 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1331 : goodr 1331 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_1335 : goodr 1335 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_1344 : goodr 1344 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1348 : goodr 1348 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1353 : goodr 1353 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1354 : goodr 1354 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1360 : goodr 1360 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_1362 : goodr 1362 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1363 : goodr 1363 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1366 : goodr 1366 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1379 : goodr 1379 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1383 : goodr 1383 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_1387 : goodr 1387 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_17778 : goodr 17778 := prer (by decide) g_14559
set_option maxRecDepth 100000 in
lemma g_1394 : goodr 1394 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_1407 : goodr 1407 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1408 : goodr 1408 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1410 : goodr 1410 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1412 : goodr 1412 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_1416 : goodr 1416 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1417 : goodr 1417 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1421 : goodr 1421 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_1425 : goodr 1425 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_1434 : goodr 1434 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1438 : goodr 1438 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1443 : goodr 1443 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1444 : goodr 1444 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1450 : goodr 1450 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_1452 : goodr 1452 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1453 : goodr 1453 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1456 : goodr 1456 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1469 : goodr 1469 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1473 : goodr 1473 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_1477 : goodr 1477 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_1484 : goodr 1484 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_1493 : goodr 1493 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_1500 : goodr 1500 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1502 : goodr 1502 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_1506 : goodr 1506 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1507 : goodr 1507 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1511 : goodr 1511 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_1515 : goodr 1515 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_1524 : goodr 1524 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1528 : goodr 1528 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1533 : goodr 1533 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1534 : goodr 1534 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1540 : goodr 1540 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_1542 : goodr 1542 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1543 : goodr 1543 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1546 : goodr 1546 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1559 : goodr 1559 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1563 : goodr 1563 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_1567 : goodr 1567 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_1574 : goodr 1574 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_1583 : goodr 1583 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_1590 : goodr 1590 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_1592 : goodr 1592 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_1596 : goodr 1596 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_1597 : goodr 1597 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_1599 : goodr 1599 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1601 : goodr 1601 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_1605 : goodr 1605 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_1614 : goodr 1614 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1618 : goodr 1618 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1623 : goodr 1623 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1624 : goodr 1624 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1630 : goodr 1630 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_1632 : goodr 1632 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1633 : goodr 1633 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1636 : goodr 1636 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1649 : goodr 1649 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1653 : goodr 1653 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_1657 : goodr 1657 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_1664 : goodr 1664 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_1673 : goodr 1673 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_1680 : goodr 1680 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_1682 : goodr 1682 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_1686 : goodr 1686 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_1687 : goodr 1687 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_1689 : goodr 1689 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1691 : goodr 1691 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_1695 : goodr 1695 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_1696 : goodr 1696 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_1704 : goodr 1704 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_1708 : goodr 1708 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1713 : goodr 1713 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1714 : goodr 1714 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1720 : goodr 1720 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_1722 : goodr 1722 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1723 : goodr 1723 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1726 : goodr 1726 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1739 : goodr 1739 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1743 : goodr 1743 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_1747 : goodr 1747 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_1754 : goodr 1754 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_1763 : goodr 1763 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_1770 : goodr 1770 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_1772 : goodr 1772 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_1776 : goodr 1776 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_1777 : goodr 1777 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_1779 : goodr 1779 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1781 : goodr 1781 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_1785 : goodr 1785 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_1786 : goodr 1786 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_1794 : goodr 1794 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_1803 : goodr 1803 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_1804 : goodr 1804 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_1810 : goodr 1810 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_1812 : goodr 1812 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1813 : goodr 1813 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1816 : goodr 1816 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1829 : goodr 1829 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1833 : goodr 1833 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_1837 : goodr 1837 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_1844 : goodr 1844 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_1853 : goodr 1853 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_1860 : goodr 1860 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_1862 : goodr 1862 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_1866 : goodr 1866 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_1867 : goodr 1867 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_1869 : goodr 1869 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1871 : goodr 1871 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_1875 : goodr 1875 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_1876 : goodr 1876 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_1884 : goodr 1884 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_1893 : goodr 1893 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_1894 : goodr 1894 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_1897 : goodr 1897 := prer (by decide) g_7889
set_option maxRecDepth 100000 in
lemma g_1900 : goodr 1900 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_1902 : goodr 1902 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_1903 : goodr 1903 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_1906 : goodr 1906 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_1919 : goodr 1919 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1923 : goodr 1923 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_1927 : goodr 1927 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_1934 : goodr 1934 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_1943 : goodr 1943 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_1950 : goodr 1950 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_1952 : goodr 1952 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_1956 : goodr 1956 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_1957 : goodr 1957 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_1959 : goodr 1959 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1961 : goodr 1961 := prer (by decide) g_2356
set_option maxRecDepth 100000 in
lemma g_1965 : goodr 1965 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_1966 : goodr 1966 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_1974 : goodr 1974 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_1983 : goodr 1983 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_1984 : goodr 1984 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_1987 : goodr 1987 := prer (by decide) g_7889
set_option maxRecDepth 100000 in
lemma g_1990 : goodr 1990 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_1993 : goodr 1993 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_1996 : goodr 1996 := prer (by decide) g_7889
set_option maxRecDepth 100000 in
lemma g_1999 : goodr 1999 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_2004 : goodr 2004 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_2007 : goodr 2007 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_2009 : goodr 2009 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_2013 : goodr 2013 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_2017 : goodr 2017 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_2020 : goodr 2020 := prer (by decide) g_2222
set_option maxRecDepth 100000 in
lemma g_2024 : goodr 2024 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_2033 : goodr 2033 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_2037 : goodr 2037 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2046 : goodr 2046 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2047 : goodr 2047 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2051 : goodr 2051 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_2055 : goodr 2055 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2056 : goodr 2056 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2060 : goodr 2060 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_2064 : goodr 2064 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_2073 : goodr 2073 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2077 : goodr 2077 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2082 : goodr 2082 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2083 : goodr 2083 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2091 : goodr 2091 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2092 : goodr 2092 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2095 : goodr 2095 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2103 : goodr 2103 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_2107 : goodr 2107 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_2110 : goodr 2110 := prer (by decide) g_2222
set_option maxRecDepth 100000 in
lemma g_2114 : goodr 2114 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_2123 : goodr 2123 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_2127 : goodr 2127 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2136 : goodr 2136 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2137 : goodr 2137 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2141 : goodr 2141 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_2145 : goodr 2145 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2146 : goodr 2146 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2150 : goodr 2150 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_2154 : goodr 2154 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_2163 : goodr 2163 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2167 : goodr 2167 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2172 : goodr 2172 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2173 : goodr 2173 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2181 : goodr 2181 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2182 : goodr 2182 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2185 : goodr 2185 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2198 : goodr 2198 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_2200 : goodr 2200 := prer (by decide) g_2222
set_option maxRecDepth 100000 in
lemma g_2204 : goodr 2204 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_2213 : goodr 2213 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_2217 : goodr 2217 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2226 : goodr 2226 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2227 : goodr 2227 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2231 : goodr 2231 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_2235 : goodr 2235 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2236 : goodr 2236 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2244 : goodr 2244 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_2240 : goodr 2240 := prer (by decide) g_2266
set_option maxRecDepth 100000 in
lemma g_2253 : goodr 2253 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2257 : goodr 2257 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2262 : goodr 2262 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2263 : goodr 2263 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2271 : goodr 2271 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2272 : goodr 2272 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2275 : goodr 2275 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2288 : goodr 2288 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_2292 : goodr 2292 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_2296 : goodr 2296 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_2303 : goodr 2303 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_2307 : goodr 2307 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2310 : goodr 2310 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_2316 : goodr 2316 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2317 : goodr 2317 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2321 : goodr 2321 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_2325 : goodr 2325 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2326 : goodr 2326 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2334 : goodr 2334 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_2343 : goodr 2343 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2347 : goodr 2347 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2350 : goodr 2350 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_2352 : goodr 2352 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2353 : goodr 2353 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2361 : goodr 2361 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2362 : goodr 2362 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2365 : goodr 2365 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2378 : goodr 2378 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_2382 : goodr 2382 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_2386 : goodr 2386 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_2391 : goodr 2391 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_2395 : goodr 2395 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_2400 : goodr 2400 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_2406 : goodr 2406 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2407 : goodr 2407 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2411 : goodr 2411 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_2415 : goodr 2415 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2416 : goodr 2416 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2424 : goodr 2424 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_2433 : goodr 2433 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2437 : goodr 2437 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2440 : goodr 2440 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_2442 : goodr 2442 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2443 : goodr 2443 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2451 : goodr 2451 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2452 : goodr 2452 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2455 : goodr 2455 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2468 : goodr 2468 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_2472 : goodr 2472 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_2476 : goodr 2476 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_2481 : goodr 2481 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_2485 : goodr 2485 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_2490 : goodr 2490 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_2492 : goodr 2492 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_2501 : goodr 2501 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_2505 : goodr 2505 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2506 : goodr 2506 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2514 : goodr 2514 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_2523 : goodr 2523 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2527 : goodr 2527 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2530 : goodr 2530 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_2532 : goodr 2532 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2533 : goodr 2533 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2541 : goodr 2541 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2542 : goodr 2542 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2545 : goodr 2545 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2558 : goodr 2558 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_2562 : goodr 2562 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_2566 : goodr 2566 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_2571 : goodr 2571 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_2575 : goodr 2575 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_2580 : goodr 2580 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_2582 : goodr 2582 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_2591 : goodr 2591 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_2595 : goodr 2595 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_2596 : goodr 2596 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_2598 : goodr 2598 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_2604 : goodr 2604 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_18999 : goodr 18999 := prer (by decide) g_11889
set_option maxRecDepth 100000 in
lemma g_2613 : goodr 2613 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2617 : goodr 2617 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2620 : goodr 2620 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_2622 : goodr 2622 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2623 : goodr 2623 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2631 : goodr 2631 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2632 : goodr 2632 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2635 : goodr 2635 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2648 : goodr 2648 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_2652 : goodr 2652 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_2656 : goodr 2656 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_2661 : goodr 2661 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_2665 : goodr 2665 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_2670 : goodr 2670 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_2672 : goodr 2672 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_2681 : goodr 2681 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_2685 : goodr 2685 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_2686 : goodr 2686 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_2688 : goodr 2688 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_2694 : goodr 2694 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_2695 : goodr 2695 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_2703 : goodr 2703 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_2707 : goodr 2707 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2710 : goodr 2710 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_2712 : goodr 2712 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2713 : goodr 2713 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2721 : goodr 2721 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2722 : goodr 2722 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2725 : goodr 2725 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2738 : goodr 2738 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_2742 : goodr 2742 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_2746 : goodr 2746 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_2751 : goodr 2751 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_2755 : goodr 2755 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_2760 : goodr 2760 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_2762 : goodr 2762 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_2771 : goodr 2771 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_2775 : goodr 2775 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_2776 : goodr 2776 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_2778 : goodr 2778 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_2784 : goodr 2784 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_2785 : goodr 2785 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_2793 : goodr 2793 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_2800 : goodr 2800 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_2802 : goodr 2802 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_2803 : goodr 2803 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_2811 : goodr 2811 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2812 : goodr 2812 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2815 : goodr 2815 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2828 : goodr 2828 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_2832 : goodr 2832 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_2836 : goodr 2836 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_2841 : goodr 2841 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_2845 : goodr 2845 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_2850 : goodr 2850 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_2852 : goodr 2852 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_2861 : goodr 2861 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_2865 : goodr 2865 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_2866 : goodr 2866 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_2868 : goodr 2868 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_2874 : goodr 2874 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_2875 : goodr 2875 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_2883 : goodr 2883 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_2890 : goodr 2890 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_2892 : goodr 2892 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_2893 : goodr 2893 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_2896 : goodr 2896 := prer (by decide) g_7889
set_option maxRecDepth 100000 in
lemma g_2901 : goodr 2901 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_2902 : goodr 2902 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_2905 : goodr 2905 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_2918 : goodr 2918 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_2922 : goodr 2922 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_2926 : goodr 2926 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_2931 : goodr 2931 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_2935 : goodr 2935 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_2940 : goodr 2940 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_2942 : goodr 2942 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_2951 : goodr 2951 := prer (by decide) g_3445
set_option maxRecDepth 100000 in
lemma g_2955 : goodr 2955 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_2956 : goodr 2956 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_2958 : goodr 2958 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_2964 : goodr 2964 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_2965 : goodr 2965 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_2973 : goodr 2973 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_2980 : goodr 2980 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_2982 : goodr 2982 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_2983 : goodr 2983 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_2986 : goodr 2986 := prer (by decide) g_7889
set_option maxRecDepth 100000 in
lemma g_2992 : goodr 2992 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_2995 : goodr 2995 := prer (by decide) g_7889
set_option maxRecDepth 100000 in
lemma g_2998 : goodr 2998 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_3003 : goodr 3003 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_3006 : goodr 3006 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_3008 : goodr 3008 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_3012 : goodr 3012 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_3016 : goodr 3016 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_3021 : goodr 3021 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_3025 : goodr 3025 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_3032 : goodr 3032 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_3036 : goodr 3036 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3045 : goodr 3045 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3046 : goodr 3046 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3050 : goodr 3050 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_3054 : goodr 3054 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_3055 : goodr 3055 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3063 : goodr 3063 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_3072 : goodr 3072 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_3076 : goodr 3076 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3081 : goodr 3081 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3082 : goodr 3082 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3090 : goodr 3090 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3091 : goodr 3091 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3094 : goodr 3094 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3102 : goodr 3102 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_3106 : goodr 3106 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_3111 : goodr 3111 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_3115 : goodr 3115 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_3122 : goodr 3122 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_3126 : goodr 3126 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3135 : goodr 3135 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3136 : goodr 3136 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3140 : goodr 3140 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_3144 : goodr 3144 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_3145 : goodr 3145 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3153 : goodr 3153 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_3162 : goodr 3162 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_3166 : goodr 3166 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3171 : goodr 3171 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3172 : goodr 3172 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3180 : goodr 3180 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3181 : goodr 3181 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3184 : goodr 3184 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3197 : goodr 3197 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_3201 : goodr 3201 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_3205 : goodr 3205 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_3212 : goodr 3212 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_3216 : goodr 3216 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3225 : goodr 3225 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3226 : goodr 3226 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3230 : goodr 3230 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_3234 : goodr 3234 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_3235 : goodr 3235 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3243 : goodr 3243 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_3252 : goodr 3252 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_3256 : goodr 3256 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3261 : goodr 3261 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3262 : goodr 3262 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3270 : goodr 3270 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3271 : goodr 3271 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3274 : goodr 3274 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3287 : goodr 3287 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_3291 : goodr 3291 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_3295 : goodr 3295 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_3302 : goodr 3302 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_3306 : goodr 3306 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3315 : goodr 3315 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3316 : goodr 3316 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3320 : goodr 3320 := prer (by decide) g_3355
set_option maxRecDepth 100000 in
lemma g_3333 : goodr 3333 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_3325 : goodr 3325 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3342 : goodr 3342 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_3346 : goodr 3346 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3351 : goodr 3351 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3352 : goodr 3352 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3360 : goodr 3360 := prer (by decide) g_3399
set_option maxRecDepth 100000 in
lemma g_3361 : goodr 3361 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3364 : goodr 3364 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3377 : goodr 3377 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_3381 : goodr 3381 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_3385 : goodr 3385 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_3390 : goodr 3390 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_3394 : goodr 3394 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_3405 : goodr 3405 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3406 : goodr 3406 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3414 : goodr 3414 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_3415 : goodr 3415 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3423 : goodr 3423 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_3430 : goodr 3430 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_3432 : goodr 3432 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_3436 : goodr 3436 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3441 : goodr 3441 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3442 : goodr 3442 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3451 : goodr 3451 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3454 : goodr 3454 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3467 : goodr 3467 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_3471 : goodr 3471 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_3475 : goodr 3475 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_3480 : goodr 3480 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_3484 : goodr 3484 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_3493 : goodr 3493 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_3504 : goodr 3504 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_3505 : goodr 3505 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3513 : goodr 3513 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_3520 : goodr 3520 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_3522 : goodr 3522 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_3526 : goodr 3526 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3531 : goodr 3531 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3532 : goodr 3532 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3541 : goodr 3541 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3544 : goodr 3544 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3557 : goodr 3557 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_3561 : goodr 3561 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_3565 : goodr 3565 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_3570 : goodr 3570 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_3574 : goodr 3574 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_3583 : goodr 3583 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_3594 : goodr 3594 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_3595 : goodr 3595 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_3597 : goodr 3597 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_3603 : goodr 3603 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_3610 : goodr 3610 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_3612 : goodr 3612 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_3616 : goodr 3616 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3621 : goodr 3621 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3622 : goodr 3622 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3631 : goodr 3631 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3634 : goodr 3634 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3647 : goodr 3647 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_3651 : goodr 3651 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_3655 : goodr 3655 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_3660 : goodr 3660 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_3664 : goodr 3664 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_3673 : goodr 3673 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_3684 : goodr 3684 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_3685 : goodr 3685 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_3687 : goodr 3687 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_3693 : goodr 3693 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_3694 : goodr 3694 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_3700 : goodr 3700 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_3702 : goodr 3702 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_3706 : goodr 3706 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3711 : goodr 3711 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3712 : goodr 3712 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3721 : goodr 3721 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3724 : goodr 3724 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3737 : goodr 3737 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_3741 : goodr 3741 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_3745 : goodr 3745 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_3750 : goodr 3750 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_3754 : goodr 3754 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_3763 : goodr 3763 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_3774 : goodr 3774 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_3775 : goodr 3775 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_3777 : goodr 3777 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_3783 : goodr 3783 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_3784 : goodr 3784 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_3790 : goodr 3790 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_3792 : goodr 3792 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_3801 : goodr 3801 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_3802 : goodr 3802 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_3811 : goodr 3811 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3814 : goodr 3814 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3827 : goodr 3827 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_3831 : goodr 3831 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_3835 : goodr 3835 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_3840 : goodr 3840 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_3844 : goodr 3844 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_3853 : goodr 3853 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_3864 : goodr 3864 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_3865 : goodr 3865 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_3867 : goodr 3867 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_3873 : goodr 3873 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_3874 : goodr 3874 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_3880 : goodr 3880 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_3882 : goodr 3882 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_3891 : goodr 3891 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_3892 : goodr 3892 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_3895 : goodr 3895 := prer (by decide) g_7889
set_option maxRecDepth 100000 in
lemma g_3901 : goodr 3901 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_3904 : goodr 3904 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_3917 : goodr 3917 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_3921 : goodr 3921 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_3925 : goodr 3925 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_3934 : goodr 3934 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_3943 : goodr 3943 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_3954 : goodr 3954 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_3955 : goodr 3955 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_3957 : goodr 3957 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_3963 : goodr 3963 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_3964 : goodr 3964 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_3970 : goodr 3970 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_3972 : goodr 3972 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_3981 : goodr 3981 := prer (by decide) g_4578
set_option maxRecDepth 100000 in
lemma g_3982 : goodr 3982 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_3985 : goodr 3985 := prer (by decide) g_7889
set_option maxRecDepth 100000 in
lemma g_3991 : goodr 3991 := prer (by decide) g_4589
set_option maxRecDepth 100000 in
lemma g_3994 : goodr 3994 := prer (by decide) g_7889
set_option maxRecDepth 100000 in
lemma g_3997 : goodr 3997 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_3999 : goodr 3999 := prer (by decide) g_12399
set_option maxRecDepth 100000 in
lemma g_4002 : goodr 4002 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_4005 : goodr 4005 := prer (by decide) g_99
set_option maxRecDepth 100000 in
lemma g_4007 : goodr 4007 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_4011 : goodr 4011 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_4015 : goodr 4015 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_4020 : goodr 4020 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_4024 : goodr 4024 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_4033 : goodr 4033 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_4044 : goodr 4044 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4045 : goodr 4045 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4053 : goodr 4053 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4054 : goodr 4054 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4062 : goodr 4062 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_4071 : goodr 4071 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4075 : goodr 4075 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4080 : goodr 4080 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4081 : goodr 4081 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4089 : goodr 4089 := prer (by decide) g_13389
set_option maxRecDepth 100000 in
lemma g_4090 : goodr 4090 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4093 : goodr 4093 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4101 : goodr 4101 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_4105 : goodr 4105 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_4110 : goodr 4110 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_4114 : goodr 4114 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_4123 : goodr 4123 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_4134 : goodr 4134 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4135 : goodr 4135 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4143 : goodr 4143 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4144 : goodr 4144 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4152 : goodr 4152 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_4161 : goodr 4161 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4165 : goodr 4165 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4170 : goodr 4170 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4171 : goodr 4171 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4179 : goodr 4179 := prer (by decide) g_13389
set_option maxRecDepth 100000 in
lemma g_4180 : goodr 4180 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4183 : goodr 4183 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4196 : goodr 4196 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_4200 : goodr 4200 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_4204 : goodr 4204 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_4213 : goodr 4213 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_4224 : goodr 4224 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4225 : goodr 4225 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4233 : goodr 4233 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4234 : goodr 4234 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4242 : goodr 4242 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_4251 : goodr 4251 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4255 : goodr 4255 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4260 : goodr 4260 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4261 : goodr 4261 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4269 : goodr 4269 := prer (by decide) g_13389
set_option maxRecDepth 100000 in
lemma g_4270 : goodr 4270 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4273 : goodr 4273 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4286 : goodr 4286 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_4290 : goodr 4290 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_4294 : goodr 4294 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_4303 : goodr 4303 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_4314 : goodr 4314 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4315 : goodr 4315 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4323 : goodr 4323 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4324 : goodr 4324 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4332 : goodr 4332 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_4341 : goodr 4341 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4345 : goodr 4345 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4350 : goodr 4350 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4351 : goodr 4351 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4359 : goodr 4359 := prer (by decide) g_13389
set_option maxRecDepth 100000 in
lemma g_4360 : goodr 4360 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4363 : goodr 4363 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4376 : goodr 4376 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_4380 : goodr 4380 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_4384 : goodr 4384 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_4393 : goodr 4393 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_4404 : goodr 4404 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4405 : goodr 4405 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4413 : goodr 4413 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4414 : goodr 4414 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4422 : goodr 4422 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_4431 : goodr 4431 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4440 : goodr 4440 := prer (by decide) g_4488
set_option maxRecDepth 100000 in
lemma g_4441 : goodr 4441 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4449 : goodr 4449 := prer (by decide) g_13389
set_option maxRecDepth 100000 in
lemma g_4450 : goodr 4450 := prer (by decide) g_4499
set_option maxRecDepth 100000 in
lemma g_4453 : goodr 4453 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4466 : goodr 4466 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_4470 : goodr 4470 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_4474 : goodr 4474 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_4483 : goodr 4483 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_4150 : goodr 4150 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_4492 : goodr 4492 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_4503 : goodr 4503 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4504 : goodr 4504 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4510 : goodr 4510 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_4512 : goodr 4512 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_4521 : goodr 4521 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4525 : goodr 4525 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4531 : goodr 4531 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4539 : goodr 4539 := prer (by decide) g_13389
set_option maxRecDepth 100000 in
lemma g_4543 : goodr 4543 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4556 : goodr 4556 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_4560 : goodr 4560 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_4564 : goodr 4564 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_4573 : goodr 4573 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_4582 : goodr 4582 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_4591 : goodr 4591 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_4596 : goodr 4596 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_4600 : goodr 4600 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_4602 : goodr 4602 := prer (by decide) g_6666
set_option maxRecDepth 100000 in
lemma g_4611 : goodr 4611 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4615 : goodr 4615 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4621 : goodr 4621 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4629 : goodr 4629 := prer (by decide) g_13389
set_option maxRecDepth 100000 in
lemma g_4633 : goodr 4633 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4646 : goodr 4646 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_4650 : goodr 4650 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_4654 : goodr 4654 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_4663 : goodr 4663 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_4672 : goodr 4672 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_4681 : goodr 4681 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_4686 : goodr 4686 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_4690 : goodr 4690 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_4692 : goodr 4692 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_4693 : goodr 4693 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_4701 : goodr 4701 := prer (by decide) g_5577
set_option maxRecDepth 100000 in
lemma g_4705 : goodr 4705 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4711 : goodr 4711 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4719 : goodr 4719 := prer (by decide) g_13389
set_option maxRecDepth 100000 in
lemma g_4723 : goodr 4723 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4736 : goodr 4736 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_4740 : goodr 4740 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_4744 : goodr 4744 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_4753 : goodr 4753 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_4762 : goodr 4762 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_4771 : goodr 4771 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_4776 : goodr 4776 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_4780 : goodr 4780 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_4782 : goodr 4782 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_4783 : goodr 4783 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_4791 : goodr 4791 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_4801 : goodr 4801 := prer (by decide) g_5588
set_option maxRecDepth 100000 in
lemma g_4809 : goodr 4809 := prer (by decide) g_13389
set_option maxRecDepth 100000 in
lemma g_4813 : goodr 4813 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4826 : goodr 4826 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_4830 : goodr 4830 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_4834 : goodr 4834 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_4843 : goodr 4843 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_4852 : goodr 4852 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_4861 : goodr 4861 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_4866 : goodr 4866 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_4870 : goodr 4870 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_4872 : goodr 4872 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_4873 : goodr 4873 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_4881 : goodr 4881 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_4891 : goodr 4891 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_4894 : goodr 4894 := prer (by decide) g_7889
set_option maxRecDepth 100000 in
lemma g_4903 : goodr 4903 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4916 : goodr 4916 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_4920 : goodr 4920 := prer (by decide) g_1245
set_option maxRecDepth 100000 in
lemma g_4924 : goodr 4924 := prer (by decide) g_1289
set_option maxRecDepth 100000 in
lemma g_4933 : goodr 4933 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_4942 : goodr 4942 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_4951 : goodr 4951 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_4956 : goodr 4956 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_4960 : goodr 4960 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_4962 : goodr 4962 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_4963 : goodr 4963 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_4971 : goodr 4971 := prer (by decide) g_5667
set_option maxRecDepth 100000 in
lemma g_4981 : goodr 4981 := prer (by decide) g_5678
set_option maxRecDepth 100000 in
lemma g_4984 : goodr 4984 := prer (by decide) g_7889
set_option maxRecDepth 100000 in
lemma g_4993 : goodr 4993 := prer (by decide) g_7889
set_option maxRecDepth 100000 in
lemma g_4996 : goodr 4996 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_4998 : goodr 4998 := prer (by decide) g_12399
set_option maxRecDepth 100000 in
lemma g_5555 : goodr 5555 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_22233 : goodr 22233 := prer (by decide) g_45555
set_option maxRecDepth 100000 in
lemma g_4435 : goodr 4435 := prer (by decide) g_7799
set_option maxRecDepth 100000 in
lemma g_4448888 : goodr 4448888 := prer (by decide) g_12333337
set_option maxRecDepth 100000 in
lemma g_25566 : goodr 25566 := prer (by decide) g_11289
set_option maxRecDepth 100000 in
lemma g_1188999 : goodr 1188999 := prer (by decide) g_1111788
set_option maxRecDepth 100000 in
lemma g_9999 : goodr 9999 := prer (by decide) g_18999
set_option maxRecDepth 100000 in
lemma g_11112 : goodr 11112 := prer (by decide) g_22233
set_option maxRecDepth 100000 in
lemma g_11145 : goodr 11145 := prer (by decide) g_25566
set_option maxRecDepth 100000 in
lemma g_11244 : goodr 11244 := prer (by decide) g_45555
set_option maxRecDepth 100000 in
lemma g_11266 : goodr 11266 := prer (by decide) g_47777
set_option maxRecDepth 100000 in
lemma g_11299 : goodr 11299 := prer (by decide) g_1115
set_option maxRecDepth 100000 in
lemma g_55667777 : goodr 55667777 := prer (by decide) g_123334444
set_option maxRecDepth 100000 in
lemma g_11333 : goodr 11333 := prer (by decide) g_44446
set_option maxRecDepth 100000 in
lemma g_12234 : goodr 12234 := prer (by decide) g_45555
set_option maxRecDepth 100000 in
lemma g_12256 : goodr 12256 := prer (by decide) g_47777
set_option maxRecDepth 100000 in
lemma g_12289 : goodr 12289 := prer (by decide) g_1115
set_option maxRecDepth 100000 in
lemma g_13333444 : goodr 13333444 := prer (by decide) g_55667777
set_option maxRecDepth 100000 in
lemma g_46666 : goodr 46666 := prer (by decide) g_11333
set_option maxRecDepth 100000 in
lemma g_6666677 : goodr 6666677 := prer (by decide) g_13333444
set_option maxRecDepth 100000 in
lemma g_15679 : goodr 15679 := prer (by decide) g_11333
set_option maxRecDepth 100000 in
lemma g_1899999 : goodr 1899999 := prer (by decide) g_1188999
set_option maxRecDepth 100000 in
lemma g_33 : goodr 33 := prer (by decide) g_66
set_option maxRecDepth 100000 in
lemma g_3930 : goodr 3930 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_999999 : goodr 999999 := prer (by decide) g_1899999
set_option maxRecDepth 100000 in
lemma g_115566 : goodr 115566 := prer (by decide) g_17778
set_option maxRecDepth 100000 in
lemma g_1002 : goodr 1002 := prer (by decide) g_33
set_option maxRecDepth 100000 in
lemma g_1010 : goodr 1010 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1014 : goodr 1014 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1018 : goodr 1018 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_1023 : goodr 1023 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_1027 : goodr 1027 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_1032 : goodr 1032 := prer (by decide) g_3333
set_option maxRecDepth 100000 in
lemma g_1036 : goodr 1036 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_1041 : goodr 1041 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_1045 : goodr 1045 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_1050 : goodr 1050 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1054 : goodr 1054 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_1063 : goodr 1063 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_1072 : goodr 1072 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_1081 : goodr 1081 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_1090 : goodr 1090 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_1098 : goodr 1098 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_1100 : goodr 1100 := prer (by decide) g_1111
set_option maxRecDepth 100000 in
lemma g_1104 : goodr 1104 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1108 : goodr 1108 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_1113 : goodr 1113 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_1117 : goodr 1117 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_1122 : goodr 1122 := prer (by decide) g_3333
set_option maxRecDepth 100000 in
lemma g_1126 : goodr 1126 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_1131 : goodr 1131 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_1135 : goodr 1135 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_1140 : goodr 1140 := prer (by decide) g_1155
set_option maxRecDepth 100000 in
lemma g_1144 : goodr 1144 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_1153 : goodr 1153 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_1162 : goodr 1162 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_1171 : goodr 1171 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_1180 : goodr 1180 := prer (by decide) g_1199
set_option maxRecDepth 100000 in
lemma g_1188 : goodr 1188 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_1200 : goodr 1200 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1203 : goodr 1203 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_1207 : goodr 1207 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_1212 : goodr 1212 := prer (by decide) g_3333
set_option maxRecDepth 100000 in
lemma g_1216 : goodr 1216 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_1220 : goodr 1220 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_1221 : goodr 1221 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_1225 : goodr 1225 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_1234 : goodr 1234 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_1243 : goodr 1243 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_1252 : goodr 1252 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_1260 : goodr 1260 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_1261 : goodr 1261 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_1278 : goodr 1278 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_1290 : goodr 1290 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1292 : goodr 1292 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1296 : goodr 1296 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_1299 : goodr 1299 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1302 : goodr 1302 := prer (by decide) g_3333
set_option maxRecDepth 100000 in
lemma g_1306 : goodr 1306 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_1310 : goodr 1310 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_1311 : goodr 1311 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_1315 : goodr 1315 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_1324 : goodr 1324 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_1333 : goodr 1333 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_1342 : goodr 1342 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_1350 : goodr 1350 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_1351 : goodr 1351 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_1368 : goodr 1368 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_1380 : goodr 1380 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1382 : goodr 1382 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1386 : goodr 1386 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_1389 : goodr 1389 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1392 : goodr 1392 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_1396 : goodr 1396 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_1400 : goodr 1400 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_1401 : goodr 1401 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_1405 : goodr 1405 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_1414 : goodr 1414 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_1423 : goodr 1423 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_1432 : goodr 1432 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_1440 : goodr 1440 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_1441 : goodr 1441 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_1458 : goodr 1458 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_1470 : goodr 1470 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1472 : goodr 1472 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1476 : goodr 1476 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_1479 : goodr 1479 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1482 : goodr 1482 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_1486 : goodr 1486 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_1490 : goodr 1490 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1491 : goodr 1491 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_1495 : goodr 1495 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_1499 : goodr 1499 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_17888 : goodr 17888 := prer (by decide) g_15679
set_option maxRecDepth 100000 in
lemma g_1504 : goodr 1504 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_1513 : goodr 1513 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_1522 : goodr 1522 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_1530 : goodr 1530 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_1531 : goodr 1531 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_1548 : goodr 1548 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_1560 : goodr 1560 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1562 : goodr 1562 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1566 : goodr 1566 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_1569 : goodr 1569 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1572 : goodr 1572 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_1576 : goodr 1576 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_1580 : goodr 1580 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1581 : goodr 1581 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_1585 : goodr 1585 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_1589 : goodr 1589 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_1594 : goodr 1594 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_1603 : goodr 1603 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_1612 : goodr 1612 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_1620 : goodr 1620 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_1621 : goodr 1621 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_1638 : goodr 1638 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_1650 : goodr 1650 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1652 : goodr 1652 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1656 : goodr 1656 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_1659 : goodr 1659 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1662 : goodr 1662 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_1666 : goodr 1666 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_1670 : goodr 1670 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1671 : goodr 1671 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_1675 : goodr 1675 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_1679 : goodr 1679 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_1684 : goodr 1684 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_1693 : goodr 1693 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_1698 : goodr 1698 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_1702 : goodr 1702 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_1710 : goodr 1710 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_1711 : goodr 1711 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_1728 : goodr 1728 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_1740 : goodr 1740 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1742 : goodr 1742 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1746 : goodr 1746 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_1749 : goodr 1749 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1752 : goodr 1752 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_1756 : goodr 1756 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_1760 : goodr 1760 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1761 : goodr 1761 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_1765 : goodr 1765 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_1769 : goodr 1769 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_1774 : goodr 1774 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_1783 : goodr 1783 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_1788 : goodr 1788 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_1792 : goodr 1792 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_1798 : goodr 1798 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_1800 : goodr 1800 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_1801 : goodr 1801 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_1818 : goodr 1818 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_1830 : goodr 1830 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1832 : goodr 1832 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1836 : goodr 1836 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_1839 : goodr 1839 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1842 : goodr 1842 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_1846 : goodr 1846 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_1850 : goodr 1850 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1851 : goodr 1851 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_1855 : goodr 1855 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_1859 : goodr 1859 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_1864 : goodr 1864 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_1873 : goodr 1873 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_1878 : goodr 1878 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_1882 : goodr 1882 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_1888 : goodr 1888 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_1890 : goodr 1890 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_1891 : goodr 1891 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_1899 : goodr 1899 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_1908 : goodr 1908 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_1920 : goodr 1920 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1922 : goodr 1922 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1926 : goodr 1926 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_1929 : goodr 1929 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1932 : goodr 1932 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_1936 : goodr 1936 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_1940 : goodr 1940 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_1941 : goodr 1941 := prer (by decide) g_2334
set_option maxRecDepth 100000 in
lemma g_1945 : goodr 1945 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_1949 : goodr 1949 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_1954 : goodr 1954 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_1963 : goodr 1963 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_1968 : goodr 1968 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_1972 : goodr 1972 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_1978 : goodr 1978 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_1980 : goodr 1980 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_1981 : goodr 1981 := prer (by decide) g_2378
set_option maxRecDepth 100000 in
lemma g_1989 : goodr 1989 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_1998 : goodr 1998 := prer (by decide) g_1899
set_option maxRecDepth 100000 in
lemma g_2001 : goodr 2001 := prer (by decide) g_33
set_option maxRecDepth 100000 in
lemma g_2010 : goodr 2010 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_2012 : goodr 2012 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_2016 : goodr 2016 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_2019 : goodr 2019 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_2022 : goodr 2022 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_2026 : goodr 2026 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_2031 : goodr 2031 := prer (by decide) g_3333
set_option maxRecDepth 100000 in
lemma g_2035 : goodr 2035 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_2040 : goodr 2040 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_2044 : goodr 2044 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_2049 : goodr 2049 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_2053 : goodr 2053 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_2062 : goodr 2062 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_2071 : goodr 2071 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_2080 : goodr 2080 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_2097 : goodr 2097 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_2100 : goodr 2100 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_2102 : goodr 2102 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_2106 : goodr 2106 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_2109 : goodr 2109 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_2112 : goodr 2112 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_2116 : goodr 2116 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_2121 : goodr 2121 := prer (by decide) g_3333
set_option maxRecDepth 100000 in
lemma g_2125 : goodr 2125 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_2130 : goodr 2130 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_2134 : goodr 2134 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_2139 : goodr 2139 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_2143 : goodr 2143 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_2152 : goodr 2152 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_2161 : goodr 2161 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_2170 : goodr 2170 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_2187 : goodr 2187 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_2199 : goodr 2199 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_2202 : goodr 2202 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_2206 : goodr 2206 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_2211 : goodr 2211 := prer (by decide) g_3333
set_option maxRecDepth 100000 in
lemma g_2215 : goodr 2215 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_2220 : goodr 2220 := prer (by decide) g_2244
set_option maxRecDepth 100000 in
lemma g_2224 : goodr 2224 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_2233 : goodr 2233 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_2229 : goodr 2229 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_2242 : goodr 2242 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_2251 : goodr 2251 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_2260 : goodr 2260 := prer (by decide) g_2288
set_option maxRecDepth 100000 in
lemma g_2277 : goodr 2277 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_2289 : goodr 2289 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_2291 : goodr 2291 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_2295 : goodr 2295 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_2298 : goodr 2298 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_2300 : goodr 2300 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2301 : goodr 2301 := prer (by decide) g_3333
set_option maxRecDepth 100000 in
lemma g_2305 : goodr 2305 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_2314 : goodr 2314 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_2319 : goodr 2319 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_2323 : goodr 2323 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_2332 : goodr 2332 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_2340 : goodr 2340 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_2341 : goodr 2341 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_2367 : goodr 2367 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_2379 : goodr 2379 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_2381 : goodr 2381 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_2385 : goodr 2385 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_2388 : goodr 2388 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_2390 : goodr 2390 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2394 : goodr 2394 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_2404 : goodr 2404 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_2409 : goodr 2409 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_2413 : goodr 2413 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_2422 : goodr 2422 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_2430 : goodr 2430 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_2431 : goodr 2431 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_2457 : goodr 2457 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_2469 : goodr 2469 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_2471 : goodr 2471 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_2475 : goodr 2475 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_2478 : goodr 2478 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_2480 : goodr 2480 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2484 : goodr 2484 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_2494 : goodr 2494 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_2498 : goodr 2498 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_2499 : goodr 2499 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_2503 : goodr 2503 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_2512 : goodr 2512 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_2520 : goodr 2520 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_2521 : goodr 2521 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_2547 : goodr 2547 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_2559 : goodr 2559 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_2561 : goodr 2561 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_2565 : goodr 2565 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_2568 : goodr 2568 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_2570 : goodr 2570 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2574 : goodr 2574 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_2584 : goodr 2584 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_2588 : goodr 2588 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_2589 : goodr 2589 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_2593 : goodr 2593 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_2602 : goodr 2602 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_2610 : goodr 2610 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_2611 : goodr 2611 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_2637 : goodr 2637 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_2649 : goodr 2649 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_2651 : goodr 2651 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_2655 : goodr 2655 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_2658 : goodr 2658 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_2660 : goodr 2660 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2664 : goodr 2664 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_2674 : goodr 2674 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_2678 : goodr 2678 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_2679 : goodr 2679 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_2683 : goodr 2683 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_2692 : goodr 2692 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_2697 : goodr 2697 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_2699 : goodr 2699 := prer (by decide) g_11266
set_option maxRecDepth 100000 in
lemma g_2700 : goodr 2700 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_2701 : goodr 2701 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_2727 : goodr 2727 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_2739 : goodr 2739 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_2741 : goodr 2741 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_2745 : goodr 2745 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_2748 : goodr 2748 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_2750 : goodr 2750 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2754 : goodr 2754 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_2764 : goodr 2764 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_2768 : goodr 2768 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_2769 : goodr 2769 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_2773 : goodr 2773 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_2782 : goodr 2782 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_2787 : goodr 2787 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_2789 : goodr 2789 := prer (by decide) g_11266
set_option maxRecDepth 100000 in
lemma g_2790 : goodr 2790 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_2791 : goodr 2791 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_2797 : goodr 2797 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_2817 : goodr 2817 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_2829 : goodr 2829 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_2831 : goodr 2831 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_2835 : goodr 2835 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_2838 : goodr 2838 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_2840 : goodr 2840 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2844 : goodr 2844 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_2854 : goodr 2854 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_2858 : goodr 2858 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_2859 : goodr 2859 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_2863 : goodr 2863 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_2872 : goodr 2872 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_2877 : goodr 2877 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_2879 : goodr 2879 := prer (by decide) g_11266
set_option maxRecDepth 100000 in
lemma g_2880 : goodr 2880 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_2881 : goodr 2881 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_2887 : goodr 2887 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_2898 : goodr 2898 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_2907 : goodr 2907 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_2919 : goodr 2919 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_2921 : goodr 2921 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_2925 : goodr 2925 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_2928 : goodr 2928 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_2930 : goodr 2930 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2934 : goodr 2934 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_2944 : goodr 2944 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_2948 : goodr 2948 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_2949 : goodr 2949 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_2953 : goodr 2953 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_2962 : goodr 2962 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_2967 : goodr 2967 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_2969 : goodr 2969 := prer (by decide) g_11266
set_option maxRecDepth 100000 in
lemma g_2970 : goodr 2970 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_2971 : goodr 2971 := prer (by decide) g_3467
set_option maxRecDepth 100000 in
lemma g_2977 : goodr 2977 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_2988 : goodr 2988 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_2997 : goodr 2997 := prer (by decide) g_1899
set_option maxRecDepth 100000 in
lemma g_2999 : goodr 2999 := prer (by decide) g_11299
set_option maxRecDepth 100000 in
lemma g_3000 : goodr 3000 := prer (by decide) g_33
set_option maxRecDepth 100000 in
lemma g_3009 : goodr 3009 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_3011 : goodr 3011 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_3015 : goodr 3015 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_3018 : goodr 3018 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_3020 : goodr 3020 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_3024 : goodr 3024 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_3030 : goodr 3030 := prer (by decide) g_3333
set_option maxRecDepth 100000 in
lemma g_3034 : goodr 3034 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_3039 : goodr 3039 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_3043 : goodr 3043 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_3048 : goodr 3048 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_3052 : goodr 3052 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_3059 : goodr 3059 := prer (by decide) g_12256
set_option maxRecDepth 100000 in
lemma g_3061 : goodr 3061 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_3070 : goodr 3070 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_3089 : goodr 3089 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_3096 : goodr 3096 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_3101 : goodr 3101 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_3105 : goodr 3105 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_3108 : goodr 3108 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_3110 : goodr 3110 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_3114 : goodr 3114 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_3120 : goodr 3120 := prer (by decide) g_3333
set_option maxRecDepth 100000 in
lemma g_3124 : goodr 3124 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_3129 : goodr 3129 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_3133 : goodr 3133 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_3138 : goodr 3138 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_3142 : goodr 3142 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_3149 : goodr 3149 := prer (by decide) g_12256
set_option maxRecDepth 100000 in
lemma g_3151 : goodr 3151 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_3160 : goodr 3160 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_3179 : goodr 3179 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_3186 : goodr 3186 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_3198 : goodr 3198 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_3200 : goodr 3200 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_3204 : goodr 3204 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_3210 : goodr 3210 := prer (by decide) g_3333
set_option maxRecDepth 100000 in
lemma g_3214 : goodr 3214 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_3219 : goodr 3219 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_3223 : goodr 3223 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_3228 : goodr 3228 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_3232 : goodr 3232 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_3239 : goodr 3239 := prer (by decide) g_12256
set_option maxRecDepth 100000 in
lemma g_3241 : goodr 3241 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_3250 : goodr 3250 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_3269 : goodr 3269 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_3276 : goodr 3276 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_3288 : goodr 3288 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_3290 : goodr 3290 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_3294 : goodr 3294 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_3297 : goodr 3297 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_3300 : goodr 3300 := prer (by decide) g_3333
set_option maxRecDepth 100000 in
lemma g_3304 : goodr 3304 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_3309 : goodr 3309 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_3313 : goodr 3313 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_3318 : goodr 3318 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_3322 : goodr 3322 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_3329 : goodr 3329 := prer (by decide) g_12256
set_option maxRecDepth 100000 in
lemma g_3331 : goodr 3331 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_3340 : goodr 3340 := prer (by decide) g_3377
set_option maxRecDepth 100000 in
lemma g_3366 : goodr 3366 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_3359 : goodr 3359 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_3378 : goodr 3378 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_3380 : goodr 3380 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_3384 : goodr 3384 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_3387 : goodr 3387 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_3393 : goodr 3393 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_3403 : goodr 3403 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_3408 : goodr 3408 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_3412 : goodr 3412 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_3419 : goodr 3419 := prer (by decide) g_12256
set_option maxRecDepth 100000 in
lemma g_3420 : goodr 3420 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_3421 : goodr 3421 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_3456 : goodr 3456 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_3449 : goodr 3449 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_3468 : goodr 3468 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_3470 : goodr 3470 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_3474 : goodr 3474 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_3477 : goodr 3477 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_3483 : goodr 3483 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_3492 : goodr 3492 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_3497 : goodr 3497 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_3498 : goodr 3498 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_3502 : goodr 3502 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_3509 : goodr 3509 := prer (by decide) g_12256
set_option maxRecDepth 100000 in
lemma g_3510 : goodr 3510 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_3511 : goodr 3511 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_3539 : goodr 3539 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_3546 : goodr 3546 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_3558 : goodr 3558 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_3560 : goodr 3560 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_3564 : goodr 3564 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_3567 : goodr 3567 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_3573 : goodr 3573 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_3582 : goodr 3582 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_3587 : goodr 3587 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_3588 : goodr 3588 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_3592 : goodr 3592 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_3600 : goodr 3600 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_3601 : goodr 3601 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_3629 : goodr 3629 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_3636 : goodr 3636 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_3648 : goodr 3648 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_3650 : goodr 3650 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_3654 : goodr 3654 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_3657 : goodr 3657 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_3663 : goodr 3663 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_3672 : goodr 3672 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_3677 : goodr 3677 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_3678 : goodr 3678 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_3682 : goodr 3682 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_3690 : goodr 3690 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_3691 : goodr 3691 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_3696 : goodr 3696 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_3698 : goodr 3698 := prer (by decide) g_11266
set_option maxRecDepth 100000 in
lemma g_3719 : goodr 3719 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_3726 : goodr 3726 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_3738 : goodr 3738 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_3740 : goodr 3740 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_3744 : goodr 3744 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_3747 : goodr 3747 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_3753 : goodr 3753 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_3762 : goodr 3762 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_3767 : goodr 3767 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_3768 : goodr 3768 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_3772 : goodr 3772 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_3780 : goodr 3780 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_3781 : goodr 3781 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_3786 : goodr 3786 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_3788 : goodr 3788 := prer (by decide) g_11266
set_option maxRecDepth 100000 in
lemma g_3796 : goodr 3796 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_3809 : goodr 3809 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_3816 : goodr 3816 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_3828 : goodr 3828 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_3830 : goodr 3830 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_3834 : goodr 3834 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_3837 : goodr 3837 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_3843 : goodr 3843 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_3852 : goodr 3852 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_3857 : goodr 3857 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_3858 : goodr 3858 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_3862 : goodr 3862 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_3870 : goodr 3870 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_3871 : goodr 3871 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_3876 : goodr 3876 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_3878 : goodr 3878 := prer (by decide) g_11266
set_option maxRecDepth 100000 in
lemma g_3886 : goodr 3886 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_3897 : goodr 3897 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_3906 : goodr 3906 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_3918 : goodr 3918 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_3920 : goodr 3920 := prer (by decide) g_1234
set_option maxRecDepth 100000 in
lemma g_3924 : goodr 3924 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_3927 : goodr 3927 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_3933 : goodr 3933 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_3942 : goodr 3942 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_3947 : goodr 3947 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_3948 : goodr 3948 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_3952 : goodr 3952 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_3961 : goodr 3961 := prer (by decide) g_4556
set_option maxRecDepth 100000 in
lemma g_3966 : goodr 3966 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_3968 : goodr 3968 := prer (by decide) g_11266
set_option maxRecDepth 100000 in
lemma g_3976 : goodr 3976 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_3987 : goodr 3987 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_3996 : goodr 3996 := prer (by decide) g_1899
set_option maxRecDepth 100000 in
lemma g_3998 : goodr 3998 := prer (by decide) g_11299
set_option maxRecDepth 100000 in
lemma g_4008 : goodr 4008 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_4010 : goodr 4010 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_4014 : goodr 4014 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_4017 : goodr 4017 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_4023 : goodr 4023 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_4032 : goodr 4032 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_4038 : goodr 4038 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_4042 : goodr 4042 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_4047 : goodr 4047 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_4051 : goodr 4051 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_4058 : goodr 4058 := prer (by decide) g_12256
set_option maxRecDepth 100000 in
lemma g_4060 : goodr 4060 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_4088 : goodr 4088 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_4095 : goodr 4095 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_4100 : goodr 4100 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_4104 : goodr 4104 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_4107 : goodr 4107 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_4113 : goodr 4113 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_4122 : goodr 4122 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_4132 : goodr 4132 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_4137 : goodr 4137 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_4141 : goodr 4141 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_4148 : goodr 4148 := prer (by decide) g_12256
set_option maxRecDepth 100000 in
lemma g_4178 : goodr 4178 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_4185 : goodr 4185 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_4197 : goodr 4197 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_4203 : goodr 4203 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_4212 : goodr 4212 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_4218 : goodr 4218 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_4222 : goodr 4222 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_4227 : goodr 4227 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_4231 : goodr 4231 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_4238 : goodr 4238 := prer (by decide) g_12256
set_option maxRecDepth 100000 in
lemma g_4240 : goodr 4240 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_4268 : goodr 4268 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_4275 : goodr 4275 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_4287 : goodr 4287 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_4293 : goodr 4293 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_4296 : goodr 4296 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_4299 : goodr 4299 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_4302 : goodr 4302 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_4308 : goodr 4308 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_4312 : goodr 4312 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_4317 : goodr 4317 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_4321 : goodr 4321 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_4328 : goodr 4328 := prer (by decide) g_12256
set_option maxRecDepth 100000 in
lemma g_4330 : goodr 4330 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_4358 : goodr 4358 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_4365 : goodr 4365 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_4128 : goodr 4128 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_4383 : goodr 4383 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_4386 : goodr 4386 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_4389 : goodr 4389 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_4392 : goodr 4392 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_4402 : goodr 4402 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_4407 : goodr 4407 := prer (by decide) g_11145
set_option maxRecDepth 100000 in
lemma g_4411 : goodr 4411 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_4418 : goodr 4418 := prer (by decide) g_12256
set_option maxRecDepth 100000 in
lemma g_4420 : goodr 4420 := prer (by decide) g_4466
set_option maxRecDepth 100000 in
lemma g_4455 : goodr 4455 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_4448 : goodr 4448 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_4467 : goodr 4467 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_4473 : goodr 4473 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_4476 : goodr 4476 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_4479 : goodr 4479 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_4482 : goodr 4482 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_4491 : goodr 4491 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_4496 : goodr 4496 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_4497 : goodr 4497 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_4500 : goodr 4500 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4501 : goodr 4501 := prer (by decide) g_5555
set_option maxRecDepth 100000 in
lemma g_4508 : goodr 4508 := prer (by decide) g_12256
set_option maxRecDepth 100000 in
lemma g_4538 : goodr 4538 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_4545 : goodr 4545 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_1233355 : goodr 1233355 := prer (by decide) g_6666677
set_option maxRecDepth 100000 in
lemma g_4557 : goodr 4557 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_4563 : goodr 4563 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_4566 : goodr 4566 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_4569 : goodr 4569 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_4572 : goodr 4572 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_4581 : goodr 4581 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_4586 : goodr 4586 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_4587 : goodr 4587 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_4590 : goodr 4590 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4628 : goodr 4628 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_4635 : goodr 4635 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_4647 : goodr 4647 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_4653 : goodr 4653 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_4656 : goodr 4656 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_4659 : goodr 4659 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_4662 : goodr 4662 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_4671 : goodr 4671 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_4676 : goodr 4676 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_4677 : goodr 4677 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_4680 : goodr 4680 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_134449 : goodr 134449 := prer (by decide) g_17888
set_option maxRecDepth 100000 in
lemma g_4695 : goodr 4695 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_4697 : goodr 4697 := prer (by decide) g_11266
set_option maxRecDepth 100000 in
lemma g_4718 : goodr 4718 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_4725 : goodr 4725 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_4737 : goodr 4737 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_4743 : goodr 4743 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_4746 : goodr 4746 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_4749 : goodr 4749 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_4752 : goodr 4752 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_4761 : goodr 4761 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_4766 : goodr 4766 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_4767 : goodr 4767 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_4770 : goodr 4770 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4785 : goodr 4785 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_4787 : goodr 4787 := prer (by decide) g_11266
set_option maxRecDepth 100000 in
lemma g_4795 : goodr 4795 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_4808 : goodr 4808 := prer (by decide) g_12289
set_option maxRecDepth 100000 in
lemma g_4815 : goodr 4815 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_4827 : goodr 4827 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_4833 : goodr 4833 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_4836 : goodr 4836 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_4839 : goodr 4839 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_4842 : goodr 4842 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_4851 : goodr 4851 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_4856 : goodr 4856 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_4857 : goodr 4857 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_4860 : goodr 4860 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4875 : goodr 4875 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_4877 : goodr 4877 := prer (by decide) g_11266
set_option maxRecDepth 100000 in
lemma g_4885 : goodr 4885 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_4896 : goodr 4896 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_4905 : goodr 4905 := prer (by decide) g_9999
set_option maxRecDepth 100000 in
lemma g_4917 : goodr 4917 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_4923 : goodr 4923 := prer (by decide) g_1278
set_option maxRecDepth 100000 in
lemma g_4926 : goodr 4926 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_4929 : goodr 4929 := prer (by decide) g_12234
set_option maxRecDepth 100000 in
lemma g_4932 : goodr 4932 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_4941 : goodr 4941 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_4946 : goodr 4946 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_4947 : goodr 4947 := prer (by decide) g_11244
set_option maxRecDepth 100000 in
lemma g_4950 : goodr 4950 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4965 : goodr 4965 := prer (by decide) g_1569
set_option maxRecDepth 100000 in
lemma g_4967 : goodr 4967 := prer (by decide) g_11266
set_option maxRecDepth 100000 in
lemma g_4975 : goodr 4975 := prer (by decide) g_1679
set_option maxRecDepth 100000 in
lemma g_4986 : goodr 4986 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_4995 : goodr 4995 := prer (by decide) g_1899
set_option maxRecDepth 100000 in
lemma g_4997 : goodr 4997 := prer (by decide) g_11299
set_option maxRecDepth 100000 in
lemma g_4377 : goodr 4377 := prer (by decide) g_11112
set_option maxRecDepth 100000 in
lemma g_3960 : goodr 3960 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_1122277 : goodr 1122277 := prer (by decide) g_4448888
set_option maxRecDepth 100000 in
lemma g_8899 : goodr 8899 := prer (by decide) g_17888
set_option maxRecDepth 100000 in
lemma g_123777 : goodr 123777 := prer (by decide) g_1899
set_option maxRecDepth 100000 in
lemma g_156788 : goodr 156788 := prer (by decide) g_134449
set_option maxRecDepth 100000 in
lemma g_238889 : goodr 238889 := prer (by decide) g_1122277
set_option maxRecDepth 100000 in
lemma g_156999 : goodr 156999 := prer (by decide) g_115566
set_option maxRecDepth 100000 in
lemma g_11199 : goodr 11199 := prer (by decide) g_1113
set_option maxRecDepth 100000 in
lemma g_11255 : goodr 11255 := prer (by decide) g_46666
set_option maxRecDepth 100000 in
lemma g_12245 : goodr 12245 := prer (by decide) g_46666
set_option maxRecDepth 100000 in
lemma g_68899 : goodr 68899 := prer (by decide) g_156788
set_option maxRecDepth 100000 in
lemma g_13367 : goodr 13367 := prer (by decide) g_68899
set_option maxRecDepth 100000 in
lemma g_13488 : goodr 13488 := prer (by decide) g_11199
set_option maxRecDepth 100000 in
lemma g_116677 : goodr 116677 := prer (by decide) g_238889
set_option maxRecDepth 100000 in
lemma g_112788 : goodr 112788 := prer (by decide) g_999999
set_option maxRecDepth 100000 in
lemma g_145557 : goodr 145557 := prer (by decide) g_1899
set_option maxRecDepth 100000 in
lemma g_48888 : goodr 48888 := prer (by decide) g_123777
set_option maxRecDepth 100000 in
lemma g_557777 : goodr 557777 := prer (by decide) g_1233355
set_option maxRecDepth 100000 in
lemma g_1011 : goodr 1011 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1013 : goodr 1013 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_1017 : goodr 1017 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_1020 : goodr 1020 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1022 : goodr 1022 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1026 : goodr 1026 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_1031 : goodr 1031 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1035 : goodr 1035 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_1040 : goodr 1040 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_1044 : goodr 1044 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1053 : goodr 1053 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1062 : goodr 1062 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_1071 : goodr 1071 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_1080 : goodr 1080 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_1088 : goodr 1088 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1097 : goodr 1097 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1101 : goodr 1101 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1103 : goodr 1103 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_1107 : goodr 1107 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_1110 : goodr 1110 := prer (by decide) g_1122
set_option maxRecDepth 100000 in
lemma g_1112 : goodr 1112 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1116 : goodr 1116 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_1121 : goodr 1121 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1125 : goodr 1125 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_1130 : goodr 1130 := prer (by decide) g_1144
set_option maxRecDepth 100000 in
lemma g_1134 : goodr 1134 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1143 : goodr 1143 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1152 : goodr 1152 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_1161 : goodr 1161 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_1170 : goodr 1170 := prer (by decide) g_1188
set_option maxRecDepth 100000 in
lemma g_1178 : goodr 1178 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1187 : goodr 1187 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1202 : goodr 1202 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1206 : goodr 1206 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_1211 : goodr 1211 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1215 : goodr 1215 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_1224 : goodr 1224 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1233 : goodr 1233 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1242 : goodr 1242 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_1251 : goodr 1251 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_1268 : goodr 1268 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1277 : goodr 1277 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1301 : goodr 1301 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1305 : goodr 1305 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_1314 : goodr 1314 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1323 : goodr 1323 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1332 : goodr 1332 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_1341 : goodr 1341 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_1358 : goodr 1358 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1367 : goodr 1367 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1391 : goodr 1391 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1395 : goodr 1395 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_1404 : goodr 1404 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1413 : goodr 1413 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1422 : goodr 1422 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_1431 : goodr 1431 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_1448 : goodr 1448 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1457 : goodr 1457 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1481 : goodr 1481 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1485 : goodr 1485 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_1494 : goodr 1494 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_1503 : goodr 1503 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1512 : goodr 1512 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_1521 : goodr 1521 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_1538 : goodr 1538 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1547 : goodr 1547 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1571 : goodr 1571 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1575 : goodr 1575 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_1584 : goodr 1584 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_1593 : goodr 1593 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1602 : goodr 1602 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_1611 : goodr 1611 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_1628 : goodr 1628 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1637 : goodr 1637 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1661 : goodr 1661 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1665 : goodr 1665 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_1674 : goodr 1674 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_1683 : goodr 1683 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1692 : goodr 1692 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_1701 : goodr 1701 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_1718 : goodr 1718 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1727 : goodr 1727 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1751 : goodr 1751 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1755 : goodr 1755 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_1764 : goodr 1764 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_1773 : goodr 1773 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1782 : goodr 1782 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_1791 : goodr 1791 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_1808 : goodr 1808 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1817 : goodr 1817 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1841 : goodr 1841 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1845 : goodr 1845 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_1854 : goodr 1854 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_1863 : goodr 1863 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1872 : goodr 1872 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_1881 : goodr 1881 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_1907 : goodr 1907 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_1931 : goodr 1931 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_1935 : goodr 1935 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_1944 : goodr 1944 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_1953 : goodr 1953 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_1962 : goodr 1962 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_1971 : goodr 1971 := prer (by decide) g_2367
set_option maxRecDepth 100000 in
lemma g_1997 : goodr 1997 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2021 : goodr 2021 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2025 : goodr 2025 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_2030 : goodr 2030 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2034 : goodr 2034 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_2043 : goodr 2043 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2052 : goodr 2052 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2061 : goodr 2061 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_2070 : goodr 2070 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_2087 : goodr 2087 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2096 : goodr 2096 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2111 : goodr 2111 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2115 : goodr 2115 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_2120 : goodr 2120 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2124 : goodr 2124 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_2133 : goodr 2133 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2142 : goodr 2142 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2151 : goodr 2151 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_2160 : goodr 2160 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_2177 : goodr 2177 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2186 : goodr 2186 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2201 : goodr 2201 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2205 : goodr 2205 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_2210 : goodr 2210 := prer (by decide) g_2233
set_option maxRecDepth 100000 in
lemma g_2214 : goodr 2214 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_2223 : goodr 2223 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2232 : goodr 2232 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2241 : goodr 2241 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_2250 : goodr 2250 := prer (by decide) g_2277
set_option maxRecDepth 100000 in
lemma g_2267 : goodr 2267 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2276 : goodr 2276 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2304 : goodr 2304 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_2313 : goodr 2313 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2322 : goodr 2322 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2331 : goodr 2331 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_2357 : goodr 2357 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_133444 : goodr 133444 := prer (by decide) g_557777
set_option maxRecDepth 100000 in
lemma g_2366 : goodr 2366 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2403 : goodr 2403 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2412 : goodr 2412 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2421 : goodr 2421 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_2447 : goodr 2447 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2456 : goodr 2456 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2493 : goodr 2493 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_2502 : goodr 2502 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2511 : goodr 2511 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_2537 : goodr 2537 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2546 : goodr 2546 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2583 : goodr 2583 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_2592 : goodr 2592 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2599 : goodr 2599 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_2601 : goodr 2601 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_2627 : goodr 2627 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2636 : goodr 2636 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2673 : goodr 2673 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_2682 : goodr 2682 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2689 : goodr 2689 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_2691 : goodr 2691 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_2717 : goodr 2717 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2726 : goodr 2726 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2763 : goodr 2763 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_2772 : goodr 2772 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2779 : goodr 2779 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_2781 : goodr 2781 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_2807 : goodr 2807 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2816 : goodr 2816 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2853 : goodr 2853 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_2862 : goodr 2862 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2869 : goodr 2869 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_2871 : goodr 2871 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_2906 : goodr 2906 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_2943 : goodr 2943 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_2952 : goodr 2952 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_2959 : goodr 2959 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_2961 : goodr 2961 := prer (by decide) g_3456
set_option maxRecDepth 100000 in
lemma g_2996 : goodr 2996 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3033 : goodr 3033 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_3042 : goodr 3042 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3049 : goodr 3049 := prer (by decide) g_12245
set_option maxRecDepth 100000 in
lemma g_3051 : goodr 3051 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3060 : goodr 3060 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_3086 : goodr 3086 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3095 : goodr 3095 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3123 : goodr 3123 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_3132 : goodr 3132 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3139 : goodr 3139 := prer (by decide) g_12245
set_option maxRecDepth 100000 in
lemma g_3141 : goodr 3141 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3150 : goodr 3150 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_3176 : goodr 3176 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3185 : goodr 3185 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3213 : goodr 3213 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_3222 : goodr 3222 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3229 : goodr 3229 := prer (by decide) g_12245
set_option maxRecDepth 100000 in
lemma g_3231 : goodr 3231 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3240 : goodr 3240 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_3266 : goodr 3266 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3275 : goodr 3275 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3303 : goodr 3303 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_3312 : goodr 3312 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3319 : goodr 3319 := prer (by decide) g_12245
set_option maxRecDepth 100000 in
lemma g_3321 : goodr 3321 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3330 : goodr 3330 := prer (by decide) g_3366
set_option maxRecDepth 100000 in
lemma g_3356 : goodr 3356 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3365 : goodr 3365 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3402 : goodr 3402 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3409 : goodr 3409 := prer (by decide) g_12245
set_option maxRecDepth 100000 in
lemma g_3411 : goodr 3411 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3446 : goodr 3446 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3455 : goodr 3455 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3501 : goodr 3501 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3536 : goodr 3536 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3545 : goodr 3545 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3591 : goodr 3591 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3598 : goodr 3598 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_3626 : goodr 3626 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3635 : goodr 3635 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3681 : goodr 3681 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3688 : goodr 3688 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_3716 : goodr 3716 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3725 : goodr 3725 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3771 : goodr 3771 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3778 : goodr 3778 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_3806 : goodr 3806 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3815 : goodr 3815 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3861 : goodr 3861 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3868 : goodr 3868 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_3905 : goodr 3905 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_3951 : goodr 3951 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_3958 : goodr 3958 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_3995 : goodr 3995 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4041 : goodr 4041 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4048 : goodr 4048 := prer (by decide) g_12245
set_option maxRecDepth 100000 in
lemma g_4050 : goodr 4050 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4069 : goodr 4069 := prer (by decide) g_13367
set_option maxRecDepth 100000 in
lemma g_4085 : goodr 4085 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4094 : goodr 4094 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4131 : goodr 4131 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4138 : goodr 4138 := prer (by decide) g_12245
set_option maxRecDepth 100000 in
lemma g_4140 : goodr 4140 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_167999 : goodr 167999 := prer (by decide) g_116677
set_option maxRecDepth 100000 in
lemma g_4159 : goodr 4159 := prer (by decide) g_13367
set_option maxRecDepth 100000 in
lemma g_4175 : goodr 4175 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4184 : goodr 4184 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4221 : goodr 4221 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4228 : goodr 4228 := prer (by decide) g_12245
set_option maxRecDepth 100000 in
lemma g_4230 : goodr 4230 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4249 : goodr 4249 := prer (by decide) g_13367
set_option maxRecDepth 100000 in
lemma g_4265 : goodr 4265 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4274 : goodr 4274 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4311 : goodr 4311 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4318 : goodr 4318 := prer (by decide) g_12245
set_option maxRecDepth 100000 in
lemma g_4320 : goodr 4320 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4339 : goodr 4339 := prer (by decide) g_13367
set_option maxRecDepth 100000 in
lemma g_4355 : goodr 4355 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4364 : goodr 4364 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4401 : goodr 4401 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4408 : goodr 4408 := prer (by decide) g_12245
set_option maxRecDepth 100000 in
lemma g_4410 : goodr 4410 := prer (by decide) g_4455
set_option maxRecDepth 100000 in
lemma g_4429 : goodr 4429 := prer (by decide) g_13367
set_option maxRecDepth 100000 in
lemma g_4445 : goodr 4445 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_69999 : goodr 69999 := prer (by decide) g_156999
set_option maxRecDepth 100000 in
lemma g_4519 : goodr 4519 := prer (by decide) g_13367
set_option maxRecDepth 100000 in
lemma g_4535 : goodr 4535 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4544 : goodr 4544 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4597 : goodr 4597 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_4609 : goodr 4609 := prer (by decide) g_13367
set_option maxRecDepth 100000 in
lemma g_4625 : goodr 4625 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4634 : goodr 4634 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4687 : goodr 4687 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_4715 : goodr 4715 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4724 : goodr 4724 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4777 : goodr 4777 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_4805 : goodr 4805 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4814 : goodr 4814 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4867 : goodr 4867 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_4899 : goodr 4899 := prer (by decide) g_13488
set_option maxRecDepth 100000 in
lemma g_4904 : goodr 4904 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4957 : goodr 4957 := prer (by decide) g_11255
set_option maxRecDepth 100000 in
lemma g_4989 : goodr 4989 := prer (by decide) g_13488
set_option maxRecDepth 100000 in
lemma g_4994 : goodr 4994 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_4454 : goodr 4454 := prer (by decide) g_8899
set_option maxRecDepth 100000 in
lemma g_66888 : goodr 66888 := prer (by decide) g_145557
set_option maxRecDepth 100000 in
lemma g_25555 : goodr 25555 := prer (by decide) g_1178
set_option maxRecDepth 100000 in
lemma g_1444555555 : goodr 1444555555 := prer (by decide) g_167999
set_option maxRecDepth 100000 in
lemma g_11144 : goodr 11144 := prer (by decide) g_25555
set_option maxRecDepth 100000 in
lemma g_11277 : goodr 11277 := prer (by decide) g_48888
set_option maxRecDepth 100000 in
lemma g_12267 : goodr 12267 := prer (by decide) g_48888
set_option maxRecDepth 100000 in
lemma g_12377 : goodr 12377 := prer (by decide) g_68899
set_option maxRecDepth 100000 in
lemma g_12378 : goodr 12378 := prer (by decide) g_69999
set_option maxRecDepth 100000 in
lemma g_28899 : goodr 28899 := prer (by decide) g_112788
set_option maxRecDepth 100000 in
lemma g_666677888 : goodr 666677888 := prer (by decide) g_1444555555
set_option maxRecDepth 100000 in
lemma g_13455 : goodr 13455 := prer (by decide) g_66888
set_option maxRecDepth 100000 in
lemma g_14599 : goodr 14599 := prer (by decide) g_11144
set_option maxRecDepth 100000 in
lemma g_227777 : goodr 227777 := prer (by decide) g_14599
set_option maxRecDepth 100000 in
lemma g_15556 : goodr 15556 := prer (by decide) g_1178
set_option maxRecDepth 100000 in
lemma g_15666 : goodr 15666 := prer (by decide) g_12378
set_option maxRecDepth 100000 in
lemma g_113344555 : goodr 113344555 := prer (by decide) g_666677888
set_option maxRecDepth 100000 in
lemma g_556 : goodr 556 := prer (by decide) g_1112
set_option maxRecDepth 100000 in
lemma g_66677 : goodr 66677 := prer (by decide) g_133444
set_option maxRecDepth 100000 in
lemma g_2799 : goodr 2799 := prer (by decide) g_11277
set_option maxRecDepth 100000 in
lemma g_2889 : goodr 2889 := prer (by decide) g_11277
set_option maxRecDepth 100000 in
lemma g_2979 : goodr 2979 := prer (by decide) g_11277
set_option maxRecDepth 100000 in
lemma g_3069 : goodr 3069 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_3159 : goodr 3159 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_3249 : goodr 3249 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_3339 : goodr 3339 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_3429 : goodr 3429 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_3519 : goodr 3519 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_3609 : goodr 3609 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_3798 : goodr 3798 := prer (by decide) g_11277
set_option maxRecDepth 100000 in
lemma g_3799 : goodr 3799 := prer (by decide) g_12377
set_option maxRecDepth 100000 in
lemma g_3888 : goodr 3888 := prer (by decide) g_11277
set_option maxRecDepth 100000 in
lemma g_3889 : goodr 3889 := prer (by decide) g_12377
set_option maxRecDepth 100000 in
lemma g_3978 : goodr 3978 := prer (by decide) g_11277
set_option maxRecDepth 100000 in
lemma g_3979 : goodr 3979 := prer (by decide) g_12377
set_option maxRecDepth 100000 in
lemma g_4068 : goodr 4068 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_4158 : goodr 4158 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_4248 : goodr 4248 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_4338 : goodr 4338 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_4428 : goodr 4428 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_4518 : goodr 4518 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_4599 : goodr 4599 := prer (by decide) g_13455
set_option maxRecDepth 100000 in
lemma g_4608 : goodr 4608 := prer (by decide) g_12267
set_option maxRecDepth 100000 in
lemma g_4689 : goodr 4689 := prer (by decide) g_13455
set_option maxRecDepth 100000 in
lemma g_4779 : goodr 4779 := prer (by decide) g_13455
set_option maxRecDepth 100000 in
lemma g_4797 : goodr 4797 := prer (by decide) g_11277
set_option maxRecDepth 100000 in
lemma g_4798 : goodr 4798 := prer (by decide) g_12377
set_option maxRecDepth 100000 in
lemma g_4869 : goodr 4869 := prer (by decide) g_13455
set_option maxRecDepth 100000 in
lemma g_4887 : goodr 4887 := prer (by decide) g_11277
set_option maxRecDepth 100000 in
lemma g_4888 : goodr 4888 := prer (by decide) g_12377
set_option maxRecDepth 100000 in
lemma g_4959 : goodr 4959 := prer (by decide) g_13455
set_option maxRecDepth 100000 in
lemma g_4977 : goodr 4977 := prer (by decide) g_11277
set_option maxRecDepth 100000 in
lemma g_4978 : goodr 4978 := prer (by decide) g_12377
set_option maxRecDepth 100000 in
lemma g_6699 : goodr 6699 := prer (by decide) g_15666
set_option maxRecDepth 100000 in
lemma g_6789 : goodr 6789 := prer (by decide) g_15666
set_option maxRecDepth 100000 in
lemma g_23344 : goodr 23344 := prer (by decide) g_66677
set_option maxRecDepth 100000 in
lemma g_7778 : goodr 7778 := prer (by decide) g_15556
set_option maxRecDepth 100000 in
lemma g_7788 : goodr 7788 := prer (by decide) g_15666
set_option maxRecDepth 100000 in
lemma g_11123 : goodr 11123 := prer (by decide) g_23344
set_option maxRecDepth 100000 in
lemma g_11178 : goodr 11178 := prer (by decide) g_28899
set_option maxRecDepth 100000 in
lemma g_11566 : goodr 11566 := prer (by decide) g_7778
set_option maxRecDepth 100000 in
lemma g_12355 : goodr 12355 := prer (by decide) g_66677
set_option maxRecDepth 100000 in
lemma g_111166 : goodr 111166 := prer (by decide) g_227777
set_option maxRecDepth 100000 in
lemma g_13345 : goodr 13345 := prer (by decide) g_66677
set_option maxRecDepth 100000 in
lemma g_145566 : goodr 145566 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_156777779 : goodr 156777779 := prer (by decide) g_113344555
set_option maxRecDepth 100000 in
lemma g_134 : goodr 134 := prer (by decide) g_556
set_option maxRecDepth 100000 in
lemma g_233 : goodr 233 := prer (by decide) g_556
set_option maxRecDepth 100000 in
lemma g_33334 : goodr 33334 := prer (by decide) g_66677
set_option maxRecDepth 100000 in
lemma g_1039 : goodr 1039 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_1068 : goodr 1068 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1077 : goodr 1077 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1086 : goodr 1086 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1095 : goodr 1095 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1129 : goodr 1129 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_1158 : goodr 1158 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1167 : goodr 1167 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1176 : goodr 1176 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1185 : goodr 1185 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1192 : goodr 1192 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_1219 : goodr 1219 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_1248 : goodr 1248 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1257 : goodr 1257 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1266 : goodr 1266 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1275 : goodr 1275 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1282 : goodr 1282 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_1298 : goodr 1298 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_1309 : goodr 1309 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_1338 : goodr 1338 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1347 : goodr 1347 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1356 : goodr 1356 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1365 : goodr 1365 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1372 : goodr 1372 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_1388 : goodr 1388 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_1428 : goodr 1428 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1437 : goodr 1437 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1446 : goodr 1446 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1455 : goodr 1455 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1462 : goodr 1462 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_1478 : goodr 1478 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_1518 : goodr 1518 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1527 : goodr 1527 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1536 : goodr 1536 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1545 : goodr 1545 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1552 : goodr 1552 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_1568 : goodr 1568 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_1608 : goodr 1608 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1617 : goodr 1617 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1626 : goodr 1626 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1635 : goodr 1635 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1642 : goodr 1642 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_1658 : goodr 1658 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_1707 : goodr 1707 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1716 : goodr 1716 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1725 : goodr 1725 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1732 : goodr 1732 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_1748 : goodr 1748 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_1797 : goodr 1797 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_1806 : goodr 1806 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1815 : goodr 1815 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1822 : goodr 1822 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_1838 : goodr 1838 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_1887 : goodr 1887 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_1896 : goodr 1896 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1905 : goodr 1905 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_1912 : goodr 1912 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_1928 : goodr 1928 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_1977 : goodr 1977 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_1986 : goodr 1986 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_1995 : goodr 1995 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_2029 : goodr 2029 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_2038 : goodr 2038 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_2067 : goodr 2067 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2076 : goodr 2076 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2079 : goodr 2079 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_2085 : goodr 2085 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2094 : goodr 2094 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2119 : goodr 2119 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_2128 : goodr 2128 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_2157 : goodr 2157 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2166 : goodr 2166 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2169 : goodr 2169 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_2175 : goodr 2175 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2184 : goodr 2184 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2191 : goodr 2191 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_2209 : goodr 2209 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_2218 : goodr 2218 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_2247 : goodr 2247 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2256 : goodr 2256 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2259 : goodr 2259 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_2265 : goodr 2265 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2274 : goodr 2274 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2281 : goodr 2281 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_2297 : goodr 2297 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_2308 : goodr 2308 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_2337 : goodr 2337 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2346 : goodr 2346 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2349 : goodr 2349 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_2355 : goodr 2355 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2364 : goodr 2364 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2371 : goodr 2371 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_2387 : goodr 2387 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_2427 : goodr 2427 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2436 : goodr 2436 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2439 : goodr 2439 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_2445 : goodr 2445 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2454 : goodr 2454 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2461 : goodr 2461 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_2477 : goodr 2477 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_2517 : goodr 2517 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2526 : goodr 2526 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2529 : goodr 2529 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_2535 : goodr 2535 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2544 : goodr 2544 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2551 : goodr 2551 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_2567 : goodr 2567 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_2607 : goodr 2607 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2616 : goodr 2616 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2619 : goodr 2619 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_2625 : goodr 2625 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2634 : goodr 2634 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2641 : goodr 2641 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_2657 : goodr 2657 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_2706 : goodr 2706 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2709 : goodr 2709 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_2715 : goodr 2715 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2724 : goodr 2724 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2731 : goodr 2731 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_2747 : goodr 2747 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_2796 : goodr 2796 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_2805 : goodr 2805 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2814 : goodr 2814 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2821 : goodr 2821 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_2837 : goodr 2837 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_2886 : goodr 2886 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_2895 : goodr 2895 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2904 : goodr 2904 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_2911 : goodr 2911 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_2927 : goodr 2927 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_2976 : goodr 2976 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_2985 : goodr 2985 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_2994 : goodr 2994 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_3028 : goodr 3028 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_3037 : goodr 3037 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_3066 : goodr 3066 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3075 : goodr 3075 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3078 : goodr 3078 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_3084 : goodr 3084 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3093 : goodr 3093 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3118 : goodr 3118 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_3127 : goodr 3127 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_3156 : goodr 3156 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3165 : goodr 3165 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3168 : goodr 3168 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_3174 : goodr 3174 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3183 : goodr 3183 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3190 : goodr 3190 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_3199 : goodr 3199 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_117899 : goodr 117899 := prer (by decide) g_111166
set_option maxRecDepth 100000 in
lemma g_3208 : goodr 3208 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_3217 : goodr 3217 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_3246 : goodr 3246 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3255 : goodr 3255 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3258 : goodr 3258 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_3264 : goodr 3264 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3273 : goodr 3273 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3280 : goodr 3280 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_3289 : goodr 3289 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_3296 : goodr 3296 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_3307 : goodr 3307 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_3336 : goodr 3336 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3345 : goodr 3345 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3348 : goodr 3348 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_3354 : goodr 3354 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3363 : goodr 3363 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3370 : goodr 3370 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_3379 : goodr 3379 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_3386 : goodr 3386 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_3426 : goodr 3426 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3435 : goodr 3435 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3438 : goodr 3438 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_3444 : goodr 3444 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3453 : goodr 3453 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3460 : goodr 3460 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_3469 : goodr 3469 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_3476 : goodr 3476 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_3516 : goodr 3516 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3525 : goodr 3525 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3528 : goodr 3528 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_3534 : goodr 3534 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3543 : goodr 3543 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3550 : goodr 3550 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_3559 : goodr 3559 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_3566 : goodr 3566 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_3599 : goodr 3599 := prer (by decide) g_12355
set_option maxRecDepth 100000 in
lemma g_3606 : goodr 3606 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3615 : goodr 3615 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3618 : goodr 3618 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_3624 : goodr 3624 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3633 : goodr 3633 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3640 : goodr 3640 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_3649 : goodr 3649 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_3656 : goodr 3656 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_3689 : goodr 3689 := prer (by decide) g_12355
set_option maxRecDepth 100000 in
lemma g_3705 : goodr 3705 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3708 : goodr 3708 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_3714 : goodr 3714 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3723 : goodr 3723 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3730 : goodr 3730 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_3739 : goodr 3739 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_3746 : goodr 3746 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_3779 : goodr 3779 := prer (by decide) g_12355
set_option maxRecDepth 100000 in
lemma g_3795 : goodr 3795 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_3804 : goodr 3804 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3813 : goodr 3813 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3820 : goodr 3820 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_3829 : goodr 3829 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_3836 : goodr 3836 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_3869 : goodr 3869 := prer (by decide) g_12355
set_option maxRecDepth 100000 in
lemma g_3885 : goodr 3885 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_3894 : goodr 3894 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3903 : goodr 3903 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_3910 : goodr 3910 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_3919 : goodr 3919 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_3926 : goodr 3926 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_3959 : goodr 3959 := prer (by decide) g_12355
set_option maxRecDepth 100000 in
lemma g_3975 : goodr 3975 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_3984 : goodr 3984 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_3993 : goodr 3993 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_4027 : goodr 4027 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_4036 : goodr 4036 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4049 : goodr 4049 := prer (by decide) g_13345
set_option maxRecDepth 100000 in
lemma g_4065 : goodr 4065 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4074 : goodr 4074 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4077 : goodr 4077 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_4083 : goodr 4083 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4092 : goodr 4092 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4099 : goodr 4099 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4117 : goodr 4117 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_4126 : goodr 4126 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4139 : goodr 4139 := prer (by decide) g_13345
set_option maxRecDepth 100000 in
lemma g_4155 : goodr 4155 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4164 : goodr 4164 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4167 : goodr 4167 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_4173 : goodr 4173 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4182 : goodr 4182 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4189 : goodr 4189 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4198 : goodr 4198 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_4207 : goodr 4207 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_4216 : goodr 4216 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4229 : goodr 4229 := prer (by decide) g_13345
set_option maxRecDepth 100000 in
lemma g_4245 : goodr 4245 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4254 : goodr 4254 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4257 : goodr 4257 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_4263 : goodr 4263 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4272 : goodr 4272 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4279 : goodr 4279 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4288 : goodr 4288 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_4295 : goodr 4295 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_4306 : goodr 4306 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4319 : goodr 4319 := prer (by decide) g_13345
set_option maxRecDepth 100000 in
lemma g_4335 : goodr 4335 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4344 : goodr 4344 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4347 : goodr 4347 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_4353 : goodr 4353 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4362 : goodr 4362 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4369 : goodr 4369 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4378 : goodr 4378 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_4385 : goodr 4385 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_4409 : goodr 4409 := prer (by decide) g_13345
set_option maxRecDepth 100000 in
lemma g_4425 : goodr 4425 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4434 : goodr 4434 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4437 : goodr 4437 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_4443 : goodr 4443 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4452 : goodr 4452 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4459 : goodr 4459 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4468 : goodr 4468 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_4475 : goodr 4475 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_4515 : goodr 4515 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4524 : goodr 4524 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4527 : goodr 4527 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_4533 : goodr 4533 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4542 : goodr 4542 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4549 : goodr 4549 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4558 : goodr 4558 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_4565 : goodr 4565 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_4598 : goodr 4598 := prer (by decide) g_12355
set_option maxRecDepth 100000 in
lemma g_4605 : goodr 4605 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4614 : goodr 4614 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4617 : goodr 4617 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_4623 : goodr 4623 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4632 : goodr 4632 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4639 : goodr 4639 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4648 : goodr 4648 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_4655 : goodr 4655 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_4688 : goodr 4688 := prer (by decide) g_12355
set_option maxRecDepth 100000 in
lemma g_4704 : goodr 4704 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4707 : goodr 4707 := prer (by decide) g_11178
set_option maxRecDepth 100000 in
lemma g_4713 : goodr 4713 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4722 : goodr 4722 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4729 : goodr 4729 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4738 : goodr 4738 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_4745 : goodr 4745 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_4778 : goodr 4778 := prer (by decide) g_12355
set_option maxRecDepth 100000 in
lemma g_4794 : goodr 4794 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_4803 : goodr 4803 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4812 : goodr 4812 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4819 : goodr 4819 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4828 : goodr 4828 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_4835 : goodr 4835 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_4868 : goodr 4868 := prer (by decide) g_12355
set_option maxRecDepth 100000 in
lemma g_4884 : goodr 4884 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_4893 : goodr 4893 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4902 : goodr 4902 := prer (by decide) g_6699
set_option maxRecDepth 100000 in
lemma g_4909 : goodr 4909 := prer (by decide) g_134
set_option maxRecDepth 100000 in
lemma g_4918 : goodr 4918 := prer (by decide) g_11123
set_option maxRecDepth 100000 in
lemma g_4925 : goodr 4925 := prer (by decide) g_1129
set_option maxRecDepth 100000 in
lemma g_4958 : goodr 4958 := prer (by decide) g_12355
set_option maxRecDepth 100000 in
lemma g_4974 : goodr 4974 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_4983 : goodr 4983 := prer (by decide) g_7788
set_option maxRecDepth 100000 in
lemma g_4992 : goodr 4992 := prer (by decide) g_6789
set_option maxRecDepth 100000 in
lemma g_178888888 : goodr 178888888 := prer (by decide) g_156777779
set_option maxRecDepth 100000 in
lemma g_11222 : goodr 11222 := prer (by decide) g_33334
set_option maxRecDepth 100000 in
lemma g_27788 : goodr 27788 := prer (by decide) g_11566
set_option maxRecDepth 100000 in
lemma g_67788 : goodr 67788 := prer (by decide) g_145566
set_option maxRecDepth 100000 in
lemma g_134446666 : goodr 134446666 := prer (by decide) g_117899
set_option maxRecDepth 100000 in
lemma g_112 : goodr 112 := prer (by decide) g_233
set_option maxRecDepth 100000 in
lemma g_3928 : goodr 3928 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_1019 : goodr 1019 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_1109 : goodr 1109 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_1190 : goodr 1190 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_1280 : goodr 1280 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_1370 : goodr 1370 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_1460 : goodr 1460 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_1550 : goodr 1550 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_1640 : goodr 1640 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_1730 : goodr 1730 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_1820 : goodr 1820 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_1910 : goodr 1910 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_2018 : goodr 2018 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_2099 : goodr 2099 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_2108 : goodr 2108 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_2189 : goodr 2189 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_2279 : goodr 2279 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_2299 : goodr 2299 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_2360 : goodr 2360 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_2369 : goodr 2369 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_2389 : goodr 2389 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_2396 : goodr 2396 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_2450 : goodr 2450 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_2459 : goodr 2459 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_2479 : goodr 2479 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_2486 : goodr 2486 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_2540 : goodr 2540 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_2549 : goodr 2549 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_2569 : goodr 2569 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_2576 : goodr 2576 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_2630 : goodr 2630 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_2639 : goodr 2639 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_2659 : goodr 2659 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_2666 : goodr 2666 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_2720 : goodr 2720 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_2729 : goodr 2729 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_2749 : goodr 2749 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_2756 : goodr 2756 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_2810 : goodr 2810 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_2819 : goodr 2819 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_2839 : goodr 2839 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_2846 : goodr 2846 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_2900 : goodr 2900 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_2909 : goodr 2909 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_2929 : goodr 2929 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_2936 : goodr 2936 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_2990 : goodr 2990 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_3017 : goodr 3017 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_3019 : goodr 3019 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_3026 : goodr 3026 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_3098 : goodr 3098 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_3107 : goodr 3107 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_3109 : goodr 3109 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_3116 : goodr 3116 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_3188 : goodr 3188 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_3206 : goodr 3206 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_3278 : goodr 3278 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_3298 : goodr 3298 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_3368 : goodr 3368 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_3388 : goodr 3388 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_3395 : goodr 3395 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_3440 : goodr 3440 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_3458 : goodr 3458 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_3478 : goodr 3478 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_3485 : goodr 3485 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_3494 : goodr 3494 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_3530 : goodr 3530 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_3548 : goodr 3548 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_3568 : goodr 3568 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_3575 : goodr 3575 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_3584 : goodr 3584 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_3620 : goodr 3620 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_3638 : goodr 3638 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_3658 : goodr 3658 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_3665 : goodr 3665 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_3674 : goodr 3674 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_3710 : goodr 3710 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_3728 : goodr 3728 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_3748 : goodr 3748 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_3755 : goodr 3755 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_3764 : goodr 3764 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_3800 : goodr 3800 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_3818 : goodr 3818 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_3838 : goodr 3838 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_3845 : goodr 3845 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_3854 : goodr 3854 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_3890 : goodr 3890 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_3908 : goodr 3908 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_3935 : goodr 3935 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_3944 : goodr 3944 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_3980 : goodr 3980 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_4016 : goodr 4016 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_4018 : goodr 4018 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_4025 : goodr 4025 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_4034 : goodr 4034 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_4097 : goodr 4097 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_4106 : goodr 4106 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_4108 : goodr 4108 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_4115 : goodr 4115 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_4124 : goodr 4124 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_4187 : goodr 4187 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_4205 : goodr 4205 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_4214 : goodr 4214 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_4277 : goodr 4277 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_4297 : goodr 4297 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_4304 : goodr 4304 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_4367 : goodr 4367 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_4387 : goodr 4387 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_4394 : goodr 4394 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_4457 : goodr 4457 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_4477 : goodr 4477 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_4484 : goodr 4484 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_4493 : goodr 4493 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_4520 : goodr 4520 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_4567 : goodr 4567 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_4574 : goodr 4574 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_4583 : goodr 4583 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_4592 : goodr 4592 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_4610 : goodr 4610 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_4637 : goodr 4637 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_4657 : goodr 4657 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_4664 : goodr 4664 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_4673 : goodr 4673 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_4682 : goodr 4682 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_4700 : goodr 4700 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_4727 : goodr 4727 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_4747 : goodr 4747 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_4754 : goodr 4754 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_4763 : goodr 4763 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_4772 : goodr 4772 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_4790 : goodr 4790 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_4817 : goodr 4817 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_4837 : goodr 4837 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_4844 : goodr 4844 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_4853 : goodr 4853 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_4862 : goodr 4862 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_4880 : goodr 4880 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_4907 : goodr 4907 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_4927 : goodr 4927 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_4934 : goodr 4934 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_4943 : goodr 4943 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_4952 : goodr 4952 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_4970 : goodr 4970 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_5566 : goodr 5566 := prer (by decide) g_11222
set_option maxRecDepth 100000 in
lemma g_4547 : goodr 4547 := prer (by decide) g_112
set_option maxRecDepth 100000 in
lemma g_88889999 : goodr 88889999 := prer (by decide) g_178888888
set_option maxRecDepth 100000 in
lemma g_44444455 : goodr 44444455 := prer (by decide) g_88889999
set_option maxRecDepth 100000 in
lemma g_11167 : goodr 11167 := prer (by decide) g_27788
set_option maxRecDepth 100000 in
lemma g_12366 : goodr 12366 := prer (by decide) g_67788
set_option maxRecDepth 100000 in
lemma g_13356 : goodr 13356 := prer (by decide) g_67788
set_option maxRecDepth 100000 in
lemma g_44778899 : goodr 44778899 := prer (by decide) g_134446666
set_option maxRecDepth 100000 in
lemma g_11122678 : goodr 11122678 := prer (by decide) g_44778899
set_option maxRecDepth 100000 in
lemma g_11222333 : goodr 11222333 := prer (by decide) g_44444455
set_option maxRecDepth 100000 in
lemma g_1028 : goodr 1028 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_1037 : goodr 1037 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_1046 : goodr 1046 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_1055 : goodr 1055 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1064 : goodr 1064 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1073 : goodr 1073 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_1082 : goodr 1082 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_1091 : goodr 1091 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_1118 : goodr 1118 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_1127 : goodr 1127 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_1136 : goodr 1136 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_1145 : goodr 1145 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1154 : goodr 1154 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1163 : goodr 1163 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_1172 : goodr 1172 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_1181 : goodr 1181 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_1208 : goodr 1208 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_1217 : goodr 1217 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_1226 : goodr 1226 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_1235 : goodr 1235 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1244 : goodr 1244 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1253 : goodr 1253 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_1262 : goodr 1262 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_1271 : goodr 1271 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_1307 : goodr 1307 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_1316 : goodr 1316 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_1325 : goodr 1325 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1334 : goodr 1334 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1343 : goodr 1343 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_1352 : goodr 1352 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_1361 : goodr 1361 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_1397 : goodr 1397 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_1406 : goodr 1406 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_1415 : goodr 1415 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1424 : goodr 1424 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1433 : goodr 1433 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_1442 : goodr 1442 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_1451 : goodr 1451 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_1487 : goodr 1487 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_1496 : goodr 1496 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_1505 : goodr 1505 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1514 : goodr 1514 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1523 : goodr 1523 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_1532 : goodr 1532 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_1541 : goodr 1541 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_1577 : goodr 1577 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_1586 : goodr 1586 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_1595 : goodr 1595 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_1604 : goodr 1604 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1613 : goodr 1613 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_1622 : goodr 1622 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_1631 : goodr 1631 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_1667 : goodr 1667 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_1676 : goodr 1676 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_1685 : goodr 1685 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_1694 : goodr 1694 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1703 : goodr 1703 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_1712 : goodr 1712 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_1721 : goodr 1721 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_1757 : goodr 1757 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_1766 : goodr 1766 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_1775 : goodr 1775 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_1784 : goodr 1784 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1793 : goodr 1793 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_1802 : goodr 1802 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_1811 : goodr 1811 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_1847 : goodr 1847 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_1856 : goodr 1856 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_1865 : goodr 1865 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_1874 : goodr 1874 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1883 : goodr 1883 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_1892 : goodr 1892 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_1901 : goodr 1901 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_1937 : goodr 1937 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_1946 : goodr 1946 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_1955 : goodr 1955 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_1964 : goodr 1964 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_1973 : goodr 1973 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_1982 : goodr 1982 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_1991 : goodr 1991 := prer (by decide) g_2389
set_option maxRecDepth 100000 in
lemma g_2027 : goodr 2027 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_2036 : goodr 2036 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_2045 : goodr 2045 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_2054 : goodr 2054 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2063 : goodr 2063 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2069 : goodr 2069 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_2072 : goodr 2072 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_2081 : goodr 2081 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_2090 : goodr 2090 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_2117 : goodr 2117 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_2126 : goodr 2126 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_2135 : goodr 2135 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_2144 : goodr 2144 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2153 : goodr 2153 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2159 : goodr 2159 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_2162 : goodr 2162 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_2171 : goodr 2171 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_2180 : goodr 2180 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_2207 : goodr 2207 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_2216 : goodr 2216 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_2225 : goodr 2225 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_2234 : goodr 2234 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2243 : goodr 2243 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2249 : goodr 2249 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_2252 : goodr 2252 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_2261 : goodr 2261 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_2270 : goodr 2270 := prer (by decide) g_2299
set_option maxRecDepth 100000 in
lemma g_2306 : goodr 2306 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_2315 : goodr 2315 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_2324 : goodr 2324 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2333 : goodr 2333 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2339 : goodr 2339 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_2342 : goodr 2342 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_2351 : goodr 2351 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_2405 : goodr 2405 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_2414 : goodr 2414 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2423 : goodr 2423 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2429 : goodr 2429 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_2432 : goodr 2432 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_2441 : goodr 2441 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_2495 : goodr 2495 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_2504 : goodr 2504 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2513 : goodr 2513 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2519 : goodr 2519 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_2522 : goodr 2522 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_2531 : goodr 2531 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_2585 : goodr 2585 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_2594 : goodr 2594 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_2603 : goodr 2603 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2609 : goodr 2609 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_2612 : goodr 2612 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_2621 : goodr 2621 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_2675 : goodr 2675 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_2684 : goodr 2684 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_2693 : goodr 2693 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2702 : goodr 2702 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_2711 : goodr 2711 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_2765 : goodr 2765 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_2774 : goodr 2774 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_2783 : goodr 2783 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2792 : goodr 2792 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_2801 : goodr 2801 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_2855 : goodr 2855 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_2864 : goodr 2864 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_2873 : goodr 2873 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2882 : goodr 2882 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_2891 : goodr 2891 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_2945 : goodr 2945 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_2954 : goodr 2954 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_2963 : goodr 2963 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_2972 : goodr 2972 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_2981 : goodr 2981 := prer (by decide) g_3478
set_option maxRecDepth 100000 in
lemma g_3035 : goodr 3035 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_3044 : goodr 3044 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_3053 : goodr 3053 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3062 : goodr 3062 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3068 : goodr 3068 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_3071 : goodr 3071 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_3080 : goodr 3080 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_3125 : goodr 3125 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_3134 : goodr 3134 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_3143 : goodr 3143 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3152 : goodr 3152 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3158 : goodr 3158 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_3161 : goodr 3161 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_3170 : goodr 3170 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_3215 : goodr 3215 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_3224 : goodr 3224 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_3233 : goodr 3233 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3242 : goodr 3242 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3248 : goodr 3248 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_3251 : goodr 3251 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_3260 : goodr 3260 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_3305 : goodr 3305 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_3314 : goodr 3314 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_3323 : goodr 3323 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3332 : goodr 3332 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3338 : goodr 3338 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_3341 : goodr 3341 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_3350 : goodr 3350 := prer (by decide) g_3388
set_option maxRecDepth 100000 in
lemma g_3404 : goodr 3404 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_3413 : goodr 3413 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3422 : goodr 3422 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3428 : goodr 3428 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_3431 : goodr 3431 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_3503 : goodr 3503 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3512 : goodr 3512 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3518 : goodr 3518 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_3521 : goodr 3521 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_3593 : goodr 3593 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_3602 : goodr 3602 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3608 : goodr 3608 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_3611 : goodr 3611 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_3683 : goodr 3683 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_3692 : goodr 3692 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3699 : goodr 3699 := prer (by decide) g_12366
set_option maxRecDepth 100000 in
lemma g_3701 : goodr 3701 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_3773 : goodr 3773 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_3782 : goodr 3782 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3789 : goodr 3789 := prer (by decide) g_12366
set_option maxRecDepth 100000 in
lemma g_3791 : goodr 3791 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_3863 : goodr 3863 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_3872 : goodr 3872 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3879 : goodr 3879 := prer (by decide) g_12366
set_option maxRecDepth 100000 in
lemma g_3881 : goodr 3881 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_3953 : goodr 3953 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_3962 : goodr 3962 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_3969 : goodr 3969 := prer (by decide) g_12366
set_option maxRecDepth 100000 in
lemma g_3971 : goodr 3971 := prer (by decide) g_4567
set_option maxRecDepth 100000 in
lemma g_4043 : goodr 4043 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_4052 : goodr 4052 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4059 : goodr 4059 := prer (by decide) g_13356
set_option maxRecDepth 100000 in
lemma g_4061 : goodr 4061 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4067 : goodr 4067 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_4070 : goodr 4070 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_4133 : goodr 4133 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_4142 : goodr 4142 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4149 : goodr 4149 := prer (by decide) g_13356
set_option maxRecDepth 100000 in
lemma g_4151 : goodr 4151 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4157 : goodr 4157 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_4160 : goodr 4160 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_4223 : goodr 4223 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_4232 : goodr 4232 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4239 : goodr 4239 := prer (by decide) g_13356
set_option maxRecDepth 100000 in
lemma g_4241 : goodr 4241 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4247 : goodr 4247 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_4250 : goodr 4250 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_4313 : goodr 4313 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_4322 : goodr 4322 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4329 : goodr 4329 := prer (by decide) g_13356
set_option maxRecDepth 100000 in
lemma g_4331 : goodr 4331 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4337 : goodr 4337 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_4340 : goodr 4340 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_4403 : goodr 4403 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_4412 : goodr 4412 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4419 : goodr 4419 := prer (by decide) g_13356
set_option maxRecDepth 100000 in
lemma g_4421 : goodr 4421 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4427 : goodr 4427 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_4430 : goodr 4430 := prer (by decide) g_4477
set_option maxRecDepth 100000 in
lemma g_4502 : goodr 4502 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4509 : goodr 4509 := prer (by decide) g_13356
set_option maxRecDepth 100000 in
lemma g_4511 : goodr 4511 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4517 : goodr 4517 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_4601 : goodr 4601 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4607 : goodr 4607 := prer (by decide) g_11167
set_option maxRecDepth 100000 in
lemma g_4691 : goodr 4691 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4698 : goodr 4698 := prer (by decide) g_12366
set_option maxRecDepth 100000 in
lemma g_4781 : goodr 4781 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4788 : goodr 4788 := prer (by decide) g_12366
set_option maxRecDepth 100000 in
lemma g_4871 : goodr 4871 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4878 : goodr 4878 := prer (by decide) g_12366
set_option maxRecDepth 100000 in
lemma g_4961 : goodr 4961 := prer (by decide) g_5566
set_option maxRecDepth 100000 in
lemma g_4968 : goodr 4968 := prer (by decide) g_12366
set_option maxRecDepth 100000 in
lemma g_3333488 : goodr 3333488 := prer (by decide) g_11122678
set_option maxRecDepth 100000 in
lemma g_5566666 : goodr 5566666 := prer (by decide) g_11222333
set_option maxRecDepth 100000 in
lemma g_1112227 : goodr 1112227 := prer (by decide) g_3333488
set_option maxRecDepth 100000 in
lemma g_289 : goodr 289 := prer (by decide) g_1127
set_option maxRecDepth 100000 in
lemma g_1233899 : goodr 1233899 := prer (by decide) g_1112227
set_option maxRecDepth 100000 in
lemma g_2333333 : goodr 2333333 := prer (by decide) g_5566666
set_option maxRecDepth 100000 in
lemma g_111112789 : goodr 111112789 := prer (by decide) g_1233899
set_option maxRecDepth 100000 in
lemma g_1111222 : goodr 1111222 := prer (by decide) g_2333333
set_option maxRecDepth 100000 in
lemma g_555566 : goodr 555566 := prer (by decide) g_1111222
set_option maxRecDepth 100000 in
lemma g_113344 : goodr 113344 := prer (by decide) g_555566
set_option maxRecDepth 100000 in
lemma g_167 : goodr 167 := prer (by decide) g_289
set_option maxRecDepth 100000 in
lemma g_266 : goodr 266 := prer (by decide) g_289
set_option maxRecDepth 100000 in
lemma g_1069 : goodr 1069 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1159 : goodr 1159 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1195 : goodr 1195 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1249 : goodr 1249 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1285 : goodr 1285 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1339 : goodr 1339 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1375 : goodr 1375 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1429 : goodr 1429 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1465 : goodr 1465 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1519 : goodr 1519 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1555 : goodr 1555 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1609 : goodr 1609 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1645 : goodr 1645 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1735 : goodr 1735 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1825 : goodr 1825 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1915 : goodr 1915 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2068 : goodr 2068 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2158 : goodr 2158 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2194 : goodr 2194 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2248 : goodr 2248 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2284 : goodr 2284 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2338 : goodr 2338 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2374 : goodr 2374 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2428 : goodr 2428 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2464 : goodr 2464 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2518 : goodr 2518 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2554 : goodr 2554 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2608 : goodr 2608 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2644 : goodr 2644 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2734 : goodr 2734 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2824 : goodr 2824 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_2914 : goodr 2914 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3067 : goodr 3067 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3157 : goodr 3157 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3193 : goodr 3193 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3247 : goodr 3247 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3283 : goodr 3283 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3337 : goodr 3337 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3373 : goodr 3373 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3427 : goodr 3427 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3463 : goodr 3463 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3517 : goodr 3517 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3553 : goodr 3553 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3607 : goodr 3607 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3643 : goodr 3643 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3733 : goodr 3733 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3823 : goodr 3823 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_3913 : goodr 3913 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_134999 : goodr 134999 := prer (by decide) g_113344
set_option maxRecDepth 100000 in
lemma g_4066 : goodr 4066 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4156 : goodr 4156 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4192 : goodr 4192 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4246 : goodr 4246 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4282 : goodr 4282 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4336 : goodr 4336 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4372 : goodr 4372 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4426 : goodr 4426 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4462 : goodr 4462 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4516 : goodr 4516 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4552 : goodr 4552 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4606 : goodr 4606 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4642 : goodr 4642 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4732 : goodr 4732 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4822 : goodr 4822 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_4912 : goodr 4912 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_1355555666 : goodr 1355555666 := prer (by decide) g_111112789
set_option maxRecDepth 100000 in
lemma g_156779 : goodr 156779 := prer (by decide) g_113344
set_option maxRecDepth 100000 in
lemma g_67999 : goodr 67999 := prer (by decide) g_156779
set_option maxRecDepth 100000 in
lemma g_88 : goodr 88 := prer (by decide) g_167
set_option maxRecDepth 100000 in
lemma g_115 : goodr 115 := prer (by decide) g_266
set_option maxRecDepth 100000 in
lemma g_179 : goodr 179 := prer (by decide) g_115
set_option maxRecDepth 100000 in
lemma g_49999 : goodr 49999 := prer (by decide) g_134999
set_option maxRecDepth 100000 in
lemma g_1007 : goodr 1007 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_2006 : goodr 2006 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_3005 : goodr 3005 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_666668899 : goodr 666668899 := prer (by decide) g_1355555666
set_option maxRecDepth 100000 in
lemma g_4004 : goodr 4004 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_233333366 : goodr 233333366 := prer (by decide) g_666668899
set_option maxRecDepth 100000 in
lemma g_11288 : goodr 11288 := prer (by decide) g_49999
set_option maxRecDepth 100000 in
lemma g_12278 : goodr 12278 := prer (by decide) g_49999
set_option maxRecDepth 100000 in
lemma g_111112225 : goodr 111112225 := prer (by decide) g_233333366
set_option maxRecDepth 100000 in
lemma g_12388 : goodr 12388 := prer (by decide) g_179
set_option maxRecDepth 100000 in
lemma g_222228899 : goodr 222228899 := prer (by decide) g_111112225
set_option maxRecDepth 100000 in
lemma g_13378 : goodr 13378 := prer (by decide) g_179
set_option maxRecDepth 100000 in
lemma g_144455555 : goodr 144455555 := prer (by decide) g_67999
set_option maxRecDepth 100000 in
lemma g_17 : goodr 17 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_44 : goodr 44 := prer (by decide) g_88
set_option maxRecDepth 100000 in
lemma g_139 : goodr 139 := prer (by decide) g_17
set_option maxRecDepth 100000 in
lemma g_1003 : goodr 1003 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_2002 : goodr 2002 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_2899 : goodr 2899 := prer (by decide) g_11288
set_option maxRecDepth 100000 in
lemma g_2989 : goodr 2989 := prer (by decide) g_11288
set_option maxRecDepth 100000 in
lemma g_3001 : goodr 3001 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_3079 : goodr 3079 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_3169 : goodr 3169 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_3259 : goodr 3259 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_3349 : goodr 3349 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_3439 : goodr 3439 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_3529 : goodr 3529 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_3619 : goodr 3619 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_3709 : goodr 3709 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_3898 : goodr 3898 := prer (by decide) g_11288
set_option maxRecDepth 100000 in
lemma g_3899 : goodr 3899 := prer (by decide) g_12388
set_option maxRecDepth 100000 in
lemma g_3988 : goodr 3988 := prer (by decide) g_11288
set_option maxRecDepth 100000 in
lemma g_3989 : goodr 3989 := prer (by decide) g_12388
set_option maxRecDepth 100000 in
lemma g_4000 : goodr 4000 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_4078 : goodr 4078 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_4079 : goodr 4079 := prer (by decide) g_13378
set_option maxRecDepth 100000 in
lemma g_4168 : goodr 4168 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_4169 : goodr 4169 := prer (by decide) g_13378
set_option maxRecDepth 100000 in
lemma g_4258 : goodr 4258 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_4259 : goodr 4259 := prer (by decide) g_13378
set_option maxRecDepth 100000 in
lemma g_4348 : goodr 4348 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_4349 : goodr 4349 := prer (by decide) g_13378
set_option maxRecDepth 100000 in
lemma g_4438 : goodr 4438 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_4439 : goodr 4439 := prer (by decide) g_13378
set_option maxRecDepth 100000 in
lemma g_4528 : goodr 4528 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_4529 : goodr 4529 := prer (by decide) g_13378
set_option maxRecDepth 100000 in
lemma g_4618 : goodr 4618 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_4619 : goodr 4619 := prer (by decide) g_13378
set_option maxRecDepth 100000 in
lemma g_4708 : goodr 4708 := prer (by decide) g_12278
set_option maxRecDepth 100000 in
lemma g_4709 : goodr 4709 := prer (by decide) g_13378
set_option maxRecDepth 100000 in
lemma g_4897 : goodr 4897 := prer (by decide) g_11288
set_option maxRecDepth 100000 in
lemma g_4898 : goodr 4898 := prer (by decide) g_12388
set_option maxRecDepth 100000 in
lemma g_4987 : goodr 4987 := prer (by decide) g_11288
set_option maxRecDepth 100000 in
lemma g_4988 : goodr 4988 := prer (by decide) g_12388
set_option maxRecDepth 100000 in
lemma g_11189 : goodr 11189 := prer (by decide) g_139
set_option maxRecDepth 100000 in
lemma g_111111178 : goodr 111111178 := prer (by decide) g_222228899
set_option maxRecDepth 100000 in
lemma g_1122223339 : goodr 1122223339 := prer (by decide) g_144455555
set_option maxRecDepth 100000 in
lemma g_13 : goodr 13 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_22 : goodr 22 := prer (by decide) g_44
set_option maxRecDepth 100000 in
lemma g_333348899 : goodr 333348899 := prer (by decide) g_1122223339
set_option maxRecDepth 100000 in
lemma g_119 : goodr 119 := prer (by decide) g_13
set_option maxRecDepth 100000 in
lemma g_1001 : goodr 1001 := prer (by decide) g_22
set_option maxRecDepth 100000 in
lemma g_1198 : goodr 1198 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_1288 : goodr 1288 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_1378 : goodr 1378 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_1468 : goodr 1468 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_1558 : goodr 1558 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_1648 : goodr 1648 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_1738 : goodr 1738 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_1828 : goodr 1828 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_1918 : goodr 1918 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_2000 : goodr 2000 := prer (by decide) g_22
set_option maxRecDepth 100000 in
lemma g_2089 : goodr 2089 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_2179 : goodr 2179 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_2197 : goodr 2197 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_2269 : goodr 2269 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_2287 : goodr 2287 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_2359 : goodr 2359 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_2377 : goodr 2377 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_2449 : goodr 2449 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_2467 : goodr 2467 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_2539 : goodr 2539 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_2557 : goodr 2557 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_2629 : goodr 2629 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_2647 : goodr 2647 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_2719 : goodr 2719 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_2737 : goodr 2737 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_2809 : goodr 2809 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_2827 : goodr 2827 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_2917 : goodr 2917 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_3088 : goodr 3088 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_3178 : goodr 3178 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_3196 : goodr 3196 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_3268 : goodr 3268 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_3286 : goodr 3286 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_3358 : goodr 3358 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_3376 : goodr 3376 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_3448 : goodr 3448 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_3466 : goodr 3466 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_3538 : goodr 3538 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_3556 : goodr 3556 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_3628 : goodr 3628 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_3646 : goodr 3646 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_3718 : goodr 3718 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_3736 : goodr 3736 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_3808 : goodr 3808 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_3826 : goodr 3826 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_3916 : goodr 3916 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_4087 : goodr 4087 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_4177 : goodr 4177 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_4195 : goodr 4195 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_4267 : goodr 4267 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_4285 : goodr 4285 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_4357 : goodr 4357 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_4375 : goodr 4375 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_4447 : goodr 4447 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_4465 : goodr 4465 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_4537 : goodr 4537 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_4555 : goodr 4555 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_4627 : goodr 4627 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_4645 : goodr 4645 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_4717 : goodr 4717 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_4735 : goodr 4735 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_4807 : goodr 4807 := prer (by decide) g_11189
set_option maxRecDepth 100000 in
lemma g_4825 : goodr 4825 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_4915 : goodr 4915 := prer (by decide) g_119
set_option maxRecDepth 100000 in
lemma g_111122278 : goodr 111122278 := prer (by decide) g_333348899
set_option maxRecDepth 100000 in
lemma g_1455555566 : goodr 1455555566 := prer (by decide) g_111111178
set_option maxRecDepth 100000 in
lemma g_667777888 : goodr 667777888 := prer (by decide) g_1455555566
set_option maxRecDepth 100000 in
lemma g_11 : goodr 11 := prer (by decide) g_22
set_option maxRecDepth 100000 in
lemma g_19 : goodr 19 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_55 : goodr 55 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_149 : goodr 149 := prer (by decide) g_19
set_option maxRecDepth 100000 in
lemma g_178 : goodr 178 := prer (by decide) g_149
set_option maxRecDepth 100000 in
lemma g_1004 : goodr 1004 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_1009 : goodr 1009 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1079 : goodr 1079 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1099 : goodr 1099 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1169 : goodr 1169 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1189 : goodr 1189 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1196 : goodr 1196 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1259 : goodr 1259 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1279 : goodr 1279 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1286 : goodr 1286 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1349 : goodr 1349 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1369 : goodr 1369 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1376 : goodr 1376 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1439 : goodr 1439 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1459 : goodr 1459 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1466 : goodr 1466 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1498 : goodr 1498 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_1529 : goodr 1529 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1549 : goodr 1549 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1556 : goodr 1556 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1588 : goodr 1588 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_1598 : goodr 1598 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_1619 : goodr 1619 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1639 : goodr 1639 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1646 : goodr 1646 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1678 : goodr 1678 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_1688 : goodr 1688 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_1709 : goodr 1709 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1729 : goodr 1729 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1736 : goodr 1736 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1768 : goodr 1768 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_1778 : goodr 1778 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_1819 : goodr 1819 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1826 : goodr 1826 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1858 : goodr 1858 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_1868 : goodr 1868 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_1909 : goodr 1909 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_1916 : goodr 1916 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_1948 : goodr 1948 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_1958 : goodr 1958 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_2003 : goodr 2003 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_2008 : goodr 2008 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_2078 : goodr 2078 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2098 : goodr 2098 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_2168 : goodr 2168 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2188 : goodr 2188 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_2195 : goodr 2195 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2258 : goodr 2258 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2278 : goodr 2278 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_2285 : goodr 2285 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2348 : goodr 2348 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2368 : goodr 2368 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_2375 : goodr 2375 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2438 : goodr 2438 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2458 : goodr 2458 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_2465 : goodr 2465 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2497 : goodr 2497 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_2528 : goodr 2528 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2548 : goodr 2548 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_2555 : goodr 2555 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2587 : goodr 2587 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_2597 : goodr 2597 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_2618 : goodr 2618 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2638 : goodr 2638 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_2645 : goodr 2645 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2677 : goodr 2677 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_2687 : goodr 2687 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_2708 : goodr 2708 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2728 : goodr 2728 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_2735 : goodr 2735 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2767 : goodr 2767 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_2777 : goodr 2777 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_2818 : goodr 2818 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_2825 : goodr 2825 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2857 : goodr 2857 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_2867 : goodr 2867 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_2908 : goodr 2908 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_2915 : goodr 2915 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_2947 : goodr 2947 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_2957 : goodr 2957 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_3002 : goodr 3002 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_3007 : goodr 3007 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_3077 : goodr 3077 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3097 : goodr 3097 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_3167 : goodr 3167 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3187 : goodr 3187 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_3194 : goodr 3194 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3257 : goodr 3257 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3277 : goodr 3277 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_3284 : goodr 3284 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3347 : goodr 3347 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3367 : goodr 3367 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_3374 : goodr 3374 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3437 : goodr 3437 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3457 : goodr 3457 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_3464 : goodr 3464 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3496 : goodr 3496 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_3527 : goodr 3527 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3547 : goodr 3547 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_3554 : goodr 3554 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3586 : goodr 3586 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_3596 : goodr 3596 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_3617 : goodr 3617 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3637 : goodr 3637 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_3644 : goodr 3644 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3676 : goodr 3676 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_3686 : goodr 3686 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_3707 : goodr 3707 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3727 : goodr 3727 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_3734 : goodr 3734 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3766 : goodr 3766 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_3776 : goodr 3776 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_3817 : goodr 3817 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_3824 : goodr 3824 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3856 : goodr 3856 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_3866 : goodr 3866 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_3907 : goodr 3907 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_3914 : goodr 3914 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_3946 : goodr 3946 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_3956 : goodr 3956 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_4001 : goodr 4001 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_4006 : goodr 4006 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_4076 : goodr 4076 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4096 : goodr 4096 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_4166 : goodr 4166 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4186 : goodr 4186 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_4193 : goodr 4193 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4256 : goodr 4256 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4276 : goodr 4276 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_4283 : goodr 4283 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4346 : goodr 4346 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4366 : goodr 4366 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_4373 : goodr 4373 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4436 : goodr 4436 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4456 : goodr 4456 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_4463 : goodr 4463 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4495 : goodr 4495 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_4526 : goodr 4526 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4546 : goodr 4546 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_4553 : goodr 4553 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4585 : goodr 4585 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_4595 : goodr 4595 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_4616 : goodr 4616 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4636 : goodr 4636 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_4643 : goodr 4643 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4675 : goodr 4675 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_4685 : goodr 4685 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_4706 : goodr 4706 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4726 : goodr 4726 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_4733 : goodr 4733 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4765 : goodr 4765 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_4775 : goodr 4775 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_4816 : goodr 4816 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_4823 : goodr 4823 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4855 : goodr 4855 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_4865 : goodr 4865 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_4906 : goodr 4906 := prer (by decide) g_11
set_option maxRecDepth 100000 in
lemma g_4913 : goodr 4913 := prer (by decide) g_178
set_option maxRecDepth 100000 in
lemma g_4945 : goodr 4945 := prer (by decide) g_1349
set_option maxRecDepth 100000 in
lemma g_4955 : goodr 4955 := prer (by decide) g_1459
set_option maxRecDepth 100000 in
lemma g_5000 : goodr 5000 := prer (by decide) g_55
set_option maxRecDepth 100000 in
lemma g_233444444 : goodr 233444444 := prer (by decide) g_667777888
set_option maxRecDepth 100000 in
lemma g_155555666 : goodr 155555666 := prer (by decide) g_111122278
set_option maxRecDepth 100000 in
lemma g_111112333 : goodr 111112333 := prer (by decide) g_233444444
set_option maxRecDepth 100000 in
lemma g_13349 : goodr 13349 := prer (by decide) g_1678
set_option maxRecDepth 100000 in
lemma g_679 : goodr 679 := prer (by decide) g_1556
set_option maxRecDepth 100000 in
lemma g_77777788 : goodr 77777788 := prer (by decide) g_155555666
set_option maxRecDepth 100000 in
lemma g_34555589 : goodr 34555589 := prer (by decide) g_111112333
set_option maxRecDepth 100000 in
lemma g_26677 : goodr 26677 := prer (by decide) g_13349
set_option maxRecDepth 100000 in
lemma g_11156 : goodr 11156 := prer (by decide) g_26677
set_option maxRecDepth 100000 in
lemma g_13334447 : goodr 13334447 := prer (by decide) g_77777788
set_option maxRecDepth 100000 in
lemma g_14555 : goodr 14555 := prer (by decide) g_679
set_option maxRecDepth 100000 in
lemma g_16777777 : goodr 16777777 := prer (by decide) g_34555589
set_option maxRecDepth 100000 in
lemma g_2059 : goodr 2059 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_2149 : goodr 2149 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_2239 : goodr 2239 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_2329 : goodr 2329 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_2419 : goodr 2419 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_2509 : goodr 2509 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_3058 : goodr 3058 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_3148 : goodr 3148 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_3238 : goodr 3238 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_3328 : goodr 3328 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_3418 : goodr 3418 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_3508 : goodr 3508 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_4057 : goodr 4057 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_4147 : goodr 4147 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_4237 : goodr 4237 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_4327 : goodr 4327 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_4417 : goodr 4417 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_4507 : goodr 4507 := prer (by decide) g_11156
set_option maxRecDepth 100000 in
lemma g_5599 : goodr 5599 := prer (by decide) g_14555
set_option maxRecDepth 100000 in
lemma g_5689 : goodr 5689 := prer (by decide) g_14555
set_option maxRecDepth 100000 in
lemma g_6688 : goodr 6688 := prer (by decide) g_14555
set_option maxRecDepth 100000 in
lemma g_6778 : goodr 6778 := prer (by decide) g_14555
set_option maxRecDepth 100000 in
lemma g_7777 : goodr 7777 := prer (by decide) g_14555
set_option maxRecDepth 100000 in
lemma g_8888888 : goodr 8888888 := prer (by decide) g_16777777
set_option maxRecDepth 100000 in
lemma g_4448899 : goodr 4448899 := prer (by decide) g_13334447
set_option maxRecDepth 100000 in
lemma g_1058 : goodr 1058 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1067 : goodr 1067 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1076 : goodr 1076 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_1085 : goodr 1085 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1094 : goodr 1094 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1148 : goodr 1148 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1157 : goodr 1157 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1166 : goodr 1166 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_1175 : goodr 1175 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1184 : goodr 1184 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1238 : goodr 1238 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1240 : goodr 1240 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_1247 : goodr 1247 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1256 : goodr 1256 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_1265 : goodr 1265 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1274 : goodr 1274 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1294 : goodr 1294 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_1328 : goodr 1328 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1330 : goodr 1330 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_1337 : goodr 1337 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1346 : goodr 1346 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_1355 : goodr 1355 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1364 : goodr 1364 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1384 : goodr 1384 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_1418 : goodr 1418 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1420 : goodr 1420 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_1427 : goodr 1427 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1436 : goodr 1436 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_1445 : goodr 1445 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1454 : goodr 1454 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1474 : goodr 1474 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_1508 : goodr 1508 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1510 : goodr 1510 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_1517 : goodr 1517 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1526 : goodr 1526 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_1535 : goodr 1535 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1544 : goodr 1544 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1564 : goodr 1564 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_1600 : goodr 1600 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_1607 : goodr 1607 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1616 : goodr 1616 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_1625 : goodr 1625 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1634 : goodr 1634 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1654 : goodr 1654 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_1690 : goodr 1690 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_1697 : goodr 1697 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_1699 : goodr 1699 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_1706 : goodr 1706 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_1715 : goodr 1715 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1724 : goodr 1724 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1744 : goodr 1744 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_1780 : goodr 1780 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_1787 : goodr 1787 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_1789 : goodr 1789 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_1796 : goodr 1796 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_1805 : goodr 1805 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_1814 : goodr 1814 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1834 : goodr 1834 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_1870 : goodr 1870 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_1877 : goodr 1877 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_1879 : goodr 1879 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_1886 : goodr 1886 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_1895 : goodr 1895 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_1898 : goodr 1898 := prer (by decide) g_1789
set_option maxRecDepth 100000 in
lemma g_1904 : goodr 1904 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_1924 : goodr 1924 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_1960 : goodr 1960 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_1967 : goodr 1967 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_1969 : goodr 1969 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_1976 : goodr 1976 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_1985 : goodr 1985 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_1988 : goodr 1988 := prer (by decide) g_1789
set_option maxRecDepth 100000 in
lemma g_1994 : goodr 1994 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_2014 : goodr 2014 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_2057 : goodr 2057 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2066 : goodr 2066 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2075 : goodr 2075 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_2084 : goodr 2084 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2093 : goodr 2093 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2104 : goodr 2104 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_2147 : goodr 2147 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2156 : goodr 2156 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2165 : goodr 2165 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_2174 : goodr 2174 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2183 : goodr 2183 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2237 : goodr 2237 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2246 : goodr 2246 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2255 : goodr 2255 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_2264 : goodr 2264 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2273 : goodr 2273 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2293 : goodr 2293 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_2320 : goodr 2320 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_2327 : goodr 2327 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2336 : goodr 2336 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2345 : goodr 2345 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_2354 : goodr 2354 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2363 : goodr 2363 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2383 : goodr 2383 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_2392 : goodr 2392 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_2410 : goodr 2410 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_2417 : goodr 2417 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2426 : goodr 2426 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2435 : goodr 2435 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_2444 : goodr 2444 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2453 : goodr 2453 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2473 : goodr 2473 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_2482 : goodr 2482 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_2500 : goodr 2500 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_2507 : goodr 2507 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2516 : goodr 2516 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2525 : goodr 2525 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_2534 : goodr 2534 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2543 : goodr 2543 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2563 : goodr 2563 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_2572 : goodr 2572 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_2590 : goodr 2590 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_2606 : goodr 2606 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2615 : goodr 2615 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_2624 : goodr 2624 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2633 : goodr 2633 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2653 : goodr 2653 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_2662 : goodr 2662 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_2680 : goodr 2680 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_2696 : goodr 2696 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_2698 : goodr 2698 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_2705 : goodr 2705 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_2714 : goodr 2714 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2723 : goodr 2723 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2743 : goodr 2743 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_2752 : goodr 2752 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_2770 : goodr 2770 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_2786 : goodr 2786 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_2788 : goodr 2788 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_2795 : goodr 2795 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_2804 : goodr 2804 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_2813 : goodr 2813 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2833 : goodr 2833 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_2842 : goodr 2842 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_2860 : goodr 2860 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_2876 : goodr 2876 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_2878 : goodr 2878 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_2885 : goodr 2885 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_2894 : goodr 2894 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_2897 : goodr 2897 := prer (by decide) g_1789
set_option maxRecDepth 100000 in
lemma g_2903 : goodr 2903 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_2923 : goodr 2923 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_2932 : goodr 2932 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_2950 : goodr 2950 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_2966 : goodr 2966 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_2968 : goodr 2968 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_2975 : goodr 2975 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_2984 : goodr 2984 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_2987 : goodr 2987 := prer (by decide) g_1789
set_option maxRecDepth 100000 in
lemma g_2993 : goodr 2993 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_3013 : goodr 3013 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_3022 : goodr 3022 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_3056 : goodr 3056 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3065 : goodr 3065 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3074 : goodr 3074 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_3083 : goodr 3083 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3092 : goodr 3092 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3103 : goodr 3103 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_3112 : goodr 3112 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_3146 : goodr 3146 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3155 : goodr 3155 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3164 : goodr 3164 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_3173 : goodr 3173 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3182 : goodr 3182 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3236 : goodr 3236 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3245 : goodr 3245 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3254 : goodr 3254 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_3263 : goodr 3263 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3272 : goodr 3272 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3292 : goodr 3292 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_3326 : goodr 3326 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3335 : goodr 3335 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3344 : goodr 3344 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_3353 : goodr 3353 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3362 : goodr 3362 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3382 : goodr 3382 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_3391 : goodr 3391 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_3400 : goodr 3400 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3416 : goodr 3416 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3425 : goodr 3425 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3434 : goodr 3434 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_3443 : goodr 3443 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3452 : goodr 3452 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3472 : goodr 3472 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_3481 : goodr 3481 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_3490 : goodr 3490 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3506 : goodr 3506 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3515 : goodr 3515 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3524 : goodr 3524 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_3533 : goodr 3533 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3542 : goodr 3542 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3562 : goodr 3562 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_3571 : goodr 3571 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_3580 : goodr 3580 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3605 : goodr 3605 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3614 : goodr 3614 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_3623 : goodr 3623 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3632 : goodr 3632 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3652 : goodr 3652 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_3661 : goodr 3661 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_3670 : goodr 3670 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3695 : goodr 3695 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_3697 : goodr 3697 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_3704 : goodr 3704 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_3713 : goodr 3713 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3722 : goodr 3722 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3742 : goodr 3742 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_3751 : goodr 3751 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_3760 : goodr 3760 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3785 : goodr 3785 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_3787 : goodr 3787 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_3794 : goodr 3794 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_3803 : goodr 3803 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_3812 : goodr 3812 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3832 : goodr 3832 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_3841 : goodr 3841 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_3850 : goodr 3850 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3875 : goodr 3875 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_3877 : goodr 3877 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_3884 : goodr 3884 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_3893 : goodr 3893 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_3896 : goodr 3896 := prer (by decide) g_1789
set_option maxRecDepth 100000 in
lemma g_3902 : goodr 3902 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_3922 : goodr 3922 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_3931 : goodr 3931 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_3940 : goodr 3940 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3965 : goodr 3965 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_3967 : goodr 3967 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_3974 : goodr 3974 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_3983 : goodr 3983 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_3986 : goodr 3986 := prer (by decide) g_1789
set_option maxRecDepth 100000 in
lemma g_3992 : goodr 3992 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_4012 : goodr 4012 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_4021 : goodr 4021 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_4030 : goodr 4030 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_4055 : goodr 4055 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4064 : goodr 4064 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4073 : goodr 4073 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_4082 : goodr 4082 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4091 : goodr 4091 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4102 : goodr 4102 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_4111 : goodr 4111 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_4120 : goodr 4120 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_4145 : goodr 4145 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4154 : goodr 4154 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4163 : goodr 4163 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_4172 : goodr 4172 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4181 : goodr 4181 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4201 : goodr 4201 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_4210 : goodr 4210 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_4235 : goodr 4235 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4244 : goodr 4244 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4253 : goodr 4253 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_4262 : goodr 4262 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4271 : goodr 4271 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4291 : goodr 4291 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_4300 : goodr 4300 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_4325 : goodr 4325 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4334 : goodr 4334 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4343 : goodr 4343 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_4352 : goodr 4352 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4361 : goodr 4361 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4444444 : goodr 4444444 := prer (by decide) g_8888888
set_option maxRecDepth 100000 in
lemma g_4381 : goodr 4381 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_4390 : goodr 4390 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_4415 : goodr 4415 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4424 : goodr 4424 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4433 : goodr 4433 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_4442 : goodr 4442 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4451 : goodr 4451 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4471 : goodr 4471 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_4480 : goodr 4480 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_4505 : goodr 4505 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4514 : goodr 4514 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4523 : goodr 4523 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_4532 : goodr 4532 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4541 : goodr 4541 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4561 : goodr 4561 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_4570 : goodr 4570 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_4604 : goodr 4604 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4613 : goodr 4613 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_4622 : goodr 4622 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4631 : goodr 4631 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4651 : goodr 4651 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_4660 : goodr 4660 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_4694 : goodr 4694 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_4696 : goodr 4696 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_4703 : goodr 4703 := prer (by decide) g_7777
set_option maxRecDepth 100000 in
lemma g_4712 : goodr 4712 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4721 : goodr 4721 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4741 : goodr 4741 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_4750 : goodr 4750 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_4784 : goodr 4784 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_4786 : goodr 4786 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_4793 : goodr 4793 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_4802 : goodr 4802 := prer (by decide) g_6688
set_option maxRecDepth 100000 in
lemma g_4811 : goodr 4811 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4831 : goodr 4831 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_4840 : goodr 4840 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_4874 : goodr 4874 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_4876 : goodr 4876 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_4883 : goodr 4883 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_4892 : goodr 4892 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_4895 : goodr 4895 := prer (by decide) g_1789
set_option maxRecDepth 100000 in
lemma g_4901 : goodr 4901 := prer (by decide) g_5599
set_option maxRecDepth 100000 in
lemma g_4921 : goodr 4921 := prer (by decide) g_1256
set_option maxRecDepth 100000 in
lemma g_4930 : goodr 4930 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_4964 : goodr 4964 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_4966 : goodr 4966 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_4973 : goodr 4973 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_4982 : goodr 4982 := prer (by decide) g_6778
set_option maxRecDepth 100000 in
lemma g_4985 : goodr 4985 := prer (by decide) g_1789
set_option maxRecDepth 100000 in
lemma g_4991 : goodr 4991 := prer (by decide) g_5689
set_option maxRecDepth 100000 in
lemma g_1122278 : goodr 1122278 := prer (by decide) g_4448899
set_option maxRecDepth 100000 in
lemma g_11239 : goodr 11239 := prer (by decide) g_1445
set_option maxRecDepth 100000 in
lemma g_13499 : goodr 13499 := prer (by decide) g_11239
set_option maxRecDepth 100000 in
lemma g_1112333 : goodr 1112333 := prer (by decide) g_4444444
set_option maxRecDepth 100000 in
lemma g_1555666 : goodr 1555666 := prer (by decide) g_1122278
set_option maxRecDepth 100000 in
lemma g_3202 : goodr 3202 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_899 : goodr 899 := prer (by decide) g_1789
set_option maxRecDepth 100000 in
lemma g_1015 : goodr 1015 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_1024 : goodr 1024 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_1033 : goodr 1033 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1042 : goodr 1042 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1051 : goodr 1051 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_1060 : goodr 1060 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_1105 : goodr 1105 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_1114 : goodr 1114 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_1123 : goodr 1123 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1132 : goodr 1132 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1141 : goodr 1141 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_1150 : goodr 1150 := prer (by decide) g_1166
set_option maxRecDepth 100000 in
lemma g_1204 : goodr 1204 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_1213 : goodr 1213 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1222 : goodr 1222 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1231 : goodr 1231 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_1303 : goodr 1303 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1312 : goodr 1312 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1321 : goodr 1321 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_1393 : goodr 1393 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_1402 : goodr 1402 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1411 : goodr 1411 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_1483 : goodr 1483 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_1492 : goodr 1492 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1501 : goodr 1501 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_1573 : goodr 1573 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_1582 : goodr 1582 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1591 : goodr 1591 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_1663 : goodr 1663 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_1672 : goodr 1672 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1681 : goodr 1681 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_1753 : goodr 1753 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_1762 : goodr 1762 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1771 : goodr 1771 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_1843 : goodr 1843 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_1852 : goodr 1852 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1861 : goodr 1861 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_1933 : goodr 1933 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_1942 : goodr 1942 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_1951 : goodr 1951 := prer (by decide) g_2345
set_option maxRecDepth 100000 in
lemma g_2023 : goodr 2023 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_2032 : goodr 2032 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_345589 : goodr 345589 := prer (by decide) g_1112333
set_option maxRecDepth 100000 in
lemma g_2041 : goodr 2041 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_2050 : goodr 2050 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_2113 : goodr 2113 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_2122 : goodr 2122 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_2131 : goodr 2131 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_2140 : goodr 2140 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_2203 : goodr 2203 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_2212 : goodr 2212 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_2221 : goodr 2221 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_2230 : goodr 2230 := prer (by decide) g_2255
set_option maxRecDepth 100000 in
lemma g_2302 : goodr 2302 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_2311 : goodr 2311 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_2401 : goodr 2401 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_2491 : goodr 2491 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_2581 : goodr 2581 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_2671 : goodr 2671 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_2761 : goodr 2761 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_2851 : goodr 2851 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_2941 : goodr 2941 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3031 : goodr 3031 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3040 : goodr 3040 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3121 : goodr 3121 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3130 : goodr 3130 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3211 : goodr 3211 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3220 : goodr 3220 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3301 : goodr 3301 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_3310 : goodr 3310 := prer (by decide) g_3344
set_option maxRecDepth 100000 in
lemma g_167777 : goodr 167777 := prer (by decide) g_345589
set_option maxRecDepth 100000 in
lemma g_4999 : goodr 4999 := prer (by decide) g_13499
set_option maxRecDepth 100000 in
lemma g_88888 : goodr 88888 := prer (by decide) g_167777
set_option maxRecDepth 100000 in
lemma g_777788 : goodr 777788 := prer (by decide) g_1555666
set_option maxRecDepth 100000 in
lemma g_44444 : goodr 44444 := prer (by decide) g_88888
set_option maxRecDepth 100000 in
lemma g_12223 : goodr 12223 := prer (by decide) g_44444
set_option maxRecDepth 100000 in
lemma g_77899 : goodr 77899 := prer (by decide) g_167777
set_option maxRecDepth 100000 in
lemma g_13466 : goodr 13466 := prer (by decide) g_77899
set_option maxRecDepth 100000 in
lemma g_13477 : goodr 13477 := prer (by decide) g_899
set_option maxRecDepth 100000 in
lemma g_3029 : goodr 3029 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_3119 : goodr 3119 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_3209 : goodr 3209 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_3299 : goodr 3299 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_3389 : goodr 3389 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_3479 : goodr 3479 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_3569 : goodr 3569 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_3659 : goodr 3659 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_3749 : goodr 3749 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_3839 : goodr 3839 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_3929 : goodr 3929 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_4028 : goodr 4028 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_4118 : goodr 4118 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_4208 : goodr 4208 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_4298 : goodr 4298 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_4388 : goodr 4388 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_4478 : goodr 4478 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_4568 : goodr 4568 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_4658 : goodr 4658 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_4699 : goodr 4699 := prer (by decide) g_13466
set_option maxRecDepth 100000 in
lemma g_4748 : goodr 4748 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_4789 : goodr 4789 := prer (by decide) g_13466
set_option maxRecDepth 100000 in
lemma g_4799 : goodr 4799 := prer (by decide) g_13477
set_option maxRecDepth 100000 in
lemma g_4838 : goodr 4838 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_4879 : goodr 4879 := prer (by decide) g_13466
set_option maxRecDepth 100000 in
lemma g_4889 : goodr 4889 := prer (by decide) g_13477
set_option maxRecDepth 100000 in
lemma g_4928 : goodr 4928 := prer (by decide) g_12223
set_option maxRecDepth 100000 in
lemma g_4969 : goodr 4969 := prer (by decide) g_13466
set_option maxRecDepth 100000 in
lemma g_4979 : goodr 4979 := prer (by decide) g_13477
set_option maxRecDepth 100000 in
lemma g_334444 : goodr 334444 := prer (by decide) g_777788
set_option maxRecDepth 100000 in
lemma g_24455 : goodr 24455 := prer (by decide) g_77899
set_option maxRecDepth 100000 in
lemma g_11134 : goodr 11134 := prer (by decide) g_24455
set_option maxRecDepth 100000 in
lemma g_11233 : goodr 11233 := prer (by decide) g_44444
set_option maxRecDepth 100000 in
lemma g_112223 : goodr 112223 := prer (by decide) g_334444
set_option maxRecDepth 100000 in
lemma g_2039 : goodr 2039 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_2129 : goodr 2129 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_2219 : goodr 2219 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_2309 : goodr 2309 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_2399 : goodr 2399 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_2489 : goodr 2489 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_2579 : goodr 2579 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_2669 : goodr 2669 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_2759 : goodr 2759 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_2849 : goodr 2849 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_2939 : goodr 2939 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_3038 : goodr 3038 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_3128 : goodr 3128 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_3218 : goodr 3218 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_3308 : goodr 3308 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_3398 : goodr 3398 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_3488 : goodr 3488 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_3578 : goodr 3578 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_3668 : goodr 3668 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_3758 : goodr 3758 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_3848 : goodr 3848 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_3938 : goodr 3938 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_4019 : goodr 4019 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_4037 : goodr 4037 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_4109 : goodr 4109 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_4127 : goodr 4127 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_4199 : goodr 4199 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_4217 : goodr 4217 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_4289 : goodr 4289 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_4307 : goodr 4307 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_4379 : goodr 4379 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_4397 : goodr 4397 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_4469 : goodr 4469 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_4559 : goodr 4559 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_4577 : goodr 4577 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_4649 : goodr 4649 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_4667 : goodr 4667 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_4739 : goodr 4739 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_4757 : goodr 4757 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_4829 : goodr 4829 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_4847 : goodr 4847 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_4919 : goodr 4919 := prer (by decide) g_11134
set_option maxRecDepth 100000 in
lemma g_4937 : goodr 4937 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_4487 : goodr 4487 := prer (by decide) g_11233
set_option maxRecDepth 100000 in
lemma g_55666 : goodr 55666 := prer (by decide) g_112223
set_option maxRecDepth 100000 in
lemma g_12344 : goodr 12344 := prer (by decide) g_55666
set_option maxRecDepth 100000 in
lemma g_13334 : goodr 13334 := prer (by decide) g_55666
set_option maxRecDepth 100000 in
lemma g_3499 : goodr 3499 := prer (by decide) g_12344
set_option maxRecDepth 100000 in
lemma g_3589 : goodr 3589 := prer (by decide) g_12344
set_option maxRecDepth 100000 in
lemma g_3679 : goodr 3679 := prer (by decide) g_12344
set_option maxRecDepth 100000 in
lemma g_3769 : goodr 3769 := prer (by decide) g_12344
set_option maxRecDepth 100000 in
lemma g_3859 : goodr 3859 := prer (by decide) g_12344
set_option maxRecDepth 100000 in
lemma g_3949 : goodr 3949 := prer (by decide) g_12344
set_option maxRecDepth 100000 in
lemma g_4039 : goodr 4039 := prer (by decide) g_13334
set_option maxRecDepth 100000 in
lemma g_4129 : goodr 4129 := prer (by decide) g_13334
set_option maxRecDepth 100000 in
lemma g_4219 : goodr 4219 := prer (by decide) g_13334
set_option maxRecDepth 100000 in
lemma g_4309 : goodr 4309 := prer (by decide) g_13334
set_option maxRecDepth 100000 in
lemma g_4399 : goodr 4399 := prer (by decide) g_13334
set_option maxRecDepth 100000 in
lemma g_4489 : goodr 4489 := prer (by decide) g_13334
set_option maxRecDepth 100000 in
lemma g_4498 : goodr 4498 := prer (by decide) g_12344
set_option maxRecDepth 100000 in
lemma g_4579 : goodr 4579 := prer (by decide) g_13334
set_option maxRecDepth 100000 in
lemma g_4588 : goodr 4588 := prer (by decide) g_12344
set_option maxRecDepth 100000 in
lemma g_4669 : goodr 4669 := prer (by decide) g_13334
set_option maxRecDepth 100000 in
lemma g_4678 : goodr 4678 := prer (by decide) g_12344
set_option maxRecDepth 100000 in
lemma g_4759 : goodr 4759 := prer (by decide) g_13334
set_option maxRecDepth 100000 in
lemma g_4768 : goodr 4768 := prer (by decide) g_12344
set_option maxRecDepth 100000 in
lemma g_4849 : goodr 4849 := prer (by decide) g_13334
set_option maxRecDepth 100000 in
lemma g_4858 : goodr 4858 := prer (by decide) g_12344
set_option maxRecDepth 100000 in
lemma g_4939 : goodr 4939 := prer (by decide) g_13334
set_option maxRecDepth 100000 in
lemma g_4948 : goodr 4948 := prer (by decide) g_12344

set_option maxRecDepth 100000 in
lemma core_1 : ∀ k : ℕ, 1 ≤ k → k ≤ 1000 → goodr (k + 1000)
  | 0, h1, _ => by omega
  | 1, _, _ => g_1001
  | 2, _, _ => g_1002
  | 3, _, _ => g_1003
  | 4, _, _ => g_1004
  | 5, _, _ => g_1005
  | 6, _, _ => g_1006
  | 7, _, _ => g_1007
  | 8, _, _ => g_1008
  | 9, _, _ => g_1009
  | 10, _, _ => g_1010
  | 11, _, _ => g_1011
  | 12, _, _ => g_1012
  | 13, _, _ => g_1013
  | 14, _, _ => g_1014
  | 15, _, _ => g_1015
  | 16, _, _ => g_1016
  | 17, _, _ => g_1017
  | 18, _, _ => g_1018
  | 19, _, _ => g_1019
  | 20, _, _ => g_1020
  | 21, _, _ => g_1021
  | 22, _, _ => g_1022
  | 23, _, _ => g_1023
  | 24, _, _ => g_1024
  | 25, _, _ => g_1025
  | 26, _, _ => g_1026
  | 27, _, _ => g_1027
  | 28, _, _ => g_1028
  | 29, _, _ => g_1029
  | 30, _, _ => g_1030
  | 31, _, _ => g_1031
  | 32, _, _ => g_1032
  | 33, _, _ => g_1033
  | 34, _, _ => g_1034
  | 35, _, _ => g_1035
  | 36, _, _ => g_1036
  | 37, _, _ => g_1037
  | 38, _, _ => g_1038
  | 39, _, _ => g_1039
  | 40, _, _ => g_1040
  | 41, _, _ => g_1041
  | 42, _, _ => g_1042
  | 43, _, _ => g_1043
  | 44, _, _ => g_1044
  | 45, _, _ => g_1045
  | 46, _, _ => g_1046
  | 47, _, _ => g_1047
  | 48, _, _ => g_1048
  | 49, _, _ => g_1049
  | 50, _, _ => g_1050
  | 51, _, _ => g_1051
  | 52, _, _ => g_1052
  | 53, _, _ => g_1053
  | 54, _, _ => g_1054
  | 55, _, _ => g_1055
  | 56, _, _ => g_1056
  | 57, _, _ => g_1057
  | 58, _, _ => g_1058
  | 59, _, _ => g_1059
  | 60, _, _ => g_1060
  | 61, _, _ => g_1061
  | 62, _, _ => g_1062
  | 63, _, _ => g_1063
  | 64, _, _ => g_1064
  | 65, _, _ => g_1065
  | 66, _, _ => g_1066
  | 67, _, _ => g_1067
  | 68, _, _ => g_1068
  | 69, _, _ => g_1069
  | 70, _, _ => g_1070
  | 71, _, _ => g_1071
  | 72, _, _ => g_1072
  | 73, _, _ => g_1073
  | 74, _, _ => g_1074
  | 75, _, _ => g_1075
  | 76, _, _ => g_1076
  | 77, _, _ => g_1077
  | 78, _, _ => g_1078
  | 79, _, _ => g_1079
  | 80, _, _ => g_1080
  | 81, _, _ => g_1081
  | 82, _, _ => g_1082
  | 83, _, _ => g_1083
  | 84, _, _ => g_1084
  | 85, _, _ => g_1085
  | 86, _, _ => g_1086
  | 87, _, _ => g_1087
  | 88, _, _ => g_1088
  | 89, _, _ => g_1089
  | 90, _, _ => g_1090
  | 91, _, _ => g_1091
  | 92, _, _ => g_1092
  | 93, _, _ => g_1093
  | 94, _, _ => g_1094
  | 95, _, _ => g_1095
  | 96, _, _ => g_1096
  | 97, _, _ => g_1097
  | 98, _, _ => g_1098
  | 99, _, _ => g_1099
  | 100, _, _ => g_1100
  | 101, _, _ => g_1101
  | 102, _, _ => g_1102
  | 103, _, _ => g_1103
  | 104, _, _ => g_1104
  | 105, _, _ => g_1105
  | 106, _, _ => g_1106
  | 107, _, _ => g_1107
  | 108, _, _ => g_1108
  | 109, _, _ => g_1109
  | 110, _, _ => g_1110
  | 111, _, _ => g_1111
  | 112, _, _ => g_1112
  | 113, _, _ => g_1113
  | 114, _, _ => g_1114
  | 115, _, _ => g_1115
  | 116, _, _ => g_1116
  | 117, _, _ => g_1117
  | 118, _, _ => g_1118
  | 119, _, _ => g_1119
  | 120, _, _ => g_1120
  | 121, _, _ => g_1121
  | 122, _, _ => g_1122
  | 123, _, _ => g_1123
  | 124, _, _ => g_1124
  | 125, _, _ => g_1125
  | 126, _, _ => g_1126
  | 127, _, _ => g_1127
  | 128, _, _ => g_1128
  | 129, _, _ => g_1129
  | 130, _, _ => g_1130
  | 131, _, _ => g_1131
  | 132, _, _ => g_1132
  | 133, _, _ => g_1133
  | 134, _, _ => g_1134
  | 135, _, _ => g_1135
  | 136, _, _ => g_1136
  | 137, _, _ => g_1137
  | 138, _, _ => g_1138
  | 139, _, _ => g_1139
  | 140, _, _ => g_1140
  | 141, _, _ => g_1141
  | 142, _, _ => g_1142
  | 143, _, _ => g_1143
  | 144, _, _ => g_1144
  | 145, _, _ => g_1145
  | 146, _, _ => g_1146
  | 147, _, _ => g_1147
  | 148, _, _ => g_1148
  | 149, _, _ => g_1149
  | 150, _, _ => g_1150
  | 151, _, _ => g_1151
  | 152, _, _ => g_1152
  | 153, _, _ => g_1153
  | 154, _, _ => g_1154
  | 155, _, _ => g_1155
  | 156, _, _ => g_1156
  | 157, _, _ => g_1157
  | 158, _, _ => g_1158
  | 159, _, _ => g_1159
  | 160, _, _ => g_1160
  | 161, _, _ => g_1161
  | 162, _, _ => g_1162
  | 163, _, _ => g_1163
  | 164, _, _ => g_1164
  | 165, _, _ => g_1165
  | 166, _, _ => g_1166
  | 167, _, _ => g_1167
  | 168, _, _ => g_1168
  | 169, _, _ => g_1169
  | 170, _, _ => g_1170
  | 171, _, _ => g_1171
  | 172, _, _ => g_1172
  | 173, _, _ => g_1173
  | 174, _, _ => g_1174
  | 175, _, _ => g_1175
  | 176, _, _ => g_1176
  | 177, _, _ => g_1177
  | 178, _, _ => g_1178
  | 179, _, _ => g_1179
  | 180, _, _ => g_1180
  | 181, _, _ => g_1181
  | 182, _, _ => g_1182
  | 183, _, _ => g_1183
  | 184, _, _ => g_1184
  | 185, _, _ => g_1185
  | 186, _, _ => g_1186
  | 187, _, _ => g_1187
  | 188, _, _ => g_1188
  | 189, _, _ => g_1189
  | 190, _, _ => g_1190
  | 191, _, _ => g_1191
  | 192, _, _ => g_1192
  | 193, _, _ => g_1193
  | 194, _, _ => g_1194
  | 195, _, _ => g_1195
  | 196, _, _ => g_1196
  | 197, _, _ => g_1197
  | 198, _, _ => g_1198
  | 199, _, _ => g_1199
  | 200, _, _ => g_1200
  | 201, _, _ => g_1201
  | 202, _, _ => g_1202
  | 203, _, _ => g_1203
  | 204, _, _ => g_1204
  | 205, _, _ => g_1205
  | 206, _, _ => g_1206
  | 207, _, _ => g_1207
  | 208, _, _ => g_1208
  | 209, _, _ => g_1209
  | 210, _, _ => g_1210
  | 211, _, _ => g_1211
  | 212, _, _ => g_1212
  | 213, _, _ => g_1213
  | 214, _, _ => g_1214
  | 215, _, _ => g_1215
  | 216, _, _ => g_1216
  | 217, _, _ => g_1217
  | 218, _, _ => g_1218
  | 219, _, _ => g_1219
  | 220, _, _ => g_1220
  | 221, _, _ => g_1221
  | 222, _, _ => g_1222
  | 223, _, _ => g_1223
  | 224, _, _ => g_1224
  | 225, _, _ => g_1225
  | 226, _, _ => g_1226
  | 227, _, _ => g_1227
  | 228, _, _ => g_1228
  | 229, _, _ => g_1229
  | 230, _, _ => g_1230
  | 231, _, _ => g_1231
  | 232, _, _ => g_1232
  | 233, _, _ => g_1233
  | 234, _, _ => g_1234
  | 235, _, _ => g_1235
  | 236, _, _ => g_1236
  | 237, _, _ => g_1237
  | 238, _, _ => g_1238
  | 239, _, _ => g_1239
  | 240, _, _ => g_1240
  | 241, _, _ => g_1241
  | 242, _, _ => g_1242
  | 243, _, _ => g_1243
  | 244, _, _ => g_1244
  | 245, _, _ => g_1245
  | 246, _, _ => g_1246
  | 247, _, _ => g_1247
  | 248, _, _ => g_1248
  | 249, _, _ => g_1249
  | 250, _, _ => g_1250
  | 251, _, _ => g_1251
  | 252, _, _ => g_1252
  | 253, _, _ => g_1253
  | 254, _, _ => g_1254
  | 255, _, _ => g_1255
  | 256, _, _ => g_1256
  | 257, _, _ => g_1257
  | 258, _, _ => g_1258
  | 259, _, _ => g_1259
  | 260, _, _ => g_1260
  | 261, _, _ => g_1261
  | 262, _, _ => g_1262
  | 263, _, _ => g_1263
  | 264, _, _ => g_1264
  | 265, _, _ => g_1265
  | 266, _, _ => g_1266
  | 267, _, _ => g_1267
  | 268, _, _ => g_1268
  | 269, _, _ => g_1269
  | 270, _, _ => g_1270
  | 271, _, _ => g_1271
  | 272, _, _ => g_1272
  | 273, _, _ => g_1273
  | 274, _, _ => g_1274
  | 275, _, _ => g_1275
  | 276, _, _ => g_1276
  | 277, _, _ => g_1277
  | 278, _, _ => g_1278
  | 279, _, _ => g_1279
  | 280, _, _ => g_1280
  | 281, _, _ => g_1281
  | 282, _, _ => g_1282
  | 283, _, _ => g_1283
  | 284, _, _ => g_1284
  | 285, _, _ => g_1285
  | 286, _, _ => g_1286
  | 287, _, _ => g_1287
  | 288, _, _ => g_1288
  | 289, _, _ => g_1289
  | 290, _, _ => g_1290
  | 291, _, _ => g_1291
  | 292, _, _ => g_1292
  | 293, _, _ => g_1293
  | 294, _, _ => g_1294
  | 295, _, _ => g_1295
  | 296, _, _ => g_1296
  | 297, _, _ => g_1297
  | 298, _, _ => g_1298
  | 299, _, _ => g_1299
  | 300, _, _ => g_1300
  | 301, _, _ => g_1301
  | 302, _, _ => g_1302
  | 303, _, _ => g_1303
  | 304, _, _ => g_1304
  | 305, _, _ => g_1305
  | 306, _, _ => g_1306
  | 307, _, _ => g_1307
  | 308, _, _ => g_1308
  | 309, _, _ => g_1309
  | 310, _, _ => g_1310
  | 311, _, _ => g_1311
  | 312, _, _ => g_1312
  | 313, _, _ => g_1313
  | 314, _, _ => g_1314
  | 315, _, _ => g_1315
  | 316, _, _ => g_1316
  | 317, _, _ => g_1317
  | 318, _, _ => g_1318
  | 319, _, _ => g_1319
  | 320, _, _ => g_1320
  | 321, _, _ => g_1321
  | 322, _, _ => g_1322
  | 323, _, _ => g_1323
  | 324, _, _ => g_1324
  | 325, _, _ => g_1325
  | 326, _, _ => g_1326
  | 327, _, _ => g_1327
  | 328, _, _ => g_1328
  | 329, _, _ => g_1329
  | 330, _, _ => g_1330
  | 331, _, _ => g_1331
  | 332, _, _ => g_1332
  | 333, _, _ => g_1333
  | 334, _, _ => g_1334
  | 335, _, _ => g_1335
  | 336, _, _ => g_1336
  | 337, _, _ => g_1337
  | 338, _, _ => g_1338
  | 339, _, _ => g_1339
  | 340, _, _ => g_1340
  | 341, _, _ => g_1341
  | 342, _, _ => g_1342
  | 343, _, _ => g_1343
  | 344, _, _ => g_1344
  | 345, _, _ => g_1345
  | 346, _, _ => g_1346
  | 347, _, _ => g_1347
  | 348, _, _ => g_1348
  | 349, _, _ => g_1349
  | 350, _, _ => g_1350
  | 351, _, _ => g_1351
  | 352, _, _ => g_1352
  | 353, _, _ => g_1353
  | 354, _, _ => g_1354
  | 355, _, _ => g_1355
  | 356, _, _ => g_1356
  | 357, _, _ => g_1357
  | 358, _, _ => g_1358
  | 359, _, _ => g_1359
  | 360, _, _ => g_1360
  | 361, _, _ => g_1361
  | 362, _, _ => g_1362
  | 363, _, _ => g_1363
  | 364, _, _ => g_1364
  | 365, _, _ => g_1365
  | 366, _, _ => g_1366
  | 367, _, _ => g_1367
  | 368, _, _ => g_1368
  | 369, _, _ => g_1369
  | 370, _, _ => g_1370
  | 371, _, _ => g_1371
  | 372, _, _ => g_1372
  | 373, _, _ => g_1373
  | 374, _, _ => g_1374
  | 375, _, _ => g_1375
  | 376, _, _ => g_1376
  | 377, _, _ => g_1377
  | 378, _, _ => g_1378
  | 379, _, _ => g_1379
  | 380, _, _ => g_1380
  | 381, _, _ => g_1381
  | 382, _, _ => g_1382
  | 383, _, _ => g_1383
  | 384, _, _ => g_1384
  | 385, _, _ => g_1385
  | 386, _, _ => g_1386
  | 387, _, _ => g_1387
  | 388, _, _ => g_1388
  | 389, _, _ => g_1389
  | 390, _, _ => g_1390
  | 391, _, _ => g_1391
  | 392, _, _ => g_1392
  | 393, _, _ => g_1393
  | 394, _, _ => g_1394
  | 395, _, _ => g_1395
  | 396, _, _ => g_1396
  | 397, _, _ => g_1397
  | 398, _, _ => g_1398
  | 399, _, _ => g_1399
  | 400, _, _ => g_1400
  | 401, _, _ => g_1401
  | 402, _, _ => g_1402
  | 403, _, _ => g_1403
  | 404, _, _ => g_1404
  | 405, _, _ => g_1405
  | 406, _, _ => g_1406
  | 407, _, _ => g_1407
  | 408, _, _ => g_1408
  | 409, _, _ => g_1409
  | 410, _, _ => g_1410
  | 411, _, _ => g_1411
  | 412, _, _ => g_1412
  | 413, _, _ => g_1413
  | 414, _, _ => g_1414
  | 415, _, _ => g_1415
  | 416, _, _ => g_1416
  | 417, _, _ => g_1417
  | 418, _, _ => g_1418
  | 419, _, _ => g_1419
  | 420, _, _ => g_1420
  | 421, _, _ => g_1421
  | 422, _, _ => g_1422
  | 423, _, _ => g_1423
  | 424, _, _ => g_1424
  | 425, _, _ => g_1425
  | 426, _, _ => g_1426
  | 427, _, _ => g_1427
  | 428, _, _ => g_1428
  | 429, _, _ => g_1429
  | 430, _, _ => g_1430
  | 431, _, _ => g_1431
  | 432, _, _ => g_1432
  | 433, _, _ => g_1433
  | 434, _, _ => g_1434
  | 435, _, _ => g_1435
  | 436, _, _ => g_1436
  | 437, _, _ => g_1437
  | 438, _, _ => g_1438
  | 439, _, _ => g_1439
  | 440, _, _ => g_1440
  | 441, _, _ => g_1441
  | 442, _, _ => g_1442
  | 443, _, _ => g_1443
  | 444, _, _ => g_1444
  | 445, _, _ => g_1445
  | 446, _, _ => g_1446
  | 447, _, _ => g_1447
  | 448, _, _ => g_1448
  | 449, _, _ => g_1449
  | 450, _, _ => g_1450
  | 451, _, _ => g_1451
  | 452, _, _ => g_1452
  | 453, _, _ => g_1453
  | 454, _, _ => g_1454
  | 455, _, _ => g_1455
  | 456, _, _ => g_1456
  | 457, _, _ => g_1457
  | 458, _, _ => g_1458
  | 459, _, _ => g_1459
  | 460, _, _ => g_1460
  | 461, _, _ => g_1461
  | 462, _, _ => g_1462
  | 463, _, _ => g_1463
  | 464, _, _ => g_1464
  | 465, _, _ => g_1465
  | 466, _, _ => g_1466
  | 467, _, _ => g_1467
  | 468, _, _ => g_1468
  | 469, _, _ => g_1469
  | 470, _, _ => g_1470
  | 471, _, _ => g_1471
  | 472, _, _ => g_1472
  | 473, _, _ => g_1473
  | 474, _, _ => g_1474
  | 475, _, _ => g_1475
  | 476, _, _ => g_1476
  | 477, _, _ => g_1477
  | 478, _, _ => g_1478
  | 479, _, _ => g_1479
  | 480, _, _ => g_1480
  | 481, _, _ => g_1481
  | 482, _, _ => g_1482
  | 483, _, _ => g_1483
  | 484, _, _ => g_1484
  | 485, _, _ => g_1485
  | 486, _, _ => g_1486
  | 487, _, _ => g_1487
  | 488, _, _ => g_1488
  | 489, _, _ => g_1489
  | 490, _, _ => g_1490
  | 491, _, _ => g_1491
  | 492, _, _ => g_1492
  | 493, _, _ => g_1493
  | 494, _, _ => g_1494
  | 495, _, _ => g_1495
  | 496, _, _ => g_1496
  | 497, _, _ => g_1497
  | 498, _, _ => g_1498
  | 499, _, _ => g_1499
  | 500, _, _ => g_1500
  | 501, _, _ => g_1501
  | 502, _, _ => g_1502
  | 503, _, _ => g_1503
  | 504, _, _ => g_1504
  | 505, _, _ => g_1505
  | 506, _, _ => g_1506
  | 507, _, _ => g_1507
  | 508, _, _ => g_1508
  | 509, _, _ => g_1509
  | 510, _, _ => g_1510
  | 511, _, _ => g_1511
  | 512, _, _ => g_1512
  | 513, _, _ => g_1513
  | 514, _, _ => g_1514
  | 515, _, _ => g_1515
  | 516, _, _ => g_1516
  | 517, _, _ => g_1517
  | 518, _, _ => g_1518
  | 519, _, _ => g_1519
  | 520, _, _ => g_1520
  | 521, _, _ => g_1521
  | 522, _, _ => g_1522
  | 523, _, _ => g_1523
  | 524, _, _ => g_1524
  | 525, _, _ => g_1525
  | 526, _, _ => g_1526
  | 527, _, _ => g_1527
  | 528, _, _ => g_1528
  | 529, _, _ => g_1529
  | 530, _, _ => g_1530
  | 531, _, _ => g_1531
  | 532, _, _ => g_1532
  | 533, _, _ => g_1533
  | 534, _, _ => g_1534
  | 535, _, _ => g_1535
  | 536, _, _ => g_1536
  | 537, _, _ => g_1537
  | 538, _, _ => g_1538
  | 539, _, _ => g_1539
  | 540, _, _ => g_1540
  | 541, _, _ => g_1541
  | 542, _, _ => g_1542
  | 543, _, _ => g_1543
  | 544, _, _ => g_1544
  | 545, _, _ => g_1545
  | 546, _, _ => g_1546
  | 547, _, _ => g_1547
  | 548, _, _ => g_1548
  | 549, _, _ => g_1549
  | 550, _, _ => g_1550
  | 551, _, _ => g_1551
  | 552, _, _ => g_1552
  | 553, _, _ => g_1553
  | 554, _, _ => g_1554
  | 555, _, _ => g_1555
  | 556, _, _ => g_1556
  | 557, _, _ => g_1557
  | 558, _, _ => g_1558
  | 559, _, _ => g_1559
  | 560, _, _ => g_1560
  | 561, _, _ => g_1561
  | 562, _, _ => g_1562
  | 563, _, _ => g_1563
  | 564, _, _ => g_1564
  | 565, _, _ => g_1565
  | 566, _, _ => g_1566
  | 567, _, _ => g_1567
  | 568, _, _ => g_1568
  | 569, _, _ => g_1569
  | 570, _, _ => g_1570
  | 571, _, _ => g_1571
  | 572, _, _ => g_1572
  | 573, _, _ => g_1573
  | 574, _, _ => g_1574
  | 575, _, _ => g_1575
  | 576, _, _ => g_1576
  | 577, _, _ => g_1577
  | 578, _, _ => g_1578
  | 579, _, _ => g_1579
  | 580, _, _ => g_1580
  | 581, _, _ => g_1581
  | 582, _, _ => g_1582
  | 583, _, _ => g_1583
  | 584, _, _ => g_1584
  | 585, _, _ => g_1585
  | 586, _, _ => g_1586
  | 587, _, _ => g_1587
  | 588, _, _ => g_1588
  | 589, _, _ => g_1589
  | 590, _, _ => g_1590
  | 591, _, _ => g_1591
  | 592, _, _ => g_1592
  | 593, _, _ => g_1593
  | 594, _, _ => g_1594
  | 595, _, _ => g_1595
  | 596, _, _ => g_1596
  | 597, _, _ => g_1597
  | 598, _, _ => g_1598
  | 599, _, _ => g_1599
  | 600, _, _ => g_1600
  | 601, _, _ => g_1601
  | 602, _, _ => g_1602
  | 603, _, _ => g_1603
  | 604, _, _ => g_1604
  | 605, _, _ => g_1605
  | 606, _, _ => g_1606
  | 607, _, _ => g_1607
  | 608, _, _ => g_1608
  | 609, _, _ => g_1609
  | 610, _, _ => g_1610
  | 611, _, _ => g_1611
  | 612, _, _ => g_1612
  | 613, _, _ => g_1613
  | 614, _, _ => g_1614
  | 615, _, _ => g_1615
  | 616, _, _ => g_1616
  | 617, _, _ => g_1617
  | 618, _, _ => g_1618
  | 619, _, _ => g_1619
  | 620, _, _ => g_1620
  | 621, _, _ => g_1621
  | 622, _, _ => g_1622
  | 623, _, _ => g_1623
  | 624, _, _ => g_1624
  | 625, _, _ => g_1625
  | 626, _, _ => g_1626
  | 627, _, _ => g_1627
  | 628, _, _ => g_1628
  | 629, _, _ => g_1629
  | 630, _, _ => g_1630
  | 631, _, _ => g_1631
  | 632, _, _ => g_1632
  | 633, _, _ => g_1633
  | 634, _, _ => g_1634
  | 635, _, _ => g_1635
  | 636, _, _ => g_1636
  | 637, _, _ => g_1637
  | 638, _, _ => g_1638
  | 639, _, _ => g_1639
  | 640, _, _ => g_1640
  | 641, _, _ => g_1641
  | 642, _, _ => g_1642
  | 643, _, _ => g_1643
  | 644, _, _ => g_1644
  | 645, _, _ => g_1645
  | 646, _, _ => g_1646
  | 647, _, _ => g_1647
  | 648, _, _ => g_1648
  | 649, _, _ => g_1649
  | 650, _, _ => g_1650
  | 651, _, _ => g_1651
  | 652, _, _ => g_1652
  | 653, _, _ => g_1653
  | 654, _, _ => g_1654
  | 655, _, _ => g_1655
  | 656, _, _ => g_1656
  | 657, _, _ => g_1657
  | 658, _, _ => g_1658
  | 659, _, _ => g_1659
  | 660, _, _ => g_1660
  | 661, _, _ => g_1661
  | 662, _, _ => g_1662
  | 663, _, _ => g_1663
  | 664, _, _ => g_1664
  | 665, _, _ => g_1665
  | 666, _, _ => g_1666
  | 667, _, _ => g_1667
  | 668, _, _ => g_1668
  | 669, _, _ => g_1669
  | 670, _, _ => g_1670
  | 671, _, _ => g_1671
  | 672, _, _ => g_1672
  | 673, _, _ => g_1673
  | 674, _, _ => g_1674
  | 675, _, _ => g_1675
  | 676, _, _ => g_1676
  | 677, _, _ => g_1677
  | 678, _, _ => g_1678
  | 679, _, _ => g_1679
  | 680, _, _ => g_1680
  | 681, _, _ => g_1681
  | 682, _, _ => g_1682
  | 683, _, _ => g_1683
  | 684, _, _ => g_1684
  | 685, _, _ => g_1685
  | 686, _, _ => g_1686
  | 687, _, _ => g_1687
  | 688, _, _ => g_1688
  | 689, _, _ => g_1689
  | 690, _, _ => g_1690
  | 691, _, _ => g_1691
  | 692, _, _ => g_1692
  | 693, _, _ => g_1693
  | 694, _, _ => g_1694
  | 695, _, _ => g_1695
  | 696, _, _ => g_1696
  | 697, _, _ => g_1697
  | 698, _, _ => g_1698
  | 699, _, _ => g_1699
  | 700, _, _ => g_1700
  | 701, _, _ => g_1701
  | 702, _, _ => g_1702
  | 703, _, _ => g_1703
  | 704, _, _ => g_1704
  | 705, _, _ => g_1705
  | 706, _, _ => g_1706
  | 707, _, _ => g_1707
  | 708, _, _ => g_1708
  | 709, _, _ => g_1709
  | 710, _, _ => g_1710
  | 711, _, _ => g_1711
  | 712, _, _ => g_1712
  | 713, _, _ => g_1713
  | 714, _, _ => g_1714
  | 715, _, _ => g_1715
  | 716, _, _ => g_1716
  | 717, _, _ => g_1717
  | 718, _, _ => g_1718
  | 719, _, _ => g_1719
  | 720, _, _ => g_1720
  | 721, _, _ => g_1721
  | 722, _, _ => g_1722
  | 723, _, _ => g_1723
  | 724, _, _ => g_1724
  | 725, _, _ => g_1725
  | 726, _, _ => g_1726
  | 727, _, _ => g_1727
  | 728, _, _ => g_1728
  | 729, _, _ => g_1729
  | 730, _, _ => g_1730
  | 731, _, _ => g_1731
  | 732, _, _ => g_1732
  | 733, _, _ => g_1733
  | 734, _, _ => g_1734
  | 735, _, _ => g_1735
  | 736, _, _ => g_1736
  | 737, _, _ => g_1737
  | 738, _, _ => g_1738
  | 739, _, _ => g_1739
  | 740, _, _ => g_1740
  | 741, _, _ => g_1741
  | 742, _, _ => g_1742
  | 743, _, _ => g_1743
  | 744, _, _ => g_1744
  | 745, _, _ => g_1745
  | 746, _, _ => g_1746
  | 747, _, _ => g_1747
  | 748, _, _ => g_1748
  | 749, _, _ => g_1749
  | 750, _, _ => g_1750
  | 751, _, _ => g_1751
  | 752, _, _ => g_1752
  | 753, _, _ => g_1753
  | 754, _, _ => g_1754
  | 755, _, _ => g_1755
  | 756, _, _ => g_1756
  | 757, _, _ => g_1757
  | 758, _, _ => g_1758
  | 759, _, _ => g_1759
  | 760, _, _ => g_1760
  | 761, _, _ => g_1761
  | 762, _, _ => g_1762
  | 763, _, _ => g_1763
  | 764, _, _ => g_1764
  | 765, _, _ => g_1765
  | 766, _, _ => g_1766
  | 767, _, _ => g_1767
  | 768, _, _ => g_1768
  | 769, _, _ => g_1769
  | 770, _, _ => g_1770
  | 771, _, _ => g_1771
  | 772, _, _ => g_1772
  | 773, _, _ => g_1773
  | 774, _, _ => g_1774
  | 775, _, _ => g_1775
  | 776, _, _ => g_1776
  | 777, _, _ => g_1777
  | 778, _, _ => g_1778
  | 779, _, _ => g_1779
  | 780, _, _ => g_1780
  | 781, _, _ => g_1781
  | 782, _, _ => g_1782
  | 783, _, _ => g_1783
  | 784, _, _ => g_1784
  | 785, _, _ => g_1785
  | 786, _, _ => g_1786
  | 787, _, _ => g_1787
  | 788, _, _ => g_1788
  | 789, _, _ => g_1789
  | 790, _, _ => g_1790
  | 791, _, _ => g_1791
  | 792, _, _ => g_1792
  | 793, _, _ => g_1793
  | 794, _, _ => g_1794
  | 795, _, _ => g_1795
  | 796, _, _ => g_1796
  | 797, _, _ => g_1797
  | 798, _, _ => g_1798
  | 799, _, _ => g_1799
  | 800, _, _ => g_1800
  | 801, _, _ => g_1801
  | 802, _, _ => g_1802
  | 803, _, _ => g_1803
  | 804, _, _ => g_1804
  | 805, _, _ => g_1805
  | 806, _, _ => g_1806
  | 807, _, _ => g_1807
  | 808, _, _ => g_1808
  | 809, _, _ => g_1809
  | 810, _, _ => g_1810
  | 811, _, _ => g_1811
  | 812, _, _ => g_1812
  | 813, _, _ => g_1813
  | 814, _, _ => g_1814
  | 815, _, _ => g_1815
  | 816, _, _ => g_1816
  | 817, _, _ => g_1817
  | 818, _, _ => g_1818
  | 819, _, _ => g_1819
  | 820, _, _ => g_1820
  | 821, _, _ => g_1821
  | 822, _, _ => g_1822
  | 823, _, _ => g_1823
  | 824, _, _ => g_1824
  | 825, _, _ => g_1825
  | 826, _, _ => g_1826
  | 827, _, _ => g_1827
  | 828, _, _ => g_1828
  | 829, _, _ => g_1829
  | 830, _, _ => g_1830
  | 831, _, _ => g_1831
  | 832, _, _ => g_1832
  | 833, _, _ => g_1833
  | 834, _, _ => g_1834
  | 835, _, _ => g_1835
  | 836, _, _ => g_1836
  | 837, _, _ => g_1837
  | 838, _, _ => g_1838
  | 839, _, _ => g_1839
  | 840, _, _ => g_1840
  | 841, _, _ => g_1841
  | 842, _, _ => g_1842
  | 843, _, _ => g_1843
  | 844, _, _ => g_1844
  | 845, _, _ => g_1845
  | 846, _, _ => g_1846
  | 847, _, _ => g_1847
  | 848, _, _ => g_1848
  | 849, _, _ => g_1849
  | 850, _, _ => g_1850
  | 851, _, _ => g_1851
  | 852, _, _ => g_1852
  | 853, _, _ => g_1853
  | 854, _, _ => g_1854
  | 855, _, _ => g_1855
  | 856, _, _ => g_1856
  | 857, _, _ => g_1857
  | 858, _, _ => g_1858
  | 859, _, _ => g_1859
  | 860, _, _ => g_1860
  | 861, _, _ => g_1861
  | 862, _, _ => g_1862
  | 863, _, _ => g_1863
  | 864, _, _ => g_1864
  | 865, _, _ => g_1865
  | 866, _, _ => g_1866
  | 867, _, _ => g_1867
  | 868, _, _ => g_1868
  | 869, _, _ => g_1869
  | 870, _, _ => g_1870
  | 871, _, _ => g_1871
  | 872, _, _ => g_1872
  | 873, _, _ => g_1873
  | 874, _, _ => g_1874
  | 875, _, _ => g_1875
  | 876, _, _ => g_1876
  | 877, _, _ => g_1877
  | 878, _, _ => g_1878
  | 879, _, _ => g_1879
  | 880, _, _ => g_1880
  | 881, _, _ => g_1881
  | 882, _, _ => g_1882
  | 883, _, _ => g_1883
  | 884, _, _ => g_1884
  | 885, _, _ => g_1885
  | 886, _, _ => g_1886
  | 887, _, _ => g_1887
  | 888, _, _ => g_1888
  | 889, _, _ => g_1889
  | 890, _, _ => g_1890
  | 891, _, _ => g_1891
  | 892, _, _ => g_1892
  | 893, _, _ => g_1893
  | 894, _, _ => g_1894
  | 895, _, _ => g_1895
  | 896, _, _ => g_1896
  | 897, _, _ => g_1897
  | 898, _, _ => g_1898
  | 899, _, _ => g_1899
  | 900, _, _ => g_1900
  | 901, _, _ => g_1901
  | 902, _, _ => g_1902
  | 903, _, _ => g_1903
  | 904, _, _ => g_1904
  | 905, _, _ => g_1905
  | 906, _, _ => g_1906
  | 907, _, _ => g_1907
  | 908, _, _ => g_1908
  | 909, _, _ => g_1909
  | 910, _, _ => g_1910
  | 911, _, _ => g_1911
  | 912, _, _ => g_1912
  | 913, _, _ => g_1913
  | 914, _, _ => g_1914
  | 915, _, _ => g_1915
  | 916, _, _ => g_1916
  | 917, _, _ => g_1917
  | 918, _, _ => g_1918
  | 919, _, _ => g_1919
  | 920, _, _ => g_1920
  | 921, _, _ => g_1921
  | 922, _, _ => g_1922
  | 923, _, _ => g_1923
  | 924, _, _ => g_1924
  | 925, _, _ => g_1925
  | 926, _, _ => g_1926
  | 927, _, _ => g_1927
  | 928, _, _ => g_1928
  | 929, _, _ => g_1929
  | 930, _, _ => g_1930
  | 931, _, _ => g_1931
  | 932, _, _ => g_1932
  | 933, _, _ => g_1933
  | 934, _, _ => g_1934
  | 935, _, _ => g_1935
  | 936, _, _ => g_1936
  | 937, _, _ => g_1937
  | 938, _, _ => g_1938
  | 939, _, _ => g_1939
  | 940, _, _ => g_1940
  | 941, _, _ => g_1941
  | 942, _, _ => g_1942
  | 943, _, _ => g_1943
  | 944, _, _ => g_1944
  | 945, _, _ => g_1945
  | 946, _, _ => g_1946
  | 947, _, _ => g_1947
  | 948, _, _ => g_1948
  | 949, _, _ => g_1949
  | 950, _, _ => g_1950
  | 951, _, _ => g_1951
  | 952, _, _ => g_1952
  | 953, _, _ => g_1953
  | 954, _, _ => g_1954
  | 955, _, _ => g_1955
  | 956, _, _ => g_1956
  | 957, _, _ => g_1957
  | 958, _, _ => g_1958
  | 959, _, _ => g_1959
  | 960, _, _ => g_1960
  | 961, _, _ => g_1961
  | 962, _, _ => g_1962
  | 963, _, _ => g_1963
  | 964, _, _ => g_1964
  | 965, _, _ => g_1965
  | 966, _, _ => g_1966
  | 967, _, _ => g_1967
  | 968, _, _ => g_1968
  | 969, _, _ => g_1969
  | 970, _, _ => g_1970
  | 971, _, _ => g_1971
  | 972, _, _ => g_1972
  | 973, _, _ => g_1973
  | 974, _, _ => g_1974
  | 975, _, _ => g_1975
  | 976, _, _ => g_1976
  | 977, _, _ => g_1977
  | 978, _, _ => g_1978
  | 979, _, _ => g_1979
  | 980, _, _ => g_1980
  | 981, _, _ => g_1981
  | 982, _, _ => g_1982
  | 983, _, _ => g_1983
  | 984, _, _ => g_1984
  | 985, _, _ => g_1985
  | 986, _, _ => g_1986
  | 987, _, _ => g_1987
  | 988, _, _ => g_1988
  | 989, _, _ => g_1989
  | 990, _, _ => g_1990
  | 991, _, _ => g_1991
  | 992, _, _ => g_1992
  | 993, _, _ => g_1993
  | 994, _, _ => g_1994
  | 995, _, _ => g_1995
  | 996, _, _ => g_1996
  | 997, _, _ => g_1997
  | 998, _, _ => g_1998
  | 999, _, _ => g_1999
  | 1000, _, _ => g_2000
  | n + 1001, _, h2 => by omega

lemma blk_1 : ∀ m : ℕ, 1000 < m → m ≤ 2000 → goodr m := by
  intro m h1 h2
  have h := core_1 (m - 1000) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1000 ≤ m)] at h
  exact h

set_option maxRecDepth 100000 in
lemma core_2 : ∀ k : ℕ, 1 ≤ k → k ≤ 1000 → goodr (k + 2000)
  | 0, h1, _ => by omega
  | 1, _, _ => g_2001
  | 2, _, _ => g_2002
  | 3, _, _ => g_2003
  | 4, _, _ => g_2004
  | 5, _, _ => g_2005
  | 6, _, _ => g_2006
  | 7, _, _ => g_2007
  | 8, _, _ => g_2008
  | 9, _, _ => g_2009
  | 10, _, _ => g_2010
  | 11, _, _ => g_2011
  | 12, _, _ => g_2012
  | 13, _, _ => g_2013
  | 14, _, _ => g_2014
  | 15, _, _ => g_2015
  | 16, _, _ => g_2016
  | 17, _, _ => g_2017
  | 18, _, _ => g_2018
  | 19, _, _ => g_2019
  | 20, _, _ => g_2020
  | 21, _, _ => g_2021
  | 22, _, _ => g_2022
  | 23, _, _ => g_2023
  | 24, _, _ => g_2024
  | 25, _, _ => g_2025
  | 26, _, _ => g_2026
  | 27, _, _ => g_2027
  | 28, _, _ => g_2028
  | 29, _, _ => g_2029
  | 30, _, _ => g_2030
  | 31, _, _ => g_2031
  | 32, _, _ => g_2032
  | 33, _, _ => g_2033
  | 34, _, _ => g_2034
  | 35, _, _ => g_2035
  | 36, _, _ => g_2036
  | 37, _, _ => g_2037
  | 38, _, _ => g_2038
  | 39, _, _ => g_2039
  | 40, _, _ => g_2040
  | 41, _, _ => g_2041
  | 42, _, _ => g_2042
  | 43, _, _ => g_2043
  | 44, _, _ => g_2044
  | 45, _, _ => g_2045
  | 46, _, _ => g_2046
  | 47, _, _ => g_2047
  | 48, _, _ => g_2048
  | 49, _, _ => g_2049
  | 50, _, _ => g_2050
  | 51, _, _ => g_2051
  | 52, _, _ => g_2052
  | 53, _, _ => g_2053
  | 54, _, _ => g_2054
  | 55, _, _ => g_2055
  | 56, _, _ => g_2056
  | 57, _, _ => g_2057
  | 58, _, _ => g_2058
  | 59, _, _ => g_2059
  | 60, _, _ => g_2060
  | 61, _, _ => g_2061
  | 62, _, _ => g_2062
  | 63, _, _ => g_2063
  | 64, _, _ => g_2064
  | 65, _, _ => g_2065
  | 66, _, _ => g_2066
  | 67, _, _ => g_2067
  | 68, _, _ => g_2068
  | 69, _, _ => g_2069
  | 70, _, _ => g_2070
  | 71, _, _ => g_2071
  | 72, _, _ => g_2072
  | 73, _, _ => g_2073
  | 74, _, _ => g_2074
  | 75, _, _ => g_2075
  | 76, _, _ => g_2076
  | 77, _, _ => g_2077
  | 78, _, _ => g_2078
  | 79, _, _ => g_2079
  | 80, _, _ => g_2080
  | 81, _, _ => g_2081
  | 82, _, _ => g_2082
  | 83, _, _ => g_2083
  | 84, _, _ => g_2084
  | 85, _, _ => g_2085
  | 86, _, _ => g_2086
  | 87, _, _ => g_2087
  | 88, _, _ => g_2088
  | 89, _, _ => g_2089
  | 90, _, _ => g_2090
  | 91, _, _ => g_2091
  | 92, _, _ => g_2092
  | 93, _, _ => g_2093
  | 94, _, _ => g_2094
  | 95, _, _ => g_2095
  | 96, _, _ => g_2096
  | 97, _, _ => g_2097
  | 98, _, _ => g_2098
  | 99, _, _ => g_2099
  | 100, _, _ => g_2100
  | 101, _, _ => g_2101
  | 102, _, _ => g_2102
  | 103, _, _ => g_2103
  | 104, _, _ => g_2104
  | 105, _, _ => g_2105
  | 106, _, _ => g_2106
  | 107, _, _ => g_2107
  | 108, _, _ => g_2108
  | 109, _, _ => g_2109
  | 110, _, _ => g_2110
  | 111, _, _ => g_2111
  | 112, _, _ => g_2112
  | 113, _, _ => g_2113
  | 114, _, _ => g_2114
  | 115, _, _ => g_2115
  | 116, _, _ => g_2116
  | 117, _, _ => g_2117
  | 118, _, _ => g_2118
  | 119, _, _ => g_2119
  | 120, _, _ => g_2120
  | 121, _, _ => g_2121
  | 122, _, _ => g_2122
  | 123, _, _ => g_2123
  | 124, _, _ => g_2124
  | 125, _, _ => g_2125
  | 126, _, _ => g_2126
  | 127, _, _ => g_2127
  | 128, _, _ => g_2128
  | 129, _, _ => g_2129
  | 130, _, _ => g_2130
  | 131, _, _ => g_2131
  | 132, _, _ => g_2132
  | 133, _, _ => g_2133
  | 134, _, _ => g_2134
  | 135, _, _ => g_2135
  | 136, _, _ => g_2136
  | 137, _, _ => g_2137
  | 138, _, _ => g_2138
  | 139, _, _ => g_2139
  | 140, _, _ => g_2140
  | 141, _, _ => g_2141
  | 142, _, _ => g_2142
  | 143, _, _ => g_2143
  | 144, _, _ => g_2144
  | 145, _, _ => g_2145
  | 146, _, _ => g_2146
  | 147, _, _ => g_2147
  | 148, _, _ => g_2148
  | 149, _, _ => g_2149
  | 150, _, _ => g_2150
  | 151, _, _ => g_2151
  | 152, _, _ => g_2152
  | 153, _, _ => g_2153
  | 154, _, _ => g_2154
  | 155, _, _ => g_2155
  | 156, _, _ => g_2156
  | 157, _, _ => g_2157
  | 158, _, _ => g_2158
  | 159, _, _ => g_2159
  | 160, _, _ => g_2160
  | 161, _, _ => g_2161
  | 162, _, _ => g_2162
  | 163, _, _ => g_2163
  | 164, _, _ => g_2164
  | 165, _, _ => g_2165
  | 166, _, _ => g_2166
  | 167, _, _ => g_2167
  | 168, _, _ => g_2168
  | 169, _, _ => g_2169
  | 170, _, _ => g_2170
  | 171, _, _ => g_2171
  | 172, _, _ => g_2172
  | 173, _, _ => g_2173
  | 174, _, _ => g_2174
  | 175, _, _ => g_2175
  | 176, _, _ => g_2176
  | 177, _, _ => g_2177
  | 178, _, _ => g_2178
  | 179, _, _ => g_2179
  | 180, _, _ => g_2180
  | 181, _, _ => g_2181
  | 182, _, _ => g_2182
  | 183, _, _ => g_2183
  | 184, _, _ => g_2184
  | 185, _, _ => g_2185
  | 186, _, _ => g_2186
  | 187, _, _ => g_2187
  | 188, _, _ => g_2188
  | 189, _, _ => g_2189
  | 190, _, _ => g_2190
  | 191, _, _ => g_2191
  | 192, _, _ => g_2192
  | 193, _, _ => g_2193
  | 194, _, _ => g_2194
  | 195, _, _ => g_2195
  | 196, _, _ => g_2196
  | 197, _, _ => g_2197
  | 198, _, _ => g_2198
  | 199, _, _ => g_2199
  | 200, _, _ => g_2200
  | 201, _, _ => g_2201
  | 202, _, _ => g_2202
  | 203, _, _ => g_2203
  | 204, _, _ => g_2204
  | 205, _, _ => g_2205
  | 206, _, _ => g_2206
  | 207, _, _ => g_2207
  | 208, _, _ => g_2208
  | 209, _, _ => g_2209
  | 210, _, _ => g_2210
  | 211, _, _ => g_2211
  | 212, _, _ => g_2212
  | 213, _, _ => g_2213
  | 214, _, _ => g_2214
  | 215, _, _ => g_2215
  | 216, _, _ => g_2216
  | 217, _, _ => g_2217
  | 218, _, _ => g_2218
  | 219, _, _ => g_2219
  | 220, _, _ => g_2220
  | 221, _, _ => g_2221
  | 222, _, _ => g_2222
  | 223, _, _ => g_2223
  | 224, _, _ => g_2224
  | 225, _, _ => g_2225
  | 226, _, _ => g_2226
  | 227, _, _ => g_2227
  | 228, _, _ => g_2228
  | 229, _, _ => g_2229
  | 230, _, _ => g_2230
  | 231, _, _ => g_2231
  | 232, _, _ => g_2232
  | 233, _, _ => g_2233
  | 234, _, _ => g_2234
  | 235, _, _ => g_2235
  | 236, _, _ => g_2236
  | 237, _, _ => g_2237
  | 238, _, _ => g_2238
  | 239, _, _ => g_2239
  | 240, _, _ => g_2240
  | 241, _, _ => g_2241
  | 242, _, _ => g_2242
  | 243, _, _ => g_2243
  | 244, _, _ => g_2244
  | 245, _, _ => g_2245
  | 246, _, _ => g_2246
  | 247, _, _ => g_2247
  | 248, _, _ => g_2248
  | 249, _, _ => g_2249
  | 250, _, _ => g_2250
  | 251, _, _ => g_2251
  | 252, _, _ => g_2252
  | 253, _, _ => g_2253
  | 254, _, _ => g_2254
  | 255, _, _ => g_2255
  | 256, _, _ => g_2256
  | 257, _, _ => g_2257
  | 258, _, _ => g_2258
  | 259, _, _ => g_2259
  | 260, _, _ => g_2260
  | 261, _, _ => g_2261
  | 262, _, _ => g_2262
  | 263, _, _ => g_2263
  | 264, _, _ => g_2264
  | 265, _, _ => g_2265
  | 266, _, _ => g_2266
  | 267, _, _ => g_2267
  | 268, _, _ => g_2268
  | 269, _, _ => g_2269
  | 270, _, _ => g_2270
  | 271, _, _ => g_2271
  | 272, _, _ => g_2272
  | 273, _, _ => g_2273
  | 274, _, _ => g_2274
  | 275, _, _ => g_2275
  | 276, _, _ => g_2276
  | 277, _, _ => g_2277
  | 278, _, _ => g_2278
  | 279, _, _ => g_2279
  | 280, _, _ => g_2280
  | 281, _, _ => g_2281
  | 282, _, _ => g_2282
  | 283, _, _ => g_2283
  | 284, _, _ => g_2284
  | 285, _, _ => g_2285
  | 286, _, _ => g_2286
  | 287, _, _ => g_2287
  | 288, _, _ => g_2288
  | 289, _, _ => g_2289
  | 290, _, _ => g_2290
  | 291, _, _ => g_2291
  | 292, _, _ => g_2292
  | 293, _, _ => g_2293
  | 294, _, _ => g_2294
  | 295, _, _ => g_2295
  | 296, _, _ => g_2296
  | 297, _, _ => g_2297
  | 298, _, _ => g_2298
  | 299, _, _ => g_2299
  | 300, _, _ => g_2300
  | 301, _, _ => g_2301
  | 302, _, _ => g_2302
  | 303, _, _ => g_2303
  | 304, _, _ => g_2304
  | 305, _, _ => g_2305
  | 306, _, _ => g_2306
  | 307, _, _ => g_2307
  | 308, _, _ => g_2308
  | 309, _, _ => g_2309
  | 310, _, _ => g_2310
  | 311, _, _ => g_2311
  | 312, _, _ => g_2312
  | 313, _, _ => g_2313
  | 314, _, _ => g_2314
  | 315, _, _ => g_2315
  | 316, _, _ => g_2316
  | 317, _, _ => g_2317
  | 318, _, _ => g_2318
  | 319, _, _ => g_2319
  | 320, _, _ => g_2320
  | 321, _, _ => g_2321
  | 322, _, _ => g_2322
  | 323, _, _ => g_2323
  | 324, _, _ => g_2324
  | 325, _, _ => g_2325
  | 326, _, _ => g_2326
  | 327, _, _ => g_2327
  | 328, _, _ => g_2328
  | 329, _, _ => g_2329
  | 330, _, _ => g_2330
  | 331, _, _ => g_2331
  | 332, _, _ => g_2332
  | 333, _, _ => g_2333
  | 334, _, _ => g_2334
  | 335, _, _ => g_2335
  | 336, _, _ => g_2336
  | 337, _, _ => g_2337
  | 338, _, _ => g_2338
  | 339, _, _ => g_2339
  | 340, _, _ => g_2340
  | 341, _, _ => g_2341
  | 342, _, _ => g_2342
  | 343, _, _ => g_2343
  | 344, _, _ => g_2344
  | 345, _, _ => g_2345
  | 346, _, _ => g_2346
  | 347, _, _ => g_2347
  | 348, _, _ => g_2348
  | 349, _, _ => g_2349
  | 350, _, _ => g_2350
  | 351, _, _ => g_2351
  | 352, _, _ => g_2352
  | 353, _, _ => g_2353
  | 354, _, _ => g_2354
  | 355, _, _ => g_2355
  | 356, _, _ => g_2356
  | 357, _, _ => g_2357
  | 358, _, _ => g_2358
  | 359, _, _ => g_2359
  | 360, _, _ => g_2360
  | 361, _, _ => g_2361
  | 362, _, _ => g_2362
  | 363, _, _ => g_2363
  | 364, _, _ => g_2364
  | 365, _, _ => g_2365
  | 366, _, _ => g_2366
  | 367, _, _ => g_2367
  | 368, _, _ => g_2368
  | 369, _, _ => g_2369
  | 370, _, _ => g_2370
  | 371, _, _ => g_2371
  | 372, _, _ => g_2372
  | 373, _, _ => g_2373
  | 374, _, _ => g_2374
  | 375, _, _ => g_2375
  | 376, _, _ => g_2376
  | 377, _, _ => g_2377
  | 378, _, _ => g_2378
  | 379, _, _ => g_2379
  | 380, _, _ => g_2380
  | 381, _, _ => g_2381
  | 382, _, _ => g_2382
  | 383, _, _ => g_2383
  | 384, _, _ => g_2384
  | 385, _, _ => g_2385
  | 386, _, _ => g_2386
  | 387, _, _ => g_2387
  | 388, _, _ => g_2388
  | 389, _, _ => g_2389
  | 390, _, _ => g_2390
  | 391, _, _ => g_2391
  | 392, _, _ => g_2392
  | 393, _, _ => g_2393
  | 394, _, _ => g_2394
  | 395, _, _ => g_2395
  | 396, _, _ => g_2396
  | 397, _, _ => g_2397
  | 398, _, _ => g_2398
  | 399, _, _ => g_2399
  | 400, _, _ => g_2400
  | 401, _, _ => g_2401
  | 402, _, _ => g_2402
  | 403, _, _ => g_2403
  | 404, _, _ => g_2404
  | 405, _, _ => g_2405
  | 406, _, _ => g_2406
  | 407, _, _ => g_2407
  | 408, _, _ => g_2408
  | 409, _, _ => g_2409
  | 410, _, _ => g_2410
  | 411, _, _ => g_2411
  | 412, _, _ => g_2412
  | 413, _, _ => g_2413
  | 414, _, _ => g_2414
  | 415, _, _ => g_2415
  | 416, _, _ => g_2416
  | 417, _, _ => g_2417
  | 418, _, _ => g_2418
  | 419, _, _ => g_2419
  | 420, _, _ => g_2420
  | 421, _, _ => g_2421
  | 422, _, _ => g_2422
  | 423, _, _ => g_2423
  | 424, _, _ => g_2424
  | 425, _, _ => g_2425
  | 426, _, _ => g_2426
  | 427, _, _ => g_2427
  | 428, _, _ => g_2428
  | 429, _, _ => g_2429
  | 430, _, _ => g_2430
  | 431, _, _ => g_2431
  | 432, _, _ => g_2432
  | 433, _, _ => g_2433
  | 434, _, _ => g_2434
  | 435, _, _ => g_2435
  | 436, _, _ => g_2436
  | 437, _, _ => g_2437
  | 438, _, _ => g_2438
  | 439, _, _ => g_2439
  | 440, _, _ => g_2440
  | 441, _, _ => g_2441
  | 442, _, _ => g_2442
  | 443, _, _ => g_2443
  | 444, _, _ => g_2444
  | 445, _, _ => g_2445
  | 446, _, _ => g_2446
  | 447, _, _ => g_2447
  | 448, _, _ => g_2448
  | 449, _, _ => g_2449
  | 450, _, _ => g_2450
  | 451, _, _ => g_2451
  | 452, _, _ => g_2452
  | 453, _, _ => g_2453
  | 454, _, _ => g_2454
  | 455, _, _ => g_2455
  | 456, _, _ => g_2456
  | 457, _, _ => g_2457
  | 458, _, _ => g_2458
  | 459, _, _ => g_2459
  | 460, _, _ => g_2460
  | 461, _, _ => g_2461
  | 462, _, _ => g_2462
  | 463, _, _ => g_2463
  | 464, _, _ => g_2464
  | 465, _, _ => g_2465
  | 466, _, _ => g_2466
  | 467, _, _ => g_2467
  | 468, _, _ => g_2468
  | 469, _, _ => g_2469
  | 470, _, _ => g_2470
  | 471, _, _ => g_2471
  | 472, _, _ => g_2472
  | 473, _, _ => g_2473
  | 474, _, _ => g_2474
  | 475, _, _ => g_2475
  | 476, _, _ => g_2476
  | 477, _, _ => g_2477
  | 478, _, _ => g_2478
  | 479, _, _ => g_2479
  | 480, _, _ => g_2480
  | 481, _, _ => g_2481
  | 482, _, _ => g_2482
  | 483, _, _ => g_2483
  | 484, _, _ => g_2484
  | 485, _, _ => g_2485
  | 486, _, _ => g_2486
  | 487, _, _ => g_2487
  | 488, _, _ => g_2488
  | 489, _, _ => g_2489
  | 490, _, _ => g_2490
  | 491, _, _ => g_2491
  | 492, _, _ => g_2492
  | 493, _, _ => g_2493
  | 494, _, _ => g_2494
  | 495, _, _ => g_2495
  | 496, _, _ => g_2496
  | 497, _, _ => g_2497
  | 498, _, _ => g_2498
  | 499, _, _ => g_2499
  | 500, _, _ => g_2500
  | 501, _, _ => g_2501
  | 502, _, _ => g_2502
  | 503, _, _ => g_2503
  | 504, _, _ => g_2504
  | 505, _, _ => g_2505
  | 506, _, _ => g_2506
  | 507, _, _ => g_2507
  | 508, _, _ => g_2508
  | 509, _, _ => g_2509
  | 510, _, _ => g_2510
  | 511, _, _ => g_2511
  | 512, _, _ => g_2512
  | 513, _, _ => g_2513
  | 514, _, _ => g_2514
  | 515, _, _ => g_2515
  | 516, _, _ => g_2516
  | 517, _, _ => g_2517
  | 518, _, _ => g_2518
  | 519, _, _ => g_2519
  | 520, _, _ => g_2520
  | 521, _, _ => g_2521
  | 522, _, _ => g_2522
  | 523, _, _ => g_2523
  | 524, _, _ => g_2524
  | 525, _, _ => g_2525
  | 526, _, _ => g_2526
  | 527, _, _ => g_2527
  | 528, _, _ => g_2528
  | 529, _, _ => g_2529
  | 530, _, _ => g_2530
  | 531, _, _ => g_2531
  | 532, _, _ => g_2532
  | 533, _, _ => g_2533
  | 534, _, _ => g_2534
  | 535, _, _ => g_2535
  | 536, _, _ => g_2536
  | 537, _, _ => g_2537
  | 538, _, _ => g_2538
  | 539, _, _ => g_2539
  | 540, _, _ => g_2540
  | 541, _, _ => g_2541
  | 542, _, _ => g_2542
  | 543, _, _ => g_2543
  | 544, _, _ => g_2544
  | 545, _, _ => g_2545
  | 546, _, _ => g_2546
  | 547, _, _ => g_2547
  | 548, _, _ => g_2548
  | 549, _, _ => g_2549
  | 550, _, _ => g_2550
  | 551, _, _ => g_2551
  | 552, _, _ => g_2552
  | 553, _, _ => g_2553
  | 554, _, _ => g_2554
  | 555, _, _ => g_2555
  | 556, _, _ => g_2556
  | 557, _, _ => g_2557
  | 558, _, _ => g_2558
  | 559, _, _ => g_2559
  | 560, _, _ => g_2560
  | 561, _, _ => g_2561
  | 562, _, _ => g_2562
  | 563, _, _ => g_2563
  | 564, _, _ => g_2564
  | 565, _, _ => g_2565
  | 566, _, _ => g_2566
  | 567, _, _ => g_2567
  | 568, _, _ => g_2568
  | 569, _, _ => g_2569
  | 570, _, _ => g_2570
  | 571, _, _ => g_2571
  | 572, _, _ => g_2572
  | 573, _, _ => g_2573
  | 574, _, _ => g_2574
  | 575, _, _ => g_2575
  | 576, _, _ => g_2576
  | 577, _, _ => g_2577
  | 578, _, _ => g_2578
  | 579, _, _ => g_2579
  | 580, _, _ => g_2580
  | 581, _, _ => g_2581
  | 582, _, _ => g_2582
  | 583, _, _ => g_2583
  | 584, _, _ => g_2584
  | 585, _, _ => g_2585
  | 586, _, _ => g_2586
  | 587, _, _ => g_2587
  | 588, _, _ => g_2588
  | 589, _, _ => g_2589
  | 590, _, _ => g_2590
  | 591, _, _ => g_2591
  | 592, _, _ => g_2592
  | 593, _, _ => g_2593
  | 594, _, _ => g_2594
  | 595, _, _ => g_2595
  | 596, _, _ => g_2596
  | 597, _, _ => g_2597
  | 598, _, _ => g_2598
  | 599, _, _ => g_2599
  | 600, _, _ => g_2600
  | 601, _, _ => g_2601
  | 602, _, _ => g_2602
  | 603, _, _ => g_2603
  | 604, _, _ => g_2604
  | 605, _, _ => g_2605
  | 606, _, _ => g_2606
  | 607, _, _ => g_2607
  | 608, _, _ => g_2608
  | 609, _, _ => g_2609
  | 610, _, _ => g_2610
  | 611, _, _ => g_2611
  | 612, _, _ => g_2612
  | 613, _, _ => g_2613
  | 614, _, _ => g_2614
  | 615, _, _ => g_2615
  | 616, _, _ => g_2616
  | 617, _, _ => g_2617
  | 618, _, _ => g_2618
  | 619, _, _ => g_2619
  | 620, _, _ => g_2620
  | 621, _, _ => g_2621
  | 622, _, _ => g_2622
  | 623, _, _ => g_2623
  | 624, _, _ => g_2624
  | 625, _, _ => g_2625
  | 626, _, _ => g_2626
  | 627, _, _ => g_2627
  | 628, _, _ => g_2628
  | 629, _, _ => g_2629
  | 630, _, _ => g_2630
  | 631, _, _ => g_2631
  | 632, _, _ => g_2632
  | 633, _, _ => g_2633
  | 634, _, _ => g_2634
  | 635, _, _ => g_2635
  | 636, _, _ => g_2636
  | 637, _, _ => g_2637
  | 638, _, _ => g_2638
  | 639, _, _ => g_2639
  | 640, _, _ => g_2640
  | 641, _, _ => g_2641
  | 642, _, _ => g_2642
  | 643, _, _ => g_2643
  | 644, _, _ => g_2644
  | 645, _, _ => g_2645
  | 646, _, _ => g_2646
  | 647, _, _ => g_2647
  | 648, _, _ => g_2648
  | 649, _, _ => g_2649
  | 650, _, _ => g_2650
  | 651, _, _ => g_2651
  | 652, _, _ => g_2652
  | 653, _, _ => g_2653
  | 654, _, _ => g_2654
  | 655, _, _ => g_2655
  | 656, _, _ => g_2656
  | 657, _, _ => g_2657
  | 658, _, _ => g_2658
  | 659, _, _ => g_2659
  | 660, _, _ => g_2660
  | 661, _, _ => g_2661
  | 662, _, _ => g_2662
  | 663, _, _ => g_2663
  | 664, _, _ => g_2664
  | 665, _, _ => g_2665
  | 666, _, _ => g_2666
  | 667, _, _ => g_2667
  | 668, _, _ => g_2668
  | 669, _, _ => g_2669
  | 670, _, _ => g_2670
  | 671, _, _ => g_2671
  | 672, _, _ => g_2672
  | 673, _, _ => g_2673
  | 674, _, _ => g_2674
  | 675, _, _ => g_2675
  | 676, _, _ => g_2676
  | 677, _, _ => g_2677
  | 678, _, _ => g_2678
  | 679, _, _ => g_2679
  | 680, _, _ => g_2680
  | 681, _, _ => g_2681
  | 682, _, _ => g_2682
  | 683, _, _ => g_2683
  | 684, _, _ => g_2684
  | 685, _, _ => g_2685
  | 686, _, _ => g_2686
  | 687, _, _ => g_2687
  | 688, _, _ => g_2688
  | 689, _, _ => g_2689
  | 690, _, _ => g_2690
  | 691, _, _ => g_2691
  | 692, _, _ => g_2692
  | 693, _, _ => g_2693
  | 694, _, _ => g_2694
  | 695, _, _ => g_2695
  | 696, _, _ => g_2696
  | 697, _, _ => g_2697
  | 698, _, _ => g_2698
  | 699, _, _ => g_2699
  | 700, _, _ => g_2700
  | 701, _, _ => g_2701
  | 702, _, _ => g_2702
  | 703, _, _ => g_2703
  | 704, _, _ => g_2704
  | 705, _, _ => g_2705
  | 706, _, _ => g_2706
  | 707, _, _ => g_2707
  | 708, _, _ => g_2708
  | 709, _, _ => g_2709
  | 710, _, _ => g_2710
  | 711, _, _ => g_2711
  | 712, _, _ => g_2712
  | 713, _, _ => g_2713
  | 714, _, _ => g_2714
  | 715, _, _ => g_2715
  | 716, _, _ => g_2716
  | 717, _, _ => g_2717
  | 718, _, _ => g_2718
  | 719, _, _ => g_2719
  | 720, _, _ => g_2720
  | 721, _, _ => g_2721
  | 722, _, _ => g_2722
  | 723, _, _ => g_2723
  | 724, _, _ => g_2724
  | 725, _, _ => g_2725
  | 726, _, _ => g_2726
  | 727, _, _ => g_2727
  | 728, _, _ => g_2728
  | 729, _, _ => g_2729
  | 730, _, _ => g_2730
  | 731, _, _ => g_2731
  | 732, _, _ => g_2732
  | 733, _, _ => g_2733
  | 734, _, _ => g_2734
  | 735, _, _ => g_2735
  | 736, _, _ => g_2736
  | 737, _, _ => g_2737
  | 738, _, _ => g_2738
  | 739, _, _ => g_2739
  | 740, _, _ => g_2740
  | 741, _, _ => g_2741
  | 742, _, _ => g_2742
  | 743, _, _ => g_2743
  | 744, _, _ => g_2744
  | 745, _, _ => g_2745
  | 746, _, _ => g_2746
  | 747, _, _ => g_2747
  | 748, _, _ => g_2748
  | 749, _, _ => g_2749
  | 750, _, _ => g_2750
  | 751, _, _ => g_2751
  | 752, _, _ => g_2752
  | 753, _, _ => g_2753
  | 754, _, _ => g_2754
  | 755, _, _ => g_2755
  | 756, _, _ => g_2756
  | 757, _, _ => g_2757
  | 758, _, _ => g_2758
  | 759, _, _ => g_2759
  | 760, _, _ => g_2760
  | 761, _, _ => g_2761
  | 762, _, _ => g_2762
  | 763, _, _ => g_2763
  | 764, _, _ => g_2764
  | 765, _, _ => g_2765
  | 766, _, _ => g_2766
  | 767, _, _ => g_2767
  | 768, _, _ => g_2768
  | 769, _, _ => g_2769
  | 770, _, _ => g_2770
  | 771, _, _ => g_2771
  | 772, _, _ => g_2772
  | 773, _, _ => g_2773
  | 774, _, _ => g_2774
  | 775, _, _ => g_2775
  | 776, _, _ => g_2776
  | 777, _, _ => g_2777
  | 778, _, _ => g_2778
  | 779, _, _ => g_2779
  | 780, _, _ => g_2780
  | 781, _, _ => g_2781
  | 782, _, _ => g_2782
  | 783, _, _ => g_2783
  | 784, _, _ => g_2784
  | 785, _, _ => g_2785
  | 786, _, _ => g_2786
  | 787, _, _ => g_2787
  | 788, _, _ => g_2788
  | 789, _, _ => g_2789
  | 790, _, _ => g_2790
  | 791, _, _ => g_2791
  | 792, _, _ => g_2792
  | 793, _, _ => g_2793
  | 794, _, _ => g_2794
  | 795, _, _ => g_2795
  | 796, _, _ => g_2796
  | 797, _, _ => g_2797
  | 798, _, _ => g_2798
  | 799, _, _ => g_2799
  | 800, _, _ => g_2800
  | 801, _, _ => g_2801
  | 802, _, _ => g_2802
  | 803, _, _ => g_2803
  | 804, _, _ => g_2804
  | 805, _, _ => g_2805
  | 806, _, _ => g_2806
  | 807, _, _ => g_2807
  | 808, _, _ => g_2808
  | 809, _, _ => g_2809
  | 810, _, _ => g_2810
  | 811, _, _ => g_2811
  | 812, _, _ => g_2812
  | 813, _, _ => g_2813
  | 814, _, _ => g_2814
  | 815, _, _ => g_2815
  | 816, _, _ => g_2816
  | 817, _, _ => g_2817
  | 818, _, _ => g_2818
  | 819, _, _ => g_2819
  | 820, _, _ => g_2820
  | 821, _, _ => g_2821
  | 822, _, _ => g_2822
  | 823, _, _ => g_2823
  | 824, _, _ => g_2824
  | 825, _, _ => g_2825
  | 826, _, _ => g_2826
  | 827, _, _ => g_2827
  | 828, _, _ => g_2828
  | 829, _, _ => g_2829
  | 830, _, _ => g_2830
  | 831, _, _ => g_2831
  | 832, _, _ => g_2832
  | 833, _, _ => g_2833
  | 834, _, _ => g_2834
  | 835, _, _ => g_2835
  | 836, _, _ => g_2836
  | 837, _, _ => g_2837
  | 838, _, _ => g_2838
  | 839, _, _ => g_2839
  | 840, _, _ => g_2840
  | 841, _, _ => g_2841
  | 842, _, _ => g_2842
  | 843, _, _ => g_2843
  | 844, _, _ => g_2844
  | 845, _, _ => g_2845
  | 846, _, _ => g_2846
  | 847, _, _ => g_2847
  | 848, _, _ => g_2848
  | 849, _, _ => g_2849
  | 850, _, _ => g_2850
  | 851, _, _ => g_2851
  | 852, _, _ => g_2852
  | 853, _, _ => g_2853
  | 854, _, _ => g_2854
  | 855, _, _ => g_2855
  | 856, _, _ => g_2856
  | 857, _, _ => g_2857
  | 858, _, _ => g_2858
  | 859, _, _ => g_2859
  | 860, _, _ => g_2860
  | 861, _, _ => g_2861
  | 862, _, _ => g_2862
  | 863, _, _ => g_2863
  | 864, _, _ => g_2864
  | 865, _, _ => g_2865
  | 866, _, _ => g_2866
  | 867, _, _ => g_2867
  | 868, _, _ => g_2868
  | 869, _, _ => g_2869
  | 870, _, _ => g_2870
  | 871, _, _ => g_2871
  | 872, _, _ => g_2872
  | 873, _, _ => g_2873
  | 874, _, _ => g_2874
  | 875, _, _ => g_2875
  | 876, _, _ => g_2876
  | 877, _, _ => g_2877
  | 878, _, _ => g_2878
  | 879, _, _ => g_2879
  | 880, _, _ => g_2880
  | 881, _, _ => g_2881
  | 882, _, _ => g_2882
  | 883, _, _ => g_2883
  | 884, _, _ => g_2884
  | 885, _, _ => g_2885
  | 886, _, _ => g_2886
  | 887, _, _ => g_2887
  | 888, _, _ => g_2888
  | 889, _, _ => g_2889
  | 890, _, _ => g_2890
  | 891, _, _ => g_2891
  | 892, _, _ => g_2892
  | 893, _, _ => g_2893
  | 894, _, _ => g_2894
  | 895, _, _ => g_2895
  | 896, _, _ => g_2896
  | 897, _, _ => g_2897
  | 898, _, _ => g_2898
  | 899, _, _ => g_2899
  | 900, _, _ => g_2900
  | 901, _, _ => g_2901
  | 902, _, _ => g_2902
  | 903, _, _ => g_2903
  | 904, _, _ => g_2904
  | 905, _, _ => g_2905
  | 906, _, _ => g_2906
  | 907, _, _ => g_2907
  | 908, _, _ => g_2908
  | 909, _, _ => g_2909
  | 910, _, _ => g_2910
  | 911, _, _ => g_2911
  | 912, _, _ => g_2912
  | 913, _, _ => g_2913
  | 914, _, _ => g_2914
  | 915, _, _ => g_2915
  | 916, _, _ => g_2916
  | 917, _, _ => g_2917
  | 918, _, _ => g_2918
  | 919, _, _ => g_2919
  | 920, _, _ => g_2920
  | 921, _, _ => g_2921
  | 922, _, _ => g_2922
  | 923, _, _ => g_2923
  | 924, _, _ => g_2924
  | 925, _, _ => g_2925
  | 926, _, _ => g_2926
  | 927, _, _ => g_2927
  | 928, _, _ => g_2928
  | 929, _, _ => g_2929
  | 930, _, _ => g_2930
  | 931, _, _ => g_2931
  | 932, _, _ => g_2932
  | 933, _, _ => g_2933
  | 934, _, _ => g_2934
  | 935, _, _ => g_2935
  | 936, _, _ => g_2936
  | 937, _, _ => g_2937
  | 938, _, _ => g_2938
  | 939, _, _ => g_2939
  | 940, _, _ => g_2940
  | 941, _, _ => g_2941
  | 942, _, _ => g_2942
  | 943, _, _ => g_2943
  | 944, _, _ => g_2944
  | 945, _, _ => g_2945
  | 946, _, _ => g_2946
  | 947, _, _ => g_2947
  | 948, _, _ => g_2948
  | 949, _, _ => g_2949
  | 950, _, _ => g_2950
  | 951, _, _ => g_2951
  | 952, _, _ => g_2952
  | 953, _, _ => g_2953
  | 954, _, _ => g_2954
  | 955, _, _ => g_2955
  | 956, _, _ => g_2956
  | 957, _, _ => g_2957
  | 958, _, _ => g_2958
  | 959, _, _ => g_2959
  | 960, _, _ => g_2960
  | 961, _, _ => g_2961
  | 962, _, _ => g_2962
  | 963, _, _ => g_2963
  | 964, _, _ => g_2964
  | 965, _, _ => g_2965
  | 966, _, _ => g_2966
  | 967, _, _ => g_2967
  | 968, _, _ => g_2968
  | 969, _, _ => g_2969
  | 970, _, _ => g_2970
  | 971, _, _ => g_2971
  | 972, _, _ => g_2972
  | 973, _, _ => g_2973
  | 974, _, _ => g_2974
  | 975, _, _ => g_2975
  | 976, _, _ => g_2976
  | 977, _, _ => g_2977
  | 978, _, _ => g_2978
  | 979, _, _ => g_2979
  | 980, _, _ => g_2980
  | 981, _, _ => g_2981
  | 982, _, _ => g_2982
  | 983, _, _ => g_2983
  | 984, _, _ => g_2984
  | 985, _, _ => g_2985
  | 986, _, _ => g_2986
  | 987, _, _ => g_2987
  | 988, _, _ => g_2988
  | 989, _, _ => g_2989
  | 990, _, _ => g_2990
  | 991, _, _ => g_2991
  | 992, _, _ => g_2992
  | 993, _, _ => g_2993
  | 994, _, _ => g_2994
  | 995, _, _ => g_2995
  | 996, _, _ => g_2996
  | 997, _, _ => g_2997
  | 998, _, _ => g_2998
  | 999, _, _ => g_2999
  | 1000, _, _ => g_3000
  | n + 1001, _, h2 => by omega

lemma blk_2 : ∀ m : ℕ, 2000 < m → m ≤ 3000 → goodr m := by
  intro m h1 h2
  have h := core_2 (m - 2000) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 2000 ≤ m)] at h
  exact h

set_option maxRecDepth 100000 in
lemma core_3 : ∀ k : ℕ, 1 ≤ k → k ≤ 1000 → goodr (k + 3000)
  | 0, h1, _ => by omega
  | 1, _, _ => g_3001
  | 2, _, _ => g_3002
  | 3, _, _ => g_3003
  | 4, _, _ => g_3004
  | 5, _, _ => g_3005
  | 6, _, _ => g_3006
  | 7, _, _ => g_3007
  | 8, _, _ => g_3008
  | 9, _, _ => g_3009
  | 10, _, _ => g_3010
  | 11, _, _ => g_3011
  | 12, _, _ => g_3012
  | 13, _, _ => g_3013
  | 14, _, _ => g_3014
  | 15, _, _ => g_3015
  | 16, _, _ => g_3016
  | 17, _, _ => g_3017
  | 18, _, _ => g_3018
  | 19, _, _ => g_3019
  | 20, _, _ => g_3020
  | 21, _, _ => g_3021
  | 22, _, _ => g_3022
  | 23, _, _ => g_3023
  | 24, _, _ => g_3024
  | 25, _, _ => g_3025
  | 26, _, _ => g_3026
  | 27, _, _ => g_3027
  | 28, _, _ => g_3028
  | 29, _, _ => g_3029
  | 30, _, _ => g_3030
  | 31, _, _ => g_3031
  | 32, _, _ => g_3032
  | 33, _, _ => g_3033
  | 34, _, _ => g_3034
  | 35, _, _ => g_3035
  | 36, _, _ => g_3036
  | 37, _, _ => g_3037
  | 38, _, _ => g_3038
  | 39, _, _ => g_3039
  | 40, _, _ => g_3040
  | 41, _, _ => g_3041
  | 42, _, _ => g_3042
  | 43, _, _ => g_3043
  | 44, _, _ => g_3044
  | 45, _, _ => g_3045
  | 46, _, _ => g_3046
  | 47, _, _ => g_3047
  | 48, _, _ => g_3048
  | 49, _, _ => g_3049
  | 50, _, _ => g_3050
  | 51, _, _ => g_3051
  | 52, _, _ => g_3052
  | 53, _, _ => g_3053
  | 54, _, _ => g_3054
  | 55, _, _ => g_3055
  | 56, _, _ => g_3056
  | 57, _, _ => g_3057
  | 58, _, _ => g_3058
  | 59, _, _ => g_3059
  | 60, _, _ => g_3060
  | 61, _, _ => g_3061
  | 62, _, _ => g_3062
  | 63, _, _ => g_3063
  | 64, _, _ => g_3064
  | 65, _, _ => g_3065
  | 66, _, _ => g_3066
  | 67, _, _ => g_3067
  | 68, _, _ => g_3068
  | 69, _, _ => g_3069
  | 70, _, _ => g_3070
  | 71, _, _ => g_3071
  | 72, _, _ => g_3072
  | 73, _, _ => g_3073
  | 74, _, _ => g_3074
  | 75, _, _ => g_3075
  | 76, _, _ => g_3076
  | 77, _, _ => g_3077
  | 78, _, _ => g_3078
  | 79, _, _ => g_3079
  | 80, _, _ => g_3080
  | 81, _, _ => g_3081
  | 82, _, _ => g_3082
  | 83, _, _ => g_3083
  | 84, _, _ => g_3084
  | 85, _, _ => g_3085
  | 86, _, _ => g_3086
  | 87, _, _ => g_3087
  | 88, _, _ => g_3088
  | 89, _, _ => g_3089
  | 90, _, _ => g_3090
  | 91, _, _ => g_3091
  | 92, _, _ => g_3092
  | 93, _, _ => g_3093
  | 94, _, _ => g_3094
  | 95, _, _ => g_3095
  | 96, _, _ => g_3096
  | 97, _, _ => g_3097
  | 98, _, _ => g_3098
  | 99, _, _ => g_3099
  | 100, _, _ => g_3100
  | 101, _, _ => g_3101
  | 102, _, _ => g_3102
  | 103, _, _ => g_3103
  | 104, _, _ => g_3104
  | 105, _, _ => g_3105
  | 106, _, _ => g_3106
  | 107, _, _ => g_3107
  | 108, _, _ => g_3108
  | 109, _, _ => g_3109
  | 110, _, _ => g_3110
  | 111, _, _ => g_3111
  | 112, _, _ => g_3112
  | 113, _, _ => g_3113
  | 114, _, _ => g_3114
  | 115, _, _ => g_3115
  | 116, _, _ => g_3116
  | 117, _, _ => g_3117
  | 118, _, _ => g_3118
  | 119, _, _ => g_3119
  | 120, _, _ => g_3120
  | 121, _, _ => g_3121
  | 122, _, _ => g_3122
  | 123, _, _ => g_3123
  | 124, _, _ => g_3124
  | 125, _, _ => g_3125
  | 126, _, _ => g_3126
  | 127, _, _ => g_3127
  | 128, _, _ => g_3128
  | 129, _, _ => g_3129
  | 130, _, _ => g_3130
  | 131, _, _ => g_3131
  | 132, _, _ => g_3132
  | 133, _, _ => g_3133
  | 134, _, _ => g_3134
  | 135, _, _ => g_3135
  | 136, _, _ => g_3136
  | 137, _, _ => g_3137
  | 138, _, _ => g_3138
  | 139, _, _ => g_3139
  | 140, _, _ => g_3140
  | 141, _, _ => g_3141
  | 142, _, _ => g_3142
  | 143, _, _ => g_3143
  | 144, _, _ => g_3144
  | 145, _, _ => g_3145
  | 146, _, _ => g_3146
  | 147, _, _ => g_3147
  | 148, _, _ => g_3148
  | 149, _, _ => g_3149
  | 150, _, _ => g_3150
  | 151, _, _ => g_3151
  | 152, _, _ => g_3152
  | 153, _, _ => g_3153
  | 154, _, _ => g_3154
  | 155, _, _ => g_3155
  | 156, _, _ => g_3156
  | 157, _, _ => g_3157
  | 158, _, _ => g_3158
  | 159, _, _ => g_3159
  | 160, _, _ => g_3160
  | 161, _, _ => g_3161
  | 162, _, _ => g_3162
  | 163, _, _ => g_3163
  | 164, _, _ => g_3164
  | 165, _, _ => g_3165
  | 166, _, _ => g_3166
  | 167, _, _ => g_3167
  | 168, _, _ => g_3168
  | 169, _, _ => g_3169
  | 170, _, _ => g_3170
  | 171, _, _ => g_3171
  | 172, _, _ => g_3172
  | 173, _, _ => g_3173
  | 174, _, _ => g_3174
  | 175, _, _ => g_3175
  | 176, _, _ => g_3176
  | 177, _, _ => g_3177
  | 178, _, _ => g_3178
  | 179, _, _ => g_3179
  | 180, _, _ => g_3180
  | 181, _, _ => g_3181
  | 182, _, _ => g_3182
  | 183, _, _ => g_3183
  | 184, _, _ => g_3184
  | 185, _, _ => g_3185
  | 186, _, _ => g_3186
  | 187, _, _ => g_3187
  | 188, _, _ => g_3188
  | 189, _, _ => g_3189
  | 190, _, _ => g_3190
  | 191, _, _ => g_3191
  | 192, _, _ => g_3192
  | 193, _, _ => g_3193
  | 194, _, _ => g_3194
  | 195, _, _ => g_3195
  | 196, _, _ => g_3196
  | 197, _, _ => g_3197
  | 198, _, _ => g_3198
  | 199, _, _ => g_3199
  | 200, _, _ => g_3200
  | 201, _, _ => g_3201
  | 202, _, _ => g_3202
  | 203, _, _ => g_3203
  | 204, _, _ => g_3204
  | 205, _, _ => g_3205
  | 206, _, _ => g_3206
  | 207, _, _ => g_3207
  | 208, _, _ => g_3208
  | 209, _, _ => g_3209
  | 210, _, _ => g_3210
  | 211, _, _ => g_3211
  | 212, _, _ => g_3212
  | 213, _, _ => g_3213
  | 214, _, _ => g_3214
  | 215, _, _ => g_3215
  | 216, _, _ => g_3216
  | 217, _, _ => g_3217
  | 218, _, _ => g_3218
  | 219, _, _ => g_3219
  | 220, _, _ => g_3220
  | 221, _, _ => g_3221
  | 222, _, _ => g_3222
  | 223, _, _ => g_3223
  | 224, _, _ => g_3224
  | 225, _, _ => g_3225
  | 226, _, _ => g_3226
  | 227, _, _ => g_3227
  | 228, _, _ => g_3228
  | 229, _, _ => g_3229
  | 230, _, _ => g_3230
  | 231, _, _ => g_3231
  | 232, _, _ => g_3232
  | 233, _, _ => g_3233
  | 234, _, _ => g_3234
  | 235, _, _ => g_3235
  | 236, _, _ => g_3236
  | 237, _, _ => g_3237
  | 238, _, _ => g_3238
  | 239, _, _ => g_3239
  | 240, _, _ => g_3240
  | 241, _, _ => g_3241
  | 242, _, _ => g_3242
  | 243, _, _ => g_3243
  | 244, _, _ => g_3244
  | 245, _, _ => g_3245
  | 246, _, _ => g_3246
  | 247, _, _ => g_3247
  | 248, _, _ => g_3248
  | 249, _, _ => g_3249
  | 250, _, _ => g_3250
  | 251, _, _ => g_3251
  | 252, _, _ => g_3252
  | 253, _, _ => g_3253
  | 254, _, _ => g_3254
  | 255, _, _ => g_3255
  | 256, _, _ => g_3256
  | 257, _, _ => g_3257
  | 258, _, _ => g_3258
  | 259, _, _ => g_3259
  | 260, _, _ => g_3260
  | 261, _, _ => g_3261
  | 262, _, _ => g_3262
  | 263, _, _ => g_3263
  | 264, _, _ => g_3264
  | 265, _, _ => g_3265
  | 266, _, _ => g_3266
  | 267, _, _ => g_3267
  | 268, _, _ => g_3268
  | 269, _, _ => g_3269
  | 270, _, _ => g_3270
  | 271, _, _ => g_3271
  | 272, _, _ => g_3272
  | 273, _, _ => g_3273
  | 274, _, _ => g_3274
  | 275, _, _ => g_3275
  | 276, _, _ => g_3276
  | 277, _, _ => g_3277
  | 278, _, _ => g_3278
  | 279, _, _ => g_3279
  | 280, _, _ => g_3280
  | 281, _, _ => g_3281
  | 282, _, _ => g_3282
  | 283, _, _ => g_3283
  | 284, _, _ => g_3284
  | 285, _, _ => g_3285
  | 286, _, _ => g_3286
  | 287, _, _ => g_3287
  | 288, _, _ => g_3288
  | 289, _, _ => g_3289
  | 290, _, _ => g_3290
  | 291, _, _ => g_3291
  | 292, _, _ => g_3292
  | 293, _, _ => g_3293
  | 294, _, _ => g_3294
  | 295, _, _ => g_3295
  | 296, _, _ => g_3296
  | 297, _, _ => g_3297
  | 298, _, _ => g_3298
  | 299, _, _ => g_3299
  | 300, _, _ => g_3300
  | 301, _, _ => g_3301
  | 302, _, _ => g_3302
  | 303, _, _ => g_3303
  | 304, _, _ => g_3304
  | 305, _, _ => g_3305
  | 306, _, _ => g_3306
  | 307, _, _ => g_3307
  | 308, _, _ => g_3308
  | 309, _, _ => g_3309
  | 310, _, _ => g_3310
  | 311, _, _ => g_3311
  | 312, _, _ => g_3312
  | 313, _, _ => g_3313
  | 314, _, _ => g_3314
  | 315, _, _ => g_3315
  | 316, _, _ => g_3316
  | 317, _, _ => g_3317
  | 318, _, _ => g_3318
  | 319, _, _ => g_3319
  | 320, _, _ => g_3320
  | 321, _, _ => g_3321
  | 322, _, _ => g_3322
  | 323, _, _ => g_3323
  | 324, _, _ => g_3324
  | 325, _, _ => g_3325
  | 326, _, _ => g_3326
  | 327, _, _ => g_3327
  | 328, _, _ => g_3328
  | 329, _, _ => g_3329
  | 330, _, _ => g_3330
  | 331, _, _ => g_3331
  | 332, _, _ => g_3332
  | 333, _, _ => g_3333
  | 334, _, _ => g_3334
  | 335, _, _ => g_3335
  | 336, _, _ => g_3336
  | 337, _, _ => g_3337
  | 338, _, _ => g_3338
  | 339, _, _ => g_3339
  | 340, _, _ => g_3340
  | 341, _, _ => g_3341
  | 342, _, _ => g_3342
  | 343, _, _ => g_3343
  | 344, _, _ => g_3344
  | 345, _, _ => g_3345
  | 346, _, _ => g_3346
  | 347, _, _ => g_3347
  | 348, _, _ => g_3348
  | 349, _, _ => g_3349
  | 350, _, _ => g_3350
  | 351, _, _ => g_3351
  | 352, _, _ => g_3352
  | 353, _, _ => g_3353
  | 354, _, _ => g_3354
  | 355, _, _ => g_3355
  | 356, _, _ => g_3356
  | 357, _, _ => g_3357
  | 358, _, _ => g_3358
  | 359, _, _ => g_3359
  | 360, _, _ => g_3360
  | 361, _, _ => g_3361
  | 362, _, _ => g_3362
  | 363, _, _ => g_3363
  | 364, _, _ => g_3364
  | 365, _, _ => g_3365
  | 366, _, _ => g_3366
  | 367, _, _ => g_3367
  | 368, _, _ => g_3368
  | 369, _, _ => g_3369
  | 370, _, _ => g_3370
  | 371, _, _ => g_3371
  | 372, _, _ => g_3372
  | 373, _, _ => g_3373
  | 374, _, _ => g_3374
  | 375, _, _ => g_3375
  | 376, _, _ => g_3376
  | 377, _, _ => g_3377
  | 378, _, _ => g_3378
  | 379, _, _ => g_3379
  | 380, _, _ => g_3380
  | 381, _, _ => g_3381
  | 382, _, _ => g_3382
  | 383, _, _ => g_3383
  | 384, _, _ => g_3384
  | 385, _, _ => g_3385
  | 386, _, _ => g_3386
  | 387, _, _ => g_3387
  | 388, _, _ => g_3388
  | 389, _, _ => g_3389
  | 390, _, _ => g_3390
  | 391, _, _ => g_3391
  | 392, _, _ => g_3392
  | 393, _, _ => g_3393
  | 394, _, _ => g_3394
  | 395, _, _ => g_3395
  | 396, _, _ => g_3396
  | 397, _, _ => g_3397
  | 398, _, _ => g_3398
  | 399, _, _ => g_3399
  | 400, _, _ => g_3400
  | 401, _, _ => g_3401
  | 402, _, _ => g_3402
  | 403, _, _ => g_3403
  | 404, _, _ => g_3404
  | 405, _, _ => g_3405
  | 406, _, _ => g_3406
  | 407, _, _ => g_3407
  | 408, _, _ => g_3408
  | 409, _, _ => g_3409
  | 410, _, _ => g_3410
  | 411, _, _ => g_3411
  | 412, _, _ => g_3412
  | 413, _, _ => g_3413
  | 414, _, _ => g_3414
  | 415, _, _ => g_3415
  | 416, _, _ => g_3416
  | 417, _, _ => g_3417
  | 418, _, _ => g_3418
  | 419, _, _ => g_3419
  | 420, _, _ => g_3420
  | 421, _, _ => g_3421
  | 422, _, _ => g_3422
  | 423, _, _ => g_3423
  | 424, _, _ => g_3424
  | 425, _, _ => g_3425
  | 426, _, _ => g_3426
  | 427, _, _ => g_3427
  | 428, _, _ => g_3428
  | 429, _, _ => g_3429
  | 430, _, _ => g_3430
  | 431, _, _ => g_3431
  | 432, _, _ => g_3432
  | 433, _, _ => g_3433
  | 434, _, _ => g_3434
  | 435, _, _ => g_3435
  | 436, _, _ => g_3436
  | 437, _, _ => g_3437
  | 438, _, _ => g_3438
  | 439, _, _ => g_3439
  | 440, _, _ => g_3440
  | 441, _, _ => g_3441
  | 442, _, _ => g_3442
  | 443, _, _ => g_3443
  | 444, _, _ => g_3444
  | 445, _, _ => g_3445
  | 446, _, _ => g_3446
  | 447, _, _ => g_3447
  | 448, _, _ => g_3448
  | 449, _, _ => g_3449
  | 450, _, _ => g_3450
  | 451, _, _ => g_3451
  | 452, _, _ => g_3452
  | 453, _, _ => g_3453
  | 454, _, _ => g_3454
  | 455, _, _ => g_3455
  | 456, _, _ => g_3456
  | 457, _, _ => g_3457
  | 458, _, _ => g_3458
  | 459, _, _ => g_3459
  | 460, _, _ => g_3460
  | 461, _, _ => g_3461
  | 462, _, _ => g_3462
  | 463, _, _ => g_3463
  | 464, _, _ => g_3464
  | 465, _, _ => g_3465
  | 466, _, _ => g_3466
  | 467, _, _ => g_3467
  | 468, _, _ => g_3468
  | 469, _, _ => g_3469
  | 470, _, _ => g_3470
  | 471, _, _ => g_3471
  | 472, _, _ => g_3472
  | 473, _, _ => g_3473
  | 474, _, _ => g_3474
  | 475, _, _ => g_3475
  | 476, _, _ => g_3476
  | 477, _, _ => g_3477
  | 478, _, _ => g_3478
  | 479, _, _ => g_3479
  | 480, _, _ => g_3480
  | 481, _, _ => g_3481
  | 482, _, _ => g_3482
  | 483, _, _ => g_3483
  | 484, _, _ => g_3484
  | 485, _, _ => g_3485
  | 486, _, _ => g_3486
  | 487, _, _ => g_3487
  | 488, _, _ => g_3488
  | 489, _, _ => g_3489
  | 490, _, _ => g_3490
  | 491, _, _ => g_3491
  | 492, _, _ => g_3492
  | 493, _, _ => g_3493
  | 494, _, _ => g_3494
  | 495, _, _ => g_3495
  | 496, _, _ => g_3496
  | 497, _, _ => g_3497
  | 498, _, _ => g_3498
  | 499, _, _ => g_3499
  | 500, _, _ => g_3500
  | 501, _, _ => g_3501
  | 502, _, _ => g_3502
  | 503, _, _ => g_3503
  | 504, _, _ => g_3504
  | 505, _, _ => g_3505
  | 506, _, _ => g_3506
  | 507, _, _ => g_3507
  | 508, _, _ => g_3508
  | 509, _, _ => g_3509
  | 510, _, _ => g_3510
  | 511, _, _ => g_3511
  | 512, _, _ => g_3512
  | 513, _, _ => g_3513
  | 514, _, _ => g_3514
  | 515, _, _ => g_3515
  | 516, _, _ => g_3516
  | 517, _, _ => g_3517
  | 518, _, _ => g_3518
  | 519, _, _ => g_3519
  | 520, _, _ => g_3520
  | 521, _, _ => g_3521
  | 522, _, _ => g_3522
  | 523, _, _ => g_3523
  | 524, _, _ => g_3524
  | 525, _, _ => g_3525
  | 526, _, _ => g_3526
  | 527, _, _ => g_3527
  | 528, _, _ => g_3528
  | 529, _, _ => g_3529
  | 530, _, _ => g_3530
  | 531, _, _ => g_3531
  | 532, _, _ => g_3532
  | 533, _, _ => g_3533
  | 534, _, _ => g_3534
  | 535, _, _ => g_3535
  | 536, _, _ => g_3536
  | 537, _, _ => g_3537
  | 538, _, _ => g_3538
  | 539, _, _ => g_3539
  | 540, _, _ => g_3540
  | 541, _, _ => g_3541
  | 542, _, _ => g_3542
  | 543, _, _ => g_3543
  | 544, _, _ => g_3544
  | 545, _, _ => g_3545
  | 546, _, _ => g_3546
  | 547, _, _ => g_3547
  | 548, _, _ => g_3548
  | 549, _, _ => g_3549
  | 550, _, _ => g_3550
  | 551, _, _ => g_3551
  | 552, _, _ => g_3552
  | 553, _, _ => g_3553
  | 554, _, _ => g_3554
  | 555, _, _ => g_3555
  | 556, _, _ => g_3556
  | 557, _, _ => g_3557
  | 558, _, _ => g_3558
  | 559, _, _ => g_3559
  | 560, _, _ => g_3560
  | 561, _, _ => g_3561
  | 562, _, _ => g_3562
  | 563, _, _ => g_3563
  | 564, _, _ => g_3564
  | 565, _, _ => g_3565
  | 566, _, _ => g_3566
  | 567, _, _ => g_3567
  | 568, _, _ => g_3568
  | 569, _, _ => g_3569
  | 570, _, _ => g_3570
  | 571, _, _ => g_3571
  | 572, _, _ => g_3572
  | 573, _, _ => g_3573
  | 574, _, _ => g_3574
  | 575, _, _ => g_3575
  | 576, _, _ => g_3576
  | 577, _, _ => g_3577
  | 578, _, _ => g_3578
  | 579, _, _ => g_3579
  | 580, _, _ => g_3580
  | 581, _, _ => g_3581
  | 582, _, _ => g_3582
  | 583, _, _ => g_3583
  | 584, _, _ => g_3584
  | 585, _, _ => g_3585
  | 586, _, _ => g_3586
  | 587, _, _ => g_3587
  | 588, _, _ => g_3588
  | 589, _, _ => g_3589
  | 590, _, _ => g_3590
  | 591, _, _ => g_3591
  | 592, _, _ => g_3592
  | 593, _, _ => g_3593
  | 594, _, _ => g_3594
  | 595, _, _ => g_3595
  | 596, _, _ => g_3596
  | 597, _, _ => g_3597
  | 598, _, _ => g_3598
  | 599, _, _ => g_3599
  | 600, _, _ => g_3600
  | 601, _, _ => g_3601
  | 602, _, _ => g_3602
  | 603, _, _ => g_3603
  | 604, _, _ => g_3604
  | 605, _, _ => g_3605
  | 606, _, _ => g_3606
  | 607, _, _ => g_3607
  | 608, _, _ => g_3608
  | 609, _, _ => g_3609
  | 610, _, _ => g_3610
  | 611, _, _ => g_3611
  | 612, _, _ => g_3612
  | 613, _, _ => g_3613
  | 614, _, _ => g_3614
  | 615, _, _ => g_3615
  | 616, _, _ => g_3616
  | 617, _, _ => g_3617
  | 618, _, _ => g_3618
  | 619, _, _ => g_3619
  | 620, _, _ => g_3620
  | 621, _, _ => g_3621
  | 622, _, _ => g_3622
  | 623, _, _ => g_3623
  | 624, _, _ => g_3624
  | 625, _, _ => g_3625
  | 626, _, _ => g_3626
  | 627, _, _ => g_3627
  | 628, _, _ => g_3628
  | 629, _, _ => g_3629
  | 630, _, _ => g_3630
  | 631, _, _ => g_3631
  | 632, _, _ => g_3632
  | 633, _, _ => g_3633
  | 634, _, _ => g_3634
  | 635, _, _ => g_3635
  | 636, _, _ => g_3636
  | 637, _, _ => g_3637
  | 638, _, _ => g_3638
  | 639, _, _ => g_3639
  | 640, _, _ => g_3640
  | 641, _, _ => g_3641
  | 642, _, _ => g_3642
  | 643, _, _ => g_3643
  | 644, _, _ => g_3644
  | 645, _, _ => g_3645
  | 646, _, _ => g_3646
  | 647, _, _ => g_3647
  | 648, _, _ => g_3648
  | 649, _, _ => g_3649
  | 650, _, _ => g_3650
  | 651, _, _ => g_3651
  | 652, _, _ => g_3652
  | 653, _, _ => g_3653
  | 654, _, _ => g_3654
  | 655, _, _ => g_3655
  | 656, _, _ => g_3656
  | 657, _, _ => g_3657
  | 658, _, _ => g_3658
  | 659, _, _ => g_3659
  | 660, _, _ => g_3660
  | 661, _, _ => g_3661
  | 662, _, _ => g_3662
  | 663, _, _ => g_3663
  | 664, _, _ => g_3664
  | 665, _, _ => g_3665
  | 666, _, _ => g_3666
  | 667, _, _ => g_3667
  | 668, _, _ => g_3668
  | 669, _, _ => g_3669
  | 670, _, _ => g_3670
  | 671, _, _ => g_3671
  | 672, _, _ => g_3672
  | 673, _, _ => g_3673
  | 674, _, _ => g_3674
  | 675, _, _ => g_3675
  | 676, _, _ => g_3676
  | 677, _, _ => g_3677
  | 678, _, _ => g_3678
  | 679, _, _ => g_3679
  | 680, _, _ => g_3680
  | 681, _, _ => g_3681
  | 682, _, _ => g_3682
  | 683, _, _ => g_3683
  | 684, _, _ => g_3684
  | 685, _, _ => g_3685
  | 686, _, _ => g_3686
  | 687, _, _ => g_3687
  | 688, _, _ => g_3688
  | 689, _, _ => g_3689
  | 690, _, _ => g_3690
  | 691, _, _ => g_3691
  | 692, _, _ => g_3692
  | 693, _, _ => g_3693
  | 694, _, _ => g_3694
  | 695, _, _ => g_3695
  | 696, _, _ => g_3696
  | 697, _, _ => g_3697
  | 698, _, _ => g_3698
  | 699, _, _ => g_3699
  | 700, _, _ => g_3700
  | 701, _, _ => g_3701
  | 702, _, _ => g_3702
  | 703, _, _ => g_3703
  | 704, _, _ => g_3704
  | 705, _, _ => g_3705
  | 706, _, _ => g_3706
  | 707, _, _ => g_3707
  | 708, _, _ => g_3708
  | 709, _, _ => g_3709
  | 710, _, _ => g_3710
  | 711, _, _ => g_3711
  | 712, _, _ => g_3712
  | 713, _, _ => g_3713
  | 714, _, _ => g_3714
  | 715, _, _ => g_3715
  | 716, _, _ => g_3716
  | 717, _, _ => g_3717
  | 718, _, _ => g_3718
  | 719, _, _ => g_3719
  | 720, _, _ => g_3720
  | 721, _, _ => g_3721
  | 722, _, _ => g_3722
  | 723, _, _ => g_3723
  | 724, _, _ => g_3724
  | 725, _, _ => g_3725
  | 726, _, _ => g_3726
  | 727, _, _ => g_3727
  | 728, _, _ => g_3728
  | 729, _, _ => g_3729
  | 730, _, _ => g_3730
  | 731, _, _ => g_3731
  | 732, _, _ => g_3732
  | 733, _, _ => g_3733
  | 734, _, _ => g_3734
  | 735, _, _ => g_3735
  | 736, _, _ => g_3736
  | 737, _, _ => g_3737
  | 738, _, _ => g_3738
  | 739, _, _ => g_3739
  | 740, _, _ => g_3740
  | 741, _, _ => g_3741
  | 742, _, _ => g_3742
  | 743, _, _ => g_3743
  | 744, _, _ => g_3744
  | 745, _, _ => g_3745
  | 746, _, _ => g_3746
  | 747, _, _ => g_3747
  | 748, _, _ => g_3748
  | 749, _, _ => g_3749
  | 750, _, _ => g_3750
  | 751, _, _ => g_3751
  | 752, _, _ => g_3752
  | 753, _, _ => g_3753
  | 754, _, _ => g_3754
  | 755, _, _ => g_3755
  | 756, _, _ => g_3756
  | 757, _, _ => g_3757
  | 758, _, _ => g_3758
  | 759, _, _ => g_3759
  | 760, _, _ => g_3760
  | 761, _, _ => g_3761
  | 762, _, _ => g_3762
  | 763, _, _ => g_3763
  | 764, _, _ => g_3764
  | 765, _, _ => g_3765
  | 766, _, _ => g_3766
  | 767, _, _ => g_3767
  | 768, _, _ => g_3768
  | 769, _, _ => g_3769
  | 770, _, _ => g_3770
  | 771, _, _ => g_3771
  | 772, _, _ => g_3772
  | 773, _, _ => g_3773
  | 774, _, _ => g_3774
  | 775, _, _ => g_3775
  | 776, _, _ => g_3776
  | 777, _, _ => g_3777
  | 778, _, _ => g_3778
  | 779, _, _ => g_3779
  | 780, _, _ => g_3780
  | 781, _, _ => g_3781
  | 782, _, _ => g_3782
  | 783, _, _ => g_3783
  | 784, _, _ => g_3784
  | 785, _, _ => g_3785
  | 786, _, _ => g_3786
  | 787, _, _ => g_3787
  | 788, _, _ => g_3788
  | 789, _, _ => g_3789
  | 790, _, _ => g_3790
  | 791, _, _ => g_3791
  | 792, _, _ => g_3792
  | 793, _, _ => g_3793
  | 794, _, _ => g_3794
  | 795, _, _ => g_3795
  | 796, _, _ => g_3796
  | 797, _, _ => g_3797
  | 798, _, _ => g_3798
  | 799, _, _ => g_3799
  | 800, _, _ => g_3800
  | 801, _, _ => g_3801
  | 802, _, _ => g_3802
  | 803, _, _ => g_3803
  | 804, _, _ => g_3804
  | 805, _, _ => g_3805
  | 806, _, _ => g_3806
  | 807, _, _ => g_3807
  | 808, _, _ => g_3808
  | 809, _, _ => g_3809
  | 810, _, _ => g_3810
  | 811, _, _ => g_3811
  | 812, _, _ => g_3812
  | 813, _, _ => g_3813
  | 814, _, _ => g_3814
  | 815, _, _ => g_3815
  | 816, _, _ => g_3816
  | 817, _, _ => g_3817
  | 818, _, _ => g_3818
  | 819, _, _ => g_3819
  | 820, _, _ => g_3820
  | 821, _, _ => g_3821
  | 822, _, _ => g_3822
  | 823, _, _ => g_3823
  | 824, _, _ => g_3824
  | 825, _, _ => g_3825
  | 826, _, _ => g_3826
  | 827, _, _ => g_3827
  | 828, _, _ => g_3828
  | 829, _, _ => g_3829
  | 830, _, _ => g_3830
  | 831, _, _ => g_3831
  | 832, _, _ => g_3832
  | 833, _, _ => g_3833
  | 834, _, _ => g_3834
  | 835, _, _ => g_3835
  | 836, _, _ => g_3836
  | 837, _, _ => g_3837
  | 838, _, _ => g_3838
  | 839, _, _ => g_3839
  | 840, _, _ => g_3840
  | 841, _, _ => g_3841
  | 842, _, _ => g_3842
  | 843, _, _ => g_3843
  | 844, _, _ => g_3844
  | 845, _, _ => g_3845
  | 846, _, _ => g_3846
  | 847, _, _ => g_3847
  | 848, _, _ => g_3848
  | 849, _, _ => g_3849
  | 850, _, _ => g_3850
  | 851, _, _ => g_3851
  | 852, _, _ => g_3852
  | 853, _, _ => g_3853
  | 854, _, _ => g_3854
  | 855, _, _ => g_3855
  | 856, _, _ => g_3856
  | 857, _, _ => g_3857
  | 858, _, _ => g_3858
  | 859, _, _ => g_3859
  | 860, _, _ => g_3860
  | 861, _, _ => g_3861
  | 862, _, _ => g_3862
  | 863, _, _ => g_3863
  | 864, _, _ => g_3864
  | 865, _, _ => g_3865
  | 866, _, _ => g_3866
  | 867, _, _ => g_3867
  | 868, _, _ => g_3868
  | 869, _, _ => g_3869
  | 870, _, _ => g_3870
  | 871, _, _ => g_3871
  | 872, _, _ => g_3872
  | 873, _, _ => g_3873
  | 874, _, _ => g_3874
  | 875, _, _ => g_3875
  | 876, _, _ => g_3876
  | 877, _, _ => g_3877
  | 878, _, _ => g_3878
  | 879, _, _ => g_3879
  | 880, _, _ => g_3880
  | 881, _, _ => g_3881
  | 882, _, _ => g_3882
  | 883, _, _ => g_3883
  | 884, _, _ => g_3884
  | 885, _, _ => g_3885
  | 886, _, _ => g_3886
  | 887, _, _ => g_3887
  | 888, _, _ => g_3888
  | 889, _, _ => g_3889
  | 890, _, _ => g_3890
  | 891, _, _ => g_3891
  | 892, _, _ => g_3892
  | 893, _, _ => g_3893
  | 894, _, _ => g_3894
  | 895, _, _ => g_3895
  | 896, _, _ => g_3896
  | 897, _, _ => g_3897
  | 898, _, _ => g_3898
  | 899, _, _ => g_3899
  | 900, _, _ => g_3900
  | 901, _, _ => g_3901
  | 902, _, _ => g_3902
  | 903, _, _ => g_3903
  | 904, _, _ => g_3904
  | 905, _, _ => g_3905
  | 906, _, _ => g_3906
  | 907, _, _ => g_3907
  | 908, _, _ => g_3908
  | 909, _, _ => g_3909
  | 910, _, _ => g_3910
  | 911, _, _ => g_3911
  | 912, _, _ => g_3912
  | 913, _, _ => g_3913
  | 914, _, _ => g_3914
  | 915, _, _ => g_3915
  | 916, _, _ => g_3916
  | 917, _, _ => g_3917
  | 918, _, _ => g_3918
  | 919, _, _ => g_3919
  | 920, _, _ => g_3920
  | 921, _, _ => g_3921
  | 922, _, _ => g_3922
  | 923, _, _ => g_3923
  | 924, _, _ => g_3924
  | 925, _, _ => g_3925
  | 926, _, _ => g_3926
  | 927, _, _ => g_3927
  | 928, _, _ => g_3928
  | 929, _, _ => g_3929
  | 930, _, _ => g_3930
  | 931, _, _ => g_3931
  | 932, _, _ => g_3932
  | 933, _, _ => g_3933
  | 934, _, _ => g_3934
  | 935, _, _ => g_3935
  | 936, _, _ => g_3936
  | 937, _, _ => g_3937
  | 938, _, _ => g_3938
  | 939, _, _ => g_3939
  | 940, _, _ => g_3940
  | 941, _, _ => g_3941
  | 942, _, _ => g_3942
  | 943, _, _ => g_3943
  | 944, _, _ => g_3944
  | 945, _, _ => g_3945
  | 946, _, _ => g_3946
  | 947, _, _ => g_3947
  | 948, _, _ => g_3948
  | 949, _, _ => g_3949
  | 950, _, _ => g_3950
  | 951, _, _ => g_3951
  | 952, _, _ => g_3952
  | 953, _, _ => g_3953
  | 954, _, _ => g_3954
  | 955, _, _ => g_3955
  | 956, _, _ => g_3956
  | 957, _, _ => g_3957
  | 958, _, _ => g_3958
  | 959, _, _ => g_3959
  | 960, _, _ => g_3960
  | 961, _, _ => g_3961
  | 962, _, _ => g_3962
  | 963, _, _ => g_3963
  | 964, _, _ => g_3964
  | 965, _, _ => g_3965
  | 966, _, _ => g_3966
  | 967, _, _ => g_3967
  | 968, _, _ => g_3968
  | 969, _, _ => g_3969
  | 970, _, _ => g_3970
  | 971, _, _ => g_3971
  | 972, _, _ => g_3972
  | 973, _, _ => g_3973
  | 974, _, _ => g_3974
  | 975, _, _ => g_3975
  | 976, _, _ => g_3976
  | 977, _, _ => g_3977
  | 978, _, _ => g_3978
  | 979, _, _ => g_3979
  | 980, _, _ => g_3980
  | 981, _, _ => g_3981
  | 982, _, _ => g_3982
  | 983, _, _ => g_3983
  | 984, _, _ => g_3984
  | 985, _, _ => g_3985
  | 986, _, _ => g_3986
  | 987, _, _ => g_3987
  | 988, _, _ => g_3988
  | 989, _, _ => g_3989
  | 990, _, _ => g_3990
  | 991, _, _ => g_3991
  | 992, _, _ => g_3992
  | 993, _, _ => g_3993
  | 994, _, _ => g_3994
  | 995, _, _ => g_3995
  | 996, _, _ => g_3996
  | 997, _, _ => g_3997
  | 998, _, _ => g_3998
  | 999, _, _ => g_3999
  | 1000, _, _ => g_4000
  | n + 1001, _, h2 => by omega

lemma blk_3 : ∀ m : ℕ, 3000 < m → m ≤ 4000 → goodr m := by
  intro m h1 h2
  have h := core_3 (m - 3000) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 3000 ≤ m)] at h
  exact h

set_option maxRecDepth 100000 in
lemma core_4 : ∀ k : ℕ, 1 ≤ k → k ≤ 1000 → goodr (k + 4000)
  | 0, h1, _ => by omega
  | 1, _, _ => g_4001
  | 2, _, _ => g_4002
  | 3, _, _ => g_4003
  | 4, _, _ => g_4004
  | 5, _, _ => g_4005
  | 6, _, _ => g_4006
  | 7, _, _ => g_4007
  | 8, _, _ => g_4008
  | 9, _, _ => g_4009
  | 10, _, _ => g_4010
  | 11, _, _ => g_4011
  | 12, _, _ => g_4012
  | 13, _, _ => g_4013
  | 14, _, _ => g_4014
  | 15, _, _ => g_4015
  | 16, _, _ => g_4016
  | 17, _, _ => g_4017
  | 18, _, _ => g_4018
  | 19, _, _ => g_4019
  | 20, _, _ => g_4020
  | 21, _, _ => g_4021
  | 22, _, _ => g_4022
  | 23, _, _ => g_4023
  | 24, _, _ => g_4024
  | 25, _, _ => g_4025
  | 26, _, _ => g_4026
  | 27, _, _ => g_4027
  | 28, _, _ => g_4028
  | 29, _, _ => g_4029
  | 30, _, _ => g_4030
  | 31, _, _ => g_4031
  | 32, _, _ => g_4032
  | 33, _, _ => g_4033
  | 34, _, _ => g_4034
  | 35, _, _ => g_4035
  | 36, _, _ => g_4036
  | 37, _, _ => g_4037
  | 38, _, _ => g_4038
  | 39, _, _ => g_4039
  | 40, _, _ => g_4040
  | 41, _, _ => g_4041
  | 42, _, _ => g_4042
  | 43, _, _ => g_4043
  | 44, _, _ => g_4044
  | 45, _, _ => g_4045
  | 46, _, _ => g_4046
  | 47, _, _ => g_4047
  | 48, _, _ => g_4048
  | 49, _, _ => g_4049
  | 50, _, _ => g_4050
  | 51, _, _ => g_4051
  | 52, _, _ => g_4052
  | 53, _, _ => g_4053
  | 54, _, _ => g_4054
  | 55, _, _ => g_4055
  | 56, _, _ => g_4056
  | 57, _, _ => g_4057
  | 58, _, _ => g_4058
  | 59, _, _ => g_4059
  | 60, _, _ => g_4060
  | 61, _, _ => g_4061
  | 62, _, _ => g_4062
  | 63, _, _ => g_4063
  | 64, _, _ => g_4064
  | 65, _, _ => g_4065
  | 66, _, _ => g_4066
  | 67, _, _ => g_4067
  | 68, _, _ => g_4068
  | 69, _, _ => g_4069
  | 70, _, _ => g_4070
  | 71, _, _ => g_4071
  | 72, _, _ => g_4072
  | 73, _, _ => g_4073
  | 74, _, _ => g_4074
  | 75, _, _ => g_4075
  | 76, _, _ => g_4076
  | 77, _, _ => g_4077
  | 78, _, _ => g_4078
  | 79, _, _ => g_4079
  | 80, _, _ => g_4080
  | 81, _, _ => g_4081
  | 82, _, _ => g_4082
  | 83, _, _ => g_4083
  | 84, _, _ => g_4084
  | 85, _, _ => g_4085
  | 86, _, _ => g_4086
  | 87, _, _ => g_4087
  | 88, _, _ => g_4088
  | 89, _, _ => g_4089
  | 90, _, _ => g_4090
  | 91, _, _ => g_4091
  | 92, _, _ => g_4092
  | 93, _, _ => g_4093
  | 94, _, _ => g_4094
  | 95, _, _ => g_4095
  | 96, _, _ => g_4096
  | 97, _, _ => g_4097
  | 98, _, _ => g_4098
  | 99, _, _ => g_4099
  | 100, _, _ => g_4100
  | 101, _, _ => g_4101
  | 102, _, _ => g_4102
  | 103, _, _ => g_4103
  | 104, _, _ => g_4104
  | 105, _, _ => g_4105
  | 106, _, _ => g_4106
  | 107, _, _ => g_4107
  | 108, _, _ => g_4108
  | 109, _, _ => g_4109
  | 110, _, _ => g_4110
  | 111, _, _ => g_4111
  | 112, _, _ => g_4112
  | 113, _, _ => g_4113
  | 114, _, _ => g_4114
  | 115, _, _ => g_4115
  | 116, _, _ => g_4116
  | 117, _, _ => g_4117
  | 118, _, _ => g_4118
  | 119, _, _ => g_4119
  | 120, _, _ => g_4120
  | 121, _, _ => g_4121
  | 122, _, _ => g_4122
  | 123, _, _ => g_4123
  | 124, _, _ => g_4124
  | 125, _, _ => g_4125
  | 126, _, _ => g_4126
  | 127, _, _ => g_4127
  | 128, _, _ => g_4128
  | 129, _, _ => g_4129
  | 130, _, _ => g_4130
  | 131, _, _ => g_4131
  | 132, _, _ => g_4132
  | 133, _, _ => g_4133
  | 134, _, _ => g_4134
  | 135, _, _ => g_4135
  | 136, _, _ => g_4136
  | 137, _, _ => g_4137
  | 138, _, _ => g_4138
  | 139, _, _ => g_4139
  | 140, _, _ => g_4140
  | 141, _, _ => g_4141
  | 142, _, _ => g_4142
  | 143, _, _ => g_4143
  | 144, _, _ => g_4144
  | 145, _, _ => g_4145
  | 146, _, _ => g_4146
  | 147, _, _ => g_4147
  | 148, _, _ => g_4148
  | 149, _, _ => g_4149
  | 150, _, _ => g_4150
  | 151, _, _ => g_4151
  | 152, _, _ => g_4152
  | 153, _, _ => g_4153
  | 154, _, _ => g_4154
  | 155, _, _ => g_4155
  | 156, _, _ => g_4156
  | 157, _, _ => g_4157
  | 158, _, _ => g_4158
  | 159, _, _ => g_4159
  | 160, _, _ => g_4160
  | 161, _, _ => g_4161
  | 162, _, _ => g_4162
  | 163, _, _ => g_4163
  | 164, _, _ => g_4164
  | 165, _, _ => g_4165
  | 166, _, _ => g_4166
  | 167, _, _ => g_4167
  | 168, _, _ => g_4168
  | 169, _, _ => g_4169
  | 170, _, _ => g_4170
  | 171, _, _ => g_4171
  | 172, _, _ => g_4172
  | 173, _, _ => g_4173
  | 174, _, _ => g_4174
  | 175, _, _ => g_4175
  | 176, _, _ => g_4176
  | 177, _, _ => g_4177
  | 178, _, _ => g_4178
  | 179, _, _ => g_4179
  | 180, _, _ => g_4180
  | 181, _, _ => g_4181
  | 182, _, _ => g_4182
  | 183, _, _ => g_4183
  | 184, _, _ => g_4184
  | 185, _, _ => g_4185
  | 186, _, _ => g_4186
  | 187, _, _ => g_4187
  | 188, _, _ => g_4188
  | 189, _, _ => g_4189
  | 190, _, _ => g_4190
  | 191, _, _ => g_4191
  | 192, _, _ => g_4192
  | 193, _, _ => g_4193
  | 194, _, _ => g_4194
  | 195, _, _ => g_4195
  | 196, _, _ => g_4196
  | 197, _, _ => g_4197
  | 198, _, _ => g_4198
  | 199, _, _ => g_4199
  | 200, _, _ => g_4200
  | 201, _, _ => g_4201
  | 202, _, _ => g_4202
  | 203, _, _ => g_4203
  | 204, _, _ => g_4204
  | 205, _, _ => g_4205
  | 206, _, _ => g_4206
  | 207, _, _ => g_4207
  | 208, _, _ => g_4208
  | 209, _, _ => g_4209
  | 210, _, _ => g_4210
  | 211, _, _ => g_4211
  | 212, _, _ => g_4212
  | 213, _, _ => g_4213
  | 214, _, _ => g_4214
  | 215, _, _ => g_4215
  | 216, _, _ => g_4216
  | 217, _, _ => g_4217
  | 218, _, _ => g_4218
  | 219, _, _ => g_4219
  | 220, _, _ => g_4220
  | 221, _, _ => g_4221
  | 222, _, _ => g_4222
  | 223, _, _ => g_4223
  | 224, _, _ => g_4224
  | 225, _, _ => g_4225
  | 226, _, _ => g_4226
  | 227, _, _ => g_4227
  | 228, _, _ => g_4228
  | 229, _, _ => g_4229
  | 230, _, _ => g_4230
  | 231, _, _ => g_4231
  | 232, _, _ => g_4232
  | 233, _, _ => g_4233
  | 234, _, _ => g_4234
  | 235, _, _ => g_4235
  | 236, _, _ => g_4236
  | 237, _, _ => g_4237
  | 238, _, _ => g_4238
  | 239, _, _ => g_4239
  | 240, _, _ => g_4240
  | 241, _, _ => g_4241
  | 242, _, _ => g_4242
  | 243, _, _ => g_4243
  | 244, _, _ => g_4244
  | 245, _, _ => g_4245
  | 246, _, _ => g_4246
  | 247, _, _ => g_4247
  | 248, _, _ => g_4248
  | 249, _, _ => g_4249
  | 250, _, _ => g_4250
  | 251, _, _ => g_4251
  | 252, _, _ => g_4252
  | 253, _, _ => g_4253
  | 254, _, _ => g_4254
  | 255, _, _ => g_4255
  | 256, _, _ => g_4256
  | 257, _, _ => g_4257
  | 258, _, _ => g_4258
  | 259, _, _ => g_4259
  | 260, _, _ => g_4260
  | 261, _, _ => g_4261
  | 262, _, _ => g_4262
  | 263, _, _ => g_4263
  | 264, _, _ => g_4264
  | 265, _, _ => g_4265
  | 266, _, _ => g_4266
  | 267, _, _ => g_4267
  | 268, _, _ => g_4268
  | 269, _, _ => g_4269
  | 270, _, _ => g_4270
  | 271, _, _ => g_4271
  | 272, _, _ => g_4272
  | 273, _, _ => g_4273
  | 274, _, _ => g_4274
  | 275, _, _ => g_4275
  | 276, _, _ => g_4276
  | 277, _, _ => g_4277
  | 278, _, _ => g_4278
  | 279, _, _ => g_4279
  | 280, _, _ => g_4280
  | 281, _, _ => g_4281
  | 282, _, _ => g_4282
  | 283, _, _ => g_4283
  | 284, _, _ => g_4284
  | 285, _, _ => g_4285
  | 286, _, _ => g_4286
  | 287, _, _ => g_4287
  | 288, _, _ => g_4288
  | 289, _, _ => g_4289
  | 290, _, _ => g_4290
  | 291, _, _ => g_4291
  | 292, _, _ => g_4292
  | 293, _, _ => g_4293
  | 294, _, _ => g_4294
  | 295, _, _ => g_4295
  | 296, _, _ => g_4296
  | 297, _, _ => g_4297
  | 298, _, _ => g_4298
  | 299, _, _ => g_4299
  | 300, _, _ => g_4300
  | 301, _, _ => g_4301
  | 302, _, _ => g_4302
  | 303, _, _ => g_4303
  | 304, _, _ => g_4304
  | 305, _, _ => g_4305
  | 306, _, _ => g_4306
  | 307, _, _ => g_4307
  | 308, _, _ => g_4308
  | 309, _, _ => g_4309
  | 310, _, _ => g_4310
  | 311, _, _ => g_4311
  | 312, _, _ => g_4312
  | 313, _, _ => g_4313
  | 314, _, _ => g_4314
  | 315, _, _ => g_4315
  | 316, _, _ => g_4316
  | 317, _, _ => g_4317
  | 318, _, _ => g_4318
  | 319, _, _ => g_4319
  | 320, _, _ => g_4320
  | 321, _, _ => g_4321
  | 322, _, _ => g_4322
  | 323, _, _ => g_4323
  | 324, _, _ => g_4324
  | 325, _, _ => g_4325
  | 326, _, _ => g_4326
  | 327, _, _ => g_4327
  | 328, _, _ => g_4328
  | 329, _, _ => g_4329
  | 330, _, _ => g_4330
  | 331, _, _ => g_4331
  | 332, _, _ => g_4332
  | 333, _, _ => g_4333
  | 334, _, _ => g_4334
  | 335, _, _ => g_4335
  | 336, _, _ => g_4336
  | 337, _, _ => g_4337
  | 338, _, _ => g_4338
  | 339, _, _ => g_4339
  | 340, _, _ => g_4340
  | 341, _, _ => g_4341
  | 342, _, _ => g_4342
  | 343, _, _ => g_4343
  | 344, _, _ => g_4344
  | 345, _, _ => g_4345
  | 346, _, _ => g_4346
  | 347, _, _ => g_4347
  | 348, _, _ => g_4348
  | 349, _, _ => g_4349
  | 350, _, _ => g_4350
  | 351, _, _ => g_4351
  | 352, _, _ => g_4352
  | 353, _, _ => g_4353
  | 354, _, _ => g_4354
  | 355, _, _ => g_4355
  | 356, _, _ => g_4356
  | 357, _, _ => g_4357
  | 358, _, _ => g_4358
  | 359, _, _ => g_4359
  | 360, _, _ => g_4360
  | 361, _, _ => g_4361
  | 362, _, _ => g_4362
  | 363, _, _ => g_4363
  | 364, _, _ => g_4364
  | 365, _, _ => g_4365
  | 366, _, _ => g_4366
  | 367, _, _ => g_4367
  | 368, _, _ => g_4368
  | 369, _, _ => g_4369
  | 370, _, _ => g_4370
  | 371, _, _ => g_4371
  | 372, _, _ => g_4372
  | 373, _, _ => g_4373
  | 374, _, _ => g_4374
  | 375, _, _ => g_4375
  | 376, _, _ => g_4376
  | 377, _, _ => g_4377
  | 378, _, _ => g_4378
  | 379, _, _ => g_4379
  | 380, _, _ => g_4380
  | 381, _, _ => g_4381
  | 382, _, _ => g_4382
  | 383, _, _ => g_4383
  | 384, _, _ => g_4384
  | 385, _, _ => g_4385
  | 386, _, _ => g_4386
  | 387, _, _ => g_4387
  | 388, _, _ => g_4388
  | 389, _, _ => g_4389
  | 390, _, _ => g_4390
  | 391, _, _ => g_4391
  | 392, _, _ => g_4392
  | 393, _, _ => g_4393
  | 394, _, _ => g_4394
  | 395, _, _ => g_4395
  | 396, _, _ => g_4396
  | 397, _, _ => g_4397
  | 398, _, _ => g_4398
  | 399, _, _ => g_4399
  | 400, _, _ => g_4400
  | 401, _, _ => g_4401
  | 402, _, _ => g_4402
  | 403, _, _ => g_4403
  | 404, _, _ => g_4404
  | 405, _, _ => g_4405
  | 406, _, _ => g_4406
  | 407, _, _ => g_4407
  | 408, _, _ => g_4408
  | 409, _, _ => g_4409
  | 410, _, _ => g_4410
  | 411, _, _ => g_4411
  | 412, _, _ => g_4412
  | 413, _, _ => g_4413
  | 414, _, _ => g_4414
  | 415, _, _ => g_4415
  | 416, _, _ => g_4416
  | 417, _, _ => g_4417
  | 418, _, _ => g_4418
  | 419, _, _ => g_4419
  | 420, _, _ => g_4420
  | 421, _, _ => g_4421
  | 422, _, _ => g_4422
  | 423, _, _ => g_4423
  | 424, _, _ => g_4424
  | 425, _, _ => g_4425
  | 426, _, _ => g_4426
  | 427, _, _ => g_4427
  | 428, _, _ => g_4428
  | 429, _, _ => g_4429
  | 430, _, _ => g_4430
  | 431, _, _ => g_4431
  | 432, _, _ => g_4432
  | 433, _, _ => g_4433
  | 434, _, _ => g_4434
  | 435, _, _ => g_4435
  | 436, _, _ => g_4436
  | 437, _, _ => g_4437
  | 438, _, _ => g_4438
  | 439, _, _ => g_4439
  | 440, _, _ => g_4440
  | 441, _, _ => g_4441
  | 442, _, _ => g_4442
  | 443, _, _ => g_4443
  | 444, _, _ => g_4444
  | 445, _, _ => g_4445
  | 446, _, _ => g_4446
  | 447, _, _ => g_4447
  | 448, _, _ => g_4448
  | 449, _, _ => g_4449
  | 450, _, _ => g_4450
  | 451, _, _ => g_4451
  | 452, _, _ => g_4452
  | 453, _, _ => g_4453
  | 454, _, _ => g_4454
  | 455, _, _ => g_4455
  | 456, _, _ => g_4456
  | 457, _, _ => g_4457
  | 458, _, _ => g_4458
  | 459, _, _ => g_4459
  | 460, _, _ => g_4460
  | 461, _, _ => g_4461
  | 462, _, _ => g_4462
  | 463, _, _ => g_4463
  | 464, _, _ => g_4464
  | 465, _, _ => g_4465
  | 466, _, _ => g_4466
  | 467, _, _ => g_4467
  | 468, _, _ => g_4468
  | 469, _, _ => g_4469
  | 470, _, _ => g_4470
  | 471, _, _ => g_4471
  | 472, _, _ => g_4472
  | 473, _, _ => g_4473
  | 474, _, _ => g_4474
  | 475, _, _ => g_4475
  | 476, _, _ => g_4476
  | 477, _, _ => g_4477
  | 478, _, _ => g_4478
  | 479, _, _ => g_4479
  | 480, _, _ => g_4480
  | 481, _, _ => g_4481
  | 482, _, _ => g_4482
  | 483, _, _ => g_4483
  | 484, _, _ => g_4484
  | 485, _, _ => g_4485
  | 486, _, _ => g_4486
  | 487, _, _ => g_4487
  | 488, _, _ => g_4488
  | 489, _, _ => g_4489
  | 490, _, _ => g_4490
  | 491, _, _ => g_4491
  | 492, _, _ => g_4492
  | 493, _, _ => g_4493
  | 494, _, _ => g_4494
  | 495, _, _ => g_4495
  | 496, _, _ => g_4496
  | 497, _, _ => g_4497
  | 498, _, _ => g_4498
  | 499, _, _ => g_4499
  | 500, _, _ => g_4500
  | 501, _, _ => g_4501
  | 502, _, _ => g_4502
  | 503, _, _ => g_4503
  | 504, _, _ => g_4504
  | 505, _, _ => g_4505
  | 506, _, _ => g_4506
  | 507, _, _ => g_4507
  | 508, _, _ => g_4508
  | 509, _, _ => g_4509
  | 510, _, _ => g_4510
  | 511, _, _ => g_4511
  | 512, _, _ => g_4512
  | 513, _, _ => g_4513
  | 514, _, _ => g_4514
  | 515, _, _ => g_4515
  | 516, _, _ => g_4516
  | 517, _, _ => g_4517
  | 518, _, _ => g_4518
  | 519, _, _ => g_4519
  | 520, _, _ => g_4520
  | 521, _, _ => g_4521
  | 522, _, _ => g_4522
  | 523, _, _ => g_4523
  | 524, _, _ => g_4524
  | 525, _, _ => g_4525
  | 526, _, _ => g_4526
  | 527, _, _ => g_4527
  | 528, _, _ => g_4528
  | 529, _, _ => g_4529
  | 530, _, _ => g_4530
  | 531, _, _ => g_4531
  | 532, _, _ => g_4532
  | 533, _, _ => g_4533
  | 534, _, _ => g_4534
  | 535, _, _ => g_4535
  | 536, _, _ => g_4536
  | 537, _, _ => g_4537
  | 538, _, _ => g_4538
  | 539, _, _ => g_4539
  | 540, _, _ => g_4540
  | 541, _, _ => g_4541
  | 542, _, _ => g_4542
  | 543, _, _ => g_4543
  | 544, _, _ => g_4544
  | 545, _, _ => g_4545
  | 546, _, _ => g_4546
  | 547, _, _ => g_4547
  | 548, _, _ => g_4548
  | 549, _, _ => g_4549
  | 550, _, _ => g_4550
  | 551, _, _ => g_4551
  | 552, _, _ => g_4552
  | 553, _, _ => g_4553
  | 554, _, _ => g_4554
  | 555, _, _ => g_4555
  | 556, _, _ => g_4556
  | 557, _, _ => g_4557
  | 558, _, _ => g_4558
  | 559, _, _ => g_4559
  | 560, _, _ => g_4560
  | 561, _, _ => g_4561
  | 562, _, _ => g_4562
  | 563, _, _ => g_4563
  | 564, _, _ => g_4564
  | 565, _, _ => g_4565
  | 566, _, _ => g_4566
  | 567, _, _ => g_4567
  | 568, _, _ => g_4568
  | 569, _, _ => g_4569
  | 570, _, _ => g_4570
  | 571, _, _ => g_4571
  | 572, _, _ => g_4572
  | 573, _, _ => g_4573
  | 574, _, _ => g_4574
  | 575, _, _ => g_4575
  | 576, _, _ => g_4576
  | 577, _, _ => g_4577
  | 578, _, _ => g_4578
  | 579, _, _ => g_4579
  | 580, _, _ => g_4580
  | 581, _, _ => g_4581
  | 582, _, _ => g_4582
  | 583, _, _ => g_4583
  | 584, _, _ => g_4584
  | 585, _, _ => g_4585
  | 586, _, _ => g_4586
  | 587, _, _ => g_4587
  | 588, _, _ => g_4588
  | 589, _, _ => g_4589
  | 590, _, _ => g_4590
  | 591, _, _ => g_4591
  | 592, _, _ => g_4592
  | 593, _, _ => g_4593
  | 594, _, _ => g_4594
  | 595, _, _ => g_4595
  | 596, _, _ => g_4596
  | 597, _, _ => g_4597
  | 598, _, _ => g_4598
  | 599, _, _ => g_4599
  | 600, _, _ => g_4600
  | 601, _, _ => g_4601
  | 602, _, _ => g_4602
  | 603, _, _ => g_4603
  | 604, _, _ => g_4604
  | 605, _, _ => g_4605
  | 606, _, _ => g_4606
  | 607, _, _ => g_4607
  | 608, _, _ => g_4608
  | 609, _, _ => g_4609
  | 610, _, _ => g_4610
  | 611, _, _ => g_4611
  | 612, _, _ => g_4612
  | 613, _, _ => g_4613
  | 614, _, _ => g_4614
  | 615, _, _ => g_4615
  | 616, _, _ => g_4616
  | 617, _, _ => g_4617
  | 618, _, _ => g_4618
  | 619, _, _ => g_4619
  | 620, _, _ => g_4620
  | 621, _, _ => g_4621
  | 622, _, _ => g_4622
  | 623, _, _ => g_4623
  | 624, _, _ => g_4624
  | 625, _, _ => g_4625
  | 626, _, _ => g_4626
  | 627, _, _ => g_4627
  | 628, _, _ => g_4628
  | 629, _, _ => g_4629
  | 630, _, _ => g_4630
  | 631, _, _ => g_4631
  | 632, _, _ => g_4632
  | 633, _, _ => g_4633
  | 634, _, _ => g_4634
  | 635, _, _ => g_4635
  | 636, _, _ => g_4636
  | 637, _, _ => g_4637
  | 638, _, _ => g_4638
  | 639, _, _ => g_4639
  | 640, _, _ => g_4640
  | 641, _, _ => g_4641
  | 642, _, _ => g_4642
  | 643, _, _ => g_4643
  | 644, _, _ => g_4644
  | 645, _, _ => g_4645
  | 646, _, _ => g_4646
  | 647, _, _ => g_4647
  | 648, _, _ => g_4648
  | 649, _, _ => g_4649
  | 650, _, _ => g_4650
  | 651, _, _ => g_4651
  | 652, _, _ => g_4652
  | 653, _, _ => g_4653
  | 654, _, _ => g_4654
  | 655, _, _ => g_4655
  | 656, _, _ => g_4656
  | 657, _, _ => g_4657
  | 658, _, _ => g_4658
  | 659, _, _ => g_4659
  | 660, _, _ => g_4660
  | 661, _, _ => g_4661
  | 662, _, _ => g_4662
  | 663, _, _ => g_4663
  | 664, _, _ => g_4664
  | 665, _, _ => g_4665
  | 666, _, _ => g_4666
  | 667, _, _ => g_4667
  | 668, _, _ => g_4668
  | 669, _, _ => g_4669
  | 670, _, _ => g_4670
  | 671, _, _ => g_4671
  | 672, _, _ => g_4672
  | 673, _, _ => g_4673
  | 674, _, _ => g_4674
  | 675, _, _ => g_4675
  | 676, _, _ => g_4676
  | 677, _, _ => g_4677
  | 678, _, _ => g_4678
  | 679, _, _ => g_4679
  | 680, _, _ => g_4680
  | 681, _, _ => g_4681
  | 682, _, _ => g_4682
  | 683, _, _ => g_4683
  | 684, _, _ => g_4684
  | 685, _, _ => g_4685
  | 686, _, _ => g_4686
  | 687, _, _ => g_4687
  | 688, _, _ => g_4688
  | 689, _, _ => g_4689
  | 690, _, _ => g_4690
  | 691, _, _ => g_4691
  | 692, _, _ => g_4692
  | 693, _, _ => g_4693
  | 694, _, _ => g_4694
  | 695, _, _ => g_4695
  | 696, _, _ => g_4696
  | 697, _, _ => g_4697
  | 698, _, _ => g_4698
  | 699, _, _ => g_4699
  | 700, _, _ => g_4700
  | 701, _, _ => g_4701
  | 702, _, _ => g_4702
  | 703, _, _ => g_4703
  | 704, _, _ => g_4704
  | 705, _, _ => g_4705
  | 706, _, _ => g_4706
  | 707, _, _ => g_4707
  | 708, _, _ => g_4708
  | 709, _, _ => g_4709
  | 710, _, _ => g_4710
  | 711, _, _ => g_4711
  | 712, _, _ => g_4712
  | 713, _, _ => g_4713
  | 714, _, _ => g_4714
  | 715, _, _ => g_4715
  | 716, _, _ => g_4716
  | 717, _, _ => g_4717
  | 718, _, _ => g_4718
  | 719, _, _ => g_4719
  | 720, _, _ => g_4720
  | 721, _, _ => g_4721
  | 722, _, _ => g_4722
  | 723, _, _ => g_4723
  | 724, _, _ => g_4724
  | 725, _, _ => g_4725
  | 726, _, _ => g_4726
  | 727, _, _ => g_4727
  | 728, _, _ => g_4728
  | 729, _, _ => g_4729
  | 730, _, _ => g_4730
  | 731, _, _ => g_4731
  | 732, _, _ => g_4732
  | 733, _, _ => g_4733
  | 734, _, _ => g_4734
  | 735, _, _ => g_4735
  | 736, _, _ => g_4736
  | 737, _, _ => g_4737
  | 738, _, _ => g_4738
  | 739, _, _ => g_4739
  | 740, _, _ => g_4740
  | 741, _, _ => g_4741
  | 742, _, _ => g_4742
  | 743, _, _ => g_4743
  | 744, _, _ => g_4744
  | 745, _, _ => g_4745
  | 746, _, _ => g_4746
  | 747, _, _ => g_4747
  | 748, _, _ => g_4748
  | 749, _, _ => g_4749
  | 750, _, _ => g_4750
  | 751, _, _ => g_4751
  | 752, _, _ => g_4752
  | 753, _, _ => g_4753
  | 754, _, _ => g_4754
  | 755, _, _ => g_4755
  | 756, _, _ => g_4756
  | 757, _, _ => g_4757
  | 758, _, _ => g_4758
  | 759, _, _ => g_4759
  | 760, _, _ => g_4760
  | 761, _, _ => g_4761
  | 762, _, _ => g_4762
  | 763, _, _ => g_4763
  | 764, _, _ => g_4764
  | 765, _, _ => g_4765
  | 766, _, _ => g_4766
  | 767, _, _ => g_4767
  | 768, _, _ => g_4768
  | 769, _, _ => g_4769
  | 770, _, _ => g_4770
  | 771, _, _ => g_4771
  | 772, _, _ => g_4772
  | 773, _, _ => g_4773
  | 774, _, _ => g_4774
  | 775, _, _ => g_4775
  | 776, _, _ => g_4776
  | 777, _, _ => g_4777
  | 778, _, _ => g_4778
  | 779, _, _ => g_4779
  | 780, _, _ => g_4780
  | 781, _, _ => g_4781
  | 782, _, _ => g_4782
  | 783, _, _ => g_4783
  | 784, _, _ => g_4784
  | 785, _, _ => g_4785
  | 786, _, _ => g_4786
  | 787, _, _ => g_4787
  | 788, _, _ => g_4788
  | 789, _, _ => g_4789
  | 790, _, _ => g_4790
  | 791, _, _ => g_4791
  | 792, _, _ => g_4792
  | 793, _, _ => g_4793
  | 794, _, _ => g_4794
  | 795, _, _ => g_4795
  | 796, _, _ => g_4796
  | 797, _, _ => g_4797
  | 798, _, _ => g_4798
  | 799, _, _ => g_4799
  | 800, _, _ => g_4800
  | 801, _, _ => g_4801
  | 802, _, _ => g_4802
  | 803, _, _ => g_4803
  | 804, _, _ => g_4804
  | 805, _, _ => g_4805
  | 806, _, _ => g_4806
  | 807, _, _ => g_4807
  | 808, _, _ => g_4808
  | 809, _, _ => g_4809
  | 810, _, _ => g_4810
  | 811, _, _ => g_4811
  | 812, _, _ => g_4812
  | 813, _, _ => g_4813
  | 814, _, _ => g_4814
  | 815, _, _ => g_4815
  | 816, _, _ => g_4816
  | 817, _, _ => g_4817
  | 818, _, _ => g_4818
  | 819, _, _ => g_4819
  | 820, _, _ => g_4820
  | 821, _, _ => g_4821
  | 822, _, _ => g_4822
  | 823, _, _ => g_4823
  | 824, _, _ => g_4824
  | 825, _, _ => g_4825
  | 826, _, _ => g_4826
  | 827, _, _ => g_4827
  | 828, _, _ => g_4828
  | 829, _, _ => g_4829
  | 830, _, _ => g_4830
  | 831, _, _ => g_4831
  | 832, _, _ => g_4832
  | 833, _, _ => g_4833
  | 834, _, _ => g_4834
  | 835, _, _ => g_4835
  | 836, _, _ => g_4836
  | 837, _, _ => g_4837
  | 838, _, _ => g_4838
  | 839, _, _ => g_4839
  | 840, _, _ => g_4840
  | 841, _, _ => g_4841
  | 842, _, _ => g_4842
  | 843, _, _ => g_4843
  | 844, _, _ => g_4844
  | 845, _, _ => g_4845
  | 846, _, _ => g_4846
  | 847, _, _ => g_4847
  | 848, _, _ => g_4848
  | 849, _, _ => g_4849
  | 850, _, _ => g_4850
  | 851, _, _ => g_4851
  | 852, _, _ => g_4852
  | 853, _, _ => g_4853
  | 854, _, _ => g_4854
  | 855, _, _ => g_4855
  | 856, _, _ => g_4856
  | 857, _, _ => g_4857
  | 858, _, _ => g_4858
  | 859, _, _ => g_4859
  | 860, _, _ => g_4860
  | 861, _, _ => g_4861
  | 862, _, _ => g_4862
  | 863, _, _ => g_4863
  | 864, _, _ => g_4864
  | 865, _, _ => g_4865
  | 866, _, _ => g_4866
  | 867, _, _ => g_4867
  | 868, _, _ => g_4868
  | 869, _, _ => g_4869
  | 870, _, _ => g_4870
  | 871, _, _ => g_4871
  | 872, _, _ => g_4872
  | 873, _, _ => g_4873
  | 874, _, _ => g_4874
  | 875, _, _ => g_4875
  | 876, _, _ => g_4876
  | 877, _, _ => g_4877
  | 878, _, _ => g_4878
  | 879, _, _ => g_4879
  | 880, _, _ => g_4880
  | 881, _, _ => g_4881
  | 882, _, _ => g_4882
  | 883, _, _ => g_4883
  | 884, _, _ => g_4884
  | 885, _, _ => g_4885
  | 886, _, _ => g_4886
  | 887, _, _ => g_4887
  | 888, _, _ => g_4888
  | 889, _, _ => g_4889
  | 890, _, _ => g_4890
  | 891, _, _ => g_4891
  | 892, _, _ => g_4892
  | 893, _, _ => g_4893
  | 894, _, _ => g_4894
  | 895, _, _ => g_4895
  | 896, _, _ => g_4896
  | 897, _, _ => g_4897
  | 898, _, _ => g_4898
  | 899, _, _ => g_4899
  | 900, _, _ => g_4900
  | 901, _, _ => g_4901
  | 902, _, _ => g_4902
  | 903, _, _ => g_4903
  | 904, _, _ => g_4904
  | 905, _, _ => g_4905
  | 906, _, _ => g_4906
  | 907, _, _ => g_4907
  | 908, _, _ => g_4908
  | 909, _, _ => g_4909
  | 910, _, _ => g_4910
  | 911, _, _ => g_4911
  | 912, _, _ => g_4912
  | 913, _, _ => g_4913
  | 914, _, _ => g_4914
  | 915, _, _ => g_4915
  | 916, _, _ => g_4916
  | 917, _, _ => g_4917
  | 918, _, _ => g_4918
  | 919, _, _ => g_4919
  | 920, _, _ => g_4920
  | 921, _, _ => g_4921
  | 922, _, _ => g_4922
  | 923, _, _ => g_4923
  | 924, _, _ => g_4924
  | 925, _, _ => g_4925
  | 926, _, _ => g_4926
  | 927, _, _ => g_4927
  | 928, _, _ => g_4928
  | 929, _, _ => g_4929
  | 930, _, _ => g_4930
  | 931, _, _ => g_4931
  | 932, _, _ => g_4932
  | 933, _, _ => g_4933
  | 934, _, _ => g_4934
  | 935, _, _ => g_4935
  | 936, _, _ => g_4936
  | 937, _, _ => g_4937
  | 938, _, _ => g_4938
  | 939, _, _ => g_4939
  | 940, _, _ => g_4940
  | 941, _, _ => g_4941
  | 942, _, _ => g_4942
  | 943, _, _ => g_4943
  | 944, _, _ => g_4944
  | 945, _, _ => g_4945
  | 946, _, _ => g_4946
  | 947, _, _ => g_4947
  | 948, _, _ => g_4948
  | 949, _, _ => g_4949
  | 950, _, _ => g_4950
  | 951, _, _ => g_4951
  | 952, _, _ => g_4952
  | 953, _, _ => g_4953
  | 954, _, _ => g_4954
  | 955, _, _ => g_4955
  | 956, _, _ => g_4956
  | 957, _, _ => g_4957
  | 958, _, _ => g_4958
  | 959, _, _ => g_4959
  | 960, _, _ => g_4960
  | 961, _, _ => g_4961
  | 962, _, _ => g_4962
  | 963, _, _ => g_4963
  | 964, _, _ => g_4964
  | 965, _, _ => g_4965
  | 966, _, _ => g_4966
  | 967, _, _ => g_4967
  | 968, _, _ => g_4968
  | 969, _, _ => g_4969
  | 970, _, _ => g_4970
  | 971, _, _ => g_4971
  | 972, _, _ => g_4972
  | 973, _, _ => g_4973
  | 974, _, _ => g_4974
  | 975, _, _ => g_4975
  | 976, _, _ => g_4976
  | 977, _, _ => g_4977
  | 978, _, _ => g_4978
  | 979, _, _ => g_4979
  | 980, _, _ => g_4980
  | 981, _, _ => g_4981
  | 982, _, _ => g_4982
  | 983, _, _ => g_4983
  | 984, _, _ => g_4984
  | 985, _, _ => g_4985
  | 986, _, _ => g_4986
  | 987, _, _ => g_4987
  | 988, _, _ => g_4988
  | 989, _, _ => g_4989
  | 990, _, _ => g_4990
  | 991, _, _ => g_4991
  | 992, _, _ => g_4992
  | 993, _, _ => g_4993
  | 994, _, _ => g_4994
  | 995, _, _ => g_4995
  | 996, _, _ => g_4996
  | 997, _, _ => g_4997
  | 998, _, _ => g_4998
  | 999, _, _ => g_4999
  | 1000, _, _ => g_5000
  | n + 1001, _, h2 => by omega

lemma blk_4 : ∀ m : ℕ, 4000 < m → m ≤ 5000 → goodr m := by
  intro m h1 h2
  have h := core_4 (m - 4000) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 4000 ≤ m)] at h
  exact h

lemma all_goodr : ∀ m : ℕ, 1000 < m → m ≤ 5000 → goodr m := by
  intro m h1 h2
  by_cases h : m ≤ 2000
  · exact blk_1 m h1 h
  by_cases h : m ≤ 3000
  · exact blk_2 m (by omega) h
  by_cases h : m ≤ 4000
  · exact blk_3 m (by omega) h
  exact blk_4 m (by omega) h2
end OMA.R2H1b

open OMA.R2H1b in
theorem OMA.solution : OMA.R_oeis_a004000_R2_H2_R3.H1 := by
  intro m h1 h2
  exact goodr_good m (all_goodr m h1 h2)

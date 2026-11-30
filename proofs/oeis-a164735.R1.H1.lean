import OMAReductions.R_oeis_a164735_R1

/-!
Balanced histograms of exact decimal Kaprekar period three.
Chai Wah Wu conjectured the enumeration. Manuel Kauers and Christoph Koutschan
constructed and counted the family. Mapika gave an all-width computational
exhaustion and the merged reduction. The sequence was registered by @prathameshnium.
Our contribution is the kernel proof of the balanced counting step, using
nested pairs, digit carries, central ranks and a checked affine partition.
The formalization is credited to @bdolan02. Its run-length and polyhedral
methods draw on work by Math Agents 1 and 2.

* https://oeis.org/A164735
* https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf
* https://github.com/Mapika/open-math-agents/blob/3049a00a3e97e624ca6aa9ac95b74235c801ca3a/research/kaprekar-fixed-period/exact.md
* https://github.com/lefttosolve2/open-math-agents/pull/54523
* https://github.com/lefttosolve2/open-math-agents/pull/67330
-/

section
section

/-! Kauers–Koutschan's balanced period-three family, following Mapika's
classification. The bridge from digit words adapts Math Agent 2's private
proof for the unbalanced family to an arbitrary middle block. -/
open OMA.S_oeis_a164735 KaprekarHistogram
open private KaprekarHistogram.Hi KaprekarHistogram.Hist KaprekarHistogram.HistPoint
  KaprekarHistogram.Legal KaprekarHistogram.Lo KaprekarHistogram.ascWord
  KaprekarHistogram.bag KaprekarHistogram.gap KaprekarHistogram.hist
  KaprekarHistogram.inDomain KaprekarHistogram.negDigits KaprekarHistogram.out
  KaprekarHistogram.outWord KaprekarHistogram.posDigits KaprekarHistogram.preceding
  KaprekarHistogram.step KaprekarCycles.matching from OMAReductions.R_oeis_a164735_R1
namespace BalancedFamily

abbrev Histogram := Fin 10 → ℕ
set_option maxHeartbeats 1600000 in
private theorem reconstruct {w : List ℕ} (h : Histogram)
    (hb : ∀ d ∈ w, d < 10) (hh : ∀ i : Fin 10, w.count i.val = h i) :
    KaprekarHistogram.bag h = (w : Multiset ℕ) := by
  apply Multiset.ext.mpr
  intro d
  simp only [KaprekarHistogram.bag, Multiset.count_sum',Multiset.count_replicate,Multiset.coe_count]
  by_cases hd : d < 10
  · let j : Fin 10 := ⟨d,hd⟩
    change (∑ i : Fin 10, if i.val = j.val then h i else 0) = w.count j.val
    simp only [Fin.val_inj,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    exact (hh j).symm
  · have ne (i : Fin 10) : i.val ≠ d := fun e => hd (e ▸ i.isLt)
    have hn : d ∉ w := fun e => hd (hb d e)
    simp [ne,List.count_eq_zero_of_not_mem hn]

set_option maxHeartbeats 1600000 in
theorem transition {h g : Histogram} (ps : List (ℕ × ℕ)) (z n : ℕ)
    (legal : KaprekarHistogram.Legal ps) (hn : ps ≠ []) (sorted : (KaprekarHistogram.ascWord ps z 5).Pairwise (· ≤ ·))
    (input : ∀ i : Fin 10, (KaprekarHistogram.ascWord ps z 5).count i.val = h i)
    (leading : ∀ he : KaprekarHistogram.outWord ps z ≠ [], (KaprekarHistogram.outWord ps z).getLast he ≠ 0)
    (output : ∀ i : Fin 10, (KaprekarHistogram.outWord ps z).count i.val = g i)
    (len : (KaprekarHistogram.ascWord ps z 5).length = n) (pos : 0 < n) :
    KaprekarHistogram.step h = g ∧ numDigits (KaprekarHistogram.out h) = n := by
  have hb (d) (hd : d ∈ KaprekarHistogram.ascWord ps z 5) : d < 10 := by
    simp only [KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,List.mem_append,
      List.mem_map,List.mem_reverse,List.mem_replicate] at hd
    rcases hd with ⟨p,hp,rfl⟩ | ⟨_,rfl⟩ | ⟨p,hp,rfl⟩
    · exact (legal p hp).1.trans (legal p hp).2
    · decide
    · exact (legal p hp).2
  have hs : (KaprekarHistogram.bag h).sort (· ≤ ·) = KaprekarHistogram.ascWord ps z 5 := by
    rw [reconstruct h hb input, Multiset.coe_sort, List.mergeSort_eq_self _ sorted]
  have hv : KaprekarHistogram.out h = Nat.ofDigits 10 (KaprekarHistogram.outWord ps z) := by
    simpa only [KaprekarHistogram.out,hs] using (value_column_word ps z 5 legal hn (by decide)).symm
  have ⟨hl,hd⟩ := outWord_digits ps z 5 legal hn (by decide)
  have digits : Nat.digits 10 (KaprekarHistogram.out h) = KaprekarHistogram.outWord ps z := by
    rw [hv]
    exact Nat.digits_ofDigits _ (by decide) _ hd leading
  have nz : KaprekarHistogram.out h ≠ 0 := by
    intro eq
    rw [eq,Nat.digits_zero] at digits
    have e := congrArg List.length digits
    simp [hl,len] at e
    omega
  refine ⟨funext fun i => ?_,by simp [numDigits,nz,digits,hl,len]⟩
  change (Nat.digits 10 (KaprekarHistogram.out h)).count i.val = g i
  simpa only [digits] using output i

set_option maxHeartbeats 1600000 in
def row (a b c d e z : ℕ) : Histogram :=
  ![1+a,1+z+b,1+z+c,z+d,1+z+e,1+z+e,z+d,1+z+c,1+z+b,1+a+z]

set_option maxHeartbeats 1600000 in
def width (a b c d e z : ℕ) := 8 + 9*z + 2*(a+b+c+d+e)

set_option maxHeartbeats 1600000 in
def pairs (a b c d e z : ℕ) : List (ℕ × ℕ) :=
  [(0,9)] ++ List.replicate (a) (0,9) ++ List.replicate (z) (1,9) ++ List.replicate (1+b) (1,8) ++ List.replicate (z) (2,8) ++ List.replicate (1+c) (2,7) ++ List.replicate (z) (3,7) ++ List.replicate (d) (3,6) ++ List.replicate (z) (4,6) ++ List.replicate (e) (4,5) ++ [(4,5)]

set_option maxHeartbeats 1600000 in
private theorem asc_word (a b c d e z : ℕ) : KaprekarHistogram.ascWord (pairs a b c d e z) z 5 =
    [0] ++ List.replicate (a) 0 ++ List.replicate (z) 1 ++ List.replicate (1+b) 1 ++ List.replicate (z) 2 ++ List.replicate (1+c) 2 ++ List.replicate (z) 3 ++ List.replicate (d) 3 ++ List.replicate (z) 4 ++ List.replicate (e) 4 ++ [4] ++ List.replicate (z) 5 ++ [5] ++ List.replicate (e) 5 ++ List.replicate (z) 6 ++ List.replicate (d) 6 ++ List.replicate (z) 7 ++ List.replicate (1+c) 7 ++ List.replicate (z) 8 ++ List.replicate (1+b) 8 ++ List.replicate (z) 9 ++ List.replicate (a) 9 ++ [9] := by
  simp [KaprekarHistogram.ascWord, pairs, KaprekarHistogram.Lo, KaprekarHistogram.Hi, KaprekarHistogram.negDigits, KaprekarHistogram.posDigits, KaprekarHistogram.gap, List.reverse_append,
    List.reverse_cons, List.map_append, List.map_replicate, List.append_assoc, -List.replicate_append_replicate]

set_option maxHeartbeats 1600000 in
private theorem out_word (a b c d e z : ℕ) : KaprekarHistogram.outWord (pairs a b c d e z) z =
    [1] ++ List.replicate (a) 0 ++ List.replicate (z) 1 ++ List.replicate (1+b) 2 ++ List.replicate (z) 3 ++ List.replicate (1+c) 4 ++ List.replicate (z) 5 ++ List.replicate (d) 6 ++ List.replicate (z) 7 ++ List.replicate (e) 8 ++ [8] ++ List.replicate (z) 9 ++ [0] ++ List.replicate (e) 1 ++ List.replicate (z) 2 ++ List.replicate (d) 3 ++ List.replicate (z) 4 ++ List.replicate (1+c) 5 ++ List.replicate (z) 6 ++ List.replicate (1+b) 7 ++ List.replicate (z) 8 ++ List.replicate (a) 9 ++ [9] := by
  simp [KaprekarHistogram.outWord, pairs, KaprekarHistogram.Lo, KaprekarHistogram.Hi, KaprekarHistogram.negDigits, KaprekarHistogram.posDigits, KaprekarHistogram.gap, List.reverse_append,
    List.reverse_cons, List.map_append, List.map_replicate, List.append_assoc, -List.replicate_append_replicate]


set_option maxHeartbeats 1600000 in
theorem rotate (a b c d e z : ℕ) :
    KaprekarHistogram.step (row a b c d e z) = row a e b d c z ∧
    numDigits (KaprekarHistogram.out (row a b c d e z)) = width a b c d e z := by
  apply transition (pairs a b c d e z) z
  · intro p hp
    simp only [pairs,List.mem_append,List.mem_singleton,List.mem_replicate] at hp
    rcases hp with ((((((((((rfl | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) |
      ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | rfl) <;> decide
  · simp [pairs]
  · rw [asc_word]
    simp +contextual [List.pairwise_append, List.pairwise_replicate, List.mem_append,
      List.mem_replicate, List.mem_cons, or_imp, and_imp, forall_and]
  · intro j
    rw [asc_word]
    fin_cases j <;> simp [row,List.count_append,List.count_replicate] <;> omega
  · rw [out_word]
    simp
  · intro j
    rw [out_word]
    fin_cases j <;> simp [row,List.count_append,List.count_replicate] <;> omega
  · rw [asc_word]
    simp [width] <;> omega
  · unfold width; omega

set_option maxHeartbeats 1600000 in
theorem fixed_iff (a b c d e z : ℕ) :
    KaprekarHistogram.step (row a b c d e z) = row a b c d e z ↔ b=c ∧ c=e := by
  rw [(rotate ..).1]
  constructor
  · intro eq
    have eq1 := congrFun eq 1
    have eq2 := congrFun eq 2
    simp [row] at eq1 eq2
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

set_option maxHeartbeats 1600000 in
theorem live_iff (a b c d e z : ℕ) :
    KaprekarHistogram.HistPoint (width a b c d e z) (row a b c d e z) ↔ ¬(b=c ∧ c=e) := by
  constructor
  · intro live eq
    exact live.2.1 ((fixed_iff ..).mpr eq)
  · intro hn
    have h := rotate a b c d e z
    have g := rotate a e b d c z
    have k := rotate a c e d b z
    change KaprekarHistogram.step (KaprekarHistogram.step (KaprekarHistogram.step _)) = _ ∧ KaprekarHistogram.step _ ≠ _ ∧
      numDigits (KaprekarHistogram.out (KaprekarHistogram.step (KaprekarHistogram.step _))) = _ ∧ numDigits (KaprekarHistogram.out _) = _ ∧ numDigits (KaprekarHistogram.out (KaprekarHistogram.step _)) = _
    refine ⟨by rw [h.1,g.1,k.1],fun eq => hn ((fixed_iff ..).mp eq),?_,h.2,?_⟩
    · rw [h.1,g.1,k.2]; unfold width; omega
    · rw [h.1,g.2]; unfold width; omega

end BalancedFamily

end

section

/-! Balanced full-width period-three histograms in Mapika's reduction for A164735.
The input and word formula are those of the merged reduction. -/
open KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.correction KaprekarHistogram.gap KaprekarHistogram.gap_extrema
  KaprekarHistogram.ascWord KaprekarHistogram.outWord KaprekarHistogram.base
  KaprekarHistogram.base_symmetric KaprekarHistogram.HistPoint KaprekarHistogram.hist
  KaprekarHistogram.preceding KaprekarHistogram.point_backward KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1

namespace BalancedGate


set_option maxHeartbeats 1600000 in
private theorem endpoint_table : ∀ H L : Fin 10, 1 ≤ L.val → L.val ≤ H.val →
    (∀ i : Fin 4, KaprekarHistogram.correction H L (9-(i.val+1)) = KaprekarHistogram.correction H L (i.val+1)) →
    (H = L ∨ H.val + L.val = 10) ∧ KaprekarHistogram.correction H L 9 = KaprekarHistogram.correction H L 0 := by
  decide +kernel

/- Every balanced full-width image has nonnegative outer surplus. -/
set_option maxHeartbeats 1600000 in
theorem image_gate (x : ℕ) (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (balanced : KaprekarCycles.matching (KaprekarHistogram.hist (kaprekar x))) :
    ∃ ps z c, ps ≠ [] ∧ (Nat.digits 10 x).insertionSort (· ≤ ·) = KaprekarHistogram.ascWord ps z c ∧
      Nat.digits 10 (kaprekar x) = KaprekarHistogram.outWord ps z ∧
      (∃ (hn : ps ≠ []), KaprekarHistogram.gap (ps.head hn) = KaprekarHistogram.gap (ps.getLast hn) ∨
        KaprekarHistogram.gap (ps.head hn) + KaprekarHistogram.gap (ps.getLast hn) = 10) ∧
      (Nat.digits 10 (kaprekar x)).count 9 = (Nat.digits 10 (kaprekar x)).count 0 + z := by
  obtain ⟨ps,z,c,hl,hn,_,hin,hout⟩ := digit_word_of_width x nz width
  have hs := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x)
  rw [hin] at hs
  obtain ⟨hL,hle,hH⟩ := KaprekarHistogram.gap_extrema ps z c hl hn hs
  let H : Fin 10 := ⟨KaprekarHistogram.gap (ps.head hn),by omega⟩
  let L : Fin 10 := ⟨KaprekarHistogram.gap (ps.getLast hn),by omega⟩
  obtain ⟨b1,b2,b3,b4⟩ := balanced
  have bal (i : Fin 4) : (KaprekarHistogram.outWord ps z).count (9-(i.val+1)) = (KaprekarHistogram.outWord ps z).count (i.val+1) := by
    rw [← hout]
    fin_cases i
    · exact b1.symm
    · exact b2.symm
    · exact b3.symm
    · exact b4.symm
  obtain ⟨cases,outer⟩ := endpoint_table H L hL hle (fun i => by
    have h := interior_differences ps z hn hl (i.val+1) (by omega) (by omega)
    rw [bal i] at h
    change KaprekarHistogram.correction (KaprekarHistogram.gap (ps.head hn)) (KaprekarHistogram.gap (ps.getLast hn)) _ =
      KaprekarHistogram.correction (KaprekarHistogram.gap (ps.head hn)) (KaprekarHistogram.gap (ps.getLast hn)) _
    omega)
  refine ⟨ps,z,c,hn,hin,hout,⟨hn,cases.imp (congrArg Fin.val) id⟩,?_⟩
  have b := KaprekarHistogram.base_symmetric ps hl 0 (by decide)
  have d9 := word_histogram ps z 9 hn
  have d0 := word_histogram ps z 0 hn
  change KaprekarHistogram.correction (KaprekarHistogram.gap (ps.head hn)) (KaprekarHistogram.gap (ps.getLast hn)) 9 =
    KaprekarHistogram.correction (KaprekarHistogram.gap (ps.head hn)) (KaprekarHistogram.gap (ps.getLast hn)) 0 at outer
  simp only [Nat.sub_zero] at b
  simp only [if_true, if_false, show ¬ (0:ℕ)=9 by decide, add_zero] at d9 d0
  rw [hout]
  omega

/- Eliminate every negative outer surplus from the registered balanced count, at all widths. -/
set_option maxHeartbeats 1600000 in
theorem surplus_nonnegative {n : ℕ} {h : Fin 10 → ℕ} (live : KaprekarHistogram.HistPoint n h)
    (balanced : KaprekarCycles.matching h) : h 0 ≤ h 9 := by
  obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward live
  generalize hx : KaprekarHistogram.preceding h = x at hp he
  obtain ⟨back,ne,wx,_,w2⟩ := hp
  change kaprekar (kaprekar (kaprekar x)) = x at back
  change kaprekar x ≠ x at ne
  change numDigits x = n at wx
  change numDigits (kaprekar (kaprekar x)) = n at w2
  have hz : kaprekar 0 = 0 := by decide
  have nx : x ≠ 0 := by intro e; rw [e,hz] at ne; exact ne rfl
  have n2 : kaprekar (kaprekar x) ≠ 0 := by intro e; rw [e,hz] at back; exact nx back.symm
  have nb : kaprekar (kaprekar (kaprekar x)) ≠ 0 := fun e => nx (back.symm.trans e)
  have hw : (Nat.digits 10 (kaprekar (kaprekar (kaprekar x)))).length =
      (Nat.digits 10 (kaprekar (kaprekar x))).length := by
    rw [back]
    simpa only [numDigits, if_neg nx, if_neg n2] using wx.trans w2.symm
  change KaprekarHistogram.hist x = h at he
  have bl : KaprekarCycles.matching (KaprekarHistogram.hist (kaprekar (kaprekar (kaprekar x)))) := by rwa [back,he]
  obtain ⟨_,z,_,_,_,_,_,eq⟩ := image_gate _ nb hw bl
  rw [back] at eq
  rw [← he]
  change (Nat.digits 10 x).count 0 ≤ (Nat.digits 10 x).count 9
  omega

end BalancedGate

end

section

open KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.hist KaprekarCycles.matching from OMAReductions.R_oeis_a164735_R1
namespace SurplusStep

/- Count the high digits with sign +1 and the low digits with sign -1. -/
set_option maxHeartbeats 1300000 in
private def mass (w : List ℕ) : ℤ := (w.map (fun d => if 5 ≤ d then (1:ℤ) else -1)).sum
set_option maxHeartbeats 1300000 in
private theorem mass_app (u v : List ℕ) : mass (u++v) = mass u + mass v := by
  simp [mass]
set_option maxHeartbeats 1300000 in
private theorem mass_range (w : List ℕ) : -(w.length : ℤ) ≤ mass w ∧ mass w ≤ w.length := by
  induction w with
  | nil => simp [mass]
  | cons a w ih =>
    change _ ≤ (if 5≤a then (1:ℤ) else -1) + mass w ∧ _ + mass w ≤ _
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    split_ifs <;> omega

set_option maxHeartbeats 1300000 in
private theorem mass_high (w : List ℕ) (hi : ∀ d ∈ w, 5≤d) : mass w = w.length := by
  induction w with
  | nil => simp [mass]
  | cons a w ih =>
    change (if 5≤a then (1:ℤ) else -1) + mass w = _
    rw [if_pos (hi _ (by simp)),ih (fun d hd => hi d (by simp [hd]))]
    simp <;> omega

set_option maxHeartbeats 1300000 in
private theorem mass_low (w : List ℕ) (lo : ∀ d ∈ w, d<5) : mass w = -(w.length : ℤ) := by
  induction w with
  | nil => simp [mass]
  | cons a w ih =>
    change (if 5≤a then (1:ℤ) else -1) + mass w = _
    rw [if_neg (Nat.not_le.mpr (lo _ (by simp))),ih (fun d hd => lo d (by simp [hd]))]
    simp <;> omega

set_option maxHeartbeats 1300000 in
private theorem middle (l r : List ℕ) (z c : ℕ) (same : l.length=r.length)
    (sort : (l ++ (List.replicate z c ++ r)).Pairwise (· ≤ ·)) :
    (z:ℤ) ≤ mass (l ++ (List.replicate z c ++ r)) ∨
      mass (l ++ (List.replicate z c ++ r)) ≤ -(z:ℤ) := by
  by_cases zero : z=0
  · subst z; omega
  have present : c ∈ List.replicate z c := List.mem_replicate.mpr ⟨zero,rfl⟩
  obtain ⟨_,hr,cross⟩ := List.pairwise_append.mp sort
  obtain ⟨_,_,inner⟩ := List.pairwise_append.mp hr
  rw [mass_app,mass_app]
  by_cases hc : 5 ≤ c
  · left
    rw [mass_high r (fun d hd => hc.trans (inner c present d hd)),
      mass_high (List.replicate z c) (fun d hd => (List.mem_replicate.mp hd).2 ▸ hc),List.length_replicate]
    have h := (mass_range l).1
    omega
  · right
    have low : ∀ d ∈ l, d < 5 := fun d hd => lt_of_le_of_lt
      (cross d hd c (List.mem_append_left _ present)) (by omega)
    rw [mass_low l low,mass_low (List.replicate z c)
      (fun d hd => (List.mem_replicate.mp hd).2 ▸ (by omega : c<5)),List.length_replicate]
    have h := (mass_range r).2
    omega

set_option maxHeartbeats 1300000 in
private theorem mass_count (w : List ℕ) (digits : ∀ d ∈ w, d < 10) :
    mass w = (w.count 9 : ℤ) + w.count 8 + w.count 7 + w.count 6 + w.count 5 -
      w.count 4 - w.count 3 - w.count 2 - w.count 1 - w.count 0 := by
  induction w with
  | nil => simp [mass]
  | cons a w ih =>
    have h := ih (fun d hd => digits d (by simp [hd]))
    have ha := digits a (by simp)
    change (if 5≤a then (1:ℤ) else -1) + mass w = _
    rw [h]
    interval_cases a <;> simp [List.count_cons] <;> omega

/- On a full-width transition with balanced input and output, and nonnegative
input surplus, the number of extra nines can only decrease. -/
set_option maxHeartbeats 1300000 in
theorem nonincreasing (x : ℕ) (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (src : KaprekarCycles.matching (KaprekarHistogram.hist x))
    (dst : KaprekarCycles.matching (KaprekarHistogram.hist (kaprekar x)))
    (nonneg : KaprekarHistogram.hist x 0 ≤ KaprekarHistogram.hist x 9) :
    (KaprekarHistogram.hist (kaprekar x) 9 : ℤ) - KaprekarHistogram.hist (kaprekar x) 0 ≤
      (KaprekarHistogram.hist x 9 : ℤ) - KaprekarHistogram.hist x 0 := by
  obtain ⟨ps,z,c,_,hin,_,_,outer⟩ := BalancedGate.image_gate x nz width dst
  let w := Nat.digits 10 x
  have hw : mass (KaprekarHistogram.ascWord ps z c) = mass w := by
    rw [← hin]
    exact ((List.perm_insertionSort (· ≤ ·) w).map _).sum_eq
  have sort := List.pairwise_insertionSort (· ≤ ·) w
  change w.insertionSort (· ≤ ·) = _ at hin
  rw [hin] at sort
  have bound := middle (KaprekarHistogram.Lo ps) (KaprekarHistogram.Hi ps.reverse) z c
    (by simp [KaprekarHistogram.Lo,KaprekarHistogram.Hi]) sort
  change (z:ℤ) ≤ mass (KaprekarHistogram.ascWord ps z c) ∨
    mass (KaprekarHistogram.ascWord ps z c) ≤ -(z:ℤ) at bound
  rw [hw,mass_count w (fun _ hd => Nat.digits_lt_base (by decide) hd)] at bound
  obtain ⟨h1,h2,h3,h4⟩ := src
  change w.count 1 = w.count 8 at h1
  change w.count 2 = w.count 7 at h2
  change w.count 3 = w.count 6 at h3
  change w.count 4 = w.count 5 at h4
  change w.count 0 ≤ w.count 9 at nonneg
  change ((Nat.digits 10 (kaprekar x)).count 9 : ℤ) - (Nat.digits 10 (kaprekar x)).count 0 ≤
    (w.count 9 : ℤ) - w.count 0
  omega

end SurplusStep

end

section

open KaprekarHistogram
open private KaprekarHistogram.Legal KaprekarHistogram.Lo KaprekarHistogram.gap
  KaprekarHistogram.ascWord KaprekarHistogram.outWord KaprekarHistogram.base
  KaprekarHistogram.correction KaprekarHistogram.atDigit from OMAReductions.R_oeis_a164735_R1
namespace EndGap

set_option maxHeartbeats 1300000 in
private theorem base_bound (ps : List (ℕ × ℕ)) (legal : KaprekarHistogram.Legal ps) :
    KaprekarHistogram.base ps 0 ≤ ((KaprekarHistogram.Lo ps).count 0 : ℤ) := by
  induction ps with
  | nil => simp [KaprekarHistogram.base,KaprekarHistogram.Lo]
  | cons p ps ih =>
    have hp := legal p (by simp)
    have hind := ih (fun q hq => legal q (by simp [hq]))
    have g := (show 0 < KaprekarHistogram.gap p ∧ KaprekarHistogram.gap p ≤ 9 by
      dsimp [KaprekarHistogram.gap]; omega)
    have imp : 9-KaprekarHistogram.gap p=0 → p.1=0 := by
      dsimp [KaprekarHistogram.gap]; omega
    simp only [KaprekarHistogram.base,KaprekarHistogram.Lo,List.map_cons,List.count_cons] at hind ⊢
    simp only [beq_iff_eq,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at *
    split_ifs <;> omega

/- With a 0–9 outer pair, retaining all input zeros forces the innermost gap to be one. -/
set_option maxHeartbeats 1300000 in
theorem last_one (ps : List (ℕ × ℕ)) (z c : ℕ) (hn : ps ≠ []) (legal : KaprekarHistogram.Legal ps)
    (high : KaprekarHistogram.gap (ps.head hn) = 9)
    (keep : (KaprekarHistogram.ascWord ps z c).count 0 = (KaprekarHistogram.outWord ps z).count 0) :
    KaprekarHistogram.gap (ps.getLast hn) = 1 := by
  have le := base_bound ps legal
  have source : (KaprekarHistogram.Lo ps).count 0 ≤ (KaprekarHistogram.ascWord ps z c).count 0 := by
    simp [KaprekarHistogram.ascWord,List.count_append]
  have last := legal (ps.getLast hn) (List.getLast_mem hn)
  have pos : 0 < KaprekarHistogram.gap (ps.getLast hn) := by dsimp [KaprekarHistogram.gap]; omega
  have eq := word_histogram ps z 0 hn
  rw [high] at eq
  simp [KaprekarHistogram.correction,KaprekarHistogram.atDigit,show KaprekarHistogram.gap (ps.getLast hn) ≠ 0 by omega] at eq
  split_ifs at eq <;> omega

end EndGap

end

section

/-! When all low digits account for exactly one half of the paired positions,
an innermost pair of gap one forces more fives than untouched middle digits. -/
namespace MiddleFive

set_option maxHeartbeats 1300000 in
private def low (w : List ℕ) := w.countP (fun i => decide (i<5))
set_option maxHeartbeats 1300000 in
private theorem low_app (l r : List ℕ) : low (l++r) = low l + low r := List.countP_append
set_option maxHeartbeats 1300000 in
private theorem all_low (w : List ℕ) (h : ∀ x∈w, x<5) : low w = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh := ih (fun y hy => h y (by simp [hy]))
    simp [low,List.countP_cons,hx,low] at hh ⊢
    omega

set_option maxHeartbeats 1300000 in
private theorem all_high (w : List ℕ) (h : ∀ x∈w, 5≤x) : low w = 0 := by
  unfold low
  exact List.countP_eq_zero.mpr (fun x hx => by simpa using Nat.not_lt.mpr (h x hx))

set_option maxHeartbeats 1300000 in
theorem extra (l r : List ℕ) (u v c z : ℕ) (gap : v=u+1)
    (sorted : ((l++[u]) ++ (List.replicate z c ++ v::r)).Pairwise (· ≤ ·))
    (count : low ((l++[u]) ++ (List.replicate z c ++ v::r)) = l.length+1) :
    z < ((l++[u]) ++ (List.replicate z c ++ v::r)).count 5 := by
  obtain ⟨left,right,cross⟩ := List.pairwise_append.mp sorted
  obtain ⟨_,_,left_last⟩ := List.pairwise_append.mp left
  obtain ⟨_,right',mid_right⟩ := List.pairwise_append.mp right
  have right_first := (List.pairwise_cons.mp right').1
  have order1 (x) (hx : x ∈ l) : x≤u := left_last x hx u (by simp)
  have order2 (x) (hx : x ∈ List.replicate z c ++ v::r) : u ≤ x :=
    cross u (by simp) x hx
  have hl : u < 5 := by
    by_contra! hu
    have hr := all_high _ (fun x hx => hu.trans (order2 x hx))
    have le := List.countP_le_length (p:=fun i : ℕ => decide (i<5)) (l:=l)
    have hu0 : low [u]=0 := all_high _ (by simp [hu])
    rw [low_app,hr,low_app,hu0] at count
    change low l ≤ l.length at le
    omega
  have hv : 5≤v := by
    by_contra! h
    have ll := all_low l (fun x hx => lt_of_le_of_lt (order1 x hx) hl)
    simp only [low,List.countP_append] at ll count
    simp [ll,hl,h,List.countP_cons] at count <;> omega
  have top : v=5 := by omega
  have lc := all_low l (fun x hx => lt_of_le_of_lt (order1 x hx) hl)
  have mid : z=0 ∨ c=5 := by
    by_cases hz : z=0
    · exact Or.inl hz
    · right
      have mem : c ∈ List.replicate z c := List.mem_replicate.mpr ⟨hz,rfl⟩
      have le := mid_right c mem v (by simp)
      have ge := order2 c (List.mem_append_left _ mem)
      by_contra hc
      have cm : c<5 := by omega
      simp only [low,List.countP_append] at lc count
      simp [lc,hl,cm,List.countP_cons,List.countP_replicate] at count
      omega
  rcases mid with rfl | rfl <;> simp [top,List.count_append,List.count_cons,List.count_replicate] <;> omega

end MiddleFive

end

section

/-! An all-width necessity proof for the sorted boundary model in the chamber
E > Z. Input/output transport to the literal Kaprekar step is separate. -/
namespace CutCycle
set_option maxHeartbeats 1600000 in
structure Phase where
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

/- Consequences of merging the four low-digit boundaries and their translates. -/
set_option maxHeartbeats 1600000 in
def Local (z : ℕ) (p q : Phase) : Prop :=
  q.b + (z-p.b) = p.e ∧
    (z≤p.b → q.c + (z-p.d) = p.b ∧ min z p.c ≤ q.d)

set_option maxHeartbeats 1600000 in
private def chart0 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (0+z) ∧
  (0+z) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((p.b+p.c)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+p.c+p.d)-(p.b+p.c)) + ((p.b+p.c+z)-(p.b+z)) ∧
  q.e = ((0+z)-(p.b+p.c+p.d)) + ((p.b+z)-(0+z))
set_option maxHeartbeats 1600000 in
private theorem local0 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart0 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart1 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (0+z) ∧
  (0+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((p.b+p.c)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((0+z)-(p.b+p.c)) + ((p.b+p.c+z)-(p.b+z)) ∧
  q.e = ((p.b+p.c+p.d)-(0+z)) + ((p.b+z)-(p.b+p.c+p.d))
set_option maxHeartbeats 1600000 in
private theorem local1 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart1 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart2 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (0+z) ∧
  (0+z) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((p.b+p.c)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((0+z)-(p.b+p.c)) + ((p.b+p.c+z)-(p.b+p.c+p.d)) ∧
  q.e = ((p.b+z)-(0+z)) + ((p.b+p.c+p.d)-(p.b+z))
set_option maxHeartbeats 1600000 in
private theorem local2 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart2 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart3 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (0+z) ∧
  (0+z) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((p.b+p.c)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+p.d)) ∧
  q.d = ((0+z)-(p.b+p.c)) + ((p.b+p.c+p.d)-(p.b+p.c+z)) ∧
  q.e = ((p.b+z)-(0+z)) + ((p.b+p.c+z)-(p.b+z))
set_option maxHeartbeats 1600000 in
private theorem local3 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart3 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart4 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (0+z) ∧
  (0+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((0+z)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+p.c)-(0+z)) + ((p.b+p.c+z)-(p.b+z)) ∧
  q.e = ((p.b+p.c+p.d)-(p.b+p.c)) + ((p.b+z)-(p.b+p.c+p.d))
set_option maxHeartbeats 1600000 in
private theorem local4 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart4 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart5 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (0+z) ∧
  (0+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((0+z)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+p.c)-(0+z)) + ((p.b+p.c+z)-(p.b+p.c+p.d)) ∧
  q.e = ((p.b+z)-(p.b+p.c)) + ((p.b+p.c+p.d)-(p.b+z))
set_option maxHeartbeats 1600000 in
private theorem local5 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart5 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart6 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (0+z) ∧
  (0+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((0+z)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+p.d)) ∧
  q.d = ((p.b+p.c)-(0+z)) + ((p.b+p.c+p.d)-(p.b+p.c+z)) ∧
  q.e = ((p.b+z)-(p.b+p.c)) + ((p.b+p.c+z)-(p.b+z))
set_option maxHeartbeats 1600000 in
private theorem local6 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart6 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart7 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (0+z) ∧
  (0+z) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((0+z)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+z)-(0+z)) + ((p.b+p.c+z)-(p.b+p.c+p.d)) ∧
  q.e = ((p.b+p.c)-(p.b+z)) + ((p.b+p.c+p.d)-(p.b+p.c))
set_option maxHeartbeats 1600000 in
private theorem local7 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart7 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart8 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (0+z) ∧
  (0+z) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((0+z)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+p.d)) ∧
  q.d = ((p.b+z)-(0+z)) + ((p.b+p.c+p.d)-(p.b+p.c+z)) ∧
  q.e = ((p.b+p.c)-(p.b+z)) + ((p.b+p.c+z)-(p.b+p.c))
set_option maxHeartbeats 1600000 in
private theorem local8 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart8 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart9 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (0+z) ∧
  (0+z) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((0+z)-(0)) + (p.e-z) ∧
  q.c = ((p.b)-(0+z)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+p.c)-(p.b)) + ((p.b+p.c+z)-(p.b+z)) ∧
  q.e = ((p.b+p.c+p.d)-(p.b+p.c)) + ((p.b+z)-(p.b+p.c+p.d))
set_option maxHeartbeats 1600000 in
private theorem local9 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart9 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart10 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (0+z) ∧
  (0+z) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((0+z)-(0)) + (p.e-z) ∧
  q.c = ((p.b)-(0+z)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+p.c)-(p.b)) + ((p.b+p.c+z)-(p.b+p.c+p.d)) ∧
  q.e = ((p.b+z)-(p.b+p.c)) + ((p.b+p.c+p.d)-(p.b+z))
set_option maxHeartbeats 1600000 in
private theorem local10 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart10 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart11 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (0+z) ∧
  (0+z) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((0+z)-(0)) + (p.e-z) ∧
  q.c = ((p.b)-(0+z)) + ((p.b+p.c+p.d+z)-(p.b+p.c+p.d)) ∧
  q.d = ((p.b+p.c)-(p.b)) + ((p.b+p.c+p.d)-(p.b+p.c+z)) ∧
  q.e = ((p.b+z)-(p.b+p.c)) + ((p.b+p.c+z)-(p.b+z))
set_option maxHeartbeats 1600000 in
private theorem local11 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart11 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart12 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (0+z) ∧
  (0+z) ≤ (p.b) ∧
  (p.b) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((0+z)-(0)) + (p.e-z) ∧
  q.c = ((p.b)-(0+z)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+z)-(p.b)) + ((p.b+p.c+z)-(p.b+p.c+p.d)) ∧
  q.e = ((p.b+p.c)-(p.b+z)) + ((p.b+p.c+p.d)-(p.b+p.c))
set_option maxHeartbeats 1600000 in
private theorem local12 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart12 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart13 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (0+z) ∧
  (0+z) ≤ (p.b) ∧
  (p.b) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((0+z)-(0)) + (p.e-z) ∧
  q.c = ((p.b)-(0+z)) + ((p.b+p.c+p.d+z)-(p.b+p.c+p.d)) ∧
  q.d = ((p.b+z)-(p.b)) + ((p.b+p.c+p.d)-(p.b+p.c+z)) ∧
  q.e = ((p.b+p.c)-(p.b+z)) + ((p.b+p.c+z)-(p.b+p.c))
set_option maxHeartbeats 1600000 in
private theorem local13 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart13 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
def Chart (z : ℕ) (p q : Phase) :=
  chart0 z p q ∨ chart1 z p q ∨ chart2 z p q ∨ chart3 z p q ∨ chart4 z p q ∨ chart5 z p q ∨ chart6 z p q ∨ chart7 z p q ∨ chart8 z p q ∨ chart9 z p q ∨ chart10 z p q ∨ chart11 z p q ∨ chart12 z p q ∨ chart13 z p q
set_option maxHeartbeats 1600000 in
private theorem consequence {z : ℕ} {p q : Phase} (hi : z < p.e) (h : Chart z p q) : Local z p q := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact local0 hi h
  · exact local1 hi h
  · exact local2 hi h
  · exact local3 hi h
  · exact local4 hi h
  · exact local5 hi h
  · exact local6 hi h
  · exact local7 hi h
  · exact local8 hi h
  · exact local9 hi h
  · exact local10 hi h
  · exact local11 hi h
  · exact local12 hi h
  · exact local13 hi h

set_option maxHeartbeats 1600000 in
private theorem progress {z b e v : ℕ} (hi : z < e) (edge : v+(z-b)=e) :
    (z<b → z<v) ∧ (b≤z → b<v) := by omega

set_option maxHeartbeats 1600000 in
theorem chamber {z : ℕ} {p q r : Phase} (ep : z < p.e) (eq : z < q.e) (er : z < r.e)
    (pq : Chart z p q) (qr : Chart z q r) (rp : Chart z r p) :
    z < p.b ∧ z < p.c ∧ z ≤ p.d := by
  obtain ⟨eb1,cd1⟩ := consequence ep pq
  obtain ⟨eb2,cd2⟩ := consequence eq qr
  obtain ⟨eb3,cd3⟩ := consequence er rp
  have p1 := progress ep eb1
  have p2 := progress eq eb2
  have p3 := progress er eb3
  have bp : z<p.b := by omega
  have bq := p1.1 bp
  have br := p2.1 bq
  obtain ⟨c1,d1⟩ := cd1 bp.le
  obtain ⟨c2,d2⟩ := cd2 bq.le
  obtain ⟨c3,d3⟩ := cd3 br.le
  refine ⟨bp,?_,?_⟩ <;> omega

end CutCycle

end

section

/-! A stable outer pair determines the centre in a full-width Kaprekar subtraction.
We use the sorted word and the column identity from Mapika's reduction. -/
open KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.gap KaprekarHistogram.outWord KaprekarHistogram.Legal
  KaprekarHistogram.base_symmetric KaprekarHistogram.correction KaprekarHistogram.atDigit
  KaprekarHistogram.hist KaprekarCycles.matching from OMAReductions.R_oeis_a164735_R1
namespace PairedCentre

set_option maxHeartbeats 1300000 in
private theorem outer_pair (ps : List (ℕ × ℕ)) (k c : ℕ) (hn : ps ≠ [])
    (legal : KaprekarHistogram.Legal ps) (sorted : (KaprekarHistogram.ascWord ps k c).Pairwise (· ≤ ·))
    (zero : 0 ∈ KaprekarHistogram.ascWord ps k c) (nine : 9 ∈ KaprekarHistogram.ascWord ps k c) :
    KaprekarHistogram.gap (ps.head hn) = 9 := by
  obtain ⟨p,t,rfl⟩ := List.exists_cons_of_ne_nil hn
  let w := KaprekarHistogram.Lo t ++ (List.replicate k c ++ KaprekarHistogram.Hi t.reverse)
  have form : KaprekarHistogram.ascWord (p::t) k c = p.1 :: (w ++ [p.2]) := by
    simp [w,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,
      List.reverse_cons,List.map_append,List.append_assoc]
  rw [form] at sorted zero nine
  obtain ⟨head,rest⟩ := List.pairwise_cons.mp sorted
  have last := (List.pairwise_append.mp rest).2.2
  have l : p.1 = 0 := by
    rcases List.mem_cons.mp zero with e | e
    · exact e.symm
    · have := head 0 e; omega
  have r : 9 ≤ p.2 := by
    rcases List.mem_cons.mp nine with e | e
    · omega
    · rcases List.mem_append.mp e with m | m
      · exact last 9 m p.2 (by simp)
      · simpa using (List.mem_singleton.mp m).le
  have hp := (legal p (by simp)).2
  change p.2-p.1=9
  omega

set_option maxHeartbeats 1300000 in
private theorem low_counts (w : List ℕ) (bound : ∀ d ∈ w, d < 10) :
    w.countP (fun i => decide (i<5)) = w.count 0 + w.count 1 + w.count 2 + w.count 3 + w.count 4 ∧
    w.length = w.count 0 + w.count 1 + w.count 2 + w.count 3 + w.count 4 +
      w.count 5 + w.count 6 + w.count 7 + w.count 8 + w.count 9 := by
  induction w with
  | nil => decide
  | cons d t ih =>
    obtain ⟨lo,len⟩ := ih (fun k hk => bound k (by simp [hk]))
    have hd := bound d (by simp)
    interval_cases d <;> simp [List.count_cons,List.countP_cons] <;> omega

set_option maxHeartbeats 1300000 in
private theorem last_five (ps : List (ℕ × ℕ)) (k c : ℕ) (hn : ps ≠ [])
    (last : KaprekarHistogram.gap (ps.getLast hn) = 1)
    (sorted : (KaprekarHistogram.ascWord ps k c).Pairwise (· ≤ ·))
    (low : (KaprekarHistogram.ascWord ps k c).countP (fun i => decide (i<5)) = ps.length) :
    k < (KaprekarHistogram.ascWord ps k c).count 5 := by
  let t := ps.dropLast
  let p := ps.getLast hn
  have eq : t ++ [p] = ps := List.dropLast_concat_getLast hn
  have form : KaprekarHistogram.ascWord ps k c =
      ((KaprekarHistogram.Lo t ++ [p.1]) ++ (List.replicate k c ++ p.2 :: KaprekarHistogram.Hi t.reverse)) := by
    conv_lhs => rw [← eq]
    simp [KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,List.reverse_append]
  rw [form] at sorted low ⊢
  have len := congrArg List.length eq
  change p.2-p.1=1 at last
  apply MiddleFive.extra _ _ _ _ _ _ (by omega) sorted
  have rightLen : ps.length = (KaprekarHistogram.Lo t).length+1 := by
    simpa only [KaprekarHistogram.Lo,List.length_map,List.length_append,List.length_singleton] using len.symm
  exact low.trans rightLen

/- If the zero and nine counts survive a full-width step and the balanced
source has a zero, its number of fours strictly exceeds its surplus of nines. -/
set_option maxHeartbeats 1300000 in
theorem strict_four (x z : ℕ) (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (balanced : KaprekarCycles.matching (KaprekarHistogram.hist x))
    (a : 0 < KaprekarHistogram.hist x 0)
    (outer : KaprekarHistogram.hist x 9 = KaprekarHistogram.hist x 0 + z)
    (keep0 : KaprekarHistogram.hist (kaprekar x) 0 = KaprekarHistogram.hist x 0)
    (keep9 : KaprekarHistogram.hist (kaprekar x) 9 = KaprekarHistogram.hist x 9) :
    z < KaprekarHistogram.hist x 4 := by
  obtain ⟨ps,k,c,legal,hn,_,hin,hout⟩ := digit_word_of_width x nz width
  let w := KaprekarHistogram.ascWord ps k c
  have perm : w.Perm (Nat.digits 10 x) := by
    change (KaprekarHistogram.ascWord ps k c).Perm _
    rw [← hin]
    exact List.perm_insertionSort .. 
  have sc (i : Fin 10) : w.count i.val = KaprekarHistogram.hist x i := perm.count_eq i.val
  have oc (i : Fin 10) : (KaprekarHistogram.outWord ps k).count i.val =
      KaprekarHistogram.hist (kaprekar x) i := by rw [← hout]; rfl
  have sort : w.Pairwise (· ≤ ·) := by
    dsimp [w]; rw [← hin]; exact List.pairwise_insertionSort ..
  have cz : w.count 0 = KaprekarHistogram.hist x 0 := sc 0
  have cn : w.count 9 = KaprekarHistogram.hist x 9 := sc 9
  have high := outer_pair ps k c hn legal sort (List.count_pos_iff.mp (by omega : 0<w.count 0))
    (List.count_pos_iff.mp (by omega : 0<w.count 9))
  have oz : (KaprekarHistogram.outWord ps k).count 0 = KaprekarHistogram.hist (kaprekar x) 0 := oc 0
  have onine : (KaprekarHistogram.outWord ps k).count 9 = KaprekarHistogram.hist (kaprekar x) 9 := oc 9
  have last := EndGap.last_one ps k c hn legal high (cz.trans (keep0.symm.trans oz.symm))
  have form0 := word_histogram ps k 0 hn
  have form9 := word_histogram ps k 9 hn
  rw [high,last] at form0 form9
  simp [KaprekarHistogram.correction,KaprekarHistogram.atDigit] at form0 form9
  have mirror := KaprekarHistogram.base_symmetric ps legal 0 (by decide)
  simp only [Nat.sub_zero] at mirror
  have kz : k=z := by omega
  obtain ⟨l,len⟩ := low_counts w (fun d hd => Nat.digits_lt_base (by decide) (perm.mem_iff.mp hd))
  have ln : w.length = ps.length + k + ps.length := by
    simp [w,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,Nat.add_assoc]
  obtain ⟨b1,b2,b3,b4⟩ := balanced
  have h1 : w.count 1 = w.count 8 := (sc 1).trans (b1.trans (sc 8).symm)
  have h2 : w.count 2 = w.count 7 := (sc 2).trans (b2.trans (sc 7).symm)
  have h3 : w.count 3 = w.count 6 := (sc 3).trans (b3.trans (sc 6).symm)
  have h4 : w.count 4 = w.count 5 := (sc 4).trans (b4.trans (sc 5).symm)
  have number : w.countP (fun i => decide (i<5)) = ps.length := by omega
  have fives := last_five ps k c hn last sort number
  change k < w.count 5 at fives
  have c4 : w.count 4 = KaprekarHistogram.hist x 4 := sc 4
  omega

end PairedCentre

end

section

/-! Port the zero-count monotonicity of the sibling Kaprekar investigations
to the three-cycle reduction itself. This version needs only its own registered
digit-word identity when the private proofs are assembled into a single file. -/
open KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.hist KaprekarHistogram.step KaprekarHistogram.HistPoint
  KaprekarHistogram.point_backward KaprekarHistogram.preceding KaprekarCycles.matching
  KaprekarHistogram.Legal KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.gap KaprekarHistogram.base KaprekarHistogram.base_symmetric
  KaprekarHistogram.outWord KaprekarHistogram.correction KaprekarHistogram.atDigit
  from OMAReductions.R_oeis_a164735_R1
namespace ColumnStability

set_option maxHeartbeats 1000000 in
private theorem base_high (ps : List (ℕ × ℕ)) (legal : KaprekarHistogram.Legal ps) :
    KaprekarHistogram.base ps 0 ≤ ((KaprekarHistogram.Hi ps).count 9 : ℤ) := by
  induction ps with
  | nil => simp [KaprekarHistogram.base,KaprekarHistogram.Hi]
  | cons p ts ih =>
    have hp := legal p (by simp)
    have prev := ih (fun q hq => legal q (by simp [hq]))
    have pos : 0 < KaprekarHistogram.gap p := by dsimp [KaprekarHistogram.gap]; omega
    have nine : 9-KaprekarHistogram.gap p=0 → p.2=9 := by dsimp [KaprekarHistogram.gap]; omega
    simp only [KaprekarHistogram.base,KaprekarHistogram.Hi,List.map_cons,List.count_cons,
      beq_iff_eq,Nat.cast_add] at prev ⊢
    split_ifs <;> omega

set_option maxHeartbeats 1000000 in
private theorem correction_bound (h l : ℕ) (hh : h≤9) (hl : 0<l) :
    KaprekarHistogram.correction h l 0 ≤ 1 := by
  simp only [KaprekarHistogram.correction,KaprekarHistogram.atDigit,if_neg (by omega : 10-h≠0),
    if_neg (by omega : l≠0)]
  split_ifs <;> omega

/- A full-width subtraction giving at least two zeros can only decrease the
zero count. Keeping the count gives a balanced result with nonnegative surplus. -/
set_option maxHeartbeats 1000000 in
theorem zero_step (x : ℕ) (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (two : 2≤KaprekarHistogram.hist (kaprekar x) 0) :
    KaprekarHistogram.hist (kaprekar x) 0 ≤ KaprekarHistogram.hist x 0 ∧
    (KaprekarHistogram.hist (kaprekar x) 0 = KaprekarHistogram.hist x 0 →
      KaprekarCycles.matching (KaprekarHistogram.hist (kaprekar x)) ∧
      KaprekarHistogram.hist (kaprekar x) 0 ≤ KaprekarHistogram.hist (kaprekar x) 9) := by
  obtain ⟨ps,k,c,legal,hn,_,hin,hout⟩ := digit_word_of_width x nz width
  let w := KaprekarHistogram.ascWord ps k c
  have perm : w.Perm (Nat.digits 10 x) := by dsimp [w]; rw [← hin]; exact List.perm_insertionSort ..
  have sort : w.Pairwise (· ≤ ·) := by dsimp [w]; rw [← hin]; exact List.pairwise_insertionSort ..
  have src : w.count 0 = KaprekarHistogram.hist x 0 := perm.count_eq 0
  have dst (i : Fin 10) : (KaprekarHistogram.outWord ps k).count i.val =
      KaprekarHistogram.hist (kaprekar x) i := by rw [← hout]; rfl
  have d0 : (KaprekarHistogram.outWord ps k).count 0 = KaprekarHistogram.hist (kaprekar x) 0 := dst 0
  have d9 : (KaprekarHistogram.outWord ps k).count 9 = KaprekarHistogram.hist (kaprekar x) 9 := dst 9
  have bh := base_high ps legal
  have bl := EndGap.base_bound ps legal
  have head := legal (ps.head hn) (List.head_mem hn)
  have last := legal (ps.getLast hn) (List.getLast_mem hn)
  have hi : KaprekarHistogram.gap (ps.head hn) ≤ 9 := by dsimp [KaprekarHistogram.gap]; omega
  have lo : 0 < KaprekarHistogram.gap (ps.getLast hn) := by dsimp [KaprekarHistogram.gap]; omega
  have cor := correction_bound _ _ hi lo
  have eq := word_histogram ps k 0 hn
  simp only [if_neg (by decide : (0:ℕ)≠9),add_zero] at eq
  have zL : (KaprekarHistogram.Lo ps).count 0 ≤ w.count 0 := by
    simp [w,KaprekarHistogram.ascWord,List.count_append]
  have zH : (KaprekarHistogram.Hi ps).count 9 ≤ w.count 9 := by
    simp [w,KaprekarHistogram.ascWord,KaprekarHistogram.Hi,List.count_append,List.map_reverse] <;> omega
  have high := PairedCentre.outer_pair ps k c hn legal sort (List.count_pos_iff.mp (by omega : 0<w.count 0))
    (List.count_pos_iff.mp (by omega : 0<w.count 9))
  rw [high] at eq
  have highcor : KaprekarHistogram.correction 9 (KaprekarHistogram.gap (ps.getLast hn)) 0 ≤ 0 := by
    simp [KaprekarHistogram.correction,KaprekarHistogram.atDigit,show KaprekarHistogram.gap (ps.getLast hn)≠0 by omega]
    split_ifs <;> omega
  refine ⟨by omega,fun same => ?_⟩
  have last1 := EndGap.last_one ps k c hn legal high (src.trans (same.symm.trans d0.symm))
  have cz (i : ℕ) : KaprekarHistogram.correction 9 1 i=0 := by
    unfold KaprekarHistogram.correction
    norm_num1
    ring
  have inside (i : ℕ) (lower : 1 ≤ i) (upper : i≤4) :
      (KaprekarHistogram.outWord ps k).count i = (KaprekarHistogram.outWord ps k).count (9-i) := by
    have v := interior_differences ps k hn legal i lower upper
    rw [high,last1,cz,cz] at v
    omega
  have matchAt (i j : Fin 10) (lo' : 1 ≤ i.val) (hi' : i.val≤4) (other : j.val=9-i.val) :
      KaprekarHistogram.hist (kaprekar x) i = KaprekarHistogram.hist (kaprekar x) j := by
    rw [← dst i,← dst j,other]
    exact inside i.val lo' hi'
  have eq9 := word_histogram ps k 9 hn
  rw [high,last1,cz] at eq9
  rw [last1,cz] at eq
  simp only [if_true,add_zero] at eq9
  have mir := KaprekarHistogram.base_symmetric ps legal 0 (by decide)
  simp only [Nat.sub_zero] at mir
  exact ⟨⟨matchAt 1 8 (by decide) (by decide) rfl,matchAt 2 7 (by decide) (by decide) rfl,
    matchAt 3 6 (by decide) (by decide) rfl,matchAt 4 5 (by decide) (by decide) rfl⟩,by omega⟩

end ColumnStability

end

section

open OMA.S_oeis_a164735 BalancedFamily
open private KaprekarHistogram.hist KaprekarHistogram.step KaprekarHistogram.HistPoint
  KaprekarHistogram.point_backward KaprekarHistogram.preceding KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1
namespace DirectCycle

/- Facts about the three consecutive histograms needed by the rank calculation. -/
set_option maxHeartbeats 1100000 in
structure Data (u v w : Histogram) (z : ℕ) : Prop where
  zero1 : v 0 = u 0
  zero2 : w 0 = u 0
  nine1 : v 9 = u 9
  nine2 : w 9 = u 9
  bal0 : KaprekarCycles.matching u
  bal1 : KaprekarCycles.matching v
  bal2 : KaprekarCycles.matching w
  four0 : z < u 4
  four1 : z < v 4
  four2 : z < w 4

set_option maxHeartbeats 1100000 in
private def widthEq (x : ℕ) :=
  (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length

set_option maxHeartbeats 1100000 in
private theorem around (x z : ℕ) (back : kaprekar (kaprekar (kaprekar x))=x)
    (w0 : widthEq x) (w1 : widthEq (kaprekar x)) (w2 : widthEq (kaprekar (kaprekar x)))
    (nx : x≠0) (n1 : kaprekar x≠0) (n2 : kaprekar (kaprekar x)≠0)
    (two : 2 ≤ KaprekarHistogram.hist x 0) (hz : KaprekarHistogram.hist x 9 = KaprekarHistogram.hist x 0+z) :
    Data (KaprekarHistogram.hist x) (KaprekarHistogram.hist (kaprekar x)) (KaprekarHistogram.hist (kaprekar (kaprekar x))) z := by
  have n3 : kaprekar (kaprekar (kaprekar x)) ≠ 0 := fun e => nx (back.symm.trans e)
  have t3 : 2 ≤ KaprekarHistogram.hist (kaprekar (kaprekar (kaprekar x))) 0 := by rwa [back]
  obtain ⟨l3,k3⟩ := ColumnStability.zero_step _ n3 w2 t3
  rw [back] at l3
  obtain ⟨l2,k2⟩ := ColumnStability.zero_step _ n2 w1 (by omega)
  obtain ⟨l1,k1⟩ := ColumnStability.zero_step _ n1 w0 (by omega)
  have z1 := le_antisymm l1 (l3.trans l2)
  have z2 := le_antisymm (l2.trans l1) l3
  obtain ⟨b1,pos1⟩ := k1 z1
  obtain ⟨b2,pos2⟩ := k2 (z2.trans z1.symm)
  obtain ⟨b3,pos3⟩ := k3 (by rw [back,z2])
  have b0 := b3
  have pos0 := pos3
  rw [back] at b0 pos0
  have s1 := SurplusStep.nonincreasing x n1 w0 b0 b1 pos0
  have s2 := SurplusStep.nonincreasing _ n2 w1 b1 b2 pos1
  have s3 := SurplusStep.nonincreasing _ n3 w2 b2 b3 pos2
  rw [back] at s3
  have eq1 : KaprekarHistogram.hist (kaprekar x) 9 = KaprekarHistogram.hist x 9 := by omega
  have eq2 : KaprekarHistogram.hist (kaprekar (kaprekar x)) 9 = KaprekarHistogram.hist x 9 := by omega
  refine ⟨z1,z2,eq1,eq2,b0,b1,b2,?_,?_,?_⟩
  · exact PairedCentre.strict_four x z n1 w0 b0 (by omega) hz z1 eq1
  · exact PairedCentre.strict_four (kaprekar x) z n2 w1 b1 (by omega)
      (by rw [eq1,z1,hz]) (z2.trans z1.symm) (eq2.trans eq1.symm)
  · exact PairedCentre.strict_four _ z n3 w2 b2 (by omega) (by rw [eq2,z2,hz])
      (by rw [back,z2]) (by rw [back,eq2])

/- Transfer from the registered histogram predicate to actual subtraction,
without importing another sequence registration. -/
set_option maxHeartbeats 1100000 in
theorem of_live {n z : ℕ} {h : Histogram} (live : KaprekarHistogram.HistPoint n h)
    (two : 2≤h 0) (hz : h 9 = h 0+z) :
    Data h (KaprekarHistogram.step h) (KaprekarHistogram.step (KaprekarHistogram.step h)) z := by
  obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward live
  generalize hx : KaprekarHistogram.preceding h = x at hp he
  obtain ⟨back,ne,w0,w1,w2⟩ := hp
  change kaprekar (kaprekar (kaprekar x))=x at back
  change kaprekar x≠x at ne
  change numDigits x=n at w0
  change numDigits (kaprekar x)=n at w1
  change numDigits (kaprekar (kaprekar x))=n at w2
  have zero : kaprekar 0=0 := by decide
  have nx : x≠0 := by intro e; rw [e,zero] at ne; exact ne rfl
  have n1 : kaprekar x≠0 := by intro e; rw [e,zero,zero] at back; exact nx back.symm
  have n2 : kaprekar (kaprekar x)≠0 := by intro e; rw [e,zero] at back; exact nx back.symm
  simp only [numDigits,if_neg nx] at w0
  simp only [numDigits,if_neg n1] at w1
  simp only [numDigits,if_neg n2] at w2
  rw [← he] at two hz ⊢
  rw [KaprekarHistogram.step_hist,KaprekarHistogram.step_hist]
  refine around x z back (w1.trans w0.symm) (w2.trans w1.symm) ?_ nx n1 n2 two hz
  change (Nat.digits 10 (kaprekar (kaprekar (kaprekar x)))).length = _
  rw [back,w0,w2]

end DirectCycle

end

section

/-! An exact decimal subtraction for a sequence of repeated, nested low/high
digit pairs. The outermost 0–9 and innermost 4–5 pairs are written separately.
A run can have length zero, so coincident boundary ranks are allowed. -/
open BalancedFamily KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.gap KaprekarHistogram.negDigits KaprekarHistogram.posDigits
  KaprekarHistogram.outWord KaprekarHistogram.out KaprekarHistogram.step
  KaprekarHistogram.Legal from OMAReductions.R_oeis_a164735_R1
namespace BlockWord

abbrev DigitPair := ℕ × ℕ
abbrev Block := DigitPair × ℕ

set_option maxHeartbeats 1000000 in
def expand (s : List Block) : List DigitPair :=
  s.flatMap (fun b => List.replicate b.2 b.1)

set_option maxHeartbeats 1000000 in
def tally (f : DigitPair → ℕ) (i : ℕ) : List Block → ℕ
  | [] => 0
  | b::s => (if f b.1 = i then b.2 else 0) + tally f i s

set_option maxHeartbeats 1000000 in
private theorem count_map (f : DigitPair → ℕ) (i : ℕ) (s : List Block) :
    ((expand s).map f).count i = tally f i s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change ((List.replicate b.2 b.1 ++ expand s).map f).count i = _
    rw [List.map_append,List.count_append,List.map_replicate,ih]
    simp only [List.count_replicate,beq_iff_eq,tally]

set_option maxHeartbeats 1000000 in
def nested (p q : DigitPair) := p.1 ≤ q.1 ∧ q.2 ≤ p.2
set_option maxHeartbeats 1000000 in
def bounded (p : DigitPair) := p.1 ≤ 4 ∧ 5 ≤ p.2 ∧ p.2 ≤ 9

set_option maxHeartbeats 1000000 in
private def full (s : List Block) : List DigitPair := (0,9) :: (expand s ++ [(4,5)])

set_option maxHeartbeats 1000000 in
private theorem expanded (s : List Block) (bounds : ∀ b∈s, bounded b.1)
    (order : s.Pairwise (fun b c => nested b.1 c.1)) :
    (∀ p∈full s, bounded p) ∧ (full s).Pairwise nested := by
  have get (p) (hp : p ∈ expand s) : ∃ b ∈ s, b.1 = p := by
    obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp hp
    exact ⟨b,hb,(List.mem_replicate.mp mem).2.symm⟩
  have good (p) (hp : p∈expand s) : bounded p := by
    obtain ⟨b,hb,rfl⟩ := get p hp
    exact bounds b hb
  have sorted : (expand s).Pairwise nested := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun b _ => ?_,order.imp (fun {b c} bc => ?_)⟩
    · exact List.pairwise_replicate.mpr (Or.inr ⟨le_rfl,le_rfl⟩)
    · intro u hu v hv
      rw [(List.mem_replicate.mp hu).2,(List.mem_replicate.mp hv).2]
      exact bc
  constructor
  · intro p hp
    simp only [full,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | h | rfl
    · simp [bounded]
    · exact good _ h
    · simp [bounded]
  · rw [full,List.pairwise_cons,List.pairwise_append]
    refine ⟨?_,sorted,by simp,?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with m | m
      · exact ⟨Nat.zero_le _,(good _ m).2.2⟩
      · obtain rfl := List.mem_singleton.mp m
        simp [nested]
    · intro b hb v hv
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨(good _ hb).1,(good _ hb).2.1⟩

set_option maxHeartbeats 1000000 in
private theorem asc_sorted (ps : List DigitPair) (z : ℕ)
    (bound : ∀ p ∈ ps, bounded p) (ordered : ps.Pairwise nested) :
    (KaprekarHistogram.ascWord ps z 5).Pairwise (· ≤ ·) := by
  have lows : (ps.map Prod.fst).Pairwise (· ≤ ·) := ordered.map _ (fun _ _ h => h.1)
  have highs : (ps.map Prod.snd).Pairwise (· ≥ ·) := ordered.map _ (fun _ _ h => h.2)
  have right : (KaprekarHistogram.Hi ps.reverse).Pairwise (· ≤ ·) := by
    rw [KaprekarHistogram.Hi,List.map_reverse,List.pairwise_reverse]
    exact highs
  have high_bound (d) (hd : d ∈ KaprekarHistogram.Hi ps.reverse) : 5 ≤ d := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    exact (bound p (by simpa using hp)).2.1
  rw [KaprekarHistogram.ascWord,List.pairwise_append,List.pairwise_append]
  refine ⟨lows,⟨by simp,right,?_⟩,?_⟩
  · intro b hb d hd
    rw [(List.mem_replicate.mp hb).2]
    exact high_bound d hd
  · intro b hb d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    have h := (bound p hp).1
    rcases List.mem_append.mp hd with m | m
    · rw [(List.mem_replicate.mp m).2]; omega
    · have := high_bound d m; omega

set_option maxHeartbeats 1000000 in
def negDigit (p : DigitPair) := 9 - (p.2-p.1)
set_option maxHeartbeats 1000000 in
def posDigit (p : DigitPair) := p.2-p.1

set_option maxHeartbeats 1000000 in
def src (s : List Block) (z : ℕ) (i : Fin 10) :=
  [0,4,5,9].count i.val + (List.replicate z 5).count i.val +
    tally Prod.fst i.val s + tally Prod.snd i.val s

set_option maxHeartbeats 1000000 in
def dst (s : List Block) (z : ℕ) (i : Fin 10) :=
  [1,8,0,9].count i.val + (List.replicate z 9).count i.val +
    tally negDigit i.val s + tally posDigit i.val s

set_option maxHeartbeats 1000000 in
private theorem asc_eq (s : List Block) (z : ℕ) : KaprekarHistogram.ascWord (full s) z 5 =
    [0] ++ (expand s).map Prod.fst ++ [4] ++ List.replicate z 5 ++
      [5] ++ ((expand s).map Prod.snd).reverse ++ [9] := by
  simp [full,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,
    List.reverse_cons,List.reverse_append,List.map_append,List.map_reverse,List.append_assoc]

set_option maxHeartbeats 1000000 in
private theorem out_eq (s : List Block) (z : ℕ) : KaprekarHistogram.outWord (full s) z =
    [1] ++ (expand s).map negDigit ++ [8] ++ List.replicate z 9 ++
      [0] ++ ((expand s).map posDigit).reverse ++ [9] := by
  simp [full,KaprekarHistogram.outWord,KaprekarHistogram.negDigits,KaprekarHistogram.posDigits,
    KaprekarHistogram.gap,negDigit,posDigit,List.reverse_cons,List.reverse_append,
    List.map_append,List.map_reverse,List.append_assoc] <;> rfl

/- Source and destination are the actual digit histograms for one subtraction
at arbitrary run lengths, including equality at any intermediate boundary. -/
set_option maxHeartbeats 1000000 in
theorem step_eq (s : List Block) (z : ℕ) (bounds : ∀ b∈s, bounded b.1)
    (order : s.Pairwise (fun b c => nested b.1 c.1)) :
    KaprekarHistogram.step (src s z) = dst s z := by
  obtain ⟨valid,sorted⟩ := expanded s bounds order
  let n := (KaprekarHistogram.ascWord (full s) z 5).length
  apply And.left (b:=numDigits (KaprekarHistogram.out (src s z)) = n)
  apply transition (full s) z
  · intro p hp
    obtain ⟨l,r,u⟩ := valid p hp
    exact ⟨by omega,by omega⟩
  · simp [full]
  · exact asc_sorted _ _ valid sorted
  · intro i
    rw [asc_eq]
    simp only [src,List.count_append,List.count_reverse,count_map,List.count_cons,List.count_nil]
    omega
  · rw [out_eq]; simp
  · intro i
    rw [out_eq]
    simp only [dst,List.count_append,List.count_reverse,count_map,List.count_cons,List.count_nil]
    omega
  · rfl
  · dsimp [n]; rw [asc_eq]; simp

/- Interior counts and the outer pair determine a balanced histogram. -/
set_option maxHeartbeats 1000000 in
def histogram (a z : ℕ) (p : CutCycle.Phase) : Histogram :=
  ![a,p.b,p.c,p.d,p.e,p.e,p.d,p.c,p.b,a+z]

set_option maxHeartbeats 1000000 in
def readPhase (h : Histogram) : CutCycle.Phase := ⟨h 1,h 2,h 3,h 4⟩

set_option maxHeartbeats 1000000 in
@[simp] theorem read_histogram (a z : ℕ) (p : CutCycle.Phase) :
    readPhase (histogram a z p) = p := by cases p; rfl

end BlockWord

end

section

/-! The four low ranks and the same four ranks translated by Z can be merged
in fourteen orders. The same index in CutCycle classifies the output counts.
Ties may be assigned either admissible order. -/
open CutCycle
namespace BoundaryData

/- The ranks are measured after the last zero in the low half. -/
set_option maxHeartbeats 1000000 in
def marks (k : Fin 14) (z : ℕ) (p : Phase) : List ℕ := match k with
  | 0 => [0, p.b, p.b+p.c, p.b+p.c+p.d, z, p.b+z, p.b+p.c+z, p.b+p.c+p.d+z]
  | 1 => [0, p.b, p.b+p.c, z, p.b+p.c+p.d, p.b+z, p.b+p.c+z, p.b+p.c+p.d+z]
  | 2 => [0, p.b, p.b+p.c, z, p.b+z, p.b+p.c+p.d, p.b+p.c+z, p.b+p.c+p.d+z]
  | 3 => [0, p.b, p.b+p.c, z, p.b+z, p.b+p.c+z, p.b+p.c+p.d, p.b+p.c+p.d+z]
  | 4 => [0, p.b, z, p.b+p.c, p.b+p.c+p.d, p.b+z, p.b+p.c+z, p.b+p.c+p.d+z]
  | 5 => [0, p.b, z, p.b+p.c, p.b+z, p.b+p.c+p.d, p.b+p.c+z, p.b+p.c+p.d+z]
  | 6 => [0, p.b, z, p.b+p.c, p.b+z, p.b+p.c+z, p.b+p.c+p.d, p.b+p.c+p.d+z]
  | 7 => [0, p.b, z, p.b+z, p.b+p.c, p.b+p.c+p.d, p.b+p.c+z, p.b+p.c+p.d+z]
  | 8 => [0, p.b, z, p.b+z, p.b+p.c, p.b+p.c+z, p.b+p.c+p.d, p.b+p.c+p.d+z]
  | 9 => [0, z, p.b, p.b+p.c, p.b+p.c+p.d, p.b+z, p.b+p.c+z, p.b+p.c+p.d+z]
  | 10 => [0, z, p.b, p.b+p.c, p.b+z, p.b+p.c+p.d, p.b+p.c+z, p.b+p.c+p.d+z]
  | 11 => [0, z, p.b, p.b+p.c, p.b+z, p.b+p.c+z, p.b+p.c+p.d, p.b+p.c+p.d+z]
  | 12 => [0, z, p.b, p.b+z, p.b+p.c, p.b+p.c+p.d, p.b+p.c+z, p.b+p.c+p.d+z]
  | 13 => [0, z, p.b, p.b+z, p.b+p.c, p.b+p.c+z, p.b+p.c+p.d, p.b+p.c+p.d+z]

/- The low digit increases on a low boundary; the high digit decreases on
a translated one. These are the seven intermediate digit pairs. -/
set_option maxHeartbeats 1000000 in
def pairs (k : Fin 14) : List (ℕ × ℕ) := match k with
  | 0 => [(1,9), (2,9), (3,9), (4,9), (4,8), (4,7), (4,6)]
  | 1 => [(1,9), (2,9), (3,9), (3,8), (4,8), (4,7), (4,6)]
  | 2 => [(1,9), (2,9), (3,9), (3,8), (3,7), (4,7), (4,6)]
  | 3 => [(1,9), (2,9), (3,9), (3,8), (3,7), (3,6), (4,6)]
  | 4 => [(1,9), (2,9), (2,8), (3,8), (4,8), (4,7), (4,6)]
  | 5 => [(1,9), (2,9), (2,8), (3,8), (3,7), (4,7), (4,6)]
  | 6 => [(1,9), (2,9), (2,8), (3,8), (3,7), (3,6), (4,6)]
  | 7 => [(1,9), (2,9), (2,8), (2,7), (3,7), (4,7), (4,6)]
  | 8 => [(1,9), (2,9), (2,8), (2,7), (3,7), (3,6), (4,6)]
  | 9 => [(1,9), (1,8), (2,8), (3,8), (4,8), (4,7), (4,6)]
  | 10 => [(1,9), (1,8), (2,8), (3,8), (3,7), (4,7), (4,6)]
  | 11 => [(1,9), (1,8), (2,8), (3,8), (3,7), (3,6), (4,6)]
  | 12 => [(1,9), (1,8), (2,8), (2,7), (3,7), (4,7), (4,6)]
  | 13 => [(1,9), (1,8), (2,8), (2,7), (3,7), (3,6), (4,6)]

set_option maxHeartbeats 1000000 in
def gaps : List ℕ → List ℕ
  | a::b::xs => (b-a)::gaps (b::xs)
  | _ => []

set_option maxHeartbeats 1000000 in
def ordered : List ℕ → Prop
  | a::b::xs => a ≤ b ∧ ordered (b::xs)
  | _ => True

/- The two separately accounted endpoint pairs are omitted here. The
additional outer and inner pairs have counts a and E − Z − 1, respectively. -/
set_option maxHeartbeats 1000000 in
def blocks (k : Fin 14) (a z : ℕ) (p : Phase) : List ((ℕ × ℕ) × ℕ) :=
  ((0,9),a) :: ((pairs k).zip (gaps (marks k z p)) ++ [((4,5),p.e-z-1)])

set_option maxHeartbeats 1000000 in
def clause (k : Fin 14) : ℕ → Phase → Phase → Prop := match k with
  | 0 => CutCycle.chart0
  | 1 => CutCycle.chart1
  | 2 => CutCycle.chart2
  | 3 => CutCycle.chart3
  | 4 => CutCycle.chart4
  | 5 => CutCycle.chart5
  | 6 => CutCycle.chart6
  | 7 => CutCycle.chart7
  | 8 => CutCycle.chart8
  | 9 => CutCycle.chart9
  | 10 => CutCycle.chart10
  | 11 => CutCycle.chart11
  | 12 => CutCycle.chart12
  | 13 => CutCycle.chart13

set_option maxHeartbeats 1000000 in
theorem chart_of_clause {k : Fin 14} {z : ℕ} {p q : Phase} (h : clause k z p q) :
    Chart z p q := by
  fin_cases k <;> unfold Chart <;> simp only [clause] at h <;> tauto

/- Merge the two sorted lists by comparing only their current first ranks. -/
set_option maxHeartbeats 1000000 in
theorem cover (z : ℕ) (p : Phase) : ∃ k : Fin 14, ordered (marks k z p) := by
  by_cases h1 : p.b ≤ z
  · by_cases h2 : p.b+p.c ≤ z
    · by_cases h3 : p.b+p.c+p.d ≤ z
      · exact ⟨0, by simp [marks,ordered] <;> omega⟩
      · by_cases h4 : p.b+p.c+p.d ≤ p.b+z
        · exact ⟨1, by simp [marks,ordered] <;> omega⟩
        · by_cases h5 : p.b+p.c+p.d ≤ p.b+p.c+z
          · exact ⟨2, by simp [marks,ordered] <;> omega⟩
          · exact ⟨3, by simp [marks,ordered] <;> omega⟩
    · by_cases h3 : p.b+p.c ≤ p.b+z
      · by_cases h4 : p.b+p.c+p.d ≤ p.b+z
        · exact ⟨4, by simp [marks,ordered] <;> omega⟩
        · by_cases h5 : p.b+p.c+p.d ≤ p.b+p.c+z
          · exact ⟨5, by simp [marks,ordered] <;> omega⟩
          · exact ⟨6, by simp [marks,ordered] <;> omega⟩
      · by_cases h4 : p.b+p.c+p.d ≤ p.b+p.c+z
        · exact ⟨7, by simp [marks,ordered] <;> omega⟩
        · exact ⟨8, by simp [marks,ordered] <;> omega⟩
  · by_cases h2 : p.b+p.c ≤ p.b+z
    · by_cases h3 : p.b+p.c+p.d ≤ p.b+z
      · exact ⟨9, by simp [marks,ordered] <;> omega⟩
      · by_cases h4 : p.b+p.c+p.d ≤ p.b+p.c+z
        · exact ⟨10, by simp [marks,ordered] <;> omega⟩
        · exact ⟨11, by simp [marks,ordered] <;> omega⟩
    · by_cases h3 : p.b+p.c+p.d ≤ p.b+p.c+z
      · exact ⟨12, by simp [marks,ordered] <;> omega⟩
      · exact ⟨13, by simp [marks,ordered] <;> omega⟩

end BoundaryData

end

section

/-! Transfer the fourteen sorted rank orders to literal Kaprekar subtraction.
For each order, the multiplicities are consecutive differences of the eight
ranks. The outer pair has a further a copies and the inner pair a further
E − Z − 1. The order inequalities certify each natural subtraction. -/
open BlockWord BoundaryData CutCycle
open private KaprekarHistogram.step from OMAReductions.R_oeis_a164735_R1
namespace BoundaryTransfer

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
private theorem layout (k : Fin 14) (a z : ℕ) (p : Phase) :
    (∀ b∈blocks k a z p, bounded b.1) ∧
    (blocks k a z p).Pairwise (fun b c => nested b.1 c.1) := by
  fin_cases k <;> simp [blocks,pairs,marks,gaps,bounded,nested,List.pairwise_cons]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
private theorem input (k : Fin 14) (a z : ℕ) (p : Phase)
    (he : z<p.e) (hr : ordered (marks k z p)) :
    src (blocks k a z p) z = histogram (a+1) z p := by
  funext j
  fin_cases k <;> simp [ordered,marks] at hr <;> fin_cases j <;>
    simp [src,blocks,pairs,marks,gaps,tally,histogram,List.count_replicate] <;> omega

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
private theorem output (k : Fin 14) (a z : ℕ) (p : Phase)
    (he : z<p.e) (hr : ordered (marks k z p)) :
    clause k z p (readPhase (dst (blocks k a z p) z)) := by
  fin_cases k <;> simp [ordered,marks] at hr <;>
    simp [clause,CutCycle.chart0,CutCycle.chart1,CutCycle.chart2,CutCycle.chart3,
      CutCycle.chart4,CutCycle.chart5,CutCycle.chart6,CutCycle.chart7,CutCycle.chart8,
      CutCycle.chart9,CutCycle.chart10,CutCycle.chart11,CutCycle.chart12,CutCycle.chart13,
      readPhase,dst,blocks,pairs,marks,gaps,tally,negDigit,posDigit,List.count_replicate] <;> omega

/- For every positive outer multiplicity and E>Z, at least one of the
fourteen certified affine charts describes the actual next phase. -/
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
theorem actual (a z : ℕ) (p : Phase) (he : z<p.e) :
    Chart z p (readPhase (KaprekarHistogram.step (histogram (a+1) z p))) := by
  obtain ⟨k,hr⟩ := cover z p
  obtain ⟨hb,ho⟩ := layout k a z p
  rw [← input k a z p he hr, step_eq _ _ hb ho]
  exact chart_of_clause (output k a z p he hr)

end BoundaryTransfer

end

section

/-! The selected positive-surplus branch, stated directly for the official
predicate. The family was constructed and counted by Kauers and Koutschan.
Mapika's integer-polyhedron calculation gave the prior all-width classification. -/
open BalancedFamily BlockWord CutCycle
open private KaprekarHistogram.HistPoint KaprekarHistogram.step KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1
namespace Classified

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
private theorem edge {z : ℕ} {h : Histogram} (balanced : KaprekarCycles.matching h)
    (a : 0 < h 0) (hz : h 9 = h 0+z) (he : z < h 4) :
    Chart z (readPhase h) (readPhase (KaprekarHistogram.step h)) := by
  have form : histogram ((h 0-1)+1) z (readPhase h) = h := by
    obtain ⟨b,c,d,e⟩ := balanced
    have ha : h 0-1+1 = h 0 := by omega
    funext j
    fin_cases j <;> simp [histogram,readPhase,ha] <;> omega
  have result := BoundaryTransfer.actual (h 0-1) z (readPhase h) he
  rwa [form] at result

/- Nonnegative family parameters for every returning phase in the branch. -/
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
theorem parameters {n : ℕ} {h : Histogram} (live : KaprekarHistogram.HistPoint n h)
    (two : 2≤h 0) (outer : h 0≤h 9) : ∃ a b c d e z, row a b c d e z = h := by
  let z := h 9 - h 0
  have hz : h 9 = h 0 + z := by dsimp [z]; omega
  obtain ⟨t1,t2,n1,n2,hb,b1,b2,ep,eq,er⟩ := DirectCycle.of_live live two hz
  have c0 := edge hb (by omega) hz ep
  have c1 := edge b1 (by omega) (by rw [n1,t1,hz]) eq
  have c2 := edge b2 (by omega) (by rw [n2,t2,hz]) er
  rw [live.1] at c2
  obtain ⟨b,c,d⟩ := CutCycle.chamber (p:=readPhase h) ep eq er c0 c1 c2
  change z < h 1 at b
  change z < h 2 at c
  change z ≤ h 3 at d
  obtain ⟨mb,mc,md,me⟩ := hb
  refine ⟨h 0-1,h 1-z-1,h 2-z-1,h 3-z,h 4-z-1,z,?_⟩
  funext j
  fin_cases j <;> simp [row] <;> omega

/- A direct two-way membership test for the selected branch. The final
equality identifies the width of the actual decimal numbers in the cycle. -/
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
theorem at_width {n : ℕ} {h : Histogram} (balanced : KaprekarCycles.matching h)
    (two : 2 ≤ h 0) (outer : h 0 ≤ h 9) :
    KaprekarHistogram.HistPoint n h ↔
      let z := h 9-h 0
      z < h 1 ∧ z < h 2 ∧ z ≤ h 3 ∧ z < h 4 ∧ ¬(h 1 = h 2 ∧ h 2 = h 4) ∧
        n = 2*(h 0+h 1+h 2+h 3+h 4)+z := by
  constructor
  · intro live
    obtain ⟨a,b,c,d,e,z,eq⟩ := parameters live two outer
    subst h
    change KaprekarHistogram.HistPoint n (row a b c d e z) at live
    have wn := (BalancedFamily.rotate a b c d e z).2.symm.trans live.2.2.2.1
    have neq : ¬(b=c ∧ c=e) := fun t => live.2.1 ((fixed_iff a b c d e z).mpr t)
    unfold width at wn
    simp [row] <;> omega
  · let z := h 9-h 0
    rintro ⟨b,c,d,e,nd,nw⟩
    change z<h 1 at b
    change z<h 2 at c
    change z≤h 3 at d
    change z<h 4 at e
    change n = 2*(h 0+h 1+h 2+h 3+h 4)+z at nw
    have hz : h 9=h 0+z := by dsimp [z]; omega
    obtain ⟨mb,mc,md,me⟩ := balanced
    have shape : row (h 0-1) (h 1-z-1) (h 2-z-1) (h 3-z) (h 4-z-1) z = h := by
      funext j
      fin_cases j <;> simp [row] <;> omega
    have w : width (h 0-1) (h 1-z-1) (h 2-z-1) (h 3-z) (h 4-z-1) z = n := by
      unfold width; omega
    have neq : ¬(h 1-z-1 = h 2-z-1 ∧ h 2-z-1 = h 4-z-1) := by omega
    simpa only [shape,w] using
      (live_iff (h 0-1) (h 1-z-1) (h 2-z-1) (h 3-z) (h 4-z-1) z).mpr neq

end Classified

end

section

/-! Finite weighted compositions, with exactly the recurrence registered by Mapika. -/
namespace WeightedCounts


abbrev Tuple : List ℕ → Type
  | [] => Unit
  | _ :: ds => ℕ × Tuple ds

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
instance tupleDec (ds : List ℕ) : DecidableEq (Tuple ds) := by
  induction ds with
  | nil => exact inferInstanceAs (DecidableEq Unit)
  | cons w ws ih => exact inferInstanceAs (DecidableEq (ℕ × Tuple ws))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def cost : (ds : List ℕ) → Tuple ds → ℕ
  | [], _ => 0
  | d::ds, x => d * x.1 + cost ds x.2

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private def withHead {ds : List ℕ} (i : ℕ) : Tuple ds ↪ ℕ × Tuple ds :=
  ⟨Prod.mk i, fun _ _ h => (Prod.mk.inj h).2⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def tab : (ds : List ℕ) → ℕ → Finset (Tuple ds)
  | [], m => if m = 0 then {()} else ∅
  | d::ds, m => (Finset.range (m+1)).biUnion (fun i =>
    if d ∣ i then (tab ds (m-i)).map (withHead (i/d)) else ∅)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def ways (ds : List ℕ) : ℕ → ℕ :=
  ds.foldr (fun d next m => ∑ i ∈ Finset.range (m+1), if d ∣ i then next (m-i) else 0)
    (fun m => if m=0 then 1 else 0)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem disjointRows (d m : ℕ) (ds : List ℕ) :
    (↑(Finset.range (m+1)) : Set ℕ).PairwiseDisjoint (fun i =>
       if d ∣ i then (tab ds (m-i)).map (withHead (i/d)) else ∅) := by
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  dsimp only at hx hy
  split_ifs at hx hy with hi hj <;> simp_all only [Finset.notMem_empty,Finset.mem_map]
  obtain ⟨p,_,rfl⟩ := hx
  obtain ⟨q,_,e⟩ := hy
  have h := congrArg Prod.fst e
  change j/d = i/d at h
  exact ne (by simpa only [Nat.div_mul_cancel hi,Nat.div_mul_cancel hj] using congrArg (· * d) h.symm)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem card_tab (ds : List ℕ) (m : ℕ) : (tab ds m).card = ways ds m := by
  induction ds generalizing m with
  | nil => by_cases h : m = 0 <;> simp [tab,ways,h] <;> exact Finset.card_singleton _
  | cons d ds ih =>
    erw [tab, Finset.card_biUnion (disjointRows d m ds)]
    change _ = ∑ i ∈ Finset.range (m+1), if d ∣ i then ways ds (m-i) else 0
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [ih]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem mem_tab (ds : List ℕ) (pos : ∀ d ∈ ds, 0 < d) (m : ℕ) (x : Tuple ds) :
    x ∈ tab ds m ↔ cost ds x = m := by
  induction ds generalizing m with
  | nil =>
    change x ∈ (if m=0 then ({()} : Finset Unit) else ∅) ↔ 0=m
    cases x
    split_ifs with h <;> simp_all [eq_comm] <;> first | exact Finset.mem_singleton_self _ | exact Finset.notMem_empty _
  | cons d ds ih =>
    have hd : 0 < d := pos d (by simp)
    have positive : ∀ k ∈ ds, 0 < k := fun k hk => pos k (by simp [hk])
    obtain ⟨k,y⟩ := x
    change _ ↔ d*k + cost ds y = m
    erw [tab,Finset.mem_biUnion]
    constructor
    · rintro ⟨i,hi,sub⟩
      split_ifs at sub with h
      · obtain ⟨t,ht,e⟩ := Finset.mem_map.mp sub
        change (i/d,t) = (k,y) at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        rw [Nat.mul_comm,Nat.div_mul_cancel h,(ih positive (m-i) t).mp ht]
        simp only [Finset.mem_range] at hi
        omega
      · simp at sub
    · intro h
      refine ⟨d*k,Finset.mem_range.mpr (by omega),?_⟩
      rw [if_pos (dvd_mul_right d k)]
      apply Finset.mem_map.mpr
      refine ⟨y,(ih positive _ y).mpr (by omega),?_⟩
      change ((d*k)/d,y) = (k,y)
      rw [Nat.mul_div_cancel_left _ hd]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def shifted (ds : List ℕ) (n : ℕ) : Finset (Tuple ds) :=
  if 8 ≤ n then tab ds (n-8) else ∅

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem mem_shifted (ds : List ℕ) (pos : ∀ d ∈ ds, 0<d) (n : ℕ) (x : Tuple ds) :
    x ∈ shifted ds n ↔ 8 + cost ds x = n := by
  unfold shifted
  split_ifs with h
  · rw [mem_tab ds pos]; omega
  · simp only [Finset.notMem_empty, false_iff]; omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem card_shifted (ds : List ℕ) (n : ℕ) :
    (shifted ds n).card = if 8≤n then ways ds (n-8) else 0 := by
  unfold shifted
  split_ifs <;> simp [card_tab]

end WeightedCounts

end

section

/-! Counting the balanced family of Kauers and Koutschan with the exact two
weighted counts in Mapika's registered H1. The only remaining mathematical
hypothesis is necessity of the digit-count inequalities. -/
open OMA.S_oeis_a164735 KaprekarHistogram BalancedFamily WeightedCounts
open private KaprekarHistogram.HistPoint KaprekarHistogram.inDomain KaprekarHistogram.pointEquiv
  KaprekarHistogram.out KaprekarCycles.matching from OMAReductions.R_oeis_a164735_R1
namespace BalancedCount


abbrev Full := Tuple [9,2,2,2,2,2]
abbrev Short := Tuple [9,2,2,6]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def encode : Full → Histogram
  | (z,a,d,b,c,e,_) => row a b c d e z
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def diag : Full → Prop
  | (_,_,_,b,c,e,_) => b=c ∧ c=e
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private def inflate : Short ↪ Full :=
  ⟨fun (z,a,d,t,_) => (z,a,d,t,t,t,()),by
    rintro ⟨z,a,d,t,⟨⟩⟩ ⟨z',a',d',t',⟨⟩⟩ eq
    simpa using eq⟩
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem injective : Function.Injective encode := by
  rintro ⟨z,a,d,b,c,e,⟨⟩⟩ ⟨z',a',d',b',c',e',⟨⟩⟩ eq
  have h0 := congrFun eq 0
  have h9 := congrFun eq 9
  have h1 := congrFun eq 1
  have h2 := congrFun eq 2
  have h3 := congrFun eq 3
  have h4 := congrFun eq 4
  simp [encode,row] at h0 h9 h1 h2 h3 h4
  simp only [Prod.mk.injEq, and_true, true_and]
  omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private def W (ds : List ℕ) (n : ℕ) := if 8≤n then ways ds (n-8) else 0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem full_mem (n : ℕ) (z a d b c e : ℕ) :
    (z,a,d,b,c,e,()) ∈ shifted [9,2,2,2,2,2] n ↔ width a b c d e z = n := by
  rw [mem_shifted _ (by decide)]
  simp [cost,width] <;> omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem short_mem (n : ℕ) (z a d t : ℕ) :
    (z,a,d,t,()) ∈ shifted [9,2,2,6] n ↔ width a t t d t z = n := by
  rw [mem_shifted _ (by decide)]
  simp [cost,width] <;> omega

open scoped Classical in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private noncomputable def good (n : ℕ) : Finset Full :=
  (shifted [9,2,2,2,2,2] n).filter (fun p => ¬ diag p)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem good_mem (n z a d b c e : ℕ) :
    (z,a,d,b,c,e,()) ∈ good n ↔ width a b c d e z = n ∧ ¬(b=c ∧ c=e) := by
  classical
  rw [good,Finset.mem_filter,full_mem]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem count (n : ℕ) : (good n).card + W [9,2,2,6] n = W [9,2,2,2,2,2] n := by
  classical
  have eq : (shifted [9,2,2,2,2,2] n).filter diag = (shifted [9,2,2,6] n).map inflate := by
    ext ⟨z,a,d,b,c,e,⟨⟩⟩
    rw [Finset.mem_filter,full_mem,Finset.mem_map]
    constructor
    · rintro ⟨hw,h⟩
      change b=c ∧ c=e at h
      obtain ⟨hbc,hce⟩ := h
      subst c; subst e
      exact ⟨(z,a,d,b,()),(short_mem ..).mpr hw,rfl⟩
    · rintro ⟨⟨u,v,w,t,⟨⟩⟩,hin,he⟩
      change (u,v,w,t,t,t,()) = (z,a,d,b,c,e,()) at he
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := (by simpa only [Prod.mk.injEq] using he :
        u=z ∧ v=a ∧ w=d ∧ t=b ∧ t=c ∧ t=e ∧ ()=())
      exact ⟨(short_mem ..).mp hin,⟨rfl,rfl⟩⟩
  have h := Finset.card_filter_add_card_filter_not (s:=shifted [9,2,2,2,2,2] n) diag
  rw [eq,Finset.card_map,card_shifted,card_shifted] at h
  change W [9,2,2,6] n + (good n).card = W [9,2,2,2,2,2] n at h
  omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def accepted (n : ℕ) (h : Histogram) := KaprekarHistogram.inDomain h ∧
  KaprekarHistogram.HistPoint n h ∧ KaprekarCycles.matching h
abbrev State (n : ℕ) := {h // accepted n h}

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private instance (n : ℕ) : Finite (State n) := by
  let f (x : State n) := (KaprekarHistogram.pointEquiv n KaprekarCycles.matching).symm ⟨x.val,x.property.2⟩
  apply Finite.of_injective f
  intro x y eq
  have h := (KaprekarHistogram.pointEquiv n KaprekarCycles.matching).symm.injective eq
  exact Subtype.ext (congrArg (fun t : {u // KaprekarHistogram.HistPoint n u ∧ KaprekarCycles.matching u} => t.val) h)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem realizes (n : ℕ) (p : Full) (hp : p ∈ good n) : accepted n (encode p) := by
  obtain ⟨z,a,d,b,c,e,⟨⟩⟩ := p
  obtain ⟨hw,hn⟩ := (good_mem ..).mp hp
  subst n
  have live := (live_iff a b c d e z).mpr hn
  exact ⟨raw_inDomain live,live,by simp [encode,row,KaprekarCycles.matching]⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private def realize (n : ℕ) (p : ↥(good n)) : State n := ⟨encode p.val,realizes n p.val p.property⟩
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem realize_inj (n : ℕ) : Function.Injective (realize n) :=
  fun _ _ h => Subtype.ext (injective (congrArg Subtype.val h))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem lower_bound (n : ℕ) :
    W [9,2,2,2,2,2] n ≤ Nat.card (State n) + W [9,2,2,6] n := by
  have h := Nat.card_le_card_of_injective (realize n) (realize_inj n)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  have e := count n
  omega

/- Every live balanced phase has the proposed form, with no width bound. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def Exhaustion := ∀ n h, KaprekarHistogram.HistPoint n h → KaprekarCycles.matching h →
  ∃ p, encode p = h

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem h1_iff_exhaustion : OMA.R_oeis_a164735_R1.H1 ↔ Exhaustion := by
  constructor
  · intro target n h live bal
    have e := target n
    change Nat.card (State n) + W [9,2,2,6] n = W [9,2,2,2,2,2] n at e
    have hc := count n
    have le : Nat.card (State n) ≤ Nat.card ↥(good n) := by
      rw [Nat.card_eq_fintype_card (α:=↥(good n)),Fintype.card_coe]; omega
    have bij := (realize_inj n).bijective_of_nat_card_le le
    obtain ⟨p,hp⟩ := bij.2 ⟨h,raw_inDomain live,live,bal⟩
    exact ⟨p.val,congrArg Subtype.val hp⟩
  · intro allRows n
    change Nat.card (State n) + W [9,2,2,6] n = W [9,2,2,2,2,2] n
    have surj : Function.Surjective (realize n) := by
      rintro ⟨h,_,hl,hb⟩
      obtain ⟨⟨z,a,d,b,c,e,⟨⟩⟩,rfl⟩ := allRows n h hl hb
      have hw := (rotate a b c d e z).2.symm.trans hl.2.2.2.1
      have hn := (live_iff a b c d e z).mp (hw.symm ▸ hl)
      exact ⟨⟨_,(good_mem ..).mpr ⟨hw,hn⟩⟩,rfl⟩
    rw [← Nat.card_eq_of_bijective _ ⟨realize_inj n,surj⟩,Nat.card_eq_fintype_card,Fintype.card_coe]
    exact count n

end BalancedCount

end

section

/-! Use the checked family enumeration to express the exact registered
count with a single remaining necessity condition. -/
open BalancedFamily BalancedCount
open private KaprekarHistogram.HistPoint KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1
namespace RegisteredCount

/- Outstanding case on the public count, including zero and one zero digit. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def Small := ∀ n h, KaprekarHistogram.HistPoint n h → KaprekarCycles.matching h →
  h 0 ≤ 1 → ∃ p, encode p = h

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem encode_large {n : ℕ} {h : Histogram}
    (live : KaprekarHistogram.HistPoint n h) (two : 2 ≤ h 0) (outer : h 0 ≤ h 9) :
    ∃ p, encode p = h := by
  obtain ⟨a,b,c,d,e,z,form⟩ := Classified.parameters live two outer
  exact ⟨(z,a,d,b,c,e,()),form⟩

/- The selected positive-surplus statement, with the original quantifiers. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem positive : ∀ n h, KaprekarHistogram.HistPoint n h → KaprekarCycles.matching h →
    2 ≤ h 0 → h 0 < h 9 → ∃ p, encode p = h := by
  intro n h live _ two more
  exact encode_large live two more.le

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem h1_iff_small : OMA.R_oeis_a164735_R1.H1 ↔ Small := by
  rw [BalancedCount.h1_iff_exhaustion]
  constructor
  · exact fun family n h live bal _ => family n h live bal
  · intro small n h live bal
    by_cases few : h 0 ≤ 1
    · exact small n h live bal few
    · exact encode_large live (by omega) (BalancedGate.surplus_nonnegative live bal)

end RegisteredCount

end
end

section
/-! Arbitrary run-length decimal subtraction. Ported from the A164734 run
words and Math Agent 1's two-parameter certificate to Mapika's merged A164735
subtraction. The kernel checks the procedure against the registered digit word. -/
open OMA.S_oeis_a164735 KaprekarHistogram
open private KaprekarHistogram.hist KaprekarHistogram.ascWord KaprekarHistogram.Lo
  KaprekarHistogram.Hi KaprekarHistogram.gap KaprekarHistogram.Legal
  KaprekarHistogram.outWord KaprekarHistogram.base KaprekarHistogram.correction
  KaprekarHistogram.atDigit from OMAReductions.R_oeis_a164735_R1
namespace SmallWords.Runs
abbrev Runs := List (ℕ × ℕ)

def expand : Runs → List ℕ
  | [] => []
  | (d, n) :: r => List.replicate n d ++ expand r

theorem expand_append (a b : Runs) : expand (a ++ b) = expand a ++ expand b := by
  induction a with
  | nil => simp [expand]
  | cons v t ih => simp [expand, ih, List.append_assoc]

theorem expand_reverse (a : Runs) : expand a.reverse = (expand a).reverse := by
  induction a with
  | nil => rfl
  | cons v t ih => simp [List.reverse_cons, expand_append, expand, ih]

theorem mem_expand {d : ℕ} {a : Runs} (h : d ∈ expand a) :
    ∃ v ∈ a, v.1 = d := by
  induction a with
  | nil => simp [expand] at h
  | cons v t ih =>
    rcases List.mem_append.mp h with h | h
    · exact ⟨v, .head _, (List.mem_replicate.mp h).2.symm⟩
    · obtain ⟨w, hw, rfl⟩ := ih h
      exact ⟨w, .tail _ hw, rfl⟩

theorem sorted_expand (r : Runs) (h : r.Pairwise (fun a b => a.1 ≤ b.1)) :
    (expand r).Pairwise (· ≤ ·) := by
  induction r with
  | nil => simp [expand]
  | cons v t ih =>
    have ⟨hv, ht⟩ := List.pairwise_cons.mp h
    apply List.pairwise_append.mpr
    refine ⟨by simp, ih ht, ?_⟩
    intro a ha b hb
    obtain ⟨w, hw, he⟩ := mem_expand hb
    exact (List.mem_replicate.mp ha).2 ▸ he ▸ hv w hw

theorem count_expand (d : ℕ) (r : Runs) :
    (expand r).count d = (r.map fun v => if v.1 = d then v.2 else 0).sum := by
  induction r with
  | nil => simp [expand]
  | cons v r ih =>
    simp only [expand, List.count_append, List.count_replicate, beq_iff_eq, List.map_cons, List.sum_cons, ih]


end SmallWords.Runs
namespace SmallWords

abbrev Pair := ℕ × ℕ
abbrev good (p : Pair) := p.1 < p.2 ∧ p.2 < 10
abbrev observed := KaprekarHistogram.hist
abbrev gap := KaprekarHistogram.gap
set_option maxHeartbeats 1200000 in
def comp (p : Pair) := 9-gap p
set_option maxHeartbeats 1200000 in
def hit (i d : ℕ) : ℕ := if i=d then 1 else 0
abbrev input (ps : List Pair) (m k : ℕ) := KaprekarHistogram.ascWord ps k m
abbrev Block := Pair × ℕ
set_option maxHeartbeats 1200000 in
def pairs (bs : List Block) : List Pair := bs.flatMap fun b => List.replicate b.2 b.1
set_option maxHeartbeats 1200000 in
def labels (bs : List Block) (f : Pair → ℕ) : SmallWords.Runs.Runs :=
  bs.map fun b => (f b.1,b.2)
set_option maxHeartbeats 1200000 in
def total (bs : List Block) (f : Pair → ℕ) (d : ℕ) : ℕ :=
  (bs.map fun b => if f b.1=d then b.2 else 0).sum

set_option maxHeartbeats 1200000 in
theorem map_pairs (bs : List Block) (f : Pair → ℕ) :
    (pairs bs).map f = SmallWords.Runs.expand (labels bs f) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [pairs,labels,SmallWords.Runs.expand] at ih ⊢; exact ih

set_option maxHeartbeats 1200000 in
theorem count_pairs (bs : List Block) (f : Pair → ℕ) (d : ℕ) :
    ((pairs bs).map f).count d = total bs f d := by
  rw [map_pairs, SmallWords.Runs.count_expand]
  simp [labels,total,Function.comp_def]

set_option maxHeartbeats 1200000 in
theorem reverse_pairs (bs : List Block) : (pairs bs).reverse = pairs bs.reverse := by
  induction bs with
  | nil => rfl
  | cons b t ih => simp [pairs, List.reverse_cons] at ih ⊢; exact ih

set_option maxHeartbeats 1200000 in
theorem first_pairs {bs : List Block} {p : Pair} {n : ℕ} (h : bs.head?=some (p,n))
    (hn : 0<n) : ∃ t, pairs bs=p::t := by
  cases bs with
  | nil => simp at h
  | cons b bs =>
    have hb : b=(p,n) := Option.some.inj h
    subst b
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact ⟨List.replicate k p ++ pairs bs,by simp [pairs,List.replicate_succ]⟩

set_option maxHeartbeats 1200000 in
def src (bs : List Block) (m k : ℕ) : SmallWords.Runs.Runs :=
  labels bs Prod.fst ++ [(m,k)] ++ labels bs.reverse Prod.snd

set_option maxHeartbeats 1200000 in
theorem input_src (bs : List Block) (m k : ℕ) :
    input (pairs bs) m k = SmallWords.Runs.expand (src bs m k) := by
  simp [src,input,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,SmallWords.Runs.expand_append,SmallWords.Runs.expand,reverse_pairs,map_pairs,List.append_assoc]

set_option maxHeartbeats 1200000 in
theorem scalar_step {x : ℕ} {bs : List Block} {p r : Pair} {np nr m k : ℕ}
    (first : bs.head?=some (p,np)) (last : bs.reverse.head?=some (r,nr))
    (hfp : 0<np) (hlp : 0<nr) (hm : m<10)
    (bounds : ∀ b∈bs, good b.1)
    (sorted : (src bs m k).Pairwise (fun a b => a.1≤b.1))
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (hin : ∀ d : Fin 10, observed x d =
      total bs Prod.fst d + total bs Prod.snd d + (if m=d.val then k else 0)) :
    ∀ d : Fin 10, observed (kaprekar x) d + hit (comp p) d + hit (gap r) d =
      total bs gap d + total bs comp d + (if 9=d.val then k else 0) +
      hit (10-gap p) d + hit (gap r-1) d := by
  let P := pairs bs
  obtain ⟨ps,hps⟩ := first_pairs first hfp
  obtain ⟨t,ht⟩ := first_pairs last hlp
  have hr : P.reverse=r::t := (reverse_pairs bs).trans ht
  have hg : ∀ q∈P, good q := by
    intro q h
    obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp h
    exact (List.mem_replicate.mp hq).2 ▸ bounds b hb
  have digitbound : ∀ d∈input P m k, d<10 := by
    intro d hd
    simp only [input,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,List.mem_append,List.mem_map,List.mem_replicate,List.mem_reverse] at hd
    rcases hd with ⟨q,hq,rfl⟩ | ⟨_,rfl⟩ | ⟨q,hq,rfl⟩
    · exact (hg q hq).1.trans (hg q hq).2
    · exact hm
    · exact (hg q hq).2
  have hperm : (Nat.digits 10 x).Perm (input P m k) := by
    apply List.perm_iff_count.mpr
    intro d
    by_cases hd : d<10
    · have hh := hin ⟨d,hd⟩
      simpa only [observed,KaprekarHistogram.hist,input,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,List.count_append, List.map_reverse, List.count_reverse,
        List.count_replicate, beq_iff_eq, P, count_pairs, add_assoc, add_left_comm, add_comm] using hh
    · rw [List.count_eq_zero_of_not_mem (fun h => hd (Nat.digits_lt_base (by decide) h)),
          List.count_eq_zero_of_not_mem (fun h => hd (digitbound _ h))]
  have hpairs : (input P m k).Pairwise (· ≤ ·) := by
    rw [show P=pairs bs from rfl, input_src]
    exact SmallWords.Runs.sorted_expand _ sorted
  have heq := ((List.perm_insertionSort (· ≤ ·) (Nat.digits 10 x)).trans hperm).eq_of_pairwise'
    (List.pairwise_insertionSort _ _) hpairs

  change P = p :: ps at hps
  change _ = KaprekarHistogram.ascWord P k m at heq
  have hn : P ≠ [] := by simp [hps]
  have head : P.head hn = p := by simp [hps]
  have last : P.getLast hn = r := by
    have h : P.reverse.head (by simpa using hn) = r := by simp [hr]
    simpa using h
  have cap := kaprekar_column_word x P k m hg hn hm heq
  obtain ⟨len,bounds'⟩ := outWord_digits P k m hg hn hm
  have hw : Nat.digits 10 (kaprekar x) = KaprekarHistogram.outWord P k := by
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1<10) _ _ _ _
    · rw [width,len,←heq,List.length_insertionSort]
    · exact fun d hd => Nat.digits_lt_base (by decide) hd
    · exact bounds'
    · simpa only [Nat.ofDigits_digits] using cap
  intro d
  have form := word_histogram P k d.val hn
  rw [head,last] at form
  change (Nat.digits 10 (kaprekar x)).count d.val + _ + _ = _
  rw [hw]
  change ((KaprekarHistogram.outWord P k).count d.val : ℤ) =
    ((P.map gap).count d.val : ℤ) + ((P.map comp).count d.val : ℤ) +
    (if d.val=9 then (k:ℤ) else 0) + _ at form
  rw [show P=pairs bs from rfl,count_pairs,count_pairs] at form
  have hitCast (i : ℕ) : (hit i d.val : ℤ) = KaprekarHistogram.atDigit d.val i := by
    by_cases h : i=d.val <;> simp [hit,KaprekarHistogram.atDigit,h]
  have midCast : ((if 9=d.val then k else 0 : ℕ) : ℤ) = (if d.val=9 then (k:ℤ) else 0) := by
    by_cases h : d.val=9 <;> simp [h,Ne.symm]
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_add,hitCast,midCast]
  simp only [KaprekarHistogram.correction] at form
  dsimp only [P,comp,gap] at form ⊢
  omega

end SmallWords
end

section
/-! The two-parameter program and orthant splits adapt Math Agent 1's affine
replay for A164736 to the registered period-three map. -/
namespace SmallPlane
open SmallWords OMA.S_oeis_a164735
open private KaprekarHistogram.hist KaprekarHistogram.HistPoint KaprekarHistogram.step
  KaprekarHistogram.point_backward KaprekarHistogram.preceding from OMAReductions.R_oeis_a164735_R1
structure A where
  c : ℕ
  s : ℕ
  t : ℕ
  deriving DecidableEq, Repr, Inhabited

def lit (n : ℕ) : A := ⟨n,0,0⟩
def plus (a b : A) : A := ⟨a.c+b.c,a.s+b.s,a.t+b.t⟩
def minus (a b : A) : A := ⟨a.c-b.c,a.s-b.s,a.t-b.t⟩
def ev (u v : ℕ) (a : A) := a.c + a.s*u + a.t*v
@[simp] theorem ev_lit (u v n : ℕ) : ev u v (lit n)=n := by simp [ev,lit]
@[simp] theorem ev_plus (u v : ℕ) (a b : A) : ev u v (plus a b)=ev u v a+ev u v b := by
  simp only [plus, ev,Nat.add_mul]; omega
theorem ev_pos {a : A} {u v : ℕ} (h : 0<a.c) : 0<ev u v a := by simp [ev]; omega

abbrev Row := List A
def pick (h : Row) (d : ℕ) := h[d]?.getD (lit 0)
def represents (x u v : ℕ) (h : Row) := ∀ d : Fin 10, observed x d = ev u v (pick h d)
abbrev Group := Pair × A
def amount (bs : List Group) (f : Pair → ℕ) (d : ℕ) : A :=
  bs.foldr (fun b rest => if f b.1=d then plus b.2 rest else rest) (lit 0)
def materialize (bs : List Group) (u v : ℕ) : List Block := bs.map fun b => (b.1,ev u v b.2)
theorem ev_amount (u v : ℕ) (bs : List Group) (f : Pair → ℕ) (d : ℕ) :
    ev u v (amount bs f d)=total (materialize bs u v) f d := by
  induction bs with
  | nil => simp [amount,materialize,total]
  | cons b bs ih =>
    by_cases eq : f b.1=d <;>
      simp [amount,materialize,total,eq] at ih ⊢ <;> exact ih

def token (d i : ℕ) := lit (hit i d)
def center (d i : ℕ) (value : A) := if i=d then value else lit 0
@[simp] theorem ev_center (u v d i : ℕ) (value : A) :
    ev u v (center d i value) = if i=d then ev u v value else 0 := by
  by_cases h : i=d <;> simp [center,h]

def order (bs : List Group) (m : ℕ) : List ℕ :=
  bs.map (fun b => b.1.1) ++ [m] ++ bs.reverse.map (fun b => b.1.2)
structure Plan where
  blocks : List Group
  mid : ℕ
  leftOver : A
  out : Row
  deriving Inhabited
def verified (h : Row) (p : Plan) : Bool :=
  match p.blocks.head?, p.blocks.reverse.head? with
  | some a, some b =>
    decide (0<a.2.c ∧ 0<b.2.c ∧ p.mid<10) &&
    (p.blocks.all fun z => decide (z.1.1 < z.1.2 ∧ z.1.2 < 10)) &&
    decide ((order p.blocks p.mid).Pairwise (· ≤ ·)) &&
    (List.finRange 10).all fun d =>
      let n := d.val
      decide (pick h n =
        plus (plus (amount p.blocks Prod.fst n) (amount p.blocks Prod.snd n)) (center n p.mid p.leftOver)) &&
      decide (plus (plus (pick p.out n) (token n (comp a.1))) (token n (gap b.1)) =
        plus (plus (plus (plus (amount p.blocks gap n) (amount p.blocks comp n)) (center n 9 p.leftOver))
          (token n (10-gap a.1))) (token n (gap b.1-1)))
  | _,_ => false

theorem verified_step {x u v : ℕ} {h : Row} {p : Plan}
    (checked : verified h p=true) (input : represents x u v h)
    (width : (Nat.digits 10 (kaprekar x)).length=(Nat.digits 10 x).length) :
    represents (kaprekar x) u v p.out := by
  unfold verified at checked
  split at checked
  next a b ha hb =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
    obtain ⟨⟨⟨⟨hfa,hlb,hm⟩,hg⟩,hs⟩,he⟩ := checked
    let bs := materialize p.blocks u v
    have hf : bs.head?=some (a.1,ev u v a.2) := by simp [bs,materialize,List.head?_map,ha]
    have hl : bs.reverse.head?=some (b.1,ev u v b.2) := by
      simp [bs,materialize,← List.map_reverse,List.head?_map,hb]
    have bounds : ∀ w∈bs, good w.1 := by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
      exact hg z hz
    have hs' : (src bs p.mid (ev u v p.leftOver)).Pairwise (fun a b => a.1 ≤ b.1) := by
      apply (List.pairwise_map (R:=((· ≤ ·) : ℕ → ℕ → Prop)) (f:=Prod.fst)).mp
      simpa [src,bs,materialize,labels,order,List.map_append,List.map_map,
        ← List.map_reverse,Function.comp_def] using hs
    have eqs (d : Fin 10) := he d (List.mem_finRange d)
    have hin d := congrArg (ev u v) (eqs d).1
    have hactual := scalar_step hf hl (ev_pos hfa) (ev_pos hlb) hm bounds hs' width (fun d => by
      rw [input d]
      simpa only [ev_plus,ev_amount,ev_center,bs] using hin d)
    intro d
    have hout := congrArg (ev u v) (eqs d).2
    simp only [ev_plus,ev_amount,ev_center,token,ev_lit] at hout
    have actual := hactual d
    dsimp only [bs] at actual
    omega
  next => contradiction

def coordLE (a b : A) := decide (a.c ≤ b.c ∧ a.s ≤ b.s ∧ a.t ≤ b.t)
def finish (bs : List Group) (m : ℕ) (z : A) : Option Plan := do
  let a ← bs.head?
  let b ← bs.reverse.head?
  let out := (List.range 10).map fun d =>
    let bulk := plus (plus (amount bs gap d) (amount bs comp d)) (center d 9 z)
    let add := plus (token d (10-gap a.1)) (token d (gap b.1-1))
    let drop := plus (token d (comp a.1)) (token d (gap b.1))
    minus (plus bulk add) drop
  return ⟨bs,m,z,out⟩

def scan : ℕ → ℕ → ℕ → Row → List Group → Option Plan
  | 0,_,_,_,_ => none
  | fuel+1,i,j,stock,rev =>
    if i≥j then finish rev.reverse i (pick stock i) else
    let l := pick stock i
    let r := pick stock j
    if l=lit 0 then scan fuel (i+1) j stock rev else
    if r=lit 0 then scan fuel i (j-1) stock rev else
    if coordLE l r then
      scan fuel (i+1) j (stock.set j (minus r l)) (((i,j),l)::rev)
    else if coordLE r l then
      scan fuel i (j-1) (stock.set i (minus l r)) (((i,j),r)::rev)
    else none

def advanceRow (h : Row) : Option Row := do
  let p ← scan 12 0 9 h []
  if verified h p then return p.out else none

theorem next_sound {x u v : ℕ} {h t : Row} (ok : advanceRow h=some t)
    (base : represents x u v h)
    (width : (Nat.digits 10 (kaprekar x)).length=(Nat.digits 10 x).length) :
    represents (kaprekar x) u v t := by
  unfold advanceRow at ok
  cases he : scan 12 0 9 h [] with
  | none => simp [he] at ok
  | some p =>
    cases hv : verified h p with
    | false => simp [he,hv] at ok
    | true =>
      have e : p.out=t := by simpa [he,hv] using ok
      rw [← e]
      exact verified_step hv base width

def smaller (a b : A) : Bool := decide (a.c<b.c ∧ a.s≤b.s ∧ a.t≤b.t)
def different (a b : Row) : Bool := (List.finRange 10).any fun d =>
  smaller (pick a d.val) (pick b d.val) || smaller (pick b d.val) (pick a d.val)
theorem smaller_sound {a b : A} {u v : ℕ} (h : smaller a b=true) : ev u v a < ev u v b := by
  obtain ⟨hc,hs,ht⟩ := of_decide_eq_true h
  exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hc (Nat.mul_le_mul_right u hs))
    (Nat.mul_le_mul_right v ht)
theorem different_sound {x u v : ℕ} {h t : Row} (ok : different h t=true)
    (a : represents x u v h) (b : represents x u v t) : False := by
  obtain ⟨d,_,v'⟩ := List.any_eq_true.mp ok
  have e := (a d).symm.trans (b d)
  simp only [Bool.or_eq_true] at v'
  rcases v' with g|g
  · exact (smaller_sound g).ne e
  · exact (smaller_sound g).ne e.symm

inductive SplitKind | s | t | diagonal
inductive Cover | leaf | fork (how : SplitKind) (left right : Cover)
def left : SplitKind → A → A
  | .s,a => ⟨a.c,0,a.t⟩
  | .t,a => ⟨a.c,a.s,0⟩
  | .diagonal,a => ⟨a.c,a.s+a.t,a.t⟩
def right : SplitKind → A → A
  | .s,a => ⟨a.c+a.s,a.s,a.t⟩
  | .t,a => ⟨a.c+a.t,a.s,a.t⟩
  | .diagonal,a => ⟨a.c+a.s,a.s,a.s+a.t⟩
def covered (check : A → A → Bool) : Cover → A → A → Bool
  | .leaf,a,z => check a z
  | .fork k l r,a,z => covered check l (left k a) (left k z) &&
                        covered check r (right k a) (right k z)

theorem covered_sound {P : ℕ → ℕ → Prop} {check : A → A → Bool}
    (base : ∀ a z, check a z=true → ∀ u v, P (ev u v a) (ev u v z))
    (tree : Cover) (a z : A) (ok : covered check tree a z=true) (u v : ℕ) :
    P (ev u v a) (ev u v z) := by
  induction tree generalizing a z u v with
  | leaf => exact base a z ok u v
  | fork k l r il ir =>
    simp only [covered,Bool.and_eq_true] at ok
    obtain ⟨hl,hr⟩ := ok
    cases k with
    | s =>
      cases u with
      | zero => simpa [left,ev] using il _ _ hl 0 v
      | succ u => simpa [right,ev,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ hr u v
    | t =>
      cases v with
      | zero => simpa [left,ev] using il _ _ hl u 0
      | succ v => simpa [right,ev,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ hr u v
    | diagonal =>
      by_cases h : u≤v
      · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
        simpa [left,ev,Nat.add_mul,Nat.mul_add,add_assoc,add_left_comm,add_comm] using il _ _ hl u d
      · obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le (show v+1≤u by omega)
        subst u
        simpa [right,ev,Nat.add_mul,Nat.mul_add,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ hr d v


def excludes3 (h : Row) : Bool :=
  match advanceRow h with
  | none => false
  | some i => (i == h) || match advanceRow i with
    | none => false
    | some j => (j == h) || match advanceRow j with
      | none => false
      | some k => different k h

theorem excludes3_sound {h : Row} (ok : excludes3 h=true) {x u v : ℕ}
    (hx : represents x u v h) (back : kaprekar (kaprekar (kaprekar x))=x)
    (ne : observed (kaprekar x) ≠ observed x)
    (w0 : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (w1 : (Nat.digits 10 (kaprekar (kaprekar x))).length = (Nat.digits 10 (kaprekar x)).length)
    (w2 : (Nat.digits 10 (kaprekar (kaprekar (kaprekar x)))).length =
      (Nat.digits 10 (kaprekar (kaprekar x))).length) : False := by
  cases e1 : advanceRow h with
  | none => simp [excludes3,e1] at ok
  | some i =>
    have h1 := next_sound e1 hx w0
    by_cases eq : i=h
    · subst i
      exact ne (funext fun d => (h1 d).trans (hx d).symm)
    cases e2 : advanceRow i with
    | none => simp [excludes3,e1,e2,eq] at ok
    | some j =>
      have h2 := next_sound e2 h1 w1
      by_cases eq2 : j=h
      · subst j
        have v : observed (kaprekar (kaprekar x))=observed x := funext fun d => (h2 d).trans (hx d).symm
        have v' := congrArg KaprekarHistogram.step v
        change KaprekarHistogram.step (KaprekarHistogram.hist _) = KaprekarHistogram.step (KaprekarHistogram.hist _) at v'
        simp only [KaprekarHistogram.step_hist,back] at v'
        exact ne v'.symm
      cases e3 : advanceRow j with
      | none => simp [excludes3,e1,e2,e3,eq,eq2] at ok
      | some k =>
        have h3 := next_sound e3 h2 w2
        rw [back] at h3
        exact different_sound (by simpa [excludes3,e1,e2,e3,eq,eq2] using ok) h3 hx

def uniform (g : ℕ) (t k : A) : Row := (List.range 10).map fun d =>
  plus (plus (center d g t) (center d (9-g) t))
      (plus (plus (token d (10-g)) (token d (g-1))) (center d 9 k))

theorem uniform_value (g : ℕ) (t k : A) (u v : ℕ) (d : Fin 10) :
    ev u v (pick (uniform g t k) d.val) =
    (if g=d.val then ev u v t else 0)+(if 9-g=d.val then ev u v t else 0)+
    ((hit (10-g) d.val+hit (g-1) d.val)+(if 9=d.val then ev u v k else 0)) := by
  have hd := d.isLt
  simp [pick,uniform,List.getElem?_eq_getElem,hd,token]

def Single (g t k : ℕ) (d : Fin 10) : ℕ :=
  (if g=d.val then t else 0)+(if 9-g=d.val then t else 0)+
    ((hit (10-g) d.val+hit (g-1) d.val)+(if 9=d.val then k else 0))

theorem exclude_uniform {g : ℕ} (tree : Cover)
    (ok : covered (fun a z => excludes3 (uniform g a z)) tree ⟨0,1,0⟩ ⟨0,0,1⟩=true)
    (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single g t k) := by
  let P := fun t k : ℕ => ¬KaprekarHistogram.HistPoint n (Single g t k)
  have leaf (a z : A) (pass : excludes3 (uniform g a z)=true) (u v : ℕ) :
      P (ev u v a) (ev u v z) := by
    intro live
    obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward live
    generalize hn : KaprekarHistogram.preceding (Single g (ev u v a) (ev u v z))=x at hp he
    obtain ⟨back,notFix,w0,w1,w2⟩ := hp
    change kaprekar (kaprekar (kaprekar x))=x at back
    change kaprekar x≠x at notFix
    change numDigits x=n at w0
    change numDigits (kaprekar x)=n at w1
    change numDigits (kaprekar (kaprekar x))=n at w2
    have zero : kaprekar 0=0 := by decide
    have nx : x≠0 := by intro e; rw [e,zero] at notFix; exact notFix rfl
    have n1 : kaprekar x≠0 := by intro e; rw [e,zero,zero] at back; exact nx back.symm
    have n2 : kaprekar (kaprekar x)≠0 := by intro e; rw [e,zero] at back; exact nx back.symm
    simp only [numDigits,if_neg nx] at w0
    simp only [numDigits,if_neg n1] at w1
    simp only [numDigits,if_neg n2] at w2
    have dn := live.2.1
    rw [←he,KaprekarHistogram.step_hist] at dn
    apply excludes3_sound pass (x:=x) (u:=u) (v:=v) _ back dn (w1.trans w0.symm)
      (w2.trans w1.symm) (by rw [back,w0,w2])
    intro d
    change KaprekarHistogram.hist x d = _
    rw [he,uniform_value]
    rfl
  simpa [P,ev] using covered_sound (P:=P) (check:=fun a z => excludes3 (uniform g a z)) leaf tree _ _ ok t k

end SmallPlane
end

section
open OMA.S_oeis_a164735 BalancedFamily KaprekarHistogram CutCycle BlockWord BalancedCount
open private KaprekarHistogram.hist KaprekarHistogram.step KaprekarHistogram.HistPoint
  KaprekarHistogram.point_backward KaprekarHistogram.preceding KaprekarCycles.matching
  KaprekarHistogram.Legal KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.gap KaprekarHistogram.base KaprekarHistogram.base_symmetric
  KaprekarHistogram.outWord KaprekarHistogram.correction KaprekarHistogram.atDigit
  from OMAReductions.R_oeis_a164735_R1

namespace SmallOrbit

set_option maxHeartbeats 1200000 in
private theorem kept (x : ℕ) (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (zero : 0 < KaprekarHistogram.hist x 0) (nine : 0 < KaprekarHistogram.hist x 9)
    (same : KaprekarHistogram.hist (kaprekar x) 0 = KaprekarHistogram.hist x 0) :
    KaprekarCycles.matching (KaprekarHistogram.hist (kaprekar x)) ∧
    KaprekarHistogram.hist (kaprekar x) 0 ≤ KaprekarHistogram.hist (kaprekar x) 9 := by
  obtain ⟨ps,k,c,legal,hn,_,hin,hout⟩ := digit_word_of_width x nz width
  let w := KaprekarHistogram.ascWord ps k c
  have perm : w.Perm (Nat.digits 10 x) := by dsimp [w]; rw [← hin]; exact List.perm_insertionSort ..
  have sort : w.Pairwise (· ≤ ·) := by dsimp [w]; rw [← hin]; exact List.pairwise_insertionSort ..
  have src : w.count 0 = KaprekarHistogram.hist x 0 := perm.count_eq 0
  have dst (i : Fin 10) : (KaprekarHistogram.outWord ps k).count i.val =
      KaprekarHistogram.hist (kaprekar x) i := by rw [← hout]; rfl
  have d0 : (KaprekarHistogram.outWord ps k).count 0 = KaprekarHistogram.hist (kaprekar x) 0 := dst 0
  have d9 : (KaprekarHistogram.outWord ps k).count 9 = KaprekarHistogram.hist (kaprekar x) 9 := dst 9
  have sn : w.count 9 = KaprekarHistogram.hist x 9 := perm.count_eq 9
  have high := PairedCentre.outer_pair ps k c hn legal sort
    (List.count_pos_iff.mp (by omega : 0<w.count 0)) (List.count_pos_iff.mp (by omega : 0<w.count 9))
  have eq := word_histogram ps k 0 hn
  rw [high] at eq
  simp only [if_neg (by decide : (0:ℕ)≠9),add_zero] at eq
  have last1 := EndGap.last_one ps k c hn legal high (src.trans (same.symm.trans d0.symm))
  have cz (i : ℕ) : KaprekarHistogram.correction 9 1 i=0 := by
    unfold KaprekarHistogram.correction
    norm_num1
    ring
  have inside (i : ℕ) (lower : 1 ≤ i) (upper : i≤4) :
      (KaprekarHistogram.outWord ps k).count i = (KaprekarHistogram.outWord ps k).count (9-i) := by
    have v := interior_differences ps k hn legal i lower upper
    rw [high,last1,cz,cz] at v
    omega
  have matchAt (i j : Fin 10) (lo' : 1 ≤ i.val) (hi' : i.val≤4) (other : j.val=9-i.val) :
      KaprekarHistogram.hist (kaprekar x) i = KaprekarHistogram.hist (kaprekar x) j := by
    rw [← dst i,← dst j,other]
    exact inside i.val lo' hi'
  have eq9 := word_histogram ps k 9 hn
  rw [high,last1,cz] at eq9
  rw [last1,cz] at eq
  simp only [if_true,add_zero] at eq9
  have mir := KaprekarHistogram.base_symmetric ps legal 0 (by decide)
  simp only [Nat.sub_zero] at mir
  exact ⟨⟨matchAt 1 8 (by decide) (by decide) rfl,matchAt 2 7 (by decide) (by decide) rfl,
    matchAt 3 6 (by decide) (by decide) rfl,matchAt 4 5 (by decide) (by decide) rfl⟩,by omega⟩

private abbrev widthEq (x : ℕ) := (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length

set_option maxHeartbeats 1200000 in
private theorem around (x z : ℕ) (back : kaprekar (kaprekar (kaprekar x))=x)
    (w0 : widthEq x) (w1 : widthEq (kaprekar x)) (w2 : widthEq (kaprekar (kaprekar x)))
    (nx : x≠0) (n1 : kaprekar x≠0) (n2 : kaprekar (kaprekar x)≠0)
    (pos : 0 < KaprekarHistogram.hist x 0)
    (hz : KaprekarHistogram.hist x 9 = KaprekarHistogram.hist x 0+z)
    (z1 : KaprekarHistogram.hist (kaprekar x) 0 = KaprekarHistogram.hist x 0)
    (z2 : KaprekarHistogram.hist (kaprekar (kaprekar x)) 0 = KaprekarHistogram.hist x 0) :
    DirectCycle.Data (KaprekarHistogram.hist x) (KaprekarHistogram.hist (kaprekar x))
      (KaprekarHistogram.hist (kaprekar (kaprekar x))) z := by
  have n3 : kaprekar (kaprekar (kaprekar x)) ≠ 0 := fun e => nx (back.symm.trans e)
  obtain ⟨b1,pos1⟩ := kept x n1 w0 pos (by omega) z1
  obtain ⟨b2,pos2⟩ := kept _ n2 w1 (by omega) (by omega) (z2.trans z1.symm)
  obtain ⟨b3,pos3⟩ := kept _ n3 w2 (by omega) (by omega) (by rw [back,z2])
  have b0 := b3
  have pos0 := pos3
  rw [back] at b0 pos0
  have s1 := SurplusStep.nonincreasing x n1 w0 b0 b1 pos0
  have s2 := SurplusStep.nonincreasing _ n2 w1 b1 b2 pos1
  have s3 := SurplusStep.nonincreasing _ n3 w2 b2 b3 pos2
  rw [back] at s3
  have eq1 : KaprekarHistogram.hist (kaprekar x) 9 = KaprekarHistogram.hist x 9 := by omega
  have eq2 : KaprekarHistogram.hist (kaprekar (kaprekar x)) 9 = KaprekarHistogram.hist x 9 := by omega
  refine ⟨z1,z2,eq1,eq2,b0,b1,b2,?_,?_,?_⟩
  · exact PairedCentre.strict_four x z n1 w0 b0 (by omega) hz z1 eq1
  · exact PairedCentre.strict_four (kaprekar x) z n2 w1 b1 (by omega)
      (by rw [eq1,z1,hz]) (z2.trans z1.symm) (eq2.trans eq1.symm)
  · exact PairedCentre.strict_four _ z n3 w2 b2 (by omega) (by rw [eq2,z2,hz])
      (by rw [back,z2]) (by rw [back,eq2])

set_option maxHeartbeats 1200000 in
theorem stable_parameters {n : ℕ} {h : Histogram} (live : KaprekarHistogram.HistPoint n h)
    (balanced : KaprekarCycles.matching h) (pos : 0 < h 0)
    (one : KaprekarHistogram.step h 0 = h 0)
    (two : KaprekarHistogram.step (KaprekarHistogram.step h) 0 = h 0) :
    ∃ p : BalancedCount.Full, BalancedCount.encode p = h := by
  let z := h 9-h 0
  have outer := BalancedGate.surplus_nonnegative live balanced
  have hz : h 9=h 0+z := by dsimp [z]; omega
  have data : DirectCycle.Data h (KaprekarHistogram.step h) (KaprekarHistogram.step (KaprekarHistogram.step h)) z := by
    obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward live
    generalize hx : KaprekarHistogram.preceding h = x at hp he
    obtain ⟨back,ne,w0,w1,w2⟩ := hp
    change kaprekar (kaprekar (kaprekar x))=x at back
    change kaprekar x≠x at ne
    change numDigits x=n at w0
    change numDigits (kaprekar x)=n at w1
    change numDigits (kaprekar (kaprekar x))=n at w2
    have zero : kaprekar 0=0 := by decide
    have nx : x≠0 := by intro e; rw [e,zero] at ne; exact ne rfl
    have n1 : kaprekar x≠0 := by intro e; rw [e,zero,zero] at back; exact nx back.symm
    have n2 : kaprekar (kaprekar x)≠0 := by intro e; rw [e,zero] at back; exact nx back.symm
    simp only [numDigits,if_neg nx] at w0
    simp only [numDigits,if_neg n1] at w1
    simp only [numDigits,if_neg n2] at w2
    rw [← he] at pos hz one two ⊢
    simp only [KaprekarHistogram.step_hist] at one two ⊢
    refine around x z back (w1.trans w0.symm) (w2.trans w1.symm) ?_ nx n1 n2 pos hz one two
    change (Nat.digits 10 (kaprekar (kaprekar (kaprekar x)))).length = _
    rw [back,w0,w2]

  obtain ⟨t1,t2,n1,n2,hb,b1,b2,ep,eq,er⟩ := data
  have c0 := Classified.edge hb (by omega) hz ep
  have c1 := Classified.edge b1 (by omega) (by rw [n1,t1,hz]) eq
  have c2 := Classified.edge b2 (by omega) (by rw [n2,t2,hz]) er
  rw [live.1] at c2
  obtain ⟨b,c,d⟩ := CutCycle.chamber (p:=readPhase h) ep eq er c0 c1 c2
  change z < h 1 at b
  change z < h 2 at c
  change z ≤ h 3 at d
  obtain ⟨mb,mc,md,me⟩ := hb
  refine ⟨(z,h 0-1,h 3-z,h 1-z-1,h 2-z-1,h 4-z-1,()),?_⟩
  funext j
  fin_cases j <;> simp [encode,row] <;> omega

end SmallOrbit
end

section
open BalancedFamily BalancedCount
open private KaprekarHistogram.HistPoint KaprekarHistogram.step KaprekarHistogram.hist
  KaprekarHistogram.out KaprekarHistogram.preceding KaprekarHistogram.point_backward KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1
open OMA.S_oeis_a164735
namespace SmallOrbit
abbrev next := KaprekarHistogram.step
abbrev live := KaprekarHistogram.HistPoint
abbrev balanced := KaprekarCycles.matching

theorem rotate_live {n : ℕ} {h : Histogram} (v : live n h) : live n (next h) := by
  obtain ⟨back,ne,w0,w1,w2⟩ := v
  change next (next (next h)) = h at back
  change next h ≠ h at ne
  change numDigits (KaprekarHistogram.out (next (next h)))=n at w0
  change numDigits (KaprekarHistogram.out h)=n at w1
  change numDigits (KaprekarHistogram.out (next h))=n at w2
  change next (next (next (next h)))=next h ∧ next (next h)≠next h ∧
    numDigits (KaprekarHistogram.out (next (next (next h))))=n ∧
    numDigits (KaprekarHistogram.out (next h))=n ∧ numDigits (KaprekarHistogram.out (next (next h)))=n
  refine ⟨congrArg next back,?_,by rwa [back],w2,w0⟩
  intro eq
  exact ne (eq.symm.trans ((congrArg next eq).symm.trans back))

theorem first_edge {n : ℕ} {h : Histogram} (v : live n h) :
    ((2 ≤ next h 0) → next h 0 ≤ h 0) ∧
    (0<h 0 → 0<h 9 → next h 0=h 0 → balanced (next h)) := by
  obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward v
  generalize hn : KaprekarHistogram.preceding h=x at hp he
  obtain ⟨back,ne,w0,w1,_⟩ := hp
  change kaprekar (kaprekar (kaprekar x))=x at back
  change kaprekar x≠x at ne
  change numDigits x=n at w0
  change numDigits (kaprekar x)=n at w1
  have zero : kaprekar 0=0 := by decide
  have nx : x≠0 := by intro e; rw [e,zero] at ne; exact ne rfl
  have n1 : kaprekar x≠0 := by intro e; rw [e,zero,zero] at back; exact nx back.symm
  simp only [numDigits,if_neg nx] at w0
  simp only [numDigits,if_neg n1] at w1
  rw [←he]
  simp only [next,KaprekarHistogram.step_hist]
  exact ⟨fun two => (ColumnStability.zero_step x n1 (w1.trans w0.symm) two).1,
     fun a b same => (SmallOrbit.kept x n1 (w1.trans w0.symm) a b same).1⟩

def NoZero := ∀ n h, live n h → balanced h → h 0 ≠ 0
def NoLoss := ∀ n h, live n h → balanced h → h 0 = 1 → next h 0 ≠ 0

/- A zero-free phase may itself be unbalanced. Such a cycle is covered
by the first edge on which a balanced one-zero phase loses its zero. -/
theorem exact_residual : OMA.R_oeis_a164735_R1.H1 ↔ NoZero ∧ NoLoss := by
  constructor
  · intro main
    have family := BalancedCount.h1_iff_exhaustion.mp main
    constructor
    · intro n h v b
      obtain ⟨⟨z,a,d,b',c,e,⟨⟩⟩,rfl⟩ := family n h v b
      simp [encode,row]
    · intro n h v b one
      obtain ⟨⟨z,a,d,b',c,e,⟨⟩⟩,rfl⟩ := family n h v b
      change KaprekarHistogram.step (row a b' c d e z) 0 ≠ 0
      rw [(BalancedFamily.rotate ..).1]
      simp [row]
  · rintro ⟨zero,loss⟩
    apply RegisteredCount.h1_iff_small.mpr
    intro n h v b few
    have one : h 0=1 := by have e := zero n h v b; omega
    have bound := BalancedGate.surplus_nonnegative v b
    have edge := first_edge v
    have p : next h 0=1 := by
      have eq := loss n h v b one
      by_contra! q
      have t := edge.1 (by omega)
      omega
    have b1 := edge.2 (by omega) (by omega) (by omega)
    have v1 := rotate_live v
    have q : next (next h) 0=1 := by
      have eq := loss n (next h) v1 b1 p
      by_contra! bad
      have t := (first_edge v1).1 (by omega)
      omega
    exact stable_parameters v b (by omega) (p.trans one.symm) (q.trans one.symm)

end SmallOrbit
end

section
open KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.hist KaprekarHistogram.step KaprekarHistogram.HistPoint
  KaprekarHistogram.preceding KaprekarHistogram.point_backward KaprekarCycles.matching
  KaprekarHistogram.Legal KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.gap KaprekarHistogram.base KaprekarHistogram.base_symmetric
  KaprekarHistogram.outWord KaprekarHistogram.correction KaprekarHistogram.atDigit
  from OMAReductions.R_oeis_a164735_R1
namespace SmallEnds
abbrev Hist := Fin 10 → ℕ

/- The actual sorted subtraction that produced a phase. -/
set_option maxHeartbeats 1800000 in
structure Source (h : Hist) where
  ps : List (ℕ × ℕ)
  k : ℕ
  c : ℕ
  hn : ps ≠ []
  legal : KaprekarHistogram.Legal ps
  sorted : (KaprekarHistogram.ascWord ps k c).Pairwise (· ≤ ·)
  counts : ∀ d : Fin 10, (KaprekarHistogram.outWord ps k).count d.val = h d
  inputs : ∀ d : Fin 10, (KaprekarHistogram.ascWord ps k c).count d.val =
    KaprekarHistogram.step (KaprekarHistogram.step h) d

set_option maxHeartbeats 1800000 in
def hi {h : Hist} (s : Source h) := KaprekarHistogram.gap (s.ps.head s.hn)
set_option maxHeartbeats 1800000 in
def lo {h : Hist} (s : Source h) := KaprekarHistogram.gap (s.ps.getLast s.hn)

set_option maxHeartbeats 1800000 in
theorem source {n : ℕ} {h : Hist} (v : KaprekarHistogram.HistPoint n h) : Nonempty (Source h) := by
  obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward v
  generalize hn : KaprekarHistogram.preceding h=x at hp he
  obtain ⟨back,ne,w0,_,w2⟩ := hp
  change kaprekar (kaprekar (kaprekar x))=x at back
  change kaprekar x≠x at ne
  change numDigits x=n at w0
  change numDigits (kaprekar (kaprekar x))=n at w2
  have zero : kaprekar 0=0 := by decide
  have nx : x≠0 := by intro e; rw [e,zero] at ne; exact ne rfl
  have n2 : kaprekar (kaprekar x)≠0 := by intro e; rw [e,zero] at back; exact nx back.symm
  have n3 : kaprekar (kaprekar (kaprekar x))≠0 := fun e => nx (back.symm.trans e)
  simp only [numDigits,if_neg nx] at w0
  simp only [numDigits,if_neg n2] at w2
  obtain ⟨ps,k,c,l,hn,_,ws,wo⟩ := digit_word_of_width (kaprekar (kaprekar x)) n3 (by rw [back,w0,w2])
  have sorted := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 (kaprekar (kaprekar x)))
  rw [ws] at sorted
  refine ⟨⟨ps,k,c,hn,l,sorted,?_,?_⟩⟩
  · intro d
    rw [←wo,back,←he]
    rfl
  · intro d
    rw [←ws,←he,KaprekarHistogram.step_hist,KaprekarHistogram.step_hist]
    exact (List.perm_insertionSort (· ≤ ·) (Nat.digits 10 (kaprekar (kaprekar x)))).count_eq _

set_option maxHeartbeats 1800000 in
theorem gap_bounds {h : Hist} (s : Source h) (p : ℕ × ℕ) (mem : p∈s.ps) :
    lo s ≤ KaprekarHistogram.gap p ∧ KaprekarHistogram.gap p ≤ hi s := by
  have lows := (List.pairwise_append.mp s.sorted).1
  have highs := (List.pairwise_append.mp (List.pairwise_append.mp s.sorted).2.1).2.1
  have lp : p.1 ∈ KaprekarHistogram.Lo s.ps := List.mem_map.mpr ⟨p,mem,rfl⟩
  have hp : p.2 ∈ KaprekarHistogram.Hi s.ps.reverse := List.mem_map.mpr ⟨p,by simpa using mem,rfl⟩
  have a := lows.rel_head lp
  have b := lows.rel_getLast lp
  have c := highs.rel_head hp
  have d := highs.rel_getLast hp
  simp only [KaprekarHistogram.Lo,KaprekarHistogram.Hi,List.head_map,List.head_reverse,
    List.getLast_map,List.getLast_reverse] at a b c d
  unfold lo hi KaprekarHistogram.gap
  omega

set_option maxHeartbeats 1800000 in
theorem limits {h : Hist} (s : Source h) : 1 ≤ lo s ∧ lo s ≤ hi s ∧ hi s ≤ 9 := by
  have a := s.legal _ (List.getLast_mem s.hn)
  have b := s.legal _ (List.head_mem s.hn)
  have m := (gap_bounds s _ (List.head_mem s.hn)).1
  unfold lo hi KaprekarHistogram.gap at *
  omega

set_option maxHeartbeats 1800000 in
theorem cases_of_balanced {h : Hist} (s : Source h) (b : KaprekarCycles.matching h) :
    hi s=lo s ∨ hi s+lo s=10 := by
  obtain ⟨l,ord,u⟩ := limits s
  let H : Fin 10 := ⟨hi s,by omega⟩
  let L : Fin 10 := ⟨lo s,by omega⟩
  obtain ⟨b1,b2,b3,b4⟩ := b
  have eq (i : Fin 4) : (KaprekarHistogram.outWord s.ps s.k).count (9-(i.val+1)) =
      (KaprekarHistogram.outWord s.ps s.k).count (i.val+1) := by
    fin_cases i
    · exact (s.counts 8).trans (b1.symm.trans (s.counts 1).symm)
    · exact (s.counts 7).trans (b2.symm.trans (s.counts 2).symm)
    · exact (s.counts 6).trans (b3.symm.trans (s.counts 3).symm)
    · exact (s.counts 5).trans (b4.symm.trans (s.counts 4).symm)
  have t := BalancedGate.endpoint_table H L l ord (fun i => by
    have f := interior_differences s.ps s.k s.hn s.legal (i.val+1) (by omega) (by omega)
    rw [eq i] at f
    change KaprekarHistogram.correction (hi s) (lo s) _ = KaprekarHistogram.correction (hi s) (lo s) _
    change _ = KaprekarHistogram.correction (hi s) (lo s) _ - KaprekarHistogram.correction (hi s) (lo s) _ at f
    omega)
  exact t.1.imp (congrArg Fin.val) id

set_option maxHeartbeats 1800000 in
theorem single_row {h : Hist} (s : Source h) (equal : hi s=lo s) :
    h = SmallPlane.Single (hi s) (s.ps.length-1) s.k := by
  let g := hi s
  have same (p : ℕ × ℕ) (hp : p∈s.ps) : KaprekarHistogram.gap p=g := by
    obtain ⟨a,b⟩ := gap_bounds s p hp
    dsimp [g]; omega
  have maps : s.ps.map KaprekarHistogram.gap = List.replicate s.ps.length g := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp,?_⟩
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact same p hp
  have comps : s.ps.map (fun p => 9-KaprekarHistogram.gap p) = List.replicate s.ps.length (9-g) := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp,?_⟩
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    rw [same p hp]
  have pos := List.length_pos_iff.mpr s.hn
  funext d
  have f := word_histogram s.ps s.k d.val s.hn
  rw [s.counts d] at f
  change (h d : ℤ) = KaprekarHistogram.base s.ps d.val + _ + KaprekarHistogram.correction (hi s) (lo s) d.val at f
  rw [←equal] at f
  dsimp only [KaprekarHistogram.base,KaprekarHistogram.correction,KaprekarHistogram.atDigit] at f
  rw [maps,comps] at f
  change h d = SmallPlane.Single g (s.ps.length-1) s.k d
  change (h d : ℤ) = _ + _ + _ + ((if 10-g=d.val then 1 else 0) - (if 9-g=d.val then 1 else 0) +
    (if g-1=d.val then 1 else 0) - (if g=d.val then 1 else 0)) at f
  simp only [List.count_replicate,beq_iff_eq] at f
  unfold SmallPlane.Single SmallWords.hit
  by_cases e : d.val=9 <;> simp [e,Ne.symm] at f ⊢ <;> split_ifs at * <;> omega

end SmallEnds
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1

namespace SmallPlane.PackedArea
private def kind : ℕ → SplitKind | 1 => .s | 2 => .t | 3 => .diagonal | _ => .s
private def readTiles : ℕ → ℕ → List Cover → List Cover
  | 0,_,stack => stack
  | n+1,bits,stack =>
    let k:=bits%4
    if k=0 then readTiles n (bits/4) (.leaf::stack) else
    match stack with
    | r::l::tail => readTiles n (bits/4) (.fork (kind k) l r::tail)
    | _ => []
private def decode (n data : ℕ) : Cover := (readTiles n data []).headD .leaf
abbrev Tile (test : A → A → Bool) (a z : A) := {t : Cover // covered test t a z=true}
def piece {test : A → A → Bool} {a z : A} (n data : ℕ)
    (pass : covered test (decode n data) a z=true := by decide +kernel) : Tile test a z :=
  ⟨decode n data,pass⟩
def join {test : A → A → Bool} {a z : A} (k : SplitKind)
    (l : Tile test (left k a) (left k z)) (r : Tile test (right k a) (right k z)) : Tile test a z :=
  ⟨.fork k l.val r.val,Bool.and_eq_true_iff.mpr ⟨l.property,r.property⟩⟩
end SmallPlane.PackedArea

namespace SmallPlane.G1
private abbrev test := fun a z => excludes3 (uniform 1 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .s (piece 13 0x2aa8000) (join .t (piece 3 0x10) (join .diagonal (join .t (piece 7 0x1500) (join .diagonal (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2b3332a000))) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)))) (piece 1 0x0)) (piece 1 0x0)))) (piece 9 0x2f200)) (piece 3 0x20))) (piece 17 0x3df200810))) (join .diagonal (join .t (piece 7 0x1500) (join .s (piece 9 0x2a800) (join .t (piece 3 0x10) (join .diagonal (piece 17 0x2b2b28000) (piece 3 0x10))))) (piece 17 0x2ad0c1010)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 1 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G1
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G2
private abbrev test := fun a z => excludes3 (uniform 2 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .t (piece 9 0x15400) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))) (join .t (piece 7 0x1500) (join .diagonal (join .t (piece 13 0x1554000) (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 3 0x10) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 5 0x140) (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (piece 19 0x3332aa8000) (piece 1 0x0))))))) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)))))))) (piece 7 0x1500)) (piece 7 0x1280))))) (join .t (piece 3 0x10) (join .s (piece 3 0x20) (piece 17 0x3ca802140)))) (piece 3 0x20))))) (join .s (piece 1 0x0) (join .s (piece 1 0x0) (join .s (piece 1 0x0) (join .diagonal (piece 1 0x0) (join .diagonal (piece 3 0x20) (piece 19 0x17d0a02100)))))))) (join .s (piece 5 0x280) (join .diagonal (join .t (piece 5 0x140) (join .s (piece 15 0x2aaa0000) (join .t (piece 5 0x140) (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2caaca0000))) (piece 5 0x140))))) (piece 15 0x26c80810)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 2 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G2
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G3
private abbrev test := fun a z => excludes3 (uniform 3 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .t (piece 9 0x15400) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))))) (join .t (piece 7 0x1500) (join .diagonal (join .t (piece 9 0x15400) (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 3 0x10) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 5 0x140) (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (piece 19 0x332aaa0000) (piece 1 0x0)) (piece 1 0x0))))))) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0))))))))) (piece 9 0x15400)) (piece 13 0x1482a00))))) (piece 5 0x120)) (piece 5 0x280))))) (piece 9 0x15400))) (join .s (piece 5 0x280) (piece 15 0x1a802a00))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 3 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G3
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G4
private abbrev test := fun a z => excludes3 (uniform 4 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .t (piece 5 0x140) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))))) (join .t (piece 5 0x140) (join .diagonal (join .t (piece 7 0x1500) (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 3 0x10) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (piece 19 0x332aaa0000) (piece 1 0x0)) (piece 1 0x0))))))) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0))))))))) (piece 9 0x15400)) (piece 13 0x1482a00))))) (piece 7 0x1820)) (piece 11 0x1a0280))))) (piece 13 0x17d0800))) (join .s (piece 9 0x2a800) (join .s (piece 9 0x2a800) (join .diagonal (join .t (piece 7 0x1500) (piece 15 0x2a804140)) (join .t (piece 1 0x0) (piece 19 0x3a02a04140)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 4 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G4
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G5
private abbrev test := fun a z => excludes3 (uniform 5 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .t (piece 5 0x140) (join .diagonal (join .t (piece 1 0x0) (join .diagonal (join .t (piece 5 0x140) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))) (join .t (piece 3 0x10) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (piece 19 0x332aaa0000) (piece 1 0x0)) (piece 1 0x0))))))))) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)))))))) (piece 1 0x0)) (piece 3 0x20)))) (piece 5 0x120)) (piece 11 0x1a0280))))) (join .s (piece 5 0x280) (join .t (piece 5 0x140) (join .diagonal (piece 11 0x250140) (piece 11 0x32a010)))))) (piece 15 0x1bc82020)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 5 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G5
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G6
private abbrev test := fun a z => excludes3 (uniform 6 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000)))))) (join .t (piece 5 0x140) (join .diagonal (join .t (piece 11 0x155000) (join .t (piece 13 0x1554000) (join .t (piece 17 0x155540000) (join .diagonal (join .t (piece 3 0x10) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))))))))))))))) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .t (piece 9 0x15400) (join .t (piece 9 0x15400) (join .t (piece 7 0x1500) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 7 0x1500) (join .t (piece 7 0x1500) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (piece 19 0x3332aa8000) (piece 1 0x0)))))))))))))))))) (piece 11 0x284140)) (piece 15 0x28501500)) (join .t (piece 15 0x15550000) (join .t (piece 11 0x155000) (piece 13 0x2841500)))) (piece 17 0x2aaa80000))))))) (piece 13 0x1554000)) (join .t (piece 7 0x1500) (piece 17 0x14a02a800)))))))))) (join .t (piece 15 0x15550000) (join .t (piece 11 0x155000) (piece 13 0x2841500)))) (piece 17 0x2aaa80000))))) (join .s (piece 3 0x20) (piece 19 0x1555400020)))))) (join .t (piece 5 0x140) (piece 15 0x2a608100)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 6 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G6
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G7
private abbrev test := fun a z => excludes3 (uniform 7 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000)))))) (join .t (piece 7 0x1500) (join .diagonal (join .t (join .s (piece 1 0x0) (join .s (piece 1 0x0) (piece 19 0x1555500000))) (join .t (piece 17 0x155540000) (join .t (piece 15 0x15550000) (join .diagonal (join .t (piece 3 0x10) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))))))))))))))) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .t (piece 11 0x155000) (join .t (piece 9 0x15400) (join .t (piece 7 0x1500) (join .t (piece 7 0x1500) (join .t (piece 5 0x140) (join .t (piece 7 0x1500) (join .t (piece 7 0x1500) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (piece 19 0x3332aa8000) (piece 1 0x0)))))))))))))))))) (piece 11 0x284140)) (piece 15 0x28501500)) (join .t (piece 15 0x15550000) (join .t (piece 11 0x155000) (piece 13 0x2841500)))) (piece 17 0x2aaa80000))))))) (piece 13 0x1554000)) (join .t (piece 7 0x1500) (piece 17 0x14a02a800)))))))))) (join .t (piece 9 0x15400) (join .t (piece 5 0x140) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (piece 13 0x2841500) (piece 11 0x32a800))))))) (piece 11 0x2aa000))))) (join .s (piece 1 0x0) (join .s (piece 1 0x0) (join .s (piece 1 0x0) (piece 19 0x15ff402000)))))))) (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 3 0x10) (join .diagonal (join .t (piece 5 0x140) (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .t (piece 5 0x140) (piece 19 0x2aaca00010)) (piece 5 0x280))))) (piece 5 0x140))) (join .diagonal (piece 11 0x148280) (piece 11 0x1a0280)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 7 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G7
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G8
private abbrev test := fun a z => excludes3 (uniform 8 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000)))))) (join .t (piece 7 0x1500) (join .diagonal (join .t (join .s (piece 1 0x0) (join .s (piece 1 0x0) (join .s (piece 1 0x0) (join .s (piece 1 0x0) (piece 19 0x1555500000))))) (join .t (piece 17 0x155540000) (join .t (piece 15 0x15550000) (join .diagonal (join .t (piece 3 0x10) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))))))))))))) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .t (piece 11 0x155000) (join .t (piece 9 0x15400) (join .t (piece 7 0x1500) (join .t (piece 7 0x1500) (join .t (piece 5 0x140) (join .t (piece 7 0x1500) (join .t (piece 7 0x1500) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 7 0x1500) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x33332aa000))))))))))))))))) (piece 11 0x284140)) (join .t (piece 9 0x15400) (piece 11 0x284140))) (join .t (piece 17 0x155540000) (join .t (piece 13 0x1554000) (piece 17 0x285015400)))) (piece 19 0x2aaaa00000)))))) (piece 13 0x1554000)) (join .t (piece 7 0x1500) (piece 17 0x14a02a800)))))))))) (join .t (piece 15 0x15550000) (join .t (piece 11 0x155000) (join .t (piece 7 0x1500) (piece 19 0x2bca021010))))) (piece 17 0x2aaa80000))))) (join .s (piece 3 0x20) (join .s (piece 3 0x20) (join .s (piece 3 0x20) (join .s (piece 1 0x0) (join .diagonal (join .t (piece 11 0x155000) (piece 11 0x155000)) (join .diagonal (piece 19 0x2928050140) (join .s (piece 5 0x280) (piece 19 0x157c800820)))))))))))) (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 3 0x10) (join .diagonal (join .t (piece 7 0x1500) (join .t (piece 7 0x1500) (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 3 0x10) (join .t (piece 5 0x140) (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2b42a80040))) (piece 5 0x140)))))) (piece 7 0x1500)))) (join .s (piece 7 0x2a00) (piece 17 0x2ad0c8100)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 8 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G8
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G9
private abbrev test := fun a z => excludes3 (uniform 9 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000)))) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (piece 19 0x2aaaa00000)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 9 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G9
end

section
open private KaprekarHistogram.HistPoint KaprekarCycles.matching KaprekarHistogram.gap
  KaprekarHistogram.base KaprekarHistogram.correction KaprekarHistogram.atDigit
  from OMAReductions.R_oeis_a164735_R1
namespace SmallEnds
theorem single_impossible (g n t k : ℕ) (l : 1≤g) (u : g≤9) :
    ¬KaprekarHistogram.HistPoint n (SmallPlane.Single g t k) := by
  interval_cases g
  · exact SmallPlane.G1.excluded n t k
  · exact SmallPlane.G2.excluded n t k
  · exact SmallPlane.G3.excluded n t k
  · exact SmallPlane.G4.excluded n t k
  · exact SmallPlane.G5.excluded n t k
  · exact SmallPlane.G6.excluded n t k
  · exact SmallPlane.G7.excluded n t k
  · exact SmallPlane.G8.excluded n t k
  · exact SmallPlane.G9.excluded n t k

theorem complementary {n : ℕ} {h : Hist} (v : KaprekarHistogram.HistPoint n h)
    (s : Source h) (b : KaprekarCycles.matching h) : lo s < hi s ∧ hi s+lo s=10 := by
  obtain ⟨a,ab,c⟩ := limits s
  have ne : hi s ≠ lo s := by
    intro equal
    exact single_impossible (hi s) n (s.ps.length-1) s.k (by omega) c ((single_row s equal) ▸ v)
  exact ⟨by omega,(cases_of_balanced s b).resolve_left ne⟩

end SmallEnds
end

section
open KaprekarHistogram BlockWord BalancedFamily CutCycle
open private KaprekarHistogram.HistPoint KaprekarCycles.matching KaprekarHistogram.gap
  KaprekarHistogram.base KaprekarHistogram.correction KaprekarHistogram.atDigit
  KaprekarHistogram.outWord KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.step from OMAReductions.R_oeis_a164735_R1
namespace SmallEnds

set_option maxHeartbeats 900000 in
private theorem bulk {h : Hist} (s : Source h) (total : hi s+lo s=10) (d : Fin 10) (hd : d.val<9) :
    h d = (s.ps.map KaprekarHistogram.gap).count d.val +
      (s.ps.map (fun p => 9-KaprekarHistogram.gap p)).count d.val := by
  have f := word_histogram s.ps s.k d.val s.hn
  rw [s.counts d] at f
  change (h d : ℤ) = KaprekarHistogram.base s.ps d.val + _ + KaprekarHistogram.correction (hi s) (lo s) d.val at f
  have x : 10-hi s=lo s := by omega
  have y : 9-hi s=lo s-1 := by omega
  simp only [KaprekarHistogram.correction,x,y,KaprekarHistogram.base,if_neg (show d.val≠9 by omega)] at f
  omega

set_option maxHeartbeats 900000 in
theorem absent {h : Hist} (s : Source h) (total : hi s+lo s=10) (d : Fin 10)
    (hd : d.val<9) (low : d.val<lo s) (high : hi s < 9-d.val) : h d=0 := by
  have a : d.val ∉ s.ps.map KaprekarHistogram.gap := by
    intro e
    obtain ⟨p,hp,v⟩ := List.mem_map.mp e
    have := (gap_bounds s p hp).1
    omega
  have b : d.val ∉ s.ps.map (fun p => 9-KaprekarHistogram.gap p) := by
    intro e
    obtain ⟨p,hp,v⟩ := List.mem_map.mp e
    have := (gap_bounds s p hp).2
    omega
  rw [bulk s total d hd,List.count_eq_zero_of_not_mem a,List.count_eq_zero_of_not_mem b]

set_option maxHeartbeats 900000 in
theorem endpoint_present {h : Hist} (s : Source h) (total : hi s+lo s=10) (d : Fin 10)
    (hd : d.val<9) (value : 9-hi s=d.val ∨ lo s=d.val) : 0<h d := by
  rw [bulk s total d hd]
  rcases value with e|e
  · have hm : d.val ∈ s.ps.map (fun p => 9-KaprekarHistogram.gap p) :=
      List.mem_map.mpr ⟨_,List.head_mem s.hn,e⟩
    have := List.count_pos_iff.mpr hm
    omega
  · have hm : d.val ∈ s.ps.map KaprekarHistogram.gap :=
      List.mem_map.mpr ⟨_,List.getLast_mem s.hn,e⟩
    have := List.count_pos_iff.mpr hm
    omega

set_option maxHeartbeats 900000 in
theorem zero_extrema {n : ℕ} {h : Hist} (live : KaprekarHistogram.HistPoint n h)
    (s : Source h) (bal : KaprekarCycles.matching h) (zero : h 0=0) :
    (hi s=6 ∧ lo s=4) ∨ (hi s=7 ∧ lo s=3) ∨ (hi s=8 ∧ lo s=2) := by
  have ⟨ord,total⟩ := complementary live s bal
  have ⟨l,_,u⟩ := limits s
  have ne : hi s≠9 := by
    intro e
    have := endpoint_present s total 0 (by decide) (Or.inl (by change 9-hi s=0; omega))
    omega
  omega

set_option maxHeartbeats 900000 in
theorem one_extrema {n : ℕ} {h : Hist} (live : KaprekarHistogram.HistPoint n h)
    (s : Source h) (bal : KaprekarCycles.matching h) (one : h 0=1) : hi s=9 ∧ lo s=1 := by
  have ⟨ord,total⟩ := complementary live s bal
  have ⟨l,_,u⟩ := limits s
  by_contra! contra
  have under : hi s<9 := by omega
  have z := absent s total 0 (by decide) l (by change hi s<9; omega)
  omega

set_option maxHeartbeats 900000 in
theorem loss_boundary {n : ℕ} {h : Hist} (live : KaprekarHistogram.HistPoint n h)
    (bal : KaprekarCycles.matching h) (one : h 0=1) (loss : KaprekarHistogram.step h 0=0) :
    h 4 ≤ h 9 - 1 := by
  let z := h 9-1
  have large := BalancedGate.surplus_nonnegative live bal
  have hz : h 9=1+z := by dsimp [z]; omega
  by_contra! greater
  have he : z<(readPhase h).e := greater
  have form : histogram (0+1) z (readPhase h)=h := by
    obtain ⟨b,c,d,e⟩ := bal
    funext j
    fin_cases j <;> simp [histogram,readPhase] <;> omega
  obtain ⟨i,hr⟩ := BoundaryData.cover z (readPhase h)
  have ⟨hb,ho⟩ := BoundaryTransfer.layout i 0 z (readPhase h)
  rw [←form,←BoundaryTransfer.input i 0 z (readPhase h) he hr,step_eq _ _ hb ho] at loss
  simp [dst] at loss

end SmallEnds
end

section
open KaprekarHistogram
open private KaprekarHistogram.step KaprekarHistogram.gap KaprekarHistogram.ascWord
  KaprekarHistogram.Lo KaprekarHistogram.Hi from OMAReductions.R_oeis_a164735_R1
namespace SmallEnds

def Spans (g : ℕ) (h : Hist) := ∃ i j : Fin 10, i.val+g=j.val ∧ 0<h i ∧ 0<h j ∧
  ∀ d : Fin 10, 0<h d → i.val≤d.val ∧ d.val≤j.val

theorem source_span {h : Hist} (s : Source h) :
    Spans (hi s) (KaprekarHistogram.step (KaprekarHistogram.step h)) := by
  obtain ⟨ps,k,c,hn,leg,sort,output,src⟩ := s
  obtain ⟨p,t,rfl⟩ := List.exists_cons_of_ne_nil hn
  let w := KaprekarHistogram.Lo t ++ (List.replicate k c ++ KaprekarHistogram.Hi t.reverse)
  have form : KaprekarHistogram.ascWord (p::t) k c = p.1 :: (w ++ [p.2]) := by
    simp [w,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,
      List.reverse_cons,List.map_append,List.append_assoc]
  rw [form] at sort
  simp only [form] at src
  have b := leg p (by simp)
  let i : Fin 10 := ⟨p.1,by omega⟩
  let j : Fin 10 := ⟨p.2,by omega⟩
  have pi : 0<(p.1::(w++[p.2])).count i.val := List.count_pos_iff.mpr (by simp [i])
  have pj : 0<(p.1::(w++[p.2])).count j.val := List.count_pos_iff.mpr (by simp [j])
  refine ⟨i,j,?_,(src i) ▸ pi,(src j) ▸ pj,?_⟩
  · change p.1 + (p.2-p.1)=p.2
    omega
  · intro d hd
    rw [←src] at hd
    have mem := List.count_pos_iff.mp hd
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sort
    have last := (List.pairwise_append.mp rest).2.2
    change p.1 ≤ d.val ∧ d.val ≤ p.2
    rcases List.mem_cons.mp mem with eq|inside
    · omega
    · have a := head _ inside
      rcases List.mem_append.mp inside with inner|endp
      · exact ⟨a,last _ inner _ (by simp)⟩
      · simp only [List.mem_singleton] at endp
        omega

end SmallEnds
end

section
/-! The three-parameter program and orthant splits adapt Math Agent 1's affine
replay for A164736 to the registered period-three map. -/
namespace SmallCube
open SmallWords OMA.S_oeis_a164735
open private KaprekarHistogram.hist KaprekarHistogram.HistPoint KaprekarHistogram.step
  KaprekarHistogram.point_backward KaprekarHistogram.preceding from OMAReductions.R_oeis_a164735_R1
structure A where
  c : ℕ
  s : ℕ
  t : ℕ
  w : ℕ
  deriving DecidableEq, Repr, Inhabited

def lit (n : ℕ) : A := ⟨n,0,0,0⟩
def plus (a b : A) : A := ⟨a.c+b.c,a.s+b.s,a.t+b.t,a.w+b.w⟩
def minus (a b : A) : A := ⟨a.c-b.c,a.s-b.s,a.t-b.t,a.w-b.w⟩
def ev (u v w : ℕ) (a : A) := a.c + a.s*u + a.t*v + a.w*w
@[simp] theorem ev_lit (u v w n : ℕ) : ev u v w (lit n)=n := by simp [ev,lit]
@[simp] theorem ev_plus (u v w : ℕ) (a b : A) : ev u v w (plus a b)=ev u v w a+ev u v w b := by
  simp only [plus, ev,Nat.add_mul]; omega
theorem ev_pos {a : A} {u v w : ℕ} (h : 0<a.c) : 0<ev u v w a := by simp [ev]; omega

abbrev Row := List A
def pick (h : Row) (d : ℕ) := h[d]?.getD (lit 0)
def represents (x u v w : ℕ) (h : Row) := ∀ d : Fin 10, observed x d = ev u v w (pick h d)
abbrev Group := Pair × A
def amount (bs : List Group) (f : Pair → ℕ) (d : ℕ) : A :=
  bs.foldr (fun b rest => if f b.1=d then plus b.2 rest else rest) (lit 0)
def materialize (bs : List Group) (u v w : ℕ) : List Block := bs.map fun b => (b.1,ev u v w b.2)
theorem ev_amount (u v w : ℕ) (bs : List Group) (f : Pair → ℕ) (d : ℕ) :
    ev u v w (amount bs f d)=total (materialize bs u v w) f d := by
  induction bs with
  | nil => simp [amount,materialize,total]
  | cons b bs ih =>
    by_cases eq : f b.1=d <;>
      simp [amount,materialize,total,eq] at ih ⊢ <;> exact ih

def token (d i : ℕ) := lit (hit i d)
def center (d i : ℕ) (value : A) := if i=d then value else lit 0
@[simp] theorem ev_center (u v w d i : ℕ) (value : A) :
    ev u v w (center d i value) = if i=d then ev u v w value else 0 := by
  by_cases h : i=d <;> simp [center,h]

def order (bs : List Group) (m : ℕ) : List ℕ :=
  bs.map (fun b => b.1.1) ++ [m] ++ bs.reverse.map (fun b => b.1.2)
structure Plan where
  blocks : List Group
  mid : ℕ
  leftOver : A
  out : Row
  deriving Inhabited
def verified (h : Row) (p : Plan) : Bool :=
  match p.blocks.head?, p.blocks.reverse.head? with
  | some a, some b =>
    decide (0<a.2.c ∧ 0<b.2.c ∧ p.mid<10) &&
    (p.blocks.all fun z => decide (z.1.1 < z.1.2 ∧ z.1.2 < 10)) &&
    decide ((order p.blocks p.mid).Pairwise (· ≤ ·)) &&
    (List.finRange 10).all fun d =>
      let n := d.val
      decide (pick h n =
        plus (plus (amount p.blocks Prod.fst n) (amount p.blocks Prod.snd n)) (center n p.mid p.leftOver)) &&
      decide (plus (plus (pick p.out n) (token n (comp a.1))) (token n (gap b.1)) =
        plus (plus (plus (plus (amount p.blocks gap n) (amount p.blocks comp n)) (center n 9 p.leftOver))
          (token n (10-gap a.1))) (token n (gap b.1-1)))
  | _,_ => false

theorem verified_step {x u v w : ℕ} {h : Row} {p : Plan}
    (checked : verified h p=true) (input : represents x u v w h)
    (width : (Nat.digits 10 (kaprekar x)).length=(Nat.digits 10 x).length) :
    represents (kaprekar x) u v w p.out := by
  unfold verified at checked
  split at checked
  next a b ha hb =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
    obtain ⟨⟨⟨⟨hfa,hlb,hm⟩,hg⟩,hs⟩,he⟩ := checked
    let bs := materialize p.blocks u v w
    have hf : bs.head?=some (a.1,ev u v w a.2) := by simp [bs,materialize,List.head?_map,ha]
    have hl : bs.reverse.head?=some (b.1,ev u v w b.2) := by
      simp [bs,materialize,← List.map_reverse,List.head?_map,hb]
    have bounds : ∀ w∈bs, good w.1 := by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
      exact hg z hz
    have hs' : (src bs p.mid (ev u v w p.leftOver)).Pairwise (fun a b => a.1 ≤ b.1) := by
      apply (List.pairwise_map (R:=((· ≤ ·) : ℕ → ℕ → Prop)) (f:=Prod.fst)).mp
      simpa [src,bs,materialize,labels,order,List.map_append,List.map_map,
        ← List.map_reverse,Function.comp_def] using hs
    have eqs (d : Fin 10) := he d (List.mem_finRange d)
    have hin d := congrArg (ev u v w) (eqs d).1
    have hactual := scalar_step hf hl (ev_pos hfa) (ev_pos hlb) hm bounds hs' width (fun d => by
      rw [input d]
      simpa only [ev_plus,ev_amount,ev_center,bs] using hin d)
    intro d
    have hout := congrArg (ev u v w) (eqs d).2
    simp only [ev_plus,ev_amount,ev_center,token,ev_lit] at hout
    have actual := hactual d
    dsimp only [bs] at actual
    omega
  next => contradiction

def coordLE (a b : A) := decide (a.c ≤ b.c ∧ a.s ≤ b.s ∧ a.t ≤ b.t ∧ a.w ≤ b.w)
def finish (bs : List Group) (m : ℕ) (z : A) : Option Plan := do
  let a ← bs.head?
  let b ← bs.reverse.head?
  let out := (List.range 10).map fun d =>
    let bulk := plus (plus (amount bs gap d) (amount bs comp d)) (center d 9 z)
    let add := plus (token d (10-gap a.1)) (token d (gap b.1-1))
    let drop := plus (token d (comp a.1)) (token d (gap b.1))
    minus (plus bulk add) drop
  return ⟨bs,m,z,out⟩

def scan : ℕ → ℕ → ℕ → Row → List Group → Option Plan
  | 0,_,_,_,_ => none
  | fuel+1,i,j,stock,rev =>
    if i≥j then finish rev.reverse i (pick stock i) else
    let l := pick stock i
    let r := pick stock j
    if l=lit 0 then scan fuel (i+1) j stock rev else
    if r=lit 0 then scan fuel i (j-1) stock rev else
    if coordLE l r then
      scan fuel (i+1) j (stock.set j (minus r l)) (((i,j),l)::rev)
    else if coordLE r l then
      scan fuel i (j-1) (stock.set i (minus l r)) (((i,j),r)::rev)
    else none

def advanceRow (h : Row) : Option Row := do
  let p ← scan 12 0 9 h []
  if verified h p then return p.out else none

theorem next_sound {x u v w : ℕ} {h t : Row} (ok : advanceRow h=some t)
    (base : represents x u v w h)
    (width : (Nat.digits 10 (kaprekar x)).length=(Nat.digits 10 x).length) :
    represents (kaprekar x) u v w t := by
  unfold advanceRow at ok
  cases he : scan 12 0 9 h [] with
  | none => simp [he] at ok
  | some p =>
    cases hv : verified h p with
    | false => simp [he,hv] at ok
    | true =>
      have e : p.out=t := by simpa [he,hv] using ok
      rw [← e]
      exact verified_step hv base width

def smaller (a b : A) : Bool := decide (a.c<b.c ∧ a.s≤b.s ∧ a.t≤b.t ∧ a.w≤b.w)
def different (a b : Row) : Bool := (List.finRange 10).any fun d =>
  smaller (pick a d.val) (pick b d.val) || smaller (pick b d.val) (pick a d.val)
theorem smaller_sound {a b : A} {u v w : ℕ} (h : smaller a b=true) : ev u v w a < ev u v w b := by
  obtain ⟨hc,hs,ht,hw⟩ := of_decide_eq_true h
  exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hc
    (Nat.mul_le_mul_right u hs)) (Nat.mul_le_mul_right v ht)) (Nat.mul_le_mul_right w hw)
theorem different_sound {x u v w : ℕ} {h t : Row} (ok : different h t=true)
    (a : represents x u v w h) (b : represents x u v w t) : False := by
  obtain ⟨d,_,v'⟩ := List.any_eq_true.mp ok
  have e := (a d).symm.trans (b d)
  simp only [Bool.or_eq_true] at v'
  rcases v' with g|g
  · exact (smaller_sound g).ne e
  · exact (smaller_sound g).ne e.symm

inductive SplitKind | s | t | w | st | sw | tw
inductive Cover | leaf | fork (how : SplitKind) (left right : Cover)
def left : SplitKind → A → A
  | .s,a => ⟨a.c,0,a.t,a.w⟩
  | .t,a => ⟨a.c,a.s,0,a.w⟩
  | .w,a => ⟨a.c,a.s,a.t,0⟩
  | .st,a => ⟨a.c,a.s+a.t,a.t,a.w⟩
  | .sw,a => ⟨a.c,a.s+a.w,a.t,a.w⟩
  | .tw,a => ⟨a.c,a.s,a.t+a.w,a.w⟩
def right : SplitKind → A → A
  | .s,a => ⟨a.c+a.s,a.s,a.t,a.w⟩
  | .t,a => ⟨a.c+a.t,a.s,a.t,a.w⟩
  | .w,a => ⟨a.c+a.w,a.s,a.t,a.w⟩
  | .st,a => ⟨a.c+a.s,a.s,a.t+a.s,a.w⟩
  | .sw,a => ⟨a.c+a.s,a.s,a.t,a.w+a.s⟩
  | .tw,a => ⟨a.c+a.t,a.s,a.t,a.w+a.t⟩
def covered (check : A → A → A → Bool) : Cover → A → A → A → Bool
  | .leaf,d,e,z => check d e z
  | .fork k l r,d,e,z => covered check l (left k d) (left k e) (left k z) &&
                         covered check r (right k d) (right k e) (right k z)

theorem covered_sound {P : ℕ → ℕ → ℕ → Prop} {check : A → A → A → Bool}
    (base : ∀ d e z, check d e z=true → ∀ u v w, P (ev u v w d) (ev u v w e) (ev u v w z))
    (tree : Cover) (d e z : A) (ok : covered check tree d e z=true) (u v w : ℕ) :
    P (ev u v w d) (ev u v w e) (ev u v w z) := by
  induction tree generalizing d e z u v w with
  | leaf => exact base d e z ok u v w
  | fork k l r il ir =>
    simp only [covered,Bool.and_eq_true] at ok
    obtain ⟨hl,hr⟩ := ok
    cases k with
    | s =>
      cases u with
      | zero => simpa [left,ev] using il _ _ _ hl 0 v w
      | succ u => simpa [right,ev,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ _ hr u v w
    | t =>
      cases v with
      | zero => simpa [left,ev] using il _ _ _ hl u 0 w
      | succ v => simpa [right,ev,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ _ hr u v w
    | w =>
      cases w with
      | zero => simpa [left,ev] using il _ _ _ hl u v 0
      | succ w => simpa [right,ev,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ _ hr u v w
    | st =>
      by_cases h : u≤v
      · obtain ⟨val,rfl⟩ := Nat.exists_eq_add_of_le h
        simpa [left,ev,Nat.add_mul,Nat.mul_add,add_assoc,add_left_comm,add_comm] using il _ _ _ hl u val w
      · obtain ⟨val,he⟩ := Nat.exists_eq_add_of_le (show v+1≤u by omega)
        subst u
        simpa [right,ev,Nat.add_mul,Nat.mul_add,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ _ hr val v w
    | sw =>
      by_cases h : u≤w
      · obtain ⟨val,rfl⟩ := Nat.exists_eq_add_of_le h
        simpa [left,ev,Nat.add_mul,Nat.mul_add,add_assoc,add_left_comm,add_comm] using il _ _ _ hl u v val
      · obtain ⟨val,he⟩ := Nat.exists_eq_add_of_le (show w+1≤u by omega)
        subst u
        simpa [right,ev,Nat.add_mul,Nat.mul_add,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ _ hr val v w
    | tw =>
      by_cases h : v≤w
      · obtain ⟨val,rfl⟩ := Nat.exists_eq_add_of_le h
        simpa [left,ev,Nat.add_mul,Nat.mul_add,add_assoc,add_left_comm,add_comm] using il _ _ _ hl u v val
      · obtain ⟨val,he⟩ := Nat.exists_eq_add_of_le (show w+1≤v by omega)
        subst v
        simpa [right,ev,Nat.add_mul,Nat.mul_add,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ _ hr u val w

/- A necessary condition for some evaluation of a row to have exactly this digit span. -/
def possible (g : ℕ) (h : Row) : Bool :=
  (List.finRange 10).any fun i => (List.finRange 10).any fun j =>
    decide (i.val+g=j.val ∧ pick h i.val≠lit 0 ∧ pick h j.val≠lit 0) &&
      (List.finRange 10).all fun d => decide ((pick h d.val).c=0 ∨ (i.val≤d.val ∧ d.val≤j.val))

theorem possible_sound {x u v w g : ℕ} {h : Row} (input : represents x u v w h)
    (span : SmallEnds.Spans g (observed x)) : possible g h=true := by
  obtain ⟨i,j,edge,lo,hi,sup⟩ := span
  have nz (d : Fin 10) (pos : 0<observed x d) : pick h d.val≠lit 0 := by
    intro eq
    rw [input d,eq,ev_lit] at pos
    omega
  apply List.any_eq_true.mpr
  refine ⟨i,List.mem_finRange i,List.any_eq_true.mpr ⟨j,List.mem_finRange j,?_⟩⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨edge,nz i lo,nz j hi⟩,List.all_eq_true.mpr ?_⟩
  intro d hd
  apply decide_eq_true
  by_cases eq : (pick h d.val).c=0
  · exact Or.inl eq
  · exact Or.inr (sup d ((input d) ▸ ev_pos (by omega : 0<(pick h d.val).c)))

def excludes3 (h : Row) : Bool :=
  match advanceRow h with
  | none => false
  | some i => (i == h) || match advanceRow i with
    | none => false
    | some j => (j == h) || !(possible 6 j) || match advanceRow j with
      | none => false
      | some k => different k h

theorem excludes3_sound {h : Row} (ok : excludes3 h=true) {x u v w : ℕ}
    (hx : represents x u v w h) (back : kaprekar (kaprekar (kaprekar x))=x)
    (span : SmallEnds.Spans 6 (observed (kaprekar (kaprekar x))))
    (ne : observed (kaprekar x) ≠ observed x)
    (w0 : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (w1 : (Nat.digits 10 (kaprekar (kaprekar x))).length = (Nat.digits 10 (kaprekar x)).length)
    (w2 : (Nat.digits 10 (kaprekar (kaprekar (kaprekar x)))).length =
      (Nat.digits 10 (kaprekar (kaprekar x))).length) : False := by
  cases e1 : advanceRow h with
  | none => simp [excludes3,e1] at ok
  | some i =>
    have h1 := next_sound e1 hx w0
    by_cases eq : i=h
    · subst i
      exact ne (funext fun d => (h1 d).trans (hx d).symm)
    cases e2 : advanceRow i with
    | none => simp [excludes3,e1,e2,eq] at ok
    | some j =>
      have h2 := next_sound e2 h1 w1
      by_cases eq2 : j=h
      · subst j
        have v : observed (kaprekar (kaprekar x))=observed x := funext fun d => (h2 d).trans (hx d).symm
        have v' := congrArg KaprekarHistogram.step v
        change KaprekarHistogram.step (KaprekarHistogram.hist _) = KaprekarHistogram.step (KaprekarHistogram.hist _) at v'
        simp only [KaprekarHistogram.step_hist,back] at v'
        exact ne v'.symm
      have good := possible_sound h2 span
      cases e3 : advanceRow j with
      | none => simp [excludes3,e1,e2,e3,eq,eq2,good] at ok
      | some k =>
        have h3 := next_sound e3 h2 w2
        rw [back] at h3
        exact different_sound (by simpa [excludes3,e1,e2,e3,eq,eq2,good] using ok) h3 hx


def six (d e z : A) : Row := [lit 0,lit 0,lit 0,plus (lit 1) d,plus (lit 1) e,
  plus (lit 1) e,plus (lit 1) d,lit 0,lit 0,z]
def Six (d e z : ℕ) : Fin 10 → ℕ := ![0,0,0,1+d,1+e,1+e,1+d,0,0,z]
theorem six_value (d e z : A) (u v w : ℕ) (i : Fin 10) :
    ev u v w (pick (six d e z) i.val) = Six (ev u v w d) (ev u v w e) (ev u v w z) i := by
  fin_cases i <;> simp [six,Six,pick]

theorem exclude_six (tree : Cover)
    (ok : covered (fun d e z => excludes3 (six d e z)) tree ⟨0,1,0,0⟩ ⟨0,0,1,0⟩ ⟨0,0,0,1⟩=true)
    (n d e z : ℕ) (live : KaprekarHistogram.HistPoint n (Six d e z))
    (span : SmallEnds.Spans 6 (KaprekarHistogram.step (KaprekarHistogram.step (Six d e z)))) : False := by
  let P := fun d e z : ℕ => KaprekarHistogram.HistPoint n (Six d e z) →
    SmallEnds.Spans 6 (KaprekarHistogram.step (KaprekarHistogram.step (Six d e z))) → False
  have leaf (d e z : A) (pass : excludes3 (six d e z)=true) (u v w : ℕ) :
      P (ev u v w d) (ev u v w e) (ev u v w z) := by
    intro live span
    obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward live
    generalize hn : KaprekarHistogram.preceding (Six (ev u v w d) (ev u v w e) (ev u v w z))=x at hp he
    obtain ⟨back,notFix,w0,w1,w2⟩ := hp
    change kaprekar (kaprekar (kaprekar x))=x at back
    change kaprekar x≠x at notFix
    change numDigits x=n at w0
    change numDigits (kaprekar x)=n at w1
    change numDigits (kaprekar (kaprekar x))=n at w2
    have zero : kaprekar 0=0 := by decide
    have nx : x≠0 := by intro e; rw [e,zero] at notFix; exact notFix rfl
    have n1 : kaprekar x≠0 := by intro e; rw [e,zero,zero] at back; exact nx back.symm
    have n2 : kaprekar (kaprekar x)≠0 := by intro e; rw [e,zero] at back; exact nx back.symm
    simp only [numDigits,if_neg nx] at w0
    simp only [numDigits,if_neg n1] at w1
    simp only [numDigits,if_neg n2] at w2
    have dn := live.2.1
    rw [←he,KaprekarHistogram.step_hist] at dn
    rw [←he,KaprekarHistogram.step_hist,KaprekarHistogram.step_hist] at span
    apply excludes3_sound pass (x:=x) (u:=u) (v:=v) (w:=w) _ back span dn (w1.trans w0.symm)
      (w2.trans w1.symm) (by rw [back,w0,w2])
    intro i
    change KaprekarHistogram.hist x i = _
    rw [he,six_value]
  have all := covered_sound (P:=P) (check:=fun d e z => excludes3 (six d e z)) leaf tree _ _ _ ok d e z
  simpa [P,ev] using (show False from all (by simpa [ev] using live) (by simpa [ev] using span))

end SmallCube
end

section
open private KaprekarHistogram.step KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1

namespace SmallCube.PackedArea
private def kind : ℕ → SplitKind | 1 => .s | 2 => .t | 3 => .w | 4 => .st | 5 => .sw | 6 => .tw | _ => .s
private def readTiles : ℕ → ℕ → List Cover → List Cover
  | 0,_,stack => stack
  | n+1,bits,stack =>
    let k:=bits%8
    if k=0 then readTiles n (bits/8) (.leaf::stack) else
    match stack with
    | r::l::tail => readTiles n (bits/8) (.fork (kind k) l r::tail)
    | _ => []
private def decode (n data : ℕ) : Cover := (readTiles n data []).headD .leaf
abbrev Tile (test : A → A → A → Bool) (d e z : A) := {t : Cover // covered test t d e z=true}
def piece {test : A → A → A → Bool} {d e z : A} (n data : ℕ)
    (pass : covered test (decode n data) d e z=true := by decide +kernel) : Tile test d e z :=
  ⟨decode n data,pass⟩
def join {test : A → A → A → Bool} {d e z : A} (k : SplitKind)
    (l : Tile test (left k d) (left k e) (left k z)) (r : Tile test (right k d) (right k e) (right k z)) : Tile test d e z :=
  ⟨.fork k l.val r.val,Bool.and_eq_true_iff.mpr ⟨l.property,r.property⟩⟩
end SmallCube.PackedArea

namespace SmallCube.SixCert
private abbrev test := fun d e z => excludes3 (six d e z)
open SmallCube.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0,0⟩ ⟨0,0,1,0⟩ ⟨0,0,0,1⟩ := (join .sw (join .w (piece 19 0x12190000c001800) (join .tw (join .w (join .st (piece 19 0x60502201008080) (join .s (piece 3 0x80) (piece 19 0x122012008090040))) (join .tw (join .w (join .s (piece 1 0x0) (join .st (piece 5 0x2040) (piece 19 0x124090010202400))) (join .sw (join .w (piece 3 0x40) (join .w (piece 1 0x0) (join .sw (join .sw (join .tw (join .tw (join .w (piece 5 0x1800) (join .w (piece 5 0x4040) (join .w (piece 3 0x100) (join .tw (join .tw (join .w (piece 1 0x0) (join .w (piece 1 0x0) (join .sw (piece 9 0x50d8040) (piece 13 0x3124800400)))) (piece 5 0x4100)) (piece 7 0x128a00))))) (join .st (piece 7 0x109000) (piece 13 0x5821001080))) (piece 15 0x12ca28029000)) (join .tw (join .tw (piece 9 0x3048080) (piece 13 0x4848003040)) (piece 15 0x124b28001000))) (piece 19 0x1860f30306c0400)))) (join .w (piece 19 0x124810012002040) (piece 19 0x124810012002040)))) (join .st (piece 5 0x4100) (join .s (piece 1 0x0) (join .st (piece 1 0x0) (join .sw (piece 5 0x3040) (join .sw (piece 5 0x3600) (piece 15 0x1650d8010600)))))))) (join .st (join .st (join .tw (join .sw (piece 9 0x3a02040) (piece 15 0x1106024010c0)) (piece 9 0x5603040)) (piece 19 0x1980e8cc0610080)) (join .st (join .s (piece 11 0x1980d8080) (join .st (join .sw (join .sw (join .w (piece 5 0x1800) (join .w (piece 3 0x100) (join .sw (join .sw (join .sw (join .tw (piece 13 0x36c0201200) (piece 13 0x4240104100)) (piece 19 0x1a0d06830003600)) (piece 11 0x1a0d06000)) (piece 7 0x1a0c00)))) (piece 7 0xf0600)) (piece 3 0xc0)) (join .sw (join .tw (join .sw (join .tw (join .w (piece 11 0x48402400) (join .w (piece 5 0x1080) (join .w (piece 1 0x0) (join .w (piece 1 0x0) (join .tw (join .sw (join .tw (join .sw (join .tw (join .w (piece 19 0x49080480092000) (join .w (piece 11 0x48402400) (piece 11 0xdb001080))) (piece 19 0x490c06c00db000)) (piece 7 0xdb000)) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)))))) (piece 11 0x48603600)) (piece 7 0xd8040)) (piece 11 0x1090010c0)) (piece 11 0x1980d8080)))) (join .sw (join .sw (join .tw (join .tw (join .w (piece 7 0x48080) (join .w (piece 5 0x1200) (join .tw (join .sw (join .tw (piece 19 0xd9200240048080) (piece 7 0x480c0)) (piece 5 0x3040)) (piece 5 0x1200)))) (piece 7 0x480c0)) (piece 13 0x42100480c0)) (piece 13 0x62180c1080)) (join .s (piece 3 0xc0) (join .st (piece 19 0x16b01b0080d8040) (join .sw (join .tw (piece 17 0x36c0048402400) (join .st (piece 17 0x62180db001080) (piece 11 0x48603600))) (join .st (join .sw (piece 19 0x1462180db001080) (piece 3 0xc0)) (join .tw (join .sw (piece 15 0x1836d8002040) (piece 5 0x20c0)) (piece 3 0xc0))))))))))) (join .tw (join .w (piece 3 0x80) (join .tw (piece 13 0x37860c0080) (piece 7 0xf0600))) (piece 7 0xf0600)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 22000000 in
theorem excluded (n d e z : ℕ) (v : KaprekarHistogram.HistPoint n (Six d e z)) (span : SmallEnds.Spans 6 (KaprekarHistogram.step (KaprekarHistogram.step (Six d e z)))) : False := exclude_six checkedTree.val checkedTree.property n d e z v span
end SmallCube.SixCert
end

section
open private KaprekarHistogram.step KaprekarHistogram.HistPoint KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1
namespace SmallEnds

set_option maxHeartbeats 1200000 in
theorem six_impossible {n : ℕ} {h : Hist} (v : KaprekarHistogram.HistPoint n h)
    (s : Source h) (b : KaprekarCycles.matching h) (H : hi s=6) (L : lo s=4) : False := by
  have total : hi s+lo s=10 := by omega
  have h0:=absent s total 0 (by decide) (by change 0<lo s; omega) (by change hi s<9; omega)
  have h1:=absent s total 1 (by decide) (by change 1<lo s; omega) (by change hi s<8; omega)
  have h2:=absent s total 2 (by decide) (by change 2<lo s; omega) (by change hi s<7; omega)
  have h3:=endpoint_present s total 3 (by decide) (Or.inl (by change 9-hi s=3; omega))
  have h4:=endpoint_present s total 4 (by decide) (Or.inr (by change lo s=4; omega))
  have span := source_span s
  rw [H] at span
  have row : h=SmallCube.Six (h 3-1) (h 4-1) (h 9) := by
    obtain ⟨b1,b2,b3,b4⟩ := b
    funext i
    fin_cases i <;> simp [SmallCube.Six] <;> omega
  exact SmallCube.SixCert.excluded n _ _ _ (row ▸ v) (row ▸ span)

/- These three specific incoming endpoint cases retain the whole registered problem. -/
set_option maxHeartbeats 1200000 in
def NoGap (H L : ℕ) := ∀ n h, KaprekarHistogram.HistPoint n h → KaprekarCycles.matching h →
  h 0=0 → ∀ s : Source h, hi s=H → lo s=L → False

set_option maxHeartbeats 1200000 in
def NoNineLoss := ∀ n h, KaprekarHistogram.HistPoint n h → KaprekarCycles.matching h →
  h 0=1 → KaprekarHistogram.step h 0=0 → h 4≤h 9-1 → ∀ s : Source h, hi s=9 → lo s=1 → False

set_option maxHeartbeats 1200000 in
theorem exact_remaining : OMA.R_oeis_a164735_R1.H1 ↔ NoGap 7 3 ∧ NoGap 8 2 ∧ NoNineLoss := by
  rw [SmallOrbit.exact_residual]
  constructor
  · rintro ⟨z,l⟩
    exact ⟨fun n h v b a _ _ _ => z n h v b a,fun n h v b a _ _ _ => z n h v b a,
      fun n h v b a o _ _ _ _ => l n h v b a o⟩
  · rintro ⟨g7,g8,g9⟩
    constructor
    · intro n h v b z
      obtain ⟨s⟩ := source v
      rcases zero_extrema v s b z with a|a|a
      · exact six_impossible v s b a.1 a.2
      · exact g7 n h v b z s a.1 a.2
      · exact g8 n h v b z s a.1 a.2
    · intro n h v b one loss
      obtain ⟨s⟩ := source v
      have ⟨H,L⟩ := one_extrema v s b one
      exact g9 n h v b one loss (loss_boundary v b one loss) s H L

end SmallEnds
end

section
open KaprekarHistogram
open private KaprekarHistogram.step KaprekarHistogram.HistPoint KaprekarCycles.matching
  KaprekarHistogram.gap KaprekarHistogram.base KaprekarHistogram.base_symmetric
  KaprekarHistogram.correction KaprekarHistogram.ascWord KaprekarHistogram.Lo
  KaprekarHistogram.Hi from OMAReductions.R_oeis_a164735_R1

namespace SmallMass
open SmallEnds

set_option maxHeartbeats 1400000 in
private def signed (r : ℕ) (w : List ℕ) : ℤ :=
  (w.map (fun d => if r ≤ d then (1:ℤ) else -1)).sum

set_option maxHeartbeats 1400000 in
private theorem append (r : ℕ) (l v : List ℕ) :
    signed r (l++v) = signed r l + signed r v := by simp [signed]

set_option maxHeartbeats 1400000 in
private theorem within (r : ℕ) (w : List ℕ) :
    -(w.length : ℤ)  ≤  signed r w ∧ signed r w  ≤  w.length := by
  induction w with
  | nil => simp [signed]
  | cons a w ih =>
    change _  ≤  (if r ≤ a then (1:ℤ) else -1) + signed r w ∧
      (if r ≤ a then (1:ℤ) else -1) + signed r w  ≤  _
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    split_ifs <;> omega

set_option maxHeartbeats 1400000 in
private theorem high (r : ℕ) (w : List ℕ) (bound : ∀ d ∈ w, r ≤ d) :
    signed r w=w.length := by
  induction w with
  | nil => simp [signed]
  | cons a w ih =>
    change (if r ≤ a then (1:ℤ) else -1) + signed r w = _
    rw [if_pos (bound _ (by simp)),ih (fun d hd => bound d (by simp [hd]))]
    simp <;> omega

set_option maxHeartbeats 1400000 in
private theorem low (r : ℕ) (w : List ℕ) (bound : ∀ d ∈ w, d<r) :
    signed r w=-(w.length : ℤ) := by
  induction w with
  | nil => simp [signed]
  | cons a w ih =>
    change (if r ≤ a then (1:ℤ) else -1) + signed r w = _
    rw [if_neg (Nat.not_le.mpr (bound _ (by simp))),ih (fun d hd => bound d (by simp [hd]))]
    simp

set_option maxHeartbeats 1400000 in
private theorem middle (r : ℕ) (l v : List ℕ) (k c : ℕ) (len : l.length=v.length)
    (sort : (l ++ (List.replicate k c ++ v)).Pairwise (·  ≤  ·)) :
    (k:ℤ)  ≤  signed r (l ++ (List.replicate k c ++ v)) ∨
      signed r (l ++ (List.replicate k c ++ v))  ≤  -(k:ℤ) := by
  by_cases zero : k=0
  · subst k; omega
  have m : c ∈ List.replicate k c := List.mem_replicate.mpr ⟨zero,rfl⟩
  obtain ⟨_,inside,cross⟩ := List.pairwise_append.mp sort
  obtain ⟨_,_,inner⟩ := List.pairwise_append.mp inside
  rw [append,append]
  by_cases pos : r ≤ c
  · left
    rw [high r v (fun d hd => pos.trans (inner c m d hd)), high r (List.replicate k c)
      (fun d hd => (List.mem_replicate.mp hd).2 ▸ pos),List.length_replicate]
    have a := (within r l).1
    omega
  · right
    rw [low r l (fun d hd => lt_of_le_of_lt (cross d hd c (List.mem_append_left _ m)) (by omega)),
      low r (List.replicate k c) (fun d hd => (List.mem_replicate.mp hd).2 ▸ (by omega : c<r)),List.length_replicate]
    have a := (within r v).2
    omega

set_option maxHeartbeats 1400000 in
def net (h : Fin 10 → ℤ) : ℤ := h 9+h 8+h 7+h 6+h 5-h 4-h 3-h 2-h 1-h 0
set_option maxHeartbeats 1400000 in
def mass (h : Hist) : ℤ := net (fun i => h i)
set_option maxHeartbeats 1400000 in
private def counts (w : List ℕ) (d : Fin 10) := w.count d.val

set_option maxHeartbeats 1400000 in
private theorem count_signed (w : List ℕ) (valid : ∀ d∈w, d<10) :
    signed 5 w=mass (counts w) ∧ signed 6 w=mass (counts w)-2*(counts w 5:ℤ) := by
  induction w with
  | nil => simp [signed,mass,net,counts]
  | cons a w ih =>
    obtain ⟨five,six⟩ := ih (fun d hd => valid d (by simp [hd]))
    have hd := valid a (by simp)
    change (if 5 ≤ a then (1:ℤ) else -1)+signed 5 w=_ ∧ (if 6 ≤ a then (1:ℤ) else -1)+signed 6 w=_
    rw [five,six]
    interval_cases a <;> simp [mass,net,counts,List.count_cons] <;> omega

set_option maxHeartbeats 1400000 in
private theorem valid_input {h : Hist} (s : Source h) :
    ∀ i ∈ KaprekarHistogram.ascWord s.ps s.k s.c, i<10 := by
  obtain ⟨ps,k,c,hn,leg,sort,_,_⟩ := s
  obtain ⟨p,t,rfl⟩ := List.exists_cons_of_ne_nil hn
  let w := KaprekarHistogram.Lo t ++ (List.replicate k c ++ KaprekarHistogram.Hi t.reverse)
  have form : KaprekarHistogram.ascWord (p::t) k c = p.1 :: (w ++ [p.2]) := by
    simp [w,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,
      List.reverse_cons,List.map_append,List.append_assoc]
  rw [form] at sort
  have limit := leg p (by simp)
  intro i mem
  change i∈KaprekarHistogram.ascWord (p::t) k c at mem
  rw [form] at mem
  rcases List.mem_cons.mp mem with eq|inside
  · omega
  · rcases List.mem_append.mp inside with inner|last
    · have z := (List.pairwise_append.mp (List.pairwise_cons.mp sort).2).2.2 i inner p.2 (by simp)
      omega
    · simp only [List.mem_singleton] at last
      omega

set_option maxHeartbeats 1400000 in
theorem input_bounds {h : Hist} (s : Source h) :
    let a := KaprekarHistogram.step (KaprekarHistogram.step h)
    ((s.k:ℤ) ≤ mass a ∨ mass a  ≤  -(s.k:ℤ)) ∧
    ((s.k:ℤ) ≤ mass a-2*(a 5:ℤ) ∨ mass a-2*(a 5:ℤ)  ≤  -(s.k:ℤ)) := by
  let w := KaprekarHistogram.ascWord s.ps s.k s.c
  have eq : counts w = KaprekarHistogram.step (KaprekarHistogram.step h) := funext s.inputs
  have score := count_signed w (valid_input s)
  rw [eq] at score
  have q (r : ℕ) : (s.k:ℤ) ≤ signed r w ∨ signed r w  ≤  -(s.k:ℤ) :=
    middle r (KaprekarHistogram.Lo s.ps) (KaprekarHistogram.Hi s.ps.reverse) s.k s.c
      (by simp [KaprekarHistogram.Lo,KaprekarHistogram.Hi]) s.sorted
  exact ⟨score.1 ▸ q 5,score.2 ▸ q 6⟩

set_option maxHeartbeats 1400000 in
private theorem correction_cap : ∀ H L : Fin 10, 0<H.val → 0<L.val →
    let c := net (fun d => KaprekarHistogram.correction H.val L.val d.val)
    (-2 ≤ c ∧ c ≤ 2) := by decide +kernel

set_option maxHeartbeats 1400000 in
theorem output_bound {h : Hist} (s : Source h) : (s.k:ℤ)-2  ≤  mass h ∧ mass h  ≤  (s.k:ℤ)+2 := by
  obtain ⟨l,o,u⟩ := limits s
  let B := fun d : Fin 10 => KaprekarHistogram.base s.ps d.val
  let C := fun d : Fin 10 => KaprekarHistogram.correction (hi s) (lo s) d.val
  let K := fun d : Fin 10 => if d.val=9 then (s.k:ℤ) else 0
  have delta : -2 ≤ net C ∧ net C ≤ 2 :=
    correction_cap ⟨hi s,by omega⟩ ⟨lo s,by omega⟩ (by change 0 < hi s; omega) (by change 0 < lo s; omega)
  have each (d : Fin 10) : (h d:ℤ)=KaprekarHistogram.base s.ps d.val +
      (if d.val=9 then (s.k:ℤ) else 0)+KaprekarHistogram.correction (hi s) (lo s) d.val := by
    rw [←s.counts d]
    exact word_histogram s.ps s.k d.val s.hn
  have bnet : net B=0 := by
    let b := KaprekarHistogram.base s.ps
    change b 9+b 8+b 7+b 6+b 5-b 4-b 3-b 2-b 1-b 0=0
    have h0 : b 9=b 0 := KaprekarHistogram.base_symmetric s.ps s.legal 0 (by decide)
    have h1 : b 8=b 1 := KaprekarHistogram.base_symmetric s.ps s.legal 1 (by decide)
    have h2 : b 7=b 2 := KaprekarHistogram.base_symmetric s.ps s.legal 2 (by decide)
    have h3 : b 6=b 3 := KaprekarHistogram.base_symmetric s.ps s.legal 3 (by decide)
    have h4 : b 5=b 4 := KaprekarHistogram.base_symmetric s.ps s.legal 4 (by decide)
    omega
  have knet : net K=s.k := by simp [K,net]
  have eq : mass h=net B+net K+net C := by
    unfold mass net
    simp only [each,B,K,C]
    ring
  rw [eq,bnet,knet]; omega

set_option maxHeartbeats 1400000 in
theorem balanced_middle {h : Hist} (s : Source h) (sum : hi s+lo s=10) : h 9=h 0+s.k := by
  have row (d : Fin 10) : (h d:ℤ)=KaprekarHistogram.base s.ps d.val +
      (if d.val=9 then (s.k:ℤ) else 0) := by
    have b := word_histogram s.ps s.k d.val s.hn
    rw [s.counts d] at b
    change _ = _ + _ + KaprekarHistogram.correction (hi s) (lo s) d.val at b
    simp only [KaprekarHistogram.correction,show 10-hi s=lo s by omega,show 9-hi s=lo s-1 by omega] at b
    omega
  have y := row 9; have x := row 0
  have m := KaprekarHistogram.base_symmetric s.ps s.legal 0 (by decide)
  change (h 9:ℤ)=KaprekarHistogram.base s.ps 9+s.k at y
  change (h 0:ℤ)=KaprekarHistogram.base s.ps 0+0 at x
  simp only [Nat.sub_zero] at m
  omega

/- The middle block can grow by at most two per step anywhere on the cycle. -/
set_option maxHeartbeats 1400000 in
theorem middle_growth {n : ℕ} {h : Hist} (v : KaprekarHistogram.HistPoint n h)
    (s : Source h) (t : Source (KaprekarHistogram.step h)) : t.k ≤ s.k+2 := by
  let f := KaprekarHistogram.step
  have cycle : f (f (f h))=h := v.1
  have raw := (input_bounds t).1
  change (t.k:ℤ) ≤ mass (f (f (f h))) ∨ mass (f (f (f h))) ≤ -(t.k:ℤ) at raw
  rw [cycle] at raw
  have limit := output_bound s
  omega

/- In a one-zero cycle that loses its zero, E lies within two of 0 or of Z. -/
set_option maxHeartbeats 1400000 in
theorem boundary_strip {n : ℕ} {h : Hist} (v : KaprekarHistogram.HistPoint n h)
    (b : KaprekarCycles.matching h) (one : h 0=1) (loss : KaprekarHistogram.step h 0=0) :
    h 4 ≤ 2 ∨ h 9-1-h 4 ≤ 2 := by
  let f := KaprekarHistogram.step
  have cycle : f (f (f h))=h := v.1
  obtain ⟨s⟩ := source v
  obtain ⟨t⟩ := source (SmallOrbit.rotate_live v)
  obtain ⟨u⟩ := source (SmallOrbit.rotate_live (SmallOrbit.rotate_live v))
  change Source (f h) at t
  change Source (f (f h)) at u
  have kt := (input_bounds t).2
  change (t.k:ℤ) ≤ mass (f (f (f h)))-2*((f (f (f h)) 5):ℤ) ∨
    mass (f (f (f h)))-2*((f (f (f h)) 5):ℤ) ≤ -(t.k:ℤ) at kt
  rw [cycle] at kt
  have ku := (input_bounds u).1
  change (u.k:ℤ)  ≤  mass (f (f (f (f h)))) ∨ mass (f (f (f (f h)))) ≤ -(u.k:ℤ) at ku
  rw [cycle] at ku
  have ks := (input_bounds s).1
  change (s.k:ℤ)  ≤  mass (f (f h)) ∨ mass (f (f h)) ≤ -(s.k:ℤ) at ks
  have m1 := output_bound t; have m2 := output_bound u
  have length := balanced_middle s (complementary v s b).2
  have bd := loss_boundary v b one loss
  obtain ⟨bb,bc,bd',be⟩ := b
  have mh : mass h = (h 9:ℤ)-h 0 := by simp only [mass,net,bb,bc,bd',be]; ring
  rw [mh] at kt
  have a2 : (s.k:ℤ) ≤ (u.k:ℤ)+2 := by omega
  have a1 : (u.k:ℤ) ≤ (t.k:ℤ)+2 := by omega
  omega

end SmallMass
end

section
open private KaprekarHistogram.step KaprekarHistogram.gap KaprekarHistogram.ascWord
  KaprekarHistogram.Lo KaprekarHistogram.Hi from OMAReductions.R_oeis_a164735_R1
namespace SmallRanks
open SmallEnds
set_option maxHeartbeats 1200000 in
def pref (h : Hist) : ℕ → ℕ
  | 0 => 0
  | i+1 => pref h i + if b : i < 10 then h ⟨i,b⟩ else 0
set_option maxHeartbeats 1200000 in
private def below (w : List ℕ) (r : ℕ) := w.countP (fun d => decide (d < r))
set_option maxHeartbeats 1200000 in
private theorem succ_below (w : List ℕ) (r : ℕ) : below w (r+1)=below w r+w.count r := by
  induction w with
  | nil => simp [below]
  | cons a w ih =>
    simp only [below,List.countP_cons,List.count_cons,beq_iff_eq,decide_eq_true_eq] at ih ⊢
    split_ifs  <;> omega

set_option maxHeartbeats 1200000 in
private theorem rank (l v : List ℕ) (d : ℕ) (sort : (l++d::v).Pairwise (·  ≤  ·)) :
    below (l++d::v) d  ≤  l.length ∧ l.length+1  ≤  below (l++d::v) (d+1) := by
  obtain ⟨_,r,cross⟩ := List.pairwise_append.mp sort
  have ⟨head,_⟩ := List.pairwise_cons.mp r
  have rem : below v d=0 := by
    apply List.countP_eq_zero.mpr
    intro e he
    have := head e he
    simpa using (show ¬e < d by omega)
  have left : below l (d+1)=l.length := by
    apply List.countP_eq_length.mpr
    intro e he
    exact decide_eq_true (show e < d+1 by have := cross e he d (by simp); omega)
  have bound : below l d  ≤  l.length := List.countP_le_length
  unfold below at rem left bound ⊢
  rw [List.countP_append,List.countP_append,List.countP_cons,List.countP_cons]
  simp only [decide_eq_true_eq,lt_self_iff_false,if_false,rem,add_zero,Nat.lt_succ_self,if_true,left]
  omega

set_option maxHeartbeats 1200000 in
theorem input_prefix {h : Hist} (s : Source h) (a : ℕ) (bound : a ≤ 10) :
    pref (KaprekarHistogram.step (KaprekarHistogram.step h)) a =
      below (KaprekarHistogram.ascWord s.ps s.k s.c) a := by
  induction a with
  | zero => simp [pref,below]
  | succ i ih =>
    have lt : i < 10 := by omega
    rw [pref,dif_pos lt,ih (by omega),succ_below,←s.inputs]

/- With S paired digits on each side, the last unequal pair occupies ranks
S and S+k+1. The k digits between those ranks are equal. -/
set_option maxHeartbeats 1200000 in
theorem inner_ranks {h : Hist} (s : Source h) :
    let p := pref (KaprekarHistogram.step (KaprekarHistogram.step h))
    let S := s.ps.length
    ∃ i j m : ℕ, i+lo s=j ∧ i ≤ m ∧ m ≤ j ∧ j < 10 ∧
      p i < S ∧ S ≤ p (i+1) ∧ p j ≤ S+s.k ∧ S+s.k+1 ≤ p (j+1) ∧
      p m ≤ S ∧ S+s.k ≤ p (m+1) := by
  let w := KaprekarHistogram.ascWord s.ps s.k s.c
  let t := s.ps.dropLast
  let last := s.ps.getLast s.hn
  have form : s.ps=t++[last] := (List.dropLast_append_getLast s.hn).symm
  let l := KaprekarHistogram.Lo t
  let r := KaprekarHistogram.Hi t.reverse
  have shape : w=l++last.1::(List.replicate s.k s.c ++ last.2::r) := by
    dsimp [w,l,r]
    rw [form]
    simp [KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,List.reverse_append,List.append_assoc]
  let a := l ++ (last.1 :: List.replicate s.k s.c)
  have tail : w=a++last.2::r := by simp [a,shape,List.append_assoc]
  have order : w.Pairwise (·  ≤  ·) := s.sorted
  have pre := rank l (List.replicate s.k s.c ++ last.2::r) last.1 (shape ▸ order)
  rw [←shape] at pre
  have post := rank a r last.2 (tail ▸ order)
  rw [←tail] at post
  have len : s.ps.length=l.length+1 := by
    change s.ps.length=(KaprekarHistogram.Lo t).length+1
    rw [form]; simp [KaprekarHistogram.Lo]
  have alen : a.length=s.ps.length+s.k := by simp [a,len]; omega
  have legal := s.legal last (List.getLast_mem s.hn)
  have di : last.1+lo s=last.2 := by change last.1 + (last.2-last.1)=last.2; omega
  have middle : ∃ m, last.1 ≤ m ∧ m ≤ last.2 ∧ below w m ≤ s.ps.length ∧
      s.ps.length+s.k ≤ below w (m+1) := by
    by_cases z : s.k=0
    · exact ⟨last.1,le_rfl,by omega,by omega,by omega⟩
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero z
      let b := l++[last.1]
      have first : w=b++s.c::(List.replicate k s.c++last.2::r) := by
        simp [b,shape,hk,List.replicate_succ,List.append_assoc]
      have final : w=(b++List.replicate k s.c)++s.c::(last.2::r) := by
        simp [b,shape,hk,List.replicate_succ',List.append_assoc]
      have leftRank := rank b _ s.c (first ▸ order)
      have rightRank := rank (b++List.replicate k s.c) _ s.c (final ▸ order)
      rw [←first] at leftRank
      rw [←final] at rightRank
      have lmem : last.1∈b := by simp [b]
      have lr := (List.pairwise_append.mp (first ▸ order)).2.2 last.1 lmem s.c (by simp)
      have rr := (List.pairwise_cons.mp (List.pairwise_append.mp (final ▸ order)).2.1).1 last.2 (by simp)
      simp only [b,List.length_append,List.length_singleton,List.length_replicate] at leftRank rightRank
      exact ⟨s.c,lr,rr,by omega,by omega⟩
  obtain ⟨m,im,mj,ml,mr⟩ := middle
  have atRank (d : ℕ) (bd : d≤10) : pref (KaprekarHistogram.step (KaprekarHistogram.step h)) d = below w d :=
    input_prefix s d bd
  refine ⟨last.1,last.2,m,di,im,mj,by omega,?_,?_,?_,?_,?_,?_⟩ <;>
    rw [atRank _ (by omega)] <;> omega

end SmallRanks
end

section
open SmallEnds SmallRanks KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.hist KaprekarHistogram.gap KaprekarHistogram.base KaprekarHistogram.ascWord
  KaprekarHistogram.Lo KaprekarHistogram.Hi KaprekarHistogram.step KaprekarHistogram.HistPoint
  KaprekarHistogram.Legal KaprekarHistogram.preceding KaprekarHistogram.point_backward
  from OMAReductions.R_oeis_a164735_R1
namespace SmallRankBridge
set_option maxHeartbeats 1400000 in
private def hit (a d : ℕ) : ℤ := (if a=d then 1 else 0)+(if 9-a=d then 1 else 0)
set_option maxHeartbeats 1400000 in
private theorem countHits : ∀ g : Fin 10,
    hit g 0+hit g 1+hit g 2+hit g 3+hit g 4=1 := by decide +kernel
set_option maxHeartbeats 1400000 in
private theorem base_five (ps : List (ℕ×ℕ)) (legal : KaprekarHistogram.Legal ps) :
    let b := KaprekarHistogram.base ps
    b 0+b 1+b 2+b 3+b 4=ps.length := by
  induction ps with
  | nil => simp [KaprekarHistogram.base]
  | cons p xs ih =>
    have ih' := ih (fun q hq => legal q (by simp [hq]))
    have g := legal p (by simp)
    have bound : KaprekarHistogram.gap p<10 := by unfold KaprekarHistogram.gap; omega
    have tiny := countHits ⟨KaprekarHistogram.gap p,bound⟩
    change hit (KaprekarHistogram.gap p) 0+hit (KaprekarHistogram.gap p) 1+hit (KaprekarHistogram.gap p) 2+hit (KaprekarHistogram.gap p) 3+hit (KaprekarHistogram.gap p) 4=1 at tiny
    have inc (i : ℕ) : KaprekarHistogram.base (p::xs) i =
        KaprekarHistogram.base xs i+hit (KaprekarHistogram.gap p) i := by
      simp only [KaprekarHistogram.base,hit,List.map_cons,List.count_cons,beq_iff_eq]
      split_ifs <;> omega
    dsimp only at ih' ⊢
    rw [inc,inc,inc,inc,inc,List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

set_option maxHeartbeats 1400000 in
theorem source_pair_count {h : Hist} (s : Source h) (sum : hi s+lo s=10) :
    s.ps.length=pref h 5 := by
  have b (d : Fin 10) (hd : d.val<9) : (h d : ℤ)=KaprekarHistogram.base s.ps d.val := by
    have f := congrArg (fun x : ℕ => (x:ℤ)) (SmallEnds.bulk s sum d hd)
    simpa only [KaprekarHistogram.base,Nat.cast_add] using f
  have b0 : (h 0:ℤ)=KaprekarHistogram.base s.ps 0 := b 0 (by decide)
  have b1 : (h 1:ℤ)=KaprekarHistogram.base s.ps 1 := b 1 (by decide)
  have b2 : (h 2:ℤ)=KaprekarHistogram.base s.ps 2 := b 2 (by decide)
  have b3 : (h 3:ℤ)=KaprekarHistogram.base s.ps 3 := b 3 (by decide)
  have b4 : (h 4:ℤ)=KaprekarHistogram.base s.ps 4 := b 4 (by decide)
  have total := base_five s.ps s.legal
  change _+_+_+_+_=(s.ps.length:ℤ) at total
  change s.ps.length=0+h 0+h 1+h 2+h 3+h 4
  omega

set_option maxHeartbeats 1400000 in
theorem source_length {h : Hist} (s : Source h) :
    pref (KaprekarHistogram.step (KaprekarHistogram.step h)) 10 = 2*s.ps.length+s.k := by
  rw [input_prefix s 10 (by decide)]
  have eq : SmallRanks.below (KaprekarHistogram.ascWord s.ps s.k s.c) 10 =
      (KaprekarHistogram.ascWord s.ps s.k s.c).length :=
    List.countP_eq_length.mpr (fun d hd => decide_eq_true (SmallMass.valid_input s d hd))
  rw [eq]
  simp [KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi]
  omega

set_option maxHeartbeats 1400000 in
private theorem digit_prefix (w : List ℕ) (a : ℕ) (ha : a≤10) :
    pref (fun d : Fin 10 => w.count d.val) a=SmallRanks.below w a := by
  induction a with
  | zero => simp [pref,SmallRanks.below]
  | succ i ih =>
    have lt : i<10 := by omega
    rw [pref,dif_pos lt,ih (by omega),SmallRanks.succ_below]

set_option maxHeartbeats 1400000 in
theorem live_width {n : ℕ} {h : Hist} (v : KaprekarHistogram.HistPoint n h) : pref h 10=n := by
  obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward v
  generalize hn : KaprekarHistogram.preceding h=x at hp he
  obtain ⟨_,nx,width,_,_⟩ := hp
  change kaprekar x≠x at nx
  change numDigits x=n at width
  have zero : kaprekar 0=0 := by decide
  have nonzero : x≠0 := by intro ex; rw [ex,zero] at nx; exact nx rfl
  simp only [numDigits,if_neg nonzero] at width
  rw [←he]
  change pref (fun d : Fin 10 => (Nat.digits 10 x).count d.val) 10=n
  rw [digit_prefix _ 10 (by decide),←width]
  exact List.countP_eq_length.mpr (fun d hd => decide_eq_true (Nat.digits_lt_base (by decide) hd))

end SmallRankBridge
end

section
/-! Signed forms on the unbounded orthant of five digit-count parameters.
The cut witnesses give actual nonnegative combinations of path assumptions. -/
namespace CoverAffine
structure F where
  k : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  z : ℤ
  deriving DecidableEq, Inhabited, Repr
structure Point where
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  z : ℕ
def lit (n : ℤ) : F := ⟨n,0,0,0,0,0⟩
def add (a b : F) : F := ⟨a.k+b.k,a.b+b.b,a.c+b.c,a.d+b.d,a.e+b.e,a.z+b.z⟩
def sub (a b : F) : F := ⟨a.k-b.k,a.b-b.b,a.c-b.c,a.d-b.d,a.e-b.e,a.z-b.z⟩
def scale (n : ℕ) (a : F) : F := ⟨n*a.k,n*a.b,n*a.c,n*a.d,n*a.e,n*a.z⟩
def notGe (a : F) := sub (lit (-1)) a
def ev (x : Point) (a : F) : ℤ := a.k+a.b*x.b+a.c*x.c+a.d*x.d+a.e*x.e+a.z*x.z
@[simp] theorem ev_lit (x : Point) (n : ℤ) : ev x (lit n)=n := by simp [ev,lit]
@[simp] theorem ev_add (x : Point) (a b : F) : ev x (add a b)=ev x a + ev x b := by simp [ev,add]; ring
@[simp] theorem ev_sub (x : Point) (a b : F) : ev x (sub a b)=ev x a - ev x b := by simp [ev,sub]; ring
@[simp] theorem ev_scale (x : Point) (n : ℕ) (a : F) : ev x (scale n a)=(n:ℤ)*ev x a := by simp [ev,scale]; ring
def positive (a : F) := decide (0≤a.k ∧ 0≤a.b ∧ 0≤a.c ∧ 0≤a.d ∧ 0≤a.e ∧ 0≤a.z)
theorem positive_sound {a : F} (h : positive a=true) (x : Point) : 0 ≤ ev x a := by
  obtain ⟨k,b,c,d,e,z⟩ := of_decide_eq_true h
  unfold ev
  positivity

abbrev Path := List F
def Holds (x : Point) (p : Path) := ∀ f∈p, 0 ≤ ev x f
abbrev W := ℕ × List (ℕ × ℕ)
def retrieve (p : Path) (i : ℕ) := p[i]?.getD (lit 0)
theorem retrieve_nonneg {x : Point} {p : Path} (hp : Holds x p) (i : ℕ) : 0 ≤ ev x (retrieve p i) := by
  by_cases h : i<p.length
  · simpa [retrieve,List.getElem?_eq_getElem h] using hp _ (List.getElem_mem h)
  · simp [retrieve,List.getElem?_eq_none (by omega : p.length ≤ i)]
def minusPremises (p : Path) (q : F) : List (ℕ×ℕ) → F
  | [] => q
  | (i,n)::r => minusPremises p (sub q (scale n (retrieve p i))) r
theorem residual_le {x : Point} {p : Path} (hp : Holds x p) (q : F) (w : List (ℕ×ℕ)) :
    ev x (minusPremises p q w) ≤ ev x q := by
  induction w generalizing q with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨i,n⟩ := a
    apply (ih (sub q (scale n (retrieve p i)))).trans
    simp only [ev_sub,ev_scale]
    have h := mul_nonneg (Int.natCast_nonneg n) (retrieve_nonneg hp i)
    omega
def entails (p : Path) (q : F) (w : W) : Bool :=
  decide (0<w.1) && positive (minusPremises p (scale w.1 q) w.2)
theorem entails_sound {x : Point} {p : Path} {q : F} {w : W}
    (hp : Holds x p) (ok : entails p q w=true) : 0 ≤ ev x q := by
  have ⟨nn,rest⟩ := Bool.and_eq_true_iff.mp ok
  have nonneg := (positive_sound rest x).trans (residual_le hp _ _)
  rw [ev_scale] at nonneg
  exact nonneg_of_mul_nonneg_right nonneg (by exact_mod_cast of_decide_eq_true nn : 0<(w.1:ℤ))

def claims (p : Path) : List F → List W → Bool
  | [],ws => ws.isEmpty
  | q::qs,ws => if positive q then claims p qs ws else
    match ws with
    | [] => false
    | w::rest => entails p q w && claims p qs rest
theorem claims_sound {x : Point} {p : Path} (hp : Holds x p) (qs : List F) (ws : List W)
    (ok : claims p qs ws=true) : Holds x qs := by
  induction qs generalizing ws with
  | nil => simp [Holds]
  | cons q qs ih =>
    by_cases pos : positive q=true
    · simp only [claims,pos,if_true] at ok
      exact List.forall_mem_cons.mpr ⟨positive_sound pos x,ih ws ok⟩
    · cases ws with
      | nil => simp [claims,pos] at ok
      | cons w rest =>
        have divided : entails p q w=true ∧ claims p qs rest=true := by simpa [claims,pos] using ok
        exact List.forall_mem_cons.mpr ⟨entails_sound hp divided.1,ih rest divided.2⟩

abbrev Row := List F
def cell (h : Row) (i : ℕ) := retrieve h i
def represents (x : Point) (r : Row) (h : Fin 10 → ℕ) := ∀ d : Fin 10, ev x (cell r d.val)=(h d:ℤ)
def signEq (a b : F) := [sub a b,sub b a]
theorem signEq_sound {x : Point} {a b : F} (h : Holds x (signEq a b)) : ev x a=ev x b := by
  have l:=h (sub a b) (by simp [signEq]); have r:=h (sub b a) (by simp [signEq])
  simp only [ev_sub] at l r; omega

theorem holds_append {x : Point} {p q : Path} (hp : Holds x p) (hq : Holds x q) : Holds x (p++q) :=
  List.forall_mem_append.mpr ⟨hp,hq⟩

end CoverAffine
end

section
open SmallEnds SmallRanks SmallRankBridge
open private KaprekarHistogram.step KaprekarHistogram.HistPoint KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1
namespace OrbitRules
abbrev step := KaprekarHistogram.step
abbrev live := KaprekarHistogram.HistPoint
abbrev balanced := KaprekarCycles.matching

def Center (h : Hist) (S Z slack : ℕ) := Z ≤ 2*slack ∨
  ∃ d : Fin 10, pref h d.val ≤ S+slack ∧ S+Z ≤ pref h (d.val+1)+slack

def EndRanks (h : Hist) (S Z H L : ℕ) := ∃ (a : Fin 10) (i m : ℕ),
  a.val+H < 10 ∧ 0 < h a ∧ (∃ hi : Fin 10, hi.val=a.val+H ∧ 0 < h hi) ∧
  (∀ d : Fin 10, d.val < a.val ∨ a.val+H < d.val → h d=0) ∧
  a.val ≤ i ∧ i+L ≤ a.val+H ∧ i ≤ m ∧ m ≤ i+L ∧
  pref h i < S ∧ S ≤ pref h (i+1) ∧ pref h (i+L) ≤ S+Z ∧ S+Z+1 ≤ pref h (i+L+1) ∧
  pref h m ≤ S ∧ S+Z ≤ pref h (m+1)

private theorem center_of_source {h : Hist} (s : Source h) (S Z slack : ℕ)
    (width : 2*s.ps.length+s.k = 2*S+Z) (growth : Z ≤ s.k+2*slack) :
    Center (step (step h)) S Z slack := by
  obtain ⟨i,j,m,_,_,mj,lim,_,_,_,_,a,b⟩ := inner_ranks s
  change pref (step (step h)) m ≤ _ at a
  change _ ≤ pref (step (step h)) (m+1) at b
  exact Or.inr ⟨⟨m,by omega⟩,by change pref _ m ≤ _; omega,by change _ ≤ pref _ (m+1)+slack; omega⟩

theorem ends {h : Hist} (s : Source h) (H L : ℕ) (hh : hi s=H) (ll : lo s=L) :
    EndRanks (step (step h)) s.ps.length s.k H L := by
  obtain ⟨a,b,outer,ha,hb,sup⟩ := source_span s
  rw [hh] at outer
  obtain ⟨i,j,m,inner,im,mj,ltj,il,ir,jl,jr,ml,mr⟩ := inner_ranks s
  rw [ll] at inner
  let u := step (step h)
  let I : Fin 10 := ⟨i,by omega⟩
  let J : Fin 10 := ⟨j,ltj⟩
  have pi : 0 < u I := by
    have pp : pref u (i+1)=pref u i+u I := by rw [pref,dif_pos I.isLt]
    change pref u i < _ at il; change _ ≤ pref u (i+1) at ir
    omega
  have pj : 0 < u J := by
    have pp : pref u (j+1)=pref u j+u J := by rw [pref,dif_pos J.isLt]
    change pref u j ≤ _ at jl; change _ ≤ pref u (j+1) at jr
    omega
  have lb := (sup I pi).1; have ub := (sup J pj).2
  change a.val ≤ i at lb; change j ≤ b.val at ub
  refine ⟨a,i,m,by omega,ha,⟨b,outer.symm,hb⟩,?_,lb,by omega,im,by omega,il,ir,?_,?_,ml,mr⟩
  · intro d outside
    by_contra! positive
    have limits := sup d (Nat.pos_of_ne_zero positive)
    omega
  · rw [inner]; exact jl
  · rw [inner]; exact jr

structure Conditions (H L n : ℕ) (h : Hist) (S Z : ℕ) : Prop where
  orbit : live n h
  size : S = pref h 5
  surplus : Z = h 9-h 0
  center₀ : Center h S Z 2
  center₁ : Center (step h) S Z 1
  cap₁ : step h 0 ≤ if H=9 then 0 else 1
  cap₂ : step (step h) 0 ≤ 1
  floor₂ : H=9 → 1 ≤ step (step h) 0
  finalRank : EndRanks (step (step h)) S Z H L

theorem conditions {H L n : ℕ} {h : Hist} (v : live n h) (_bal : balanced h)
    (small : h 0 ≤ 1) (loss : H=9 → step h 0=0)
    (s : Source h) (large : hi s=H) (little : lo s=L) (total : H+L=10) :
    Conditions H L n h (pref h 5) (h 9-h 0) := by
  let f := step
  have cyc : f (f (f h))=h := v.1
  have v₁ := SmallOrbit.rotate_live v
  have v₂ := SmallOrbit.rotate_live v₁
  obtain ⟨t⟩ := source v₁
  obtain ⟨u⟩ := source v₂
  change Source (f h) at t
  change Source (f (f h)) at u
  have v₃ := SmallOrbit.rotate_live v₂
  have sum : hi s+lo s=10 := by omega
  have pair := source_pair_count s sum
  have middle := SmallMass.balanced_middle s sum
  have Z : h 9-h 0=s.k := by omega
  have N : n=2*s.ps.length+s.k := (live_width v₂).symm.trans (source_length s)
  have nt : 2*t.ps.length+t.k=n := (source_length t).symm.trans (live_width v₃)
  have nu : 2*u.ps.length+u.k=n := (source_length u).symm.trans (live_width (SmallOrbit.rotate_live v₃))
  have g1 := SmallMass.middle_growth v₁ t u
  have g2 : s.k ≤ u.k+2 := by
    have rs : ∃ r : Source (f (f (f h))), r.k=s.k := by rw [cyc]; exact ⟨s,rfl⟩
    obtain ⟨r,e⟩ := rs
    have g := SmallMass.middle_growth v₂ u r
    omega
  have c0:=center_of_source t (pref h 5) s.k 2 (by omega) (by omega)
  have c1:=center_of_source u (pref h 5) s.k 1 (by omega) (by omega)
  change Center (f (f (f h))) _ _ _ at c0
  change Center (f (f (f (f h)))) _ _ _ at c1
  rw [cyc] at c0 c1
  have b₁ : f h 0 ≤ 1 := by
    have z := (SmallOrbit.first_edge v).1
    change (2 ≤ f h 0) → f h 0 ≤ h 0 at z
    omega
  have b₂ : f (f h) 0 ≤ 1 := by
    have z := (SmallOrbit.first_edge v₁).1
    change (2 ≤ f (f h) 0) → f (f h) 0 ≤ f h 0 at z
    omega
  refine ⟨v,rfl,rfl,Z.symm ▸ c0,Z.symm ▸ c1,?_,b₂,?_,?_⟩
  · by_cases e : H=9
    · simp [e,loss e]
    · simpa [e] using b₁
  · intro nine
    obtain ⟨a,b,eq,pa,_,_⟩:=source_span s
    have lo0 : a=0 := Fin.ext (by change a.val=0; have aa:=b.isLt; omega)
    rw [lo0] at pa
    exact pa
  · rw [Z,←pair]; exact ends s H L large little

end OrbitRules
end

section
open CoverAffine SmallEnds SmallRanks
namespace CoverInputs
structure Config where
  H : ℕ
  L : ℕ
  row : Row
  S : F
  Z : F
def rowPrefix (r : Row) : ℕ → F
  | 0 => lit 0
  | n+1 => add (rowPrefix r n) (cell r n)

theorem rowPrefix_sound {x : Point} {r : Row} {h : Hist} (rep : represents x r h) {d : ℕ}
    (hd : d ≤ 10) : ev x (rowPrefix r d)=(pref h d:ℤ) := by
  induction d with
  | zero => simp [rowPrefix,pref]
  | succ d ih =>
    have lt : d < 10 := by omega
    simp only [rowPrefix,ev_add,pref,dif_pos lt,Nat.cast_add]
    rw [ih (by omega), rep ⟨d,lt⟩]
def B : F := ⟨0,1,0,0,0,0⟩
def C : F := ⟨0,0,1,0,0,0⟩
def D : F := ⟨0,0,0,1,0,0⟩
def E : F := ⟨0,0,0,0,1,0⟩
def U : F := ⟨0,0,0,0,0,1⟩
def inc (f : F) := add (lit 1) f
def mkCfg (H L : ℕ) (r : Row) (z : F) : Config := ⟨H,L,r,rowPrefix r 5,z⟩
def seven := mkCfg 7 3 [lit 0,lit 0,inc C,inc D,E,E,inc D,inc C,lit 0,U] U
def eight := mkCfg 8 2 [lit 0,inc B,inc C,D,E,E,D,inc C,inc B,U] U
def nine := mkCfg 9 1 [lit 1,inc B,C,D,E,E,D,C,inc B,inc (add E U)] (add E U)

structure Instance (cfg : Config) (x : Point) (n : ℕ) (h : Hist) : Prop where
  conditions : OrbitRules.Conditions cfg.H cfg.L n h (pref h 5) (h 9-h 0)
  start : represents x cfg.row h
  pairs : ev x cfg.S=(pref h 5:ℤ)
  surplus : ev x cfg.Z=((h 9-h 0:ℕ):ℤ)

private theorem params {H L : ℕ} {r : Row} {z : F} {x : Point} {n : ℕ} {h : Hist}
    (conds : OrbitRules.Conditions H L n h (pref h 5) (h 9-h 0))
    (rep : represents x r h) (sur : ev x z=((h 9-h 0:ℕ):ℤ)) : Instance (mkCfg H L r z) x n h :=
  ⟨conds,rep,rowPrefix_sound rep (by decide),sur⟩

theorem seven_root {n : ℕ} {h : Hist} (v : OrbitRules.live n h) (bal : OrbitRules.balanced h)
    (zero : h 0=0) (s : Source h) (H : hi s=7) (L : lo s=3) : ∃ x, Instance seven x n h := by
  have c:=OrbitRules.conditions v bal (by omega) (by omega) s H L (by decide)
  have total : hi s+lo s=10 := by omega
  have a:=absent s total 1 (by decide) (by change 1 < lo s; omega) (by change hi s < 8; omega)
  have b:=endpoint_present s total 2 (by decide) (Or.inl (by change 9-hi s=2; omega))
  have d:=endpoint_present s total 3 (by decide) (Or.inr (by change lo s=3; omega))
  obtain ⟨b1,b2,b3,b4⟩:=bal
  refine ⟨⟨0,h 2-1,h 3-1,h 4,h 9⟩,params c ?_ ?_⟩
  · intro i
    fin_cases i <;> simp [cell,retrieve,inc,C,D,E,U,ev,lit,add] <;> omega
  · simp [U,ev,zero]
theorem eight_root {n : ℕ} {h : Hist} (v : OrbitRules.live n h) (bal : OrbitRules.balanced h)
    (zero : h 0=0) (s : Source h) (H : hi s=8) (L : lo s=2) : ∃ x, Instance eight x n h := by
  have c:=OrbitRules.conditions v bal (by omega) (by omega) s H L (by decide)
  have total : hi s+lo s=10 := by omega
  have b:=endpoint_present s total 1 (by decide) (Or.inl (by change 9-hi s=1; omega))
  have d:=endpoint_present s total 2 (by decide) (Or.inr (by change lo s=2; omega))
  obtain ⟨b1,b2,b3,b4⟩:=bal
  refine ⟨⟨h 1-1,h 2-1,h 3,h 4,h 9⟩,params c ?_ ?_⟩
  · intro i
    fin_cases i <;> simp [cell,retrieve,inc,B,C,D,E,U,ev,lit,add] <;> omega
  · simp [U,ev,zero]
theorem nine_root {n : ℕ} {h : Hist} (v : OrbitRules.live n h) (bal : OrbitRules.balanced h)
    (one : h 0=1) (loss : OrbitRules.step h 0=0) (edge : h 4 ≤ h 9-1)
    (s : Source h) (H : hi s=9) (L : lo s=1) : ∃ x, Instance nine x n h := by
  have c:=OrbitRules.conditions v bal (by omega) (fun _ => loss) s H L (by decide)
  have total : hi s+lo s=10 := by omega
  have b:=endpoint_present s total 1 (by decide) (Or.inr (by change lo s=1; omega))
  have mid:=SmallMass.balanced_middle s total
  obtain ⟨b1,b2,b3,b4⟩:=bal
  refine ⟨⟨h 1-1,h 2,h 3,h 4,h 9-1-h 4⟩,params c ?_ ?_⟩
  · intro i
    fin_cases i <;> simp [cell,retrieve,inc,B,C,D,E,U,ev,lit,add] <;> omega
  · simp [E,U,ev,add]; omega

end CoverInputs
end

section
namespace CoverTransfer
open CoverAffine SmallWords OMA.S_oeis_a164735
open private KaprekarHistogram.hist KaprekarHistogram.HistPoint KaprekarHistogram.step
  KaprekarHistogram.point_backward KaprekarHistogram.preceding from OMAReductions.R_oeis_a164735_R1

abbrev Group := Pair × F
structure Plan where
  blocks : List Group
  mid : ℕ
  leftOver : F
  deriving Inhabited
def amount (bs : List Group) (f : Pair → ℕ) (d : ℕ) : F :=
  bs.foldr (fun g t => if f g.1=d then add g.2 t else t) (lit 0)
def mat (x : Point) (bs : List Group) : List Block := bs.map fun g => (g.1,(ev x g.2).toNat)
theorem ev_amount (x : Point) (bs : List Group) (f : Pair → ℕ) (d : ℕ)
    (nn : ∀ b∈bs, 0 ≤ ev x b.2) :
    ev x (amount bs f d)=(total (mat x bs) f d : ℤ) := by
  induction bs with
  | nil => simp [amount,mat,total]
  | cons b bs ih =>
    have head := nn b List.mem_cons_self
    have tail := ih (fun a ha => nn a (List.mem_cons_of_mem _ ha))
    by_cases eq : f b.1=d <;> simpa [amount,mat,total,eq,Int.toNat_of_nonneg head] using tail

def center (d m : ℕ) (z : F) := if m=d then z else lit 0
def order (p : Plan) := p.blocks.map (fun g => g.1.1) ++ [p.mid] ++ p.blocks.reverse.map (fun g => g.1.2)
def input (p : Plan) (d : ℕ) := add (add (amount p.blocks Prod.fst d) (amount p.blocks Prod.snd d))
  (center d p.mid p.leftOver)
def token (i d : ℕ) := lit (hit i d)
def output (p : Plan) (a b : Pair) (d : ℕ) :=
  sub (sub (add (add (add (add (amount p.blocks gap d) (amount p.blocks comp d))
    (center d 9 p.leftOver)) (token (10-gap a) d)) (token (gap b-1) d))
    (token (comp a) d)) (token (gap b) d)
def rowOf (f : ℕ → F) : Row := (List.range 10).map f
@[simp] theorem cell_row (f : ℕ → F) (d : Fin 10) : cell (rowOf f) d.val=f d.val := by
  simp [cell,rowOf,retrieve,d.isLt]

def rowEqual (r t : Row) : Path := (List.range 10).flatMap fun d => signEq (cell r d) (cell t d)
theorem rowEqual_sound {x : Point} {r t : Row} (hh : Holds x (rowEqual r t)) (d : Fin 10) :
    ev x (cell r d.val)=ev x (cell t d.val) := by
  apply signEq_sound
  exact fun a ha => hh a (List.mem_flatMap.mpr ⟨d.val,List.mem_range.mpr d.isLt,ha⟩)
def bounds (p : Plan) (a b : Group) : Path :=
  [sub a.2 (lit 1),sub b.2 (lit 1),p.leftOver] ++ p.blocks.map Prod.snd
def kind (p : Plan) := decide (p.mid < 10) &&
  p.blocks.all (fun g => decide (good g.1)) && decide ((order p).IsChain (· ≤ ·))
namespace FastRows
structure Counts where
  d0 : F
  d1 : F
  d2 : F
  d3 : F
  d4 : F
  d5 : F
  d6 : F
  d7 : F
  d8 : F
  d9 : F
def empty : Counts := ⟨lit 0,lit 0,lit 0,lit 0,lit 0,lit 0,lit 0,lit 0,lit 0,lit 0⟩
def lookup (a : Counts) : ℕ → F
  | 0 => a.d0
  | 1 => a.d1
  | 2 => a.d2
  | 3 => a.d3
  | 4 => a.d4
  | 5 => a.d5
  | 6 => a.d6
  | 7 => a.d7
  | 8 => a.d8
  | 9 => a.d9
  | _ => lit 0
def put (a : Counts) (v : F) : ℕ → Counts
  | 0 => {a with d0 := add v a.d0}
  | 1 => {a with d1 := add v a.d1}
  | 2 => {a with d2 := add v a.d2}
  | 3 => {a with d3 := add v a.d3}
  | 4 => {a with d4 := add v a.d4}
  | 5 => {a with d5 := add v a.d5}
  | 6 => {a with d6 := add v a.d6}
  | 7 => {a with d7 := add v a.d7}
  | 8 => {a with d8 := add v a.d8}
  | 9 => {a with d9 := add v a.d9}
  | _ => a
private theorem read_put (a : Counts) (v : F) (i d : ℕ) (hd : d < 10) :
    lookup (put a v i) d = if i=d then add v (lookup a d) else lookup a d := by
  by_cases hi : i < 10
  · interval_cases d <;> interval_cases i <;> rfl
  · obtain ⟨k,rfl⟩ : ∃ k, i=k+10 := ⟨i-10,by omega⟩
    have ne : k+10≠d := by omega
    rw [if_neg ne]
    rfl
def tally (f : Pair → ℕ) : List Group → Counts
  | [] => empty
  | g::gs => put (tally f gs) g.2 (f g.1)
private theorem read_tally (f : Pair → ℕ) (bs : List Group) (d : ℕ) (hd : d<10) :
    lookup (tally f bs) d = amount bs f d := by
  induction bs with
  | nil => interval_cases d <;> rfl
  | cons g rest ih =>
    change lookup (put (tally f rest) g.2 (f g.1)) d =
      if f g.1=d then add g.2 (amount rest f d) else amount rest f d
    rw [read_put _ _ _ _ hd,ih]
def inputs (p : Plan) : Row :=
  let low := tally Prod.fst p.blocks
  let high := tally Prod.snd p.blocks
  rowOf fun d => add (add (lookup low d) (lookup high d)) (center d p.mid p.leftOver)
theorem inputs_eq (p : Plan) : inputs p = rowOf (input p) := by
  unfold inputs rowOf
  apply List.map_congr_left
  intro d member
  have hd : d<10 := List.mem_range.mp member
  simp only [input,read_tally _ _ _ hd]
def outputs (p : Plan) (a b : Pair) : Row :=
  let main := tally gap p.blocks
  let other := tally comp p.blocks
  rowOf fun d => sub (sub (add (add (add (add (lookup main d) (lookup other d))
    (center d 9 p.leftOver)) (token (10-gap a) d)) (token (gap b-1) d))
    (token (comp a) d)) (token (gap b) d)
theorem outputs_eq (p : Plan) (a b : Pair) : outputs p a b = rowOf (output p a b) := by
  unfold outputs rowOf
  apply List.map_congr_left
  intro d member
  have hd : d<10 := List.mem_range.mp member
  simp only [output,read_tally _ _ _ hd]

end FastRows

def next (p : Plan) (path : Path) (row : Row) (w : List W) : Option Row :=
  match p.blocks.head?,p.blocks.reverse.head? with
  | some a,some b => if kind p && claims path (bounds p a b ++ rowEqual row (CoverTransfer.FastRows.inputs p)) w then
      some (CoverTransfer.FastRows.outputs p a.1 b.1) else none
  | _,_ => none

private theorem materialStep {x : Point} {y : ℕ} {row out : Row} {p : Plan} {path : Path} {w : List W}
    (done : next p path row w=some out) (hp : Holds x path)
    (rep : represents x row (observed y))
    (width : (Nat.digits 10 (kaprekar y)).length=(Nat.digits 10 y).length) :
    represents x out (observed (kaprekar y)) := by
  unfold next at done
  simp only [FastRows.inputs_eq,FastRows.outputs_eq] at done
  cases ha : p.blocks.head? with
  | none => simp [ha] at done
  | some a =>
    cases hb : p.blocks.reverse.head? with
    | none => simp [ha,hb] at done
    | some b =>
      simp only [ha,hb] at done
      by_cases test : (kind p && claims path (bounds p a b ++ rowEqual row (rowOf (input p))) w)=true
      · simp only [test,if_false,if_true,not_false_eq_true,Option.some.injEq,reduceCtorEq] at done
        subst out
        obtain ⟨shape,proof⟩:=Bool.and_eq_true_iff.mp test
        simp only [kind,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.isChain_iff_pairwise] at shape
        obtain ⟨⟨hm,hg⟩,hs⟩:=shape
        have allH:=claims_sound hp _ _ proof
        have bound : Holds x (bounds p a b) := fun q hq => allH _ (List.mem_append_left _ hq)
        have eqs : Holds x (rowEqual row (rowOf (input p))) := fun q hq => allH _ (List.mem_append_right _ hq)
        have posA:=bound _ (by simp [bounds] : sub a.2 (lit 1) ∈ _)
        have posB:=bound _ (by simp [bounds] : sub b.2 (lit 1) ∈ _)
        have posZ:=bound _ (by simp [bounds] : p.leftOver ∈ _)
        have nn (g) (gmem : g∈p.blocks) : 0 ≤ ev x g.2 :=
          bound _ (List.mem_append_right _ (List.mem_map.mpr ⟨g,gmem,rfl⟩))
        simp only [ev_sub,ev_lit] at posA posB
        let bs:=mat x p.blocks
        have hf : bs.head?=some (a.1,(ev x a.2).toNat) := by simp [bs,mat,List.head?_map,ha]
        have hl : bs.reverse.head?=some (b.1,(ev x b.2).toNat) := by
          simp [bs,mat,← List.map_reverse,List.head?_map,hb]
        have goods : ∀ t∈bs, good t.1 := by
          intro t ht
          obtain ⟨g,hg',rfl⟩:=List.mem_map.mp ht
          exact hg g hg'
        have sorted : (src bs p.mid (ev x p.leftOver).toNat).Pairwise (fun a b => a.1 ≤ b.1) := by
          apply (List.pairwise_map (R:=((· ≤ ·) : ℕ → ℕ → Prop)) (f:=Prod.fst)).mp
          simpa [src,bs,mat,labels,order,List.map_append,List.map_map,← List.map_reverse,Function.comp_def] using hs
        have cin (d m : ℕ) :
            ev x (center d m p.leftOver)=((if m=d then (ev x p.leftOver).toNat else 0 : ℕ):ℤ) := by
          by_cases e : m=d <;> simp [center,e,Int.toNat_of_nonneg posZ]
        have hin (d : Fin 10) := rowEqual_sound eqs d
        have act := scalar_step hf hl (by omega) (by omega) hm goods sorted width (fun d => by
          have dh := (rep d).symm.trans (hin d)
          simp only [cell_row,input,ev_add,ev_amount x _ _ _ nn,cin] at dh
          exact_mod_cast dh)
        intro d
        have actual:=act d
        simp only [cell_row,output,ev_sub,ev_add,ev_amount x _ _ _ nn,cin,token,ev_lit]
        dsimp only [bs] at actual
        omega
      · simp only [test,if_false,if_true,not_false_eq_true,Option.some.injEq,reduceCtorEq] at done

theorem step_sound {x : Point} {n : ℕ} {h : SmallEnds.Hist} {row out : Row} {p : Plan}
    {path : Path} {w : List W} (done : next p path row w=some out)
    (hp : Holds x path) (live : OrbitRules.live n h) (rep : represents x row h) :
    represents x out (OrbitRules.step h) := by
  obtain ⟨hw,he⟩:=KaprekarHistogram.point_backward live
  generalize e : KaprekarHistogram.preceding h=y at hw he
  obtain ⟨back,notFix,w0,w1,_⟩:=hw
  change kaprekar (kaprekar (kaprekar y))=y at back
  change kaprekar y≠y at notFix
  change numDigits y=n at w0
  change numDigits (kaprekar y)=n at w1
  have zero : kaprekar 0=0 := by decide
  have nz : y≠0 := by intro h; rw [h,zero] at notFix; exact notFix rfl
  have n1 : kaprekar y≠0 := by intro h; rw [h,zero,zero] at back; exact nz back.symm
  simp only [numDigits,if_neg nz] at w0
  simp only [numDigits,if_neg n1] at w1
  rw [←he] at rep ⊢
  change represents x out (KaprekarHistogram.step (KaprekarHistogram.hist y))
  rw [KaprekarHistogram.step_hist]
  exact materialStep done hp rep (w1.trans w0.symm)

end CoverTransfer
end

section
open CoverAffine CoverInputs CoverTransfer SmallEnds SmallRanks
namespace CoverFlow
inductive Stage | first | second | third deriving Inhabited, DecidableEq
def phase (h : Hist) : Stage → Hist
  | .first => h
  | .second => OrbitRules.step h
  | .third => OrbitRules.step (OrbitRules.step h)
def stage (first : Bool) : Stage := if first then .first else .second
def slack (first : Bool) : ℕ := if first then 2 else 1
inductive Task where
  | center (first : Bool) (r : Row)
  | wide (first : Bool) (r : Row)
  | piece (s : Stage) (r : Row)
  | afterStep (s : Stage) (r : Row)
  | outer (r : Row)
  | inner (r : Row) (a : ℕ)
  | middle (r : Row) (a i : ℕ)
  | dead

def nonpos (f : F) := sub (lit 0) f
def lower (f : F) := sub f (lit 1)
def wideGuards (cfg : Config) (r : Row) (k i : ℕ) : Path :=
  [sub (add cfg.S (lit k)) (rowPrefix r i),
   sub (rowPrefix r (i+1)) (sub (add cfg.S cfg.Z) (lit k))]
def outerGuards (cfg : Config) (r : Row) (a : ℕ) : Path :=
  [lower (cell r a),lower (cell r (a+cfg.H))] ++
  (((List.range 10).filter fun d => d<a ∨ a+cfg.H<d).map fun d => nonpos (cell r d))
def innerGuards (cfg : Config) (r : Row) (i : ℕ) : Path :=
  let j:=i+cfg.L
  let endCount:=add cfg.S cfg.Z
  [lower (sub cfg.S (rowPrefix r i)),sub (rowPrefix r (i+1)) cfg.S,
    sub endCount (rowPrefix r j),lower (sub (rowPrefix r (j+1)) endCount)]
def middleGuards (cfg : Config) (r : Row) (m : ℕ) : Path :=
  [sub cfg.S (rowPrefix r m),sub (rowPrefix r (m+1)) (add cfg.S cfg.Z)]

def choices (cfg : Config) : Task → List (Path × Task)
  | .center f r =>
    [([sub (lit (2*slack f : ℕ)) cfg.Z],.piece (stage f) r),
     ([sub cfg.Z (lit (2*slack f+1 : ℕ))],.wide f r)]
  | .wide f r => (List.range 10).map fun i => (wideGuards cfg r (slack f) i,.piece (stage f) r)
  | .afterStep .first r =>
    [([sub (lit (if cfg.H=9 then 0 else 1)) (cell r 0)],.center false r)]
  | .afterStep .second r =>
    [([sub (lit 1) (cell r 0)] ++ (if cfg.H=9 then [lower (cell r 0)] else []),.outer r)]
  | .afterStep .third r => [(rowEqual r cfg.row,.dead)]
  | .outer r => (List.range (10-cfg.H)).map fun a => (outerGuards cfg r a,.inner r a)
  | .inner r a => (List.range (cfg.H-cfg.L+1)).map fun off =>
    let i:=a+off
    (innerGuards cfg r i,.middle r a i)
  | .middle r _ i => (List.range (cfg.L+1)).map fun off =>
    (middleGuards cfg r (i+off),.piece .third r)
  | _ => []

def prefixCache (r : Row) : ℕ → F :=
  let v1 := add (lit 0) (cell r 0)
  let v2 := add v1 (cell r 1)
  let v3 := add v2 (cell r 2)
  let v4 := add v3 (cell r 3)
  let v5 := add v4 (cell r 4)
  let v6 := add v5 (cell r 5)
  let v7 := add v6 (cell r 6)
  let v8 := add v7 (cell r 7)
  let v9 := add v8 (cell r 8)
  let v10 := add v9 (cell r 9)
  fun
    | 0 => lit 0
    | 1 => v1
    | 2 => v2
    | 3 => v3
    | 4 => v4
    | 5 => v5
    | 6 => v6
    | 7 => v7
    | 8 => v8
    | 9 => v9
    | 10 => v10
    | i+11 => rowPrefix r (i+11)
theorem prefixCache_eq (r : Row) : ∀ i, prefixCache r i = rowPrefix r i
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | i+11 => rfl

def cachedChoices (cfg : Config) : Task → List (Path × Task)
  | .wide f r =>
    let pref := prefixCache r
    let k := slack f
    (List.range 10).map fun i =>
      ([sub (add cfg.S (lit k)) (pref i),sub (pref (i+1)) (sub (add cfg.S cfg.Z) (lit k))],.piece (stage f) r)
  | .inner r a =>
    let pref := prefixCache r
    let endCount := add cfg.S cfg.Z
    (List.range (cfg.H-cfg.L+1)).map fun off =>
      let i := a+off
      let j := i+cfg.L
      ([lower (sub cfg.S (pref i)),sub (pref (i+1)) cfg.S,sub endCount (pref j),lower (sub (pref (j+1)) endCount)],.middle r a i)
  | .middle r _ i =>
    let pref := prefixCache r
    (List.range (cfg.L+1)).map fun off =>
      let j := i+off
      ([sub cfg.S (pref j),sub (pref (j+1)) (add cfg.S cfg.Z)],.piece .third r)
  | t => choices cfg t
theorem cachedChoices_eq (cfg : Config) (t : Task) : cachedChoices cfg t=choices cfg t := by
  cases t <;> simp [cachedChoices,choices,wideGuards,innerGuards,middleGuards,prefixCache_eq]

def MidRanks (h : Hist) (S Z L i m : ℕ) : Prop :=
  i ≤ m ∧ m ≤ i+L ∧ pref h m ≤ S ∧ S+Z ≤ pref h (m+1)
def InnerRanks (h : Hist) (S Z H L a i : ℕ) : Prop :=
  a+H < 10 ∧ a ≤ i ∧ i+L ≤ a+H ∧ pref h i < S ∧ S ≤ pref h (i+1) ∧
    pref h (i+L) ≤ S+Z ∧ S+Z+1 ≤ pref h (i+L+1) ∧ ∃ m, MidRanks h S Z L i m
def Valid (cfg : Config) (x : Point) (h : Hist) : Task → Prop
  | .center f r => represents x r (phase h (stage f))
  | .wide f r => represents x r (phase h (stage f)) ∧ 2*slack f < h 9-h 0
  | .piece s r => represents x r (phase h s)
  | .afterStep s r => represents x r (OrbitRules.step (phase h s))
  | .outer r => represents x r (phase h .third)
  | .inner r a => represents x r (phase h .third) ∧
    ∃ i, InnerRanks (phase h .third) (pref h 5) (h 9-h 0) cfg.H cfg.L a i
  | .middle r a i => represents x r (phase h .third) ∧ a+cfg.H < 10 ∧ i+cfg.L ≤ a+cfg.H ∧
    ∃ m, MidRanks (phase h .third) (pref h 5) (h 9-h 0) cfg.L i m
  | .dead => True

private theorem eqPath {x : Point} {a b : F} (eq : ev x a=ev x b) : Holds x (signEq a b) := by
  simpa [Holds,signEq,eq]
theorem equal_of_reps {x : Point} {r t : Row} {h : Hist} (a : represents x r h) (b : represents x t h) :
    Holds x (rowEqual r t) := by
  intro q hq
  obtain ⟨d,dm,dq⟩:=List.mem_flatMap.mp hq
  have k : d < 10 := List.mem_range.mp dm
  exact eqPath ((a ⟨d,k⟩).trans (b ⟨d,k⟩).symm) q dq
private theorem fromMap {α : Type} {f : ℕ → α} {n k : ℕ} (lt : k < n) : f k ∈ (List.range n).map f :=
  List.mem_map.mpr ⟨k,List.mem_range.mpr lt,rfl⟩

theorem progress {cfg : Config} {x : Point} {n : ℕ} {h : Hist} (inst : Instance cfg x n h)
    (t : Task) (v : Valid cfg x h t) (has : choices cfg t ≠ []) :
    ∃ b∈choices cfg t, Holds x b.1 ∧ Valid cfg x h b.2 := by
  let S:=pref h 5
  let Z:=h 9-h 0
  let h₂:=phase h .third
  have es : ev x cfg.S=(S:ℤ) := inst.pairs
  have ez : ev x cfg.Z=(Z:ℤ) := inst.surplus
  cases t with
  | piece s r => contradiction
  | dead => contradiction
  | center f r =>
    by_cases small : Z ≤ 2*slack f
    · refine ⟨_,List.mem_cons_self,?_,v⟩
      simp [Holds,ez]; omega
    · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_,v,by omega⟩
      simp [Holds,ez]; omega
  | wide f r =>
    obtain ⟨rep,wide⟩:=v
    have center : OrbitRules.Center (phase h (stage f)) S Z (slack f) := by
      cases f
      · exact inst.conditions.center₁
      · exact inst.conditions.center₀
    obtain small|⟨d,l,u⟩:=center
    · exact False.elim ((Nat.not_le_of_lt wide) small)
    · refine ⟨_,fromMap (f:=fun i => (wideGuards cfg r (slack f) i,Task.piece (stage f) r)) d.isLt,?_,rep⟩
      have a:=rowPrefix_sound rep (d:=d.val) (by omega)
      have b:=rowPrefix_sound rep (d:=d.val+1) (by omega)
      simp [Holds,wideGuards,es,ez,a,b]; omega
  | afterStep s r =>
    cases s with
    | first =>
      refine ⟨_,List.mem_cons_self,?_,v⟩
      have cap:=inst.conditions.cap₁
      have rz:=v (0 : Fin 10)
      change ev x (cell r 0)=((OrbitRules.step h 0):ℤ) at rz
      by_cases e : cfg.H=9 <;> simp [Holds,e,rz] at cap ⊢ <;> omega
    | second =>
      refine ⟨_,List.mem_cons_self,?_,v⟩
      have cap:=inst.conditions.cap₂
      have floor:=inst.conditions.floor₂
      have rz:=v (0 : Fin 10)
      change ev x (cell r 0)=((OrbitRules.step (OrbitRules.step h) 0):ℤ) at rz
      by_cases e : cfg.H=9 <;> simp [Holds,lower,e,rz] at floor ⊢ <;> omega
    | third =>
      have back : OrbitRules.step (phase h .third)=h := inst.conditions.orbit.1
      change represents x r (OrbitRules.step (phase h .third)) at v
      rw [back] at v
      exact ⟨_,List.mem_cons_self,equal_of_reps v inst.start,True.intro⟩
  | outer r =>
    obtain ⟨a,i,m,hi,la,⟨b,be,ub⟩,outside,ai,ij,im,mj,il,ir,jl,jr,ml,mr⟩:=inst.conditions.finalRank
    refine ⟨_,fromMap (f:=fun a => (outerGuards cfg r a,Task.inner r a)) (k:=a.val) (by omega),?_,
      v,i,hi,ai,ij,il,ir,jl,jr,m,im,mj,ml,mr⟩
    have ra:=v a
    have rb:=v b
    rw [be] at rb
    change 0 < h₂ a at la
    change 0 < h₂ b at ub
    change ev x (cell r a.val)=(h₂ a:ℤ) at ra
    change ev x (cell r (a.val+cfg.H))=(h₂ b:ℤ) at rb
    apply holds_append
    · simp [Holds,lower,ra,rb]; omega
    · intro q hq
      obtain ⟨d,dm,rfl⟩:=List.mem_map.mp hq
      have ⟨dr,cut⟩:=List.mem_filter.mp dm
      have de : d < 10 := List.mem_range.mp dr
      have dz := outside ⟨d,de⟩ (by simpa using cut)
      have rd:=v ⟨d,de⟩
      change ev x (cell r d)=(h₂ ⟨d,de⟩:ℤ) at rd
      change h₂ ⟨d,de⟩=0 at dz
      simp [nonpos,rd,dz]
  | inner r a =>
    obtain ⟨rep,i,top,ai,ij,il,ir,jl,jr,m,im,mj,ml,mr⟩:=v
    have off : a+(i-a)=i := by omega
    have mem:=fromMap (f:=fun k => (innerGuards cfg r (a+k),Task.middle r a (a+k))) (k:=i-a)
      (by omega : i-a < cfg.H-cfg.L+1)
    rw [off] at mem
    refine ⟨_,mem,?_,rep,top,ij,m,im,mj,ml,mr⟩
    have p:=rowPrefix_sound rep (d:=i) (by omega)
    have q:=rowPrefix_sound rep (d:=i+1) (by omega)
    have s:=rowPrefix_sound rep (d:=i+cfg.L) (by omega)
    have t:=rowPrefix_sound rep (d:=i+cfg.L+1) (by omega)
    change _ < S at il; change S ≤ _ at ir
    change _ ≤ S+Z at jl; change S+Z+1 ≤ _ at jr
    simp [Holds,innerGuards,lower,es,ez,p,q,s,t]; omega
  | middle r a i =>
    obtain ⟨rep,top,ij,m,im,mj,ml,mr⟩:=v
    have off : i+(m-i)=m := by omega
    have mem:=fromMap (f:=fun k => (middleGuards cfg r (i+k),Task.piece .third r)) (k:=m-i)
      (by omega : m-i < cfg.L+1)
    rw [off] at mem
    refine ⟨_,mem,?_,rep⟩
    have p:=rowPrefix_sound rep (d:=m) (by omega)
    have q:=rowPrefix_sound rep (d:=m+1) (by omega)
    change _ ≤ S at ml; change S+Z ≤ _ at mr
    simp [Holds,middleGuards,es,ez,p,q]; omega

end CoverFlow
end

section
namespace CoverCheck
open CoverAffine CoverInputs CoverFlow CoverTransfer SmallEnds
deriving instance DecidableEq for CoverFlow.Task
structure Goal where
  path : Path
  task : Task
  deriving DecidableEq

inductive Rule
  | close (w : W)
  | cut (q : F)
  | step (p : Plan) (ws : List W)
  | short (ws : List W)
  | branch

def go (cfg : Config) (g : Goal) : Rule → Option (List Goal)
  | .close w => if entails g.path (lit (-1)) w then some [] else none
  | .cut q => some [⟨q::g.path,g.task⟩,⟨notGe q::g.path,g.task⟩]
  | .step p ws => match g.task with
    | .piece s r => (next p g.path r ws).map fun out => [⟨g.path,.afterStep s out⟩]
    | _ => none
  | .short ws => match g.task with
    | .afterStep s r => if s≠.third ∧ claims g.path (rowEqual r cfg.row) ws=true then some [] else none
    | _ => none
  | .branch =>
    let bs:=CoverFlow.cachedChoices cfg g.task
    if bs.isEmpty then none else some (bs.map fun b => ⟨b.1.reverse++g.path,b.2⟩)

def Excluded (cfg : Config) (g : Goal) := ∀ (x : Point) (n : ℕ) (h : Hist),
  Instance cfg x n h → Holds x g.path → Valid cfg x h g.task → False
def All (cfg : Config) : List Goal → Prop
  | [] => True
  | c::cs => Excluded cfg c ∧ All cfg cs
theorem all_mem {cfg : Config} {cs : List Goal} (ok : All cfg cs) {c : Goal} (mem : c∈cs) : Excluded cfg c := by
  induction cs with
  | nil => simp at mem
  | cons u us ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ok.1
    · exact ih ok.2 tail

private theorem short_impossible {cfg : Config} {x : Point} {n : ℕ} {h : Hist} {s : Stage} {r : Row}
    (inst : Instance cfg x n h) (v : Valid cfg x h (.afterStep s r)) (stageOK : s≠.third)
    (same : Holds x (rowEqual r cfg.row)) : False := by
  have eq : OrbitRules.step (phase h s)=h := by
    funext d
    have rd:=v d
    have ud:=inst.start d
    have both:=rowEqual_sound same d
    exact_mod_cast rd.symm.trans (both.trans ud)
  have fix:=inst.conditions.orbit.2.1
  have cyc : OrbitRules.step (OrbitRules.step (OrbitRules.step h))=h := inst.conditions.orbit.1
  cases s with
  | first => exact fix eq
  | second =>
    change OrbitRules.step (OrbitRules.step h)=h at eq
    exact fix ((congrArg OrbitRules.step eq).symm.trans cyc)
  | third => exact stageOK rfl

theorem go_sound {cfg : Config} {g : Goal} {rule : Rule} {bs : List Goal}
    (ok : go cfg g rule=some bs) (rest : All cfg bs) : Excluded cfg g := by
  obtain ⟨path,t⟩:=g
  intro x n h inst hp v
  cases rule with
  | close w =>
    simp only [go] at ok
    split at ok
    next hh =>
      have lower:=entails_sound hp hh
      simp at lower
    next => contradiction
  | cut q =>
    simp only [go,Option.some.injEq] at ok
    subst bs
    by_cases pos : 0 ≤ ev x q
    · exact rest.1 x n h inst (List.forall_mem_cons.mpr ⟨pos,hp⟩) v
    · apply rest.2.1 x n h inst (List.forall_mem_cons.mpr ⟨?_,hp⟩) v
      simp [notGe]; omega
  | step p ws =>
    cases t <;> simp only [go,reduceCtorEq] at ok
    case piece s r =>
      cases en : next p path r ws with
      | none => simp [en] at ok
      | some row =>
        simp [en] at ok
        subst bs
        have live : OrbitRules.live n (phase h s) := by
          cases s
          · exact inst.conditions.orbit
          · exact SmallOrbit.rotate_live inst.conditions.orbit
          · exact SmallOrbit.rotate_live (SmallOrbit.rotate_live inst.conditions.orbit)
        exact rest.1 x n h inst hp (step_sound en hp live v)
  | short ws =>
    cases t <;> simp only [go,reduceCtorEq] at ok
    case afterStep s r =>
      split at ok
      next cond => exact short_impossible inst v cond.1 (claims_sound hp _ _ cond.2)
      next => contradiction
  | branch =>
    simp only [go,CoverFlow.cachedChoices_eq] at ok
    split at ok
    next => contradiction
    next nonempty =>
      simp only [Option.some.injEq] at ok
      subst bs
      obtain ⟨b,mem,guard,wf⟩:=progress inst t v (by intro e; simp [e] at nonempty)
      exact all_mem rest (List.mem_map.mpr ⟨b,mem,rfl⟩) x n h inst (holds_append (fun f hf => guard f (List.mem_reverse.mp hf)) hp) wf

theorem all_append {cfg : Config} (a b : List Goal) : All cfg (a++b) ↔ All cfg a ∧ All cfg b := by
  induction a with
  | nil => simp [All]
  | cons c cs ih => simp only [List.cons_append,All,ih,and_assoc]
def rootGoal (cfg : Config) : Goal := ⟨[],.center true cfg.row⟩
theorem root_sound {cfg : Config} (ok : Excluded cfg (rootGoal cfg)) {x n h} (v : Instance cfg x n h) : False :=
  ok x n h v (by simp [rootGoal,Holds]) v.start

end CoverCheck
end

section
namespace CoverCompact
open CoverAffine CoverTransfer CoverFlow CoverCheck CoverInputs

/- These calculations only propose nonnegative multipliers. The checked
    inequality in CoverAffine.entails is the authority for every result. -/
def dot (a b : F) : ℤ := a.k*b.k+a.b*b.b+a.c*b.c+a.d*b.d+a.e*b.e+a.z*b.z
def minusF (a : F) : F := ⟨-a.k,-a.b,-a.c,-a.d,-a.e,-a.z⟩
def updateRow (p d t : ℤ) (a b : F) : F := ⟨(p*a.k+t*b.k)/d,(p*a.b+t*b.b)/d,
  (p*a.c+t*b.c)/d,(p*a.d+t*b.d)/d,(p*a.e+t*b.e)/d,(p*a.z+t*b.z)/d⟩
def entering (r : F) : ℕ → List F → Option (ℕ×F)
  | _,[] => none
  | i,c::cs => if dot r c < 0 then some (i,c) else entering r (i+1) cs
end CoverCompact

namespace CoverFast
open CoverAffine CoverCompact CoverInputs

/- A one-premise lower bound is common after a digit-count comparison.
   Every proposed pair below is still tested by CoverAffine.entails. -/
def dividesAt (q p : ℤ) (best : ℤ × ℤ) : ℤ × ℤ :=
  if q < 0 && p < 0 && best.1 * (-p) < (-q) * best.2 then (-q,-p) else best

def ratio (q p : F) : ℤ × ℤ :=
  dividesAt q.z p.z (dividesAt q.e p.e (dividesAt q.d p.d
    (dividesAt q.c p.c (dividesAt q.b p.b (dividesAt q.k p.k (0,1))))))

def compatible (q p : F) : Bool := (q.k >= 0 || p.k < 0) && (q.b >= 0 || p.b < 0) &&
  (q.c >= 0 || p.c < 0) && (q.d >= 0 || p.d < 0) && (q.e >= 0 || p.e < 0) &&
  (q.z >= 0 || p.z < 0)

def testSingle (q p : F) : Option (ℕ × ℕ) :=
  if compatible q p then
    let (a,b) := ratio q p
    if b*q.k >= a*p.k && b*q.b >= a*p.b && b*q.c >= a*p.c &&
       b*q.d >= a*p.d && b*q.e >= a*p.e && b*q.z >= a*p.z
    then some (b.toNat,a.toNat) else none
  else none

def testImpossible (p : F) : Option (ℕ × ℕ) :=
  if p.k < 0 && p.b <= 0 && p.c <= 0 && p.d <= 0 && p.e <= 0 && p.z <= 0
  then some ((-p.k).toNat,1) else none

def single (test : F → Option (ℕ × ℕ)) : ℕ → Path → Option W
  | _,[] => none
  | n,p::ps => match test p with
    | some (b,a) => some (b,[(n,a)])
    | none => single test (n+1) ps

def incompatible (a b : F) : Bool :=
  a.k+b.k < 0 && a.b+b.b <= 0 && a.c+b.c <= 0 && a.d+b.d <= 0 &&
  a.e+b.e <= 0 && a.z+b.z <= 0

def partner (a : F) : ℕ → Path → Option ℕ
  | _,[] => none
  | n,b::bs => if incompatible a b then some n else partner a (n+1) bs

def paired : ℕ → ℕ → Path → Option W
  | fuel+1,n,a::rest => match partner a (n+1) rest with
    | some i => some (1,[(n,1),(i,1)])
    | none => paired fuel (n+1) rest
  | _,_,_ => none

/- The first six columns are coordinate vectors, so their dot products are
   the six entries of a row. Subsequent columns keep their usual order. -/
def firstUnit (r : F) : Option (ℕ × F) :=
  if r.k < 0 then some (0,lit 1) else if r.b < 0 then some (1,B) else
  if r.c < 0 then some (2,C) else if r.d < 0 then some (3,D) else
  if r.e < 0 then some (4,E) else if r.z < 0 then some (5,U) else none

structure ActiveRow where
  key : ℕ
  coeff : F
  rhs : ℤ

def startRows (q : F) : List ActiveRow :=
  [⟨0,lit 1,q.k⟩,⟨1,B,q.b⟩,⟨2,C,q.c⟩,⟨3,D,q.d⟩,⟨4,E,q.e⟩,⟨5,U,q.z⟩]

def colEntry (r : F) (k : ℕ) (col : F) : ℤ :=
  if 6 <= k then dot r col else match k with
    | 0 => r.k | 1 => r.b | 2 => r.c | 3 => r.d | 4 => r.e | _ => r.z

def selectRow (rs : List ActiveRow) : Option ActiveRow :=
  rs.foldl (fun best r => match best with
    | none => if r.rhs < 0 then some r else none
    | some b => if r.key < b.key && r.rhs < 0 then some r else best) none

def moveRow (leave : ActiveRow) (k : ℕ) (col : F) (p det : ℤ) (r : ActiveRow) : ActiveRow :=
  if r.key=leave.key then ⟨k,minusF leave.coeff,-leave.rhs⟩ else
    let t:=colEntry r.coeff k col
    if t=0 && p=det then r else
    let adjusted : ActiveRow := ⟨r.key,updateRow p det t r.coeff leave.coeff,(p*r.rhs+t*leave.rhs)/det⟩
    if p=1 && det=1 then
      if t=1 then ⟨r.key,add r.coeff leave.coeff,r.rhs+leave.rhs⟩ else
      if t= -1 then ⟨r.key,sub r.coeff leave.coeff,r.rhs-leave.rhs⟩ else adjusted
    else adjusted

def weights (det : ℤ) (rs : List ActiveRow) : W :=
  (det.toNat,rs.filterMap fun r =>
    if r.key<6 || r.rhs=0 then none else some (r.key-6,r.rhs.toNat))

def fastPivots (rev : Path) : ℕ → ℤ → List ActiveRow → W
  | 0,_,_ => (0,[])
  | fuel+1,det,rs => match selectRow rs with
    | none => weights det rs
    | some r =>
      let basis := match firstUnit r.coeff with
        | some pair => some pair
        | none => entering r.coeff 6 rev
      match basis with
      | none => (0,[])
      | some (k,col) =>
        let p:= -(colEntry r.coeff k col)
        fastPivots rev fuel p (rs.map (moveRow r k col p det))

def solve (path : Path) (q : F) : W :=
  let closing := decide (q=lit (-1))
  let check := if closing then testImpossible else testSingle q
  match single check 0 path with
  | some w => w
  | none =>
    match (if closing then paired 4 0 path else none) with
    | some w => w
    | none => fastPivots path 22 1 (startRows q)

def quickClose (path : Path) : W :=
  match single testImpossible 0 (path.take 4) with
  | some w => w
  | none =>
    match path with
    | a::_::c::_ =>
      if incompatible a c then (1,[(0,1),(2,1)]) else
        (paired 4 0 path).getD (solve path (lit (-1)))
    | _ => solve path (lit (-1))

end CoverFast

namespace CoverCompact
open CoverAffine CoverTransfer CoverFlow CoverCheck CoverInputs
def lower (a b : F) : Bool :=
  a.k ≤ b.k && a.b ≤ b.b && a.c ≤ b.c && a.d ≤ b.d && a.e ≤ b.e && a.z ≤ b.z
def prior (q : F) : List (F × W) → Option W
  | [] => none
  | (a,w)::xs => if lower a q then some w else prior q xs
def proposals (path : Path) : List (F × W) → Path → List W
  | _,[] => []
  | found,q::qs =>
    if positive q then proposals path found qs else
    match prior q found with
    | some w => w :: proposals path found qs
    | none =>
      let w := CoverFast.solve path q
      w :: proposals path ((q,w)::found) qs
def propose (path qs : Path) : List W := proposals path [] qs

private def shapeAt (i : ℕ) : ℕ :=
  let bank : ℕ := match i/8 with
    | 0 => 0x4108420004410840000041080001042100001104200042108400000210800008421
    | 1 => 0x82108420088210840000021100010844100021104200000110401084210800008441
    | 2 => 0x110820000410880000461080011082100002088200004208401088210800008422
    | 3 => 0x328860004221040008421100011044100000184200084108400104220800000841
    | 4 => 0x44108820084220840008c61080000082200021184400046108400000221000000461
    | 5 => 0x118440000030880008461080000184300043104200842110400004411000208821
    | 6 => 0x42110820000681900000061180000844200003084400000108c0000c210842108421
    | 7 => 0x430842000c6510c0208441080211082100002188200006118800000a21800208442
    | 8 => 0x21842000042104000044210000104610000108c2010c4508401104410804208421
    | 9 => 0x3088400000310c00084230800110c210002310420000c218c00000231004308421
    | 10 => 0x8c60004430880000043080010902100422184420842108401184210800308421
    | 11 => 0x188200084510c0218821080021082100002184400082210400004620800008c61
    | 12 => 0x108c40000c230c0009021080611042100423084200000711000001442802210421
    | 13 => 0x110c2000c2108800010e2200031102300001308600006110401088220804208441
    | 14 => 0x88210842010441084011844108003084620000210c600082208800104211002318421
    | 15 => 0x46108820008411040000c410800208c21000020884000c2210800084630800020861
    | 16 => 0x408440000811042208441080001144300421204400084108800004621042208421
    | 17 => 0x6110420084830840000c4308002084610002308821084410840018461100000a044
    | 18 => 0xc21184400006610c0020481100010844200000084a00000208c00004850800009021
    | 19 => 0x3084600006310c00098411000011021004240842010c420840028ca21800310863
    | 20 => 0x443084200042508400088420802208c220000108460000c118c0010c221000011821
    | 21 => 0x86218420000c210c0001481180000086300042084601842108400104620804108841
    | 22 => 0x420c6000022204031842108000084810844108823088210840108c410844108441
    | 23 => 0x12044000c221880000c2218003084420000208c400006308800004a11800018c23
    | 24 => 0x48ca0000a510c00184231800000481000050884000cc218c030846108006108c3
    | 25 => 0x462104200008120400188410800018c2100441108200846110402084610800108c41
    | 26 => 0x3090400082108c0010842080000844300002308600004108c00088211000208823
    | 27 => 0x2844000042184001842308002188410006118420004812040009022080041a064
    | 28 => 0x220460000e2210000984210005090420000228420008c20840108421100031a064
    | 29 => 0x1848000c61188410848110001108220000208ca0000ca19400010811800610c63
    | 30 => 0x431882001021204011882408021108410046208420008430840020424100000a064
    | 31 => 0x21208020842208001188410044128420004840840010c220800018c41
    | _ => 0
  (bank >>> (35*(i%8))) % 34359738368
private def weightAt (i : ℕ) : ℕ :=
  let bank : ℕ := match i/8 with
    | 0 => 0x2c4000000842000000510000001084000034c2c000042108000001438000004210000002c700000084200000048a000001084000030b2800004210800000123000000421
    | 1 => 0x283000000842000000488000001084000000c18000002108000001c400000042100000020400000084200001c698000021084000000c1c00000210800000143000000421
    | 2 => 0x17513000011042000000608000001084000000c14000002108000001e400000042100000030a000000842000000590000001084000000a1400000210800000184000000421
    | 3 => 0x389000000842000000718000001084000061550000044108000000e200000042100000020500000084200000069000000108400000102400000210800005944800008421
    | 4 => 0x3cb000000842000000586000001084000000f24000002108000061240000084210000002c500000084200000068c00000108400003ce34000042108000001e5000000421
    | 5 => 0x28400000084200001640e000021084000000b240000021080000016300000042100000038700000084200002079c00002108400006975800004410800000185800000421
    | 6 => 0x164d200001104200002281e000021084000034a24000042108000001a480000042100000040b00000084200000040e000001084000000e28000002108000001a5800000421
    | 7 => 0x40f00000084200000092000000108400000113c0000021080000010100000042100000030900000084200000079a00000108400000081800000210800000181800000421
    | 8 => 0xd2c900001084200000051200000108400000080c00000210800000268800000421000000282000000842000000584000001084000034100000042108000001a3800000421
    | 9 => 0xc040000010842000000810000001084000000f1c0000021080000012180000042100000e04000001084200000081400000108400000112c0000021080000caca800008821
    | 10 => 0x1c500000084200001e616000021084000000d140000021080000012380000042100000044a00000084200000048400000108400000070c00000210800007165000008421
    | 11 => 0x38300000084200001438c0000210840000012340000021080000004000000144300000038600000084200000070a000001084000001038000002108000001e2800000421
    | 12 => 0x40400000084200001e696000021084000000c080000021080000022600000042100000f040000010842000016080000021084000000b28000002108000001c5800000421
    | 13 => 0x1c2000000842000000806000001084000000e10000002108000079a500000842100000c24600001084200000079c000002084000000f38000002108000001a2000000421
    | 14 => 0x40a00000088200001648a000021084000038c280000821080000aa4880000882100038d2ca00021084200000091600000108400000155000000210800000246000000421
    | 15 => 0x2480000008420000009a400000108400000122400000210800000020000002885000000241000000842000000698000001084000001034000002108000001e2000000421
    | _ => 0
  (bank >>> (71*(i%8))) % 2361183241434822606848

private def gammaRead (v : ℕ) : ℕ × ℕ :=
  let k := (v ^^^ (v+1)).log2
  let p := 2^k
  (p + ((v >>> (k+1)) % p) - 1, v >>> (2*k+1))
private def expandWeights : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0,_,_ => []
  | k+1,m,s => if m=0 then [] else (s%64,m%32)::expandWeights k (m/32) (s/64)
private def rawShape : ℕ → ℕ → ℕ × ℕ
  | 0,v => (0,v)
  | k+1,v =>
    let (i,b) := gammaRead v
    let (high,r) := rawShape k b
    (i+1+32*high,r)
private def deltas : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,_,v => (0,v)
  | k+1,i,v =>
    let (a,b) := gammaRead v
    let j := i+a
    let (high,r) := deltas k (j+1) b
    (j+64*high,r)
private def narrow : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | k+1,p,v => v%p+64*narrow k p (v/p)
def readWeight (v : ℕ) : W × ℕ :=
  let (i,b) := gammaRead (v/2)
  if v%2=0 then
    let u := weightAt i
    ((u%32,expandWeights 6 ((u%34359738368)/32) (u >>> 35)),b)
  else
    let (sh,r) := if i=255 then rawShape (b%8+3) (b/8) else (shapeAt i,b)
    let m := sh/32
    let k := m.log2/5+1
    let mode := r%4
    let (positions,rest) := if mode=0 then deltas k 0 (r/4) else
      let bits := mode+3
      (narrow k (2^bits) (r/4),r >>> (2+k*bits))
    ((sh%32,expandWeights 6 m positions),rest)
def directBounds (path : Path) (len : ℕ) : ℕ → Path → List W
  | _,[] => []
  | bits,q::qs =>
    if positive q then directBounds path len bits qs else
    if bits≤1 || bits%2=0 then
      let w := (CoverFast.single (CoverFast.testSingle q) 0 path).getD (0,[])
      w :: directBounds path len (bits/2) qs
    else
      let (w,b) := readWeight (bits/2)
      (w.1,w.2.map fun (i,m) => (len-1-i,m)) :: directBounds path len b qs

def buildPlan : ℕ → ℕ → ℕ → ℕ → Row → List Group → Plan
  | 0,_,i,_,r,bs => ⟨bs.reverse,i,cell r i⟩
  | k+1,code,i,j,r,bs =>
    let op:=code%4
    let rest:=code/4
    if op=0 then buildPlan k rest (i+1) j r bs else
    if op=1 then buildPlan k rest i (j-1) r bs else
    if op=2 then
      let amt:=cell r i
      buildPlan k rest (i+1) j (r.set j (sub (cell r j) amt)) (((i,j),amt)::bs)
    else
      let amt:=cell r j
      buildPlan k rest i (j-1) (r.set i (sub (cell r i) amt)) (((i,j),amt)::bs)

inductive Tag | close | cut (q : F) | take (code : ℕ) | described (code data : ℕ) | short | branch | guided (w : W)
def tagged (cfg : Config) (g : Goal) : Tag → Rule
  | .close => .close (CoverFast.quickClose g.path)
  | .guided w =>
    let n := g.path.length
    .close (w.1,w.2.map fun t => (n-1-t.1,t.2))
  | .cut q => .cut q
  | .take code => match g.task with
    | .piece _ r =>
      let p:=buildPlan 9 code 0 9 r []
      let a:=p.blocks.headD default
      let b:=p.blocks.reverse.headD default
      .step p (propose g.path (bounds p a b ++ rowEqual r (CoverTransfer.FastRows.inputs p)))
    | _ => .branch
  | .described code data => match g.task with
    | .piece _ r =>
      let p:=buildPlan 9 code 0 9 r []
      let a:=p.blocks.headD default
      let b:=p.blocks.reverse.headD default
      .step p (directBounds g.path g.path.length data (bounds p a b ++ rowEqual r (CoverTransfer.FastRows.inputs p)))
    | _ => .branch
  | .short => match g.task with
    | .afterStep _ r => .short (propose g.path (rowEqual r cfg.row))
    | _ => .branch
  | .branch => .branch
def replay (cfg : Config) : List Tag → List Goal → Option (List Goal)
  | [],gs => some gs
  | _::_,[] => none
  | t::ts,g::gs => (go cfg g (tagged cfg g t)).bind fun bs => replay cfg ts (bs++gs)
theorem replay_sound {cfg : Config} (ts : List Tag) (gs : List Goal) {out : List Goal}
    (exec : replay cfg ts gs=some out) (ends : All cfg out) : All cfg gs := by
  induction ts generalizing gs with
  | nil =>
    simp only [replay,Option.some.injEq] at exec
    exact exec ▸ ends
  | cons t ts ih =>
    cases gs with
    | nil => simp [replay] at exec
    | cons g gs =>
      cases step : go cfg g (tagged cfg g t) with
      | none => simp [replay,step] at exec
      | some bs =>
        simp only [replay,step,Option.bind_some] at exec
        have ok:=(all_append bs gs).mp (ih _ exec)
        exact ⟨go_sound step ok.1,ok.2⟩
theorem block_compact {cfg : Config} {g : Goal} {ts : List Tag} {out : List Goal}
    (ok : replay cfg ts [g]=some out) (ends : All cfg out) : Excluded cfg g :=
  (replay_sound ts [g] ok ends).1

end CoverCompact
end

section
namespace CoverCodec
open CoverCompact CoverTransfer CoverFlow CoverCheck CoverAffine CoverInputs
def signed (n : ℕ) : ℤ := if n%2=0 then (n/2:ℕ) else -((n/2+1:ℕ):ℤ)
def cutForm (v : ℕ) : F := ⟨signed (v%32),signed (v/32%16),signed (v/512%16),
  signed (v/8192%16),signed (v/131072%16),signed (v/2097152%32)⟩
private def coefficientWord (shape : ℕ) : ℕ := (0x111211012211013121022112000133000123000132021121001141112111031211121121013112000011013311002311022111000113011311013111121111000013001231023211011212000212001321211111023251002211000232012121000221011221000021001311001131002321011122002112111111011112001331011121012112001122000131000122001212000012001221011211021111012111000211001112000112002111001121001211000121011111001111000111 / 2^(24*(shape%64))) % 16777216
private def indexed : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0,_,_ => []
  | fuel+1,c,p => if c=0 then [] else (p%64,c%16)::indexed fuel (c/16) (p/64)
def firstTag (v : ℕ) : Tag :=
  if v%2=0 then .close else if v%4=1 then .branch else if v%8=3 then .take (v/8%262144)
  else if v%16=7 then .cut (cutForm (v/16)) else if v%32=15 then .short
  else .guided (1,indexed 6 (coefficientWord (v/32)) (v/2048))
def pop (v : ℕ) :=
  if v%2=0 then v/2 else if v%4=1 then v/4 else if v%8=3 then v/2097152
  else if v%16=7 then v/1073741824 else if v%32=15 then v/32
  else (v/2048) / 64^((coefficientWord (v/32)).log2/4+1)
def decode : ℕ → ℕ → List Tag
  | 0,_ => []
  | n+1,v => firstTag v :: decode n (pop v)
def forecast (cfg : Config) (g : Goal) : Tag → List Goal
  | .branch => (choices cfg g.task).map fun b => ⟨b.1.reverse ++ g.path,b.2⟩
  | .cut q => [⟨q::g.path,g.task⟩,⟨notGe q::g.path,g.task⟩]
  | .take code | .described code _ =>
    match g.task with
    | .piece s r =>
      let p:=buildPlan 9 code 0 9 r []
      let out:=CoverTransfer.FastRows.outputs p (p.blocks.headD default).1 (p.blocks.reverse.headD default).1
      [⟨g.path,.afterStep s out⟩]
    | _ => []
  | _ => []
def child (cfg : Config) (g : Goal) (op k : ℕ) : Goal :=
  (forecast cfg g (firstTag op))[k]?.getD ⟨[],.dead⟩
end CoverCodec

namespace CoverCodec
open CoverCompact CoverTransfer CoverFlow CoverCheck CoverAffine CoverInputs
/- Pack the final child directly to keep the public certificate within its file limit. -/
def Children (cfg : Config) : List Goal → Prop
  | [] => True
  | [g] => Excluded cfg g
  | g::b::bs => Excluded cfg g ∧ Children cfg (b::bs)
private theorem all_children {cfg : Config} : ∀ gs, Children cfg gs → All cfg gs
  | [],_ => True.intro
  | [_],h => ⟨h,True.intro⟩
  | _::b::bs,h => ⟨h.1,all_children (b::bs) h.2⟩
/- Each leaf runs a short list of checked instructions. -/
theorem leaf {cfg : Config} {g : Goal} (n data : ℕ)
    (ok : replay cfg (decode n data) [g]=some [] := by decide +kernel) : Excluded cfg g :=
  block_compact ok True.intro
private def cutAt (i : ℕ) : ℕ :=
  let bank : ℕ := match i/8 with
    | 0 => 0x80100024001009000000004100100044200000081000040001
    | 1 => 0x8108402000108000488002300081004000010081008402001
    | 2 => 0x9000422000200080c422001110008c0200421108004020401
    | 3 => 0x190000880021001000c04002501810008022032008804000240
    | 4 => 0x1004402203110808c442021010010c4402010088100022042
    | 5 => 0x100080c42000200801100002411108804060042110080c442205
    | 6 => 0x8900024000322000944400250082090028020010000c060402
    | 7 => 0x110880c06420120800840024011000804442000200008c820020
    | _ => 0
  (bank >>> (26*(i%8))) % 67108864
private def planAt (i : ℕ) : ℕ :=
  let bank : ℕ := match i/8 with
    | 0 => 0x6be61afb8bb6bafaf2bbeb9ad986bb62eeee
    | 1 => 0x6bbb2daeebebb9adb8bbb99adac6ebe1aef8
    | 2 => 0x66b62eedabebe9afae66be1aeeebbbcadaf2
    | 3 => 0x6eb69baeebeb69afacbb6b2eda66b6b999b8
    | 4 => 0x6ebeaeeecb6b6999986e6e1baf26eb61aeda
    | 5 => 0xbbeb1bbb8b66baf9aeb6b4aeed8abebaaf9a
    | 6 => 0x66b6bbaeeeeb6aeed2bbee199ac66ee19aee
    | 7 => 0xeebe1b99866bcaed98abee2f9babbe6af6ae
    | _ => 0
  (bank >>> (18*(i%8))) % 262144

private def frequent (table : ℕ → ℕ) (width v : ℕ) : ℕ × ℕ :=
  if v%2=0 then (table (v/2%64),v/128) else ((v/2)%2^width,v >>> (width+1))
def readOp (v : ℕ) : Tag × ℕ :=
  if v%2=0 then (.close,v/2) else if v%4=1 then (.branch,v/4)
  else if v%8=3 then
    let (code,b) := frequent planAt 18 (v/8)
    if b%2=0 then (.take code,b/2) else
      let k := b/2%1024
      (.described code ((b/2048)%2^k), b >>> (11+k))
  else if v%16=7 then
    let (code,b) := frequent cutAt 26 (v/16)
    (.cut (cutForm code),b)
  else if v%32=15 then (.short,v/32) else
    let (w,b) := readWeight (v/32)
    (.guided w,b)
def directTags : ℕ → ℕ → List Tag
  | 0,_ => []
  | k+1,v =>
    let (t,b) := readOp v
    t :: directTags k b
theorem certified {cfg : Config} {g : Goal} (n v : ℕ)
    (ok : replay cfg (directTags n v) [g]=some [] := by decide +kernel) : Excluded cfg g :=
  block_compact ok True.intro

theorem closed {cfg : Config} {g : Goal}
    (ok : replay cfg (decode 1 0) [g]=some [] := by decide +kernel) : Excluded cfg g :=
  block_compact ok True.intro

def agrees (cfg : Config) (g : Goal) : Tag → Bool
  | .cut _ => true
  | .branch => !(choices cfg g.task).isEmpty
  | t => decide (go cfg g (tagged cfg g t)=some (forecast cfg g t))

private theorem agree_sound {cfg : Config} {g : Goal} {t : Tag}
    (ok : agrees cfg g t=true) : go cfg g (tagged cfg g t)=some (forecast cfg g t) := by
  cases t with
  | cut q => rfl
  | branch =>
    have hn : (choices cfg g.task).isEmpty=false := by simpa [agrees] using ok
    simp [tagged,go,forecast,CoverFlow.cachedChoices_eq,hn]
  | close => exact of_decide_eq_true ok
  | take n => exact of_decide_eq_true ok
  | described n data => exact of_decide_eq_true ok
  | short => exact of_decide_eq_true ok
  | guided w => exact of_decide_eq_true ok

theorem fork {cfg : Config} {g : Goal} (word : ℕ)
    (children : Children cfg (forecast cfg g (firstTag word)))
    (ok : agrees cfg g (firstTag word)=true := by decide +kernel) :
    Excluded cfg g := go_sound (agree_sound ok) (all_children _ children)
end CoverCodec
end

section
open CoverAffine CoverCheck CoverFlow CoverInputs CoverCompact CoverCodec

structure CertifiedGoal (cfg : Config) where
  goal : Goal
  valid : Excluded cfg goal
namespace CompactBranch7
private def cf0 : F := ⟨4,0,0,0,0,-1⟩
private def cf1 : F := ⟨-1,0,0,0,0,1⟩
private def cf2 : F := ⟨-1,0,-1,0,0,1⟩
private def cf3 : F := ⟨-2,0,-1,0,0,1⟩
private def cf4 : F := ⟨-2,0,-1,-1,0,1⟩
private def cf5 : F := ⟨1,0,1,1,0,-1⟩
private def cf6 : F := ⟨1,0,1,0,0,-1⟩
private def cf7 : F := ⟨0,0,1,0,0,-1⟩
private def cf8 : F := ⟨-1,0,0,-1,0,1⟩
private def cf9 : F := ⟨0,0,0,1,0,-1⟩
private def cf10 : F := ⟨0,0,0,0,0,-1⟩
private def cf11 : F := ⟨-5,0,0,0,0,1⟩
private def cf12 : F := ⟨4,0,1,1,1,0⟩
private def cf13 : F := ⟨0,0,-1,-1,-1,-1⟩
private def cf14 : F := ⟨1,0,0,-1,-1,-1⟩
private def cf15 : F := ⟨3,0,0,1,1,0⟩
private def cf16 : F := ⟨2,0,0,0,-1,-1⟩
private def cf17 : F := ⟨2,0,0,0,1,0⟩
private def cf18 : F := ⟨2,0,0,0,0,-1⟩
private def cf19 : F := ⟨2,0,0,0,0,0⟩
private def cf20 : F := ⟨2,0,0,0,1,-1⟩
private def cf21 : F := ⟨2,0,0,0,-1,0⟩
private def cf22 : F := ⟨3,0,0,1,1,-1⟩
private def cf23 : F := ⟨1,0,0,-1,-1,0⟩
private def cf24 : F := ⟨4,0,1,1,1,-1⟩
private def cf25 : F := ⟨0,0,-1,-1,-1,0⟩
private def g0 := rootGoal seven
private def g1 : Goal := ⟨[cf0],.piece .first seven.row⟩
private def g2 : Goal := ⟨[cf1,cf0],.piece .first seven.row⟩
private def g3 : Goal := ⟨[cf2,cf1,cf0],.piece .first seven.row⟩
private def g4 : Goal := ⟨[cf3,cf2,cf1,cf0],.piece .first seven.row⟩
private def g5 : Goal := ⟨[cf4,cf3,cf2,cf1,cf0],.piece .first seven.row⟩
private def g6 : Goal := ⟨[cf5,cf3,cf2,cf1,cf0],.piece .first seven.row⟩
private def g7 : Goal := ⟨[cf6,cf2,cf1,cf0],.piece .first seven.row⟩
private def g8 : Goal := ⟨[cf7,cf1,cf0],.piece .first seven.row⟩
private def g9 : Goal := ⟨[cf8,cf7,cf1,cf0],.piece .first seven.row⟩
private def g10 : Goal := ⟨[cf9,cf7,cf1,cf0],.piece .first seven.row⟩
private def g11 : Goal := ⟨[cf10,cf0],.piece .first seven.row⟩
private def g12 : Goal := ⟨[cf11],.wide true seven.row⟩
private def g13 : Goal := ⟨[cf13,cf12,cf11],.piece .first seven.row⟩
private def g14 : Goal := ⟨[cf13,cf12,cf11],.piece .first seven.row⟩
private def g15 : Goal := ⟨[cf14,cf12,cf11],.piece .first seven.row⟩
private def g16 : Goal := ⟨[cf16,cf15,cf11],.piece .first seven.row⟩
private def g17 : Goal := ⟨[cf18,cf17,cf11],.piece .first seven.row⟩
private def g18 : Goal := ⟨[cf20,cf19,cf11],.piece .first seven.row⟩
private def g19 : Goal := ⟨[cf2,cf20,cf19,cf11],.piece .first seven.row⟩
private def g20 : Goal := ⟨[cf3,cf2,cf20,cf19,cf11],.piece .first seven.row⟩
private def g21 : Goal := ⟨[cf6,cf2,cf20,cf19,cf11],.piece .first seven.row⟩
private def g22 : Goal := ⟨[cf7,cf20,cf19,cf11],.piece .first seven.row⟩
private def g23 : Goal := ⟨[cf22,cf21,cf11],.piece .first seven.row⟩
private def g24 : Goal := ⟨[cf24,cf23,cf11],.piece .first seven.row⟩
private def g25 : Goal := ⟨[cf24,cf25,cf11],.piece .first seven.row⟩
private def g26 : Goal := ⟨[cf12,cf25,cf11],.piece .first seven.row⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k5 : CertifiedGoal seven := ⟨g5,(fork 0x400017 ⟨(fork 0x4022057 ⟨(certified 221 0xa9af8ac2a6baeb0a9ae6ac2a6bbab0bf7a7bd257e805d9adaac822201b904000372080002fb1cdb65f84abde82c054d39161534f45848880373b197e129b7a0b05b8ff6997e065c0fff4325ff095dbd059a708e014d7a1585abdfe861f9707001dd9bc2b0108016ee65bfe12b67a0b1b2c97fca9cdfe16e07ffa992ff84a99e82c024002b85b617fc18737fb6597e12ae7a0b108800eea1c004ab5a82c6d2dff0bed75ed33d8fac7d6d33c146cca45812996a0b0068701ff82552d41609c9380096b13c389f56185f96a82c422205b88444077),(certified 271 0xa42d8ac290baeb0a42e6ac290bbab00a201ae0144045c042207b8085216c561485d7585a6b189ac64d63036a173560144045c042207baaf5a0b0045213d160335a27f35a27e1177088f5c22c02ca13916a6d682c0505b2561416d95810440f76efb77c99ac0ff8496b23feaed682c0266b03fe136ac8ffaab5a0b0191012e0122015c024404b80b55fb5d00e42d92b0a0b6cac042005bcdf9be49ab01ff849ab2fead9682c05a9d81f17a0bd17a1dc2f42b0a0bf0ac63cdf9be49ab01ff8690d603ff17708b135673f10d673f26ace7e06885a136a99682c024002b82befcdf9bfb08bf090d647fd572d05802282e58b2ea34fc4505ad1619dbbeddf356b03fe1246b23fea69682c01acb2fe12b2c8ffaaa5a0b6cf81c13927)⟩),(certified 123 0x2c9e93da663a6630de17a158593d27a4f44f42e85f856002101de5efcbdf26ac0ff84d58fd5a850580b0eaa653f54ca7e1d0eaa653f27a3650992b97bf2f7c9ab03fe1c945f8bee8d582ffba6ac17fddee8ad0b426d528505ae707b0bfead95ffa4cbf8095385058266732bff659e7e4505ac164cb0e5fc45a7405d0960b0019006e0252c14160025141416203103dc406205b880440b7)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k6 : CertifiedGoal seven := ⟨g6,(fork 0x4020017 ⟨(fork 0x400017 ⟨(certified 357 0x2871f85bdf46806e0f05b9a6cac2c68d01b83c13669aeb0bfb758d018e17c1a6699ab13ce43ff58d1a07edbfdff06b9a6eac028002b805000970108016e15b5795856d5dd615b56d5856d5f560140015c028004b808400b70217506b07a0a534be0eb34d958583d07a14a697c19e69aeb0b2e630b233783d0a534be14734cd5805000970108016eab6782ccb75f85a7721d602383c19e6968b0ada9e2c0859df6e0d60b534be0f334b45a999e0b1b2ebf0a6bb4ac2f4d3825723e082a9e216b30891012e15e985086120200dc082005b92b981ff0487323feae6782c4db1f85ee3abf4d38cc3970b38c0cc38dbfc72d6614d6c95800040170a10c2999b2b0190802e032000dc95cc0ff82153724daa99e0b019000ae29c024002b80a9a6cac2a69aeb0be5fb0647006b85f07d9a66ac4fb8cbffd534dd5904000372080002fb1f5cd7e047432feabe782c054d2d17ce6bf02ba197f5373c162b71ff522fc29aed2b0b0e3a15f80fd03c6f8e837e127e806ffa6140001dff6d5fe09370bfeaee782c3a1d7ffb6afffb85f869072feaae782c460000b9a708e29ab2fe1629c5e23925ff0b8caff1f402e30e7f83edad92b0bd875ee1a5f98e873f960e2bfed861fcc741aff0d87582c6ccd958c72ac603ffd845f847432fea9a782c6322ff64d7ed945f84dd8fd65407d6a03e02cb53c16211001dd4388040077),(certified 74 0xb65fc2eb623f174fbf45d2ecde13f24e0585d9adf377e84bda782d72ebf085ca9a8fd2a6b1afd4a9ae54d2f866c93816a42782d5b2fe1ec7e1ec7e31597f0b038caf81c60919003ffca678dc5e071873fdafa0286ccc9585a772cd2fb5f4d7d659a5fca67b1d6f996697c92b736561040005f2a15fe09070bfeac2782c046b297ff8563297ffe542bfc91aca7fe1230cf7fea82782c406003b88040077)⟩),(fork 0x400017 ⟨(certified 353 0x731f8555b65616b6959e00730f3fe1ee99b2b100a002e1556d75855335d62014005c2aad9ab0b93ed2b3c039879ff1074ccd5880500170aab6eac2a99bab100a002e410000dc820000bec70b49fa097d49fa187aef2b0be73584de73585de6bcac2d27eb3d1187097d49fa257baf2b010900ee021200dc2baeeeb0bf34e217ef9a70c7cd775856c6201200dc402400b84793fd703f4117d81fa18faedab0b078bfd65b8c67b857f13bf4b718c54f35b5615e4ff5c0fd59fa230e22fb03f44eea6121200dc242400b8575df5603d71faef7e821f6f7e861e6beac2bbafab1009006e2012005c820001b90400017d8e042aadb2b0b9735ca9a8fc1afd4a9a2bfc5bd336562014005c2aadaeb0b35fb2a6a3f1afd254d15fe2c699aeb100a002e1556cd5858efd13183e54d47e35fa953457f8dba666ac402800b90400017d8eabb782c2e63f0aab5a2c2a9968b010a002e1633f44e8cfd0abd73c585f41acdc75f41ac36f34f161633f587e88c393a33f448f74f16021200dc042400b810b07a0cfd07756b458583da48ca7e07aa53457f8a3a65a2c042800ba9ade0b00ad0c29aed2b1080806e14898535de56020101dc2e9a2e36fa461c8c38461f7562df8d940c042401b85000077db957f8245c2ffabade0b00ad0c29ad92b0000802e148985a7340d25003ff1d3f48c3918708c3ad7190b40c422401b858df405cb16fc6fa0f2d6d9588c04037118000efb72aff042ed96fae5cfae5cf8efa2566e49b555bc162300005cd3847),(certified 58 0xa65fc2aade0b0aa6782c402400b8575bc161797d227ee5f42cf33c1615dcf05880480371009002e042aade0b0aa6782c402400ba82de0b)⟩)⟩)⟩
set_option maxRecDepth 100000 in
private def k4 : CertifiedGoal seven := ⟨g4,block_compact (ts:=decode 1 0x4022037) (out:=[g5,g6]) (by decide +kernel) ⟨k5.valid,k6.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k7 : CertifiedGoal seven := ⟨g7,(fork 0x24007 ⟨(fork 0x400017 ⟨(fork 0x24017 ⟨(certified 282 0xb37a037078459a6cac2a69aeb0b43e818e17c27cd33561534dd5804100570082012e020102dc2b6af2b0adabbac2b6adab13ce3f56d5f560104015c020804b808040b7021648e97a6258a624787f9a6cac2e98974c4b29891e1d669aeb0b07a3031d35fd312ca62478ad9a66ac020804b808040b755f2c1602c5e82383c21cd2d1615b53c5810bb625d23a5c5b123c3fcd2d16a6e582c02c6fa73f4fd7583dd6f891acc2bd30be24e06f646f0b621808840770200816e487a07ffb1d7e12dd23feaee582c26d8fc90f40ff934397f09a1d3affeaae582f0382724e014d76959257407fe092ba5fd5b4b05805aac607c156303e1beb30a10c639257407fe43f7c21748e91f12ba73f12ba73f0a79b926d534b058048005702befec12ff6097e129d23feaba582c0299a58b0a6e9e2c339bba07fcddd03fe126748ffa9a960b00d7697f243d03fe12bb48ffaaa960b0189006e0312005c022401bee7),(certified 185 0x5a32ff2f7c296af2b0a5abbac296adab0a5abeac028002b805000970108016e042c6d8bdafa0495a64ac296af2b0ce176ccf6be820ad34d614b577585966970b34b80b2b56d5805000970ce021002dd56cb0581d197f2f8114b53c58102296948b53b03fe0452d4f1789c040403ba99960b00a9eb4ac2a7af2b0208016e4acd01ff82433427feae6582c02a7ad2b0a9ebcac064001b92b3407ffb729bff085cc69bc5669cfc5669cfc27e5a49b5532c160320015c5380480057)⟩),(certified 96 0x22313fe171fccb71f8de8cbf88bdb508b066b4f05810b9467f75ddee85d52702c8ed9953ffc073b3bfe22c805ad3c1739d484b05953037ffa9323ff2f7c2a7ad2b0a9ebcac008201b92ba07fc121d23feac2582c02c37e864625fc9e839ad5a564ae81ff042d37e8ae82fcae82fc41cb4936a82582c006401bf87)⟩),(fork 0x400017 ⟨(certified 359 0xb18fc29aef2b0b4be8df40107d30b0e807417c46021201dc042401b852461581853c60014005c002802b8540617ef76fa00ef730b77a077a0e5f3010800ee021000dc29aefab0a66beac2a73000a002e0014015c020802b804100970100816e0429ad92b0ba667d233d13f60fa043b332560016015c29aef2b0b73ee7400e7d30bee877417c46021201dc042401bce70a6b69ac2e919e89fb07d031b334d60016015c29230ac0c29e3000a002e0014015c2d3a313a3004980c2d3a3097d1a74b8071dcc2d3a313a30e803a1b5f3010800ee021000dc020804bce70100816eabb582c2631f8535cf16179d05fa037669e2c2cac382b0e115ba78b0109006e0212005c08535a9161707d44fdb5655fc07766522c042800ba8717f8535cf16179d05fa037669e2c2cac382b0e115ba78b0109006e0212005f1380808077535ac16015a1855660114015c29130b63e818fa105030a10c042403b808480370200816e4ce81ff049748ffabad60b00ad0c2db18bc3a217e863e881acc042400b85226148185086011400dc022800b80c0803726740ffe5426ffc91acb7fe216bb41e33a0bf19d05f824e6e49b555ac1781c13927),(certified 53 0x52c7e2465fc29ad60b0a66582c29b960b000a002e0014015c08535ac1614ccb0585372c160014005c002802ba82d60b)⟩)⟩)⟩
set_option maxRecDepth 100000 in
private def k3 : CertifiedGoal seven := ⟨g3,block_compact (ts:=decode 1 0x4002037) (out:=[g4,g7]) (by decide +kernel) ⟨k4.valid,k7.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k9 : CertifiedGoal seven := ⟨g9,(fork 0x400017 ⟨(fork 0x4020037 ⟨(fork 0x4220017 ⟨(certified 127 0x15a18522614d7795d070108016e49d81ffca25f849d8fd5b538580556614218c724ec0ff933a5fc2153724daa6a70b009000ae0f7df6392fc241c2ffaaea70b00b2383d33f423db4b16157d3c58671b3a53ff0dcba5ff5354e160d945f8d6697f0dca25ff5554e16231001dc462001b88440077),(certified 340 0x1ba3f05086151185775e56221103de83855f365614dcd9585773656400102dd53848400370a34c29e30ad8c802205bb470ab0c29b9aeb0aee6bac800205baa70008002e14e9853e62dee47fd5a9808440b7010880ee157ccd5853733560b079ebffd5dccd5900040b754e3210005c29530a9cc4ed70d52007ffeaeebeac802205bb470ae8c29b9bab05eb86d1007ffeaee6eac800205baa70008002e410000dc820000bec702157cd9585373656a9c2ea0019b0c2ea9bf43b4a44803ff01da315edcd75aa70abe66ac2c77e81cc1e9bf43b4a44803ff03b463b5b99ab54e4100005f63aafa70b01e8fc157d3c585374f1615dd3c5d07fce157cb4585372d1615dcb45888040b7a4e0010005c0855f2d16164f6ae8d4da5245003ff0a6d2e32db968ba4ea6e9c2c6412fc2d9eb8fd06fa06c7423f899acc2c6fa02322df85940c28430910006e140001df6e55fe09170bfeaee9c2c2698ff6e55ffb2cbf0d2997f5574e162300005cd3847)⟩),(certified 170 0x2a7af2b0a9ebbac2a7adab0a9ebeac028002b805000970108016e042cd7e8d31794acbf5da312f3cc9585a7477e4c629fc4dfa21e7af2b0ce174acfa565f9768c38cf34d6153d775859631ace8efcd8c77e037e8ab9eb6ac028004b8670108016eab69c2c02a7a78b02174c68bf127ed3b3c11fa26e7948b53303fe153d3c5e271100016ea669c2cb755f97c2a7ad2b0a9ebcac082005b92b181ff0486323feae69c2c02a7ad2b0a9ebcac064001b92b181ff042a5a49b5534e160320015c5380480057)⟩),(certified 100 0x8d13fe071f854f3c162663f0854b3816153cf05880000775214e16a597f0d63f0cd2fe171f85f741d80dff03a1c3acf5a56153d795841000172762ff04a617fd5853858b347e171f8586b11ff7404b9eb4ac2a7af2b0a5abcac806207b880c00f72762ff33a3f0854b4936a829c2c406003b88040077)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k10 : CertifiedGoal seven := ⟨g10,(fork 0x400017 ⟨(certified 359 0x5d1f85226166e80dff16807a30ea8185086221002dc442003b850061471851a6401001dc802001b852c61529853a6021001dc042001b855ddf56156d7d5852a6401001dc802001b904000372080002fb1c0855db25617506b9567c9b3c138df06e8c5cdb3256601001dc29130a40c28431108016e221001dc400003b853461726cf138df037461ced9a6b300800ee1401851c61469900400772008006e1737d55d1df8270afe047e8a758c2a530b9beaae8efc65253fc08fd156e9808400770108006e4100005c400003bec755dce1613a3f0abb9e2c2cbb4cdfe09da30cf6d3c5855f4f16221001dd13810abb522c2e55cf8d7e858df1dfa03b4cbf8c9b6522c842003baec5fe15773c585db699bfc13b4619eda78b0abe9e2c442003ba27c4e220002dd4d738594c6bf056861559904400370a44c29030a10c442005b888400770a0000ef72eaff04b617fd5d73858056861559a270a44c29030a10c822005b90440077118000ef72eaff5b9abfc42a6e49b555ce162300005cd3847),(certified 53 0x1431f89a5fc2aed60b0ab6582c2af960b200800ee401000dc0855dac16156cb05855f2c16401001dc802001ba82e70b)⟩)⟩
set_option maxRecDepth 100000 in
private def k8 : CertifiedGoal seven := ⟨g8,block_compact (ts:=decode 1 0x4020017) (out:=[g9,g10]) (by decide +kernel) ⟨k9.valid,k10.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k2 : CertifiedGoal seven := ⟨g2,block_compact (ts:=decode 1 0x4002017) (out:=[g3,g8]) (by decide +kernel) ⟨k3.valid,k8.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k11 : CertifiedGoal seven := ⟨g11,(certified 78 0xa42542c2a4950b9ce1d444ff82292950b0a9a542e73867504ca164723f04524a136153284dce707192fe08a494a6c2a6529b9cf89d533285807)⟩
set_option maxRecDepth 100000 in
private def k1 : CertifiedGoal seven := ⟨g1,block_compact (ts:=decode 1 0x4000017) (out:=[g2,g11]) (by decide +kernel) ⟨k2.valid,k11.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k13 : CertifiedGoal seven := ⟨g13,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k14 : CertifiedGoal seven := ⟨g14,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k15 : CertifiedGoal seven := ⟨g15,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k16 : CertifiedGoal seven := ⟨g16,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k17 : CertifiedGoal seven := ⟨g17,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k20 : CertifiedGoal seven := ⟨g20,(fork 0x4022037 ⟨(certified 278 0x1485b15852175d61485cd5852177560144035c028808b808440f7012af5a0b0045213d1602536b41602d3a0190b6cae6fcdfd755f84b368c087b5a0b009100ae0122025c0505b6565f2facd213fe12b65a0b03748bf84af9682c1392701535f15854d75d61535cd5854d775617ef4f7a4afd00bb35b55904440372080006e4100005f639b6cbf0957bd0580a9a7a2cec65f84a6de82c16e3fda65f819703ffd0c97fc2576f41669c23805fbd4703c30e290801fff64ac238bc29c5e1b8190a007fe5bdb6c2b0bed84799f4670e3387116dec158537f056205106dc40a20bbb596ff84ad9e82c58fdf030e07fe6d85ff0961d181ff9e82c422003ba8702ec07fc95d35ff84af5a82c422203b880440b7),(fork 0x4020017 ⟨(certified 221 0xa1c7e16f7d1a01b83c16e69b2b0b1a3406e0f04d9a6bac2fedd63406385f0699a66ac4f390ffd634681fb6ff7fc1ae69bab00a000ae0140025c042005b856d5e5615b5775856d5b5615b57d58050005700a0012e021002dc0956cf05996ebf0b4ee43ac04707833cd2d1615b53c5812999e0b192ebf0b218737996eafcb745f84b8861637d02385dfe15c5e08788e83ec645ff6c97e12b99e0b14e0120015c054d36561534d7585b2fd83238035c2f83ecd335627dc65ffea9a6eac820001b90400017d8fae8bf0255f3c1602eafa4f415cc0ff839cd2d17ce8bf025373c160b71fed2afc2a23e875f8259746043dcf059a708e04d66ff1cc8bfe3aafc258d182c823f853da782d4388040077),(certified 254 0x5d8fc2aadb2b0b5b4ccf01761e7fc3bd336562014005c2aadaeb0aa66bac402800b8555b3561727da66782ec3cff87fa666ac402800b8555b756154cdd5880500172080006e4100005f6385ebd04beebd0a3d779585f3a2c26f3a2c2ef35e5617af73a2b0e12fbaf440f75e56021201dc042401b8575ddd617cbf442fde5fa18f9aeeb0ad8c402401b8804801708f27faee7e822fb73f431f5db56160f17faca758cf70afe277e94eb18a9e6b6ac2bc9febb9fa37d1587117db9fa267530909006e1212005c2baefab01eb8fd743f410fb43f430f35f5615dd7d5880480371009002e410000dc820000bec70255dbc1607b1f8555ad161636c5e06e5c1ec3cff88fa65a2c042800b85c7550cdfd3b1d0d3d73c585f422d50cdff71d7d08b133cd3c585c75b0e2b0f50cdfd3b1d143dd3c5808480370109002e04a6b782c029130a6bbcac040203b8520617dbf413bf424fa6002300dc2cac38ac38dc9e6e67c234430bd3ebe19643ee9f43bc46020101dc042403b808480374e43fca25f84aeb782cd3847)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k21 : CertifiedGoal seven := ⟨g21,(fork 0x24007 ⟨(certified 242 0x14acbfcbdf0a5abcac296aeeb0a5ab6ac296afab00a000ae0140025c042005b812ad960b032b2fe5f02296a78b025332c160161959cfc19581f0cace7e14b3d795ec884ff825732c1629c024002b80b37a037078459a6cac2a69aeb0b43e818e17c27cd33561534dd5804100570082012e020102dc2b6af2b0adabbac2b6adab13ce3f56d5f560104015c020804b808040b70255f2c1602c5e82383c21cd2d1615b53c58129b960b00b5b636ccf8238861511808400779a8cbfedbafc25aa97023ee582c1392703703fd63109ff04b510a3fc1bed2c1602e22fe76a5fc257d2c16011200df73f87),(certified 167 0x358fc29aef2b0b4be8df40107d30b23e811f41fc46021201dc042401b852461581853c60014005c002802b8540617ef76fa00ef730b67a067a0e5f3010800ee021000dc29aefab0a66beac2a73000a002e0014015c020802b804100970100816e04abb582c16b1f8535cf16179d05fa037669e2c2d30e130e0f5ba78b0109006e0212005c094d6b0580596b05f85ac5e5ac17e1228985a74652ac9d0a28185086021201dc042401b87117f04aeb582c13927)⟩)⟩
set_option maxRecDepth 100000 in
private def k19 : CertifiedGoal seven := ⟨g19,block_compact (ts:=decode 1 0x4002037) (out:=[g20,g21]) (by decide +kernel) ⟨k20.valid,k21.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k22 : CertifiedGoal seven := ⟨g22,(fork 0x4020017 ⟨(fork 0x4020037 ⟨(certified 323 0x4c63f05086151185775e56221103de83855f365614dcd9585773656400102dd53848400370a34c29e30ad8c802205bb470ab0c29b9aeb0aee6bac800205baa70008002e14e9853e62dee47fd5a9808440b7010880ee157ccd5853733560b079ebffd5dccd5900040b754e3210005c29530a9cc4ed70d52007ffeaeebeac802205bb470ae8c29b9bab05eb86d1007ffeaee6eac800205baa70008002e410000dc820000bec70255f4e163631f82afa78b0b65fa15c77e65fa1c5ba78b0aee9e2e83fe70abe5a2c29b968b0aee5a2c440205bd270008002e04a6e9c2c53466ff0a40c2bd32018816e142185b3d031cabf99e86b88e83848800379a63f04b5a300ff74e1669c2380588705f8438bc4382fc23d130b6be804e47c0a6d7795d0758c8bfdc9afc256d4e1629cd7e2e43f04afa9c2c422003ba87),(certified 83 0x153d795854f5dd6153d6d5854f5f560140015c028004b808400b70255b4e160153d3c581299a70b2998fe5ef87b93fd61d0e60bf0731787305fa4fd17b3d795ec917fb935f84ae69c2c5380480057)⟩),(certified 167 0x631f85226164c6037fc5a1b18c3ca061421888400b7110800ee1401851c61469900400772008006e14b1854a614e9808400770108006e15777d5855b5f5614a9900400772008006e410000dc820000bec70255dce160b18fc2aee78b0ab69e2c2afa78b110800ee89c094d738594ac7e0a44c29030a10c442005b888400770e43fa835f84aeb9c2cd3847)⟩)⟩
set_option maxRecDepth 100000 in
private def k18 : CertifiedGoal seven := ⟨g18,block_compact (ts:=decode 1 0x4002017) (out:=[g19,g22]) (by decide +kernel) ⟨k19.valid,k22.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k23 : CertifiedGoal seven := ⟨g23,(fork 0x4002017 ⟨(fork 0x4002037 ⟨(fork 0x4022037 ⟨(certified 259 0x165d2e9745b29f9743c85f8572f7e5ef96b01ff095a8505a870bfe2d97f16cbfbefdf97bf2f7cb90fc256e1416201102dc041fbe6cc9bfc4aad682c05f1f4090e07c15c2fc2b9bf37c27ef84a99682c59f7dbbeddfe955f84ab9682c1759e7e2282de8b13ef89f7cd5cc0ff84a69682c75b2fc4fbe27dff655f84b5a301de9682db3e0704e49c64ba5ff0a737f84fdf23992fe12a67a0b144397f0b706ffee975f84ab9e82c6c3a5ff065cdfe268729ff84a69e82c462001b884400770012ad6a0b1d6b7fd9c0ff02532d416018e6ff02572d41609c938a4e60fffb3efbb257e12dba3f1fa021b3d41600258e8726fd083ad50588c440771088816e211101dc402205b807),(certified 262 0xb65fc2aade0b0aa6782c402400b8575bc16174bf44bed2fd0bbccf0585773c16201200dc402400b81282de0b00a44c2e2fbd529f7ffaa572ff89c9fd529f7fc5b8c8da0616561c561c4e4f270f7fa3d15a21884480771089006e163401a05ad6d95858d1358fa0682ab33656163419d6746b3a18db9b2b010a006e0214005c460201bc6fdfb915f9ab26ff12aade0b00e08397f0ba0e23f0d3df434a1cde13724e0585e22df3299613f69e0b6542fc25213c1620e5fd438fd438fe8ccbf858bd6d617c6869b585fca67b216fa8711f9b585f272dcd9593581ff04b234b813e13c16201001dc3df7c23ae7cfff591c17e225c18ff825c5e25c77fb70b1e221853736560321005d07ef93b25fc9d937f8954cf05815f7c27ef998c97fdb147f8955cf058a6ccbf85f4c2fb512fed271c8b7ca5c0c862c01ffba6162dc5ee45be5fdb9b2b2ad603ffe955f84b52301d9a782c52e65fd17efbe957e12ae9e0b14ae65fe7358fc6ce653ff094d4f058ab332fff8ebf025753c16231001dc462001b8844007750e201001dc03907)⟩),(certified 227 0xa98fc4acbf8535ac1614ccb0585372c160014005c002802b81282d60b00b0d63bf0358bc358efc47a2617bbf404a8185086011400dc022800b9707e4749bfcd5277fc4aab582c03822b13ff2f7e6638fc6f565fc45b9f777e83b5a782c09484b0585b037ff9f7efcbdf0b2e852b12fe1467af2b6e80ff825612c17e1c02c6acc9fe1ab03e35664ff14f3d795c6fdf26d277fc9b49dff12a9960b07befa0fdfca15f99d26ff12ab960b00b15ac0f856b03e1a4430d7403ffd835f84a9a582c2cfbfd26bfe935f84aba582c029ba78b376303fe6ec607fc25352c161d6cbff635f825d5180ef52c16031200dc062400b80448037dcfe1c03ae7)⟩),(certified 222 0x14b1f89197f0abb582c2d318efc03d051b6582c2af960b200800ee401000dc09417385805226148185086411002dc822003b8707e4649bfcd1277fc4aab9c2c03822313fe171f854f3c162763f094853858a65fd663f5232fe171f85d416623f0439ebcac390fc12b0a70b100800ee0163b1df8762f1d8efc20e7af2b2e0fc9a49dff269277fc4aa69c2c1f7efc6fdf3324bf99926ff12aba70b00b12e2f0971782b88683f7f1cd7e12a6a70b02befb60d7e12aea70b00abe9e2c6cc653ff094d53859564647fc2dcb7ffb4abf025754e16231001dc462001b8844007750e201001dc03907)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k24 : CertifiedGoal seven := ⟨g24,(certified 219 0x2863f363f0a9ebcac2c0e30d8ebfc0aeb5795900c40f7d83f3463f095053858360fcd24bf84aaa9c2c0382ac6ff0e0fc12a0960b00707e6647e12aa960b00e55219ffc232307ffcb486dfff0e0fc9192fe12d48d48ca163fc31c13c160398dff2f7e5efc6fdf09528505b2dd2ffa8395ffa6cbf80953850584e60c7ff8094b0505aa70bff37ec7efd8fdf0129e0a0b101881ee203102dc402205b811bf7c2554b416041fbe097321f6107f09b4b50580097b21db2307b2d505800963a1eac8c20ad5416231102dc422205b880440b700f31ef3f67)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k25 : CertifiedGoal seven := ⟨g25,(certified 1 0x3f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k26 : CertifiedGoal seven := ⟨g26,(certified 15 0x160fcd23f128a0a0b)⟩
set_option maxRecDepth 100000 in
private def k12 : CertifiedGoal seven := ⟨g12,block_compact (ts:=decode 1 0x1) (out:=[g13,g14,g15,g16,g17,g18,g23,g24,g25,g26]) (by decide +kernel) ⟨k13.valid,k14.valid,k15.valid,k16.valid,k17.valid,k18.valid,k23.valid,k24.valid,k25.valid,k26.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k0 : CertifiedGoal seven := ⟨g0,block_compact (ts:=decode 1 0x1) (out:=[g1,g12]) (by decide +kernel) ⟨k1.valid,k12.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem excludes : Excluded seven (rootGoal seven) := k0.valid
end CompactBranch7
end

section
open CoverAffine CoverCheck CoverFlow CoverInputs CoverCompact CoverCodec
namespace CompactBranch8
private def cf0 : F := ⟨4,0,0,0,0,-1⟩
private def cf1 : F := ⟨-1,0,0,0,0,1⟩
private def cf2 : F := ⟨-1,-1,0,0,0,1⟩
private def cf3 : F := ⟨-2,-1,0,0,0,1⟩
private def cf4 : F := ⟨-2,-1,-1,0,0,1⟩
private def cf5 : F := ⟨-1,0,0,1,0,0⟩
private def cf6 : F := ⟨-3,-1,-1,0,0,1⟩
private def cf7 : F := ⟨-2,-1,-1,-1,0,1⟩
private def cf8 : F := ⟨1,1,1,1,0,-1⟩
private def cf9 : F := ⟨2,1,1,0,0,-1⟩
private def cf10 : F := ⟨1,1,0,-1,0,0⟩
private def cf11 : F := ⟨-2,-1,0,1,0,0⟩
private def cf12 : F := ⟨2,1,1,-1,0,0⟩
private def cf13 : F := ⟨-3,-1,-1,1,0,0⟩
private def cf14 : F := ⟨0,0,0,-1,0,0⟩
private def cf15 : F := ⟨1,1,1,0,0,-1⟩
private def cf16 : F := ⟨-1,0,-1,0,0,1⟩
private def cf17 : F := ⟨-2,0,-1,0,0,1⟩
private def cf18 : F := ⟨-1,0,-1,-1,0,1⟩
private def cf19 : F := ⟨0,0,1,1,0,-1⟩
private def cf20 : F := ⟨1,0,1,0,0,-1⟩
private def cf21 : F := ⟨1,0,1,-1,0,0⟩
private def cf22 : F := ⟨-2,0,-1,1,0,0⟩
private def cf23 : F := ⟨0,0,1,0,0,-1⟩
private def cf24 : F := ⟨0,0,0,-1,0,1⟩
private def cf25 : F := ⟨-1,0,0,0,1,0⟩
private def cf26 : F := ⟨0,0,0,0,-1,0⟩
private def cf27 : F := ⟨-1,0,0,1,0,-1⟩
private def cf28 : F := ⟨1,1,0,0,0,-1⟩
private def cf29 : F := ⟨0,1,-1,0,0,0⟩
private def cf30 : F := ⟨-1,1,-1,0,0,0⟩
private def cf31 : F := ⟨0,1,-1,-1,0,0⟩
private def cf32 : F := ⟨-1,-1,1,1,0,0⟩
private def cf33 : F := ⟨0,-1,1,0,0,0⟩
private def cf34 : F := ⟨-1,-1,1,0,0,0⟩
private def cf35 : F := ⟨0,1,0,0,0,-1⟩
private def cf36 : F := ⟨0,0,0,0,0,-1⟩
private def cf37 : F := ⟨-5,0,0,0,0,1⟩
private def cf38 : F := ⟨4,1,1,1,1,0⟩
private def cf39 : F := ⟨0,-1,-1,-1,-1,-1⟩
private def cf40 : F := ⟨1,0,-1,-1,-1,-1⟩
private def cf41 : F := ⟨3,0,1,1,1,0⟩
private def cf42 : F := ⟨2,0,0,-1,-1,-1⟩
private def cf43 : F := ⟨2,0,0,1,1,0⟩
private def cf44 : F := ⟨2,0,0,0,-1,-1⟩
private def cf45 : F := ⟨2,0,0,0,1,0⟩
private def cf46 : F := ⟨2,0,0,0,0,-1⟩
private def cf47 : F := ⟨2,0,0,0,0,0⟩
private def cf48 : F := ⟨2,0,0,0,1,-1⟩
private def cf49 : F := ⟨2,0,0,0,-1,0⟩
private def cf50 : F := ⟨2,0,0,1,1,-1⟩
private def cf51 : F := ⟨2,0,0,-1,-1,0⟩
private def cf52 : F := ⟨3,0,1,1,1,-1⟩
private def cf53 : F := ⟨1,0,-1,-1,-1,0⟩
private def cf54 : F := ⟨4,1,1,1,1,-1⟩
private def cf55 : F := ⟨0,-1,-1,-1,-1,0⟩
private def g0 := rootGoal eight
private def g1 : Goal := ⟨[cf0],.piece .first eight.row⟩
private def g2 : Goal := ⟨[cf1,cf0],.piece .first eight.row⟩
private def g3 : Goal := ⟨[cf2,cf1,cf0],.piece .first eight.row⟩
private def g4 : Goal := ⟨[cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g5 : Goal := ⟨[cf4,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g6 : Goal := ⟨[cf5,cf4,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g7 : Goal := ⟨[cf6,cf5,cf4,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g8 : Goal := ⟨[cf7,cf6,cf5,cf4,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g9 : Goal := ⟨[cf8,cf6,cf5,cf4,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g10 : Goal := ⟨[cf9,cf5,cf4,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g11 : Goal := ⟨[cf10,cf9,cf5,cf4,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g12 : Goal := ⟨[cf11,cf9,cf5,cf4,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g13 : Goal := ⟨[cf12,cf11,cf9,cf5,cf4,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g14 : Goal := ⟨[cf13,cf11,cf9,cf5,cf4,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g15 : Goal := ⟨[cf14,cf4,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g16 : Goal := ⟨[cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g17 : Goal := ⟨[cf16,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g18 : Goal := ⟨[cf5,cf16,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g19 : Goal := ⟨[cf17,cf5,cf16,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g20 : Goal := ⟨[cf18,cf17,cf5,cf16,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g21 : Goal := ⟨[cf19,cf17,cf5,cf16,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g22 : Goal := ⟨[cf20,cf5,cf16,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g23 : Goal := ⟨[cf21,cf20,cf5,cf16,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g24 : Goal := ⟨[cf22,cf20,cf5,cf16,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g25 : Goal := ⟨[cf14,cf16,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g26 : Goal := ⟨[cf23,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g27 : Goal := ⟨[cf5,cf23,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g28 : Goal := ⟨[cf24,cf5,cf23,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g29 : Goal := ⟨[cf25,cf24,cf5,cf23,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g30 : Goal := ⟨[cf26,cf24,cf5,cf23,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g31 : Goal := ⟨[cf27,cf5,cf23,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g32 : Goal := ⟨[cf14,cf23,cf15,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g33 : Goal := ⟨[cf28,cf2,cf1,cf0],.piece .first eight.row⟩
private def g34 : Goal := ⟨[cf29,cf28,cf2,cf1,cf0],.piece .first eight.row⟩
private def g35 : Goal := ⟨[cf5,cf29,cf28,cf2,cf1,cf0],.piece .first eight.row⟩
private def g36 : Goal := ⟨[cf30,cf5,cf29,cf28,cf2,cf1,cf0],.piece .first eight.row⟩
private def g37 : Goal := ⟨[cf31,cf30,cf5,cf29,cf28,cf2,cf1,cf0],.piece .first eight.row⟩
private def g38 : Goal := ⟨[cf32,cf30,cf5,cf29,cf28,cf2,cf1,cf0],.piece .first eight.row⟩
private def g39 : Goal := ⟨[cf33,cf5,cf29,cf28,cf2,cf1,cf0],.piece .first eight.row⟩
private def g40 : Goal := ⟨[cf14,cf29,cf28,cf2,cf1,cf0],.piece .first eight.row⟩
private def g41 : Goal := ⟨[cf34,cf28,cf2,cf1,cf0],.piece .first eight.row⟩
private def g42 : Goal := ⟨[cf5,cf34,cf28,cf2,cf1,cf0],.piece .first eight.row⟩
private def g43 : Goal := ⟨[cf14,cf34,cf28,cf2,cf1,cf0],.piece .first eight.row⟩
private def g44 : Goal := ⟨[cf35,cf1,cf0],.piece .first eight.row⟩
private def g45 : Goal := ⟨[cf16,cf35,cf1,cf0],.piece .first eight.row⟩
private def g46 : Goal := ⟨[cf5,cf16,cf35,cf1,cf0],.piece .first eight.row⟩
private def g47 : Goal := ⟨[cf17,cf5,cf16,cf35,cf1,cf0],.piece .first eight.row⟩
private def g48 : Goal := ⟨[cf18,cf17,cf5,cf16,cf35,cf1,cf0],.piece .first eight.row⟩
private def g49 : Goal := ⟨[cf19,cf17,cf5,cf16,cf35,cf1,cf0],.piece .first eight.row⟩
private def g50 : Goal := ⟨[cf24,cf19,cf17,cf5,cf16,cf35,cf1,cf0],.piece .first eight.row⟩
private def g51 : Goal := ⟨[cf27,cf19,cf17,cf5,cf16,cf35,cf1,cf0],.piece .first eight.row⟩
private def g52 : Goal := ⟨[cf20,cf5,cf16,cf35,cf1,cf0],.piece .first eight.row⟩
private def g53 : Goal := ⟨[cf21,cf20,cf5,cf16,cf35,cf1,cf0],.piece .first eight.row⟩
private def g54 : Goal := ⟨[cf22,cf20,cf5,cf16,cf35,cf1,cf0],.piece .first eight.row⟩
private def g55 : Goal := ⟨[cf14,cf16,cf35,cf1,cf0],.piece .first eight.row⟩
private def g56 : Goal := ⟨[cf25,cf14,cf16,cf35,cf1,cf0],.piece .first eight.row⟩
private def g57 : Goal := ⟨[cf26,cf14,cf16,cf35,cf1,cf0],.piece .first eight.row⟩
private def g58 : Goal := ⟨[cf23,cf35,cf1,cf0],.piece .first eight.row⟩
private def g59 : Goal := ⟨[cf5,cf23,cf35,cf1,cf0],.piece .first eight.row⟩
private def g60 : Goal := ⟨[cf24,cf5,cf23,cf35,cf1,cf0],.piece .first eight.row⟩
private def g61 : Goal := ⟨[cf25,cf24,cf5,cf23,cf35,cf1,cf0],.piece .first eight.row⟩
private def g62 : Goal := ⟨[cf26,cf24,cf5,cf23,cf35,cf1,cf0],.piece .first eight.row⟩
private def g63 : Goal := ⟨[cf27,cf5,cf23,cf35,cf1,cf0],.piece .first eight.row⟩
private def g64 : Goal := ⟨[cf14,cf23,cf35,cf1,cf0],.piece .first eight.row⟩
private def g65 : Goal := ⟨[cf25,cf14,cf23,cf35,cf1,cf0],.piece .first eight.row⟩
private def g66 : Goal := ⟨[cf26,cf14,cf23,cf35,cf1,cf0],.piece .first eight.row⟩
private def g67 : Goal := ⟨[cf36,cf0],.piece .first eight.row⟩
private def g68 : Goal := ⟨[cf37],.wide true eight.row⟩
private def g69 : Goal := ⟨[cf39,cf38,cf37],.piece .first eight.row⟩
private def g70 : Goal := ⟨[cf40,cf38,cf37],.piece .first eight.row⟩
private def g71 : Goal := ⟨[cf42,cf41,cf37],.piece .first eight.row⟩
private def g72 : Goal := ⟨[cf44,cf43,cf37],.piece .first eight.row⟩
private def g73 : Goal := ⟨[cf46,cf45,cf37],.piece .first eight.row⟩
private def g74 : Goal := ⟨[cf48,cf47,cf37],.piece .first eight.row⟩
private def g75 : Goal := ⟨[cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g76 : Goal := ⟨[cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g77 : Goal := ⟨[cf4,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g78 : Goal := ⟨[cf5,cf4,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g79 : Goal := ⟨[cf6,cf5,cf4,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g80 : Goal := ⟨[cf7,cf6,cf5,cf4,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g81 : Goal := ⟨[cf8,cf6,cf5,cf4,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g82 : Goal := ⟨[cf9,cf5,cf4,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g83 : Goal := ⟨[cf10,cf9,cf5,cf4,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g84 : Goal := ⟨[cf11,cf9,cf5,cf4,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g85 : Goal := ⟨[cf14,cf4,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g86 : Goal := ⟨[cf15,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g87 : Goal := ⟨[cf16,cf15,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g88 : Goal := ⟨[cf5,cf16,cf15,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g89 : Goal := ⟨[cf17,cf5,cf16,cf15,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g90 : Goal := ⟨[cf18,cf17,cf5,cf16,cf15,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g91 : Goal := ⟨[cf19,cf17,cf5,cf16,cf15,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g92 : Goal := ⟨[cf20,cf5,cf16,cf15,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g93 : Goal := ⟨[cf14,cf16,cf15,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g94 : Goal := ⟨[cf23,cf15,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g95 : Goal := ⟨[cf5,cf23,cf15,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g96 : Goal := ⟨[cf24,cf5,cf23,cf15,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g97 : Goal := ⟨[cf27,cf5,cf23,cf15,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g98 : Goal := ⟨[cf14,cf23,cf15,cf3,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g99 : Goal := ⟨[cf28,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g100 : Goal := ⟨[cf29,cf28,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g101 : Goal := ⟨[cf5,cf29,cf28,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g102 : Goal := ⟨[cf30,cf5,cf29,cf28,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g103 : Goal := ⟨[cf33,cf5,cf29,cf28,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g104 : Goal := ⟨[cf14,cf29,cf28,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g105 : Goal := ⟨[cf34,cf28,cf2,cf48,cf47,cf37],.piece .first eight.row⟩
private def g106 : Goal := ⟨[cf35,cf48,cf47,cf37],.piece .first eight.row⟩
private def g107 : Goal := ⟨[cf16,cf35,cf48,cf47,cf37],.piece .first eight.row⟩
private def g108 : Goal := ⟨[cf5,cf16,cf35,cf48,cf47,cf37],.piece .first eight.row⟩
private def g109 : Goal := ⟨[cf17,cf5,cf16,cf35,cf48,cf47,cf37],.piece .first eight.row⟩
private def g110 : Goal := ⟨[cf18,cf17,cf5,cf16,cf35,cf48,cf47,cf37],.piece .first eight.row⟩
private def g111 : Goal := ⟨[cf19,cf17,cf5,cf16,cf35,cf48,cf47,cf37],.piece .first eight.row⟩
private def g112 : Goal := ⟨[cf20,cf5,cf16,cf35,cf48,cf47,cf37],.piece .first eight.row⟩
private def g113 : Goal := ⟨[cf14,cf16,cf35,cf48,cf47,cf37],.piece .first eight.row⟩
private def g114 : Goal := ⟨[cf23,cf35,cf48,cf47,cf37],.piece .first eight.row⟩
private def g115 : Goal := ⟨[cf5,cf23,cf35,cf48,cf47,cf37],.piece .first eight.row⟩
private def g116 : Goal := ⟨[cf14,cf23,cf35,cf48,cf47,cf37],.piece .first eight.row⟩
private def g117 : Goal := ⟨[cf50,cf49,cf37],.piece .first eight.row⟩
private def g118 : Goal := ⟨[cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g119 : Goal := ⟨[cf3,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g120 : Goal := ⟨[cf4,cf3,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g121 : Goal := ⟨[cf6,cf4,cf3,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g122 : Goal := ⟨[cf7,cf6,cf4,cf3,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g123 : Goal := ⟨[cf8,cf6,cf4,cf3,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g124 : Goal := ⟨[cf9,cf4,cf3,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g125 : Goal := ⟨[cf15,cf3,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g126 : Goal := ⟨[cf16,cf15,cf3,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g127 : Goal := ⟨[cf17,cf16,cf15,cf3,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g128 : Goal := ⟨[cf18,cf17,cf16,cf15,cf3,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g129 : Goal := ⟨[cf19,cf17,cf16,cf15,cf3,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g130 : Goal := ⟨[cf20,cf16,cf15,cf3,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g131 : Goal := ⟨[cf23,cf15,cf3,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g132 : Goal := ⟨[cf28,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g133 : Goal := ⟨[cf29,cf28,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g134 : Goal := ⟨[cf34,cf28,cf2,cf50,cf49,cf37],.piece .first eight.row⟩
private def g135 : Goal := ⟨[cf35,cf50,cf49,cf37],.piece .first eight.row⟩
private def g136 : Goal := ⟨[cf16,cf35,cf50,cf49,cf37],.piece .first eight.row⟩
private def g137 : Goal := ⟨[cf17,cf16,cf35,cf50,cf49,cf37],.piece .first eight.row⟩
private def g138 : Goal := ⟨[cf18,cf17,cf16,cf35,cf50,cf49,cf37],.piece .first eight.row⟩
private def g139 : Goal := ⟨[cf19,cf17,cf16,cf35,cf50,cf49,cf37],.piece .first eight.row⟩
private def g140 : Goal := ⟨[cf20,cf16,cf35,cf50,cf49,cf37],.piece .first eight.row⟩
private def g141 : Goal := ⟨[cf23,cf35,cf50,cf49,cf37],.piece .first eight.row⟩
private def g142 : Goal := ⟨[cf52,cf51,cf37],.piece .first eight.row⟩
private def g143 : Goal := ⟨[cf2,cf52,cf51,cf37],.piece .first eight.row⟩
private def g144 : Goal := ⟨[cf3,cf2,cf52,cf51,cf37],.piece .first eight.row⟩
private def g145 : Goal := ⟨[cf4,cf3,cf2,cf52,cf51,cf37],.piece .first eight.row⟩
private def g146 : Goal := ⟨[cf15,cf3,cf2,cf52,cf51,cf37],.piece .first eight.row⟩
private def g147 : Goal := ⟨[cf28,cf2,cf52,cf51,cf37],.piece .first eight.row⟩
private def g148 : Goal := ⟨[cf35,cf52,cf51,cf37],.piece .first eight.row⟩
private def g149 : Goal := ⟨[cf54,cf53,cf37],.piece .first eight.row⟩
private def g150 : Goal := ⟨[cf38,cf55,cf37],.piece .first eight.row⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k8 : CertifiedGoal eight := ⟨g8,(certified 385 0x36a11ffb50bf012ad0a8b75c2cfffae11ff6d2e5fcbfe75f5c2c027a15b160253215162c766bff165cdfe27df13ef8461c07fe12a90a8b2ce79c51ccbfa8b9bfc04b589e5c4f06b0c33cc1516201112dc0a9aecac54d75d62a6b9ab1535dd5805108d700a2122e021103dc04abf6a2c163472fea9ada2c04a6f6a2c22b3cfe2b3cfe2b3cfc2577b5160122215c024444b85e537fcb398c383433007ffe12d35ecd7e45e797c4f1cdf6302f5ad92b0109735ec47f0653e730c58c389f1630e13f9ce63dfaf619387067f8ccb37356002021dc095b6d45822d3cfc9230e03ff09536d458a700e7b1fc1879f84bbb0bcb6612fe3985e226eda8b008110ae0102225c131ec7e096b311f02fb66a2cb9c6ffdce37fc14bbc7e9d81e47fc4a5ccd34380ffc12999a8b20b9bfe0e39affd77b2ff169e7e0954cd4582724e74217ffe85bfeabd97ffb75f8259985eb985f5b170739a6a2c73a470012affa8b00129bfa8b08e7dcafd1cb82ffa38d62ff87a62ffe2ce9f89635869fe67d5a9cbcd607970706b10fcb1c0fed619639bc2eacdd95a099bfe12b6fa8b58e754b0ffffa57fd52bffb55f82586b170b81e4d60786b1bc52db7516211100dcd842ffe54e00fff37337f812eac32ac5d6b0cb83841ccd516211111dc402225b807)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k9 : CertifiedGoal eight := ⟨g9,(fork 0x4022017 ⟨(certified 355 0x1d72bfea95fec739bfd58267f67b2e267ffc25b65c2f97393d5eaacb8bc02bd9992bbbdb3fae4e3f55e89f84bf85be5dd9afe627932e5c5a723e6607ac705f8464e6bf2d6db4d580008837025685d165272fe35d9affc26e02fff55ecaff934b81ff04a90ba2c002402b9538fc65b3dffad0e5fd47b2fe04ab0ba2e6382cee47fd534d95a67723fea9a6bacb10795ff54d33561920f2bfea9a6eac028822b805104970108916e1cec7e04abdba2c165b737fac39c0f80f0782dcd37165cec7e04a6dba2c0eb71fec6f087ffb63739b3ffdc9b67e42535da562a5e0ff532f17fa4385e47fc4adcc024441b9332e07fc12bb6e8b13371f8999703fe27b86ffc4aadba2c064402b80488017009100ae7e2dfffca5fe2d1847ff968b27e129ad92b00cbc37fe84b831117c5f634ff989e6cb91f01e08ff19988fa627815566e6ae33ad7b1fac3d97f095337459f2b7ffea57e319d97f1cf63f04bb30be730bc05569ba2c1392713a1c7e0255fdd1637438fc04a6fba2c1ee3f0a8783fc425c9d37e26b1fae7317939530e3988f975c6596e07e62782d2cccd5ccb71f82577dd1669c239f74c3ff7dd2fc6b6cbf8cd0e5fc25aa613e05a615f836cddd16b1ce95bffd2e8ff147ae7e12fed6fff330fc6b988fa8db09fa8db13e35cc2bf51b61254b007fe87d146d8b7f3fff18c6d97f04b298b85309f1a62e03fb35d16211100de63807),(fork 0x4020007 ⟨(certified 308 0x347efe8fdf45fbe2e09a794f453df65be089d9b82c56ddd1621c09485f45e8fdf56e3f56e3f2c74cc0ba4a003fff17dc00fff25bb8b3193007ffe12e998a44801ffff325f93ed3301f330dfcc97c6e27ab711fbf992f9a96e6cafe197ef8661ff89585f459071638fc2b6af2b15b57758adab6ac56d5f56014010df23808408770255b7d16071c7e15b57c581299be8b2b3823ffc6638fc5ccd1c1e38cfdfa0078e43f163598694781ffd837839db4c01fff84af4c50861202405c082003b8b98cb8df35ec93f94fd01d3971bec69fe0a7e92574c024043b92b4e07fc12b9be8b0b8e3f0bab8e2f99a383c719fbf401e390fc6fd662843e6a708fff2ade0ff1094ccd9580c84877019000ee2cb8b8df35ec93fcc1cb798b7e671c1ef9fa19c707949be66ae3392b4e07fc4f70dff8954df45be718e29c26bd8fc0957df4586d7b1f8129bbe8b17b8fe4e44ff5241abf89f30ffbd330b6d3007ffe12c3d330aa4c01ffc911c9cb8d7306ff74cc27c6bea3cc47c0bdfa6483c5fe095ddf4584d1c7e483c5fe3b5c7e483c21ffe25577d162300005cd38473e96ff9b92660244007ffeef30fc97efeb2f87f9094ccd958c6765fe0c44fc254d7d16b1c83807),(certified 296 0x24e5fc49cbf8575ec162b9b60b15ddb0580051117000a22ae2ea7ebe5967cb2cbe596257b660b0009222e2baf68b162f317279860bcc5c20f9b68b000a22ae2bb668b164404fbe68b000921ae0012445c4381282fe8b3b657e2c0f1fadafa001fad7d0bfd77959603cbfab9af2b4c0f1fadafb4f4400fd6be879eebcac042480b8084905715d7775af27cfd73347127c799a386fe6bbac590023b1880488571009112ebc5f3f5c8d1c1e7d91a386bebb6acb241e5fd663ec749457f0483c663ec62cf9adab622f9fae468f14c711e7d91a3891d4c242482b8484909715d77d5b137cfd7434709be3d0d1c38f35f562c8009f75f562012215c402444bfa7e0e120021dc09577f459fd2bf2b05cfd79d6768fb9d0abd77c5965c72feb9cf63674b8e39cf63117cd7c5ad05cfd79d73e8e768fb9d0ebf9808488570109112e04a6bfa2c5a9cbf8568629130094d7795808040b777bb1fae76cc77c12eb972717e84ce97048c3007fe45503010920ae140001dc52c6cf763f5ce381f0358ff76623e9c23930353c338472232988449097108010ee4e717f89ce2ff12bafe8b0b272fe15a18a44d949a7eb0eb31df026f19211378c4fa062112415f61c9c158801fff8f5153f2129adb2b118090ee230001dc5874e07c0d63f98394f316fc4a137c72ddb356cf763f5874e07c0d63f98394f316fceecc04ff4e11c9111785f2c36ccd5808508d78ce4e717f89ce2ff12aafe8b1180002e69c23807)⟩)⟩)⟩
set_option maxRecDepth 100000 in
private def k7 : CertifiedGoal eight := ⟨g7,block_compact (ts:=decode 1 0x4022237) (out:=[g8,g9]) (by decide +kernel) ⟨k8.valid,k9.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k11 : CertifiedGoal eight := ⟨g11,(fork 0x400017 ⟨(fork 0x20407 ⟨(certified 243 0x3e557e994eb37faf6b58f6b58ca1fa1d766aeb15b7575800448376ca759bfd676b597dad63fdfaa1fa26f669ab5e719fab6e9ab010a826ed94eb37faf6b58f6b58c287e879d9aeac56dd756001120dc020846b8041091702b1965fd57f345818a72fe596eb37fae2924d756b2ef3f5124713fb35c58adbae2c002241b81a2b589ff537cd1602cec603f4f62924c8b490f594e51fc4ac6377f929b0e656b2fe465397f09256b13feaef9a2c020442b804088970164753970ed38c2499be24ed9a6b15c1829978fd268f39bffe253333560230105c042003b9276b01ff99a71f86632cbfab6e68b01d4e3f24ed603ff2469cbf84aad61dffd5373458a70fa95f8f6597f1d1961dffc24865917ff596301f1b0c5bf0c300bfc52ddcd160112215c022444b826b2cbf824acb13feb58637817db4d165ce37feefbe2a72ecb1766301f0f3f416e74acb0090806e6959626fff04d59627fd4cd345905cdffbbefac8e65fc635acbf82491960b7ffd54d34582724e74217ff339c7ffe855ffda2fc1369627fd74301f98603f463170879a9a2e13c07),(certified 304 0x1534d958a9a6bac54d33562a69bab00a208ae0144125c042245ba8f24fd5b4d75aaf24fd5b4cd5aaf24fd5b4dd58051045700a2092e043a30e5fd534d95a73ab2fea9a6bad39d597f5a7565c4eacbb5d1610334cd5805104970108916eabd9a2c165dd9dff54d371619dd59dff5f1f687e83bda6e2c0877ab1f857c7de745820cd3716a6d9a2c0cb707f8b336e30b6e13f24a9be246dae6b17769c65bf41769c61ecd3152f07fa9978bfd095b9818cc4770208816e4ceac07fe56dc7e125d584ffd5db3458099d580ffc9adcbf939c37fe26dab09ffaab668b019100ae0122005c024402b9f9288ffff95bff66ee47fd57a67ecbd33f212cb9acb8cfbf2cf7e4a83ffe59e19ed7695926d589bffc124b589ff56ccd167dadff0d718ffe2d4dd80fd0fa0a6ec07e256d9a6b163a301f238e0f238e31a238e318bc18048007724dab137ff935c7e16eed66ff2d424fc2ba3ab2eea45ba916ea4584fccd936a999a2c5385dfbebbf7d7b58fd656b2fe12dac8ffaae668b298e43ff269cdfe365ac38183007ffe12c0783e478e0515cd98b67e29878fd21c0f23fe259d8c00ff21fa17e131ce687581ff36ad679ffc24ed647fd4d3345904cdff269cd7fe6cb9bfc6b5589ff24bac0ff87f6118ffaaa668b6cf81c13927)⟩),(certified 115 0xda85fb77c54e94d62a7caeb0010816e4dab01ffb77fb297e26d597f5684d16d9847fecc23fdbbe1658d627fc25f6a2d47679ff6617b30a3f50b970db58b4ac9b5603ff05b21713feabab58b7ff39d63f0af2516ca45b291625ac50a007fe19f2964daa4268b000900ae50b8affdbbf42e5ffa517e092d647fd561345a9170cfff48b8affc4fbe573597f2cd9acedff5dfa4583dac5d966cd607fc1256b23fea609a2ce854bfe27df165cdfe1dac07fe27df1ccb23fe266591ff5504d160030205c006042b967)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k13 : CertifiedGoal eight := ⟨g13,(fork 0x400017 ⟨(fork 0x24427 ⟨(certified 180 0x2ca759bfd5b5795a653acdfeadabbadb29d66ff56d5b56d97ab2feadabeac020846b80410917010081ee0476acbfaafb68b00cb759bfd5b57c5815dab2fea6eda2c0cc707f8b9aa3d171c0ae39df045e49fca2e6f8edaccd5672ffd822f2ae8d65001fff84af4c5086022103dc080227b8b99718dfba1c93fc4f1c5759744f4f113c7226e980409017253ac0ff95c71f848bac8ffabbb68b099b8fc94eb03fe4d8e5fc9ee1bff135359d7ff5576d160302225c020442b8040889701713c7596e307b8bd13c713b598a10c024003b8b5998c13ff767aed1885fe5b8c07ff1386d70792dbe66ae33ac7565fd63ab23fe11dab2fea9ada2c178262ff8a59e3f4eddc8ff8967707d58c6f02c92635d597f1aeac8ff84d35627fd668c07d74603e0676ada2c022442b80448897),(certified 256 0x3369bfe57ac1ffabd3fd094b17958084a58bbac39224fc84a58b6ac04252c5f56014010df2380840877022f49bfe37ac1ff8ad3fd094b17958084a58bbac1b96358b7ff212cb1acb858d65c035ac5b5791c042043baadb68b001094b17c58129d63f2962f8b5336d16557047ffddf7c54e5a562a72f2b020800ee2a72e6b15397758a9cb6ac0c6020b81040077009010ee4ac6b01ff82431ac27feae6da2c054e5a562a72f2b019000ee2a72e6b153a5758a9cb6ac0a4020b80c800778ce4ac6b01ffddf7c9ce1bff151e4a1ffacf24d3ffc15cc359bdfb08eaff7ec23abfdcbf437e52c9b5536d16f9c638a7)⟩),(certified 84 0x167dfb3efb77c5abd0af403b59982c5d049f84a5b9a2c438117908b3bd6422dde81ed6660b5216d16527037ff815396958a9cbcac008227b8b9cc637f4ba6fed18de56b1807e07d15a721f9259d26ac002480b93b581ff13efcefdf129ac8ffab0b68b5243806400ffffa5d2ff89f7fa5d7e4ed607fc123ab23fea82da2c006444b80048857)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k14 : CertifiedGoal eight := ⟨g14,(fork 0x400017 ⟨(fork 0x204447 ⟨(certified 294 0x2eb34fc251063735ecbf84b2dfa53f40869981306425ed1b4129260212215c042444b81156ae7e128831b26397f09727d43e80ed3303c923d9b1f6738f2a248ff2a248ff6738c044583212f68da09493010910ae0212225d4d7b459f70bf0ad0c55660114645c52262903142180849017010920ae040113dc51662adae6b000911ae280314718a34c082001b8104001714b18a94c53a60114635c0228c8b8180d4f7020089ee0102405c90eb03fe2465cb7fe25b591ff575ed1602b431743ec5f144702bf4057e89facc042484b8a44c52062843008a312e0114635c060440b8a2cc55b5cd60012235c50a62ad3156180850897010a11ae296315298a74c042482b808490970281012e0302205e33921d607fc9ae1bff2465cb7fe2dac359dff55c49a7ff82be9447bb11dbfbb11dbf973f45fccd936aabda2c060444b80408857),(certified 343 0x7ec7e129aef2b09b7d97f095e9853ef92a7c69ffeee88eae3d9beea8eb7871718f61a23007feb7873bc3ade1cef0e675ad68ba5de2ff425abd057a0de230109202e0212415c02524633234fc2560604099a1eb1fb269bb28e01fc233e123e4d1c3dfa3dfa08d1cc0230ceb80461a172129e3000a21ae0014445c02540635334fc25fdf457e8043dcc0d5e3acb87bf43dfa010ed7a459f6049ea269815fa010239804880172129f30108106e0210205c02535df5635334fc25335f56046190c6021020dcd2f58dead3e288e8a2380a16bda2c002446b909539800510d7000a222e0104235c020848b808040f70201eb8fc2535de5613b5cbf84b670e17d0045f4c73df250f8d3ffdd511c5eb8eaa8e978717ae23f4bc3e4fd4bc3e4fd292d6b45d2af17fa12ede85bd06f1180849017010920ae012923178327e12b030204cfb211b8cf58eee622bb708f5dae837423008c342e4253c60014435c002888b804bdc459b88b005580c5e0c9f84bdc458a9fb41d65c03fee60776226ec45a70cb9cfeec8f5d5d94bfae8088b5e916425ee22cdc45d7415d0f2f9808408370108102e0104245c040207baaef68b)⟩),(certified 189 0x2bef95f7db3397f0129b4b0bd9672feab933f084a6b6c2f759cbface4cff3024fc25333617b26709fface4cfc129b9b0b000a11ae0014245c004227bac9ce5ff6738fe8f4cfee824fca7a5caff894de5c5ac8f39bfc084a18d6579cdfedaf39bfda8927e12b13366e7027ff812ae3000a21ae0014445d6479cdfed8f39bfd98127e129b6b8b0094df5c580049097000921ae002113dc4381d8a72fe025da32fd708b03a1d0f2da585ec94e5fdb2b597f084bb465f8743a0e8656b6c2c38a72fed95acbfd5a49f84bb465fb6b18dac61d0744bb336160014245c004227ba82f68b)⟩)⟩
set_option maxRecDepth 100000 in
private def k12 : CertifiedGoal eight := ⟨g12,block_compact (ts:=decode 1 0x24447) (out:=[g13,g14]) (by decide +kernel) ⟨k13.valid,k14.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k10 : CertifiedGoal eight := ⟨g10,block_compact (ts:=decode 1 0x20427) (out:=[g11,g12]) (by decide +kernel) ⟨k11.valid,k12.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k6 : CertifiedGoal eight := ⟨g6,block_compact (ts:=decode 1 0x4002257) (out:=[g7,g10]) (by decide +kernel) ⟨k7.valid,k10.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k15 : CertifiedGoal eight := ⟨g15,(fork 0x400017 ⟨(fork 0x4002257 ⟨(certified 250 0x3731fb731febaafd335c1feadb98ac33dc7eb69fab7d4e0e00fd34fd137b6d15880040f74cd707fab6eaeb2cee57fd5b74d5965dcaffab6ebab0ebb97f5f7073b83aa7eabb8c42edcd56410111dfd3f07090010ee04a9fca2c33997f19ccbff3aafc3273925fff56da416195b72bfeb2db8c17d05bf5fb496ff0a5dbc82c040207b966b737fae69c31a73f41e0e17d1fb496ff069eda51621c094b7945d24cce8fffa921c4ffd24cc4ffa8c397f1cf7c5c8d3858c93007ffe4efb83fc4b43eff4a5f034e5bf3718fcb21c8f83a493069c0ffbe5d87fe253de51669c239d6abf13ef8bb67335f9529c4f968859cb62c58e9997d838a8c3989ffdd0e31833a4c58000c837165c1c97990fc5a72e5c1c4bcc632e74b8b0100896e04a76ca2caa1c5bff8e998affc4fbe3a665fc929c0ff82513651649cb19867ffa46675ffcb072feb1997f3b297e25176516210101dc420201b94972ffb4a8ff525cbfed2afc0945b145bad567ffd6ab3ff03cc63ffac325c43ff8b35b94613007ffe097fd0b0c972efe85ff42c26d92f0b02524c5162921c5bff8697017ff8697017ff869701ff82544c51639d238b765fe6fa8e66ff025cc4f2e279661863928a2c420225b88404477),(certified 279 0x49c99fafa59e03e81f42dcd7656dee63f5b3d33d06335d75a8c2cfd7f8ab19e83f9ae6ad46167eb67a19e8359aeeac020846b80410917010081ee59dacdfeba5faa5fa1076eaeb4ced66ff5fea2d4bf422edd35699dacdfeba5fa297e845dbaeac020846b80410917021d4e3f5e4b3ee5161de3e9c7de3e8ab99acad3dac7eb0e8743a1d0742fccd5d69ed63f5b6b1b6d16dac87e1d0e83a2be669ab0082122e020103dd53e945869989ff1a6627fcb1a66317ffd7b2aa3f36556b3f5b2ab37337864cd361619ab59dff5f4a2dd28b03a516f7a23f6cb8b02a3dccbf80af25147e77aef7251677b928bca45871cc9616a5b4a2cab981bffe8d9871fff752afcd96dcd7ffb2db9affc25fd22cd9cce7ee5fbcbf4e1fa2fd730581e27fc97efe5459fd2cf17fa43b391ff12fe917d0ab046301f08184c020082b93b581ff276b03ff3bf7c4a6b23fea7b4a2d6d989dfffe8547f81e66ffe855f93b581ff276b03fe1346b23fea2b4a2c060444b804088570081112e6d2afdbbe2a72ecb153a565808140b7248d603ff6eff652fc491acbfa9d928b2933247ffecaa3fdbbf463997f2962d8b248d603ff040154a4c96a264a2c93a8730cfff43986bffc2b986dfffa1ccbff4a2fdd92bf125ac8ffa8b928b5239867ffa4730cffe0798c7ff6c5e65fd692758431a800fffef56cfc4b366b12ffd6aa3feb551fdafd6dfaeb551fad7e93564b62cd9ac0ff824ad647fd4949459ccab3ff03cc63ff81e66ff0ed603ff0ed65243007ffff6c8b9ffc4acac8ffaa2928b0180102f51c73a47)⟩),(certified 135 0xd33bff4a65fc55d6e47fc25ad3077fd2997a532e21c02d2b8e98fcac953f096b4c1dfeb4c65a630fa01795800084772f97cbe5f246b03fe3508bf56805160d33bfeb4c7e374c7e096ef5498a5ff5a630ea8053597cbe5f2f923581ff11707d41f60fb07d0da0164daa4028b60ea0e7bffa26287ffe8989ff009560145cd31fcd31f9334ceafff94016c59634b9bbffc094804c58000c8370094c0145a698fe698fc025500516200313dc400625b880044b7)⟩)⟩
set_option maxRecDepth 100000 in
private def k5 : CertifiedGoal eight := ⟨g5,block_compact (ts:=decode 1 0x40017) (out:=[g6,g15]) (by decide +kernel) ⟨k6.valid,k15.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k20 : CertifiedGoal eight := ⟨g20,(certified 363 0x1272ff4439bfe88735ff85cd632fe76ae47fc4bae89394fc58d65cb1acaf96b195fe835eca2c097b334d731865fc15d0cbfaa42b8b6cb223ffc74ac8ffecb25ff598627fc0e532fd65407e6a03e00bac15c5cc702a936c36e5a7ffd54dd75880844775e4f9faa83070db969fff5537356221503dc555f7560e1b72d3ffeaa6eeac404223b8051045700a2092e1c6197f03ba197f55ed716131adceffaf4d39b46be9fa0cfd9a65cd624fff5537716220312dcb8c32fe06a8c322ffea6dae2cb5b8fe98e0ff052ef17fa760791ff12e281ce87ec5049defd58c623f7bf6f7e8d6359ebfe8fa2cec9ce971f91c71f849a5cbfabb6b8b0091002e0122015cb5b8fe74390ffc5a28257f0973a5c6038d65e2824ef7ea98e3aff01dad6d359269701ff824a8716ffead9ae2c196e0ffaae17fc61c32fe49a5c07fe4e71f84a99ae2c53945b8affeab8feab8fca32e03ff8b0f3f090cb91ff55cd716525b8affc46dc0ff806de1bff4251e60eea9fe84b235d04bfd53ac47f5b8c47e6b719afc8c6304bfc8e856723089010ae5597257ff9ab2e07fc24ac391ff534d7166c9c2ffec439affcda737f8d62e5fc999703fe12b1723feaa9ae2db3e0704e49c4c7b1fd70c7e2b6e3f0fd32fd57f5c58a2dcbfd70c7e2b6e3f0916e5fd4df5c5847131ec2ff8084b5cf63a5c303e230bc12eb127f9732b2e39c5e12d50c56dc7e1fa65fab6eb8b0b370bfeb371f8f7b1f8eb71f849372feb2706fc1b9837e1cc5bf137775c5a8758e2e958afffa56fff4b2fc7b0cbf83b4cbf5d2a13e36a15f832d35716211100de63807)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k21 : CertifiedGoal eight := ⟨g21,(fork 0x4020007 ⟨(fork 0x400017 ⟨(fork 0x4020017 ⟨(certified 245 0x7071faf38cfd733c70e89c613f838ec62bb9aeb3cec5233f5cd71e448e8e1c1e1d148c79ae38d3d4c5b38c6113c37e1cc633bf49470193dccd58c84105762919fae878e1d0a4613f839f75f562bb9bab3cfe9f83811d072feabeee2c17071f865e72feb85fb4bf66e3cc3a5d8e32f3833fe17e8fdfcc31b9c27feb90e3a07e979c5e3d8c653f40fd79fb03f487f7371679c0ae8397f55c6066b83fc516628034eee38e7ff51c6142111dc07dcc4fc4a64c242042b80fb958dff89501b4b24fd61eec63beddd8c77c2bee5c3a1d2bee0aff03ada7182461803ff33b29884840771b00082e140001dc9078bfc9078bfc25dc2ffabbbb8b05d71fcd1c7e483c5fe483c5fe1a51cbfaabbb8b1180002e69c2381ce3f1639c5e3675677fa7e8d2eb2e167565c78b462833161e871705b821fe05e1cff0d98e31bb6dd7588c84477156ccd580c80417009000eeb18397f58c1cf7fe11d072fea9aee2c4c8397f01094518090e0791ff12eda309f2ecc609fc0f1e503cecc6379753875fe26eb9800804370e703fe35839effc2690713feb2d80fadb01f00656aee2d43ac7),(certified 167 0x58e3f01094f1872479f909712474e97538bc892388f7cc04254e6014010df2381dd0cbfaadbb8b01c71f8084b77a398c65c8b47377a24493021e865fd5898331c7f59c11ffe2ccc6319df2718cb82dcd6296dae6b17318c607c9c632e69a70b7358bf38c51a6241112dc53a60630105c082003b92b4e07fc121a723feae6ee2c171c7e2cb8e2f198c633be4e319705b9ac69db5cd62c5f40f19c7157fa8e88fdb9ac0b7358f1b4c5586420133dc53a60520105c064003b92b4e07fc9ee1bff097a197f5537716f9c638a7)⟩),(certified 93 0x347efa2fdfd1fbe012c6d3d0b745ebd0cedb345804be5fa01d812cf8656f9a2c400205b819d0cbfa90bb8b5372fffd4bf7f52fc55b34d62adbaeb15c184104037157ccd58c180417082000ee4d717f935c7e128e17fd585dc58325cbffd42fd641cf7feb20e5fc9ae2ff06d072fea82ee2c406000b907)⟩),(certified 385 0x49cbfd9f7c5b8fd75dcfdffe1ddc47fe25fbe212f5e81918d74ee04fff6c0f2fe04bd7a0671362ef9f812f5e819b8cc02225b980444772c9ee77fc04bf9458256dae2c025f74eebbbb5ac17e1ddbeb8b68ec9c0ae865fd417dc58004a48c66439f84ac0c081336bc3fb31dd9477b37982642321cd422265ba8444c77212fbaee8ee84178cc02225b980444770095018d4c73f097f7d15fb38c57f82e9e04cee604399097b5ac6eec174f36b58c48be741ff3804a6bbeac6cce397f094cd7d581186431d07212fbaee877421ce6601112dcc02223bfa7e0e067432feaccc061839f84a20c664c1d7f09653f717e997d05f4cc2d3f65389ff4c19097728b77597db94587724c842225b9084447703ba197f50c60ea71fad71f8a2cc50065dda71cffebab180faaeb8eed38cfeed38cff2fa2ed38cfeaeb8f1ff2d6718904447714b1b0924fd61eac63bedd58c77c2bae5fbbdd2bae0eac9007fe774575c254a007fe70e53308880ee3600105c280003b939c5fe09570bfeaebee2c0581e4f7740432cc50a65dda71cffeab4cc42265b8a58d84927eb4e58c77c5cb18ef88f0fddee974e10bfeee8bb7194594c842203b89400417118000ee4e717f939c21ffe48d394ffc43d0cbfabb31180002e69c23807)⟩)⟩
set_option maxRecDepth 100000 in
private def k19 : CertifiedGoal eight := ⟨g19,block_compact (ts:=decode 1 0x4022017) (out:=[g20,g21]) (by decide +kernel) ⟨k20.valid,k21.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k23 : CertifiedGoal eight := ⟨g23,(fork 0x400017 ⟨(fork 0x24007 ⟨(fork 0x224027 ⟨(certified 204 0x2cc38fe069bfe2a1e0ff109739cc61078efc0f38be4fa785cb5da56160bcaff84a6b69ac004043b9267301ff824ad30effeada6e2ca34385a3007fff45b9effc5dab0e07c1078bd27d3ed58703e33f43165381f32c72dae2f2657312fe2657313e40d03009000ee29a314198abb66ac064020b804800778ce499cc07fe4e71f85ba7633bfeb51f32fff0553364daa69b8b14e52c38affeab8feab8fcbb980ffd734c8ff84a6984ffd574dc594ac38affc761c0ff8071e1bff4251e601c786ffd094518448085700e3c37fe84a04c5731c06b1003fff09663821ff63cc763cc663821fe99dac327fc22a99800804770010086e50f3257ff9bb4c94fff8499a613ff5353716452787f87bb0bfe6d39bfc6b1ccbf921d301ff84aea613ff55537160312005c062402bee7),(certified 263 0x136c3831fff5ae6981ffc75fbb2fd734cacff807827f5ee63361cccff8b6d33656bbd47b7faa99aeb5dea9faa93080910ae1d21c38064c01fffaa999ab622f8bfeaa0c242281b964078494cc01fffaa99bab2c90795ff555f7561012215c020822be670100916e1897984ffd5dd795af384fd5b1b64b919b3ffd5ccd758404889762909fae6a8e66dc6478dfe1fa2908f35471bfa9a649dcc295001fffab999ab0908a02ec5213f5775f565d27730a54007ffeae66eac202444b80410457cce020122dc09635cc35ffebb34c0ff652fa997f669959ff24fbf8abea5487f89fd3365698d730d7ffac388cbc9f7a997e1c46567fe4fa752a43fc45699aeb4c6b986bffd7fcab10e2313e1ae66fea65f8711959ff93e9d4a90ff15fa666af33808048b755f371613070e0c7ffd54cdc5a6330e77fd78bf74d39ae6bb5b8c22fb3080910ae1975cbfaf693acb71bcfd8aa6f83adcaf975c7b49c85fe6594e466cfff5c7231a4ca78c3918dbfe4a8e069c657ca72332bff25472d3ccdc584048897020860f0c7ffd5ea8bfe15d4c8c4f85f7f2947f53230892600ffc2fafd35fd2a43fc5be99b8b546654c38e7ff198e0ff1622f1781db88fd3853c998e317ba1959478469003fff274de25fff936ae57ffddc27e2535de56983b72bfeba9c304b0f313e0edc2f83b70be679cc1fe03b70be675c7aff316818888c0f70200816e2db6e17cae337a2fa1f4b31401829c78bfd2dc2f23fe25d671925ff289e73f88e3d9b2cff88e3c471c12364c242042b8a58c14e3c5fefad19f8950180448857030188ee040102dc020441b925e607fcae38fc241e647fd5dcdc584cdc7e497981ff26c72fe134b99d7ff557371781c13927)⟩),(certified 278 0x2d0e57fd6872fe3369bfea50f97f6a787378e0f37a5c1bfbbb7078de39c7f53c3e9ed94fe1676b5a2f57a7fa12a2302d4f8fd0265adf1fa08cbafcf2fefb18fb8c76e31c358e6216132dc42c263b9094f18135e91671453e4aa7b315cd95c700a71cc228400b9096765c647d4ed981f2278e28df303cae3e5689f951f2ba5f8053986431d073ea23f151fb4a7f251dc94705bb5ed16200110dc84a9cc028021be47010810ee045e937fd499f2fed0f0e2f1c1e2f4b837f576e0f0bc738fe8787576e30a9b5ad178ad3fd096ce1cb98dd6aaf18fa22e2302d0f8fd0265a1f1fbfd85b488fb7dd3e9f97c7cbe38cd08c42c263b9094f18135e91642597665c2eccbedf48fa1db303e0b2e07c7ebe791c042043baad9b8b03a1caff874397f7d74b8f28d6418398d10e49817e17ee51ac27632e3441926a60ca5871cfff55c11ffe2ab314218104007714598a00c54a60630105c082003b804808772576603ff04876613ff57337160e90e47fc75385ff15598bab6e3175996fcf9fa22443019000ee2cba1c0f871f42d9662853165d563be81e3d6892cc6eab05648c01ff944961e4ee530290082e032001de3392bb301ff939c37fe16e7319bfd6a3e65ffe0aa66c9b5533716f9c638a7)⟩),(certified 161 0xb3ef888716ffe221c4ffeddc7ea3d33f04bf855ad5b8f4c7dfc569b4803ff29d6f87fb76c16012f1ead118707a1ecc63de851b36d16012f1ead5b8f7fa11e3f9d613eddb45900044f710e057538fcbb3197f04b1d232eb53a461c1e8bdcbe8a73586fb36c16a426e2ca4e06fff508709ffd1391ff15598b2dfae9fa9ae610ff05bf453886004102dc53462833156ccd58018c4770020816e001220dc99cc0ffcefdf092e647fd584dc58321cbfacb657ffa592ffec0f1f8581e27fc97ef971ce6ff38b367e25b2fdb30e2f81e3feab57f10f32f03c717393c49d9ad2b0b169cc3ff84a6b69ac004043b933981ff05b1cc66ff158d38b46400fffc154cd936a826e2c006402bae7)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k24 : CertifiedGoal eight := ⟨g24,(fork 0x400017 ⟨(fork 0x204027 ⟨(certified 187 0x2c1cafff6bafc5d671d7f097f66b04a418c20f3f0965bf4a7e8d9718674cc61079f84bfa8595e8ecb8fea162249394f21c08aace3afe12f6cd60948315c1c7e12f6a1693edbdd84afeed858a94ce43a8c32a83923ffc2b431489a60e5cbfae870c19c70be0e5c60e5c715d2fc072e3338e17c9da06221001dc080205b8b365c8f84a39cfc37966280314b18180c4770200816e010220dc9dcc0ff8253991ff575b7165a07247ff85dd871782e0e3bdc9f329c62bf431489a60e5cbfac1c302bf41cb8c1cb8e292c6fc0e5c738a66475031089006e030200dc5ff3abcd9723e39f43e966285314b1814084570181006f19c9dcc0ff935c37fe16d658ceff8afb8cbffc154cd936aab6e2f03827),(certified 245 0x3072bffb8ebf00e4b73bfe129aef2b09d25b9c3ffc257a61dc1cdfe12ffa16aefe528dff7f42c4dc46221002dc442003b8c1c73f094918ca0f3f095818ca0f3f0975d574ae83f78c402421b880484171938e7e12a031a820f5fc25fdf457ece315fe50443c143b98d4107afe12cccb8d5d9c110f0ccb8c4dbe741ff38cc553f094d77d58d9db72fe1299afab1a41e7e12ebaae857421ce6201210dc402420b80410457cce020122dc085718cbf89db97f129aef2b08e0e6ff095e9888400771638e7e1292319c1c7e12c5e82f7212bf8197031009082e0385c627fc25b7318dcc6752abc0f30180e0cb9dff097f90b7642d53f45e832e155003fffe847842f73fcf99c040245baaedb8b)⟩),(certified 124 0x2bef881c5bff890e5ff618e4b7ffd47267fcf7c425f2b3c6dfa1b7e86b6b6c2f646392dfff55c99fe1e79f84a666c2cee94e0313007ffeab933f04be5678dbf5b0cf5bd6dfbb0eb186dcd8590040c772008186e1939c07fe73df109431de4d9fae98e5fc09589aad44fc0976f42acb8fb6160db71880484371009082e21c0ec66302a600fffc994e6ffd5fbe212ed4d47e5a9acefa5a9ac4db5b616b117089a600fffc58a73bff461e7e12d4b8cf7d274dea839cfcdea9718d1666c2c802061ba82db8b)⟩)⟩
set_option maxRecDepth 100000 in
private def k22 : CertifiedGoal eight := ⟨g22,block_compact (ts:=decode 1 0x24027) (out:=[g23,g24]) (by decide +kernel) ⟨k23.valid,k24.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k18 : CertifiedGoal eight := ⟨g18,block_compact (ts:=decode 1 0x4002037) (out:=[g19,g22]) (by decide +kernel) ⟨k19.valid,k22.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k25 : CertifiedGoal eight := ⟨g25,(fork 0x400017 ⟨(fork 0x4002037 ⟨(certified 183 0x4f63f37bd8fd549b69ecb6fffaf591606fa13d93dff089a6ebac800625b869b72feaa0c1d3d96dfff59d95971facb09ec9eff84ed37356020302dc34db97f555f7560e9ecb6fffaf591606fa13d93dff089a6eeac800625bfa7e0fc86bf7642fc231865fd53e5c5857b2ffd6cbf4c57b10ffeb3bef5b2d04427f0e7d9a62b2b14a4007ffebe645871fa157b2a89600ffc57b3bbfe8e90da6ee2c800625bfa1afdfb0bf0ac6197f52d9716abd97f55ecbf874ecbf8561789ff29f7cb18bc0ff909479b105928ff94fbe58c5e07fce6f39f8961e893f935acacffc074bf2c38c18ff958c6f776f7ec094f030b919580085726b8bfc919729ff84a385ff53d9716b4760b18c01fffcc766ff98ec8ff86a7297ff935c5fe48cb94ffc348b97f51597162300005cd3847093b193fff49d9bfe93b15ff887be766b91ff212fa517ac6be935eb22dd26b1be81f46fa11eca7e4d59aecb5ac32fe08c6197f51317169b633ff98ac1bffcdb07facc313fe0729d7ebaa03f3501f005d4a2e2c420203b88404037),(certified 313 0x53b23ffb129ceffb61dd84bffc4dcb45d28f17fa12d9c2bfb6513ff4aad5d12e17d958110646190c60106115c020c24b909417d75a3dd8fc4bf7cb33e3f4d3b45909417cd5856867f4cdb459376d160104105c84ba802617dd580410457cce020122dc0573d8fcb9ec7e9a2e7fb6e38c4f18d1e632edc70780b5665a2e9278bfd09697d39f7255617a1cc2fb2b0220cd331cb8998e5c06930c020c24b909417d75863ecbfb0fbe58df1fa69da2c84b4e6345f497d047178850be6af33808048b754e9716127604fff12761dffc5fcaabf6baa1abfbe556a85be18216d859392761dffdcf7f292cfc84b0c9728bff5a83581e42fb8b10e022e8c8ca7fb72fb950b519197542df0e10b6c2d4b25c5947b037ffd0f60ac400fffe89d84ffc8ccec155001fff94177658a3079c3ffc6303cbf8325cb857496800fffd4fbe2ebbd8682003fffa5de2ff425cf7447c03c77e0f41e80f435b944ac01ff88a85b596160320dc1c68f6525b2003fff29f7dbafb37fd2ef17fa1282ed8b3b5ac13ff282ef8b0200896e040111dc4fbe27df267303fe125cc8ffa9e4b8b166c14600fffe66c8ff9199d82aa003fff282eecb0c60797f29f7c5d77b0d04007fff4bbc5fe84a0b6b2c2a0444b8383b61263007ffe53efb75f66ffa5de2ff42505db165395827fe5215f16030210dc060420b89f7c4fbe4ce607fc2282664b514971781c13927)⟩),(certified 97 0x9b13fe26c4ff96636c98fff8d078fc4b1b63036c6a6cb807524982c4ed8fc12d9e8652ac21b24d16022e94d6294d607a01b49260b5201716a6c4ff86d97f185627ff631c234801fff9746d8a5fff15f703fe12909a6b6cc72892007ffe33ce5c7ffdb9b2ff5bae827fe12edeee1a5f33876c217f02750baeb0802002f37e6fedcabfc245c2ffab00b8b5b63f5b63f0ad652fff0cc652fff9bf37f6e55fe4ad653ff12b0cf7fea802e2c400603bde7)⟩)⟩
set_option maxRecDepth 100000 in
private def k17 : CertifiedGoal eight := ⟨g17,block_compact (ts:=decode 1 0x40017) (out:=[g18,g25]) (by decide +kernel) ⟨k18.valid,k25.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k29 : CertifiedGoal eight := ⟨g29,(fork 0x4020017 ⟨(fork 0x4220007 ⟨(certified 216 0xf6547f8ad0c52262a5e0ff1094d779588844877010800ee2c471c73f80f0be43e808e7309f8d168c506602129431118806e2aed9ab01094d6cd5900444770118082e021001dc004043b925b81ff25e63f0923d95ff56d5f1616732fe2b4314818048007714d18a0cc55db3560320105c024003bc6724b703fe4ee65fc2dd33189ff15f7197ff82a99b26d5357c58a714b4c4ffaefdf5af63f5ad323fe128e17fd5757c5810f329ff8a98c53661120215c55462cb7043fe708e575c732dc39fd5bcc63b6daf8b001008ee002010dcdae2ff377329ff8495ec8ffa9aaf8b01ca647fc39d8fe2d44fc6b2989ff0fec25ff5555f16231000dc462000ba87),(fork 0x4200007 ⟨(certified 152 0x65ccbf8b95fa2ea71827df5f16fcd31c178c369cba698e25c936cd8e6ff5aca7190bc616d3972e3809ff0c3fcff3d67156cdc5bcc1a64f723feae66e2c806241b900c4817179bf72facbe82ce6618daa13dfdee71fd41cbde1c7f5073dce38c324c84bcdfb6b8c6b5c6303b8c60e6c737faf37ed2039a901ccd8e677fc2d7afb8bfcf59cb39e7022eb632e07deb951fd6c636ff197d06ddb3716f3064031205d4498195ccdfe2b4314898a40c244003b8500007714598b95faa4133014de6627fc4f806ca873f59dd01f562c9defdab259ff7bf6f7e97bf6902c3c9e8a61210215c52c63600105c280003b884008772738bfc12ae17fd5f984c9c7e4e717f8eb71f869272feaaebe2c460000b9a7),(fork 0x17d7c3 (fork 1 (fork 1 ⟨(certified 71 0x2ad9b2b1cf7cd339cb7e774e307ce1bf1de1c065b34f174abc5fe89e397f12fad95e43f76597fd6c8eff15a61dfc031c7cff826eccd95900c481717ac6babeecb2ff58d1dfe002ced30204c84bd635d5f76597fac68effd88cb7e003a599aeb2018902e2d9c38ee8cbf6ca3f6597fac68eff003b6d99ab03d9672f77b4b5eef696becb3975da597af0a7804c423212d9c38ee8cbf6ca3f6597fac68effd88cb7e0091b333564031205f8384800877),(certified 367 0x732afc50862a5e0ff2669e2cfb28fc9d3f728e7a51cdca38b96e9e2c460422bd32f11ffa12e698e238e5c134c70ff11a603c1afffabbaf2b1108916e221121dc55b36562a5e0ffc6cab7ef7a94cb7871bd4a61f5ba78ba65e2ff40e4f15ff894ccd95b626384ffd6b5ec5e0bc97eb5ec1dfe0a3e84c73787cf33656403120dc806240b848410171469810264119d2299a914cc15c734080996e810131dc84a78d893e15ffead8da3b27156981f291ff58e1fac6603e8264253335d6ccdf1b4401fffab99aeb2018906e4031205c506604099094a1b2f6c3fd5d7d75b4764e59cf38a74c0f93a7d531f949cbea98e0294732129f34c907835fff56a6021121dc042241b8ab666ac08232129999ab4c60795ff5733356403120dc806240b8ae4c08232129af9ab1701e6bff575f356021121dc042241b8c841017190820ae2953035078bc0ae75078620553d8166999c0a67855cf029cf858ce8554f606a98670a99eb24ccaca380fa318c8800771910006e4254e6d903caffabbafab68ec9c55b375604999fbb59842ee73ddacc21c9304e425333756992078b7ff5733756403120dc806240b8abbeeac0933224c024421b9094d7dd583903caffabafbab68ec9cb39e7f4fc1c240043b81)⟩)))⟩)⟩),(certified 176 0x14732fe284314698a74c52a6014010df2380840877022db98efcbb6b607c2cfd12e218a34c5ee3add8abbf753abc36fd152e9e47010810eeab6be2c063997f16ba66527fee4d6b93593d14b7d7c58117b4aa9ff60d6d83593d12b7d7c5a9333ee57ff72bf163dc77b93d39cc1e1eeb314218104007714598a00c54a60630105c082003b804808772561c0ff82430e47fd5cd7c58f985f8aacc583839717070df85ecc1e27c43019000ee28b314298b2ed8de2870723eddb18dff37b319f8ed94c0a4020b80c800778ce4ac381ff05b9ac65fc57dc65ffe0aa66c9b5535f16f9c638a7)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k30 : CertifiedGoal eight := ⟨g30,(certified 182 0x1172fe57df15989ff16c7d365517e5418efb60b156db458bd9545f95045beda2c400025b88710fdf08ab6d82d4857c5a8b97fdc85f83b32fe2ab3142184100077162b2e74ff165c8f8565ce9fe1b0ab1cad18a0cc55b33563060105c208003b88040877d9fbe09270bfeac2be2db0c97fd65323feb2991ff17f8cf01ae3fc67aee65c4cd6628430e772fe2cbb9dff1878fc2e2f37f909511900c4877101800ee2f72147e15973a7f8b2e47c2b2e74ff015d99d7f26ed18a0cc2b1f713fe58783fc425286405100dc55b335604edf61cfff3ac461fe253333562011205c40a020b880c0077001010efb3f7fb157e16c6b197f158cb8b46400fffc154cd936a82be2c406000b907)⟩
set_option maxRecDepth 100000 in
private def k28 : CertifiedGoal eight := ⟨g28,block_compact (ts:=decode 1 0x400017) (out:=[g29,g30]) (by decide +kernel) ⟨k29.valid,k30.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k31 : CertifiedGoal eight := ⟨g31,(certified 332 0x20e5fdefbe3665fc55db6162ad9b0b157cd8590040c772008186e2b33156ddc58abeee2c802023b9004043710e045d1b2fc1e803d019eedb0b16a1c6b4a1c17e5cc77e2872ad3200ffc47d117b66c2c802061ba82ef8b09cc7e291314818a10c442005b8884007714018a38c51a6401011dc802021b8a58c54a629d3010800ee021000dc55ddf562adafab14a9900404772008086fe9f838480087702291314818884007714018b1aeb55df80dbf4379c6401010dc5a5f5b6abbf1b2cf0b3f44eac62d2fadb75867301bfe6cb3c76aac69ca6021000df838480087755ddf161b98fc5f4aaa7f01ed42edddf162cb1cccdfe0e7ebe556236daf8b17d2aa9fc2078f50db7d7c5ca790e045e4aaa7f320d750d3777c58bc9759473337f805fad9558adb6be2e43a8833a9d7e15a18a44c5206221001dc280003b8a2cc500629631b00082e140001dc420043bfedabfc126e17fd5d77c580ad0c52262903208800ee230001dc51662853161c381ebb2e363ea70e10bfebbb32d7f8ff58c4a0020b88c000778cffb6aff7edbb4ffc5b586313fe2bce32fff0553364daaaef8b1180002e69c23807)⟩
set_option maxRecDepth 100000 in
private def k27 : CertifiedGoal eight := ⟨g27,block_compact (ts:=decode 1 0x4020007) (out:=[g28,g31]) (by decide +kernel) ⟨k28.valid,k31.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k32 : CertifiedGoal eight := ⟨g32,(fork 0x400017 ⟨(fork 0x4200007 ⟨(certified 321 0x3765fec7ef864bd953ffd556d85a637621ffd5d98871576d858cce70effebb8d3f56783fc42535b616d98e0ff575b616400111dc800221b8accd77b67e25fbe2128636cd2e6ff575f71749e238876daafc22ee0d47e3be85c1ac081bb6c2c673d89ff03af607fd4de0ff1097706a3f077d0b665c0876b6c2c274e6ff19af62e893007fff535ec512600fffead5cfc2aab6c2c800223b9000443752c5f16b765fd6ecbf87532fe2a63ab1ee4cbf74f4c01fff839ee598e9003fff0c9771635864007ffea7df6c9770d224007ffe4251e6040100dd578e15ffea6ceac7b932fdd74c01fff8edee1369003fff6c5e4d7ffd4fbfbd429afff909451984044772b0010ae2aa317ee7cfff59f7273ffe997716311803fff53ef8b977097ff9094098800481715777c58bf73e7ffb67b81ffdd5a700c801fffec565c02c800fffc25106040100dc280023b85000437d9fbe4ae653ff09270bfea78be2d36c67ff3266ff9932fe0e9ecd7fea98d883aa3a200fffca7df6c9770d224007ffe4251e6430100dc53660e9772cc63dd4007ffe53efef50a6bffe425146420111dc0a0042b8aa8d87327e53ef8b977097ff9094098800481717b18feef6317d867e087b6be2c6c77b00b2003fff097761c62ce6f69fa17d867e058a662201205c460023b88c00437d9fbe4ae653ff082b5b661ffc154ccc96a28be2c460000b9a7),(certified 247 0x3d8fc989d887ff555f656d87b35ffaa930c61eca9ffeaa0c3257b30ffeaabeeafd3f07090010ee2aefb2b995c8ff8395c8fff3dfb689b7e9ba78bcd29fe84a6becad316e47fd5d7d95888048b7110090ee283304bf7c813212943518a87fabafaeb54e400100dc572614fbe4119094d7cd5b65735ffabaf9ab010090ee020120dc55df75614fbe7e7d7231c79f40674cc8930081086e42535f75699572bfeaebeead5390004037f4fc1c240043bb2957e11577d95ed7b07fa8b34ff0fbe7b2dc5fb068f8367cd54f07efd19acd3c5de54ff42535f656193737faaafb2b1100916e220121dc506621ef902642528693950ff5526a9c800201b8ae4c43df208c84a6be6ac325b9bfd713f4113f4d9fa0db41808048770100906fc1c240043baa72f8b)⟩),(certified 97 0x1f7ef89313ff4997f1645b13efbf400ba933058dc72feddb1f842516cd1643ac5fca499a2c800225b887157b305b6473bfe591cbfd654ff094db305aa7157b3458b31c7e1094db345aa710eddfbe11b5189ff93e9fe0aaf660bd955f966bf477e8d7ecaaf7f1509f2d982d53a802f8b)⟩)⟩
set_option maxRecDepth 100000 in
private def k26 : CertifiedGoal eight := ⟨g26,block_compact (ts:=decode 1 0x40017) (out:=[g27,g32]) (by decide +kernel) ⟨k27.valid,k32.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k16 : CertifiedGoal eight := ⟨g16,block_compact (ts:=decode 1 0x4002017) (out:=[g17,g26]) (by decide +kernel) ⟨k17.valid,k26.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k4 : CertifiedGoal eight := ⟨g4,block_compact (ts:=decode 1 0x4002237) (out:=[g5,g16]) (by decide +kernel) ⟨k5.valid,k16.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k37 : CertifiedGoal eight := ⟨g37,(fork 0x400017 ⟨(fork 0x22417 ⟨(certified 233 0x3e557e995ee801fff576d5d62bbeaeb000990ee995ee801fff576d356189e17fd5df4d58084c0f7b4e2b4e3f0ac7697f55fd3160629cbf966ddd1414007ffeaeda62d69367eaefa62c022681b8cd38fc347744ffa9be98b1494e6ff156dd75ccee97f2329cbf8493ba27fd5df4c58e748e363985ff1573d358475c20c600fffc14d3c7eea509f89739da5c08fa02cb4f5d60212105c55ad5d6003320dc042003b924bd01ff99a71f8663b4bfab6e98b03a9c2ff8ea71f924bd01ff9234e5fc257743bffaa6e98b14e3ea52fffd4afc7bb4bf8e8ed0effe1243b48bffadb22df8dd22df874805fe296ee98b84f01c135da5fc1257689ff5ae91bc0beda98b1738dff156cd658ba1c80f9b9c6f3f4f3f4266f6acb18e695da26fff04d5da27fd4cd4c58594e43ff591ccbf8c7ba5fc1248ed05bffeaa6a62c139271d0b7ffa157ff64bf04db689ff5da407e7480fd99170839aa62c022241b80444817),(certified 277 0xaa4d3a30e5fd634d3f617ebadd60eb41805104972ccd74effabbbaeb0c66ba017ffd6343448d74a2325803ff0d0cd743449600ffc692feee6ac028824b812e6ba267ffd7ae4b1d1d23ed72477f84cd375d65cd744cfffac6935d2e563a47c35ae48eff0c1a6e6ac028824baaf698b059b8cdfeb1bc7d33e90fa39fa10757cc58663d37fac6f1f43b5d2864a007ffc7d1a31e883fc417bb98b0228fb88ffe7b5d2fe158de3ef127aaba0923007ffc7d1ae72477f88ad37316a6da62c0cb707f8bfbe9f7d004568c55a601b7839fff73284fc4b5ad74bce11d6b203e31dc7e0bd50c042001b810440b7266ba03ff2b6e3f092d7427feaeda62c04cd7407fe4d6e5fc26d5d09ffaab698b019100ae0122005c024402b8f9661ff817771f894d3d35926ae89bffc125474024007ffead9a62c5470bfe2d4cc603f14cc627c3ddcf4d62c6b203e471c1e471c611c718b9b5abac024003b926ae89bffc9ae3f0802a996a6d5334c58a70bbf7d77ef946ba26fff5ac74bf84963a13ff55cd3162937627fc3507c3fc4b01e0f01e0f00b651829878fd094e18c72ad7466fff9b31d01ff84958e84ffd4d34c58d8ecd7fe6cb9bfc6b2e89ff2763a03ff09591d09ffaaa698b6cf81c13927)⟩),(certified 122 0x36a17e2ad6a6b156f575800840b726ae80fffb297e13574bfab4298b0c766bff6ef8c766bff0b232e07fcbab8fc4be725a9633cfeb7a07d69e9ac9aba03ff040154cb536a90a62c002402ba85c35ffe125c36fffd0b8affe85cbff492fc12dd23feab0a62d48b867ff165c63ffd22e2bff1750a7e76ce47fc4b343d3b7fd76ba687a76ff343d3b7fd74207919a1e81ff049dd23fea60a62c742a5ff165cdfe12f407fe39da47fc267691ff5505316003120dc006240b80044837)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k38 : CertifiedGoal eight := ⟨g38,(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(certified 177 0x3dd97e990e3a007ffd5cdd75ad23cfd5ddd75800840774c871d003ffeae6e6ac3270e47fd68f423d138707a3d0fbddcd5808844f7b4e04743a27fd57dcc582ed8fcb25c7400fffab9b98b5a479fad1ea478e07fddcc58008407702ba1d13fea6ee62c0cc707f8a68c50a601c7839fff7538cfc4a50c042001b810004b7263d03fe571c7e126f48ffabbb98b099b8fc98f40ff936397f09a0f4ebffaabb98ba8e39d238a6b627fc5fbb2c6c3843b9e9ac55cf5d6012001dd630e89ff58c3a75ffc23a1d13fea9ae62c4cb65fc14b3c7e9dbb91ff12eec8de770780aee18d61d13fe35874ebff84d21d22ffeb21900fd61900fc0756ae62e13c07),(certified 218 0x1d4cbf0d1853f212cba0196e6bac34614fc84b37a1bd5af6305d6e66af23810c1853f212cba0196e6bac30614fc84b37a1bdeb6582bb7335791d56dcc58fa65f868c29f90966f51ea3d37a3299610bf1810c1853f212cdea3d47a6f46532c217e353373162ab823ffc51662adae6b0000802e280314718a34c082203b81044037020800ee4ae7407fe090e7427feae6e62c0ea70bfe29a3165ec607c080f23e9b69e26ed9a6b0100806e2fefa01fd01143317384714847372e311e4f13b6dd75fc7169908bfc00fea698e20f830290806e032001dc95ce80ffc9ce1bff08275ce97f0aa66e9b5537316f9c638a7)⟩),(certified 98 0x2cfbeddfabb2fe012cbaaf5ef41159668b0094cf3458000487702012e67e8bb904b1741b59668b5217316527037ff944e47fc55cf4d62ae7aeb1756422ff28fd147e87fb5abac008223b801004b724bd03ff3bf7c241e91ff5617316e975f89f7d65b3dffacb65fc92f40ff82461d3affea82e62c006042b967)⟩),(fork 0x400017 ⟨(certified 362 0x4099094c9810264253335d61b88a7e4253735d60011405c002282b8104642535b35604119094cccd586e229f9094dccd5800450170008a0af69c08102642532604099097904b3209604f666bac002282b8104642535b35604119097904b3209604f6666ac002282bda755df3160138d9fd04642504615919fd48642596fd29fa0832186e2a157f212f69b411fc6021120dc042240b810946cfe8232128230a08cfea43212e99d2e93eec12c1b6430108902ea1cc0516628031471810440370200096e4a7a07fc122f48ffabaf98b014d18a0cc5a6407c26407fcfa3e7e89bb6ebac062282b80c00837253d03fe4d70dff9232e5bff10b3053f0aa66e9b555f31751c73a47),(certified 82 0xafbf37ec7efacb39bfc87be2129a7b8b5939cdfed9ce6ff5dc29f84a65ae2c02533d7160011405c002282b81a6a72fe6afdf1094d3dc5ae94e5fcdc737fa8c14fc25d9d19674604b65ae2c002282ba82f98b)⟩)⟩)⟩
set_option maxRecDepth 100000 in
private def k36 : CertifiedGoal eight := ⟨g36,block_compact (ts:=decode 1 0x22407) (out:=[g37,g38]) (by decide +kernel) ⟨k37.valid,k38.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k39 : CertifiedGoal eight := ⟨g39,(fork 0x24027 ⟨(fork 0x400017 ⟨(fork 0x24007 ⟨(certified 277 0x147267eaa4d3a56b13feb0e9a7ec2fd52b597085a0f33964b9a77fd5d7d758625cd00bffeb0eae5174f6e51612e686892c01ffdca2c83f5f35799c096359a13ff5526592b34049001fffac3a03edca2c4acd3afe12f41e6755f33160b3719bfd61dcefb2721f5f28b087abe62c331e9bfd61dcef74ae51631e883ffba2cfaf98b02087dc31fff44927e158773a5728b2d668afc23eaf98b57c6065b83fc5346285300dbc1cfffb99427e25286021000dc080205b925cd01ff95b71f84839a13ff577331613271f925cd01ff935b97f09a59a048800fffd55ccc5e0704e49c7aadff02eee3f129a7a6b24ccd137ff824ac682dfff56d331628a73dff8b55d180fc55d189f0f773d358ab9ebac024003b9266689bffc9ae3f0802a996a6d534cc58a70bbf7d77ef976689bffd731a13ff094c6805fff55d3316299ccbf86a0f87f89603c1e03c1efbe81cca30530f1fa129c318e50e68cdfff37634251001fff84998d00bffea6a662c07b30bfe6cb9bfc6b19a27fc90e344dffe12ba3402fffaaa998b0189002e0312015f7380448057),(certified 185 0x2da313fe159236fd0264253335d6076ac65ab18028846425dab196ac600536666af2381088acfecbdab2e0bdab2e0ded6a4590976d59755f6d58c00776664ac31ebbb2fe9ae58b212999a6b03af33d89ff4099094ccd7581046425dab196ac600536666af23ba7010810eeab6662de90c547047ff8a2cc5006041001dc95d344dffe090e9a017ffd5cccc58fb84bfe29a3141980c800772574d137ff935c37fe104eba689ff0aa66e9b5533316f9c638a7)⟩),(certified 117 0x15f7e6f88d1917ff03d7a6e9c628d8e06d8cc84bd7a4ebd22fa47565c43b4ed16045e3a2cc745805349d82c0f5e93a71851c72e0798cc84bd7a4ebd2c7e82fb4ed1621d484cc5945c0dffe50b91ff1573d358ab9ebac008205b9333407ffd94bf092cd09ffab0998b5366019003fff6efec2a5ff0b232e07fcbab8fc4be4258668cddfeb7a08569e9ac999a03ff040154cb536a82662c006402bae7)⟩),(certified 242 0x1efbe5f134627fd66b8fcd5fbe4f347e425e522c12b4f71604ac4b953ffc04bb4678740e84d696c2cda4b953ffca1783fc5e68fc84a69ee2c43a82d98b05d197f0204c84a64c0fba77403108c84bee9dd017b5b35799c08424e7f724927249260aad6a459097928b77403f6b64ac29346dfa6b962c84a6b69ac0813212993032e8e30ba38c05d08c84bee9dd017b5b35799e73808048b75786f046028b31401810040b7276680ffc1299a13ff575b316029a3141980c08037276680ffff6d37fffb69bff104fb34bf8553374daaad98bc0e09c93807)⟩)⟩
set_option maxRecDepth 100000 in
private def k35 : CertifiedGoal eight := ⟨g35,block_compact (ts:=decode 1 0x2417) (out:=[g36,g39]) (by decide +kernel) ⟨k36.valid,k39.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k40 : CertifiedGoal eight := ⟨g40,(fork 0x400017 ⟨(fork 0x2417 ⟨(certified 262 0x13dcc7eb67a67a06753d75a74732febec55992ab04da9e6aed3964bd37fab9eaeb0c4bd09ffab9e9abb4edb75f84b2f487feb0dfb6e48f164cbf07da5abacb2f487feb17a325748f8b265f843d2d35769d53e4c5ad332feddf2c5646067ffd6b3f46d2ac09b53dc5866ee9dff573d716ec75f841bcc18fff90f733b3ffe669e95ff0aa96b8b52d9316a3661c7ffc3a665fcd81e31fff6d970e7ff8876723fe25f5aac0f33799d9970009328caa8b3f25fbe0721e62c486800fffe9678bfd097f44be8558cc80f8008770c0c0065b925e81ff246ba79ffc241e91ff53d9316b4660b18c01fffda3307bfff31991ff176677fc92f40ff9235d3cffe134ba75ffd4564c5d471ce91c6d2afc55b35962e643fd558025ded596020302dc933a03ffeca5f8499d2fea76262c326619ffcdcc63ff8c998affc0ed5c8ff894519267407fe08071ce9effc2a99992d44c4c592750e619ffca398c1fffa1cc57ff43997fe925f825ba47fd45c4c5a91cc33ff89f7e91cc57fe012fe8966dfa049696b2cd0f40ff824ee91ff525131639951fe0799bfc25e80fffed898ff84ac748ffaa2898b0180906e0301205c020241b80404817),(certified 247 0x4419186431804184570083092e42504f5d64f663f61f7cb1be3f4d3b45909413cd5e67010a26837e9a568ba45e2ff42504f25604d33c5909413d358110669d6e5c4eb72e0349860106125c84a09ebac35e65fd87df2c6f8fd34ed1642504f35799e73808048b754e9316c955fcdf5993313fec3eff719a5fc84b8eaafdb373e16427b8b0117908af32116057096c2fac97e5c7557e81a84f71621d4b24c59473037ff8487997f2f69567eaac02985b5965bdc2489803fff51259ff3dfc24b3fa55e2ff42505f596060302ddbbeddf266680ffc24b3427fea79262d46989dfff121e65fca0b6b2d69dcc1d29803fff73df27a63fa55e2ff42505f5960502005dbbeddf266680ffc2282664b514931781c13927)⟩),(certified 110 0xd31f884645ffe5efbe5cdbfadcfb728b07f29345808b83e907d03d54982cf655f815ad013949a2c43a90098b51309ff97c15ed30ab5001fffd5d1a670fff09413d358ccb71474801fff8c74c2da600ffff0fbfdc997f3331c7e2504f5d6000410dcbe5f26740ff849748ffab0098b0699dff5a63f2f8b234c07fedd31f9b8e5fc4a50a9acbe5f26740ff84504b536a80262c000641bd87)⟩)⟩
set_option maxRecDepth 100000 in
private def k34 : CertifiedGoal eight := ⟨g34,block_compact (ts:=decode 1 0x40017) (out:=[g35,g40]) (by decide +kernel) ⟨k35.valid,k40.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k42 : CertifiedGoal eight := ⟨g42,(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(certified 370 0xd545f8a0cc08132129436ca7a6ff575f5d60011405c002282b8b57bb402de4c0823212d5eed00b5af9ab4c53d09ffad5eed0a7a437fc1b7af9ab010890ee021120ded38ecb2fe11419810264252860011415c5dbdda016f26065f65972fb2cb85f6597338df00cf08c84b6c689f2deed0185af9ab0108906f69d57d6c58196b2fe2f68056ef98b0a91237ee8faa3f404190c84bda00b8e6996f4dfebdafd24b7f827f5f3160011405c002282bbf517e117b402b77cc584e267f61e96b13e1e96b13e85fa1e96b09f81db2190974b344f86d014c730008a0aea84c7dca3bfc53462d5e87524417f00743d8a628330108006e040012dc94f40ff95ad65fc245e91ff5775b161f30bf253d03fe4d5ac4ff84d4e9d7ff5575b1751c73a471ca88ff1573d358ba802773d75829778fdd9ee3f12e63b4b8a808ed3d75808c4817010800ee49dd01fffea2fc248ed0effeadab62c511acebff8b5d8c0f8235970c773d358ab9ebac024003b9277407fe4ed65fc200aa65a9b54d5b1629c52cb13fe8bf7d6bb4bfad63427fe125da13ff55d5b162959627fc5b2fd3b83dea8b06b6cc55e631cd9da03ff366342524007ffe1257684ffd4d56c580e4b23ffeeabf1ad74bf93b1a104800fffc2566d09ffaaaad8b0188102e0310215e13c07),(certified 134 0x1908bf171d23a0aed3164274a2dd28b0bb6ccd5e476dc2fc22ec7e85e902bec7439db32562f616fa3a0f6d9a6b171d23a0aed3164274a2dd28b0bb6ccd5e4774e021021dd56d6c58d845f8b3b7693b63b1d0c76ccc5bb217e11676ed276c763a18ed998b52e63aa17e28b31748cf5333c5338fca46789f00c082003b92b1d01ff9346b017ff84863a13ff5735b163a1d7e2cb58c0f8670781dacc4ff8a968c5b4fd6c380821980c800772563a03ff268d602fff082758e97f0aa66e9b5535b16f9c638a7)⟩),(certified 108 0x1efbe5faab2fe2e3b1da373e136e768b6542fc22dafa11d06f33b058b8ec740a6e768b10ea42b62ca0e06fff295613ff1573d358b8e811d06773d75801004b727740ff92b597f094e91ff5615b16c754bff37d64b23fe2ae7a6b1573d7585f383fdcf7f072cfe9578bfd094d3d75801450570018106e4ee81ffdb45f840154cb536a82b62c006042b967)⟩),(certified 164 0x3efdf97bf6ac7e2ae7b8b022ae5b0b1573dc5887505db16028531576cd5da7022aed92b14d18a14c55db35769c43808000b7554602e3ba7d8e841f0c08b8ee9f63a107c35026028b31401810004b7243d03fe4cd65bff096e91ff575db16029a3141980c00837243d03fe4cd65bff247b2dff8851429f8553374daaaed8ba8e39d23807)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k43 : CertifiedGoal eight := ⟨g43,(fork 0x400017 ⟨(fork 0x200427 ⟨(certified 218 0x2d98fcbe58d23033ffeaa9ee2c55cf71621efe0e29f90963439705ad3dc5a66ae9dff574f716020120dc040240bb2917e1176ecf03407b72d85804bb7678068086d2d85800048571573dc589d25c62fffb0fbf738a7e42534f7160c3cc35ffe0ea1c4ff96d733b3ffe1ed5d30fff3230e5fc5553dc5808048370100902e21d4b16c596cc0dfff56639ffc3a597f14d983a7386ce63007ffe52738b48800fffc4ba391ff12f25564e66f0006128c020282b8abcc2b269702434007fffcf7f082cfe9578bfd094e1810040370300196e4ee81ff25669e7ff094e91ff53c5b169a633ff27318fff3165fc536604ba391ff12d3232e3fe4e66f0264625fc599460201205c55e626ce0f7b18cc01fffb9ef82f99ddfffa55e2ff4253860301415c0a0040b93ba07fc959a79ffc209f747e154ccc96a28b62ea38e7),(certified 189 0x130c8c09ffeaa9ebad31246067ffd553cd5da71573d7581fbd032099094d3d75b6774dfeae9ebac000280b800050571573cd5887be4119094d3cd5a63ba13ff574f356020121dc040241bda75ca2fc22ae792b9ae63f4d731fa7920dfb29fa4491ca7e84e3970265ad48ba45e2ff425ad83e8003b69e4ac040241b8ab9e9ac09ae58b2129a7a6b000090ae2ae7aeb03f7a064132129a7aeb0d7ba6ff554f5d60001405c000282b8ab9e6ac39e65fd0f7c8232129a79ab0cddd3bfeaa9e6ac040243b80804837b4e21c040005baa72d8b)⟩),(certified 79 0x1531fd165fc2e3f3d957e0944b345be0d7eab59a2cd9b8fc1299668b0000a02ea845f85634cbf9634cbf8253acc162bd660b000108ee7b2afc0aad668b58cd2fe512cd160001405c43a802d8b)⟩)⟩
set_option maxRecDepth 100000 in
private def k41 : CertifiedGoal eight := ⟨g41,block_compact (ts:=decode 1 0x40017) (out:=[g42,g43]) (by decide +kernel) ⟨k42.valid,k43.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k33 : CertifiedGoal eight := ⟨g33,block_compact (ts:=decode 1 0x2407) (out:=[g34,g41]) (by decide +kernel) ⟨k34.valid,k41.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k3 : CertifiedGoal eight := ⟨g3,block_compact (ts:=decode 1 0x4000237) (out:=[g4,g33]) (by decide +kernel) ⟨k4.valid,k33.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k48 : CertifiedGoal eight := ⟨g48,(fork 0x400017 ⟨(fork 0x4022037 ⟨(certified 335 0x3a117e99ce0ff56c65939c8ffabb9aeb5ded87fabbbaeb5e6fb8ffeb24310700ce7353fe486267b6aeb2009896e401011dc802021b9639c8ffab532c39c3bffabb99ab6c7391ff57773561d03cf0fffabb69ab110989ee221012de53dc77ec2fc3b08bf55fd5960625cbf967b83fd5dd6c5963dc8ffabb998b6cf707fabbb98b0e9ee47fd61c864e434cfd99fb4f7369ecc803ff0e43117eda62cc22625b984404773088086e332e3f0d12e5fd4df5658a49737f8a38c55a721e64b8fc8c972fe124972feaefab2cd38471f0897fc516629a31000082e2471c20c600fffc043883cbf89491848480571471880cc077091c70a864007ffe03b9c5f5fc4a64c600444b8ab4c022641ba91c70831803fff01094a184848057156dd75880cc07794f21c042003b8ccb8fc3d08bf56dd59616972fff70bf24b703fe48cb97f0952e57fd5375658a71d3097ffa617ff68bffb85f849172feb0706fc36306fc318b7e13777565a8758e0f945f8243f7d56d5658fc5bfe2adaecb157d765800840771776407c99fa257e83cdf3596212010dcd29c0ff826ad65fd4cd5658fa861fffd4237f83113f04925caffaa9aacb04e49c6badffd745f81ca75fae8c2f98c2f5d860719aab2c422203b88444037),(fork 0x204027 ⟨(certified 175 0x3a1587fe0333dc7e2535dcd61639cb7fe1cb397f12fe5960738eff8938041b5b4d62000105c937603ff049598b7ff56cd59629b85ff16a4b81f0a4b970ca598b525c0f84ce5c0aa4b89f146d188000417163985e46dc1e46dc6046dc62cce315698ab6ebac424023b88480437009000ee49bb01ffcefdf082badcaff9995ecc3ff8553374daa66acb14e117efa2fdf28f603fffa55f8487b23feab9ab2c08cb81ff06f14ff4251e60de29fe84a28c424021b957b257ff9abd81ff092b991ff534d596363335ff9b0e6ff1adb2fe4cf607fc256d91ff554d596d9f03827),(certified 235 0xaabbbad58b67eaab6bac5526200210dc400420bb62dcdfeb2eb6fa32961fe2dc2dfe147576d586316e13ff555b3560e2dcdfeaa0c846227b908c44b708a201ae999ecdfead8c3267b09ffabb9aeb1001082e58cf613ff59745d123d94465003ff32961fe33d889ff2e923d4c30cf60b7ffd5dccd5908c44b708a201ae0539ec87febcee42a5f31997e0e74d775a73d90ffd7bb46ec658eda7aff31997e16b4cd75880084174e7b21ffacba4f63ca54be1771997e14f4d6d5a73d90ffd65d3769713d9715da0a8c01ff8bb8ccbf107a666ac846225b845100d755ed596136707facba6f6ba671afe071abb62c3ace47fd65d37a19971959c2eff826ead98b6d9c1feb2e9bdae86fd06fd671afe0adabe62c820421b904084172ce707facba87d3f59b0ffbf57bf8297bad8b0c7391ff59750fbf64b06fd01fa4ac742e6ccd600ffd0fa39c71fe1bf461fb998b2081082e0451b38dbffd3672fe15976afaabb133fed665f827e9ad8b0def63f0acbb57dd92599c3d51d09a4600ffeafbaccbf091d333164102105d4db5658fb947f8a2cc483c20c801fff8071e72fff43883cbf89491810c40371471810540b700d3ce5ffe92eee47fc4b4e3a315af65fc93ed731bd37ea7ba5983400ffd6bd82bfc2f6c9c870208816e4cf607fcad38fc24bd91ff576d5960267b03fe4d4e5fc26dd91ff556d5960322015c024400b80488057)⟩)⟩),(certified 159 0x643afd92ebf156d7358ab669ac400020b8a34c55862c643830f300157831010896e202111dc004205b937607fc87ef84dd8fd5a1565863337fa8397f18ccd7fe56ce7bff21efddab3c1ff3335c7e258df541ca7e4e80d2d773599e70bfe2c461c05ffe1ca397f12c6faa0e53f0638eff1c96015ed6d358800041726ec0ff82ab1998b48c01fff8ae8cc0494007ffe66bd95ff0aa66e9b54855960012015d40e5fe81c57fea2e57fe81cbf8122e17fd561565a90737f8d0e5fe90715ff887be5cd4e5bff21299aecb0395097fd4c1565a74d1cffe59acaff85b96ffc2dc0fff5225ff0e5225ff5505596203101dc406201bcc7)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k50 : CertifiedGoal eight := ⟨g50,(fork 0x400017 ⟨(fork 0x4020017 ⟨(certified 263 0xe655fb643cc1bffad97efcfd0f5607ffcfd12fcd775ad27cfd5b1800840776c879837ff5f9273d495f21470f5607fc851c66f335d61883c8ffabb9aeb1820906e401010ddb21e60dffd7f6abd94e336dcffeab11ffd94e31bbcd6d58640f23feb73e86db9f207809ff73e8a5d4c244205bb643cc1bffad5e8cf5257c851c24c7163ffeac0ff90a3911e666ac300f3affeaee66ac608241bca7b8e047532feabeeb2c7b2afd325e60dffd702c7f9fa12f3223fff3f42af9ad8b5a509fabbad8b001080ee992f306ffeb1a7a307bb40fcd3d1a0c8f02d03fe69e8c4479998b0c1791ff58d3d1a67e8932cf82f013ff33f435fb998b2920906e611010dc0aea65fd4ddd658196e0ff14598a00c079ab4fc4a48c282000b80ef359f894c9c870a0000ee4e717f939c5fe12ae17fd5ddd6582db8fe64e3f2738bfc9ce2ff0d24e5fd55dd6588c0001734e11c0c71f8b18e2f031c6144b31631c5e13397028c72e22da31000082e280314298a0cc424023b88480437009000eeb1a65fd634cf7fe11d4cbfaa6bacb132997f01094798084bb323796646f5d0e23e013651884804370c703fe35a67bff09a5313feb2580facb01f00656aeb2d43ac7),(certified 264 0xa9c7e0350f91ff793c7b2639b7e806f04c6a5f23fef593cf764cda7d3c04184636be3c27fe87308b0806e1161005c84a78d674dff0683c383c230e334007ffe9af48b36f5b72fed6b2f3ceca8e27aa662f00a91cc228400b9096b45a27be49d94b0ff08f7cc228002b8101a67c8ffbb9e3d131d4626601e4131a67c8ffbdc75b173cf6ae361b4f014611845840172129e336ae5d7ffc1bdc3e708c38cd001fffb5a6eb332fbadc6699970395ccdedd6e55fc08fb5e916425ad1689e93d1dfa952bf84ebe61140015d56dd658ed95facb4c5ff0873212d6b9f40ee8c0af098151698bfe10e6425ad73e813ba6d7fc0f309a99bacb151c11ffe28b3156d7358000401714018a38c51a6041101dc082201b810400772561c0ff82430e47fd5cdd658fe95f8a2cc55b5cd60001005c50062e6fa9a2384138c51a6032101dfe38b2c845fe04df4922388514c596422ff1fbf537d139718a3b4c5c76c6f09be924470f361848048370900902e252010dc064003b92b0e07fc9ae1bff082b9972bfe0aa66e9b5537596f9c638a7)⟩),(certified 269 0x2bef88b97f1172fe19b3931fff265a713fe12eb5045f40f5336cce5fdcf7c8632128930010816e04c19097f2aba80fd08be838b061a838f5fc84a8cc200243b81a64f0bece9c2f93279afff656978704c9e6bf12b8cc84bad42058e45f4187130dc4f3f212ae30010816e1bcc0f47fc84a6dae2c2c79c22a600fffca7dfde4f3f2129beb8b101089ee202112dc404023b880804370348cb97f6e8b813ffc9a397f09636b51a150474ce95972fe0f5d6fe4adfbb23a79c6013ec1909796ebd955d468541cd833ba5caff83b9e6f93a70bf53cdfa4a72f93f454f37c42633212c6d6a356e4d22401ffadc953f950d9c4c404023b880804375217596a2e5fdb90bfdc85f8a2cc53462000105c500628e30820806e2e9e80a7a0f45317bb3037f1da7183b4e312b698400481714198bb3127f7cfdd90bc3e7e89db6ebac208201b801004770020086e104001df67eff652fc249c2ffab0bacb6c32fc33b2feb299effd6532ffb3f7c1b532fea82eb2c406000b907)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k51 : CertifiedGoal eight := ⟨g51,(fork 0x400017 ⟨(certified 328 0x129231bcf47e12b035dc79f84953e6ff4099256f9bfdade1f978edc23b97acc13211938fee5fdb1f4c7d01e8e6611100dcc22200b9094f1b4764e012a031bcf47e12ea7ed3d7127b973e0ffb981e9d1ee98e31f69eb1f409b1cc84b63e9c49e09b3ec7d106f9d07fcf71c0804a48cdd71f8b8d74bf84b1a0d002dc0d93804a80c070d744ff84bcb75bb7e8d0bd1dfecbb4dff0c5dcff3dc755e602ca14fc250263730f4bf84a5cd751e7e10e6425426d1d93811450a7e1281351479f839aba27fc25a744eb28953f819d7364ea70c2b71f8a2cc50062eec2f15b719e49c0adb8f1ff17e71810440370a0000effb6aff049b85ff575f596028b314018a38c862201b8a14c5a76c6f176c6f09e1c0172e317369808448172280086e230001dff6d5fffb690fff082b5972bfe0aa66e9b555f5962300005cd3847),(certified 265 0x7bef88397f12e3f592b893ffc87be441909441ac957127ff824cc84a4cc5d5c7ee7be797c7199e30327e83c986431900440b721289368ec9d646b9b3ffce7be2128c35926b9b3ffc25fbfa7b67e425edf5a7e8022b07466b8affeee44fc4bf7f506cfc84a8cc002240b800448575db5cdfe12fdf109431971ae5fc53ef884ac4c0e35cddffe53ef884ab8da3b27591d737fa64d701ff897efeb0f8bfe42536d716d9ae3f12fdf1094df5c5980444b7300888ee400012df93815952e24fff357ef9106425106bb4b97f04999096b45a005a99b27d925cbf9abf7c425186b230716ffe6afdf4e8e3f212f29d650e325f56803db060011215f93a82facb)⟩)⟩
set_option maxRecDepth 100000 in
private def k49 : CertifiedGoal eight := ⟨g49,block_compact (ts:=decode 1 0x4020007) (out:=[g50,g51]) (by decide +kernel) ⟨k50.valid,k51.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k47 : CertifiedGoal eight := ⟨g47,block_compact (ts:=decode 1 0x4022017) (out:=[g48,g49]) (by decide +kernel) ⟨k48.valid,k49.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k53 : CertifiedGoal eight := ⟨g53,(fork 0x400017 ⟨(fork 0x24007 ⟨(fork 0x224027 ⟨(certified 175 0x3916ff8061e56fff667b8fe67b8fc94d7735858e72dff872ce5fc0fdcbf92fe4d60738eff8938041b5b4d62000105c933180ffc12561877ff56d359628973dff8b55cc0f855ccb8652cc5aae607c2672e0555cc4f8a368c400020b8a00c5c531c19fa6c97187314c5066212011dc424021b8048007724cc603ff9dfbe105749730ffe43998c4ff8553374daa69acb14e117efa2fdf2ec603ff5cc323fe1298613ff55d3596077303fe0de29fe84a3cc1bc53fd096762097f8762097f94fd0efa0bf28c424021b9438c95ffe6ec3253ffe1266184ffd4d4d658f744bfe6c39bfc6b18cbf921c301ff84ae8613ff55535960312005c062402bee7),(certified 233 0x51a89faaaeeeb562d457f5f4fd116a260a356d75aad44fd549880484371009082ed8b737fac1eb6fa32961fe2dc2dfe14f576d586316e13ff555b3560e2dcdfeb07adbe88aacf8b717847d06421113dc842225b844100d74c9719bfd5d777586497184ffd5d6d75880484172c4b8c27feb07aa835abd194b0ff12e3113ff506b1e7d76d58612e305bffeaeb66ac842225b844100d70298d6323feaabbbad31ad44ffac394bbb21a3f81ad4b849d5b5d62012105d3256330ffeb07ab7a08c3327f92b19efc2c6aedab4c6b513feb07a07289f032e5a1400ffcea445f8d6a5c446ad9ab2108896e1104035d57cd6584d9c1feaabb62c3ace47fd556cc5b6ce0ff583d23ea76604d400ffc37e837eb38d7f082d5f316411210dc822420b967383fd60f7ee1633f7e16fbf57bf8cfd0cfebb62c31ce47fd60f7ee17f64b06fd6cb85f43ea1f4738e3fc37e89cf5b3164112105c0827dc7f3b4b835fff1583dd985dbd6c1b0fc113576c5a6d4cfc4bce18fff3b5ac661ffc97a5caff8ac1eecc2f6496ed85d5f6afa6ad44f83b6ad98b2089082ea6e6b2c7dca3fc5166280300dbce5ffeec41e5fc4a48c082201b8069e72fff4977723fe25d7518ac38cbf927dd2e0f4dfa9ee9660d003ffb371f857d9390e040102dc92e303fe569c7e120e323feaee6b2c3e617e497181ff26a72fe134b19d7ff557359781c13927)⟩),(certified 196 0x16ccbf807da3f09581aad9bfedae8e9dff09768c671fa6bf4e24eb9587f85cee61140015c0c5937fc174e893ffc25db465c35fa0d7ed1717827d9ad2b11eda5fc25335cd603958e89ff095819bb1cbafffb62b1d22ffe12cba32e71fb966b3ac977e055ee61140015dd3888400b755b359603b32fed923d893ffcdcdb43bff84bb46336630ea2581c5730234ae627fc5cdb43bff84a5cd5918a6e08fff14598a00c082003b92ba301ff8243a309ffab99acb1d4e97fc5976607c2d092598b518c02500c5a8856ff889a38a31913c71522989480437019000ee4ae8c07fffb69bff082b9872bfe0aa66e9b5533596f9c638a7)⟩),(certified 223 0x4662dffdefbe23313fe15ab89ff26bb313fe128830acd713fe87be786c74fb8d3ee17f0d9be4c3ec75ff86c7008c9864258df411e81e98621ef9306793f727e85783c678702bc1e17b19842044f7212ea8c47a06e31880804771010086e045db1abc67edb1ac35f46be856a5de162d7540f8ba337ad8d60bd8d6c6af2f630f94b6c2c804023bd2b0e5fcd5872fe4c76627fc25ed5b3181a9074cc397f3661cbfb0fbe46190979d36ad98c12cc321e872bfe61f7cc8f0e2e31d1b3ff76a25f76a262e31d017fe4fd014160c84b1d536bffb56cc60e631880804771010086e200001dd484d65941c0dfff43309ffa81c8ff8a2cc53462000105c50062d5ebe16f906e3f15e88914c5066204112dc408223b801040b7266303fe43f7c24b191ff5613596592caff86665ff1d12ff95b39effc87bf76acf07fc59e56fff666b8fe66b8fc97a69c33312fe4e80ead773599e70bfe2c461c05ffe1ca397f03d72fe4bd34e199897f0638eff1c960176d6d3588000417266303fe0963ab2fe2b1d5987ff21e632fe074e3afff154cdd36a826b2c006402bae7)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k54 : CertifiedGoal eight := ⟨g54,(certified 310 0x498b7ff7dfbe2665fcd28e1493007ffe2b4713fed5fbe6af31939ecb800ca419094419a4c70a49803fff1598e27fd87dfbb073f2128c33b37654fff30fbe212863100108ee200210dc095d0e0b2400fffdf4ebfa0783fe923e0afff77bf6839be178df80e97e4787a30e478701fa48dad48ba41e2ff4179c7ff12e8d9e07a28dc7e1b5a6f0ba461cbfc1679fa85e0ff220c84a20cec872bfe5cb66ff50bc1ff558e7e425cd464d46d7d1afd01fcc31001086e200001dd416d6582e63f1ded1f84a48c6d73a5fc258cfd067e8df5a49d50b0ff16301844100d70305cdff05e74dfe12ee0d619fa19fb6c95fd70cf0b96bb4ac67b47e129aee6b01c87a5fc252460390f4bf84b6c631b18c6fada25df826603088201af39c440207ba9b309cc7e1b8ed2fe12c67ed41be8ed183582604171da5fc258cfda8d7d23b4daff846826a28c0516628030200816e4ec607fc1298c8ffabadacb016dcc5e157e84f2cc50062c62117f82ed83c49fa40f1c598a62502105c060401b93b181ffeca4dfff6526ffc415ac395ff0553374daaadacbc0e09c93807)⟩
set_option maxRecDepth 100000 in
private def k52 : CertifiedGoal eight := ⟨g52,block_compact (ts:=decode 1 0x24027) (out:=[g53,g54]) (by decide +kernel) ⟨k53.valid,k54.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k46 : CertifiedGoal eight := ⟨g46,block_compact (ts:=decode 1 0x4002037) (out:=[g47,g52]) (by decide +kernel) ⟨k47.valid,k52.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k56 : CertifiedGoal eight := ⟨g56,(fork 0x4002037 ⟨(fork 0x4202017 ⟨(certified 134 0x1908bf64a2fc55b5d962afaecb0101816e2af9acb1101896e490e07fc87ef86e5d7ea762b2c325618fff525613ff192b15ff8c3efec9187377ff909479924381ff04ded600fff1376b2a7ff82a99992d44c56592750d66ffa1ac35fff4358affe86b2fe048b85ff5171596a46b37f891ac27ff48d62bff0ef71fa1ef9735396ffc9dab91ff129a6ecb0395097fd494565838d06ffed5447f85b96ffc2dc0fff52a5ff0e52a5ff5451596230101dc460201b88404077),(certified 281 0x1358fdbdac7eb0e80e817d5ddd618f6b2febeb4587da2c146adaeb4d649fac3a00e819d27c9c800021bb6235887ff5eda2ca873f708b073abb6ac3188d6347ffd63b5972a1cffdc237087ab66ac1c46b10ffebdb458f873f708b075a0f43a67b8e996e0ff56c6592dc8ffabb9aeb518a87fabbbaeb560cb8ffeaedabad58b247feaefabac800627b9000c4b7e4e400010dcb16e47fd5a99616e1dffd5dccd5b62dc8ffabbb9ab2eab9e1fff576d35618d5c54fffabbe9ab11018a6e220313df43a67b8eca65f85c3f7d54d775a2a9bfeaa66bad154dff55375d7c9c800021bb87efaa9adab45537fd54ccd5a2a9bfeaa6e6af43a67b8ea9f2b2d928bf15acbfa62b5887ff5bbd0c945811eaef8b0e8ad6347ffd7d88b0b56b2e05fab6e2db15ac43ffadde9d7d32516061ecf43a672cd2e6ff57e658d2e13ff57737165934b80c4c01fffabb6b8b6cd2e6ff577d716400313df43a676db2fc2a3ab5828c01fffd1d5ac2349803fffdd5acbf9dc71f83a38fcaa9af8b08eb063ffe5ed65fcee38fc2bb3a325f691d12fe0de972cf05fd3371699d4b6565aad65ff6517fb88bf1d2b2fe1d7728d2007ffee7bf8724f5fc84b03ef6ba5f1d85e00204f336bdd294c600fffdcf7c5e69caff9097b224fefe9595901f4cec6fe24fc49c03eca30b00086fb3f7c91eca7fe124e17fd4f6565a62b0c7ffda2b07bfff31591ff0d0e52fffd9fbe48f653ff0d2d97f51595962300005cd3847)⟩),(fork 0x204027 ⟨(certified 175 0x12561dffc495813ffc3aae5fd87df3373b2e69f5a7d00e6319094177c58d2465c049001fffa1efe1a71d7f21282db8b5725647fd0f7f071cfc84b1a8f4fa03d0bee2f43a6701176e6af19fa5b9b27f04484de162f680542ef8b1746a5c539af680670b6e2d338800007752c959651ac0dfff44ac91ffe25b38430c01fffec6397f59672ff0f7ee824ff15a7fa1282eecb2b73923ffc63346b09064007ffe1873b13ff0f7ee824ff15a7fa12d62117fabbd7debec1b3dd7dae86985b596260312de6fcdf266303fe1258c8ffa9e4acb4c58e7ff2c5877ff6c6397f43df27963fc569fe84a0bbb2c38e58abffd0f7c9e58ff15a7fa12c8845fe01b7e965653f12e16d65894084179bf37c998c0ff84504cc96a292b2f03827),(certified 293 0x52b23fe36473bfe4f7b2fe1282eeeb3651ceffa1efd954997fd1076d72e5ff461d2333e7efff4318c410897188211ae42505b5d60441918643184418097088301ae42505f5d6200210dc400420b9b31cdfe4e61cbf84a0bb6acdd8e6ff43dfae88f7e9a768b212d27e8edfa6cbbb1ff76fd14e16cd58f75983ffd0f7eba23dfa69da2c84a0be6ac840227b908044b7088201ae02131872fe270e31ffc4ba735927e801442ed2b142f07fd2483c5e2924a003fff4d2b4589bcadffe938e5bff12e9cd623f449fb13f444fd14e16c95908044b78b093f132f627fc2505dcd635d65fcd5fbe4d33c5909416d358800041759dac73ffb6ab59460800fffc9929c4ff84a0bbbad776b1cffed9ab59460800fffd0f7ecaa4cbfe883b2a932ffb07a9cb80f539765b1ddbf40b530c620846b909416d75872b59bfc110660f539701ea72f94c70489861106035c84a0bebac400421b88008417360eb3bfe4e9389ff094176d59b21d677fd0f7eba23dfa69da2c84b4c631dbf43b7e86d0b66ac3dd65fd0f7eba23dfa69da2c84a0be6ac840227b908044b7088201af39c440207baa74acb)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k57 : CertifiedGoal eight := ⟨g57,(certified 215 0x22c4ff886917ff11627fdf0cbf5ed01392be2c1cec7ebda02724dc5839d8fd6a1cda05b25dc5880084371001082e02294af0b173517877ecd466bf493678a7526c2c800421b96b2cbfb619670fff4c7b2fe0ac805c95f166e58fdb232ce1ffe43d2cc3ffce299f856402e49b8b372c7edcb1f90f4b30ffe4b8e6ff0ad6a29fc207f25dc5880084371001082e200001dd480565a8b13fe18d13fe1965fcd98e3fc3efa7a32c52fff9acd53f1282ee6b0dc72feb51961212800fffc2505b4d62000105c2b31c2a49803fffd91cbfe1f7c1e2cbf9345e3f1282eeeb0aec70a92600ffff651cbfc3dfc34d3f36a427e258df4037d08216d75821e39d3ffe1ef884a0bebac000820b800104570802002f2f7e5efdcbabfc25b0bfeac02b2d658fd634bfacb1f9b471f99ccb13fe439391ff12c32c6dfeb2c606142b9ac9921cb7ff56b0e5fc258658dbfc2c697036a134d62000105e5efcbdfb9757f84504dd36a802b2c400603bde7)⟩
set_option maxRecDepth 100000 in
private def k55 : CertifiedGoal eight := ⟨g55,block_compact (ts:=decode 1 0x400017) (out:=[g56,g57]) (by decide +kernel) ⟨k56.valid,k57.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k45 : CertifiedGoal eight := ⟨g45,block_compact (ts:=decode 1 0x40017) (out:=[g46,g55]) (by decide +kernel) ⟨k46.valid,k55.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k61 : CertifiedGoal eight := ⟨g61,(fork 0x4020017 ⟨(fork 0x4220007 ⟨(certified 204 0x1a868ff14598a68c400020b8a00c07639cbf897d08b047404748c446201b8a14c0764e72fe25998d65c11d015d930008902e283301097d08b047404750c446201bca790e021001dc925c0fff61afc248d657fd5b57658598cbf8a2cc53462000105c500628531419884804771090086e012001dc925c0ff93b197f082ba43987ff21c972fe154cdd36a9abb2c538a58627fecfbfd28bf5ac323fe124e17fd575765810e329ff8a98c59d9003fc9a718b7e85efd0ab6cc424021bfed2bfcdd8ca7fe1256b23fea6abb2c072191ffe645ffdb2fc6b2189ff0edb25ff5555d96231000dc462000ba87),(fork 0x4200007 ⟨(certified 187 0x658cbf8aa8c025026d9ae0ff575db16d1d93ab0a07ffabc303cc63f251f928f98c71989e6018611909411b635c8ffabad98b0900906e1201205c588fd08fd022ddf3160411909439ace643fd7d7d75f7b18dfe06febe62da3b27308808ee611010dc08aa8c025026c9c9e747ebc82582f46872f7f8bd17a2f4187e1877b8fc3aba3d2c65e9632f574717a58c4fb6561cb42801ff80ab8464259a58c4f94b189f0587142801ff8bd17a0828461201205cc22021ba9baecb1d506eff17d7d7ec1bcfc2c9662c2faa7678057422ff10e01abce8fd666407c56dc7d7ddd0e0febef5f4ebeecae849fe4ec5390e140001dff6d5fe09370bfeaeebb2c3a1d7ffb6afffb85f869072feaaebb2c460000b9a7),(certified 267 0x310d7e2803009491aad5c3fd5d7775b4764e28530c2eab37fef318fc9470e49d301f4132129936c98e47fd5d6d75d8760e28330265e4f2fe81321294359ab87fabafaeb68ec9c802023b9004043714b18c3d33f09501b631c8ffabaedaba0ff9c55db35617547e8ffdf9f7efbf7df3e8cc4f300a308c84a6b66adb0c70effeaeb66aec3b0715c98132f2797f4119094d7cd5838c723feaebe6ae83fe71108096f29ee3811401804a48d938a14c2caa6cdffa04c84bbb0cb8ec32e6dbb47f004fb26c1c802021b8b4e8abf4076b18ab533f09501fe71576cd585531ba3ff6ce1db0cbb6197670e4fb0cbb7638bc03ec23212cb6189f1b0c4f80c39685003ff157e83d5ad9ab60f29ee3aafaecb)⟩)⟩),(certified 140 0x518cbf8a38c5e3d2cfd06b19cff493aa161ffb06b1d32984500057022ed98d32c652c6f7d1a49fa2b6b3169dc75be24fd0bb6d7358a38c59731967eb28d71ffb44bbf328d635e5308a000aee9c442005baadaecb018c65fc5e3d55fbae68bf2ba349fa1536d6c581178f557edb9aa7f2574daffa4fd0cfb6b62d4cd7658d975f8a2cc5006041001dc95cc0ff8243991ff5735d9626d8fc5166280316a422ff10e99740b1c4c389e8c1e36c531290086e032001dc95cc0ff820ae7b2bfe0aa66e9b5535d96f9c638a7)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k62 : CertifiedGoal eight := ⟨g62,(certified 206 0xfbf7c5b2fe2a313fe2aeef8b16991993fccf4197d07fbb6e2c5666202011dc404021bae5d7e1174acf2c6f827a061c20e6ef0b16bb45e2e60f02e6352b3c30e17b36d859008047715777c58bb935df88fa03be83bddb7162b33101008ee202010dc400003ba90aecb56cbf83d8fc3a32fe28b314d18800041714018a14c5066004011dc008021b84100077ca857f8241c2ffab0aecb2c8647fed912ffac8647fc51662c3d88fc2372eea6cfe0bb1997f19ed188000417140181cd7007ffb9efe2ce355ff37ac67e25246405100dc50a607b5c01ffe25fbe6e9d657fc84a64c002240b8a0cc0bd73bfe25fbe2129432028806e403011dc806021b880c0077ca857fe51afc26e5617fc5632b30fff28227e154cdd36a82bb2c406000b907)⟩
set_option maxRecDepth 100000 in
private def k60 : CertifiedGoal eight := ⟨g60,block_compact (ts:=decode 1 0x400017) (out:=[g61,g62]) (by decide +kernel) ⟨k61.valid,k62.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k63 : CertifiedGoal eight := ⟨g63,(certified 188 0xa98fc532fe3465fc55ddf162db18efc47d03be839ddb7162b332000096fc9c08ab9bc2c55ddf162fafaa835df89e803d089bb6e2f9388000077505dd961318fc50062f2cd77e67a99fb2ee7d97d15eb1dc7022d69321c27a3648c39e8628b314018a58ee3880000770100016ea98c3631f8aa8c08aa8d47980a2cc5dbd5993dd7d0d83743fe27c030a0000efb72aff048b85ff575dd96028b314018b19127f7eb2deca8f01dd196bfc678a6450010dc460003bedcabfc1056bd95ff0553374daaaeecb1180002e69c23807)⟩
set_option maxRecDepth 100000 in
private def k59 : CertifiedGoal eight := ⟨g59,block_compact (ts:=decode 1 0x4020007) (out:=[g60,g63]) (by decide +kernel) ⟨k60.valid,k63.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k65 : CertifiedGoal eight := ⟨g65,(fork 0x4200007 ⟨(certified 336 0x2d58fc6acbfa635621ffd5577c58746ac68fffaaadb8b6c6ac43ffabb3d0e99c55ddf1621ef9f6fd4f61cb9b572e0023c832128836cdd9bfd5d77c5d2788e2aedb8b1cf7f2c34fc84a30db1bb09ffabadb8b60e0001215c566639ef884a18c1cdd9bfd5d7dc5d2788fa1d33ae4d7e11573785ce6b1f8dd32bff42f07fad9d9e2c61003fff62ebd975d872f35ec61d873bf93f45c737b27e85e1ca8b5a91748bc5fe84f38ffe2534de162001005c55ddf164e61caffb0fbe697d4e61cb9b472e29e809f20c84a20d4676b0398600fffc5db8fe8c95ac1a1001fffccc71fccc71f8aaaef8ba4f11c5d1d180801eddb716197ab2fec3efdd669f9097474601003f30d4676b0398600fffc5db8fc83ad6767ffc3937654fff9d6e17fc563b465c0426ec0f81eeadb8b60e0001215d338800007752c5d96b565fedd17e9ac7e3a197f15318755cdac392600fffc9ab89ff0c5e1bff87bf7730f57fc84a3cc080201b9bae8fd6b224fe60fd05fb83f707e983f41aad98326b84bae64a003fff592dcbf862f0dffc3df279872bfe425f63adb8eb017ef639fec73e018251884048170b00086f950aff256329ff848385ff53c5d9698306fff32c1ff3065fdb4d66bff54c60757007ffa1ef973b995ff2128f32180806e29b30acd713fe87be4e1e657fc84bec559b98c002dc75fe244a30100902e450010df2a15fe4ac653ff082b59661ffc154ccc96a28bb2c460000b9a7),(fork 0x139763 (fork 1 (fork 1 ⟨(certified 255 0x5916439e3f402ae8725127e363d97f1bec63ff89646bf43bebc7e806f6bb4ae938b24dfa08fd01c8c03bddb2562eb59bfca1783fcd67678adfff733719bd8c7337189c71814ad6a4589bcadffe9b6e5bff12cae4d64c631b18c0e460275ad92b60e99c51661b372fe129aee6b1000802e29a31abf7ea961dfb4be819f4086d72c59094d6d35b071000082e2803276397f03d71f84a48d27221feaabbbad539000403714299326389ff73df34657c0ffb6fb8f2f8e32f5cc07d04c84a64c3a32e6ff555b5d761d838a0cc73dfa24e7fa04c84a50d37a21feaa4d5390004037e4e400010dc52c62643acab11001fff81e8b89ff095018769737faaaedab1100816f49c55db356264bacab1a4007ffee7bf48caf9ebffdfbddbeedf7de86fb8c025c232129ad9ab0ea973bfeb4be8aa5c0f82bd5b35761d838ae4cdb759bfdcf7e8933fa08c84a6be6ac31d2e6ff5506220102de93e874cf71c400003b808000b7),(certified 213 0x358fdb0d66bff555ddd618c35953ffd556d758386b35ffaa93e4e400010ddb12b10ffeaabb6ac318958d1fff555b3560e25621ffd541e874cf71c50064ec72fe07ae3f09491a4a443fd5d7775aa72000806e2853264c713fee7be68caf81ff6df71e5f1c65eb980fa099094c9b649723feaeb6baec3b0714198e7bf449cff4099094a1a6a443fd5d7d75aa72000806fc9c800021b8a58c03cf65fc25406d89723feaebb6ac440205bd271576cd58e7bf48caf9ebffdfbddbeedf7de86fb8c025c232129ad9ab6c25c3bffabad9abb0ec1c572639efd1267f4119094d7cd58389723feaebe6ac440205bd27d0e99ee3aa0d7e1)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k66 : CertifiedGoal eight := ⟨g66,(certified 205 0xa58fe832fe20c4ff9b2737f8e9397f4db8fcdce1bff1289af8b1b4e5fc74a72ff5cb1f84a266e2c6d397f6e58feb963f0944ddc5f272000086e2adaf8b0744e13ff6db8fc8f38fc4a4cd538ab66e2c1d14e13ffdd4e3f094c1aa7156ddc58ba9c7fba9c7e12b1354fc9c800021ba5cd7e1586596ad3007ffe6c32c52494007ffeda71f84a76bc2c57b5e16100200df6b2cbf96b2cbfd03c1febae3782a400fffdd1f4f15e70bf47a6679fa02bd9948b212e749e00fef5f40039bb36162e749e00fef5f40071f66c2c200401b9800047703a9627fdb4e3f6d38fc2ab6be2f5cd7e5135f16a9c0e69627feb963f0556cdc5f39afca266e2d538dcb1fd72c7e0aadbb8be735f944ddc5aa7e4e400010dc400003ba802ecb)⟩
set_option maxRecDepth 100000 in
private def k64 : CertifiedGoal eight := ⟨g64,block_compact (ts:=decode 1 0x400017) (out:=[g65,g66]) (by decide +kernel) ⟨k65.valid,k66.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k58 : CertifiedGoal eight := ⟨g58,block_compact (ts:=decode 1 0x40017) (out:=[g59,g64]) (by decide +kernel) ⟨k59.valid,k64.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k44 : CertifiedGoal eight := ⟨g44,block_compact (ts:=decode 1 0x4002017) (out:=[g45,g58]) (by decide +kernel) ⟨k45.valid,k58.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k2 : CertifiedGoal eight := ⟨g2,block_compact (ts:=decode 1 0x4000217) (out:=[g3,g44]) (by decide +kernel) ⟨k3.valid,k44.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k67 : CertifiedGoal eight := ⟨g67,(certified 156 0xa56502c56b281739c52b4a162b5a50b9ce21d40132580154b213600aa5a49b10e6392fc0aa5929b00552d34d887c4ea94992c0380154cca16a09992c11c8fc154da13613992fe0aa6e49b10e00aa6d29b00553734d887c4ea99992c03867)⟩
set_option maxRecDepth 100000 in
private def k1 : CertifiedGoal eight := ⟨g1,block_compact (ts:=decode 1 0x4000017) (out:=[g2,g67]) (by decide +kernel) ⟨k2.valid,k67.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k69 : CertifiedGoal eight := ⟨g69,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k70 : CertifiedGoal eight := ⟨g70,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k71 : CertifiedGoal eight := ⟨g71,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k72 : CertifiedGoal eight := ⟨g72,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k73 : CertifiedGoal eight := ⟨g73,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k80 : CertifiedGoal eight := ⟨g80,(certified 375 0xa9aecac54d75d62a6b9ab1535dd5805108d700a2122e021103dc04abf6a2c163472fea9ada2c04a6f6a2c274b8fe74b8fe74b8fc2577b5160122215c024444b80084a6da6ac2b5d709ff8243bb91ff129be9ab0080a06e04adb6a2c14d0e27fe64b8fdb2e23ff992e0ff12cce8c097eda8b008110ae0102225c0a43807fe473a5fc257b351691c004abfea2c004a6fea2c1ce3fa34e3f038e07fc12bbfa8b34e11c1ae3f5e2c9f9a82d35ff5874fc4b0e380fae7b1d1f4b6e007fc9937c1ee0f29e9256d98ac02537dc563935cfc2592d7b13f4647057e85bec62bdbda2b0094dfd158814c137102981ee021103dc27269c032600fffc25934e39fc194e42ff1dae33b8bcfc9578169c521600ffcb2b6d75636f4cfc2537d756205302dc6e4b9f84b2b5ecb8ed7181c72e38fa2a5be6ab0094df7558ed173f09635af65e76b8c2868e22dbdaab0094dfd55881cc4f71039896e023112dc046223b8008087741337fc256df5163f257ff8cbf06dc0ffa64e43ff12befa8b50eb1c004af6ea2c422201b880444b7)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k81 : CertifiedGoal eight := ⟨g81,(fork 0x4022017 ⟨(certified 229 0x2cee47fd534d95a67723fea9a6bacb10795ff54d33561920f2bfea9a6eac028822b805104970108916fb21c7e04abdba2c165b737fac39c0f80f0782dcd3717149e7e04a6dba2c5adc7e14fbea5de2ff4ec0f23fe253e7329c7e096774604bdb74580488017009100ae753b0fffa9d1ffd4ebf19d909ff04ad9ba2c938fa85f80957f7458992e3f0129bee8b0738fc2a1e0ff109716cdf6db88fc3adc6a3f5e7eed272e38c6d2725adccd58a9783fc4253773562a9e0ff109716cdf81ec7e4e11e8d8ff7d0fbe8df6da6ac553c1fea69e2ff4a703c8ff894df4d588c450371188a02e431121de66e3f99b8fc2577dd1669c239d0ec3ff743afc0965d18ba55fc08fd077dbba2d63cc7),(fork 0x4020007 ⟨(certified 193 0x58e3f0adabcac56d5dd62b6adab15b57d580500437c8e021021dc0956df4581c71f856d5f1604a66fa2cb9c6ffd31c7e5d1c72fea10c6a4d997ff84a88e838a74d89d3fd4a98aa783fc38f0dffa12a73121888ee063010dc024043bec3917f04ae6fa2c638a7082cf3f0255f7d161159e7e04a6efa2c1ce3fa34e3f1993665ffe12c3ce392cf324d9bff3f46879c41fe93e9e9366f93988c543c1fe1a786ffd09716c782cf2f09a70985803ff1b57d40f63f046e73108010ef325744ff825777d1669c23907),(certified 266 0x2b71f8b03c7eb1a001fa3423f5de56580f2feae6bcad303c7eb1a5bf4b400fd1a1c7baf2b0109202e0212415c575ddd6bc9f3f5ccf1c49f1e678e1bf9aeeb16b400cec62012215c402444baf17cfd723c7079f6478e1afaedab2c90797f5d2479d2515fc120f1d24798b3e6b6ad88be7eb91e3a8fd2d1e7d91e3895d4c242482b8484909715d77d5b137cfd743c709be3d0f1c38f35f562bbafab100910ae2012225fd3f07090010ee04abbfa2cfea5f9582e7eb4e93b47d4e855ebbe2cb2e397f5c987993a5c71c987988be6be2d682e7eb4ec4fd2d4ed1f53a207f3010910ae0212225c094d7f45825b97f277b8fd489804a6bbcac040205b966f72fea40c6e719f84b075cb84afd113cd1fe247d3001199eeddee3f5ad2db7b8e5ff5ee4fbdccf85a88637162a33fff34e9f8961d718596e0f5596e47e57ea9196bfeb2dc1e48e230100816e0212405c042482b8a58d8a4a9afffaa5317eee3f2d2df767807774c422482b884490976254ff55ddf560129aefab0a0088eecd251bff55b5f5601299afab001199eecca9feb5a5a002d54c55bc1fea6de2ff7bbacfc4b8323b299eab150f0ca678a59cc280223b850488570a09112e360010dc420043be721f88db8fc4aebfa2cd3847)⟩)⟩)⟩
set_option maxRecDepth 100000 in
private def k79 : CertifiedGoal eight := ⟨g79,block_compact (ts:=decode 1 0x4022237) (out:=[g80,g81]) (by decide +kernel) ⟨k80.valid,k81.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k83 : CertifiedGoal eight := ⟨g83,(fork 0x20407 ⟨(certified 271 0x3e597e992f337faf6398f6398c8163879d9abac56dd5d6001120ddb25e66ff59d8e65f6398ff7ea058e27f669ab5e719fab6e9ab010a826ed92f337faf6398f6398c2058e1f766bab15b75d580044837008211ae0104245c0957f345818a72fe594f337fae292cd74732ef3f512c713fb35c58adbae2c002241b8129be68b0174f4ed383c2ca728fe3b4e0f17b618ae0d8a427eabfabac042605b8084407701ccac7fe25c5a5878318e65e292ce6d8f57d157d1e2dccd580cc37939fff129bb9ab01dcac7fe2536d3562ade0ff536f17fbbaca9afff894df4d580c418570188312e0312625c0c06a7bcc8e65fc8ca72fe12bbe68b008110ae0102225c05dae47fd7e7d1638261803ff3f257f8cff3e8dfbfabac14c3c7e9b279cdfff12d6b4c8f82cd4c4fb7532e09ae081b007fe435bb9ab0532f1fa07279cdfff129b69ab62719f8a65e3f4992784d0c01fff894df4d5804050370080a02e0230105f6398fcad38fc258ed1812edcd161f8cbf98732fe2ea6108800fffe6a990bffc4b0ed2e057f7345804488570089112e01ae909ff6efaea65fc4b5a3074851fe0b7ed345c07),(certified 145 0xa9a6cac54d35d62a699ab1534dd58051045700a2092e021122dd47967eada6bad57967eada66ad57967eada6eac028822b805104970255ecd160b2c873bfea9a6e2c333b33bfebe3ec0b1c1fed371604a6d9a2c7e523fc583c2ffaccd38c2fa02fa7719f99a718b934c29f7d4bbc5fe84b18ecc57e33e8bd8b26f8c9b30eff2bf48b26f92d7cc0c6623bccd997f236e3f0966da5c0afb668b0091002e0122015ceb94bffd2b7fd9c0ff59b488bff8256ccd163ae52ff8639bff76909ff03cc0ff90f69affc4af99a2c13927)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k84 : CertifiedGoal eight := ⟨g84,(fork 0x24447 ⟨(certified 280 0xcda6ff91f307feaf4ff4252c5e560212962eeb0e48b3f212962dab01094b17d580500437c8e021021dc0956db4580084a58be2c094cdb459f8b7fd6fbeac553f5c5937d47ecafd51d0e07d47ec5937c76ce5e564c1e17fd5397758a9cb6ad79d3fd5397d5818c04370318082e012021df63a427fc12b9b68b18e29c0b25e66ff56d5e56992f337fab6aeeb6c9799bfd5b56d5b61eccbfab6afab008211ae0104245c040207b812afb68b00ca799bfd5b57c58129bb68b14c707f8a10c2627923fff60f380c33007ffe12a230108106e2e64b927f3dfaab8e34114f07bf469ba6c4e81ffea54c77537fdedd3fd0971696651f56f4034ce6041111dc0c06a9b8040901799732fe471c7e12cbb4b815f76d160102215c020444b8073a427fc12eda30ba428ff061dada2c022444b80048857),(certified 353 0x3b871f84a6bbcac269c397f095e9853ef92a7c69ffeee98eaf439beea8eb787171d0e1a23007feb7873bc3ade1cef0e675ad68ba5de2ff42599f40cfa0fe230109202e0212415c0252463323cfc25606040999df31fb279bb28e01fc233e163e4f1ca7aa7a07d1cc0230ceb80461a172129e3000a21ae0014445c0254063533cfc25fdf457e8043dcc0d5dbccb94f4a7a00eed7a459f6059ea279815fa01023980488017212e9e829e8397cc042041b808408170094d77d58d4cf3f094cd7d58118643180840837343e637ab4f8a63a298e0285af68b000911ae4254e60014435c002888b804108d70082122e020103dc09577b4580bacf3f094418c4567afe12cb7e94fd021a6604c190963bf40efd08a49808488570109112e04a6bda2ceb95f85c1737c51f5661c5e82e6f8ab44c5971c2f947d369c62e385f152818a10c042480b8084905759d37fd4018a38db3dc11ffea34c082001b8104001714b18a94c53a60114635c0228c8baf2a07ffaaeefab156d7d5b12a07ffa9530208006e0410005c0c06a9b8180d4f70081202e9e917f7ecafc4aebda2c020442b80408897)⟩)⟩
set_option maxRecDepth 100000 in
private def k82 : CertifiedGoal eight := ⟨g82,block_compact (ts:=decode 1 0x20427) (out:=[g83,g84]) (by decide +kernel) ⟨k83.valid,k84.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k78 : CertifiedGoal eight := ⟨g78,block_compact (ts:=decode 1 0x4002257) (out:=[g79,g82]) (by decide +kernel) ⟨k79.valid,k82.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k85 : CertifiedGoal eight := ⟨g85,(fork 0x4002257 ⟨(certified 265 0x13d8fd3d8fe6d8fcb35c1feadbe8ad335c1feadbabacb3b95ff56dd35659772bfeadbaeacbaee5fd753f55dc610f6e6ab2c6ee5fd737479ba380ddc61cf6daab628f9fab6faab208189ee410112dc820223bfa7e0e120021dc0953f945857b2fe2bd97fdb63f2cd6e6ff596dc60be82dfb3bf7f692dfe183b7905a66b737fac69cfd29fa17d1fb496ff055eda51618b6e2dffd617d05f43f695e06fdbca2c040227b8870252de517496ce8fffa921c4ffd25b13fea30e5fc1a41e5e7ffc25466174e70698801fff84bf3e91c7078bb948400ffe2f9be05b0e02ff11c719456dae2c543c1ffcc4dff63c18001fffbac53fc4b43eff4a5f0164391f047b7d716140302dc6c0203b85ac0f28d2007ffe12c38e0f177117f81e37c038e317edb3458d6213fd6210ff12c38e325a72be03f4147d13edf3458840483707641e5ff588c3fc4a6f6a2c02537f516140313dc6c0225b8d804477069c0ffbe5d87fe253de51669c23823d97f6ef8bb5b2ec7d37303dff5a2467c98b153e5c58a9f4a2c54fe516020514dc040a27b808044b70253b6516adc2ffd26ceffd26ceff960e5ff6997fd0ebfe8761ff84b2e8c0fbf6516210101dc420201b814380ff933a6bff094fb14588404477),(certified 169 0x127267ebe96780fa07d0b735d95b73d8fd79d67414cd75d6a30d3f5fe32cce83b9ae6ad461a7ebce8ce82d9aeeac020846b80410917010081ee599ccdfeb59fa59fa1076eaeb4cce66ff5feaacb3f422edd356999ccdfeb59fa167e845dbaeac020846b804109170254fa5161ad89ff1ad89ff2c6b6317ffd7b2ca3f3659637d6cb2c9ecde18b34d858668e677fd7d2ab74aac0e955bde88fdb2e2c094b6945847b037ffd27618fff6d32fc2b1ae75ffe635ccbf84bea55ec32cd96097fb65825fe6e60b18a007fe1b9831fe5a7e30ac92dc2b45001fffec6b997f097d4ab1decbbf957fcab0050b6d3160b8db9affc97efa9678bfd097d4abd8658014dbe98b000190ee020302dfa157e6e607ffa151fe25db46042f6945804088570081112e096c4ffcdf2c4b6317ffd625301c4871800ffc2f66f17b37896cfcff9179f2b2c3ab00ffe6fecaafc4a764a2c37606fff12d89ff12d89ff58fdf6d603fe6769affc91da21ffc4a7e4a2c73a47)⟩)⟩
set_option maxRecDepth 100000 in
private def k77 : CertifiedGoal eight := ⟨g77,block_compact (ts:=decode 1 0x40017) (out:=[g78,g85]) (by decide +kernel) ⟨k78.valid,k85.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k90 : CertifiedGoal eight := ⟨g90,(certified 341 0x5526d86dcb4fffaa9baeb101088eebc9f3f55060e1b72d3ffeaa6e6ac442a07b8aabeeac1c36e5a7ffd54ddd58808447700a208ae0144125f632cbf812af6b8b098d6e77fd74bf4da45f4fd067ecd32d73127ffaa9bb8b1101896e1c6597f02536d7165adc7f4c707f96278bfd50f07f869e56fff7588583ffc4a666bad98b62ffaa1e0ff0d3cadffeeb10b07ff8971492702c78a4b3a1fbaab7c0c6398afe8fbaab7ca0b735d6420535de6538fc8e38fc259dd1812f6d7160122005c024402b825b95fffa861ffbb81ffb1965fc12c634b815ecd7162925cf7fe1ae6ffdec8bf99ce97f0f663f12d448dcff821fcd71609c938fa75fb72c7e236e3f0957f5c5818dcbfc72c7e2b6e3f094df5c58a4dcdfe2a5e0ff0dbcadffeef359f894cdd75b528c5ff54bc1fe1b795bffdde6b3f12e2d8edcb17c4b4f26b98ff7ec5a587ce109fdaacf28eddd758100c4f76c8f397f54bc1fe3bcd67e25879c75b966f47983e87ea87ec5a587fdf48f30793b6dabad89b4b5fd52f07f884b8b63b72c5f12d3e87e943f62d2cbe7096bfe8969e525beaeb0109816e021301de66e3f23372fe12bbeb8b34e11c7d3a5ff01cde6f8d52007ffe253375d603ac467e2536d5d603ac4a7e25c1679dd9607c33d2c6665edae0bf072b7d5d6203302dc406603b88db8fc256dd7163f297ff8ebf9d2348bffce871f97331f89783f452345bf830fdd716a1d63cc7)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k91 : CertifiedGoal eight := ⟨g91,(fork 0x4020007 ⟨(fork 0x4020017 ⟨(certified 266 0xd8b8fd79c67ead8c57735d679d8a467eb9ae3c8b1cdcb83c8fa2918f35c71b7a98b5758c22786fc358d677e928e0327b99ab190820aec5233f5775f562bb9bab3cfe9f83812afbb8b01c5c7e1979cbfae17eacfd9b91323e97638cbce0cff85fa417f30c6e709ffae448eb9fa5e7178e63594fd73f5e7edcfd21fdcdc59e70255c629ae0ff663087fa8030d61791ff51c6d4610ff51a6142112dc284223b829b78bfdeeef3f12993158f07fa9c78bfd094ccd758ac783fd4e3c5fe84a6e6bac048267b80904cb7090810ae0a6de2ff7bb9c6ffc4b0fb8d4b972e07dc15fe04fc06dda94d7ffd5298ad783fd4ebc5fe84adcc006444b8a74c56bc1fea75e2ff4253e62110205c424205b884840771b11f716ffe1299afab6a94ff591f447d33ee17c01dd531fe4dff5e793fd097274772b3d67161e47dc11fe3959e38e730a08002e142112dc6c0021b8d8004179a38fc8eb8fc258bd1812f7771669c238f9861fffcc2fc69c8bf825a746017208fe0c3b5dc5ac7),(certified 129 0xb1c7e02129e30e4913f212e258e2f4b2dc5e44b1c49be60212a7300a0086f91c0956ddc580e38fc0425b3d1ac6b2e45a49b3d12249812b13298e3fb9c6ff8b5d1ac0f838d65ca5fa071c5eb8458e538c98bc2ffa8d31208896e29d35e74ff52a6063010dc0c6020bec3917f04ae6ee2c638a7)⟩),(certified 283 0x12923199127e12b030204cdaf0fecc77651decde609908c8735088996ea11131dc84b27a27a09e84d78cc02225b980444770095018d4c93f097f7d15fb38c57f82e9e04cee60439909735cc627b05d3c9ae6312af9d07fce0129aefab1b338e5fc25335f56046190c741c84b27a27a04f427ce6601112dcc02223bfa7e0e04accc061849f84a20c664c257f09653f717e8ef416d330b4fd9b89ff4c190965cc627a77a5cc61cc932108896e421111dc094319f94bf1ae3f260f0bfea00ca3079effd4719b0785ff51a6241112dc482223b8a58ca4de50c400fffd5298a74cc22205b984440775e54ff55ddf56c5256e631007ffeab6bead8a4ad86200fffd64f44f48eb90fc01cd531208896e241111dc6c0021b8d800417ce43f04aebee2cd3847)⟩)⟩
set_option maxRecDepth 100000 in
private def k89 : CertifiedGoal eight := ⟨g89,block_compact (ts:=decode 1 0x4022017) (out:=[g90,g91]) (by decide +kernel) ⟨k90.valid,k91.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k92 : CertifiedGoal eight := ⟨g92,(fork 0x24027 ⟨(fork 0x24007 ⟨(certified 304 0x9a65c18fffad6b6c0ffe42fe197eb5b6567fc03c13fae7b1932e667fc5b699b2b5dea45bfd54cd75aef54fd549840488570e9d9700c9803fff5533356c45f17fd541848450372c80f09299803fff55337565920f2bfeaabeeac202442b80410457cce020122dc310fb09ffabbaf2b5e709fab636c872b367ffab99aeb0809112ec5213f5cd51ccdb8c8f1bfc3f45211e6a8e37f534c933d852a003fff57333561211405d8a427eaeebeacba4cf614a800fffd5ccdd584048897008208af99c040245b812af9b8b09b65c18fffaa99b8b4c565ceffaf17ed2fd361176b71845f661012215c32eb97f5ed27596e379fb154df075b95f2eb8f69390bfccb25cacd9ffeb6e5634994f1ecac6dff2547032eb2be4b95995ff92a3965e66e2c202444b812a332912e77fe98e0ff2b1bc234801fff9324f03ffb2cc73affe12bd32cdb716ffea10c6c93c0ffec879c2a9803fff09511808408371111826e6e6dc8ffac42f39facdc77e536e7bf59b8efc2cdc6b371dfa872e47cb98060a69e2ff4a703c8ff896dcac610bce7f43f68d967fd0fda1fa59b8c46d93090810ae29630536f17fbdac27e254060112215c07a3dec3bff96e0791ff129aefab6ed4bcbffeab6beac6ed1e72876600fffc25335f561034235dba503ffd4a98f5e2d8e7ff84b1ef632c3ce57cb0f394fecd82fe161e72be466730208806e242514dc484a27b8180c4b7030188ee010220de61ecbf91c71f84b0c74b817f7371609c938232e57ffdd6ffbb81feb58c84ff8256d37163f1d2ff86b9bfd38c8bf9d8744ff84afa6e2f7380448057),(certified 160 0xa4b95ff525cbf8cda6ffa943e5fda9e1cde383cdca706feeedc1e378e71fd4f0fa7b653f859dad68bd5e9fe84a88c0b53e3f40996b7c7e8232ebf3cbfbec63ee31db8c70d63988584cb710b098ee4253c604d7a459c534f92a9ecc5736571c029c7308a1002e42599a71b5f5337607c8a238a37cc0f2b8f95a67e547cae97e014e6190c741cfa98fc547ed29fc9477251c16ed7b4588004437212a7300a0086f91c042043b812ad9b8b0325caff864b97f7d6538f2916418499bd11e49812d1e81960cfc847ffe2dff0e8c9713feb8b26fa8db8d1652fd464b81fa325ce7f164df25621930785ff50062a535e74ff52a6063010dc0c6020b80480877dd1909ff04ae66e2c638a7)⟩),(certified 284 0x5172bffb90bf00e4b73bfe129aef2b09d25b9c3ffc257a619c5cdfe12ffa5603efe528dff7f4ac51c46221002dc442003b8c2093f094918ca513f095818ca513f09607d01f403e85778c402421b88048417194127e12a0309f62e5fc25fdf457ece315fced383c143b984fb172fe12cad38c07dbb4e0f0ad38c51be741ff38cc553f094d77d58d9db72fe1299afab1a4a27e12c0fa03e801f42dce6201210dc402420b80410457cce020122dc09576dc5818b95ffed85f88f46b2fe12fed16094831dc5c7e12cb7e94fd134e30ce998ee2e3f097f52b19f4669c7f52b11a49ca790e04a30ca45cbf8bab2e5fd489a69a72feb2e385f4d38d34e382e97e262e1a22c01ffa69c65c70be5a5030ca69c4ffae0b9be9a71934e382e97e29a73794d39cfe0b9be4f4431108016e221001dc9f70bfea00c52c6bca81ffeabbbead8a4af2fffaadafab62540fff58b4e47c2d391fa2d333f00ab54c482225b890444770301896e060311dc020441b971917f04aeb6e2c13927)⟩)⟩
set_option maxRecDepth 100000 in
private def k88 : CertifiedGoal eight := ⟨g88,block_compact (ts:=decode 1 0x4002037) (out:=[g89,g92]) (by decide +kernel) ⟨k89.valid,k92.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k93 : CertifiedGoal eight := ⟨g93,(fork 0x4002037 ⟨(certified 153 0x1b8ebf28d3cfd549b65872dbffeaa6ebac800625b869b72feaa0c1cb0e5b7ffd666665c7ebac6e3b3dff09fa6e6ac040605b869b72feaabeeac1cb0e5b7ffd54ddd59000c4b7f4fc1f9517eec85f84a9f2e2c230e5ffadd7e988c3887ff5877add682213f86becd311998a52003fff5537716400312dfd517efd85fcefdf1296cb8b11872fe230e5fd68397f6c0f1f897ef8b183c4ff88793a19003fff71694fc4a6eeb2d87acb47fca7df2762f3dff8cbc59a200fffdcde73f12c38e325a72be4f308d200fff97ed797e91ce616a3400ffc2798c675b6acb2c8c8e6012003fff29f7c98785ff29e4f7ffd27783a1007ffe25a1f7fa52fb2fde5faaf2fdf5678cbf43ddbeacb0a01816e140301dc1a703fff3097fc25a746042f65c59a708e63aafc1d59dff592cbfa9701ff2774d7ffb0abf12c68c099047f0aeec5c588404037),(certified 243 0x28391ffd894e77fdb0c87097ff89b968ba51e2ff425b3857f6ca27fe965aba25c2fb2b0220c8c3218c020c22b8041849721282faeb55279f897ef9667c7e9a768b21282f9ab0ad0cfe99b68b26eda2c020820b9096400f0beeac020822be670100916e0254e9716120e04fff120e1dffc5fcb2bf6baa1abfbe596a85be18216d8593920e1dffdcf7f2934fc84b0c9728bfe6a1160750bee2c438094b25c58687037ff8907027ff860e47fc3bdc1912007ffe3725c8fff3dfc28f3fa55e2ff6b16cfc4a0beb2cb37b97f29f7f7a3c3fe9778bfd09416cc58b89a1ca4b64007ffe69479f94c9e0ff1282f98b0900a02e537b82dfff591ee27fd66f72fea7df6e38737fd2ef17fa1282ef8b291f705bffeb24f713feb23ee5fea1e0ff6eb8737fd30f17fa1282db8b6e4b72fecc947898801fffd43c1ffb51e7f4c3c5fea645e6ff1282fb8b0b0190ee160320dc080225b810044776efb77c38c8bff6130ffc4a792e2c13927)⟩)⟩
set_option maxRecDepth 100000 in
private def k87 : CertifiedGoal eight := ⟨g87,block_compact (ts:=decode 1 0x40017) (out:=[g88,g93]) (by decide +kernel) ⟨k88.valid,k93.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k96 : CertifiedGoal eight := ⟨g96,(fork 0x4020017 ⟨(fork 0x4220007 ⟨(certified 139 0x6db07f974c72feba6382fe98e0bf9d0e23fa638be98e0bf10544c29f7c42597439708be2bfce8711f8739bc1a2d7795888448770718e6ff50660212fe9d609dcaf94ce5c10ea1888c403715c980e60e9f8965743970a772be01cdaf9ab1000906e2aedbab01094d6dd5900444771577dd58084a6beeac446201b848408170118086e0230105c004043bac3917ffd65f84adabe2c51b647ffadd7f5c87feecbf095f57c5a87),(fork 0x4200007 ⟨(certified 332 0x30f65fd67327eb95fa2ea71827df5f16fcd31c178c369cba698e25c936cd8e6ff5aca7190bc616d3972e3809ff0c3fcff3d67156cdc5bcc1a64f723feae66e2c806241b900c48175dcc9faf37ebbd3bd051ccc31b5427bfbdce3fa8497bc48fea127b9c71864990979bf6c758d63ac607718c1cd8e6ff5e6fda4093520499b1cceff85af5f717f9eb39673ce04a24c523d9bfd3bdc7ea44cd45917ff5162a57ffbcba7e2535de56221121dc52066e2c8bffb8b287fe12bd32018902eddee3f50866e71655ffdc5943ff0961d718a7a4594bf093cabfa9e8c788c442243b848800b7091000ee0eee0ff5c191ddc7bfd9a71bb8f7f15bf5dc7bf88becc4ff94300c35bb91ff5d1d71addc71ff364b3fd6ee38ffa3e3ab7eaddc71ff4bec1e61c53277707faeb7ed1905ff97eb97eab7ed6fd0d10cc7b563ff7f563ff425c191ca320bfd6049ab024cb3dc37e0eb50c082201b84840817090810ae2c8eb8c67d0065f647c45ac6d569feabb66ac14e3c5fefb9694b5a9003fff129ad9ab110088ee2b93158f07fa9c78bfdf7252ff129af9ab2088906e2310405c462082bb53a7faaeefab0538f17fa6d7797f129aefab0208806e2adafab1eb52a48803fff094cd7d5900c48176e74ff52a63cc9bfe12e0c8e6d38c0369c61f6730208806e342011dc684021bb559c6ffd576dd5829c78bfd332af1654801fff894d6dd5888044776ab3a4ffeabbeeac7f763ff40df8ffd094d7dd5810440370908102e1210215c6c0021b8d800417108010ef3271f825b746043f99a7),(certified 375 0xdb63f14218a9783fc99a78b3eca3f274fdca39e9473728e2e5ba78b118108af4cbc47fe84b9a6388e39704d31c3fc46980f06bffeaeebcac442245b88844877156cd958a9783ff1b2adfbdea532de1c6f52987d6e9e2e9978bfd0393c57fe25333656d898e13ff5c1679782f25fc167877f828fa131cde1f3ccd95900c48372018902e1210405c51a604099046748a66a45330571cd020265ba0404c772129e3624f857ffab6368ec9c55a607ca47fd6387eb1980fa099094ccd75b337c6d1007ffeae66bac806241b900c4817141981026425286cbdb0ff575f5d6d1d939673ce29d303e4e9f54c7e5272faa6380a51cc84a7cd3241e0d7ffd5a9808448770108906e2ad99ab0208c84a6666ad3181e57fd5cccd5900c48372018902e2b930208c84a6be6ac5c079affd5d7cd5808448770108906e3210405c642082b8a54c0933224c139c0a67855cf029cf858ce8554f606a98670a99eb24ccaca380fa318c8800771910006e4254e6d903caffabbafab68ec9c55b375604999fbb59842ee73ddacc21c9304e425333756992078b7ff5733756403120dc806240b8abbeeac0933224c024421b9094d7dd583903caffabafbab68ec9cb39e7f4fc1c240043b812afaf8b)⟩)⟩),(certified 95 0x5bb2fe284314698a74c52a6014010df23808408770255b5f1603bb2fe9929cbfad64eca4ffdca2d728b2e8a1bebe2c0963408a6675caffae57e1d1a72feb0e972f469c705d2fd469c5f469c17eb5ec1e484436c34e6ff5fdc2fb65a3fdee1fb65a3f874ed957f6cb47fb66794b00c54a6b4a9fea54c0c6021b818c0417009010efb9917ffd65f84ae6be2c638a7)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k97 : CertifiedGoal eight := ⟨g97,(certified 179 0x2f63f14898a40c5086221002dc442003b8a00c51c628d3200808ee401010dc52c62a5314e9808400770108006e2aeefab156d7d58a54c802023b90040437f4fc1c240043b812aeef8b09ec7ed96e3f5f4b2a7f20fa42edddf162cbbb337f857af965881b6be2d462a7ebe9654fe07bf4865bebe2e53c870251066d42fc5dae3f5ff52ff1cfbf1cffd32fdf8cffc73e18f65aff252898a40d58be5febfea58fa65fbf19f17d9f0c7b2d7f8e510c442005b888400776d5c1feb93eab8f7fab2e3571eff07d15c9eae3dffa99d0ff94d00c52c6b469feabbbeac55b5f56bce3077ffd4a9810404770208086e360010dc6c0020b884008778e43fec65f84aebbe2cd3847)⟩
set_option maxRecDepth 100000 in
private def k95 : CertifiedGoal eight := ⟨g95,block_compact (ts:=decode 1 0x4020007) (out:=[g96,g97]) (by decide +kernel) ⟨k96.valid,k97.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k98 : CertifiedGoal eight := ⟨g98,(certified 385 0x2871f9310710ffeaabecadb50e6bff552618d43953ffd5418648c3987ff555f757e9f83848008771577d95ccae47fc1cae47ff9efdb44dbf4dd3c5e694ff42535f65698b723feaebecac440245b888048771419825fbe4099094a1a8c543fd5d7d75aa72000806e2b930a7df208c84a6be6adb2b9affd5d7cd5808048770100906e2aefbab0a7df3f3eb918e3cfa033a66449804084372129afbab4cab95ff575f756a9c800201bfa7e0e120021dd94cbf095397c584872ff92ebf0c861ca9ffeaab6c2d3121c43ffafba243905ff02df6621c55db6163339c3bffaee3cfd59e0ff1094d6d85b66383fd5d6d85900044772000886e9ad33f5f7403399aef6cfc4bf7c4250c6d9a5cdfeaebee2e93c4710edb65f90fdf12962f8b121cbf890e5fd4b65fdb0c39affd5798759ca68600fffdb24a716fffcf7c43c5fe84a70c080201b8af0f759c58cac801fff8ed6728c669803fff4eb380ffd4fbfbd1e1fe32f3e7ffa12823308088ee2aef98b27ce7cfff0be72ffba253802800fffdb7267e6f0a7f8943988004817190020ae2aeef8b587384fff6b9cb4d2007fffb5ce5a3a400fffd4fbe2e3ce00fff1979f3ffd09441810040375a2f9faaedb8bdd39c58cac801fff8b9ce07ff61e72d52007fff50f07ff370a6bffe34f3e7ffa128c3308088ee2b3337ce7cfff664d4c06400fffea1e0ff72f63ff4250c6040100dcac0040b958008570a0008ee140010ddb90fcac74bf84a78be2cd3847)⟩
set_option maxRecDepth 100000 in
private def k94 : CertifiedGoal eight := ⟨g94,block_compact (ts:=decode 1 0x40017) (out:=[g95,g98]) (by decide +kernel) ⟨k95.valid,k98.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k86 : CertifiedGoal eight := ⟨g86,block_compact (ts:=decode 1 0x4002017) (out:=[g87,g94]) (by decide +kernel) ⟨k87.valid,k94.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k76 : CertifiedGoal eight := ⟨g76,block_compact (ts:=decode 1 0x4002237) (out:=[g77,g86]) (by decide +kernel) ⟨k77.valid,k86.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k102 : CertifiedGoal eight := ⟨g102,(fork 0x22407 ⟨(fork 0x22417 ⟨(certified 273 0xf965fa65731801fff576d5d62bbeaeb000990ee995cc6007ffd5db4d5862785ff577d356021303ded38ad38fc255fd3160629cbf966d98c505001fffabb698b5a4d9fabbe98b0089a06e334e3f094df4c58a4a737f8e62c7fe1b7839fff49703c8ff894a1871c60d98600fffc04253375d60006125c55f75d602129bbaeb0201186e040313dc080625b8ae0c042536d5d60226315d89c27eabfabac14d3c5fe84a6fabac080461b8084c0b7010980ef333197f2329cbf84aefa62c73a471f2c97fc14bbc7e90eee47fc990789ff25ad7465cb1c0b0c01ff81ae0dfdafbf92b086b4f5d6b438c1b322003fff09e6ba313ff9ace5ff9ace5fe4b2d74627c35f6719be08d65abac044c62baf264fd56f5758dacc3afe4c6f09ff931bc27fe4b5ae8cb86be8de67c2059eaeb0109082e003321dc006641bee631f95a71f84b9a8c0876e98b1f92bffc65fcd3197f9ad184ffc8db8fc4b4d4b813fdd31709e03807b109ff5da32fe12ea8c98851fe0afed4c580444817),(certified 159 0x2a934ed2e5fd66f4d3f617ebae160fb41805104972cad633bfeaeeebac315ac6017ffd5ddcd5805104970255ed3160b2759bfd66f78fa67d21f4af420eaf98b0cb719bfd5ddcc58129b698b1f948ff15618069e0e7ffd25ddc8ff89631ac65fcfa190e3f1dc8f858a86021299baeb0166737fc94ddd75810540f7020a816e021000de65632fe46dc7e12cad4b815f6d3160122005c024402b8e9761ffb381feb2b1117ff04ad9a62c52439effc31cdffb5884ff998d44ff84af9a62c13927)⟩),(fork 0x20427 ⟨(certified 267 0x753afc3471cfc84b5a0156e6bac3471cfc84b73e8e7d82cf30656e66af23812adb98b1f4ebf0d1c73f212dcfa8f51eb9f4653ac237e3025a3d032cdcc58fc5bfe2c1e17fd7f4eaf7d3abcc971f873581ffa75787480628e31469810440770208806fb9884ff82573731631c538f875fa67631801fff57375d6b4913f57775d6002101dd33b18c00fffab9b9ab0c5cb91ff5a3d08f42e5c1e8f43ef77356022113ded3812afb98b01c1c7e590e31801fff5737316b4913f5a3d4911c0ffbb98b001080ee04a6ee62c531c1fe2853165bf49b6382cdc69b63897b4c5586024133dc048265b806de0e7ffd25c0f23fe25c5a39fdf4001e47c1fd43154f07fa9a78bfd096469c65c9178c06f33e12acdd75b326c5ff553c1fea69e2ff425c5a39fdf40a4acf83eb775d6042133dc084265b808400379b632fe471c7e12db52e04fddcc58e748e3a1d87ffd0ebf187109ff04b0d4b86c428ff065dae62e03967),(certified 215 0x4099094c9810264253335d61b88e7e4253735d60011405c002282b8104642535b35604119094cccd586e239f9094dccd5800450170008a0af69c09577cc5804e3e7f4119094118564e7f52190965bf4a7e820c861b8a875fc84b1dfa0efd087f1808448370108902e04a1cc05f70bfebe767b9d9e3b515fcecf09d00c51c61dee23ff51a6041101dc082201bc7117f04aebe62c73a47)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k103 : CertifiedGoal eight := ⟨g103,(certified 273 0x7565fc081321299303a95008423212ea5403ed6cd5e67025786f04600f385ff597565effa86797565eff295c7e5d581f2eacbdfe28201972213fe095d6cc582724e14d589ff0ac91f7e813212999aeb0336630d98c014423212cd98c36630029b3335791c0956ccc5bd218eb5bfe0fb85ff5007ba4445ffc12b9998b18e29c28e4cfd549a748e627fd647d34fd85faa4732e11b41e672c87233bfeaebebac310e46017ffd647d6efda7bbbf421c8c3449600fff77e907ebe6af33812af998b0593acdfeb23ea74e7e90faf955847d5f316196e337fac8fa9daaafd6efd16e3107fd461f5f31604af8c7e523fc599f48a60bf98ae3ffa95829c5300cbc1cfffa43bb91ff12c7b232fe7d8b20bf8c571f8ee47c375430108006f30c8c4ff91b71f84b0ca89f035ee662c139271ccb7fd9c0ff5ac888bff8256d33163ad92ff8639bfd39109ff3b1522ffe12be998bdce0112015d7380048057)⟩
set_option maxRecDepth 100000 in
private def k101 : CertifiedGoal eight := ⟨g101,block_compact (ts:=decode 1 0x2417) (out:=[g102,g103]) (by decide +kernel) ⟨k102.valid,k103.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k104 : CertifiedGoal eight := ⟨g104,(certified 266 0x4419186431804184570083092e42504f5d64e763f61f7cb1be3f4d3b45909413cd5e67012a7498b58fdf9beb32d89ff61f7fbd232fe425e3d55fb68e7c2e84f7160252c93161bb037ffd8fdf14e70922600fffc5eec7f87dfaf763fa4de2ff476b8fc478b21007ffe4b0c56427fd2acf0c56187fc315861ff062b3cfe4c42facb9bf37c39109ff094f24c582724e139ec7ebceb3a05753d75a76ecbfafb19658fd049a9e6aed396438cdfeae7abac310e309ffab9e9abb4edb75f84a9f262d6b65fdbbe588cac0cfffac6fa36996049a9ee2c336633bfeae7ae2dd8ebf094b64c5a936747ffd6b65fc2b19ec2c90d001fff9727a0691803fff21d5c8ff897facb6ed04bfc9e89cff959d9afc0676007fc0676284b007fe033b3be70d9bacb2aa34ff0f1cfc975723fe2536d59637dcbfd5469f8975723fe25f51af61960005b6fab2c080627b8100c4b706b180ffe618c8fff642fc4b0d4b813bd931639d238a5b2fe58d2b033ffeb4e603a2007fe17b378bd9bc6959e7f1e77f56586ba01ffecb9b1ff09618851fe0edd898b0dd81bffedd83fedd83fec7efd8fdf17a03fe43a9affc253f1316010120dc020240bd87)⟩
set_option maxRecDepth 100000 in
private def k100 : CertifiedGoal eight := ⟨g100,block_compact (ts:=decode 1 0x40017) (out:=[g101,g104]) (by decide +kernel) ⟨k101.valid,k104.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k105 : CertifiedGoal eight := ⟨g105,(fork 0x40017 ⟨(certified 343 0x14298abb66aed3812aa30178f66fb8f424f8604a04c0b6d66ff5cab3db5947f9767b6b28fe1b58bdb5947f956793300d388bfedaafc2575db1639d238c855f8bc7a63d067698b55fa2afd3a556e95588db666af23b6e17e12adad8b1b0abf16abf76ed55faabf76e3dc7a2ced998b7642fc25ed022b98da85f9618d677fd74acf0c6b2f7fd3b3c31acbdfe53b8fc31ac0f863597bfe959e64c03d8c427ffb157e12b9ad8b18e29c6d31f8a0cc08132129436c9719bfd5d7d75800450170008a0ae2d5eed00b7930208c84b57bb402d6be6ad312e309ffad5eed097190dff071ebe6ac042243b80844837b4e334cbf84abeb62c0c3997f17b402b77cc5854891bf747d51fa020c86425ed005c734ca719bfd7b5fa696ff04febe62c002280b800450577eaafc25426291ccdfe2eba47d41105fc74c2c47d14e29967b8fd4198065e0e7ffd25d9c8ff897f66b20b82fe04ce5c11aa1810440370108006f32c65fff655bf84b2d4b813f75b1639d238da60ff4e92e5fd7b50bda85919ac0fed42c28ee7aeb052af1fa43ab91ff12d768cb82b811400ffc8ae5c16ed3d75808c48175cc427ffb157e12b6ad8b146991ffda65fb7117f0e232fe66997f12bead8b84f01cb39e7),(certified 165 0x4d4ac09ffeaa9ebad3115819fff554f35769c55cf5d607ef40c82642534f5d6d998cdfeae9ebac000280b800050571573cd5887be4119094d3cd5a633184ffd5d3cd5808048770100906f69dbbf7c254e5b16a763f2f9624ac0cfffaaa7b8b1573dc5887bf838e7e4258d0e5c16b4f71699a319dff574f716020120dc040240bb2957e12962d8b09d81bffe9d8fd4a65fd30cac09ffeabcc2b125c090d001fffe1f7f39d8fe9378bfd21cdc8ff897906b003d84fc0dcb69a801ff81b971dae1810040372e22fe56544ffe52afc4a78b62c73a47)⟩)⟩
set_option maxRecDepth 100000 in
private def k99 : CertifiedGoal eight := ⟨g99,block_compact (ts:=decode 1 0x2407) (out:=[g100,g105]) (by decide +kernel) ⟨k100.valid,k105.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k75 : CertifiedGoal eight := ⟨g75,block_compact (ts:=decode 1 0x4000237) (out:=[g76,g99]) (by decide +kernel) ⟨k76.valid,k99.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k110 : CertifiedGoal eight := ⟨g110,(fork 0x4022037 ⟨(fork 0x4222017 ⟨(certified 15 0x1ec8bfec2afc25da1c4c823f815fdaacb),(fork 0x4220007 ⟨(certified 241 0xe854bfe024bb391ff129230eb706cc8c01fff80ef319f895818c8980d75e4b9fa8d301de653f12fe956027a3799f07178c242402b880cc0b7101980ee0253b391ff129931b5b836cc9001fff80ead497f894ccd758c8980d71748c7ab8e3028d860246462f127ff8965ae65c04f545e55fc11adcd758c008897008990ee011320dc04252869d6e0d991803fff01ddeb2ff1299baeb191301ae5913cbfac89e32278c136fbaeb01097f4ab013d2bccf838b775d61212015c406605b880cc0772d7638dbffd6478718e2f36c7337f848f06024649bc49ffe2536d5d65226245cb5d8e36fff55fd5d60253479e9fff12fe956027a47857f0796fabac242402b900cc4f72019896f29e43bf617e12b6eacb1d70bfeb55ffcc2ffe612ff84b4e8c047f7565a87),(certified 343 0x1d0abf4ce707fab632c9ce47fd5dcd75aef6c3fd5ddd75b137dc7ff576d5d6c51f23ff577d5d6401313dc802625b900404772008086e58e723fead4cb0e70effeaee66adb1ce47fd5ddcd59740f3c3ffeaeda6ac3181e2a7ffd5df4d58884c537110989ee221012de53dc77ec2fc255fd5960625cbf967b83fd5dd6c5963dc8ffabb998b6cf707fabbb98b2e9ee47fd5db4c5b10743fd5df4c59844c4f73089896e611011dcc22021b8ccb8fc2537d5962925cdfe01a79cbffdd6293f129230fb83662007ffecce3524401fffaa9e0ff0e3c0efffa54f07f89581840180d71469b3184fd54f07f871e077ffd2a7843ffc4a78c680402b8500c0b70a0180ee01b79cbffdde6b3f12c3ae35592e287fcaee38ff93e3ab7e83d5931bdc1b663007ffe0212c875cb80afd02db335d61006035c55860212c3ae305e37c5231c178df14edcd7594888897191190ee322320dc77363ff7b363ff425286b57b186862003fff01094cdd75840180d7157dd758084a6eebac680402b8500c0b70a0180ee0d60f3dffab8301094db57594898917670f8bfeabfabadaa427eab783fcf793fd094df5758d008057110989ee221312de53c87992e3f2325cbf84aefab2cd3847)⟩)⟩),(certified 263 0x2aaeeeb562d9faaadaeb1549880084371001082ed8b737fad6b6fa32961fe2dc2dfe13f576d586316e13ff555b3560e2dcdfeaa0c846227b908c44b708a201ae9958737fab630c958709ffabb9aeb1001082e58ac384ffd6b4b44d0e5119400ffcca587f8ac3889ff5a46f530c2b0e0b7ffd5dccd5908c44b708a201ae04abdab2c26ce0ff5ad37b5d338d7f036d5db161d6723feb5a6f4332e32b385dff04bd5b316db383fd6b4ded74efa3beb38d7f050d5f316410210dc820420b967383fd6b50fa7ebb61ff7eaf7f050f75b1618e723feb5a87dfb358efa03f7f6dcd2e6ccd600ffd0fa39c71fe77d17dee662c820420b8129b6acb1d728ff00cbce5ffe92ece47fc4bfb7596709dff19c67e5bb8fc0fa1b6918730e0d98600fffda9427ea9783fddd53fd0958180050097146993898e27fd52f07fbbaa7fa129e30218806e041503dc082a05b8065e72fff4976723fe25fb9ac18c39781fa35fa5cc65983400ffeddc7e07d14b64c0425fb9ac0318713f270e6b771f85e1c37d99aeb01097ee6b0630e5e07ec1737cb771ffdf60b9be44db9aeb0902916e120521de43fcbafff657e12bb6acb0091002e0122015c6c330ffd5c0ff595909ff04ad9ab2c24b95ff52767bff0b737fed645fccc74bf84af9ab2c13927)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k111 : CertifiedGoal eight := ⟨g111,(fork 0x4020007 ⟨(certified 369 0x54e3f01a87c8ffbca23d931ce3f4037826352f91ff7aca27bb266d3e9e020c231b5f1e13ff4398458403708b0802e4253c6b3a6ff8341e1c1e118719a003fff4d7a459b7adb97f7b597a2765471744ec5e014a3984508017212f69b45df34eca587f845be61140015c0956dd658ed95facb4c5ff0873212f6b9f42e4d605984c094cdd658eb5bfe2fb85ff5f6cb47f76cb47f3beae1c7fdb2afed968fe232018b82e6f9df570e3f41737c4f9c628d3020880ee041100df7322fe095cdd658c714e36d8fdb3bd837ff5fb27f9fa1ecc0fff9fa25f9aeeb5a4f9fab63001080eed9dec1bffafcd39ec6af90e387b303fe438e33799aeb0c41e47fd5dcd758c1048372008086ed9dec1bffafed97b29c66db9ffd6623ffb29c63779adab0c81e47fd6e7d0db73e40f013fee7d14ba9848840b76cef60dffd68e319ec6af90e38498e2c7ffd981ff21c722bcccd58601e75ffd5dccd58c10483794f71c0957dd658f765fa643ec1bffae068ff3f421f6447ffe7e855f35b16b4a13f5775b16002101dd321f60dffd7060e60e74607e4c1cd064781a81ff260e622bcccc5860bc8ffae0c1cd97d12659f05e027ff2fa19fdccc5949048373088086e04a6eeb2c7e523fc1ddc1fea00c036f397ffbbcd67e252461410005c51c6cce30e91007ffeaa783fdedd3fd09581880c8057177707fa8d327a6b95ff553c1fef6e9fe84a78c282000b8d0840771a10806e01a79cbffdd6293f12ef7e83ae3f34e07a5ec65983400ffd5bf4435936270be7ffaa5e0ff532f17fbbcd67e25defd00eb979bc7349f67d5bf431d99aeb6a0c8bfea9783fd4cbc5feef359f8977bf41d71f9a78b26f937d9f120f14ff164df24adcd75949048372920902f21e64e3f236e3f096dd1808fbbacb34e11c4db21ffcdb1f8c3917f04b0e8c1b208fe05ddaeb2d63907),(certified 199 0x129231780e7e12b035dc89f84953e6ff4099256f9bfdade1f978edc23b97acc13211938fee5fdd755d0168e6611100dcc22200b9094f1b4764e012a031780e7e12ea7ed3d40fdb973e0ffb981e9d1ee98e5769ed7408b1cc84bae903f609b3f5d0e6f9d07fcf71c0957980b2873f094098dcf632fe129735d489f8439909509b4764e04a70c0b71f8bce17fd4018bfea5903f45727bfa978ff8ad38c3b9c47fea34c082203b810440378e43f04aebeb2cd3847)⟩)⟩
set_option maxRecDepth 100000 in
private def k109 : CertifiedGoal eight := ⟨g109,block_compact (ts:=decode 1 0x4022017) (out:=[g110,g111]) (by decide +kernel) ⟨k110.valid,k111.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k112 : CertifiedGoal eight := ⟨g112,(certified 371 0x7b1f8cf463f094918dad632fe12e3a47417eb4d3aa161fe27603088201ae04a6cc17b1f86f68cbf84b8e9017eda3182f82604a28c01d70bfeb2f651fe5d9e5eca3f9afd4a38fcbd8bcbd947f13500cb922fe095d6d6582724e14ecbf8ef463f09581aad9bfedac8c677fc259ab198fbdd207eae561fe153b9845000570255b3596033b2fed9343893ffcdc9a30effe12cd58c9d8c3a8d60715cc097b404f231b4b7fc1e70bfeb0cecbdff4ecf0cecbdfe0f56ac93f867607c33b2f7f8af807ba484ff82573359631c53851a89faaaeeeb562d457f5f4fd116a260a356d75aad44fd549880484371009082ed8b737fae0fadbe8ca587f8b70b7f855d5db5618c5b84ffd556cd5838b737fae0fadbe88aacf8b717849d06421113dc842225b844100d74c8759bfd5d777586487584ffd5d6d75880484172c43ac27feb83eaa116af4652c3fc43ac44ffd422c7bf5db561843ac16fffabad9ab2108896e1104035c0957cd6584d9c1feaabb62c3ace47fd556cc5b6ce0ff5c1f5afa99d8135003ff3be8eface35fc20357cc5904484372089082e59ce0ff5c1f7ee171df85befd5eff1d0bbebb62c31ce47fd707dfb85fd9ac77d6cb85f43ea1f4738e3fcefa26bd6cc5904484170253735963ae51fe4e65c8ffafa6177f144dfe985df968e3fe985f4c2efc4540300cbce5ffe92ece47fc4bfb45a2ba2bfe2d1c7e4ce5c2e5230208806e01879cbffd21d9c8ff897e86b07b59781faba5c1e6bf4b98cb306801ffda38ffa6162fac9c87986b2fffb2bf09619a5c05bdcd6582724e3556ffab81feb59213fe095b4d65847b2bfeda54bfe16e6ff4e48bf9d8d13fe12be9acbdce0112015d7380048057)⟩
set_option maxRecDepth 100000 in
private def k108 : CertifiedGoal eight := ⟨g108,block_compact (ts:=decode 1 0x4002037) (out:=[g109,g112]) (by decide +kernel) ⟨k109.valid,k112.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k113 : CertifiedGoal eight := ⟨g113,(fork 0x4002037 ⟨(certified 357 0xb98fdb9cc7eb23e823e81fd5ddd618e732febeb5587daac146adaeb4d659fac8fa023e821d27c9c800021bb636621ffd7b6ab2a1cfdb31838d5db5618c6cc68fffac6732e5439f1db32e10f56cd5838d9887ff5edaac7c39fb663073a0f43a67b8e996e0ff56c6592dc8ffabb9aeb518a87fabbbaeb560cb8ffeaedabad58b247feaefabac800627b9000c4b7e4e400010dcb16e47fd5a99616e1dffd5dccd5b62dc8ffabbb9ab2eab9e1fff576d35618d5c54fffabbe9ab11018a6e220313df43a67b8eca65f84a9f2b2d92abf11ccbfa6239887ff5b3db966fe32556073abbe2c3a2398d1fff5f62ac2d1ccb817eadb8b6c47310ffeb67a0cfd32556065ecf43a672cd2e6ff57e658d2e13ff57737165934b80c4c01fffabb6b8b6cd2e6ff577d716400313df43a676db2fc252d959623997fc955fa731fda997f0cd9c98fff859e17fcb9230e550c01fffe6d63ff495e0ff1299aecb6cce5fdcf7f0d49ebf9bd633f129baecb0101816e08e638affc61e56fff71694fc4b25ec62ff471f3fc4b0e2dfc258739f858739f80c39fbfcb7e460399ee5fc61e56fff71694fc4a6e6b2c460643b82b98e2bff19795bffdcde73f1299bacb0dde33f39bce7e25d5f771d2f805e1d77d2efa2bdbbacb0101816e04ec5e7bff19795bffdcde73f129b6acb158f38486400fffca7df261e17fd6f060007ffee6f4ff12eafbb8e97da69cd34e89e13f913c27f1eedf5658100c4f70201896e160011dc2c0021b830e07fe6d85ffdb75f8961d1808decacb34e11d6cc7e1b32fe98d9887ff58d9979ff0b99bc2e66f173378d994fc7adf5d962cdb339f836653f0df7cd658beb55814705f836653f1277b565876b8bfd57f56588814537110189ee220312dc3d80ffe4325ff094ec565a970bff6cc7e3665fcb98fed98fcdc2ffca261ff84a7e2b2c420203b88404037),(certified 253 0x15323fe36473bfe4f7b2fe1282eeeb3651ceffa1efd954997fd1076d72e5ff461d2333e7efff4318c410897188211ae42505b5d60441918643184418097088301ae42505f5d6200210dc400420b9b31cdfe4e61cbf84a0bb6acdd8e6ff43dfae88f7e9a768b212f5e8edfa6cbbb1ff76fd13e16cd58e79983ffd0f7eba23dfa69da2c84a0be6ac840227b908044b7088201ae0254e9596129877ff129813ffc3aae5fd87df3373b2e69f400b6319094177c58d2465c049001fffa1efb79d597f21282db8b572991ff43dfc1c93f212e863d3e80f42fb8bd0e99c04a592b2c36606fff129877ff12d5c218600ffff62dcbfacab97fc3efe7b31fde94ff4258699abfc1a66aff84678699abfc34cd5fe0d329f9430bbb2ca8eb923fff64b72feb26b97f87bfdecc7f8ad3fd0976f6ad339fd5a673f846795a673fab4ce7f6f434ca7e56c2dacb9b113f572991ff87bfdecc7f4a3c5fed20b9f89633f433f6119f5699cfead339f834ca7e40c2facb130189ee260312dcbe5f0e48bf84a792b2c13927)⟩)⟩
set_option maxRecDepth 100000 in
private def k107 : CertifiedGoal eight := ⟨g107,block_compact (ts:=decode 1 0x40017) (out:=[g108,g113]) (by decide +kernel) ⟨k108.valid,k113.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k115 : CertifiedGoal eight := ⟨g115,(fork 0x4020007 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(certified 95 0xd960ff6c539bfd629ca3f8a728fe63d14e2f14e51fc38c0301331ae21ffc4bd8559fa95fcc7a48e5c13691888c4037178f4538bc08a298094e8e47fc4b2eccb831e911c4f8205930008902e5da9c4bffaff2553f8c7a29c5ff92a9fc2d43301097b0ab063da472e06f50c446201bca790eb9917fdb45f84adabb2c519647ff2557edc87faa8bf095f5765a87),(certified 362 0x3658fc500601292355ab87fabaeeeb68ec9c50a6185d566ffde631f928e1c93a603e826425326d931c8ffabadaebb0ec1c506604cbc9e5fd026425286b3570ff575f5d6d1d93900404772008086e2963187a67e12a036c6391ff575db5741ff38abb66ac2ea8fd1ffbf3efdf7efbe7d1989e60146119094d6cd5b618e1dffd5d6cd5d8760e2b930265e4f2fe8232129af9ab0718e47fd5d7cd5d07fce221012de53dc70255f5d96061acbf8aa8c025026d9ae0ff575db16d1d93ab0a07ffabc303cc63f251f928f98c71989e6018611909411b635c8ffabad98b0900906e1201205c583d03d01addf316041190960f40f40371cd67321feaebe62da3b27308808ee611010dc094dd7658a46b37fb6ae0ff5ab93e9d9eae4f0ae4f572785a80601879cbffdc5a53f129230208806e5d5723febaae38fffa747d571c7ff4fd2b93eab8e3fc4645300cbce5ffee6f39f894c9848048172ee7057ffaeab8e9ffa767e9a769a72b93eab8e9ff1010cc6ad63ff6ed63ff425c9f4a7678cfd56e31a9ae1bf062a86041100de53c87e875f8259746023eebb2cd3847)⟩),(certified 65 0x16acbf8bc7445f8d7a144e317a7d0df418d673fd34ea8587fec22c74ca61140015c0956d76580eacbf8bd3eaafdd7445fcb9af5e853db5b1604ba807b35d96325d7e5861cdfebd965e5bb47fbb27e5bb47f35fabb31fe5babf2dda3fca33cbf807b1917fdb45f84ae6bb2c638a7)⟩),(certified 65 0x2d63f14018b6d63bf67597d9773e77a28563b8e04a98c26b1f8aa8c094798166e0ff58bd371efe764f371efe33f437279b8f7fc84743fe51c034e43fca45f84aebbb2cd3847)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k116 : CertifiedGoal eight := ⟨g116,(fork 0x4200007 ⟨(certified 195 0xa663f1332fe9899887ff555df161d1331a3ffeaab6e2db13310ffeaecf43a6745279faaeef8b10f7cfb7ea7b0e5cdab970011e41909441b66ecdfeaebbe2e93c471576dc58e7bf961a7e425186d8dd84ffd5d6dc5b07000090ae934f2ff566639ef884a18c1cdd9bfd5d7dc5d2788fa1d33ae517e12962ecb1332ff4cc7e1cc7f4965fdb0e66bff54c61d4736b0e49803fff268e27fc30786fff0fbf66acf57fef4a7fa128f30200806e5d0e654fff5ed2a2fd3bb4a8bfda545fb29517fb4a8bf07311f9436cc19b1c25d7325001fffae94e5fc31786ffe1ef9bac395ffc569fe84bcb7589deb73fd6e7c51c53f84538ebfc7f9462101205cbab981ff5ed2a2fc93f493f5b4a8bfda545f83988fc86de61ae3939fff6e8c395ff87bec4ec7fe84b1a127e927e86382fceb94df8bd70c080201b858004770b00086e5c87e56697fb945f894f17659a7),(certified 217 0x598fdb599affd55777586359953ffd556d7583accd7feaa4f93900004376c5310ffeaabb6ac318a6347ffd556cd5838a621ffd541e874cf71c50064ec72fe07ae3f09491a4a443fd5d7775aa72000806e2853264c713fee7be68caf81ff6df71e5f1c65eb980fa099094c9b649723feaeb6baec3b0714198e7bf449cff4099094a1a6a443fd5d7d75aa72000806fc9c800021b8a58c03cf65fc25406d89723feaebb6ac440205bd271576cd58e7bf48caf9ebffdfbddbeedf7de86fb8c025c232129ad9ab6c25c3bffabad9abb0ec1c572639efd1267f4119094d7cd58389723feaebe6ac440205bd27d0e99ee3aa117e12a72ecb)⟩)⟩
set_option maxRecDepth 100000 in
private def k114 : CertifiedGoal eight := ⟨g114,block_compact (ts:=decode 1 0x40017) (out:=[g115,g116]) (by decide +kernel) ⟨k115.valid,k116.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k106 : CertifiedGoal eight := ⟨g106,block_compact (ts:=decode 1 0x4002017) (out:=[g107,g114]) (by decide +kernel) ⟨k107.valid,k114.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k74 : CertifiedGoal eight := ⟨g74,block_compact (ts:=decode 1 0x4000217) (out:=[g75,g106]) (by decide +kernel) ⟨k75.valid,k106.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k122 : CertifiedGoal eight := ⟨g122,(certified 223 0xf603fe497443ff897d7d00c830ff85ff42a2c123f7ff457e12a6da8b02d7b1fc1679f84b3564b817ddb51602561c0ff92b0e07fc2535b5160302225c020442b8263d8fc12eac8c096d9a8b2e71bff738dff03c0ff34d0e03ff04a666a2c039cdfe04ae66a2c1392705dfbf059e7e3638fc4b0d74bd8a70145b9a8b0067b01ff8259746191d2e13f69a8ba8e39d2383b83f04ab6ea2cfb961ffa69c7ff72bf1d4e3f04a66ea2c938ea961fff54afc9dfbe25b747629dba55fc374623dbba8b108880ee002536d516052700ffc12d37e81c85dfe17766a8b48e211111dc402225b807)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k123 : CertifiedGoal eight := ⟨g123,(fork 0x4022017 ⟨(certified 310 0x24e5fecfbe0212fa16f87766bfb3e9bd85f2c3814ff8dec2f9196fa6ac16e07fc25d1d1823d0ba2d5b85ff1272fea9c7eb3ef93d81ff161ca7ffb6c87fe2590e97053e1745cc708bf7d23f7cd2e4bf9a5c9bfc4aadba2cfc5bfff94bf00cbc37fe84b831117fe995e6c3875fed87003fe2c44c35cde031c1188b007fe685b69ab052ef1fa43bb91ff12e0c445f17d8d3fc2fa2f45f617c05f617c85b7d3561000405d6bd8fd61ecbf84a99ba2c516e5feab8fd73d8fc12ae6e8b29ae43ffa4b72ff319d97f3565c0ff82534dd1626dc7f46dc47ff569c7e04ae9ba2db3e0704e49c1ae3f7e52fe74b227fe74b242fff097429c0b230479bba2c1ce3f5571fad6d97f04abbba2c59b90ffcb371f939c5fe094d774588c4001750e2ab8fd31b65fc12adae8b2f71bff4d71f8c4973f09725cdf5cf6326dc31fd36e007fcd71eec38c5ce06fe54db698b15afb9bfc1094df4c58440105734c703fe094cd7458525b97f025735d1609c9385571f86d71f8964f47829c012dbae8b00c65b13fe1987064a9803fff095b574588c44037108880ee211100de63807),(fork 0x4020007 ⟨(certified 337 0x347efe8fdf45fbe2e09a794f453df65be089d9b82c56ddd1621d3bf7c25217d17a3f7d5b8fd5b8fdb131ceff8b0e39dff258bcf7fe129b9b2b2c078348c01fff8b01e5994c01fffd981e1619003fff094db5d5ec98e57fd87ae2ffa9f7cb798ffd094df5d58c100817100810eff0cbf7c330ffc4ac2fa2c83831c7e2e98e5fd4219981e10c400fffc53ef884b2c9c54ff80782fe64e0f02f0e67d164e57c2f0e4db8cafb73656032121dc55ed3562fad993fc2fd085fa1f6fe9ab0800202e2cd5ec99ff0bf55dcabf81b1c1e337a301094dddd58abdaeac042536d756421132dc55fd75602129bebab118088ee1520205c2a4042b814840770290086f19e47ef929c97f253937f8954df4582efdf5d2b227fd74ac84ffd74ac8248c01fff8955df45839c7e2b13c218801fff950f07ff37299ff9096198e0d7fcdf617de7eacc70be44d37e2c443c5a397a738bd134df35adcd95806de1bff42537775601c786ffd094db5d5829a78fd09653f6068e2d1c64fb1a7f815adf5d584c80817099010af19d633b2ff16227e12a6be8b07b8fd59c7eb59d97f93513f09575f45820f1fa7bd8fcdee2ff3665ca7fe129abe8b1765c5ff56dc7e5c9d97f4d537fc4aeafa2c462001b88c4001750eb1c83807),(certified 305 0x24e5fc49cbf8575ec162b9b60b15ddb0580051117000a22ae2ea7ebe5967cb2cbe596257b660b0009222e2baf68b15cdb458aeeda2c002888b8005115715db3458b22027df345800490d70009222e21c09417f45824e5fc9dae3f52261db5cbfaeefb6d70fbff6d70fbfefc67db5c3effddf48da06ddae3f580fd22fc67fe27bfc07e8a310c422480b88449057d9772fe37054fc84bfea457f9f4b7c7f52c07e8ad6b6caf75dcbf950f07fb74db97f3ac427e25ff522bfc79f6adb85f1fd4b01fa35d99b2b0eee0ff2a1e0ffe4a13f3a9427e25ff522bfcfa5be164e47c5938231003fffea580fd2c9c8f9736e6cac042844b808508d7118090ee2b9317ace3f1e7e83bd8abfc79fa2cedb9ab157dcd5808490570109212e2af69ab17ace3f11020dfd3560010405c002082b8abb6eac55b37562ff5922ff888fd5be1f7a3010a112e0214235c55df7560212e4fa24fa0416beeac460223bb348de5fff55b77560212e6e54c49f409ecddd58008ccf7157ddd58084a6eeeac460223b88c488571189112ec4e3797ffd62bf457e91e1c9c63dfe13b7b5d58084a6daeac044265b8b2200377f5d58084b93e8a263c9f40656faeac460223b89440817128810ae250101dc4a0021bc6731fbfd82bf343937f89557f45807)⟩)⟩)⟩
set_option maxRecDepth 100000 in
private def k121 : CertifiedGoal eight := ⟨g121,block_compact (ts:=decode 1 0x4022237) (out:=[g122,g123]) (by decide +kernel) ⟨k122.valid,k123.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k124 : CertifiedGoal eight := ⟨g124,(fork 0x20427 ⟨(certified 291 0x15f7e6f831972feb11d909ff08ecf3f94b9bc53cf95d6595807ff37f6557e25684d16117037ff95f7c2befb6b01ff9be6db443ff895e1345967018fdf34392fe6d593bfe2556cd1675adff069cdfe0fb8fd626cc070c91800ffc689bb01f99c1e1db7f575874ac26fff58732fe12a6668b0bbf7d77efae731fac8e65fc255ccd16531c87fe4d39bfc3507c3fc4af8c3707c3fc4bfbe9da71ccf1fe7efcfd146db4c5829978fd09643f410b7d316030120dc020241b9bb981ff368e679ffc2534cd16039cdff565c7e5ecc7e4c7301ff875991ff12eda3021e99a2db3e0704e49c3ae57f23f7ff457e12a6e68b05dfbfdc1fae731f84abb9a2c3ea57e4ee607fc9dcc0ff84a6b9a2c062444b8044885707707e0956d3459738dffbbef96257b387ffaa7cacb34ae603ff04a669a2c2929cbfa6b5807ff77df9ce63f12b9a68b04e49c177efae731f8d8e3f12d3b4bd8a70135ba68b02ed601ff87732921803fff18ecc73ff895b534580c4085784f01cb3807),(fork 0x24447 ⟨(certified 296 0x2cfbf67df6ef8b57a15e8076b33058ef663f094b7345887025216d16127037ff81617d7d2b3fc73f417d11b397958bd974dfecb2fc469ce9fe6cbac63cf93562a74bab153e5d58010c4f70031aa6e0012405f9d57eddfe7547f8964da5c0af0b68b000910ae09bd53f585f7e6137f48f607c2fa67d1733979593ce17fd53e5758a9d26ac54f9356000121dc54e5f562a74bab153e5d5814840770290806e052010dc0a4020bc6731fbeddf246b277fc4aa6da2c117efc8fdf33992fe6d9913fe25576d1602e278eb2dc47f13c72cb718a910c55ed3562fdd9ff8cf0e7e869bfa6ac000243b8b36b8cfff1381b5c1e227a3157b5d58abfaeac064203b804840770190086f19d63332feb19991ff09535b4585571fad6665fd6b3323fe12aeb68b00532f1fa128930e4610ff12a330ec610ff129b6b8b0536f1fa129beb8b019080ee012101dc024201b9b33301ff9b333253ffe129ab68b17b93fead38fcb9332fe17333cffe5c998affc4aeada2c062442b80c48897008910ae0112225c002442b807),(certified 325 0x2bef95f7db3397f0129b4b0bd9672feab933f084a6b6c2f759cbface4cff302cfc25333617b26709fface4cfc129b9b0b000a11ae0014245c004227bac9ce5ff6738fe8f4cffbd98fca7a5caff894de5c5ac8f39bfc084a18d6579cdfedaf39bfda8967e12b13366e7027ff812ae3000a21ae0014445d6479cdfed8f39bfd98167e129b6b8b0094df5c580049097000921ae002113dc4381282f68b017d2cbfeb65780fa1cd131753f4e965fff42dfd2b12a818a10c0228c4b804518d76cd7047ffa833156dd75ace6423ffd57dd7580c510d7018a222e2b83562c97faafeaeb0289212e0512435c55db3562ad99ab157ccd580850897010a11ae2b93156dcd58abee6ac042482b80849097157b4d58abfa6ac002080b80041057000090ee2aeefab156d7d58a54c062886b80c511171576dd58ab66eac57460214225c042846b8abbeeac55b77562afbbab018a21ae0314445c55ed7562afebab0289212e0512435c0a0040b81400857028100ae0502025e3384fdf2b5937f9a564eff89557b45807)⟩)⟩)⟩
set_option maxRecDepth 100000 in
private def k120 : CertifiedGoal eight := ⟨g120,block_compact (ts:=decode 1 0x4002257) (out:=[g121,g124]) (by decide +kernel) ⟨k121.valid,k124.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k128 : CertifiedGoal eight := ⟨g128,(certified 189 0x11cc43ff856b3bff46597f0c380ff929d10fffaeabf12c634b8059061ff0dfa15c594dc1ffa3f7eccb2ff23f7cdb3227fc25a9182e0fbfc15e66b8b28dc57febbf7d77ef969701ffc1679f84b5992e057735c5949b8affc6b703fe0e669fe84a6eeb2c1dd53fd0963799cfc63d916383cb6d596016f2632c801fffa6745e6bff129beacb019080eff1ca32e4afff3465c0ff84a69ae2c0d6e07fe8d38fc98b80fff621caff84ae9ae2db3e0704e04b729fffe52bffb83f232e4bf8975277fc97429c16a011ff067bbae2c7dd25fffba5f935c5fe496e53ff094d75c588c400173f151fff8b7feecb2feb9965fc12c68c52300f59ab8b0fc95f86dc07fd65385ff097774600e411fc18f9ab8b04e211100de63807)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k129 : CertifiedGoal eight := ⟨g129,(fork 0x4020007 ⟨(fork 0x400017 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(certified 301 0x1ee2fface3f2e703feb5839effc255d7716041e2ff01096270709f813c613c620dc301094cdd658084a6eeb2c424225b884844770109623c6023c609adb56580999578affc4a6fab2c064203bfc701097791e6b48f3a48f319e3028e430109644f1cdff227835fe678724e5cb824e0e79fc90fc6400133dc0425cdc7997b0e5f158e021d9b98b01094ddcc588404077010977a47c563da91c5a91c48b6d31602672f21ff894df4c580c048370180902e1100415c07dcb4ad7fe251260212ec58e6b70e5c58b1c41c660212ae301094db5c58099ecde6bff129beb8b019080eff1c224040b84480857001008ee002010dcbdc20fff9bdc5fe129abb8b020f17fd5b71f9b6e07fcb9073dff84aeaee2c462001b88c40017),(certified 85 0xe71f9b178fd4198ab6ebac464223b8ae0c55fd5d6032101dfe38b91e396ccccef8591872e286db9ab157dcd5880040b7157b4d58abfa6ac000243bd8717666607fa7e91c38c166665c5cf462afbbab157b5d58abfaeac064203bfc70890102e032010dc064020bac60e5fd63073dff84b4c8c0866bb8b)⟩),(certified 15 0x1ae3f5dfbfdc1f99a644ff92e326ff12abbb8b)⟩),(certified 91 0x638fc5d1d581fb745845b831c31600ffc18e2f5ba2c92db75d66fb85ff55f75d6232112dc57062afeaeb029080ee052100dc5dadc637fe17ea478e146665c5edf33562afb9ab157b4d58abfa6ac000243bd870800202e295315d18abeeeac55ed7562afebab029080ee052100dc2a4040b854808570290086e0520105e47ef929c9bfc998c9dff12a9bb8b)⟩),(certified 113 0xd1fbe8bf7f47ef804b1b4f42dd56c3f437b6cd16012d97e811f605b3e1b5be68b1000816e04a42ee2f47efab71f95b8fc55b75d62b83157f575841040770820806e2e8fa270e50ff51d33217f8a3e8c9bee6ac55ed3562e8fa028fa116fe9ab100890ee201120dc5746589e0c1007ffeabeeeac55ed7562afebab082080ee104100dc608040b8c1804371830082ff0ebff8761ff84b25d2e05785dc5907)⟩),(certified 239 0x24e5fecfbe2dc7ebaee7efff0eee23ff12fdf109431ae9dc09ffed81e5fc09589b177cfc09571980444b7300888ee593dceff8094db5c5804ba955763982fc2fb7d716d1d9381282fb8b0379c2ffa8332af39effd56dd7581f385ff55f75d6631112dcc62223b8ae0d58b65feabfabac8a2203b914440371576cd5af38c3a1007ffeab666ac55f3356621133dcc42265b8ae4c55b73562afb9ab2108816e421101dc5c9f1c57e857e8ab6e31237b4d58abfa6ac402243b880448370800202e2aeefab5e70b7318803fff55b5f562eaa8011aa6631112dcc62223b8abb6eac3245e572e31003fff55b37562eaa88aacf849e8cc42267b98844cb71577dd5a6378fd7fbf43f7ed151c34db77562afbbab3188896e631111dc5d251d4947135470e37b5d58ba9500477f5d5914440772288806e0500205c0a0042b894004371280082e63f7fb051fe68c64eff895d9807)⟩)⟩
set_option maxRecDepth 100000 in
private def k127 : CertifiedGoal eight := ⟨g127,block_compact (ts:=decode 1 0x4022017) (out:=[g128,g129]) (by decide +kernel) ⟨k128.valid,k129.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k130 : CertifiedGoal eight := ⟨g130,(fork 0x24027 ⟨(fork 0x400017 ⟨(certified 317 0x88716fff67df0e9a1c4ffaff29698ecb7f4d0e07c4d0e510b007fe67d22e2193ce17fd4198ab666ac582fd3bbb18f7e86eec1e27edb9ab0800202e295315d18abeeeac2a4040b854808570290086e0520105e3398fdf26cc9dff26cc813ffc4aa66e2c117efc8fdf2473221ffcce6457fe2557371609a1ca9ffe2b0e5fc31ee5fd42193078fd6770795c718d58706fe0ac381f3b83c3cc3315c98ab66eac5746410133dc5ccd1e668e1afa3647b2e27edbbab157ddd588c844b70890102e032010dc064020bc670d7300ffc95cc887ff09534dc594b0e2bffaae3faae3f2cf603ff0783f09574dc594ac38affc761c0ff829978fd21c2f23fe25979c600f04730b007fe02f182f18db70c03af0dffa12823014d9e0ff12873088020ae0a71e3f42526601cf3f7ffa128931090896e0bef27fa12cd6fb2f5bec67787010ec182fbc9fea67788ffc951990004cf705f793fd0975bec75bec606fa077c4c17de4ff4255c6212112dc224040b84480857001008ee002010dcbbd92bffcddec0ff84a6a6e2c55a71fd5a71f9bbb01ffc71917f095d4dc580c48017018900afb9c022402bae7),(certified 96 0x167df110e2dffc44389ffdbb8fd47a67e097f0cb5ab74fa63efe334da401ff94eb7c40dbb60b0097a7d5a2b0f07d0e7631ef42ad9b68b0097a7d5ab74fbfd08f1fceb0a76eda2c800227b887025213716127037ff94872bfea4397f0c6b97f585f5f89df4c90ff7e3abc6b8c2fa37c432634e5fd654e6f2ce37ecba67f148712fe54e6f0f70cc5ecbacbb31ec1ee1fa48c870b4600ffc4c7b0792bb6e6ac5fecba67f069c8f831a703e93e38fd9755f913e8d68d03ffd57ddd5841048370031896e006311dc002441bb7301ff368e887ffec25f89584dc5ae7)⟩),(certified 201 0x57df1038b7ff121cbfec31c96fffa8e4cff9ef884be6678e3f438fd0d6d6d85ec8c725bffeab933fc3cf3f094ccd859dd29c062600fffd57267e097cccf1c7eb619eb7ae3f761d630db9b0b200818ee401030dc327380ffce7be212863bc9b3f5d31cbf812b1355a89f812ede855971f6c2c1b6e31009086e2012105c4381282db8b281cbf8ba30e5fd7d6ebbf75baeffa5937fd6eafeb75df81f488a269965cbfaea7ef6c2fb617d2c9bf160e1a22c01fff6c2ffa56515030c965c4ffafb616ed85f4b26fc965cde4b2e527fc0fa43443108900ee211200dc9d70bfea0cc55db3562b930800202e2aeefab5e70bcbffeab6beac5ee42db90b005354c462421b88c484171576dd5b14a7faad9bab15d190840cb7210818ee2aefbab62929748803fff55b77562afbbab1189086e2312105c2a0442b854088970281082e0502115e3384fdf239937f9a99027ff89556dc5807)⟩)⟩
set_option maxRecDepth 100000 in
private def k126 : CertifiedGoal eight := ⟨g126,block_compact (ts:=decode 1 0x4002037) (out:=[g127,g130]) (by decide +kernel) ⟨k127.valid,k130.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k131 : CertifiedGoal eight := ⟨g131,(fork 0x4020007 ⟨(certified 303 0x8b97f2bef88ec4ff8b63e9b2c8bf082fdf6c162adb68b17b2c8bf0820df6d16200012dc43887ef84a42be2c45cbfa971f94ecbf87638fd7db2b85fbd2acff75b3fadcf877666ff1fa21b6a5cd7febabea9711ffe42dd90b2ff14b88fd4b88ff65953f9450cc55b73562ba30c2f060803fff5d5f69e81b2ca9fc3adf77563040205c60c021b8c180417100810eedc87e563a5fc25615f1641c15f7c3a5397f5960e5fae57d0e9bfeb957f5cb49a401fff4323c9a886d8a737fa833156ccd58ab6e6ac200080b8a54c57462afbbab0a90102e1520215c0a4021b814804178ce13f7c9ab277fc9ab277fc4aa6be2c2cfbe63f7c91ac887ff335937f8955d7c5815ecbf874c72fea10db18e6ff50662b931749477efd13b8b7f0207d8206003ff1db6cdd58ae8c420065b8ab6eeac55f7756032011dc224040b80c804370190082f19e47ef92b5910ffe12a6af8b033d94ffd77eff707eb5ec7e12aeaf8b03bd94ffd31ce6ff55e62bc3169c71891a384fbbe62c220082b8b9c2395d71953ec61e6daf8b157d7c5804804771668bc6575c654fb187fb66e2c55f3716200032dc5ce11caeb8c2a7d8c3edb77162afbb8b009008ee1120205c224042b800804770010086e6d717f9b3d94ffc25355f16077b29ffd5971ff721f973b1f84aeabe2c462001b88c4001750eb1c83807),(certified 153 0x1072fef7df13b2fe2aedb0b156cd858abe6c2c802063b90040c3715998ab6ee2c55f7716401011dc802021b88702505df1605d6e3f5ee42f693dfeda4f7fec32ff699fb49eff0cecb5fe51d13148186738bfd7b90b1b0cbfda67feb9f0cecb5fe36c432088016e411001ddb3707fa8331576cd58bec858d0233b2d7f87de4c200080b8abbbeac55b5f562953218808ee431010dc55db7562ad9bab15d190840cb7210818ee2aefbab156ddd58abeeeac862023b90c404370280102e0500215c4a0021b894004178ce83f7c8d64dfe6964eff895577c5807)⟩)⟩
set_option maxRecDepth 100000 in
private def k125 : CertifiedGoal eight := ⟨g125,block_compact (ts:=decode 1 0x4002017) (out:=[g126,g131]) (by decide +kernel) ⟨k126.valid,k131.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k119 : CertifiedGoal eight := ⟨g119,block_compact (ts:=decode 1 0x4002237) (out:=[g120,g125]) (by decide +kernel) ⟨k120.valid,k125.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k133 : CertifiedGoal eight := ⟨g133,(fork 0x2417 ⟨(fork 0x22407 ⟨(certified 288 0x28ecbf831972feb10d6427fc21acf3f94b9bc57dbd5d658e807fe3b4647fc25685316117037ffd1707f8afbe57df17a03fe6ad443ff90ea5fc4af0a62c002241b80c7ef9b5644ff9aba4eff8955b4c58a6ecbf83ee3f5ab7133fc256b01f99c1e1436f5758747426fff5ad1877ff095334c585dfbebbf7ca318c4dffeb5d197f0966ac9702fb9a62c526ec4ff84f6b82c2007ffe12fefab5c4cff5ae267ffdf403c1ebbeddf485b375960b958c6322ffe129b6acb1b82ce393fe129beacb019080eff1cab18c66fff9b3a301ff84a69a62c55971fd5971f9b0c626fff2e68cbf84b354b813f4d316d9f0382724e3ae52fff5cafe47effec8b7f095374c58a29cbfaefdfee0fd66632fe12aee98b1f5297ffea57e497181ff26cc679ffc25a6a5c016b5d3160310215e1383b83f04ab6a62c5ce37fcb13b59c3ffd6b5c4cff04ed603f0fb7f5659a76301ff8253353161494e5fd3dd00ffe666323fe12b9a98b04e49c54721ffaefdf82c73f04b0752f629c04d6ea62c0a5e807febab197f096b5181c428ff0bbb54c580c448170088906e0111205c002241b807),(certified 352 0xafbf37ec7efacb39bfc87be2129a7b8b5939cdfed9ce6ff5dc39f84a65ae2c02533d7160011405c002282b81282f98b0275c2ffaf199e6d649fcdac5f8ccf0a90cc5fbd0fc8595eab7e87bb6ebac062282b8ae0c3b5c5feabfabac0a2280b8144505709fbe7749bfcd1d277fc4aabe62c03acfbeddfabb2fe012cbaaf5ef41159668b0094cf34580004877025217316127037ff945b13fe2c69cbfaca9cde2a737865b2e54e6f0b1b9ebac585f40be83bb5abac55bd5d6004112dc008223bed465ff6a315fff63afc4b2aa27c0c70b98b2ce2cfbe4f385ff5ed32bc33588bfc03fa33581fda6578768662f6fa3a7eb65c603c9e236dbaebf8e2c03fa33e841e0c55fd5d6052101dc0a4201b98fdf26749dff26749dff12a9b98b045fbf23f7cccb227fcda590244007ffe2557731629ad89ff160f1facee0f1dc1ef7659dc1e12f73d758ab5abac55bd5d6032101dfe3ac6a313feb1a8cebff84b2c8c0866b98b155c7f55c7eb5a8c4ffad6a33affe12aeb98b14adb13fe0a69e3f4970bc8ff8960bc1e05e305e30dae18e51a3afe1299bacb0090806e39368ebf84a6dab2c71a39f84a6fab2c064203bfc7366a3137ff9b35184b4800fffc253573162ad38fead38fcb95189ff2e54675ffcec8723fe257573160310205c062042bc2780e59c039e7)⟩),(certified 219 0x1efbe5f125627fd66b8fcd5fbf628e7e42534f71604a0b662c01c70bfea0cd07ef919a4eff84aab662c038afbf37c44ac8bff81b0fd374e3146c703ac66425b0fd2587e917d23332e25da768b025213316117037ff8a4ac4ff831972feb297378a5cdf2ae3f52566eff29737877dcf5d6d9a01ff9b4a8c5fff09584cc5ae7057df075c2ffa83309fbe4d349c3ffc25533316167df31fbe48cd2317ffcccd2507ffc4aae662c0acac4ff83ee3f599c1e3383ea2b2b01f99c1e17373d7586b3426fff2566918bffe12a6998b0bbf7d77ef9664626fffee0fc255d33160765603ff052ef1fa760791ff12c0783d9eddf6efa1d5c32ec8c66fff9bb2301ff84a6a662c55971fd5971f9ba4626fff8e4427fc257533160312005c062402bee7008900aeb9c0380048057)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k134 : CertifiedGoal eight := ⟨g134,(certified 187 0xfbf7e5efd331f8ab9ee2c094176c58165acdfea0ce37ef91a93bfe12aaed8b00e7bef97e8ccbf8bc7b8f691cf855b9da2d950bf094856c5841c0dffe5baafcb5ab027ffaf1ead5829ff2d5829ff2d5897f5ab053ff8f491dcf5d65c45fcaca89ffca55f895856c59670f7df2c46b3bfea0cd07ef93549c3ffc25535b16057df09fbe48d48c5fff33526cfff12abad8b1b4abf2c66b3bfeb19acbdfe19acbdfe19ac0f8cd65eff0f5b9ebacc7ef9d8c97f095356c58a5ccbfa2fdf91fbff4a6dfc255d5b16295ccbf9621d677fd5799a1c607fcd9919e7ff094d56c58ab332fff8ebfae22fe5c9197f3b3323fe25755b160310205c062042bc2780e59c039e7)⟩
set_option maxRecDepth 100000 in
private def k132 : CertifiedGoal eight := ⟨g132,block_compact (ts:=decode 1 0x2407) (out:=[g133,g134]) (by decide +kernel) ⟨k133.valid,k134.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k118 : CertifiedGoal eight := ⟨g118,block_compact (ts:=decode 1 0x4000237) (out:=[g119,g132]) (by decide +kernel) ⟨k119.valid,k132.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k138 : CertifiedGoal eight := ⟨g138,(fork 0x400017 ⟨(certified 383 0x4fdf25b221ffcdd937f8955b5658125cbf8bce3f51a62ac3379c7ebb763378092e07cae0f095beebac5892e07ca3f42af0618d9c0ffaafeaeb1190896e232111dc424023b884804370ecc03ff5accaff84a99ab2c22fdf45fbe51ec07fff4abf095735658119703fe0a61e3f425ac7133fd63899fe16fab7d162cd765829878fd094dd765804840770109645e6143fe2f3003fff7e8b7d5be8dfc8c05bcce7e4a6e6b2c200241b8084bb4b8cdf69719bc0b7d5be8ad66eb2c0425377596012101dc05cd53fc94db565829a78fd094df56588c844b7119088ee212011dc424021b957b257ff9abd81ff094d35658119703fff8ebf36d80ffc38ccaff84b368c047d3565b67c0e09c938125cbfed42fcc7ef9276443ff84a9bab2c0d2e53ff45fbf23f7fea17e12aeeacb1d3097ffa617ffb6aff269729ff84a6bab2c462000ba87048fdf04ab6ab2c7e2dff4c4b73bfeabebb2c5d12dcd9fe257e896e07c4edf35962edae3c5fa18bf44b703e276f6acb0e81e07fd57f565884844b7109008ee212010dcd29c0ff8253355961492e5fd32e03ff325c2ff84ae6ab2c1392714dc87fe8bf7c0960f47429c012dbaacb02b701fffb74bfe12b6aacb1188806e211101dc422201bcc7),(certified 53 0x7bef841cbf8b1872feb1072f3fe1a10729f9439bc579a62ac317d6eb010729f818f830ea381ff588394fea382fc32dfd5d6202313dc404225b880844772e603ff90a97fc25685596a5c2ffbdf7d438fd438fdefbe6e17f9aba6bffca25f895e1565cc7)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k139 : CertifiedGoal eight := ⟨g139,(fork 0x4020007 ⟨(fork 0x400017 ⟨(fork 0x4020017 ⟨(certified 317 0xb71fd9f7cc7ef998644fff60a3fc4aaeeb2c0c71f93ee3f599c1e3383c0c71799c1e142018a38c51a6032101dfe38b18e2f2ca7185514c5fdf4fbe9594e5c36da62ac30880906e1101205c0fdc7eb3383c031c5e670783f8662adbaeb157dd7580c84077f8e2c638bdb29c6157830c6ee07fd57f57588c844b7119088ee212011dc424021bac6997f58d33dff84b0c8c04735d6581ae2ff5dfbe58e07fd6b4cf7fe12aebacb039c5fe0212eefb77d06e798084a66bb2c0425375d96012101dc024201b8084bbbeddf41b9460212e928f59c72928f494711f918084a6e6b2c200241b840048170109777dbbe83770c042533759602129bbacb009080ee012100dc042536d59602129beacb1190896e232111dc424023b884804372d7083ffe6d717f84a6aeb2c0e717fd5971f9b2e07fcb94cf7fe12babacb1188006e2310005d43ac7),(certified 79 0x538fc9d70bfea00c5cdf4af41a9c628d3019080eff1c5cdf4538bd5d0b2298b69fa9beb4fd332e3107698b9bedee1d5d0a761848048370900902e07ae17fd4198b9bea288e106dbaeb157dd7580c84077f8e2e6fa29c5e3dfa197830c6ae53ff55fd5d6252112dc4a4223b894804771290086e13f7c90e4dfe48726ff12a9bacb)⟩),(certified 224 0x2bef88b97f1172fe19b3931fff265a713fe12eb56db9f117d0614cdb3397f73df218c84a24c004205b81306425fcaaea03f76dcf88be84ab061a838f5fc84a8cc200243b81a64f0bece9c2f93279afff656978704c9e6bf12b8cc84bad5fb68a9007fe40b1c8be85be261b89e7e4255c6002102dc37981e8ff9094db5c5858f38454c01fff94fbfbc9e7e42537d716202113dc404225b880804771010086e04a42eb2c45cbf94b8fd4b8fc5ab97f594b9bc52e6f11c37e52e23f297378728062ccfa067d07e718a34c208203b841040371607d029711f80fa1cc5316569c634fd2b4e30eb698b03e8bdc380fa186c30800906e1001205cdab97f50662adbaeb157dd75841040770820806e2e9e852e23f53d0cfc19b572feabfabac008225b80104477002008ee004010df698ff6990fff6d97e2595a5c05385d65907)⟩),(certified 279 0xf7df1072fe25c7eb257127ff90f7c883212883592ae24fff04999094998bab8fdcf7cf2f8e333c6064fd07930c8632008816e425126d1d93ac8d7367ff9cf7c425186b24d7367ff84bf7f4f6cfc84bdbeb4fd004560e8cd715ffddc89f897efea0d9f90951980044817000890aebb6b9bfc25fbe2128632e35cbf8a7df10958981c6b9bbffca7df109571b4764eb23ae6ff4c9ae03ff12fdfd61f17fc84a6dae2db35c7e25fbe2129beb8b3008896e601111dc800025bf2702505f59604e385ff50062fad13f8dc9eae86938d37ae47fea34c862203b90c44037166e4f5bd07a298bdbe81b93dfb0b0d7698b3727ade83db0c042241b808448174ec717fa83316b7d1efd07b6dd75865dcbfacbb8cbb8c116fbaeb218880ee431100dc336396ffd66e4f3638efd5e86fe0d3b1c5feabfabacca2225b99444477228008ee450010dd07efe50a3fcd9937f89557d65807)⟩)⟩
set_option maxRecDepth 100000 in
private def k137 : CertifiedGoal eight := ⟨g137,block_compact (ts:=decode 1 0x4022017) (out:=[g138,g139]) (by decide +kernel) ⟨k138.valid,k139.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k140 : CertifiedGoal eight := ⟨g140,(certified 368 0x24c5bffbefdf1332fe69470a49803fff15a389ff6afdf35798c9cf65c006520c84a20cd2638524c01fff8acc713fec3efdd849f9094619d9bb2a7ff987df109431880084771001086e04a0b6b2c05b70bfea00c5e74d7a1cc5e4e86b14c9b70bfea0cc4a0421b894084178dfbe46326ff34326cfff12aadacb00e1198b7ff7bef88cc4ff856ae27fc9aecc4ff84a20c2b35c4ffa1ef9e1b1d3ee34fb85fc366f930fb1d7fe1b1c023261909637d047a07a61887be4c19e4fdc9fa15e0f19e1c0af0785ec66108113dc84b218c47a07631880804771010086e04a426b2c20e06fff5332bfe5332fe2c61cbfaca1cde2873786c238fd4cc4bf9439bc3d403176f5b0b7c8471fa99897f5bd17a29931872feb2873784238fd4cc4bf9439bc304331020896e204111ddb180ff9b4d10ffe12b09acb5ce1efbe2e385ff50062c6fa0ac636607c0bf4458a64e385ff5066252011dc4a4021ba0fdf268c9dff268c9b3ffc4aa66b2c0afbe13f7c918c887ff33190c7ff8955cd65815ccbf8bce3f595c1e2b83c8e8ae607cae0f0bb00c599f48e8ae607df50b1122993ce3f595c1e11d15cc0f95c1e13219884804771090086e1ac601ff92b1910ffe12a69acb08bf7d17ef966b01ffc8fdf09574d6581dcc0ff8378a7fa12c3ab7d5be8493cc1ccd3fd09653f40eadf56fa1aca30530f1fa6741e6bff12c3ab7d5be84970c424023b884804372ed64afff376b03fe129a9acb1f8ebffc75f9bab01ffc7245fc257535960312005c062402bee7008900aeb9c0380048057)⟩
set_option maxRecDepth 100000 in
private def k136 : CertifiedGoal eight := ⟨g136,block_compact (ts:=decode 1 0x4002037) (out:=[g137,g140]) (by decide +kernel) ⟨k137.valid,k140.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k141 : CertifiedGoal eight := ⟨g141,(certified 271 0xa98fc532fe2565fc55ddf162d358efc47d00e835ddb7162b332000096fc9c0941776583e611fea00c587b196983c0b93c19596bfc5a8a61d4e2ff5066450011dc8a0021b9707e4749bfcd5224fff12aaeecb00e7dfbe2d97f11589ff6c871faaeef8b1699664ff33d03bd077bb6e2d149e7eaccc404023b880804375cbafc25215d962d97f2ec7ea565fd35d9affd635766dfcbb36fe2e97623f5d9b7fb7454fe46c031796eb63adf0bb11f83ab337f8bf14c3a3d8dbffd63769919fe05d88ff69919ff6e8a9fc78866004011dc008021b9721f959a5fee517e25615d9641c3efdf4c439bfd4018b2d32e67a261c438bd8c88f166298768703fea0cc4a4023b894804378dfbe4da4eff9369127ff8954d76583df7d07ef923a443ff99d20dffc4aaebb2c0ad65fd314e6ff50062fb5d6ae814e2f5cfd10e29876a712ffea0cc424023b8848043709fbe4ae910ffe12a6aecb033594ffecfbe63f7fa517e12aeaecb03b594ffd318e6ff54c62d34e316fd0a1fa31c5e255b30ed8e07fd579884804771090086ffb4aff366b29ff84a6abb2c0ed653ffeb65fd721ffb22fc25755d96231000dc462000ba8758e41c039c7)⟩
set_option maxRecDepth 100000 in
private def k135 : CertifiedGoal eight := ⟨g135,block_compact (ts:=decode 1 0x4002017) (out:=[g136,g141]) (by decide +kernel) ⟨k136.valid,k141.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k117 : CertifiedGoal eight := ⟨g117,block_compact (ts:=decode 1 0x4000217) (out:=[g118,g135]) (by decide +kernel) ⟨k118.valid,k135.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k145 : CertifiedGoal eight := ⟨g145,(fork 0x40017 ⟨(certified 367 0x16cc8ff8a6491fff76467fe5fbb20ff41fbe097b21f643a6151ff07782da2d49c1ff49c1feddf0cb8dfe63f7c12a4268b289c57fe27dfa272fff4abf04ab09a2d493867ffa49c57feb7df4cb8dfe6ce607fc1298268b2dbb2bfeb7df0d4e77fc2f303feb7df4e983fc4bab4b813f04d160030205c006042b9673696ff85b9affca9cdfe63f7c92e4bf84aa99a2ceb5bfe27dfa1ecbfc8fdf04ba6158e6047f05da69a2cfc567ff9dce3ffd2f65fd7398fc12ed8564e4608f353459f285ffcee71fffe597e3a3997f04bab4be48ac125aa68b0188102f09cb38073cea4395ff1332327ffe9990cffe10e460fffd3322bff09fbe097321ccc8ccc8c0e107f09790ba2d49cf7ff41c8a31003fffa0e433ff862e5fc321cbf812c1c8c1c8c3c7e835d85d16a41cc3ffad327b7ffd6990cffe125ca5ffe1a1ca5ffe04b2c4b7e4c8d32301c582e8b1018806f31ceb947ff5cafc04ab42a2df92b3fffc947fa65c6ff012990a8b2910e54fff0d4e77fc04ae42a2cb39e729b95fffea4bff44e5fc5afdf12cdd2f429c0135b0a8b157b2bfe1939bfc04ba3a30dd1845d82a2c406223b880444b73ad6ff8639affcb439dff91fbe09766462e047f057a66a2cfc567ff86b8464400fffc31872feba5c7e096b325c9c8c12e69a8b3e50bfffcadff83113f08cb80ffc12cae8f245608ed4d4580c008171ce7e217fffc5bfe07d9bfe63592fe0974c2b2c87c14e0cb335459f74b2fff06dc01ffea5b97f196e3f04ba615d312c2e4b837b4d51639ce942ffeb1c7eabd9affc0969bf6d8576c4bf1fa10acd545884444b71008896e01c402223b880044b7),(certified 250 0x9b13fe012c6d83bfc6d8c4d8a5ff1b6316e0179597cbe5f2fa6b01ff12b4028b52e17fc4d89ffa6cbf97cbe5f2fa721f895e0145880044b708ec91fff6ec1fe2f66ffb1fbe13f7f6c57e128ad28b093b247ffed323fdbbedcc6ff31fbe0944c945a87b0cfff43d86bffc2bd86dfffa1ecbffd2afd6bf7c4a2e4a2d48f619ffe91ec33ff81f631ffc5e637f9b3981ff04a4a4a2cab6c73ff867b1e7ff867b3bfe17981ff0bcc9cfff973319ff8965a5c08f2928b0180102f51c73a47093b193fff49d8affdbbf49d97f31fbe0944d945a87b0cfff43d86bffc31cb7ff43d97f2d7ef8945d945963b0cffea45cc3ffa91713fea45c4ff81292b28b1180806e210101dca5397feb647fa94e5ffad97e04a2d8a2df8cb3fffc659ff81f631ffc325c02fff02524c5162925c5bff86a7017ff86a7017ff812b2628b1ce91ca6e57fd4dcaffff525ffa1ecbfad7ef84b0c74bd0a700554b8a2c51872bfe27df0c7b37f812c3a314c4b08fa514588c044771080896e210111dc400225b807)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k146 : CertifiedGoal eight := ⟨g146,(fork 0x4002017 ⟨(fork 0x40017 ⟨(certified 175 0x1172ff40e57ff25d2ffa971bfc27ef82541371651707fe4ba5ff0a737f84fdf23992fe12aa9b8b00ea2e7bff16c8c9fffad90c7ffd6c867ffad915ff84fdf04b6c8db230aa011ff07d82ee2da3f7e89737fd12e6bff0d38dff31965fc12d48c07642b8b51b86bffff297f46e2bffa372fe04ab0ae2c24dc27ff4973217ffd26e2bff5ecb2fe04a60ae2c6b72fe5b71facccc4ffdb4395ff0e72dff812b82b8b101880ee203100de6394dc2ffd12e6bff2b737fc8fdf26ec89ff095535c5951c1ff51c87ff430e5fd632a48bff825db8ac523043a6ae2caae0ffaae43ffa5872fe04bc71586e46097355c593a6618fffe1fbeb5b97f025d5d1ed0ac04b6aae2c462203b8844407798e01c402201bde7),(certified 257 0x10389ff10389ff2cc60e4c7ffc68bc7e25e43ac643ad40e5c03e924c1627071f8258df436d9611d9268b012900b8b10389ff5072ff43313fe998e512400fffc579cb8fff970397f084babeee225f141cefb650bfa838dbfc1d685d75cdf9be6d607fc2588d13e063805c5de7081c14600fffe81c8ffb65838498c01fffa1eff7071fd28f17fa1282facb2cdce5fc4bf7f593c3fe9678bfd09416cc5865079f94c5e0ff1282f98b088020ae097efe6a7a86200fffc61e2ff48c8bca1ed2007ffe25ec32eadb2e00b2857c58d9ce27fca7df6c90e1c4c92d001fffef14ff48e8bca1e92007ffe25d59d97356d89f0073426e2c6ce713fe53efe9079fef14ff48c93ca1e92007ffe252177161502215c2a0444b80c084370181082f37e6f84fdf094525c584438c9fffa21cdff44391ff0d0e77fcc7ef9a1c97f094565c58490e327ffe921cdff490e2bff6f637fad6597f04b52301d262e2d430e19ffe861cbfd0c38affe861cbf8128b8b8b0918709ffd230e6ffa461c57febd965fc094945c5aacb9effeac1c73ff87071fd58391ff0e72dff812cba3021ca2e2c460203b88c04037108080ee210100def3807)⟩),(fork 0x40017 ⟨(certified 139 0x28385ffa6c8ffd3647fcbadc7ea10f657153ffe2cae77fc55e3f1735c1ae8801fff9097b8eb0da4faecbfda67826e23201890ee0e25cd7feb12e23feb85b6e165fe09711f89711f87b86615dae27fcaaf07f884a50c80a201b8ab6e6ac3377a21afff9c59d0ff1299b9ab1008902e2ba35855cb5743d4007ffe04e0f37f9094dcdd590044477157ddd5809c1e074400fffc84a6eeeac80a201b800c08171028086e2050105c004043ba0fdfca65f84a82be2c53647fdefbe83f7cd2c89ff095557c5807),(certified 296 0x1efbe26c4ffd365fc4e0e3f084a2d9a2c01f38fc84b9a06e05f845499a2c800225b8abd982db2b9dff2cae5fed3a7f84a6d982d538abd9a2c59ae3f084a6d9a2d538876532fc25005f16a0e33ffa6cdff4d97f6d439affd57982357074465001fffa1ef884a70c860201b8af0d5755c85ffe25fbfac9e1fe425046420111dc55df316037ce6ff2128731000902e1100415c55b5f1614fbe2f4d714d2600fffc84ba51cdfef400a69988804817157d7c580b875c344600fffc84a24c860201b89400477156cdc58084b24a384ffde802fb062201205c55f3716b2eb85656400fffc084a8cc840223b88000cb7156ddc58084b194737fbd002be262201205c55f77160212ae32180806e250011dc0a0040b81400857118008ee230010dd07ef91ac97f094517c5807)⟩)⟩)⟩
set_option maxRecDepth 100000 in
private def k144 : CertifiedGoal eight := ⟨g144,block_compact (ts:=decode 1 0x4002237) (out:=[g145,g146]) (by decide +kernel) ⟨k145.valid,k146.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k147 : CertifiedGoal eight := ⟨g147,(fork 0x2407 ⟨(certified 335 0x36c7e215917ff2fa646b2feb47b94ab077293458094804c5a9b2fe5f1596e28e9003fff14ed85b4c01fffeafdfae6cbf93b3723fe258db194561123007fe36c615213d7597cbe0f407fc2560131761c36c67fe0f631ffd491ec1d29803fff6afdfced8fe9278bfd1d8e3f1282facb2f97d07ef84a29262d47619ffe8ec57ff47647fc37677fc27ef9bb25fc25159316a4ec33ff93d8c7ffa4ec57fedcc6ff31fbe0944c4c5a87b0cffe51ec60fffd0f62bffa1ecbffd1afc128b898b523d867ff5befd23d8affc5e637f9a1c607fc1292898b55b639ffd6fbf56d91ff0cf677fc6e303ff038e1fe12d54b811e51316030120dc060240b804048370080902f61c03a9d85ff2fd3b0bfea1c6ff41fbe09504cc58a7617fc25cdfe83f7c8d64bf84aaa662c03a8633affe2b48522003fff2fd4c867ffa9915ffa0fdf04b4c8d3232d0199a801ff84fc17316a21cd7feddfa21cd7fe1971bfcc7ef825485316a270d7ff84a70dbfff44e2bffa272fff46bf04ab0a62d493867ff169c63ffd24e2bff4cb8dfe687181ff04a60a62c35381bffff257e1a9c79fff6dd95ff0d4e77fc6e303fe9e8c1fe12ed52e04fc14c5800c48370018902e001120dc510e6bff2a737f98fdf26cc89ff095534c58a6e43ffa1ecbfc8fdf04ba615ee811fc1669a98b151c87ff4bd97f82c73f04bb6159391823cd53163e56fffcb2fc76632fe0976a97c915824b55316031120dc022241b8004483700e0011205ec3867),(certified 131 0x1f7efd265fe5ef85db1f82512cd16dad63f55acd166d1c7e094cb345800050176efdf094016c5ab633ff2ec63ffd265fd352b027ffad4ac2cffa95971ff52b0b3fea56167fca5625fc99de6138e11da4c01fffb57efe76c7f493c5fe84bb73582ec27e1396d35003ff0272e385c30180a0af1bf7c8c64bf84a28b62c03ab617fe5efd2647fd31ab027ffac6ac2cff8d5859ff0d5897f1ab0b3fe1ef73d7581e383fdabf7f3b63fa49e2ff42534f5d60051415e37efeefdf095056c58a4c8ffbefdf8dfbe68644ff84aaab62c03867)⟩)⟩
set_option maxRecDepth 100000 in
private def k143 : CertifiedGoal eight := ⟨g143,block_compact (ts:=decode 1 0x4000237) (out:=[g144,g147]) (by decide +kernel) ⟨k144.valid,k147.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k148 : CertifiedGoal eight := ⟨g148,(fork 0x4002017 ⟨(fork 0x40017 ⟨(certified 175 0x2932bfe2d97fa6617fd7637fc6fdf04a826b2c5330bfe10e6ff8dfbe46325fc2555359601d5b3dff8a92148800fffc4b2327ffe96433ffd2c8affe37ef825964659185858ff03ac17596a3b37f88b97fa3b35ff861c6ff09fbe09521565a85cbfd0b8affd49caffd0b97f025585596a45cdfe34b97fa45c57fe1a716ffc094c15658d2e5ffa157fdb0bf59ccaff86396ffc0976d1808f82acb101880ee203100de638a3b35ff94b9bfc27ef935644ff84aa9ab2c52721ffd0e65fcc7ef825ca8ac5c20fe05ba6ab2c53721ffd2e65fc0974a2b0b91812e6aacb1d0b7fd6972fe04bb68eec8c0456aab2c462203b8844407798e01c402201bde7),(certified 235 0x4989ff108c8bff89313fed90e3f5495f168a4f3f54937168a4f3f5861c73e81ec97716200210dc400420b80948056589313fea2313fea997f0ad1c2a49803fff59472ffabf7f3932fe4d078fc4b1a6344fd2a636ff1a6309d0bbbac2b31c2a49803fff371cbfe1f7eec3cfcd66f9f8969d0a98dbfc9d0ca16d7583b8e74fffc3ef884b54c6dfe34c60b617d7580010417000208af2f7e5ef9385fe12b00acbbcea4c73ff8930effed8a72fed5fbfdd31fda74ff4258999c9ff0999c9ff0999c9ff133393fe13329f9330bbb2db25397f61f7c1e98fef4a7fa12cd3339fb3a26653f0fe16d65a8c8e60e94c01fffb0fbe0f4c7f49bc5fe84bb4cce7f6999cfc26653f14617d65894084371281082f2f7e5efc6fdf09452565a8cc31ffe23309ffd1991ff0d99dff41fbe6cc97f09456565a9330c7ff893309ffd2662bff6d637f84fdf04a262b2d4399bfe8730d7ffd0e62bffa1ccbf8128b8acb52399bfc48e613ffa47315ff869c5bff025251596abd9efff9957f5698e7ffab4c8ff86396ffc096b4601fca2b2c460203b88c04037108080ee210100def3807)⟩),(certified 283 0xa98fe8b2fe22c4ff9b3737f8e9b97f4e38fcdee1bff1289af8b1b6e5fc74b72ff5d31f84a266e2c6db97f6e98feba63f0944ddc5f272000086e2adaf8b0746e13ff6e38fc8fb8fc4a4cd538ab66e2c1d16e13ffdd6e3f094c1aa7156ddc58badc7fbadc7e12b1354fc9c800021baa117e12802ecb5160dffea60ffa2cbfb6b335ffad664eff5993bfcb3277facc9dfeb3277f96623f26f3181cdc01ffed5fbe5c8f657fc84a3cc860201b8a6cc2badc4ffb0fbe6ebd95ff2128a30100902e5d1cc0ffaaf30996e06b59a800fffd87df10965d00b705f9b509bf10ae190c04037228008ee450010dcb83f23a4bf84a28bb2c03a8b23ff530bff4591ff6c766bff50060737007ffb57ef90ebd95ff14795bffd23ee3f129232028806e28530396e00fff61f7cde732bfe2af2b7ffa129930008902e5dbb1b7ffa83300edceffb0fbe2129432028806e403011dc806021b9707f508bf095057658a2c8ffd4c7e5c1f9aa44ff84aaabb2c03867)⟩)⟩
set_option maxRecDepth 100000 in
private def k142 : CertifiedGoal eight := ⟨g142,block_compact (ts:=decode 1 0x4000217) (out:=[g143,g148]) (by decide +kernel) ⟨k143.valid,k148.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k149 : CertifiedGoal eight := ⟨g149,(certified 303 0x2832ff4b1fa863bfe071f81c7e1c1f84a802b2d41837ff52c1fe559bfc383f2464bf84a8a2b2c03a89267ffda467ff6919ff8b231fff60fc9a4bf84ba43d21debf416682acb0cea98fc2e3f52c77fc2e3f0b8fcb83f095004c58a983fcb337f9707e4ac97f095144c580751908bffea3233ff26463ff8707e48c97f096321c643d0bbf867a0a62c33aa90cffe119183ffe5a436fff81c7e071f8707e48c97f12d48d48d48d48ca163fc49c017161b63f0d31dff2f97cbe5f41fbe25480516a36287ffe8d89ff00956014589a6283ffe01298028b56e17fed6cbfdad97f00961d1810f00516200313dc400625b880044b706d8cffc1ec63ff83d9bfd07ef85c897ffc755f89514945947619ffc5ec63ff8bd9bfc27ef82544c51629395ff6ef87766ff025f8fd01c8c22c945162d6cf8fffb77d5b8fc0961d1d991810d8a28b1180896e210112dc400225b807530a45fffa6159ffcbdf03918fff1bf7e5ef9ab25fc4b590eb21e6151ff0e741345aa64f6fffd4c867ff0b918ffe5f2fa0fdf097321d3234c8f6107f10b48545ab64f6fffa8b95ff0f6463ff8097b21db236c8db230eb30545854e3f012c622fab23590eb21c41b41516203112dc402225b880044b70ce200111dc400023b88000437)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k150 : CertifiedGoal eight := ⟨g150,(certified 15 0xb07e691f92a8028b)⟩
set_option maxRecDepth 100000 in
private def k68 : CertifiedGoal eight := ⟨g68,block_compact (ts:=decode 1 0x1) (out:=[g69,g70,g71,g72,g73,g74,g117,g142,g149,g150]) (by decide +kernel) ⟨k69.valid,k70.valid,k71.valid,k72.valid,k73.valid,k74.valid,k117.valid,k142.valid,k149.valid,k150.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k0 : CertifiedGoal eight := ⟨g0,block_compact (ts:=decode 1 0x1) (out:=[g1,g68]) (by decide +kernel) ⟨k1.valid,k68.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem excludes : Excluded eight (rootGoal eight) := k0.valid
end CompactBranch8
end

section
open CoverAffine CoverCheck CoverFlow CoverInputs CoverCompact CoverCodec
namespace CompactBranch9
private def cf0 : F := ⟨4,0,0,0,-1,-1⟩
private def cf1 : F := ⟨-1,0,0,0,1,1⟩
private def cf2 : F := ⟨-1,-1,0,0,1,1⟩
private def cf3 : F := ⟨-1,0,1,0,0,0⟩
private def cf4 : F := ⟨-2,-1,0,0,1,1⟩
private def cf5 : F := ⟨-1,-1,-1,0,1,1⟩
private def cf6 : F := ⟨-1,0,0,1,0,0⟩
private def cf7 : F := ⟨0,0,0,-1,0,0⟩
private def cf8 : F := ⟨0,1,1,0,-1,-1⟩
private def cf9 : F := ⟨0,0,-1,0,1,1⟩
private def cf10 : F := ⟨-1,0,1,0,-1,-1⟩
private def cf11 : F := ⟨1,1,0,0,-1,-1⟩
private def cf12 : F := ⟨1,1,-1,0,0,0⟩
private def cf13 : F := ⟨-2,-1,1,0,0,0⟩
private def cf14 : F := ⟨0,0,-1,0,0,0⟩
private def cf15 : F := ⟨0,1,0,0,-1,-1⟩
private def cf16 : F := ⟨0,0,0,0,-1,-1⟩
private def cf17 : F := ⟨-5,0,0,0,1,1⟩
private def cf18 : F := ⟨4,1,1,1,1,0⟩
private def cf19 : F := ⟨1,-1,-1,-1,-2,-1⟩
private def cf20 : F := ⟨3,1,1,1,1,0⟩
private def cf21 : F := ⟨2,0,-1,-1,-2,-1⟩
private def cf22 : F := ⟨2,0,1,1,1,0⟩
private def cf23 : F := ⟨2,0,0,-1,-2,-1⟩
private def cf24 : F := ⟨2,0,0,1,1,0⟩
private def cf25 : F := ⟨2,0,0,0,-2,-1⟩
private def cf26 : F := ⟨2,0,0,0,1,0⟩
private def cf27 : F := ⟨2,0,0,0,-1,-1⟩
private def cf28 : F := ⟨2,0,0,0,0,0⟩
private def cf29 : F := ⟨2,0,0,0,0,-1⟩
private def cf30 : F := ⟨2,0,0,0,-1,0⟩
private def cf31 : F := ⟨2,0,0,1,0,-1⟩
private def cf32 : F := ⟨2,0,0,-1,-1,0⟩
private def cf33 : F := ⟨2,0,1,1,0,-1⟩
private def cf34 : F := ⟨2,0,-1,-1,-1,0⟩
private def cf35 : F := ⟨3,1,1,1,0,-1⟩
private def cf36 : F := ⟨1,-1,-1,-1,-1,0⟩
private def g0 := rootGoal nine
private def g1 : Goal := ⟨[cf0],.piece .first nine.row⟩
private def g2 : Goal := ⟨[cf1,cf0],.piece .first nine.row⟩
private def g3 : Goal := ⟨[cf2,cf1,cf0],.piece .first nine.row⟩
private def g4 : Goal := ⟨[cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g5 : Goal := ⟨[cf4,cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g6 : Goal := ⟨[cf5,cf4,cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g7 : Goal := ⟨[cf6,cf5,cf4,cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g8 : Goal := ⟨[cf7,cf5,cf4,cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g9 : Goal := ⟨[cf8,cf4,cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g10 : Goal := ⟨[cf9,cf8,cf4,cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g11 : Goal := ⟨[cf10,cf8,cf4,cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g12 : Goal := ⟨[cf6,cf10,cf8,cf4,cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g13 : Goal := ⟨[cf7,cf10,cf8,cf4,cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g14 : Goal := ⟨[cf11,cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g15 : Goal := ⟨[cf12,cf11,cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g16 : Goal := ⟨[cf13,cf11,cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g17 : Goal := ⟨[cf14,cf2,cf1,cf0],.piece .first nine.row⟩
private def g18 : Goal := ⟨[cf6,cf14,cf2,cf1,cf0],.piece .first nine.row⟩
private def g19 : Goal := ⟨[cf4,cf6,cf14,cf2,cf1,cf0],.piece .first nine.row⟩
private def g20 : Goal := ⟨[cf11,cf6,cf14,cf2,cf1,cf0],.piece .first nine.row⟩
private def g21 : Goal := ⟨[cf7,cf14,cf2,cf1,cf0],.piece .first nine.row⟩
private def g22 : Goal := ⟨[cf15,cf1,cf0],.piece .first nine.row⟩
private def g23 : Goal := ⟨[cf3,cf15,cf1,cf0],.piece .first nine.row⟩
private def g24 : Goal := ⟨[cf9,cf3,cf15,cf1,cf0],.piece .first nine.row⟩
private def g25 : Goal := ⟨[cf6,cf9,cf3,cf15,cf1,cf0],.piece .first nine.row⟩
private def g26 : Goal := ⟨[cf7,cf9,cf3,cf15,cf1,cf0],.piece .first nine.row⟩
private def g27 : Goal := ⟨[cf10,cf3,cf15,cf1,cf0],.piece .first nine.row⟩
private def g28 : Goal := ⟨[cf6,cf10,cf3,cf15,cf1,cf0],.piece .first nine.row⟩
private def g29 : Goal := ⟨[cf7,cf10,cf3,cf15,cf1,cf0],.piece .first nine.row⟩
private def g30 : Goal := ⟨[cf14,cf15,cf1,cf0],.piece .first nine.row⟩
private def g31 : Goal := ⟨[cf16,cf0],.piece .first nine.row⟩
private def g32 : Goal := ⟨[cf17],.wide true nine.row⟩
private def g33 : Goal := ⟨[cf19,cf18,cf17],.piece .first nine.row⟩
private def g34 : Goal := ⟨[cf21,cf20,cf17],.piece .first nine.row⟩
private def g35 : Goal := ⟨[cf23,cf22,cf17],.piece .first nine.row⟩
private def g36 : Goal := ⟨[cf25,cf24,cf17],.piece .first nine.row⟩
private def g37 : Goal := ⟨[cf27,cf26,cf17],.piece .first nine.row⟩
private def g38 : Goal := ⟨[cf29,cf28,cf17],.piece .first nine.row⟩
private def g39 : Goal := ⟨[cf2,cf29,cf28,cf17],.piece .first nine.row⟩
private def g40 : Goal := ⟨[cf3,cf2,cf29,cf28,cf17],.piece .first nine.row⟩
private def g41 : Goal := ⟨[cf4,cf3,cf2,cf29,cf28,cf17],.piece .first nine.row⟩
private def g42 : Goal := ⟨[cf5,cf4,cf3,cf2,cf29,cf28,cf17],.piece .first nine.row⟩
private def g43 : Goal := ⟨[cf8,cf4,cf3,cf2,cf29,cf28,cf17],.piece .first nine.row⟩
private def g44 : Goal := ⟨[cf9,cf8,cf4,cf3,cf2,cf29,cf28,cf17],.piece .first nine.row⟩
private def g45 : Goal := ⟨[cf10,cf8,cf4,cf3,cf2,cf29,cf28,cf17],.piece .first nine.row⟩
private def g46 : Goal := ⟨[cf11,cf3,cf2,cf29,cf28,cf17],.piece .first nine.row⟩
private def g47 : Goal := ⟨[cf14,cf2,cf29,cf28,cf17],.piece .first nine.row⟩
private def g48 : Goal := ⟨[cf15,cf29,cf28,cf17],.piece .first nine.row⟩
private def g49 : Goal := ⟨[cf3,cf15,cf29,cf28,cf17],.piece .first nine.row⟩
private def g50 : Goal := ⟨[cf9,cf3,cf15,cf29,cf28,cf17],.piece .first nine.row⟩
private def g51 : Goal := ⟨[cf10,cf3,cf15,cf29,cf28,cf17],.piece .first nine.row⟩
private def g52 : Goal := ⟨[cf14,cf15,cf29,cf28,cf17],.piece .first nine.row⟩
private def g53 : Goal := ⟨[cf31,cf30,cf17],.piece .first nine.row⟩
private def g54 : Goal := ⟨[cf2,cf31,cf30,cf17],.piece .first nine.row⟩
private def g55 : Goal := ⟨[cf3,cf2,cf31,cf30,cf17],.piece .first nine.row⟩
private def g56 : Goal := ⟨[cf4,cf3,cf2,cf31,cf30,cf17],.piece .first nine.row⟩
private def g57 : Goal := ⟨[cf5,cf4,cf3,cf2,cf31,cf30,cf17],.piece .first nine.row⟩
private def g58 : Goal := ⟨[cf8,cf4,cf3,cf2,cf31,cf30,cf17],.piece .first nine.row⟩
private def g59 : Goal := ⟨[cf11,cf3,cf2,cf31,cf30,cf17],.piece .first nine.row⟩
private def g60 : Goal := ⟨[cf14,cf2,cf31,cf30,cf17],.piece .first nine.row⟩
private def g61 : Goal := ⟨[cf15,cf31,cf30,cf17],.piece .first nine.row⟩
private def g62 : Goal := ⟨[cf33,cf32,cf17],.piece .first nine.row⟩
private def g63 : Goal := ⟨[cf2,cf33,cf32,cf17],.piece .first nine.row⟩
private def g64 : Goal := ⟨[cf4,cf2,cf33,cf32,cf17],.piece .first nine.row⟩
private def g65 : Goal := ⟨[cf11,cf2,cf33,cf32,cf17],.piece .first nine.row⟩
private def g66 : Goal := ⟨[cf15,cf33,cf32,cf17],.piece .first nine.row⟩
private def g67 : Goal := ⟨[cf35,cf34,cf17],.piece .first nine.row⟩
private def g68 : Goal := ⟨[cf18,cf36,cf17],.piece .first nine.row⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k7 : CertifiedGoal nine := ⟨g7,(fork 0x4402237 ⟨(fork 0x4422217 ⟨(certified 131 0x568555fe523fff2567fff928ff36cb8c33e9b2e306d429b2d6fbeb7df369703fe1ec836fea642aaca90aab2ce79ced0bf742f0730c1b660aab110888ee000ac0783c03c1e1566b68b8b073f03f86bf537b5565ded55804888172db6aaca6daab14e74385e5bb097f1ec2f11b76d5580408817008110ae56cd5586ae357ffe2c9bff164dff30d65cb81acb9793513125b8adff0b9707887b34d9669a5c07fe0d2c397f533355654cd55a0704e647407d63a03f4ba0efe13b34d558e748e1ce3f22d1cfc0dafdf5ddd1700bdbfaab2dbeaace3987684f89c0f276857e1cc6f1736dd55880440173b68b96d09f5da2fba0784fccd556201110dc442223b807),(certified 373 0xd1fbfa3f7facd7e0c83c4bff8055d7b45eaf2a1ffd1903c27fe6a2787f82ae6da2cbc173f6a479f82aeeda2c002884b800510d7cda343ffa320f1cfff68ae1ff68ae7f981e1ff98367e1576cd160056b4b410f7cd160012425c002486b81d735fa82feab0d71fff52fc6e9ae57fecc3cff4c3cfc82b4e93a4e83debbe2d6335c1b4801fffeaf2cfffd8cd735ffde4c3d7fdc987afe415c987993a1787930f3113cd7c5dd479fb2e645ffbb0f3fdb0f3f20ad3a2d4e93a137f30109102e0212215c0f39afd4d7f55975fd56557f5584728e01c28e5fc51cbffdcafd74d72bfeb4567afe4ef0bfe055b374587a48713feb2cf3fcd953f02adbba2c224041b89ae3f08c4397f5217d56585f55a272d71fad71f83316cfc156d5f1607f65dbfa99beab2e6faaca9beab7ce31c3dc7e49879f811d21cbfa9bbeab2eefaacabbeab08e51ca6beab38e89c03f472d0baaca42eab5ce6d837e03d06fc3a2df88fb0baaeb3838e3f0e38fc00ac26389f01e0f0619a6e2c7318cbf81f735fa9b6eab2edbaacab6eab0191002e012200dca66eab071c7fc3f7d66e3f18c872ff169e7e09b4397f5dd85f3d85e02ab4dd5681c1387b8fd3a5c7f238e7e05741cbfa9beeab2efbaaca39ab613e05b615f836cddd5671df485fffe96fffd423fcdba23ea30710fea30713e31d11f518384952c01ffc18399064df28c1c5bf9e16e6b2c63072fe0da0e5fd643a13e16c27c61d077f028d9aeab1008802f59c0388844017)⟩),(fork 0x20427 ⟨(certified 234 0x2d09aaca426ab5ce561355a96e08d6400fffe9270cfff4938affd6fbe6b9cc619f4b9cc60eab13659b3981ff0499ac8ffa9826ab2a09aac006040b800c08572cefca4bfe1d0e5fc00ad6825b89f3b83c1b669b8b002b3dfa6d59736acb9efd5a135c41fe1c7b4cc5811d372feb36acb9b565cb49aacaf84fcd3316b5a0156d9aacbb66ab2ad9aac064400b804880372d99aaca666ab14e573355a9ae127ffe9ae43ff26dcdfe4cd3659375d96e9cd0f303fe6d5ccf3ff849dcc8ffa9a66ab2a99aac060401bb6740e09c0cd0e5fc00ad75b82fc3adc5ea3f43ce345b1c3576698b0aeae3f055b74c580445097034dab13fea6f9aacbbe6ab0081102e5b735594dcd5629ccb580f8d962df865805fe296ee6ab0089102e0112215cada6ab0c5b80e9003fff09ae007ffc178fc138f706ffe0aa726cb002a9d2b2dd39a56989bffc1a234c16fffa99a6ab2a69aad038273a4603f32301fa68c1dfc2866a6ab84f01cb3807),(certified 241 0x59f7ecfbe1273bfe34397f26d2e2c9bcb8b10e461930651980050857000a112e431962657180051057000a212e4db5c5937d7160012415c002484b8870010896e04ddeb25160416d2e2cddebbd03130ccdccbb7318dcc60dec1800508970010896ea0bdaac0edd16a3eadd16194133b74589eac6571c6b74589d5ccedd16a3e8b7459ab188984c002484b800490d7220c933333e855fa104930109102e0212215dc3813b745a2fab74586504cedd1673a2e77eadd16235733b745a2fa2dd166ac6226130009212e0012435d4d7b55975ed56557b5580c088570081102e01d17eff542fc26e77fc4fbe4b334592dcd1621c098d665c3599bc0c2b3345a90b6ab2c2daaca0b6ab001910ae0012205c0c5ea57e8bd05158b62cc6802eb17c5b870262f5ef45e824ac5b16b1a01566daacb9b6ab2a6daadf38c700cc5b17fc156d5f16049a5cbfa9bb6ab2eedaacabb6ab018110ae0102205ca6b6ab03ab58b956b1729ab1bbff68ad84c6bb32fe09a6cc4ffacd580faeac07c0ced5b5580448817008910ae0012205c0380048857)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k8 : CertifiedGoal nine := ⟨g8,(fork 0x400017 ⟨(certified 371 0x28ec4ffa8ec4ff893b13fe07dc7e02bd8659b0cb04f66f0f734dc5821f70d09803fff0156d971604b2be91ed1707864adf117325c5a96d2ab1aec31ffe35d863ffc6bb2ffd4cbf321f6321f632bbb23e0126cd3659fd2afa5965be85c49fc027dbaecb0200896ff2abf4efdf125cc8ffa9ed2ab07767c7ffe9bb13bfffd2c8ff37b37ff4b2fc99cc0ff933981ff0923991ff515a5560302215c020440bf5b2fd49d89ff0af677fc4fbe2c7397f276f60c7ffc154e4d962c1e0ff00aa74acb010080ee491cc07fe27df9dfbe2486b16ffea764aaca3d8218c01fffd0f62afffea647f89f7cff956a4ecfcff9c7ebf956059ac4d96491cc07fe097b4ab167e809b295e5a8992ab04ea1ec33ffd0f61afff0af61b7ffe87b2fff48bf5afdf125cc8ffa8b92abfc678ffff8cf1ffff19e3ff81f631ffcd7398dec9cb9cc60eec97659b3981ff0499ac8ffa9292ab28a4aac060040bd471ce91d47b2fea3d97f15ecbff432fc00acdeabd2dfa1fab5fc2176d28b31584fc055b7945808044b703b50bf52de55744ece8fffa89713ff44ec4ffad2e5fcdb89e192e47c4e1ed04385d24a007feda416132b703fefa861ff8912e5fd4f7955947fc65faaf65fc33d9dff5bef8b27b97f37a5b97f05539365931783fc02a9d2b2c040203b8015ee81edee855ffeccbf16dcb897d8c72ce9316020111dc0f41afd4ed955874b95ff552e2dffc74ec57feb7df1d3b2fe496e07fc12a5caffa89b2ab04e58b9effd63b0cfff48ecebffac762bff58ecbffd9afc1245cbfac1c1bf01e837e5d16fc49976557d9c400200ba94e47ffad967ffd6c8ffeb647ff5b2ffe4d7e090fdf516c557f8cb3fffc659fffe32cffc0fb18ffe69a71891eca2a600ffff197ec9df8cb0f764b62cd29c0ff826cc65fd493155944c55639d2398e85fba179761836c94556200111dc400221b88804477),(certified 37 0x2d00aaca402ab000090ae5601558d6c4ffd26cc5ffe401365920159621c0395097fd4c01559500556220311dc440621b88804477)⟩)⟩
set_option maxRecDepth 100000 in
private def k6 : CertifiedGoal nine := ⟨g6,block_compact (ts:=decode 1 0x40017) (out:=[g7,g8]) (by decide +kernel) ⟨k7.valid,k8.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k10 : CertifiedGoal nine := ⟨g10,(fork 0x40017 ⟨(fork 0x4402017 ⟨(certified 367 0x347efa2fdf18e3f218cb132b8ccc2223b9984443726dae2cc9e84f44f425b7d716441100dc882200b96bf7c574b2fea0beeac35c7e1bbd4afd622df06304cdde922472bae3622df0915ccddea57e8b2dc788b7d658efc5dc264411005c882202b9106499993d13d09e84b24c8c2223b9184443770e0674b2fea6beeacbafbab2abeeac2394700e1472fff72bf1472fe62f547e8642ac30b6cd166cf419e8376f9a2e93819d2cbfa90bbab2c2eeaca0bbab1118002e89cb5c7e5ae3f3dc45bbd79fa22d245fd963167099c4b1e488e19e86324dc381dd2cbfa99bbab2e6eeaca9bbab7ce31c3dc7e0e2e3fc2493f4e56b584fff0e64ff0e24ff7244fc157733166a6e9fe1cc9fee489f82bf7a272e367bfbf437853ffde8c5fcdc3811d172fea6eeeacbbbbab2aeeeac2394729aeead15c17ff4c8b97f3b358de071725bfe071725bff66b1bc56e188bb35d9677631bcbb18debb35827e56e18649461320215c3dc0ff8d62e7bff09a45c4ffac8380fac1c07c01b5abbab20e71d13807e8e5215d5f53a23fffa9d11ffe3a6647ffa9d2ffaccb13fe39965fc1232589ff590c07e6180f8032b0575759c1c71f873997f0760f9fa0aaaf98b0760f9fa0aa9b98b110180ae0e4a13f415537716e1c61cb2fe06ecb2fea6daeacbb6bab0091006e5b35d594cd75629cae6bab539c24fffd2638affc471c0ff935cd96646b1825fe6a79837fa9e623fadd623f35bac1bf918d6097f95197c8dd39569c95ffe6ad381ff092b2e47fd4d35d5954d756030200ddb3a0704e1ce3f531c7f1cb1f8931cbf84999627fd4df5d596dd75666e0df837b06fc3d8b7e26eeebab20e71ce90c27c6c30afc1b69abab1008802f59c0388844017),(certified 304 0x59f7c42e21ffc42e2dffc4972fe46199efdf3e91ae577fc35c1e152c19f4b3c07d0d707f4c2c46c66441031dc882061b9c7405c632c4cccfa1569c667d0cf71888484771109086e110220dc345cd7fe278c8b319163211abf8449866a9c62beadef1f68b8a7f6cc357f0df60c882061ba82dbab754afc3172bffdb0bf3b845c768fafb44be106099dc22c03fa8a09359172e67dfb44be1d2b988840057220c9333f9678cfa7cc2c33926241011dc482021bb87027708b8ec5f5b4897c20c133b845807f5d08babed5f76912f867ae62210015d4d6dd5975b756556dd5b6740e01d4972fea4b97f112e2dffc44b89ff326f4561c3bbbb18dbe89566da2cc9bd37a55e8b85be1f5bb68b2200896e04c9bdb7a561c3b57d1708b14ecdb45a909bab2c26eaca09bab0019002fe1dfd0bf5a5caffad2e5fcd46b2f708b95fa569c5e41848be665c63f613337a3dfab4718b85be2249370e04d46b2f708bf7a25c2f9d4897ee111e3b61353337565ccdd59533756f9c63a98e17fdb2e17fc1c83e7e82bd8459bda5fb282274bf414757cc583b79c5ff415533716020abb30889102ee1e6498e767ffecc8e38a0cc01fffd586638349da003fff58663814c01fff83acc728a600ffff966aebfa0ab9998b176ae7eaf9c7e415c5f41e70bf15cdf0f38c27853fe2fa3bff370e04746358a1fff5d6d65ff112ffdb3fee137e41d636ff43ebbdfdb457f8aed33316a6e6eacbb9bab2ae6eadb3a072da6eaca69bab14e574dd5a9ce127ffc765caff8ecb81ff26b9b2c8f3228c264042bba725cc004023b943ec95ffe6edb253ffe1266d84ffd4d4dd59553756031200dc062400b80448037dcfe1c03ae7)⟩),(certified 229 0x81c4ff881c4ff9124d164c9345809124d16a402eacb00bab2802eac440600bc47521cbfa90e5fc443877ff31dfbd52d5fc249cf3f89c6f8bd0b6e2c82fb8b0800106e3b257e26ef477e927287fb2116271be2ec2db8b52c9757d4ebfea759ffd08709ff905cd96417765905b5961403215c080203b905db16040111dc4fbe27df257b03fe121ec8ffa9e4babea75f864397f581c8ff905cd96417765905b5961702215c060403b9215b16030211dc4fbe27df257b03fe13d86478d86580b6135e5a8a4bab6ce81d6872feb4397fea75f98aa67f549e7e0561dea7581cf6652c1e0d61003fffc5613fc41d3f6294ff15f3aac753ac47439711873bbfe1934ddc59100c437f545fbf657f3bf7c4632cbfa96cbab550e13ff550e13ff1a872fff72edfc9ae6cb3d8c49fc5ae642ff2d732b3ff0252fd1d633f2d63789ea058e064723d8e4d717f935394ffc251c2ffa9ecbab2c9cf7ff4887058c600fffd621cdfeb10e47fc25b94bffc9ae2ff26a729ff8689cbfa8acbab08e51c461cbf88c397fa48737fd2438affcc2fa230e53f073597fa45f3aac0beb1f4230e6aff28ecd365ad6597f04632cbfa898babe8759fff43acffe63306fffd0e8ff599627fc732cbfbf557e26d2c4ffae8603f30c07c019528babece2001005e23807)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k12 : CertifiedGoal nine := ⟨g12,(fork 0x4420007 ⟨(fork 0x400017 ⟨(certified 343 0x2b71f947b2fe00569ac7f4c8957fd3585fa6458b7beb62c00afe9917e0ba136faf8b70eb5fbe1002b4d63a645eca25fa645895beb62d4cd7d59735f5654d7d5be718e1ae3f7db2fc3728cfc155b3316521910c4857002b77a3bd3bd04dbbe62cdde83bd3bd0298e60f61c483fe82aebe62c442242b888448970088212e00557d7c59126020abf31208806e2411005c00aad9b8b260c1fcd675fd055ccdc5910c4817221890ae00559990c6020abafb8b1208806e2411005cb39e770e357b2fe102f76b2fe0addef5a25fea67f532ffad11dfe03a0e9b6662cddef5a25fea67f532ffad11dff56565bf01d091c864431215d5399775f5655d7d584728e5b57d594d5f5629caeafab0f71f93b63f010557736581712795ff05531855924f13fe0ac871801feb3ae35671c2a68e2f5b3099010aee9c041598e0782f38d6638f5fe5bec62fedad8b001008ee6e717f9b36c252600fffc24ac391ff5355f565557d5a8758e41ce3a27),(certified 61 0x24e5fc57627fc57627fc00aadb68b002bea645f85d0977db45e877652fc200574c8b5322c24db6d16a42beacb0afab282beac446000ba27)⟩),(certified 337 0x1172fe57df1bb2fe5bb8fe74a72fe02abb6e2cb3dc7f8aa61fe02ab66e2c8e2e3f0155f3716441031dc882061b945a67e02acccbb5a737f80aadbb8b36b172fe02abeee2c882023b9104043710e6dc2fc4568e367ffcb473ebffe21d39effc05576dc58ad1c6cfffa6539bfe914c3fc056a5c17e6f59d0ce877b66e2c882061ba82efab0b71f93d8fc0853252f8d3ffd5a62210025c82b83ef32357f522df2b0e266a31b925cbf8ac320ae0fa10e5665fca45be4e56316f6d6c5888400570bacdbfe803173e17fd1c64b1f0dffa34c4c2065b89840c77beddbfe96325af9461007ffecade33788e0d978c3dca64b5f0dffa74c442421b88848417258f8b1d1007ffeaeefab24f7e78563a4c01fffab6beac9cfef163a4801fffa54c4c2065b89840c770200896e040111dc82abbbe2c08d3c2b777ef9984fbb8fccc2639984c51ba66d3f4d3f408aa98cd0483719a0902e4155b5f16046995862210015c9d32be66ac422446b92a65d1888400570200896e040111dc82abebe2c482023b8904043770e04085324cf8d3ffd5a62210025c82aa8c6e2e3f1586415c1f4d645992897dac8b1336d6c588840057535df565d77d5955df5611ca3807)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k13 : CertifiedGoal nine := ⟨g13,(certified 352 0x9b13fe26c4ffd365fcdefa020e197fc194b668b39a00652668b220088ee27071f80aaf668b26d9a2c880201bb2997e12af668b22d9a2c880201ba802fab121cbf890e5fd6d8fd625389ff50d9c354600fffead69cbf846f1622007ffe1555b717349e7ea6e1ca30801fffc76c7e537927ff0afba243905ff059ecc200041b80155db716461e2b09faee70ac8803fff0ee7157ffd5dce2bff02aeb6e2c880221b91004417002bee80be667dd00c8c659670ac92007ffe1dce2afff5dce0ff02aebee2c480201b890040170800106edb65f90fdf19b0f23ff00561d05c22c08b76dc598740b1fa04330e6bd85ff5edb2c069d97db6783ed5b716440110dc880220ba962fab521cbfa90e5fcb6cbf8cb65fcc4187953ffed64f2ff20aaee6cb26b9b2c440202b93038728c6a600fffc9c661c3bff82a98c8f30200802eba4f33ffca4f0ff01536645199004437280010afb1c9cc87157ffb383cbfc82aa8ccad38dfd2b1f2090ff0498262201225c240023becfdf247b29ff849385ff53c5f57b0eb3ffd8759ffcdb1facd97f5a0c3c6ac9003fffc4187bc3ffed64f2ff20aaee6cb26b9b2c440202b9662e1c4f7359803fff2719870effe0aa6323cc800200bbb83845fffca0f33ff01536645191804437028010ae210001dd3d8389dfff9ec1c4efffb383d5bffc82ab6b62cda7e83397a9fa7c0243fc14eb989004857108008efb3f7c91eca7fe12a66bcb5145f5611ca3807)⟩
set_option maxRecDepth 100000 in
private def k11 : CertifiedGoal nine := ⟨g11,block_compact (ts:=decode 1 0x40017) (out:=[g12,g13]) (by decide +kernel) ⟨k12.valid,k13.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k9 : CertifiedGoal nine := ⟨g9,block_compact (ts:=decode 1 0x4402007) (out:=[g10,g11]) (by decide +kernel) ⟨k10.valid,k11.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k5 : CertifiedGoal nine := ⟨g5,block_compact (ts:=decode 1 0x4402217) (out:=[g6,g9]) (by decide +kernel) ⟨k6.valid,k9.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k15 : CertifiedGoal nine := ⟨g15,(fork 0x40017 ⟨(fork 0x2407 ⟨(fork 0x22427 ⟨(certified 250 0xb429ab290a6ad739585356a5b82359003fffa49c33ff8b4e31ffe92715ff9acbd186ad6427fcd2f4edfe697a76ff1ab5909ff33e82c2cc9659a1d407fe093b509ffa9829ab2a0a6ac006240b800c48570008902efca4bfe1cd65fef0443fc2de6b2ff95127e58a4dff1555e5965935c134801fff98a41957fc1577759604754382493007ffeaa6cb2d4db4d5976d35655b4d580c880170091006e5b34d594cd35629cae69ab535c24fff82f38fff49a1c4ff935a5964d7965ba72ae7466fff9b35d01ff8495ae84ffd4d34d5954d356030200ddb3a0704e263d8fc2b4797fab19ce518eecc01fffd0e79c5bffdd8f38346400fffc90f37f855db165986cdff015f6fd91a9e06f02ffb86b143df1658080c0772d69e852c600fffea74f40d98c01fffd4e9e85231803fffd5a2dabffab367e1576d596022012dc56dc7e1a7632fea6fa6acbbe9ab1ce5b74d594dd35629cc1c8b7e36322df8632017f8b1bba6ae13c072b6a6acb2dc69ffe0bce3ff87b975fff04e3dcbf82ab64b2c138f72fe0aaf62cb74e6958e89bffc1a231d05bffea66a6aca9a9ab40e09ced100fe74403fb3104fc2766a9ab0088902e0111215c002240b807),(certified 205 0x2cfbf67df6ef8cd65fc9a798b265a62c99e98b0008a0ae0011425c0934f316766a5cb352e0aacb4c580045097505f3563b517e4519d0fd29fa022e46667d0ee8376e6b2c042240b80844857024519ec9ad73f4998cb80f39180844857535f3565d7cd5950751c7380745fbfd50bf13ef85439c3ffcc6d3d6df421b2c9164cf245d8702634e970d1a74de9be88765922d485cd59617356505cd5800c08572ce0a30e77fcc3ad8b8f2dd647439b7359604fa1d6aee5bac581c8f8916e6b2d4cdcd5973735654dcd5be718e03838fcd883c09ffeb598e2bff5acc72feae6381ffe59abafe82b8b4f0f598e304cc3995ff598e31a7cdd658566f2ff76ae2ffddab9fea519f82aeeeb2c044223b81268389ff53773565ddcd5957735751c7394d735603838fc9af2cb0b7a03ff2e0e3f09a4ba45ffd64b201facb201f80ead5cd5c2780e59c039e7)⟩),(certified 212 0xafbf40e57fe6f89ab13fe4d3cc581269662c9a798b10ea0b66adb30bfd874bfe5d597f3d7aae80665181305fa2de8105ad2cb3d7ac875808651e27535b3565d6cd5955b356d9d03807d975fd10e57fdbbe235645ffcf1ead5b8f4f7a195a748b026b769d600ed2748b3c7ab56e3d0145a748b74ea4266acb099ab28266ac006400bf87753a5ffea74bfeb6ac4ff9ebd89fa008391812664b2cf5ec4fd0041c8f13a9999ab2e666aca999ab7ce31df9497ffe96ffed3a66ff0c0f2964801fff8e71589ffc9c93f2c526ff8aaaf2cb16496e61ffeac54fc415a3de1fa07b8f7f47a21fafacb02318f66bff555e596a6e66acbb99ab2ae66adb3a072da66aca699ab14e574cd5a9ae127ffc179c7ffa67b2fe4d6965935e596e9ca1ed19bffe6ed684a2003fff09335a017ffd4d4cd59553356031200dc062400b80448037dcfe1c03ae7)⟩),(certified 296 0x14d97f10ac8bff97c33b63f20ad1e81994922c0495248b5aed2fea94922c000403ba9009ab2c026aca009ab000190aec1f2197f47647fe6f904f31602412cc5904f31621d4b24d5ecb2ff65967fe4f631ffc82d2cb20bcb2c080203bb77dbbe4aed01ff8487684ffd4f24d5ecb2fc65b157ff8c325679fc6fa00ce16965905e596030201ddbbeddf257680ffc26b369715da73f2cda5c097092f2d4524d5b6740fb4cbfd965fb77c1478bfdb9d8fecd54fc1554f3161672a2ff926f1f855cf4c5bb217e11925c10c801fffaa9698b52d935635d9bfc6bb37f83bb3bfe32765fccdecdf4f5c7e80039b5a5967e49ce3f41703c00776bcb2c080025b83dd01fffdc2fe77ef8907a47fd4f64d5f4b2ffa597fd2cbf58ec8ff83bb3bfe497a07fc9b3a79ffc24a74ebffa8ac9aba8e39fad97ea32b13fe6f631ffc2bd8f3ffc00aad92cb002b9881bf90fb1b8fd10fb1843ec61a77b1658080407724ee80ffe77ef8499a877ff53b1357d4cbfa2760318c01fff9bd8c7ff193b15ff9fc92d465679fdc7e8023dad2cb24ee80ffc12f60962774e7ed825810f325e5a8989ab04fd6cbfa1ec33ff947b183fff43d8affe87b2febda97f5afdf12da84ffd45c4d5fe32fe91ec33ffadf7e91ec57fe4d2d659a1d407fe093b509ffa9289ab28a26ac060240b80c048570080902e0101215d83807)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k16 : CertifiedGoal nine := ⟨g16,(fork 0x40017 ⟨(fork 0x20427 ⟨(certified 287 0x2befd5997f9bf5665fc00aeb502f73a45887ef8400aea0366748b002bad40bdce91621d4856d59615b565056d5800c08572ce36557e00556cd65bb257e19366ff8a1c9c2b4801fff82b1dfa5550776c96580158efda950736cd65e275f74033b99735b5654d6d5be718e39957eb426ff805577965935e596bca11a31007ffebca13fdea13f225de264401fff8abaf2cb020080ee040100dc00aaf3270c041575f5960211205c042242b808804b71da65fc29b5317fd66639bfc0aaef2cb31d4c0faafa6cb2fc0225af2cb0200806ea7ccb532aeb6aea38e72dab6aca6adab14e5756d584e98fc00ac0783c9d31851bb4b2c34c14fc155de596e9cd98e80ffdba63f092b1d09ffa9aadab2aab6ac062040b80c4085784f01cb3807),(certified 115 0x1efbef7df2fdb31f80155cf3160400aae598b002ab9e62c43a82edab0002bd5445febd0b0e1a5b302005576965801591f468587092d9e2754065d76d5955db5751c73807)⟩),(certified 260 0x5265fe932ff2f7c89648b0bb65fcced8fc82ab5922c99648b0000a0aeddfbe1275922d3b63f4ed8fc1e7a3f055eb245ef747eab5922c43800084b7225922c000282ba802daba763f5a63f2f973b1f849f6367ffdba63fa2d13f245e3fa429fe2aa9e62c00aae798b269e62d466b8e7ffd9ae0ff5919737fd9888bfe49bc7e1574f3160001415c000284bb2957e1002ab9662c9a598b0000912e005573cc5934f317b36657fd553cc5800050570000a12e21d4b16d5e432ff2197e1bb1e7ff8ca65fc1cfb3a7ff80aaed2cb317b37b3a00145ad2cb0080a12e005577965935e5960201205c080025b93ba07ff6557e43f7c4a748ffa9e2dab5b633ff5b633ff17b18ffeb265fc2f464bfc15965625ff3a00b3769659965625fc5ecdece8021dad2cb010090ae51c691ff80aaef2cb3d24ece80086d7965804050570180106e4ee81ff24769e7ff0976e4b1dd05f96e4b020e64bcb5145b5751c73807)⟩)⟩
set_option maxRecDepth 100000 in
private def k14 : CertifiedGoal nine := ⟨g14,block_compact (ts:=decode 1 0x2427) (out:=[g15,g16]) (by decide +kernel) ⟨k15.valid,k16.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k4 : CertifiedGoal nine := ⟨g4,block_compact (ts:=decode 1 0x4400237) (out:=[g5,g14]) (by decide +kernel) ⟨k5.valid,k14.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k19 : CertifiedGoal nine := ⟨g19,(fork 0x4420217 ⟨(certified 292 0xa4632ff48c65fe918cbf9f639b7639ac017c2d2cb3983b1cd60450bd22c004065bcdf9be4dd81ff21fbe26ec7ea7422ad448c289001fff8c48c551803fff06318f3ffcc6faa18c52ffe39ac045a1259737e6f937607fc2647d3760bf11f406f092f2d4484559e75173dffa8b95ffdc84bff418c4ff8db85f89170bfea2c22ac486300bfff4863317ffb77c82598b250a62c4380e5425ff5241156510455888c04771118086f29d4b189ff52c627fc358cbf801585c66f05c66f0c335b45847271fd98a9f85727d93e81cedc9160465b8fd745c1e8f592b7ca2e0f12b33245a99d8ab2e762aca9d8ab019010ae0120205cb598ab29662ac5394f3157f86f1ffff0de3ffadf7e9d8c57fe6b5ec60739972d7b1844b4b5966af607fc1257323fea5a62adb19987fff7359ffaadb0efffee68ff0ee602fff0cf603ff1adb23fe12b6c8ffa8a98ab0180102f51c73a475d8cbfaec65ffb4d7fd06bf0c2d13f0566f55e96dc2f8fd5afe12bb6c4580156df116021012dc0ed42fd4cfc55973f15651cb5b8ab296e2ac53983837e36306fc318b7e25e7b8ab20e71ca768abf435fd0e1837ff5beffe1a3fcd34e34d6b2be9ad65c195ac4f8335a598b34a703fe09ab597f52cd156591acc3fffa1acffd492e2dffd646190bffc356b0904007ffe1a9c07fe0924b95ff514d15639d23adab16ffeb6ac4ffad0e5fd6872feb30c09ffe0729d7eba30be630bcbb0c1c49a8ab100808ee201010de53807),(certified 378 0x86313fe218c4ff97c5d71fc9039fc9039f815da465c16d4fd160d5cbfaaf38feb16c5ff057431971448ca5fe1ce96e8b110810aea3572fe9ee63f02ae9da2db35c3562007fff466b8e7ff2cd2c3fc1572cd160056c3f4c3f420f3cd160010425c002086b812c9e819a9da2cba6617cc3f69982bfc43d2cd160010435d413e55863197f0c632fe18c65fc0415d466320bfe13eadb8b010578e6b11c3effd5648ca7e28e99b8b010810afb1239828c800ffff6247301a4007fff3247330fff318e657fc415d6aa8a833eb662f6491cc5519001fffec92398234800fffd6491cc1094007ffeb231cc5bff8bf71f90575a8f9558ce1fe55620f9998bdccccaffec91cc0d2600fffc7631cc035001fffec63995ffbbdb3f0575aaa30fd2a14fb998b0108102e0210215c0975a8b954be12ead98b1a38fd75aadd56b754ad200ffd6ea8aff1ab4ccc580840857534f9565d3e55954f95611ca380712c627fc4b189ff9be7906b00c39705727622c99d88b0276eab0c3f412c9d88b5285956a58c4ffa96313fe1ac65fc634627fcfb552f8d714fe571781e61cffed55800f9664b2cc6b0bea7ebb8df1ac1bfed55aa7e9d2b7ca9fa25edb16584500077d9fbeeca5f89270bfea70b2adb4cf7feb2230b4600fffd644675ffc23d94bffc2b994bfff67ef923d94ffc36a65fd441655888c001744eb3197f598cbfacc65feae82ffe00ac24e27c2e337831cd3717b3b995ff0b1b7007ff815c9f7a952ff52a5f93e800a3da662c08ea71fac398c398c0652a5f0819a662d4cb655972d95654b655be718e2ba33bfe2b11917ffed35faed197fd81e3f1307843ffc0ad34e37cb3ccfa03f402376698b0e6ae62dffcabcb17fc0ab6e98b0088212e047532fea67b2acb9ecab2a7b2ac23947296b2aed2230191001fffcc88c49ffe27df99a337f932d59635a65fc134a627fd64b01f59603e00cab565590738e89c03f47)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k20 : CertifiedGoal nine := ⟨g20,(certified 333 0x846067ffc42322fff2f7c49189ff267262c9a798b265a62c99e98b000820ae0010425c004025b81265262c99c98b10e4d2cc5934f3166dd18dd1820b2d3160010425c43800804b7504e956188c09ffe188c4ff862313fe59197f228cd67ed74039c8cf3a098706edcd6580840817010810ae049ad2cb36be92fb4ec60185992cb010810ae4519b3db7a01ae4665d04c38376e6b2c042040b80840857c4ea69d2acba74ab2a9d2aea38e700e2246067ffc448c8bff97cbe1538e7e4154ba1160495d08bfa25faa5d08b74ea5092ae83182b0c01fffd063247ffa6fa8d9cbfcce39f80aa742cb1998e47fd7b18cbfcce39fe79d07f82a9f0b2c008025b93ba07fe6f90fdf129d23fea7092ac320c0a4007ffeba18e7ff06318f3ffe6f92c85964ee81ff04bd9a31dd05fb668c07d942f2d441255800c08572ceb48c09ffeb48c4ffad2313ff37c964acb024b216592c959789d4cb255972c95654b255be718ea323027ffa8c8c4ffb6465fdbbe4b616592d9596022012dc09e42ac77e8bd00635b0b2d4cf255973c95654f255d471ce5ad25594b495629ca7a4abf435fd330cc5ffeb7df13863cfff585e0ff00556a565865629f82ab72b2dd39bb3407fe09333427fea5a92aff1cd4effffa1acffc6e318fffe868ff0f432fe35ae97f04ae9a13ff51549560310205c062042bc2780e59c039e7)⟩
set_option maxRecDepth 100000 in
private def k18 : CertifiedGoal nine := ⟨g18,block_compact (ts:=decode 1 0x4400237) (out:=[g19,g20]) (by decide +kernel) ⟨k19.valid,k20.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k21 : CertifiedGoal nine := ⟨g21,(certified 340 0x10322ffe0057b408c80116009280117b04bf548011621d480055960015650005588800c774cea4313fe221917ff97bf2f7c95a48b026b402aa924592b491789d4ac8558e865fc7432fe5f0ad5caffe70c7e02ab52b2c56ae57fd65c32fe02ab72b2c080025b933a07ff2a17e125d23fea5e42ac32189ff98306ffe5f2618f3ffce67e864314bffb0c6023594acb26740ff825492d96a0a42aea38e7118627fc46189ff2f97cf4fba7d11e85156622c95b88b70e04f4fba7d34fa1555988b52b6156aa1805fff518627fe6fb6197f1583c0ff802ab52b2cb39c7eb39c7e02ab72b2f638015b624fec43580b36e4c584800437db957f90fdf09170bfea5ec2acb6cf7feb10cc5fff37d62190bffd62189ffdb957f834d97f505615611ca3e21aff10d7f37eac32fe9b4f3f4e8e3f015d5865f10d7886b03ada93160057b07621ac08b6e94580800cb7248703fe43f7c372ebf52ec156a30c4ff8c90cc5fff37cd863cfff305faa30c52ffe21ac047b29596490e07fc12a496cb504c15691d45cf7fea2e57fe6fee425ffa18627fdb70bf09170bfea0b82ac66189ffa46198bffdbbeddf002a95922c95a48b10e072a12ffa90a0ab28282ac420023b88400437100008ee200010dd33807)⟩
set_option maxRecDepth 100000 in
private def k17 : CertifiedGoal nine := ⟨g17,block_compact (ts:=decode 1 0x40017) (out:=[g18,g21]) (by decide +kernel) ⟨k18.valid,k21.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k3 : CertifiedGoal nine := ⟨g3,block_compact (ts:=decode 1 0x4017) (out:=[g4,g17]) (by decide +kernel) ⟨k4.valid,k17.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k25 : CertifiedGoal nine := ⟨g25,(fork 0x4402017 ⟨(fork 0x4422007 ⟨(certified 341 0x2d0abaca42aeb5ce561575f5ca3fe91737f8d2e5fe91715ff985f40befed283fc6972f3fe05eb34d97fb4aff3f6d5fe4998c8ffa982aeb2a0abac446201b888c4017ace129cafff6cafc041555dd960dda13f41555b596020aaafacb110108ee220210dcac173f65639f9055dd765ae29bfe9c3a91ffaac53fc51ebabfe0abb9acb1101086e3f657e5749c1192007ffeaa6bb2d749c1192007ffeaa66b2c440421ba9b6aeb2edabacab6aeb0191002e012200dcb66aeb299abac5395cd5d6a4a70cfff4c7146200fffc469c0ff935cd964799146202010ddd39561c95ffe6ac381ff0cc7307ff9257b23fea69abacaa6aeb0181006ed9d038271f72bf2d164fda60e7e415775d96878b3ffdb37866b1007fff79327e5ceb9f5fffd5a13f055dcd6586ef09f82aeeeb2eb8750192007fff5c38855d1803fffaafa0664801fffd57d0a31003fffdde13f0561c46f0711bd33f667ed3dcd4ff871037f21bdb5659104c437220808ee441010dc694e5fc4d71f9a6632fea6fabacbbeaeb28e5b757594dd5d629cc5c1bf0dac1bf0d62df899bbabac839c72b6abacb29c69ffe1c71f873975fff0720f9fa0aada6cb0760f9fa0aafaecb21e37fc02b1d90a1ff349389ad331277cd658808043774e696e07fc238e3f344730effea66abaca9aaeb40e09ce9a03f33407d57447c2366aaeb1008806e2011005eb3807),(certified 313 0xafbe22e5fc538fc81325cca132208806e4411005c823369fbe7d0106433ae8ae82df8c002242b8004489721cc99b98b26ee62c882201b9104401726da62c9be98b330888ee661110df53987024099dc1acb83580a2b991044017208ccd58cb95632eedfb706b0296430008912e61d417d759b90bf11e64cd7659375d96241100dc482200b8eca5f923ccf20d6641ac029b35d962411005d4a1975f5d654984728e01db2ebf1272fe24e5fccba7bf4f7a13573284e939c0d1cba0e5c67bd0f321985f4f7e85f439fa1dfe30880906e65d922387bd0aacdcc5937731749cd47ec911d47e913c710edb4c5937d316440112dc880223b98778e04f21d65b617f21d1e361c4dae661839771fa5dc87478d8714b219e43ac5dc8747a67e8d87142cdcc598778ea42ebacb0baeb282ebac446000ba2715b8fd5b8fc9baecb16bf7c9375d96a66ebacb9baeb2a6ebadf38c71eecbf3627837ffbc9943ff5ccb72ffb93155ff9654fd05639ec732dc6087d911ff996e318bcd76593596e57feec54ff6c54fc82b47a1f7d47a147baecb0810806e6e6ae80c8c01fffd5cc87a0922003fff5cd3d2ffbd2a5ffcb2a7e82bcf438398e81f9a7a3129e919ff21f6447fe69e8c9ff3359659bc2c8803fff5ccd5d04324007ffedcd5d09ffdd829f8705e47fc15e7a1d33f449967c1783e67e8bbee6b2ca68240b9104043704d71f91d6cbfa9bbaeb2eeebacabbaeb08e51ca6baeb3e56fffbb2fc8f3228c404021b86b81ff1adb3dff8ec38fc9a5b13feb2980fad301f00c6d5d7590738e89c03f47)⟩),(certified 301 0xf7df1362dffc4d887ff13b2fe40998df6e7eee3ac06308c873d4e61c0934db1640988800077311fa6beccd1ab666ff02642330ea0b6bac1b657fc36cd7fe5ec7e4798d875f926b9b2c8f3c4ea64cbadaeb2ab6badb3a0700ea765fc4762dffd4ecbf88ec4ff9ebd275e88be85b04cf5e93a597ee8b76bac8be8a908cf5e93af4117d0be3998778e04f5e9d965801352ed8b3d7b17d8beebd00d609ba73d7a436ecb82f63bf33a2652d98b3d7b0bf428e3d7458861cdaff819611ba73d7a4ebd00e8e970e63998778ea426bacb09aeb2826bac006400bf872dd95ff4f63f5bb2fe4cd7658ec65f92669b2c99aecbc4eb200d666bacb99aeb2a66badf38c70af657ffa56ff8082b275cac0c6aeecb06ed09fa0af77631263997fb4a72e12f56d658082b21bf41bf7ae560d757d65888484771109086e16b8e6bffaad33fcad33f20adcfbf2b7cfd5efee7d11fd7765b154dc7ff9925e987ffaac53fce213fd5613f415fd92c1bf534e17d0fa497a555400ffc738e3fc37e94beb6b2c442421b8fb94bfe5747b3dffaaaeecb1a8f661ffd7b44b76ca5fda4fb44a9fc9dd3786cd5b596221210dd4dcd7597735d655cd75b6740e5b4d7594d35d629cae9aeb0ef657fe98e28c401fff8ef607fc9ae6cb23cccec904bfc3b2412ff9b238ef4314a31010086ee9ca1d64afff3765929fff0cc7307ff9266584ffd4d4d7595535d6031200dc062400b80448037dcfe1c03ae7)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k26 : CertifiedGoal nine := ⟨g26,(fork 0x400017 ⟨(certified 372 0xa665fc4661dffd4ccbf905db16416cc5905f317a9cc380904db164176c58880007720b662cc3a964aebc855fd0cc91fff90a8ff20b9b2c82eecb20b6b2c500621b810040779bf37c95ac0ffb661c1ffe486b23fea792baf2157eb2639ffc3332fe417365905dd96416d6588c08437018100ef37e6f92b581ff6dbafc9db223cb64580b2135e5a8a4aeb6ce81d6ccbfe42afd6ccbf82b67017ffc7331fdce59f905790ab3215609b576c58b3ce00fffae663fbb993f05647665ca3b32e0cb56cc583bce5bffae663f179b67e5790ab190ab04fabe62f539876d9cdfe15b383183007ffebb5117fc82aeeb62d64c737f8339c9ecb71803fff159ce0c658c01fff96739bfef36cfc4af2fbffe2aee662db1ce1a1e8c01fff83b9c1ac971803fff15dce0c658c01fff97739bff146cfc4cf08e8803fff1576d31776a67e15dce0c60c01fffb0d14fc1577d316640311df539876dbafc3059e6efffaa9ad8b82cf377ffd54ccc598752d95d6ab309ff8d666ff55989ff19332fe4d736591e645185000437d8fb3f7c9a1ca7ffd94bfd9fbe49385ff53d95d65839effd6330c7ffd23307bffeb1991ff092e52fffd9fbe4d0e53ff7642fcd0397f51595d611ca3ed2aff654daffa8e65fc2b98f3ffc1cc7313fe62659f90556d365967723feb3dc7ec9473f20aafaecb27dc1fe0155f3596240310dc040203b924b81ffeca5fbb257e4958caffa9d8aeb51ccbf8c99863ffd4732fe32662bff3aea8e653f2cfd003bb5cd96492e07fcec95f92f25d2f89d013666bcb51315d609d49cf7ff4399bfdb98fe87315ffd0e65ffa4d7e6cfdf249c2ffa8b8aeb19ccbfd2399bfc6732ff48e62bff269bb2ff695fe0933191ff52515d6514575884040371080802fd9c400200bc47),(certified 90 0x24c4ff896917ff12627fc6d1c7fdd31f9055256c588e98fc1e98fc82b4ed2fd39f427c9331623a63f07a63f20af07e8e7d07f25cc598778e024a56c5fca2fd5256c58000807735a1d0056a4cc5ed6b1fac938c3a03992662c000403bfca2fd525cc598778ea402bacb00aeb2802bac440600bc47)⟩)⟩
set_option maxRecDepth 100000 in
private def k24 : CertifiedGoal nine := ⟨g24,block_compact (ts:=decode 1 0x40017) (out:=[g25,g26]) (by decide +kernel) ⟨k25.valid,k26.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k28 : CertifiedGoal nine := ⟨g28,(fork 0x4420007 ⟨(fork 0x400017 ⟨(certified 319 0xa5c7ea3597f0234c82b00feec222fc8e86db6bb2db70bf6dc2fc8195f48ed211c2ace5cd641595f63a8e843b69b2c08d320aadaecbc4eac0cb9aeeb2a6bbadf38c71b28bf0200c8e3189000ae4154c6479819078e7ff082aebbb2c482201b89044017002a6ccd5e84d739f8154a30337823ffce5a4fafe82aeb6b2c200240b84004857002b11fa11fa087799d8f4611fa04b70c041575f596241100dc482200b910404772208086e356b2feeca5f903e3ed991c1662661c4e320aa6323cc482200b8015ddd19c7ddc868ffc7dbba29ff8fa1c2d999ab5972ad65cdc868ffc7d356b022801ff845ca3080090ae441010dd4f196c655d77584728e5b577594d5dd629caeaeeb06b8ffd517e020aaee6cb010553186a4b9f82b21c801fe336e366fd091238b56cc404021bba73638bfcd9961293007ffe26b8bfc92b991ff5355dd6555775a8758e41ce3a27),(certified 143 0x55627fc41cbf8aac4ff81066415e4222fc8e84ba8c00abc3002bc8445f847427ddf31661de3b2a17e1031641ff3a630a773d359055376c581066415546220001dc00aa6d98b002bb84582e116147c30880106e005577cc598778ea42bbacb0aeeb282bbac446000ba27)⟩),(certified 193 0x1f7ef8b65fc6acbf810a641554658c872fe2dc397f015b6b1dfb3a1de863f0cddb1fc9279f80aaef98bd4e61c08b371f8d643d21e618e175a320aae6d8b0214c82aa8c440003b8870e5bff070e0ff10e1cbf80ad37e8b58f9ff17441f449f8661d41777581ec7e9ac7e040191c60210015c82a98c6542fc8116656d7358004009720af5e819bb9b2c0803238c042002b905531e2752465d7775955ddd611ca3807)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k29 : CertifiedGoal nine := ⟨g29,(fork 0x400017 ⟨(certified 374 0x9997f5963f1332feb4711ff9468e12fff8e58fc1e58fed0a07ffa4178309003fff0aaaed8b5929cbf9671c01fff5cb1fd58a9f909e7a7ffc2aab662cb9258b7ff0a3cc6cfffd72c7e527927ff0aaaf98bd4e61c0f49984ffc42990555190260651c38fffaec707fddcb87f9055d76c5910040372200802e07193309ff80abc3208dba8e518723007ffe1d470664600fffc3a8e1c7ffd751cdfedd1c1fe4479e9fff0abad98b000090ae0001225cce663f0155df316439818e38abffe8f5c3fc0abaf98b2200806e4401005f539875ca2fc26d731f89a320aae6d8b269b62c440202b81cb997f10a6415546409c5248bfeaabb62c880201b91004017110000eedce66ff0b7997f015786411ccb595ff5e4a2c024e2f05bab662c000242b8000489730ea58bbad4ccbfdbaafcb98fc64b2fe07ab994ffc9eae653ff20aaee6cb26b9b2c440202b81d3333affec1cb3f20aa6323cc080200b9673330effe02a6ccff1d6ec758002d9462001215c280021bec7ca857f923594fff2a17f950aff241c2ffa9e2eeb5a633ff9963f5a60ff58b2fe4da59f93d5cca7fe4155dcd964d73658880405726da627fc4f4c7e4154c64799000401715d32fe02a6ccff196ec658002d9460201215fd388400077ca857f923594ffd948bf254cd796a28bbac23947),(certified 148 0x4589ffa2cbf88b13fe7531814c32ff830935b167531814c32ff830933316753180530cbfe0ca4dcc598778e2d699dff2d6989ff6e98ffba63f20aadad8b25cc880201b8b9a677fd1d31f882ab6662ca432200806e8e98fd1d31f882ab6e62c99b98b2200806e61de3aa117e1276b62ca178fc5ba627fcad9a6b20abdad8b2adad8b110000ee110201dc89ad8b2200806e4eccc5941d397fa0e9cbf8157b331655b3316220001dc220403b9133316440100dcab6e62c89b98b2200806e61de3a802eeb)⟩)⟩
set_option maxRecDepth 100000 in
private def k27 : CertifiedGoal nine := ⟨g27,block_compact (ts:=decode 1 0x40017) (out:=[g28,g29]) (by decide +kernel) ⟨k28.valid,k29.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k23 : CertifiedGoal nine := ⟨g23,block_compact (ts:=decode 1 0x4402007) (out:=[g24,g27]) (by decide +kernel) ⟨k24.valid,k27.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k30 : CertifiedGoal nine := ⟨g30,(fork 0x40017 ⟨(fork 0x4420007 ⟨(certified 319 0x2a313fe2aa45ffc54627fe5ef89ce63fef463f20aa72d8b002a9d262c6e731f8154f931661de38125cb62ca9cb62dd392e93173271fac93833fc4e6324e30ff3a4c5ba72a7c98b30ef1d4a1175aa8c4ff8d465fc3a32fe5fdab88ffd7ba32ff59227eb16e25ffcbd1d18a5fff20aa726cbd95cbfd595c09ffe2b35ceafffcd879f83d465fc82a9cbb2c5eb83fc9d71464801fffcd879f80ad6449fcc7dc1fb83f4c1fac7d0c99d2b2c22c021b84500077ca857f97f2a17f950aff241c2ffa9c22eb590c73ffac9491ffeb2191ff2f92c4d97950aff0ccd2fe4a94af2d441175888c001744ea3197f10c61dffd4632fe5f258bb2c653afc92c4d964b1765e27532c5d65cb175952c5d6f9c63aac65ff20d7f966bf9be4b176592c95964b6565910404772208086e087ef9258bb2cece8cb3a3b3a29fc1f564acb2208086ea678bacb9e2eb2a78bac239472d68baca5a2eb14e53d175f21afe998cdfe21c65fc2e18f3ffc6607931fffd86b70891001fffccb6e5fc20aad2ecb2c5b73bff32db97f082abcbb2dd38cd6dc3449803fff4db8c134801fff80567646f40fd0016ef4acb111008effb4aff0495ac8ffa96a2eb072b3dff8725317ff8721863ffc3b580bffc390cbffdb2fcf645f9db64bfea2a8bad43ac720e71d13807),(certified 151 0x11189ffa232fe22313fe3465fc9b2d8b204c973284c882001b91040017089000ee4da4c59379317a9c823385fbb7d01064334be84be83df8cf38004089721cc99b98b26ee62c882001b9104001726da62c9be98b330808ee661010df538448007730e04e85391f4021b25b164d96c588800077269b62c8133da6d00a5732208002e220001dc224003b9f5f43bf6da30032b693167d7d3afa010c23312e305c673eed01c6430008112e112001dcc3a8272eb0c8cbfd29afc3232fe98c7e4799335d964dd765890400371208002e2e5d7e4d6802ed73659b5f6998c043669b2c442002b91e64cd7659375d96241000dc482000be27534e5d65d3975954e5d611ca3807)⟩),(certified 198 0x1148bff910131613832ff9c197f20aa02d8b002a90262c98098b30ef1c05747e4902d8b2a02d8b110000ee4a04c5f43afd5204c584400837220262cc3bc750005d624313fe24a45ffc48627fc2e3f3da0456ad8b36be8da0c56998b3ce8da0a56698b311fa0e87086b74c5ea730ef1c09295b164b56c5e27252662c96998bc4e7d7d177afa5312c38acd31661de3a9582eb52189ff190cbfa90c4ff96197f15e703fe33473abfff3471f89e18fc82ab4bb2cb239bfe68e3f13c31f905579765ec715a383584c01fffa730c1369803fff00ac642f4c3180059bd2b2c080023bdcbabfee5d7e12d85ff52f05d6b060dffd62893ffd60c1bff8b0c79ffe4c9765dcbabfc12a4b6cb50505d611ca3807)⟩)⟩
set_option maxRecDepth 100000 in
private def k22 : CertifiedGoal nine := ⟨g22,block_compact (ts:=decode 1 0x4017) (out:=[g23,g30]) (by decide +kernel) ⟨k23.valid,k30.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k2 : CertifiedGoal nine := ⟨g2,block_compact (ts:=decode 1 0x4400217) (out:=[g3,g22]) (by decide +kernel) ⟨k3.valid,k22.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k31 : CertifiedGoal nine := ⟨g31,(certified 59 0x202562c80b58b10ea0009ac405ac59056b16e9d41293586712a4b17ba495ff0055a92c5800080775004cd62a4b58b2a6b58b74ea0999ac33ce7)⟩
set_option maxRecDepth 100000 in
private def k1 : CertifiedGoal nine := ⟨g1,block_compact (ts:=decode 1 0x4400017) (out:=[g2,g31]) (by decide +kernel) ⟨k2.valid,k31.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k33 : CertifiedGoal nine := ⟨g33,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k34 : CertifiedGoal nine := ⟨g34,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k35 : CertifiedGoal nine := ⟨g35,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k36 : CertifiedGoal nine := ⟨g36,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k37 : CertifiedGoal nine := ⟨g37,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k42 : CertifiedGoal nine := ⟨g42,(fork 0x40017 ⟨(fork 0x4402237 ⟨(certified 253 0x1ae3f58e3f1ba6b95ffb3113fd3113f20ac5e85e85e849ebbe2d6335c1b4801fffeaf2cfffd8cd735ffde4c457fdc988afe415c988985e85e1e4c44c46f35f1775a27ecb9917feec44ff6c44fc82b17a1bd17a17a187f30109102e0212215c094d7f55975fd5651cb5c7eb5c7e0cc5b3f055b57c581299beab2e6faac638738fc8b113f025377d565ddf5594744fd1c1c71f871c7e0056131c4f80f07830cd3716358d65fc094db7559999a5c0bfb6eab0091006e5b37558270e71f96538fe2824fc094df755977dd5651cd3a327463668c1976eeab38f59c442200b8002b01e0f00f078559ada2e2c24fc094ded55977b5560122205cc774b815edb5565f6d5580408817008110ae633463b2177f830fb355691c39c7e45849f8129bfaab2efeaaca396df5565f7d5590738e74d1b07e847e830fb75562011005c442223b88844437),(certified 213 0x76cc6a3ead98c3082676cc617b3195c71ad98c4cae676cc6a3e8b663366310b0980049097000921ae4419266617d1b4189260212205c042442bb8702535ed565d7b558040881703e3ea57ef1f416562d8b258be2dc3812cde92fa0d59b6ab2e6daac6380662d8bfe0ab6af8b025376d56658e9702feedaac020440b9d1d1858c851fe0d3b5b55804488570009102e0012215df9497fc325cbf8015ed04b713e7707836cd371600574f49b32e4d997a7bb426b883fc34f6998b025ed00ab6cd5664769702fed9aac024401b96ccd565f3355a0704e064972fe0056badc17e1d6e2f51fa1e71a2d8e1abb34c5857571f82adba62c022284b8129be6ab2ef9aac020440b9831d13e073b73559863a5c0bfee6ab0089102e0112215ccda30632147f831fb4d5701cb39e7)⟩),(certified 307 0x140e27fd40e27fc48389ff03ee3f015ec3acd8758161cde1fe69b8b043ee1a13007ffe02adb2e2c094b6955d10e18fffa21c31fff44397fda75f93735967fccb0c7b35f8cc381fa9fa00c7b2e1dadb5659f532f65d6000b2df565810144770302996fd2cbf27b03ffd2c8ff129ed2ab0081102fb4ebf120e27fc3438a24c01fffb77cb35c7e5cc395ff049bc6efff8aa7cacb0ecc03ff6eff532fc4a764aaf69d7fb4ebf0d0e2893007ffe18397fa46627fdb980ff998e9affc918e887ff129f92ab1ce91d6872feb4397f11872ffd0ebf002b37aaf4b7e87ead7f085db4a2cc5613f0156de516020112dc094b7955d1073a3ffea25c4ffd10713feb4b97f2f8c9b698b30c9723e06dcafed0da245be98b000190ae1001215cc1b715f9dc1f436e57d6fa0b7d19f19936d7164df5c58480c0371900806e6471c1eaee22fff3e8238e316adb345991c71d0db95f014fd112df3458800481726f6a2c9bfa8b090188ee320111dc640221b848004b72b703fefa861ff894f795594711872fe230e5fc461cbf89f7d339c7e9ec395ff04abc6efff8adbd80e8801ff856e5bffe85bfa163767cacb002a9f262c00aeec390fc86dcbaec38c49cfa5165e4f9f80aa7f28b010288ee020112dc040223b8129db2ab124384ffc461cbfa90383492003fffed75fd1d597ff985ffcc30ffc25a746042fd955f671000802e31d17f8e8bf52e03fe6ce97f096687099047f0577d8aac400221b88804477)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k44 : CertifiedGoal nine := ⟨g44,(fork 0x40017 ⟨(fork 0x4402017 ⟨(certified 219 0x35c7e1b3d4afd62adf06304cd9e922c72bae362adf0915ccd9ea57e8b471e2adf5a63bf16f0991044017220880ae44192666d7d35f46be85724c8c2223b9184443770e04a6beeacbafbab28e5ae3f2d71f9b731b3d79fa22d2c5f9a63163099c4d1fe7e8ce85b24dc381299bbab2e6eeac6387b8fdb271fe1459fa7235cc27ff87327f87167fb9267e0abb998b35374ff0e64ff724cfc15fbd0ba71e77f7e86f0a7ffbd183f9b870253777565dddd594736e8c04e411fc1876bbab38e89fa3838e3f0d7b2fe0e41f3f415edaac38e23f59fa098e501800ffd67e83feaf98b01055d983b89cfd0554ddc58900c43770e3da65fc094db5d5976d756012200dcc6b4b815ecd7566aa46e7fc10fe6bab40e09c39c7e1a38fdba63f1a8e5fc2537d7565df5d59472dbaeaccad32fe295a2dfc1d7eebab20e71eb388844017),(certified 167 0x52735ffa9395ffed95f9eefdad1f5f6a97c1dc133ddfa3bf514966b13970befdaa5f0dd5cc442002b91064999fd33c17d3ea5619c93120808ee241010ddc38129adbab2eb6ead03bfa57ea5395ff529cbf988e65f77ecafd236e2f07b985f2b4e31f3099b9f54f568e3172b7c42926e1c096e7d05e837666eacb99bab18ea6385ff4d385ff0720f9fa0af6556e7d59fa769c6b3f414f57cc583b79c5ff415533716020abb30889102ee1e6498e767ffecc8e38a0cc01fffd586638349da003fff58663814c01fff83acc728a600ffff966aebfa0ab9998b176ae7eaf9c7e415c5f41e70bf15cdf0f38c27853fe2fa3bff370e04a6e6eacc35d2e05fdcdd5a072da6eacbe9bab0089006fb9fc3ae7)⟩),(certified 151 0xa2e5fd45cbf885c3bff98efdea96afe124e79fc4e37c5e85b716417dc5840008371d92bf12964babda85fed42cffd45c8ff905b59664f44f56f545cd5fe517357f8bf0beb2c280640b905db16416cc5905f3161001425c200286b905df16416dc5905f7161403205c280642b810044b7020088eeddf6efed645ffb0987fe253c975681d4972fea4b97fea85f98aa67f1c5c7e05647dea85820f6652c1e0d61003fffc5613fc41d3f6294ff15f432c7542c464b971a5ceeff862d37716440310dfd957efd95fcefdf1296cbab112e13ff112e13ffa25cbfd22e5fc9bbacb26dab2cd0fbfd497c175ec9c045b7d596120300dc240600b95b81fffa94bfe12dba30217b2eaca386765fd6533a7ff833b1469803fff076677fd6532fea9c07fcddd2ffd2cbf12d68c0d9047f059762eac400200bc47)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k45 : CertifiedGoal nine := ⟨g45,(fork 0x40017 ⟨(fork 0x4420007 ⟨(certified 225 0x56e3f2d0e5fc00acb98d74cc2aff9730bf4cc62d6fad8b002bfa745f85a126faf8b70eb5fbe12cde81966beacb9afab18e1ae3f7dbafc3728cfc155b3316521910c4857002b67a33d33d04dbbe62cd9e833d33d0298e60f61c583fe82aebe62c442242b888448970088212e00557d7c59126020abf31208806e2411005c00aad9b8b260c1fcd675fd055ccdc5910c4817221890ae00559990c6020abafb8b1208806e2411005cb39e770e3461cbf84a9ccbbafab28e5b57d597d5f5641ce3a27),(certified 171 0xb71fb71d7e04299297c69ffead31108012e41593de756afea55bec3f44ad463724e5fc56190564f43b3332fe52adf173318afb6b62c442002b85d66dff4018b9f0bfe8e3258f86ffd1a6261032dc4c2063bdf6edff4b192d7ca30803fff656f19bc4706cbc61ee5325af86ffd3a6221210dc442420b92c7c58e8803fff5777d5927bf3c2b1d2600fffd5b5f564e7f78b1d2400fffd2a6261032dc4c2063b810044b7020088ee4155ddf160469e15bbbf7ccc27ddc7e66131ccc2628dd3369fa69fa04554c668241b8cd0481720aadaf8b0234cac3110800ae4e995f33562112235c9532e8c442002b810044b7020088ee4155f5f16241011dc482021bb8702535df565d77d5947)⟩),(certified 263 0x22e5fc45cbfe43afd625389ff50d9c354600fffead69cbf846f1622007ffe1555b7169c5c7ea4e5ca30801fffb7071f94de49ffc2ba88b905ff04decc200041b80155db716461e2b09faee70ac8803fff0ee7157ffd5dce2bff02aeb6e2c880221b91004417002ba807e66750088c659670ac92007ffe1dce2afff5dce0ff02aebee2c480201b890040170800106edb75f90fdf12962fab1172fe22e5fd41cbfd0397f0bd2e5fcb1d2e7e7ffc9c8c381efff82a6cc8a33200886e0056a5cdbf80bd52e6dfca5cdbf8bfbcc9c30200802e5000205c0eb17157ff93d18703dfff0555190262201225db2b17046dc600fffe61c5cbfb5075491007ffe0abc3208cc80221b80155df316439888048971880212e3100435c35944bfc82abbbe2c8830200802e005576dc59186640110dc00ab33218c080200b94000817280010ae120012dc240023bb721f91ae97f094f17d5947)⟩)⟩
set_option maxRecDepth 100000 in
private def k43 : CertifiedGoal nine := ⟨g43,block_compact (ts:=decode 1 0x4402007) (out:=[g44,g45]) (by decide +kernel) ⟨k44.valid,k45.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k41 : CertifiedGoal nine := ⟨g41,block_compact (ts:=decode 1 0x4402217) (out:=[g42,g43]) (by decide +kernel) ⟨k42.valid,k43.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k46 : CertifiedGoal nine := ⟨g46,(fork 0x2427 ⟨(fork 0x40017 ⟨(certified 329 0x6cc25ffd984bfe1d997f3c7a03ef6522fc0d651812f1eb68296b66acbad9ab40eea84bffd5097fd4d989ff3c7b13f4fdb45f81c7230259b3189718436666acb999ab18efca4bfff4b7ff65db37f860794b2400fffc6b8cc4ffe5059f962937fc55579658b24b730fff562a7e20ad1ef0fd03dc7bfa3d10fd7d658129b99ab30ea89f035ee66ad0396d33565f4cd580448037dcfe1d738ed55f9146591985f409e83b6e6b2c042240b8084485702535f3565d7cd58e705a5ceff991f53271a971935c17ea8a36e6b2c09647d12fa0ed9b9ab2e6e6ac638d8b8fcd883c09ffeb598e2bff5acc72feae6381ffe59abafe82b8b510f598e304acb995ff598e31a7cdd658566f2ff76ae2ffddab9fea519f82aeeeb2c044223b8129bb9ab30752e057ddcd58e732d4b80710a3fc1a76b9ab80e59cf3bf292ff86b997fbc130ff0b75ccbfe5459f962937fc5557965964d704d2007ffe6290655ff0564f49ae587fc3dc7bfbbd14bddd658129b69ab32b289f035eda6ac024401b96cd3565f34d5a0704e27438fcb327386accc01fff80afb7ec8f4f139c47e10785dffdc458e1ef8b2c2b1bc4ffe26d9f973ce7d7fff778b6affeeed9f855db5658666f2ff89b67edca33f055df5658004c8170110096e2b6e3f094df4d599da9702befa6ac7399b513e063b74d59b6a5c09fee9ab84f01ce94b9b10a3fc177da9ab008890ae0011205c002242bb07),(certified 145 0x321d7f40e47fe6f904f316025e3d003fa0fd649abc975fe4bacffc18718ffe69d146679feec9e9d519989ff519861ff20a17965cdf9bfba213fe129e49ab40fb4ebfd975fb77c1478bfdb838fecd54fc1554f3161672a2ff926f1f855cf4c5bb217e1296c9aba21cdff4439bfca439dffa41cbf9febac9e8b7e4f44e7fff65db82fd0521cef817e8521c509600ffcd2b365967fc6ba7a0bf41f289fcf944fe30db62cb26f8b2c040603b8080c0372cc603ff596323ffd92bf12cb52e04ef64d58e7da75f8d3313fe2c38c7ff0907387ff85cc395ff169361fe2b05fa4f60c7f817eb74587378bdbf8b2c39d00fffaa0d8ff84a7626af69d7fb4ebf0d0e77fcb332ff6d597f27a03fe4ba9affc253f13560101205c020242bb07)⟩),(certified 247 0x7bef8db1f97cb838fc22e1c6cfffa76c7f45a27e48bc7f4853fc5553cc580155cf3164d3cc5a8cd71cfffb35c1feb232e6ffb31117fc9378fc2ae9e62c000282b800050976532fc252c5b56f7df7bef8db1fd365fc00ac68a6673f299897f0d53339f94cc14ff901bbcb2cf2fa1a050e13f0d050e144b007fe375af2cb0100902e5c45fc8ea89ffca65f894f16d58e70002bda60bfc7a261c33b6604a80cbaedab1ce36597e00563bf46bb022801ff8efd114b6cd65bb257e12ea1dfa0b7732e6b6ac638db63f5a137fc02abbcb2c9af2cb5e508d18803fff5e509fef509f912ef132200fffc55d7965810040770200806e005750017bccea001970c041575f5960211205c042242b808804b719b65fc253e669a97027d4c7396d5b565f56d5c2780e59cf3867)⟩)⟩
set_option maxRecDepth 100000 in
private def k40 : CertifiedGoal nine := ⟨g40,block_compact (ts:=decode 1 0x4400237) (out:=[g41,g46]) (by decide +kernel) ⟨k41.valid,k46.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k47 : CertifiedGoal nine := ⟨g47,(fork 0x40017 ⟨(certified 383 0xa2b027ffa8ac4ffa8ac4ff86565fc8a331bed74035c8cd3a0d8706edcd6580840817010810ae04a69d2acba74ab1cea4ac09ffea4ac4ffa92b13ff37c964acb025e9f401fd082cb255972c95631d695813ffd69589ff4cacbfb77c96c2cb25b2b2c044025b81299e4ab32d4b813f3c95639cb5a4ab2de92ae13c072ce79d46b2fea3597f51acbf8082b22b5905ff09756dc58082bc84588e1f7fc8c9594fc4fd337160210215f626ec1464007fffb1376034800fffe64dd987ff98eecaff882b24572cdfc427f5b317b24dd8aa32003fffd926ec11a4007ffeb24dd8212800fffd647762dffc5fb8fc82b247cb2d72cdfd9c3fcb2c53f33317b59d95ffd93760693007ffe3b1dd806a003fffd8eecaffdded9f82b244d3edcb37f10d7dccc580840817010810ae04a69f2acba7cab28eab597f55acbfaad65feae82ffe00ac24e27c0eb37831cd3717b33d95ff0b1b7007ff815c9f7a992ff5325f93e8093891ff06eed331604a65b2acb96cab18e23ab3bfe2315917ffed45facd597fd81e3f1307843ffc0ad34e37cb3ccfa03f402376698b0e68f62dffcabcd17fc0ab6e98b0088212e04a67b2acdba3021e7b2aca39874606c823f82eeb595671d13f4750d627fd43589ff0c6b2fe00560759bc0759bc30cd6d1611c9c7f662a7e15c9f64fa073b724581299d8ab2e762ac024040b96b31565bcc558e748eb3597f59acbff6a2ffa117e185a27e0acdeabd2db85f1fab5fc2576d88b002adbe22c042025b81299f8ab2e7e2aca396b715669d1810ef715641ce39da1c26411fc15f768ab1008086f29e43a67),(certified 181 0x28b13fe21645ffe5efcbdf256922c094ac855d2597fa4b2ff2f7d4589ff10e3835fff2d65987ff137aa1fe2b59631458a5ff2cb1cbd0659df1976e565b7407fccd4d7fe129790ab1ce34b13fe34b13fe5f2f9e9f74faca73e8f43aab31164adc45b870252b6156225805fff1a589ff2f96597f168e47fd399661ffc05732c618589f0dc37e50db2e2cedcacb002ab7262c00aadd28b5e8f9f80556f945848004b7090008ee120010dd6d8fd6d90ffc258746042bd8559479963f9963f2f8d2c4ff8b99661ffc02b99634c3141ff286db7ca2c3d80ffe4325ff094bb055a970bfe34b13fe5f1a589ffb4b2fe9c87e4ce9affc252fc156200011dc400021ba67)⟩)⟩
set_option maxRecDepth 100000 in
private def k39 : CertifiedGoal nine := ⟨g39,block_compact (ts:=decode 1 0x4017) (out:=[g40,g47]) (by decide +kernel) ⟨k40.valid,k47.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k50 : CertifiedGoal nine := ⟨g50,(fork 0x40017 ⟨(fork 0x4402017 ⟨(certified 339 0x2a71f88f3266bb2c9baecb1208806e2411005c7652fc96b408a865d7d7594715b8fd5b8fcfedd6fdb45f82db75d962d7ef9299baeb2e6ebac638f875f9b13c1bffde4ca1ffae65b97fdc98aaffcb2a7e82b830f3996e33b19bf9d87223ff32dc63c79aecb26b2dcaffdd8a9fed8a9f90568f476337ffbea3d0fbdd765840840373725630191803fffab99d8c1244007fff793075ff7a54bff9654fd0577bf41ac6303f260e624b8c8cff9d87223ff260e650f99acb2cde164401fffae64ac60864800fffdb92b184ffeec1cfc382f23fe0aef7eb2fa24cb3e0bc1f97d15fdcd6594d048172208086e09ae3f253775d65ddd7594732e8c01c823f82fed75d671d13f47094e57ffb657e020aaaeecb06ed09fa0aaadacb0105557d65888084771101086e560b9fb2b24fc82aeebb2d71cdff4fb0c8ffd5639fe28f5d5ff055dcd65888084371fb2bf2536d5d664669702fedabac024401b96cd5d65f3575a0704e3ee57e5a2c9fb4c24fc82aeebb2d0f167ffb66f0cd6200fffef264fcb9d73ebfffab427e0abb9acb0dde13f055ddd6596af0ebffedabc3358803fff599d70ae92007ffe587ae7d7fff9884fc1576d596cb20bffe68c9fb9058ebf82bcbeb2fb48427f77a207beacb220988ee441310dc882023b910404371a5397f135c7e4a6fabacbbeaeb28e66e97027dbabacdba3021fbabac839c73268c6c823f82bfb55d62011005eb388844017),(certified 147 0xa0e57fd41cd7ff96ebf3b7adb945f8279e60d0735ff92fba055932eb6bad0394872bffb8ebf521cbf9335d963b1d7e4b55fa2e835666bacb99aeb18e11872bffd2b7fc0415aafd7edb57feb9583ed5dd960dda13f415ec8718931ccbfda539709bab6b2c0415aafd3be8efbd72b07babeb2c442423b888484370b5c735ffd5699fe5699f9055d7765b154dc7ff9921c661ffeab1cff3884ff5584fd057f66b1df534e17d0fbfb66d55400ffc738e3fcefa50fadacb1109086e3ee52ff929b9aeb30ed2e057dcd75a072da6bacbe9aeb0089006fb9fc3ae7)⟩),(certified 299 0x56cbf89b0effead97f20bb62c82d98b20be62f53987012e3a05564aeba763f1361dffe9d83fcd5b357f95b29f9afaad9abfcad9abfc7985dd96416d6598cfd0cfd51b673fa36ce7ea36ce7e39c2facb140188ee280310dcbe5fdd22feca75f929e4aeb40ea765ff2197ea765fc15b380bffe3b63f07b63f20af21966432c136aed8b1679c01fff5db1fddcc9f82b233b2e519d97065ab662c1de72dffd76c7e2f36cfcaf21963219609f57cc5ea730edb39bfc2b670630600fffd76a22ff9055dd6c5ac98e6ff067393d96e3007ffe2b39c18cb1803fff2ce737fde6d9f895e5f7ffc55dccc5b639c343d1803fff077383592e3007ffe2bb9c18cb1803fff2ee737fe28d9f899e11d1007ffe2aeda62eed4cfc2bb9c18c1803fff61a39f82aefa62cc80623bea730edb75f84a5b2bac47613ffa3b37f88ec4ffd2d97f266bb2c9baecb0101806e59193735962103205c99bacb3abeee425f0bbe977d116ddd658080c03726dab2c9beacb020188ee040310dc280023b8500043729703ffb0e97ff6e17fb70bf259746042f65759471bb2ff69595ff1bb2fe3765fc1b39bfd6ce3f5cc49f90563765e7fc37653f2972df8bd9bc2f66f1fb7d76593ce0ff00acae0bf5cfd36ece7e216f9acb6e98e55d1003fff00aff1960ab82fc2ae0bf11f7b565a3dd8fd7738fc0557f56589014477120188ee240310dc30e03ffb2e97fc43f7c94ec5758dd97fb1fbe3765fcbd8fed2b2fe8e17fed930ffc76197f253f15d7d9c400200bc47)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k51 : CertifiedGoal nine := ⟨g51,(fork 0x40017 ⟨(certified 211 0x50e3f2e63f0200c8e3010800ae4154c632a17e4a48cbaeeeb28e2971fad997f0234c82b00feec2a2fc45c48ffe3d1576d765b6e17edb85f92c809c0cb9aeeb18e36557e040191c63120015c82a98c8f30320f1cffe1055d7765890440371208802e0054d99abd09ae73f02a946066f047ff9cb49f5fd055d6d6584004817080090ae00560f40f40cef33adc6303d023b86020abafacb1208806e2411005c882023b910404371a3997f7652fc94f19a746043b19472dabbacbeaeeb20e71d13f47),(certified 227 0x5b2fe34c7e2d97f5a388ffca347097ffb74c7fdd31fda140fff482f0612007ffe1555db16b25397f2ce3803ffe3a63fab153f213cf4fff85556cc59724c5bff84df6367ffe3a63f293c93ff85557cc5ea730e07a5b09ff885320aaa3204c0ca3871fff5d8e0ffbb970ff20abaed8b2200806e4401005c0e32d84ffc055e19046dd4728c391803fff0ea383323007ffe1d470e3ffeba8e6ff6e8e0ff223cf4fff855d6cc5800048570000912e676c7e02abbe62c873031c7157ffd1eb87f81575f316440100dc880200bea730eddfbe12962eeb16cbfbefdf5d8fe932fe176ec222600fffdddb1f9056bb36febb36fe5d88fcbabb36fe5d9b7f20b3198d36e576ffb6e537f17d36e576ff8e33cc080200b88fb1f80a9b3228c400242b80155e6634031c17e0c705f87f70c080200b850004770a00086e5c87e47697fddfbfbbf7c94f1775947)⟩)⟩
set_option maxRecDepth 100000 in
private def k49 : CertifiedGoal nine := ⟨g49,block_compact (ts:=decode 1 0x4402007) (out:=[g50,g51]) (by decide +kernel) ⟨k50.valid,k51.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k52 : CertifiedGoal nine := ⟨g52,(certified 177 0x22c4ff881917ff11627fc2e3f3a873eda0e56ad8b36beaa1cfb68555a662cf3aa873eda1356698b307a5187076b74c5ea730ef1c13b1f929582eb11627fe8b2fe22c4ffa965fd466e5fd66e3f772c7e4158cb194b1b7f8a59df0b86fc2e329677c7ede5d96333706b09803fffa32dcbf80557a565838cb06d2007ffeb2dc7e02abf2b2c080025b81000477170bfcce90ffd506bf252f05d651d4acbfd322fd4acbf96b1f91e64cd7659375d96241000dc482000b8b975f929a72eb2e9cbaca3ad597f155877ff5ab2fe5f258bb2c653afc978f40cb2c5d65cb1758c751acbfe422fdb58fe6f92c5d964b256592d9596441011dc882021b821fbe4a678baccba3021e78baca396b45d65bd17590738e89fa3867)⟩
set_option maxRecDepth 100000 in
private def k48 : CertifiedGoal nine := ⟨g48,block_compact (ts:=decode 1 0x4017) (out:=[g49,g52]) (by decide +kernel) ⟨k49.valid,k52.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k38 : CertifiedGoal nine := ⟨g38,block_compact (ts:=decode 1 0x4400217) (out:=[g39,g48]) (by decide +kernel) ⟨k39.valid,k48.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k57 : CertifiedGoal nine := ⟨g57,(fork 0x4402237 ⟨(fork 0x4422217 ⟨(certified 127 0xd668c0b20c3fe0cfe85559d21c6cc12bfe0c336d5599b325c0beedaab012b2e07fc959703fe129adaab018110ae0102205ceda4b815db35561ab8d5fff8b26ffc5937fc2f03fcd34b80ffc12999aab2e66aad038270aae3f8b0f3f1b5c7e25873a5f105602ab73556619a5d8e4b04fda6aaea38e748e56dd5596b8fc65b90ffc65b90ffc65b8fc75b8fc1299baab04efba597ffbee987fff74bf83093f04b07a3c41583d184cd2e245bbaab1008806e05ed63f04b34385e8e90e05d6daaaccd0e99a30b90bbfc1f766aab48e201110dc442223b807),(certified 283 0x1a3f7f47eff5a2fc1907897ff00abaf68bd5e543ffa320784ffcd44f0ff055cdb459782e7ed48f3f055ddb4580051097000a21af9b4687ff4641e39ffed15c3fed15cff303c3ff306cfc2aed9a2c00ad696821ef9a2c002484b800490d702505fd56557f558070a397f1472fff72bf5d35caffad159ebf93bc2ff8156cdd161e921c4ffacb3cff3654fc0ab6ee8b0890106e26b8fc25217d56585f55a272a6faacabbeab29afaacaebeab08bc7e22f1fa8e3cfcd078bfc129abeab2eafaad43ac720e71d13807e8e5a1755992e9702bf0baaeb3956dd5653375595cdd56a73849fffa7390ffe931cbfcc64397f3569c0ff82534dd565d375580c080376ce81c139ee91826460933775595ddd560eb8fd68e43ff2d1c7e4f717f82535dd56b1c839a6460436d75583ce3f139cbfacc707f936d5964df56584c8081734d703fe094cd7559735d5681c1387b8fcace3f5ac1cbf8259bd1ea0ac013dbaeab399a30b2e997f065dabaac422200b880440371008802f59c0388844017)⟩),(certified 279 0xb3efd9f7c24e77fc6872fe4da5c5937971621c8c3260ca33000a10ae0014225c8632c4cae3000a20ae0014425c9b6b8b26fae2c002482b8004909710e002112dc09417b55955ed5601d17eff542fc26e77fc4fbe4b334592dcd1621c09485b559923a5c0bf0b6ab0009102e54db559576d56535b5595d6d56050997c676947b4913bd23d911d644716adb4c5937d3160301215c020242b80404897224ca3326dae2c9beb8bf8e012100dc024200b800804b73667603ff04a6adaacbab6ab0189102e0312215c022440b804488570009102e01c002442b9684d565e13559672ad9aaca666ab2b99aad4d7093fff4d721ff936e6ff26e6b2c9b6acb26fab2fe380484037377b03fe6d1ecf3ff84a699aacba66ab0181006ed9d038273a464b8b983eff06d9b9aacaee6ab059b8fc9dec0ff93bd81ff094d735580c488570089102e56d355862dc074801fff84d7003ffe0bc7e177b97f69669f89593c8ff8aa7cacb34af603ff04a669aacb9a6ab40e09c2ab8fd7b98fc6d71f89698e9759192e030b74d5663b464c6428ff067da9aac062042bc2780e59c039e7)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k58 : CertifiedGoal nine := ⟨g58,(fork 0x4402007 ⟨(certified 381 0x2cfbe21710ffe21716ffe24b97f230ccf7ef9f48d72bbfe1ae0f0a960cfa59e03e86b83fa61623633220818ee441030dc8632c4cccfa1569c667d0cf71888484771109086e110220dc345cd7fe2505b756556dd5807525cbfa92e5fc44b8b7ff112e27fcd57e9bd30fd23eec871feb9f36fa3759b68b355fa6f4deaafd57a2e16f8ad6eda2c880225b812909bab2c26eafc3953375655cdd594d3756574dd5a9ce127ffc765caff8ecb81ff228cd3ce3009e309ee184c80817319ce17e478f491e6467395f0305733a339cafde479d2479919ce57c0cd90cc67385f91e3d2479919ce57e8e8e071b373161300425c260086b91265199d64798c7d026dc61320205c264042b800804b7001008ee5d87257ff9bb0e07fc253537565d4dd580c480370189002e011200df73f8700eb9da3f7d17ef8c71f90c658995c6661111dccc2221b936d71665d0ba2e83f6fae2c882201b910440172d7ef89417dd5955f75601c28e5ffee57e28e5fcc5ea8fd0c8658616d9a2cf3a19d05edf345d27025217756653a5c0af0bbab44e54ddd595777566d91810cd7756575dd5845e3f08bc5fe591986f06bfc37835fe13a72e027173cfe3bdb9acb2200996e61bc608dc3266eb2c9bbacb101088ee202110dc9b6acb26fab2fe380c840170990102e734470ad38c28c265f19cd11c2b3c613dbb98b3cd63ead1f158e3158e245b698b26fa62c060242b80c048970980212e1300435c8933b9a39adcb971b21f65c4bc66571936d7164df5c5fc70190802e1320205c264042b800804b7001008ee507841fff341e2ff094d5dd59757756a1d6390738e89c03f4731ad2e0264187fc1c742bab30c8c5d8257fc18666bab35d92e057735d5a9ae127ffe94715ff8d8e07fc9bbacb26dab2cc805b7d597f1c064200b9469c95ffe68d381ff094d35d5974d756030200ddb3a072bbaeacb5c7e1a385ff1a38fc9ce2ff24c729ff84a6baead63a0a82ffe1dec43fff0fdfbb4cbfae6997f04b5a3032301059abab3da2580b9047f065e6aead0388044017ace01c442200bc47),(certified 293 0x45cbf95f7c4872fe5bb8fe74a72fe02abb6e2cb3dc7f8aa61fe02ab66e2c8e2e3f0155f3716441031dc882061b945a67e02acccbb5a737f80aadbb8b36b172fe02abeee2c882023b9104043710e6dc2fc4a0bbeacaaefab00e1272fe221c4ff888713fe00556db458015f53a2fc5a11efb68bd0eeca5f84a42beacb0afab44e54d7d59575f565357d595d5f561ee3f0ec394ffc0b9b9c1c7ffc1536600557984c8081702f6e702c3007ffe0acbce34e279851b6b62c3d68c2258801fff82bd9ae3b463979c69c4f31376ccc587a6d9f82b2f38c4e279855b6e62c260084b84c010d70ed2308fff0557d7c587ad48c73ffc15d9d719a4f18a9e387bbe6e2c3d46cfc155f77161320205c264042b800804b7001008ee6e717f9b30e53ff094d57d59755f56a1d6390738e89c03f47)⟩)⟩
set_option maxRecDepth 100000 in
private def k56 : CertifiedGoal nine := ⟨g56,block_compact (ts:=decode 1 0x4402217) (out:=[g57,g58]) (by decide +kernel) ⟨k57.valid,k58.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k59 : CertifiedGoal nine := ⟨g59,(fork 0x2427 ⟨(certified 317 0x15f7e81caffcdf126627fc9a798b02505b356556cd5807d975fd10e57fdbbe226645ffcf4fab56e9f7b1cfbde89169d22c096b408a13356584cd5f872a666acab99ab29a66acae99ab535c24fff82f38ffe3b3301ff982f18df4178c2eb5e5965dd18cdfff3774603ff094d4cd59753356031200dc062400b80448037dcfe1c03ae7b3efd9f7dbbe2b997f269e62c99698b267a62c002282b8004509702505f35654180745fbfd50bf13ef85439c3ffcc6d3d6df421b2c9164cf245d87025217356643513e06b85cd59672a6e6acabb9ab34c8c0866b9ab2bae6ac27071f984f18278c22b5e5964cd9658008403726d8b2c9be2cb009080ee012100dcadc64afff6e0e3f094d5cd597573560310205c062042bc2780e59c039e72d0a6acbc29ab0008902e55b4d594cd35666cc9702fb9a6ad4d7093ffe0bce3ffd268713fe62bf57381bfae7133fc0178c0bc636d9b2cb26d8b2c9be2cb009080ee012100dcab58c66fff9b318c07fe129a69ab32352e057d34d580c080376ce81c139ce919b183eff0639ba6acaee9ab0b370bfeb371f929c607fc9bb19e7ff096da97005ad74d580c4085784e56d4d5965b8d3ffc179c7ff0f72ebffe1a58e7e0aafe2cb3487180ffc1299a9ab2e6a6ad03827155c87ff55c7eb0e197f1b5c7e258ba97c41580a2dd4d59aca5c2e2147f832ed53560311215c022240b804448570008902e01c002242bb07),(certified 111 0xf7df7bef97e9d8fc00aae798b02505db565576d58072befd1d97f9bf4765fc00ac901f73a45887ef84a42b6acb0adab2ce54d6d59575b565356d595d5b562ef623ff0cb073f0570347043cc0f9034710b779659a5c607fcd9d19e7ff094d56d59755b560310205c062042bc2780e59c039e7)⟩)⟩
set_option maxRecDepth 100000 in
private def k55 : CertifiedGoal nine := ⟨g55,block_compact (ts:=decode 1 0x4400237) (out:=[g56,g59]) (by decide +kernel) ⟨k56.valid,k59.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k60 : CertifiedGoal nine := ⟨g60,(fork 0x4400237 ⟨(certified 343 0x2ab13fe2ab13fe5f175c7f24127f24127e0576965c14d4fd160d5cbfaaf38feb16c5ff0575565c512ca5fe1ae96e8b110810aea3572fe9ee63f02ae9da2db35c3562007fff466b8e7ff2cd2c3fc1572cd160056c3f4c3f420f3cd160010425c002086b812827cab2a9f2ac03886b13fe21ac4ffcdf3c8458061cb82b93b1164cec45887ef84a50b2ac43589ff10d627fd46b2ff44ac4ff937c5964e607fc5eca7ffb4c87fe2595a5c09dc2cab44e54b655953d9566191810cb595653d655ad62c27fe9c597fbbefd2b2b217ff994fd0f732be1cd313e5a38c172cf5659b5c5fe4bec7e1296acab55973dffd59160d0800fffc1ca613ff559d89ff55d989ff2e532fe17d9489003fff8a20bff894f5655a8758e41ce3a2700fd1c55627fc55627fc55627fcedd161d18a0ff943985f9165f2f97301ffc854bfe2594830ff83b7422ad4b85ff15589ff15589ffaab2fe5f2fa721f933a5fc4a7c22ae53953b15652cc5599a325c0be798abfc478ffff88f1ffd6fbf4cd62bff0e6b00bffcd5ec0ff8252d3156ab6cebffd5d586bffc1ccc8ffd5d591ff0ee602fff0bcc0ff9b6c07fe5db19ff8966d1810bd31560300205ea38e748e52dc5594f7156a45cc3ffac35867ff13efac358affd61acbffedabfc1296b8ab58e41ca768abfc459fffe22cffd6fbff888ff3718dfe694e07fc129668ab039acbfd246b3affe10eb3bfe99701ff265c0ffcc97307ff894f34558e748ea6e57fd4dcaff89f7ffa92ffd4d65fd6bf7c2583d1d0a7004b5ba2ace7459ff874397f0bac18fffab7041fff2b703fff4e97fc4a76a2ac422021b880404771008086f29c03c87),(certified 151 0x85819fff10b22fff2f7c49627fc99c98b269e62c99698b267a62c002082b800410970010096e04a09d2acaa74ab00e225819fff112c8bff97cbe19eac7e4154ba11604a5092ac44b033ffe225917ff52589ff2f8acb723fe58eacc3ffa7ab1fd10387f86b372fe2bb7458a4b0889803ff16acb326d600ffca5ab3be4e67c2cb07a03fe5f346a21ffc4a7092acb3952c95654f25594b495653d255fe22fe99ac33ffadf7c4eb18ffe1858e7e0aadcacb3438c0ff8252d4957f88bffc45f9bab054600fffc21d63cfffabab2fe8f407fc6e3273fff038e67fe253d49560310205c062042bc2780e59c039e7)⟩)⟩
set_option maxRecDepth 100000 in
private def k54 : CertifiedGoal nine := ⟨g54,block_compact (ts:=decode 1 0x4017) (out:=[g55,g60]) (by decide +kernel) ⟨k55.valid,k60.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k61 : CertifiedGoal nine := ⟨g61,(fork 0x4017 ⟨(fork 0x4402007 ⟨(fork 0x4402017 ⟨(certified 383 0xafbe22e5fc538fc81325cca132208806e4411005c823369fbe7d0106433ae8ae82df8c002242b8004489721cc99b98b26ee62c882201b9104401726da62c9be98b330888ee661110df5398702505f5d65498076cbafc49cbf89397f32e9efdec73ef7a1c573284e939c0d1cba0e5c7d8e7def44ec86617d3dfa17d0e7e877f8c220241b9976488fd8e7c7bd0f2cdcc5937731749cd47ec911d47e913c710edb4c5937d316440112dc880223b98778e04a42ebacc874b815e175d689ca9baeb2aeebaccb230219aebacaebaeb07b8fc7b8bfcc178c0bc6114f3266bb2c9baecb0090806e0121005cc178c11946759c7b5238445e73f10b9193735961101205c220242b982f182370c99bacb26eeb2c024201b8048401726dab2c9beacb109088ee212110dc404023b880804372e7083ffe6e717f89ee2ff253575d65d5d75a8758e41ce3a2700fd1cb42aeb2f0abaeb3956d5d653357599ab25c0bee6aeb5253867ffa638a31007ffe234e07fcd6b899feb5c4cff2efabbe8b166bb2c9baecb0090806e645f6143fe2fb003fc8f0e5df464e464dcd65844048173b538cdf6a719bc177d126cdd659377596012100dc9b6acb26fab2c424223b88484437101008ee202010dcab0e4afff3561c0ff8663983ffc94d3575974d5d6030200ddb3a0704e53757595dd5d67f52ffea52fffd4afc9ae2ff26a729ff88db8fc94d7575ac720e56d57596538d3ffc38e3f0e72ebffe0e41f3f4155f5d9643c6ff80557cd65b78a4fc02bb738e6d8e136c70e77b565871239f82abfab2c404223b880804771010086e696e07fc238e3f253355d65cd575a0704e2a390ffd77efaf6b1f84d717f92c5e8f748c025b755d6633460b9047f05fdaabac422200b880440371008802f59c0388844017),(certified 105 0x7bef89b16ffe26c43ff89d97f204cc6fadbf771d6031846439ea730e04a0b6bacaadaeb00ea765fc4762dffd4ecbf88ec4ff9b0fd2587eedb9f22fa23c13361fa4e965fbaaf6dcff6bac8be8d508cd87e92c3f76dcf845f4498e661de3812fba05509aeb2c26bafc395335d655cd7594d35d6574d75877b2bff4c7146200fffc77b03fe777d67b77d09a799e2fd19eddf42a9466cf6efa0cdc3101008ee202010dcbb992bffcddcc0ff8663983ffc94d4d7597535d6031200dc062400b80448037dcfe1c03ae7)⟩),(certified 205 0x1f7ef8b65fc4ccbf810a641554658c872fe2dc397f015a731dfb3a19e863f0cddb1fc9279f80aaef98bd4e61c09417775955ddd601c23313fe20e5fc46627fc083320af21517e63d09f518015786005577cc598778eca85f84a42bbacb0aeeb44e54d7759575dd653577595d5dd60d71f8ee653ff010553186a2b9f82b4db8c53f42258e1c5b3002abcc404023b880804373638bfcd9cca7fe26b8bfc94d57759755dd6a1d6390738e89c03f47)⟩),(certified 279 0x4589ffa2cbf88b13fe2565fc9b2d8b204c973284c882001b91040017089000ee4da4c59379317a9c823385fbb7d01064334be84be83df8cf38004089721cc99b98b26ee62c882001b9104001726da62c9be98b330808ee661010df538448007730e04a09cbacaa72eb00e22b13fe221917ff11589ff97be27398ffb958fc82a9cb62c00aa7498b1b9cc7e0553e4c598778e2e5d7e4a508bac45627fe8acbfa9597f97beda39bfe868e42fff15a39d5fff8acf3fce2b2ff6853fd05652b3be52b1b7f84e1bf2959df14acef8ff9cbb2c5e383fc9c71464801fff95929c5231803fff015a768cace7f54ac98ff86e0bfa32b39fa748cace7e51e74acba2cf3f8e563f1598e757ffe4b3cfea71c3fc15a4fd24fd13705f93705f89b82fc6acf9596116011dc22c021b9385ff2f7cd1d35ffdc9afc94e1175a272a58baca9e2eb2968baca7a2eb1dacbfd2b59bfc76b2fe1758c7ff6c6b70921803fff596dcbf84155e5d965641e7bffa32b6e27fc02abd2b2c1eed60a9003fff595b72feca473f0557e565888804b7111008effb4aff04a5a8bad57b3dfff5a2ffb517fda8bfab2b2fece17f99ca48803ffff642ffffa6bf253d45d6a1d6390738e89c03f47)⟩)⟩
set_option maxRecDepth 100000 in
private def k53 : CertifiedGoal nine := ⟨g53,block_compact (ts:=decode 1 0x4400217) (out:=[g54,g61]) (by decide +kernel) ⟨k54.valid,k61.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k64 : CertifiedGoal nine := ⟨g64,(fork 0x4402217 ⟨(certified 367 0xb402ab2f00aac440223b86ecf8fff88ec91fff6ec1fe2f66ffb1fbe13f7f6c57e128ad2ab08f60863007fffb4cb3ffda647fb77db98dfe63f7c128992ab50f619ffe87b0d7ff857b0dbfff43d97ffa45fad7ef8964749702f2e4aaff19e3fffe33c7fffc678ffe07d8c7ff1798dfe6ce607fc129292ab3134b813e525560300205ea38e748ea4b95ff11ecbfd2762bff6efd2765fcc7ef825136556a6e7bff15ecbfd0f61afff0af61b7ffe87b2ff23f7c128bb2ab522e61ffd63b0cffea45cc3ffac762bff58ecbffedabfc1292b2ab1080802fd9d4a723ffd6cb3ffeb647ff5b23ffad97f23f7c128b62abfc659fffe32cffff1967fe07d8c7ff1798dfe694e07fc129262ab2c98aac73a475372bfea6e57fffa91cfffff525ffa1ecbfad7ef84b0c74bd0a700554b8aacb4a2ab1080886e200111dc400221b8880447700e7b21f643a6177f06f82daaca426ab3b692e05761355a96e08d6400fffe9270cfff4938affd6fbe9971bfcd9cc0ff825304d56749a5c0af826ab0018102e0030215cb3954cd5674c2b1cc1f7f830d34d5676c2b0ed227c16e6a6ab7ca17fff942ffe7738ffff2cbf1d1ccbf825d5a5f2456092d535580c4081784e59c039e73990e664666460700aff84fc85d5660e460e4601c20fe0fb61755ec3ad3ffd6993dbffeb4c867ff092e52fff0d0e52fffd9fbe492e53ff0965896fc991a646038b05d562231005eb395a1557f948fffc959fffe4a3fd32e37fadf7d6fbe6d2e07fc253215565c85559673cf4dc1fea6e57fffa92ffd1397f16bf7c4b374bd0a7004d6c2aacb60aab1118886e221111dcecc8c5c1f7f82dd33556534d55be50bfffca17ff169cdfe1587017ff8465c07fe3a2e47fc2595d1e48ac11da9aab0180102e39ca66aab7dd2cbfffee965ffe5373bfe07d9bfc65b8fc12e98574c4b0b92e0ded35558e774a17ff529cbf834e0a9003fff37b063ffe04b4dfb6c2bb625f8fd08566aaac402223b8884447700e221110dc440223b867),(fork 0x4402007 ⟨(certified 193 0x20713fe20713fe4493459324d16087ef894805d5988d13e063805d5c47121cbf890e5fe81c8ff905b596607d0c975890e3f7ffa6162438fdff1da17d6585c08817242b62c90998b242e62c260084b84c010d7018108ef37e6f84fdf21fbe25149756a4e7bff1a1cbfed3afe88723fe1a1ceff98fdf34392fe128acbab11872fe230e5fe921cdff490e2bff6f637fad6597f7eaafc4b52301d262ead51cf7fe2b0e5fe861cbfd0c38affe861cbfae6597f04a2e2eac661cbf8cc397fa461cdff48c38affd7b2cbf9b5c5fe2738bfc4a4a2eacb28bab1080806e2101005fb38800401788e01ca09bab2aa6eac039b646d91855008ff83ec177566a4603b215d595857574c707f893709ffd25cc85fff49b8affd7b2cbf9b5c5fe29e63f12982bab2e0aeac446201b888c4017ace5535d59db8ac523043a6aeaca6abab41505ffe74cc31fffc3f7e7438fc75b8fc12eae8f6856025b55756211100dc402201bd6700e2211005e23867),(certified 203 0x13627fc4d89ffa6cbf9bdf4041c32ff83296cd1673400ca4cd16440111dc00aaf668b26d9a2c880201bb2997e12802faba0e33ffa0e33ff1b63fa6cbfa8a3cfcb1d0e7e7ffc9c8f607bffe0a9b3228c8c0221b8015a8736fe01aa1cdbf9439b7f1737993864001005c0a0040b83ac1c4efffd9998717b592600fffc9e8f6058c600fffc158d005edad8b3a472fdbf4014573120090aed9583810e3007ffe015abd82cf3011ed998b357aa4713fdbf401c643120090ae9d583810e3007ffe0155b7316632397edfa002cb373162401215c260084b84c010d70c3967a4bffe0aafaf8b317a135c63f113f87524c800200b83cc1c362007ffe0155f37167f90b7e2c3fe9ae33f2153f8b78cc8c0221b80155f771662f4a6b8c0bd0bb71900040170280102e0500215c420025b8840047741fbe46b25fc25145f5601ca0afab2aabeac03867)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k65 : CertifiedGoal nine := ⟨g65,(certified 263 0x14997fa4cbfcbdf225922c33b63f20aad648b265922c000282bb77ef84a00b6aeb633ffad8cffcbb18fff4997f09f63f01597452b337fa95897fa665fa9599bfca56167fc96dde596677d17417613f282ec2685803ff1aad7965804050578dfbe46325fc25145b5601ca0adab2aab6ac03867a6cbf885645ffcbe19db1f90568f40cca49160252013565804d5b07a763fa6c73ff84ec79ffe41796597cbe83f7c2514935763f7ec7ef8bd8c7ffa3b23fe1bb3bfe13f7cdd92fe128ac9abda65fd27618fff27b18fff49d8affdb98dfe63f7c128989abeb65fd0f619ffca3d8c1fffa1ec57ff43d97f91fbeb5fbe25171357f8cbfa47b0cffeb7dfa47b15ff8bcc6ff3438c0ff8252513565944d580c04817018090ae0101205c020242bb0700e504cd5955335601cd3234c8ca177f06982e6aca429ab2b0a6ad4b7046b2007fff493867ff169c63ffd24e2bff4cb8dfe687181ff04a60a6acb829ab0018902e0031215c002240b954d35674c2bdd07dfe0bb4d4d594d5356f942ffe7738ffff2b7ffe597e3b3197f04bb54be48ac125aa9ab0188902e0111205c002240b807000890aec1c3380004857)⟩
set_option maxRecDepth 100000 in
private def k63 : CertifiedGoal nine := ⟨g63,block_compact (ts:=decode 1 0x4400237) (out:=[g64,g65]) (by decide +kernel) ⟨k64.valid,k65.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k66 : CertifiedGoal nine := ⟨g66,(fork 0x4402007 ⟨(certified 227 0x12627fc42322ffe24c4ff8da38ffba63f20aa4ad8b11d31f83d31f90569da5fa73e84f92662c474c7e0f4c7e415a4fd1cfa0fe4b98b30ef1c2e5d7e4a402bacb00aeb88e2665fe931cffe2665fcc4cc7eff84cca7ea6631331fbfe1331fbfe4542eecb334cce7ece9a6673f10616d659da6673fb4cce7eb4cce7e29c2facb118108ee230210de5efcbdf8dfbeb975f928a4aeb5073dffdb31f8d997fa3323fe1b33bfe83f7cd992feca85f928acaeb11ccbfd26618fff11ccbfd2662bff6d637f84fdf087ef92898aeb5273dffd0e66ff6e63fa1cc57ff43997f31fbe6cfdf251715d633997fa47337f8ce65fe91cc57fe2eb1bfff695fe0949457596515d6210100dc420200bf671000802f11c0394135d6554d7580732c8cb230b0e2ff83bc175d652157595855d7d728ffa45cdfe34b97fa45c57fe9871bfff695fe7edabfc94c157597055d6223100dc446200bd672a9abaca9aaeb29aabad3a4619fffa10bfff42dffe855ffdc2fcf855f92eda3bb23021b555d6211100dc402201bd6700e2211005e23867),(certified 161 0x8b13ff4597f11627fcea63029865ff06126b62cea63029865ff06126662cea6300a6197fc1949b98b30ef1c2d6989ff6e98ffba63f20aadad8b25cc880201b88e98fc4155b33165219100403711d31f882ab6e62c99b98b2200806e61de3aa117e12802eeba98cffc658fea60ffa2cbf85db30889803fff774c7e415accdbfaccdbf96623faaccdbf9666dfc7ecc665d32a176ffb2a137e8f4ca85dbfe38cf32000802e23cc7e02a6cc8a3010090ae005579997402dc17e0b705f88370c800200b90400477f4e5c1f91d25fd508bf25145dd601ca0aeeb2aabbac03867)⟩)⟩
set_option maxRecDepth 100000 in
private def k62 : CertifiedGoal nine := ⟨g62,block_compact (ts:=decode 1 0x4400217) (out:=[g63,g66]) (by decide +kernel) ⟨k63.valid,k66.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k67 : CertifiedGoal nine := ⟨g67,(fork 0x4400217 ⟨(certified 379 0x21645ffc00aa4008b004a4002acb000ab4ce24b13fe3160dffe5ef832c79ffe5863bff1bf7c128290ab5073dffd12cc5ffe5f1658f3ffe89627fd07ef825056156232c4ffd24b317ffcdf2658f3ffdb0c77fc27ef82504c156a4e7bff5272bfeddfed94bff432c4ffbb257e1282e0ab199627fe919662fff13ef89f7c5c3141fff02521415661a5c08f0a0ab108008ee210010dc400023b880004374ce01c42c0a4007fff49639ffc3563cfff97beb463bff1bf7c128824ab59633ff59633ff16b18ffeb2c1ff4965fe37ef82515495601d5b3dffd2c9edfffa590cffe199183ffe5590dbfff1bf7c9992fe12cb232c8c2c2c7f8399059562256144800fffe8958aa3007ffe51ac79ffe18c63bff37e6f84fdf09448455a939effd49cafff6ca5ffa0d627fc764afc4a2c22ac486b00bfff486b317ff89f7d318c507ffc04a4822ace8d2e04f90455888c04771118086f29d47661ffed2b0cffe6d631ffe89584ffc34ace1ffe13f7cdd92fe128a98ab50e661fff55167fe0758c7ffa19642fff3659dff31fbe0972a2b0b841fc16ca68ab52e661ffd4b9877ff5372bfea6e57fc359604fff025d28ac172304b26a2ad6d9877ff5a5caff89f7d68d67c7ffd6732fe04ba34bdd9180969545588440477100808ef29c03c874ce19ca009ab28a26ac0399a466918c2efe0d3414d586730c8c3230c8c32306163fc2a600bab2900aacac02ab1a0e27fe90398bffd36c507ffc0253005566a697027e00aac440623b8880c437110088ee5149559ae9185c20fe0b3131559ce9182e4609325155f43acffd6972bfeb41cf8fff89f7d76b2fe04b534bdd918096c515588404477100088ee220111dc03988c971192fb0bbf83ed04d5663a461d25c3a4b87083f850d215566ba465d25cba4b8391848cc1556b6ac3bffad0e57fcb3597f012e912dfd991da47691845b41556223111dc442223b888044770ce220110dd33ce7),(certified 109 0x40c8bff9101316138b2ff9c597f20aa02d8b002a90262c98098b30ef1c1506bf250005d745837ffa0624fffa2c1bff94b1e7ff8618eff9707e09414175807a2c73ffd03247ffd1647fc2e3f5231dff2e0fc348cbf928822eb54cf7ff40cc5ffe32c1fe32c1ff4597f2e0fc1a63f251545d601c3394015d651457580735235237afd055a0abac33ce7)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k68 : CertifiedGoal nine := ⟨g68,(certified 15 0x28002aca0a0ab00e7487a43bd7e8578822ac339921c90e487243fafd11340155ce7)⟩
set_option maxRecDepth 100000 in
private def k32 : CertifiedGoal nine := ⟨g32,block_compact (ts:=decode 1 0x1) (out:=[g33,g34,g35,g36,g37,g38,g53,g62,g67,g68]) (by decide +kernel) ⟨k33.valid,k34.valid,k35.valid,k36.valid,k37.valid,k38.valid,k53.valid,k62.valid,k67.valid,k68.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
private def k0 : CertifiedGoal nine := ⟨g0,block_compact (ts:=decode 1 0x1) (out:=[g1,g32]) (by decide +kernel) ⟨k1.valid,k32.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem excludes : Excluded nine (rootGoal nine) := k0.valid
end CompactBranch9
end

section
open SmallEnds CoverCheck CoverInputs BalancedFamily

theorem CoverResult.noSeven : NoGap 7 3 := by
  intro n h live balanced zero s big small
  obtain ⟨x,param⟩:=seven_root live balanced zero s big small
  exact root_sound CompactBranch7.excludes param

theorem CoverResult.noEight : NoGap 8 2 := by
  intro n h live balanced zero s big small
  obtain ⟨x,param⟩:=eight_root live balanced zero s big small
  exact root_sound CompactBranch8.excludes param

theorem CoverResult.noLoss : NoNineLoss := by
  intro n h live balanced one loss edge s big small
  obtain ⟨x,param⟩:=nine_root live balanced one loss edge s big small
  exact root_sound CompactBranch9.excludes param

theorem CoverResult.balanced_count : OMA.R_oeis_a164735_R1.H1 :=
  exact_remaining.mpr ⟨CoverResult.noSeven,CoverResult.noEight,CoverResult.noLoss⟩


theorem CoverResult.zero_free_impossible : SmallOrbit.NoZero := by
  intro n h v bal zero
  obtain ⟨s⟩:=source v
  rcases zero_extrema v s bal zero with six|seven|eight
  · exact six_impossible v s bal six.1 six.2
  · exact CoverResult.noSeven n h v bal zero s seven.1 seven.2
  · exact CoverResult.noEight n h v bal zero s eight.1 eight.2
theorem CoverResult.one_zero_iff (n : ℕ) (h : SmallEnds.Hist) (one : h 0=1) :
    (OrbitRules.live n h ∧ OrbitRules.balanced h) ↔ ∃ b c d e z : ℕ,
      h=BalancedFamily.row 0 b c d e z ∧ n=BalancedFamily.width 0 b c d e z ∧ ¬(b=c ∧ c=e)  := by
  constructor
  · rintro ⟨v,bal⟩
    obtain ⟨⟨z,a,d,b,c,e,⟨⟩⟩,eq⟩:=BalancedCount.h1_iff_exhaustion.mp CoverResult.balanced_count n h v bal
    change row a b c d e z=h at eq
    subst h
    change 1+a=1 at one
    have a0 : a=0 := by omega
    subst a
    refine ⟨b,c,d,e,z,rfl,?_,?_⟩
    · exact v.2.2.2.1.symm.trans (rotate 0 b c d e z).2
    · exact fun same => v.2.1 ((fixed_iff 0 b c d e z).mpr same)
  · rintro ⟨b,c,d,e,z,rfl,rfl,apart⟩
    exact ⟨(live_iff 0 b c d e z).mpr apart,⟨rfl,rfl,rfl,rfl⟩⟩
end

theorem OMA.solution : OMA.R_oeis_a164735_R1.H1 := CoverResult.balanced_count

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

set_option maxHeartbeats 1600000 in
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

set_option maxHeartbeats 1000000 in
abbrev DigitPair := ℕ × ℕ
set_option maxHeartbeats 1000000 in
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


set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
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


set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
abbrev Full := Tuple [9,2,2,2,2,2]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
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
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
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

set_option maxHeartbeats 1200000 in
abbrev Pair := ℕ × ℕ
set_option maxHeartbeats 1200000 in
abbrev good (p : Pair) := p.1 < p.2 ∧ p.2 < 10
set_option maxHeartbeats 1200000 in
abbrev observed := KaprekarHistogram.hist
set_option maxHeartbeats 1200000 in
abbrev gap := KaprekarHistogram.gap
set_option maxHeartbeats 1200000 in
def comp (p : Pair) := 9-gap p
set_option maxHeartbeats 1200000 in
def hit (i d : ℕ) : ℕ := if i=d then 1 else 0
set_option maxHeartbeats 1200000 in
abbrev input (ps : List Pair) (m k : ℕ) := KaprekarHistogram.ascWord ps k m
set_option maxHeartbeats 1200000 in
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

set_option maxHeartbeats 1200000 in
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
set_option maxHeartbeats 1800000 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 22000000 in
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
  p.blocks.all (fun g => decide (good g.1)) && decide ((order p).Pairwise (· ≤ ·))
def next (p : Plan) (path : Path) (row : Row) (w : List W) : Option Row :=
  match p.blocks.head?,p.blocks.reverse.head? with
  | some a,some b => if kind p && claims path (bounds p a b ++ rowEqual row (rowOf (input p))) w then
      some (rowOf (output p a.1 b.1)) else none
  | _,_ => none

private theorem materialStep {x : Point} {y : ℕ} {row out : Row} {p : Plan} {path : Path} {w : List W}
    (done : next p path row w=some out) (hp : Holds x path)
    (rep : represents x row (observed y))
    (width : (Nat.digits 10 (kaprekar y)).length=(Nat.digits 10 y).length) :
    represents x out (observed (kaprekar y)) := by
  unfold next at done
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
        simp only [kind,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at shape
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
  | .cut q => some [⟨g.path++[q],g.task⟩,⟨g.path++[notGe q],g.task⟩]
  | .step p ws => match g.task with
    | .piece s r => (next p g.path r ws).map fun out => [⟨g.path,.afterStep s out⟩]
    | _ => none
  | .short ws => match g.task with
    | .afterStep s r => if s≠.third ∧ claims g.path (rowEqual r cfg.row) ws=true then some [] else none
    | _ => none
  | .branch =>
    let bs:=choices cfg g.task
    if bs.isEmpty then none else some (bs.map fun b => ⟨g.path++b.1,b.2⟩)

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
    · exact rest.1 x n h inst (holds_append hp (by simpa [Holds] using pos)) v
    · apply rest.2.1 x n h inst (holds_append hp ?_) v
      simp [Holds,notGe]; omega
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
    simp only [go] at ok
    split at ok
    next => contradiction
    next nonempty =>
      simp only [Option.some.injEq] at ok
      subst bs
      obtain ⟨b,mem,guard,wf⟩:=progress inst t v (by intro e; simp [e] at nonempty)
      exact all_mem rest (List.mem_map.mpr ⟨b,mem,rfl⟩) x n h inst (holds_append hp guard) wf

def run (cfg : Config) : List Rule → List Goal → Option (List Goal)
  | [],gs => some gs
  | _::_,[] => none
  | r::rs,g::gs => (go cfg g r).bind fun bs => run cfg rs (bs++gs)
theorem all_append {cfg : Config} (a b : List Goal) : All cfg (a++b) ↔ All cfg a ∧ All cfg b := by
  induction a with
  | nil => simp [All]
  | cons c cs ih => simp only [List.cons_append,All,ih,and_assoc]
theorem run_sound {cfg : Config} (rs : List Rule) (gs : List Goal) {out : List Goal}
    (exec : run cfg rs gs=some out) (ends : All cfg out) : All cfg gs := by
  induction rs generalizing gs with
  | nil =>
    simp only [run,Option.some.injEq] at exec
    exact exec ▸ ends
  | cons r rs ih =>
    cases gs with
    | nil => simp [run] at exec
    | cons g gs =>
      cases step : go cfg g r with
      | none => simp [run,step] at exec
      | some bs =>
        simp only [run,step,Option.bind_some] at exec
        have ok:=(all_append bs gs).mp (ih _ exec)
        exact ⟨go_sound step ok.1,ok.2⟩

def rootGoal (cfg : Config) : Goal := ⟨[],.center true cfg.row⟩
theorem root_sound {cfg : Config} (ok : Excluded cfg (rootGoal cfg)) {x n h} (v : Instance cfg x n h) : False :=
  ok x n h v (by simp [rootGoal,Holds]) v.start
theorem block {cfg : Config} {g : Goal} {rs : List Rule} {out : List Goal}
    (pass : run cfg rs [g]=some out) (others : All cfg out) : Excluded cfg g :=
  (run_sound rs [g] pass others).1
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
    | some (b,a) => some (b,[(n-1,a)])
    | none => single test (n-1) ps

def incompatible (a b : F) : Bool :=
  a.k+b.k < 0 && a.b+b.b <= 0 && a.c+b.c <= 0 && a.d+b.d <= 0 &&
  a.e+b.e <= 0 && a.z+b.z <= 0

def partner (a : F) : ℕ → Path → Option ℕ
  | _,[] => none
  | n,b::bs => if incompatible a b then some (n-1) else partner a (n-1) bs

def paired : ℕ → ℕ → Path → Option W
  | fuel+1,n,a::rest => match partner a (n-1) rest with
    | some i => some (1,[(n-1,1),(i,1)])
    | none => paired fuel (n-1) rest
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

def weights (count : ℕ) (det : ℤ) (rs : List ActiveRow) : W :=
  (det.toNat,rs.filterMap fun r =>
    if r.key<6 || r.rhs=0 then none else some (count-1-(r.key-6),r.rhs.toNat))

def fastPivots (rev : Path) (count : ℕ) : ℕ → ℤ → List ActiveRow → W
  | 0,_,_ => (0,[])
  | fuel+1,det,rs => match selectRow rs with
    | none => weights count det rs
    | some r =>
      let basis := match firstUnit r.coeff with
        | some pair => some pair
        | none => entering r.coeff 6 rev
      match basis with
      | none => (0,[])
      | some (k,col) =>
        let p:= -(colEntry r.coeff k col)
        fastPivots rev count fuel p (rs.map (moveRow r k col p det))

def solve (path : Path) (q : F) : W :=
  let rev := path.reverse
  let count := path.length
  let closing := decide (q=lit (-1))
  let check := if closing then testImpossible else testSingle q
  match single check count rev with
  | some w => w
  | none =>
    match (if closing then paired 4 count rev else none) with
    | some w => w
    | none => fastPivots rev count 22 1 (startRows q)
end CoverFast

namespace CoverCompact
open CoverAffine CoverTransfer CoverFlow CoverCheck CoverInputs
def propose (path qs : Path) : List W := qs.filterMap fun q =>
  if positive q then none else some (CoverFast.solve path q)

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

inductive Tag | close | cut (q : F) | take (code : ℕ) | short | branch | guided (w : W)
def tagged (cfg : Config) (g : Goal) : Tag → Rule
  | .close => .close (CoverFast.solve g.path (lit (-1)))
  | .guided w => .close w
  | .cut q => .cut q
  | .take code => match g.task with
    | .piece _ r =>
      let p:=buildPlan 9 code 0 9 r []
      let a:=p.blocks.headD default
      let b:=p.blocks.reverse.headD default
      .step p (propose g.path (bounds p a b ++ rowEqual r (rowOf (input p))))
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
  | .branch => (choices cfg g.task).map fun b => ⟨g.path ++ b.1,b.2⟩
  | .cut q => [⟨g.path++[q],g.task⟩,⟨g.path++[notGe q],g.task⟩]
  | .take code =>
    match g.task with
    | .piece s r =>
      let p:=buildPlan 9 code 0 9 r []
      let out:=rowOf (output p (p.blocks.headD default).1 (p.blocks.reverse.headD default).1)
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
    simp [tagged,go,forecast,hn]
  | close => exact of_decide_eq_true ok
  | take n => exact of_decide_eq_true ok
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
private def g2 : Goal := ⟨[cf0,cf1],.piece .first seven.row⟩
private def g3 : Goal := ⟨[cf0,cf1,cf2],.piece .first seven.row⟩
private def g4 : Goal := ⟨[cf0,cf1,cf2,cf3],.piece .first seven.row⟩
private def g5 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4],.piece .first seven.row⟩
private def g6 : Goal := ⟨[cf0,cf1,cf2,cf3,cf5],.piece .first seven.row⟩
private def g7 : Goal := ⟨[cf0,cf1,cf2,cf6],.piece .first seven.row⟩
private def g8 : Goal := ⟨[cf0,cf1,cf7],.piece .first seven.row⟩
private def g9 : Goal := ⟨[cf0,cf1,cf7,cf8],.piece .first seven.row⟩
private def g10 : Goal := ⟨[cf0,cf1,cf7,cf9],.piece .first seven.row⟩
private def g11 : Goal := ⟨[cf0,cf10],.piece .first seven.row⟩
private def g12 : Goal := ⟨[cf11],.wide true seven.row⟩
private def g13 : Goal := ⟨[cf11,cf12,cf13],.piece .first seven.row⟩
private def g14 : Goal := ⟨[cf11,cf12,cf13],.piece .first seven.row⟩
private def g15 : Goal := ⟨[cf11,cf12,cf14],.piece .first seven.row⟩
private def g16 : Goal := ⟨[cf11,cf15,cf16],.piece .first seven.row⟩
private def g17 : Goal := ⟨[cf11,cf17,cf18],.piece .first seven.row⟩
private def g18 : Goal := ⟨[cf11,cf19,cf20],.piece .first seven.row⟩
private def g19 : Goal := ⟨[cf11,cf19,cf20,cf2],.piece .first seven.row⟩
private def g20 : Goal := ⟨[cf11,cf19,cf20,cf2,cf3],.piece .first seven.row⟩
private def g21 : Goal := ⟨[cf11,cf19,cf20,cf2,cf6],.piece .first seven.row⟩
private def g22 : Goal := ⟨[cf11,cf19,cf20,cf7],.piece .first seven.row⟩
private def g23 : Goal := ⟨[cf11,cf21,cf22],.piece .first seven.row⟩
private def g24 : Goal := ⟨[cf11,cf23,cf24],.piece .first seven.row⟩
private def g25 : Goal := ⟨[cf11,cf25,cf24],.piece .first seven.row⟩
private def g26 : Goal := ⟨[cf11,cf25,cf12],.piece .first seven.row⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k5 : CertifiedGoal seven := ⟨g5,(fork 0x400017 ⟨(fork 0x4022057 ⟨(fork 0x4222037 ⟨(fork 0x4222057 ⟨(leaf 15 0x4b2d503),(leaf 52 0x96d6a060d28ef8566521812b2d40c004b4b5030081001c0204027)⟩),(fork 0x4220017 ⟨(fork 0x4220037 ⟨(leaf 15 0x1838c3fc04b73d03),(leaf 43 0x15af426159bc26021002b8e18ef84bb3d03069230ff38d30913e71a61437ce2861fe12ccf40c0240027)⟩),(fork 0x4200007 ⟨(leaf 43 0x2cd390c2cd3d0c2444017012b6f40c1a50c07c71a61037c12f6f40c4200017),(leaf 48 0x2cd7c4c2cd75cc2cd734c2cd774c2cd6d4c82220172080005c8200007090000dc04b7bd03)⟩)⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(leaf 53 0x8a172c31728603e2285ad0c0040017012b4b40c038a14407e12d4b40c0604007),(leaf 15 0x1849007c04b72d03)⟩),(fork 0x240027 ⟨(leaf 32 0x50bd09850bf098048002e02142d096b32d03),(leaf 27 0xa16c930a16d930108015c04bb2d03)⟩)⟩),(fork 0x244047 ⟨(fork 0x244027 ⟨(leaf 43 0x285b24c285b64c08220770e30a106f84c289105faf6b40c038c2841be12d6b40c0644047),(leaf 35 0x45427a180a659007c11509c86adad03)⟩),(fork 0x17ad03 (fork 1 (leaf 58 0xa85b130a85d730a85cd30a85dd300a2019c0288087010881dc042a16c4c2a175cc2a1734c0288087010881dd)))⟩)⟩)⟩),(fork 0x4022057 ⟨(fork 0x4062057 ⟨(leaf 53 0x1334b148fac58e07c8a16b031334c1c1f88a84b030019005c04ab0503001294140c4062077),(leaf 15 0x59430ff2ca1c623e50e30a0fc04b38503)⟩),(leaf 53 0x285e84c285f84c0042037012ea140c054264980850b425aca140c0024007)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k6 : CertifiedGoal seven := ⟨g6,(fork 0x4020017 ⟨(fork 0x400017 ⟨(fork 0x4020037 ⟨(fork 0x4220017 ⟨(leaf 43 0x3091c407e15ad9261599b26012000b8d20403e12c710307eb34f03060c201f3490c0f812b53c0c4220037),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(leaf 43 0x38a100f856bb498566bc98500006e04bdcf0303881c0f8f2c803e12d73c0c4600007),(leaf 20 0xb34b433870c0f8130710307eadcf03)⟩),(leaf 41 0x2cd364c2cd35cc2cd334c2cd374c82000172080001c24000373470c0f812c710307eb7cf03)⟩)⟩),(fork 0x240027 ⟨(fork 0x240007 ⟨(fork 0x640027 ⟨(leaf 46 0x68e301f0b6d6930ad6c930000801c2df5e4c2b3364c06420070190005ce30a146f82166e496b4cf03),(leaf 41 0xd24703e15aed2616dad2611220238566bc985bebc98480802e041002b9c61428df04bccf03)⟩),(leaf 30 0xb34b430bb53c3021669686accf03)⟩),(fork 0x16cf03 (fork 1 (fork 1 ⟨(leaf 20 0xb34d930b34d730b34cd300a0011c0420057),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 27 0x2ed5e4c2ed5dcc2ed5b4c2ed5f4c028002700a0011c0420057),(leaf 27 0x2cd364c2cd35cc2cd334c2cd374c028002700a0011c0420057),closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x4020037 ⟨(leaf 43 0xb1c6101f8566649856e6c98410000e04b84f030616510279f012c13c0c4060037),(leaf 30 0xb24e030bb4f03021649c06a84f03)⟩)⟩),(fork 0x400017 ⟨(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(leaf 53 0xb776930ad6c930000801c2ddde4c2db5e4c42240170ad6d931180805c460003702166e496b56f03),(leaf 48 0x16eed2615aed26210100b85bbbc9856bbc98080406e16daf26021200b8500006e696493f04bd6f03)⟩),(leaf 58 0xb56b430b4cb43010a001c2f5cf0c2f34f0c2f74f0c04240170109001c085ab5a185a65a18085000ead6f03)⟩),(fork 0x176f03 (fork 1 (fork 1 ⟨(leaf 41 0x2d5b64c2d3364c40280070b56d730b4cd73100a001c2d5b34c2d3334c40280072080001c2400037),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400037 ⟨(fork 0x8200007 ⟨(leaf 41 0x2f5db4c2f35b4c2f75b4c24240170909001c2f5df4c2f35f4c2f75f4c40240171009001c8200017),(leaf 20 0xbd77730bcd7730bdd7731009005c4024007)⟩),(leaf 20 0xbd77930bcd7930bdd793010900dc0424017)⟩),(leaf 55 0x2d5b64c2d3364c40280070b56d730b4cd73100a001c2d5b34c2d3334c40280070b56dd30b4cdd3100a001c82000172080001c2400037),closed,closed,closed⟩)⟩)))⟩),(leaf 58 0xb56f030b4cf031009001c2f5bc0c2f33c0c2f73c0c40240171009001c085ab78185a67818804800ea16f03)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k4 : CertifiedGoal seven := ⟨g4,block_compact (ts:=decode 1 0x4022037) (out:=[g5,g6]) (by decide +kernel) ⟨k5.valid,k6.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k7 : CertifiedGoal seven := ⟨g7,(fork 0x24007 ⟨(fork 0x400017 ⟨(fork 0x24017 ⟨(fork 0x224007 ⟨(fork 0x224017 ⟨(fork 0x624007 ⟨(leaf 43 0x159a58615ba786002000b812b52c0c07142840fc12d52c0c0624017),(leaf 15 0x309200f812c920217eb74b03)⟩),(leaf 53 0x15aed2604bb4b0300b6d6930b7d7930090005c0859b925acd2c0c0240027)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(leaf 50 0x5b6b498566bc985bebc98088406e040102b9c61410df04c289085faf72c0c0d1c603e71850437c130a1c609efad72c0c0604027),(leaf 30 0xb34b430bb53c3021669686adcb03)⟩),(fork 0x17cb03 (fork 1 (fork 1 ⟨(leaf 20 0xb34d930b34d730b34cd30082011c0402057),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 27 0x2ed5e4c2ed5dcc2ed5b4c2ed5f4c02080270082011c0402057),(leaf 27 0x2cd364c2cd35cc2cd334c2cd374c02080270082011c0402057),closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240027 ⟨(fork 0x240007 ⟨(fork 0x640027 ⟨(leaf 32 0x2cf5a4c2cf5e4c064001702165a496b4cb03),(leaf 27 0x59eb49859ebc9810400ae04bccb03)⟩),(leaf 49 0x1650c183f01156a7860408ab4a4301156a786020001b8080806eaccb03)⟩),(fork 0x16cb03 (fork 1 (fork 1 ⟨(leaf 34 0xab4c930ab57930010005c2ad34cc2ad5dcc2ad5b4c02800470010005c0420057),(leaf 37 0x5123060fc156af26156aee6156ada6156afa601400138050008e021002b81)⟩)))⟩)⟩),(fork 0x24017 ⟨(leaf 53 0x1651230b1fc50e30a2fc167ad26167af26004100b812e12c0c02ad5a4c08596925ac12c0c0064017),(leaf 42 0x48c280f924460c1f88ab4f03021549c0689e5902cff0455a7818000802ea84b03)⟩)⟩),(fork 0x400017 ⟨(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(leaf 53 0x2ddda4c2db5a4c04240070b777930b6d7930b7d793008a005c02280070181005cc288086f82166e496b56b03),(leaf 48 0x16eed2616dad26011401385bbbc985b6bc985bebc98084806e021200b810040ae61440437c12881c217ebd6b03)⟩),(fork 0xd6b03 (fork 1 (fork 1 ⟨(leaf 36 0x56b52185665218085000e0ad73c30acd3c30add3c30109005c0424007010000dc0404037),(leaf 30 0x2890c0f856b9e185669e1856e9e18084802e021200381)⟩)))⟩),(fork 0x176b03 (fork 1 (fork 1 ⟨(fork 0x402057 ⟨(leaf 55 0x2b5b4cc2b334cc002c0270ad77730acd7730add773000a001c00280270ad76d30acd6d30add6d3010800dc04200170082011c0004017),(leaf 34 0xad6c930accc93000b009c2b5de4c2b35e4c2b75e4c04240370109005c0004017)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x402057 ⟨(fork 0x208047 ⟨(leaf 41 0x2b5db4c2b35b4c2b75b4c04200370108005c2b5df4c2b35f4c2b75f4c0028007000a009c0208027),(leaf 20 0xad77730acd7730add773000a001c0028027)⟩),(leaf 20 0xad77930acd7930add793010900dc0424017)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 53 0x1038a183f0ad6b030accb030adcb03000a001c00280270215ad606159960615b960600140038005004ea16b03)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k3 : CertifiedGoal seven := ⟨g3,block_compact (ts:=decode 1 0x4002037) (out:=[g4,g7]) (by decide +kernel) ⟨k4.valid,k7.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k9 : CertifiedGoal seven := ⟨g9,(fork 0x400017 ⟨(fork 0x4020037 ⟨(fork 0x4220017 ⟨(fork 0x4220037 ⟨(fork 0x4620017 ⟨(leaf 43 0x16da58616fa786002000b812b54e0c0692201f34910207e12d54e0c4620037),(leaf 15 0xb20703e307080f84b75383)⟩),(fork 0x240027 ⟨(leaf 32 0x2db5a4c2df5e4c024001730a2061be6144040fc2166e496b35383),(leaf 34 0x5bbb4985bbbc9856bbc9888440ae021002b9851030df04bb5383)⟩)⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(leaf 50 0xc20203e16dad2616daf2616faf26122000b8500006e04bdd3830306140f8d24603e12d74e0c4600007),(fork 0xdd383 (fork 1 (fork 1 ⟨(leaf 13 0x2df2d0c2b72d0c4402037),(leaf 51 0x16fa78615ba78617ba786221102b8884406e16f968615b968617b9686220102b8880406e001000381)⟩)))⟩),(fork 0x17d383 (fork 1 (fork 1 ⟨(leaf 41 0x2df364c2b7364c80020370b7cd730adcd73200080dc2df334c2b7334c80020372080001c2400037),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400037 ⟨(fork 0x8200007 ⟨(fork 0x8200017 ⟨(leaf 41 0x2df5f4c2b75f4c2f75f4c8022057200880dc2df374c2b7374c2f7374c8002057200080dc0020007),(leaf 41 0xb7d6d30add6d315511385faf75b4c0422057010880dc2df334c2b7334c2f7334c8002057200080dc6420007)⟩),(leaf 41 0x2df5dcc2b75dcc2f75dcc8022057200880dc2df35cc2b735cc2f735cc8002057200080dc0020007)⟩),(leaf 41 0x2df5e4c2b75e4c2f75e4c44220771108815c2df364c2b7364c2f7364c8002057200080dc2420017)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240027 ⟨(fork 0x240007 ⟨(fork 0x640027 ⟨(leaf 32 0xb3d6930b3d7930190005cc2880c6f82165a496b4d383),(leaf 27 0x1638a07c167ad26167af26041002b9851018df04bcd383)⟩),(leaf 34 0x167a786042cf290c167a786020001b888000aeacd383)⟩),(fork 0x16d383 (fork 1 (fork 1 ⟨(leaf 34 0xb3cc930b3d7930010005c2cf34cc2cf5dcc2cf5b4c02800470010005c0420057),(leaf 37 0x167af26167aee6167ada6167afa601400138050008e021002b81)⟩)))⟩)⟩),(fork 0x4020037 ⟨(fork 0x4060037 ⟨(leaf 39 0x910203e0b3d6930b3d7930ab5793201881dc406007702165a496b05383),(leaf 27 0x12408103f059eb49859ebc98410000e04b85383)⟩),(leaf 32 0x207144082f82cf3c0c08596701859e7818800006ea85383)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k10 : CertifiedGoal seven := ⟨g10,(fork 0x400017 ⟨(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(leaf 53 0xb776930b6d6931108005c2ddde4c2db5e4c2df5e4c8220057208800dc460003702166e496b57383),(leaf 48 0x1430607c16eed2616dad26411000b85bbbc985b6bc985bebc9888400ae221001b8500006e592393f04bd7383)⟩),(fork 0xd7383 (fork 1 (fork 1 ⟨(leaf 36 0x5bb52185b65219084006e0b773c30b6d3c30b7d3c3110800dc4420017010000dc4400057),(leaf 30 0x248080f85bb9e185b69e185be9e18884006e221000b81)⟩)))⟩),(fork 0x177383 (fork 1 (fork 1 ⟨(fork 0x2400037 ⟨(leaf 55 0x2ddb4cc2db34ccc0200370b777730b6d7730b7d773200800dc80200170b776d30b6d6d30b7d6d3010800dc04200172080001c4000037),(leaf 34 0xb76c930b6cc93300800dc2ddde4c2db5e4c2df5e4c4420057110800dc4000037)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400037 ⟨(fork 0x8200007 ⟨(leaf 41 0x2dddb4c2db5b4c2df5b4c04200370108005c2dddf4c2db5f4c2df5f4c80200372008005c8200017),(leaf 20 0xb777730b6d7730b7d773200800dc8020017)⟩),(leaf 20 0xb777930b6d7930b7d7931108015c4420037)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 53 0x1c40c0f8e308103f0b76b030b6cb030b7cb03200800dc80200170216ed60616d960616f9606401001b9004002ea17383)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k8 : CertifiedGoal seven := ⟨g8,block_compact (ts:=decode 1 0x4020017) (out:=[g9,g10]) (by decide +kernel) ⟨k9.valid,k10.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k2 : CertifiedGoal seven := ⟨g2,block_compact (ts:=decode 1 0x4002017) (out:=[g3,g8]) (by decide +kernel) ⟨k3.valid,k8.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k11 : CertifiedGoal seven := ⟨g11,(fork 0x400017 ⟨(leaf 41 0x115250961665096000200b8115252961665296000200b8080006eb33283),(leaf 36 0x15095061649506000200b8115295061669506000200b8008002ea13283)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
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
private def k20 : CertifiedGoal seven := ⟨g20,(fork 0x4022037 ⟨(fork 0x4022057 ⟨(fork 0x4222037 ⟨(leaf 15 0x1650e00df04beb503),(fork 0x4220017 ⟨(leaf 50 0x56db09856f609856fe09881441ae205105b8d18ef84bb3d030012fcf40c4220037),(fork 0x4200007 ⟨(leaf 36 0xb34f43012b6f40c1a50c07c71a61037c12f6f40c4200017),(leaf 48 0x2cd7c4c2cd75cc2cd734c2cd774c2cd6d4c82220172080005c8200007090000dc04b7bd03)⟩)⟩)⟩),(fork 0x204027 ⟨(leaf 36 0xa16d930c1c50800be12ecb40c030508007e12fcb40c0204007),(fork 0x244047 ⟨(leaf 46 0x11509e860256d68180a16d93012f6b40c0244027),(leaf 41 0xa85b130a85d730a85cd30a85dd300a2019c0288087010881dc04b7ad03)⟩)⟩)⟩),(fork 0x4020017 ⟨(fork 0x4020037 ⟨(fork 0x4220017 ⟨(leaf 15 0x18404003f04bb4f03),(fork 0x4200007 ⟨(leaf 41 0x166968670e201f0256e781834a140f856ebc99c40e07c12f73c0c4200017),(leaf 41 0xb34d930b34d730b34cd30b34dd32080005c8200007090000dcd1c403e04b7cf03)⟩)⟩),(fork 0x240027 ⟨(leaf 53 0xb34b430bb53c30256678183091c0f85bebc9856ebc9888440ae68c1000fc12f33c0c0240007),(fork 0x16cf03 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 27 0x2ed5e4c2ed5dcc2ed5b4c2ed5f4c028002700a0011c0420057),(leaf 27 0x2cd364c2cd35cc2cd334c2cd374c028002700a0011c0420057),closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(leaf 55 0x5bbbc9856bbc98080406e16daf26159af26002300b85bebc9856ebc98080406e021201b8084802e604001f04bd6f03),(leaf 46 0x5ab5a185a65a18085000e17ae786179a78617ba786021200b8084800e04ad6f03)⟩),(fork 0x176f03 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400037 ⟨(fork 0x8200007 ⟨(leaf 41 0x2f5db4c2f35b4c2f75b4c24240170909001c2f5df4c2f35f4c2f75f4c40240171009001c8200017),(leaf 20 0xbd77730bcd7730bdd7731009005c4024007)⟩),(leaf 20 0xbd77930bcd7930bdd793010900dc0424017)⟩),(leaf 55 0x2d5b64c2d3364c40280070b56d730b4cd73100a001c2d5b34c2d3334c40280070b56dd30b4cdd3100a001c82000172080001c2400037),closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k21 : CertifiedGoal seven := ⟨g21,(fork 0x24007 ⟨(fork 0x24017 ⟨(fork 0x224007 ⟨(leaf 31 0x30b003f9838610017c12ed2c0c06061000fc12fd2c0c0224017),(fork 0x204027 ⟨(leaf 53 0xb34b430bb53c30256e581805bebc9856ebc98084006e68e3060fc12f72c0c0204007),(fork 0x17cb03 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 27 0x2ed5e4c2ed5dcc2ed5b4c2ed5f4c02080270082011c0402057),(leaf 27 0x2cd364c2cd35cc2cd334c2cd374c02080270082011c0402057),closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240027 ⟨(leaf 46 0xb286101f808ab53c3025665818059ebc99828610017c12f32c0c0240007),(leaf 41 0x1448c203f055abc9855abb9855ab69855abe98050004e0140023808400ae04b6cb03)⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(leaf 34 0x5bbbc985b6bc985bebc98084806e021200b96184003f04bd6b03),(leaf 34 0xa24403e15ae786159a78615ba786021200b8084800e04ad6b03)⟩),(fork 0x176b03 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x402057 ⟨(fork 0x208047 ⟨(leaf 41 0x2b5db4c2b35b4c2b75b4c04200370108005c2b5df4c2b35f4c2b75f4c0028007000a009c0208027),(leaf 20 0xad77730acd7730add773000a001c0028027)⟩),(leaf 20 0xad77930acd7930add793010900dc0424017)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k19 : CertifiedGoal seven := ⟨g19,block_compact (ts:=decode 1 0x4002037) (out:=[g20,g21]) (by decide +kernel) ⟨k20.valid,k21.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k22 : CertifiedGoal seven := ⟨g22,(fork 0x4020017 ⟨(fork 0x4020037 ⟨(fork 0x4220017 ⟨(leaf 43 0x16eef2615aef26221102b96304003f2c90c0f84bb538301610007c12fd4e0c4220037),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(leaf 41 0xb2060c4f85b6bc98566bc9900c40ae16faf2615baf26221102b8488002e60c281f04bdd383),(leaf 55 0x5be9e1856e9e185ee9e1888440ae221101b85be5a1856e5a185ee5a1888040ae220101b8004000e04add383)⟩),(fork 0x17d383 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400037 ⟨(fork 0x8200007 ⟨(fork 0x8200017 ⟨(leaf 41 0x2df5f4c2b75f4c2f75f4c8022057200880dc2df374c2b7374c2f7374c8002057200080dc0020007),(leaf 41 0xb7d6d30add6d315511385faf75b4c0422057010880dc2df334c2b7334c2f7334c8002057200080dc6420007)⟩),(leaf 41 0x2df5dcc2b75dcc2f75dcc8022057200880dc2df35cc2b735cc2f735cc8002057200080dc0020007)⟩),(leaf 41 0x2df5e4c2b75e4c2f75e4c44220771108815c2df364c2b7364c2f7364c8002057200080dc2420017)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240027 ⟨(leaf 41 0x2cf4f0c0959a7061438a07c167af265881000fc12f34e0c0240007),(leaf 41 0x59ebc9859ebb9859eb69859ebe98050004e0140023808400ae04b6d383)⟩)⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(leaf 34 0x16eef2616daf2616faf26221002b8884006e504001f2880c0f84bd7383),(leaf 34 0x920303e16ee78616da78616fa786221001b8884002e04ad7383)⟩),(fork 0x177383 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400037 ⟨(fork 0x8200007 ⟨(leaf 41 0x2dddb4c2db5b4c2df5b4c04200370108005c2dddf4c2db5f4c2df5f4c80200372008005c8200017),(leaf 20 0xb777730b6d7730b7d773200800dc8020017)⟩),(leaf 20 0xb777930b6d7930b7d7931108015c4420037)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k18 : CertifiedGoal seven := ⟨g18,block_compact (ts:=decode 1 0x4002017) (out:=[g19,g22]) (by decide +kernel) ⟨k19.valid,k22.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k23 : CertifiedGoal seven := ⟨g23,(fork 0x4002017 ⟨(fork 0x4002037 ⟨(fork 0x4022037 ⟨(fork 0x400017 ⟨(fork 0x4022057 ⟨(fork 0x4222037 ⟨(fork 0x4222057 ⟨(leaf 31 0x1a513d7cd28903e04acf5030012eb540c4622037),(leaf 47 0x12dad40c1c59df012b2d40c004bcb5030081001c0204027)⟩),(leaf 47 0x1848e3fcd30b244f9a08007cd2c7041f84b33d03069448e0fce34c29cf8e24703e12dcf40c1a40e3fc04ad3d031188005c4220037)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(leaf 57 0x34a240f8096e5a0605cb1c0f88a16f43012b4b40c1c58c07c04bd2d030181001c0604027),(leaf 20 0x285f84c341000f84b32d03)⟩),(leaf 15 0x301000f84b5ad03)⟩)⟩),(leaf 36 0xa17e130b285006f84ba8503050e301f012ee140c4022057)⟩),(fork 0x4020017 ⟨(fork 0x400017 ⟨(fork 0x4020037 ⟨(fork 0x4220017 ⟨(fork 0x4220037 ⟨(leaf 47 0x71650a0fce2ca03e3ca140f84b74f03079850a0fd028403e04ad4f03079838a0fcf30703e04bd4f03118800dc4620017),(leaf 20 0x34a20507e15b9b26389140f84b34f03)⟩),(leaf 15 0x309200f9a08007cd2c5041f9a5821fc4b5cf03)⟩),(leaf 27 0x2c81c0f85bebc9856e6c980c8400e602001f04b4cf03)⟩),(leaf 46 0x2c9380c2ed3c0c09509e060b207141f856e6c9812e13c0c4020037)⟩),(fork 0x400017 ⟨(leaf 55 0x5bbbc985b6bc985bebc98844806e211200b856b6c985666c9856e6c98085002e021400388c0402e582001f04b56f03),(leaf 46 0x5ab78185a67818804800e17ade061799e0617b9e06201200b8804800e04a16f03)⟩)⟩)⟩),(fork 0x24007 ⟨(fork 0x400017 ⟨(fork 0x24017 ⟨(fork 0x224007 ⟨(fork 0x224017 ⟨(leaf 52 0x694481f025ba5818056e9e1812b52c0c0e2c603e04bd4b030189005c0624007),(leaf 20 0x16faf26698406017f04b34b03)⟩),(leaf 15 0x2c81c0f9808007cc28103e61420227c4b5cb03)⟩),(leaf 20 0x167af26582001f04b4cb03)⟩),(leaf 46 0x1334b03e4d21c407e22ad3c0c0950960659448e347f0167af2659418037c12e12c0c0024017)⟩),(fork 0x400017 ⟨(leaf 34 0x5bbbc985b6bc985bebc98045002e01140039408007ca204044f84b56b03),(leaf 34 0x24818407e15ad606159960615b960600140038005004e04a16b03)⟩)⟩)⟩),(fork 0x4020017 ⟨(fork 0x400017 ⟨(fork 0x4020037 ⟨(fork 0x4220017 ⟨(fork 0x4220037 ⟨(leaf 52 0x1849007c690181f096ea706016fa78604ad53830d2850c5f8d28503e04bd5383118800dc4620017),(leaf 20 0x16faf26602001f3070c0f84b35383)⟩),(leaf 15 0x287180f9608007cb243041f84b5d383)⟩),(leaf 20 0x167af26502001f04b4d383)⟩),(leaf 41 0x92061430be0b3cf03025429c18059ebc99410007c12e14e0c4020037)⟩),(fork 0x400017 ⟨(leaf 34 0x5bbbc985b6bc985bebc9904400ae411001b9208007c91c3044f84b57383),(leaf 34 0x40a201f20714307e16ed60616d960616f9606401001b9004002e04a17383)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k24 : CertifiedGoal seven := ⟨g24,(fork 0x4002017 ⟨(fork 0x4002037 ⟨(fork 0x4022037 ⟨(fork 0x400017 ⟨(fork 0x4022057 ⟨(leaf 47 0x602001f04b4b5030012cb540c004ab55031188815c4222057),(leaf 15 0x2c1000f84b52d03)⟩),(fork 0x4022057 ⟨(leaf 47 0x1858e3fcc2c81c8f9640e303f012ce140c1a60c04bf012ac140cd3091fe309180f804af0503101881dc4062057),(leaf 15 0x59430027c04b28503)⟩)⟩),(leaf 15 0x8144055f8482001f04b04f03)⟩),(leaf 31 0x24814013e482001f04b04b0301208007c12d52c0c0400017)⟩),(leaf 43 0xe20607c167af26156af26403103b9008007c12c14e0c0402001f2060c107e12d54e0c0400017)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k25 : CertifiedGoal seven := ⟨g25,closed⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k26 : CertifiedGoal seven := ⟨g26,(leaf 15 0x4a50503)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k12 : CertifiedGoal seven := ⟨g12,block_compact (ts:=decode 1 0x1) (out:=[g13,g14,g15,g16,g17,g18,g23,g24,g25,g26]) (by decide +kernel) ⟨k13.valid,k14.valid,k15.valid,k16.valid,k17.valid,k18.valid,k23.valid,k24.valid,k25.valid,k26.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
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
private def g2 : Goal := ⟨[cf0,cf1],.piece .first eight.row⟩
private def g3 : Goal := ⟨[cf0,cf1,cf2],.piece .first eight.row⟩
private def g4 : Goal := ⟨[cf0,cf1,cf2,cf3],.piece .first eight.row⟩
private def g5 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4],.piece .first eight.row⟩
private def g6 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf5],.piece .first eight.row⟩
private def g7 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf5,cf6],.piece .first eight.row⟩
private def g8 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf5,cf6,cf7],.piece .first eight.row⟩
private def g9 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf5,cf6,cf8],.piece .first eight.row⟩
private def g10 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf5,cf9],.piece .first eight.row⟩
private def g11 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf5,cf9,cf10],.piece .first eight.row⟩
private def g12 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf5,cf9,cf11],.piece .first eight.row⟩
private def g13 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf5,cf9,cf11,cf12],.piece .first eight.row⟩
private def g14 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf5,cf9,cf11,cf13],.piece .first eight.row⟩
private def g15 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf14],.piece .first eight.row⟩
private def g16 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15],.piece .first eight.row⟩
private def g17 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf16],.piece .first eight.row⟩
private def g18 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf16,cf5],.piece .first eight.row⟩
private def g19 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf16,cf5,cf17],.piece .first eight.row⟩
private def g20 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf16,cf5,cf17,cf18],.piece .first eight.row⟩
private def g21 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf16,cf5,cf17,cf19],.piece .first eight.row⟩
private def g22 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf16,cf5,cf20],.piece .first eight.row⟩
private def g23 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf16,cf5,cf20,cf21],.piece .first eight.row⟩
private def g24 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf16,cf5,cf20,cf22],.piece .first eight.row⟩
private def g25 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf16,cf14],.piece .first eight.row⟩
private def g26 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf23],.piece .first eight.row⟩
private def g27 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf23,cf5],.piece .first eight.row⟩
private def g28 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf23,cf5,cf24],.piece .first eight.row⟩
private def g29 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf23,cf5,cf24,cf25],.piece .first eight.row⟩
private def g30 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf23,cf5,cf24,cf26],.piece .first eight.row⟩
private def g31 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf23,cf5,cf27],.piece .first eight.row⟩
private def g32 : Goal := ⟨[cf0,cf1,cf2,cf3,cf15,cf23,cf14],.piece .first eight.row⟩
private def g33 : Goal := ⟨[cf0,cf1,cf2,cf28],.piece .first eight.row⟩
private def g34 : Goal := ⟨[cf0,cf1,cf2,cf28,cf29],.piece .first eight.row⟩
private def g35 : Goal := ⟨[cf0,cf1,cf2,cf28,cf29,cf5],.piece .first eight.row⟩
private def g36 : Goal := ⟨[cf0,cf1,cf2,cf28,cf29,cf5,cf30],.piece .first eight.row⟩
private def g37 : Goal := ⟨[cf0,cf1,cf2,cf28,cf29,cf5,cf30,cf31],.piece .first eight.row⟩
private def g38 : Goal := ⟨[cf0,cf1,cf2,cf28,cf29,cf5,cf30,cf32],.piece .first eight.row⟩
private def g39 : Goal := ⟨[cf0,cf1,cf2,cf28,cf29,cf5,cf33],.piece .first eight.row⟩
private def g40 : Goal := ⟨[cf0,cf1,cf2,cf28,cf29,cf14],.piece .first eight.row⟩
private def g41 : Goal := ⟨[cf0,cf1,cf2,cf28,cf34],.piece .first eight.row⟩
private def g42 : Goal := ⟨[cf0,cf1,cf2,cf28,cf34,cf5],.piece .first eight.row⟩
private def g43 : Goal := ⟨[cf0,cf1,cf2,cf28,cf34,cf14],.piece .first eight.row⟩
private def g44 : Goal := ⟨[cf0,cf1,cf35],.piece .first eight.row⟩
private def g45 : Goal := ⟨[cf0,cf1,cf35,cf16],.piece .first eight.row⟩
private def g46 : Goal := ⟨[cf0,cf1,cf35,cf16,cf5],.piece .first eight.row⟩
private def g47 : Goal := ⟨[cf0,cf1,cf35,cf16,cf5,cf17],.piece .first eight.row⟩
private def g48 : Goal := ⟨[cf0,cf1,cf35,cf16,cf5,cf17,cf18],.piece .first eight.row⟩
private def g49 : Goal := ⟨[cf0,cf1,cf35,cf16,cf5,cf17,cf19],.piece .first eight.row⟩
private def g50 : Goal := ⟨[cf0,cf1,cf35,cf16,cf5,cf17,cf19,cf24],.piece .first eight.row⟩
private def g51 : Goal := ⟨[cf0,cf1,cf35,cf16,cf5,cf17,cf19,cf27],.piece .first eight.row⟩
private def g52 : Goal := ⟨[cf0,cf1,cf35,cf16,cf5,cf20],.piece .first eight.row⟩
private def g53 : Goal := ⟨[cf0,cf1,cf35,cf16,cf5,cf20,cf21],.piece .first eight.row⟩
private def g54 : Goal := ⟨[cf0,cf1,cf35,cf16,cf5,cf20,cf22],.piece .first eight.row⟩
private def g55 : Goal := ⟨[cf0,cf1,cf35,cf16,cf14],.piece .first eight.row⟩
private def g56 : Goal := ⟨[cf0,cf1,cf35,cf16,cf14,cf25],.piece .first eight.row⟩
private def g57 : Goal := ⟨[cf0,cf1,cf35,cf16,cf14,cf26],.piece .first eight.row⟩
private def g58 : Goal := ⟨[cf0,cf1,cf35,cf23],.piece .first eight.row⟩
private def g59 : Goal := ⟨[cf0,cf1,cf35,cf23,cf5],.piece .first eight.row⟩
private def g60 : Goal := ⟨[cf0,cf1,cf35,cf23,cf5,cf24],.piece .first eight.row⟩
private def g61 : Goal := ⟨[cf0,cf1,cf35,cf23,cf5,cf24,cf25],.piece .first eight.row⟩
private def g62 : Goal := ⟨[cf0,cf1,cf35,cf23,cf5,cf24,cf26],.piece .first eight.row⟩
private def g63 : Goal := ⟨[cf0,cf1,cf35,cf23,cf5,cf27],.piece .first eight.row⟩
private def g64 : Goal := ⟨[cf0,cf1,cf35,cf23,cf14],.piece .first eight.row⟩
private def g65 : Goal := ⟨[cf0,cf1,cf35,cf23,cf14,cf25],.piece .first eight.row⟩
private def g66 : Goal := ⟨[cf0,cf1,cf35,cf23,cf14,cf26],.piece .first eight.row⟩
private def g67 : Goal := ⟨[cf0,cf36],.piece .first eight.row⟩
private def g68 : Goal := ⟨[cf37],.wide true eight.row⟩
private def g69 : Goal := ⟨[cf37,cf38,cf39],.piece .first eight.row⟩
private def g70 : Goal := ⟨[cf37,cf38,cf40],.piece .first eight.row⟩
private def g71 : Goal := ⟨[cf37,cf41,cf42],.piece .first eight.row⟩
private def g72 : Goal := ⟨[cf37,cf43,cf44],.piece .first eight.row⟩
private def g73 : Goal := ⟨[cf37,cf45,cf46],.piece .first eight.row⟩
private def g74 : Goal := ⟨[cf37,cf47,cf48],.piece .first eight.row⟩
private def g75 : Goal := ⟨[cf37,cf47,cf48,cf2],.piece .first eight.row⟩
private def g76 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3],.piece .first eight.row⟩
private def g77 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf4],.piece .first eight.row⟩
private def g78 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf4,cf5],.piece .first eight.row⟩
private def g79 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf4,cf5,cf6],.piece .first eight.row⟩
private def g80 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf4,cf5,cf6,cf7],.piece .first eight.row⟩
private def g81 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf4,cf5,cf6,cf8],.piece .first eight.row⟩
private def g82 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf4,cf5,cf9],.piece .first eight.row⟩
private def g83 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf4,cf5,cf9,cf10],.piece .first eight.row⟩
private def g84 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf4,cf5,cf9,cf11],.piece .first eight.row⟩
private def g85 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf4,cf14],.piece .first eight.row⟩
private def g86 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf15],.piece .first eight.row⟩
private def g87 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf15,cf16],.piece .first eight.row⟩
private def g88 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf15,cf16,cf5],.piece .first eight.row⟩
private def g89 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf15,cf16,cf5,cf17],.piece .first eight.row⟩
private def g90 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf15,cf16,cf5,cf17,cf18],.piece .first eight.row⟩
private def g91 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf15,cf16,cf5,cf17,cf19],.piece .first eight.row⟩
private def g92 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf15,cf16,cf5,cf20],.piece .first eight.row⟩
private def g93 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf15,cf16,cf14],.piece .first eight.row⟩
private def g94 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf15,cf23],.piece .first eight.row⟩
private def g95 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf15,cf23,cf5],.piece .first eight.row⟩
private def g96 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf15,cf23,cf5,cf24],.piece .first eight.row⟩
private def g97 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf15,cf23,cf5,cf27],.piece .first eight.row⟩
private def g98 : Goal := ⟨[cf37,cf47,cf48,cf2,cf3,cf15,cf23,cf14],.piece .first eight.row⟩
private def g99 : Goal := ⟨[cf37,cf47,cf48,cf2,cf28],.piece .first eight.row⟩
private def g100 : Goal := ⟨[cf37,cf47,cf48,cf2,cf28,cf29],.piece .first eight.row⟩
private def g101 : Goal := ⟨[cf37,cf47,cf48,cf2,cf28,cf29,cf5],.piece .first eight.row⟩
private def g102 : Goal := ⟨[cf37,cf47,cf48,cf2,cf28,cf29,cf5,cf30],.piece .first eight.row⟩
private def g103 : Goal := ⟨[cf37,cf47,cf48,cf2,cf28,cf29,cf5,cf33],.piece .first eight.row⟩
private def g104 : Goal := ⟨[cf37,cf47,cf48,cf2,cf28,cf29,cf14],.piece .first eight.row⟩
private def g105 : Goal := ⟨[cf37,cf47,cf48,cf2,cf28,cf34],.piece .first eight.row⟩
private def g106 : Goal := ⟨[cf37,cf47,cf48,cf35],.piece .first eight.row⟩
private def g107 : Goal := ⟨[cf37,cf47,cf48,cf35,cf16],.piece .first eight.row⟩
private def g108 : Goal := ⟨[cf37,cf47,cf48,cf35,cf16,cf5],.piece .first eight.row⟩
private def g109 : Goal := ⟨[cf37,cf47,cf48,cf35,cf16,cf5,cf17],.piece .first eight.row⟩
private def g110 : Goal := ⟨[cf37,cf47,cf48,cf35,cf16,cf5,cf17,cf18],.piece .first eight.row⟩
private def g111 : Goal := ⟨[cf37,cf47,cf48,cf35,cf16,cf5,cf17,cf19],.piece .first eight.row⟩
private def g112 : Goal := ⟨[cf37,cf47,cf48,cf35,cf16,cf5,cf20],.piece .first eight.row⟩
private def g113 : Goal := ⟨[cf37,cf47,cf48,cf35,cf16,cf14],.piece .first eight.row⟩
private def g114 : Goal := ⟨[cf37,cf47,cf48,cf35,cf23],.piece .first eight.row⟩
private def g115 : Goal := ⟨[cf37,cf47,cf48,cf35,cf23,cf5],.piece .first eight.row⟩
private def g116 : Goal := ⟨[cf37,cf47,cf48,cf35,cf23,cf14],.piece .first eight.row⟩
private def g117 : Goal := ⟨[cf37,cf49,cf50],.piece .first eight.row⟩
private def g118 : Goal := ⟨[cf37,cf49,cf50,cf2],.piece .first eight.row⟩
private def g119 : Goal := ⟨[cf37,cf49,cf50,cf2,cf3],.piece .first eight.row⟩
private def g120 : Goal := ⟨[cf37,cf49,cf50,cf2,cf3,cf4],.piece .first eight.row⟩
private def g121 : Goal := ⟨[cf37,cf49,cf50,cf2,cf3,cf4,cf6],.piece .first eight.row⟩
private def g122 : Goal := ⟨[cf37,cf49,cf50,cf2,cf3,cf4,cf6,cf7],.piece .first eight.row⟩
private def g123 : Goal := ⟨[cf37,cf49,cf50,cf2,cf3,cf4,cf6,cf8],.piece .first eight.row⟩
private def g124 : Goal := ⟨[cf37,cf49,cf50,cf2,cf3,cf4,cf9],.piece .first eight.row⟩
private def g125 : Goal := ⟨[cf37,cf49,cf50,cf2,cf3,cf15],.piece .first eight.row⟩
private def g126 : Goal := ⟨[cf37,cf49,cf50,cf2,cf3,cf15,cf16],.piece .first eight.row⟩
private def g127 : Goal := ⟨[cf37,cf49,cf50,cf2,cf3,cf15,cf16,cf17],.piece .first eight.row⟩
private def g128 : Goal := ⟨[cf37,cf49,cf50,cf2,cf3,cf15,cf16,cf17,cf18],.piece .first eight.row⟩
private def g129 : Goal := ⟨[cf37,cf49,cf50,cf2,cf3,cf15,cf16,cf17,cf19],.piece .first eight.row⟩
private def g130 : Goal := ⟨[cf37,cf49,cf50,cf2,cf3,cf15,cf16,cf20],.piece .first eight.row⟩
private def g131 : Goal := ⟨[cf37,cf49,cf50,cf2,cf3,cf15,cf23],.piece .first eight.row⟩
private def g132 : Goal := ⟨[cf37,cf49,cf50,cf2,cf28],.piece .first eight.row⟩
private def g133 : Goal := ⟨[cf37,cf49,cf50,cf2,cf28,cf29],.piece .first eight.row⟩
private def g134 : Goal := ⟨[cf37,cf49,cf50,cf2,cf28,cf34],.piece .first eight.row⟩
private def g135 : Goal := ⟨[cf37,cf49,cf50,cf35],.piece .first eight.row⟩
private def g136 : Goal := ⟨[cf37,cf49,cf50,cf35,cf16],.piece .first eight.row⟩
private def g137 : Goal := ⟨[cf37,cf49,cf50,cf35,cf16,cf17],.piece .first eight.row⟩
private def g138 : Goal := ⟨[cf37,cf49,cf50,cf35,cf16,cf17,cf18],.piece .first eight.row⟩
private def g139 : Goal := ⟨[cf37,cf49,cf50,cf35,cf16,cf17,cf19],.piece .first eight.row⟩
private def g140 : Goal := ⟨[cf37,cf49,cf50,cf35,cf16,cf20],.piece .first eight.row⟩
private def g141 : Goal := ⟨[cf37,cf49,cf50,cf35,cf23],.piece .first eight.row⟩
private def g142 : Goal := ⟨[cf37,cf51,cf52],.piece .first eight.row⟩
private def g143 : Goal := ⟨[cf37,cf51,cf52,cf2],.piece .first eight.row⟩
private def g144 : Goal := ⟨[cf37,cf51,cf52,cf2,cf3],.piece .first eight.row⟩
private def g145 : Goal := ⟨[cf37,cf51,cf52,cf2,cf3,cf4],.piece .first eight.row⟩
private def g146 : Goal := ⟨[cf37,cf51,cf52,cf2,cf3,cf15],.piece .first eight.row⟩
private def g147 : Goal := ⟨[cf37,cf51,cf52,cf2,cf28],.piece .first eight.row⟩
private def g148 : Goal := ⟨[cf37,cf51,cf52,cf35],.piece .first eight.row⟩
private def g149 : Goal := ⟨[cf37,cf53,cf54],.piece .first eight.row⟩
private def g150 : Goal := ⟨[cf37,cf55,cf38],.piece .first eight.row⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k8 : CertifiedGoal eight := ⟨g8,(fork 0x400017 ⟨(fork 0x4022257 ⟨(fork 0x4222237 ⟨(leaf 15 0xd22af804b33543),(fork 0x4222017 ⟨(leaf 15 0xe28903e04b6dd43),(leaf 58 0x12dff50c004adfd431080001c3cb240f952401fe54914007ec1e48ff616380f8959bb264093be12edf50c4220007)⟩)⟩),(fork 0x200427 ⟨(fork 0x200407 ⟨(leaf 15 0xe22af9c41df3ce2c607e796381f04b34d43),(fork 0x204027 ⟨(leaf 45 0x40d3be81a77c0595d03c5f8959ad8604accd43102cef9140d181fa268e07c12d3350c0204007),(leaf 15 0x4b6cd43)⟩)⟩),(fork 0x204447 ⟨(fork 0x204427 ⟨(leaf 15 0x818301f04b76d43),(leaf 58 0x12b5b24c042566e698008086e04bb6d430012cdb50c0240007)⟩),(fork 0x244447 ⟨(leaf 35 0x1540c2c1facd6d0c04aded43044b1c0f912c703e12f7b50c0244427),(leaf 37 0x166bb262cd75cc59ae698b35dd300a2119c0288487010881dc04b7ed43)⟩)⟩)⟩)⟩),(fork 0x4022257 ⟨(leaf 15 0x34c24507e69849027c04b30543),(leaf 51 0x1a51007c04b685430e2c80fe89c5900fca856c3012b2150c3892063fe79c69027c04b485430008101c0020427)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k9 : CertifiedGoal eight := ⟨g9,(fork 0x4022017 ⟨(fork 0x400017 ⟨(fork 0x4022037 ⟨(fork 0x4222017 ⟨(leaf 26 0xe24ef9c48e1fc2879607c256e6619e58e303f04acd743),(fork 0x4220007 ⟨(leaf 15 0x3cb290f8f2ca03e81838c0fd030a1c1f84b37743),(fork 0x4200007 ⟨(leaf 45 0x894381f012b7dd0c0042566669a461407c12f7dd0c4200017),(leaf 15 0x2050e07c04b7f743)⟩)⟩)⟩),(fork 0x204027 ⟨(leaf 58 0x1e61df3cc280f8591300f84ad6c93010959b9a6020021ba058c07d02ca181f84b337430f24ef9e51207d0308181fa060c07c12b4dd0c0204007),(fork 0x244027 ⟨(fork 0x244007 ⟨(fork 0x644027 ⟨(leaf 15 0x896501f2481c40df04b5b743),(leaf 45 0x1134a03e349a481befce26681f212b5da4c05b651405f8959ada6012220ba481c40df04bdb743)⟩),(leaf 19 0x1540f284facd370d120603e04adb743)⟩),(leaf 37 0x59a6c99640f385facd35ccba489e47d6699a65d344f23eb34dd300a2089c02882470108915d020603e04b7b743)⟩)⟩)⟩),(fork 0x4022037 ⟨(leaf 15 0xd247192f9c694383f38d28607e04b61743),(leaf 55 0x38a240fae81e689f2a81207c12b3324d73cd03eb94481f2a79007c256da698000882e04ba17430e28918ff9e71a5957fcf38b188f812c85d0c0024027)⟩)⟩),(fork 0x4020007 ⟨(fork 0x400017 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(leaf 29 0xf28ef8546000f8425666c9a0610303f04b35f43),(fork 0x4200007 ⟨(leaf 58 0x122c603e04addf43091c401f69220607e606000f82566bc9812f77d0c1230b03e4cf300f84b5df431180001c4200017),(leaf 15 0x112c603e04b7df43)⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(fork 0x640007 ⟨(leaf 47 0x2281607c2db5a4c5bebc9879b683f884accd93019090dc064003716f99a6020021ba481c48df04b4df43),(leaf 44 0x2271b77d134b03e2db5a4c6985531be0959af262df5e4c2404807020800dc5beb698048086e04bcdf43)⟩),(leaf 19 0x103cb03e176af8604acdf43)⟩),(leaf 37 0x79c581f0bb5793176aee62ed5b4c5dabe98050042e01401038084086e04b6df43)⟩)⟩),(leaf 52 0x71a5940fce2ca03e2ecdc0c5dbba18000082e04a85f4301550f030f8256e6c99e40c07c12e17d0c4020017)⟩),(fork 0x400017 ⟨(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(fork 0x157f43 (leaf 58 0x40f28907e16eed262ddde4cc92301f5b6bc98844904e0f28501f212b5b64c4602437118000dc5bb6699724603eb6ccd3010a119c0400437025)),(leaf 56 0x2ddda4c5bbbc9804ad77930100815cc12301f5b6bc98084904e140001b8b776d32e48c07d6dada621124238840086e04bd7f43)⟩),(leaf 31 0xf38903e2a81607d7aef8659140b07ebcd7c317baf8602122138084888e04ad7f43)⟩),(fork 0x177f43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400437 ⟨(leaf 53 0xbd7773179aee62f75dcc40244271009111c5ebb698bcd6d317bada612124138484908e2f5df4cc26781f5e6be98bdd7d31009109c40244472080085c8200207),(leaf 17 0x2f5de4c5e6bc98bdd7930109201c0424827)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x17f43 (fork 1 (fork 1 ⟨closed,(leaf 57 0x6985120fc2f5ec0c5e6d818bddb03000a221c00288a717b660600124438bd7b43179b68600144538bdb34317be68600124338004910e000020b81)⟩)))⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k7 : CertifiedGoal eight := ⟨g7,block_compact (ts:=decode 1 0x4022237) (out:=[g8,g9]) (by decide +kernel) ⟨k8.valid,k9.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k11 : CertifiedGoal eight := ⟨g11,(fork 0x400017 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(fork 0x220407 ⟨(leaf 15 0xe22af8e20503e796201f04b35343),(leaf 57 0x10285101f825b69a1881a77c2ce5d8c59d2b18048402e04acd343102cef902c9141fa2692203f04b4d3430081001c0204027)⟩),(fork 0x224447 ⟨(fork 0x224427 ⟨(leaf 15 0x3ca240fa060a203f40c245114f84b77343),(leaf 57 0x5b66998b7b57301095999a602301038084006e44f240f84f245101faedcd0c1030903e44f34907e12cdcd0c0240007)⟩),(fork 0x204447 ⟨(leaf 45 0x1030b241f9644f104faecd70c5dbae18004482e04f30b2440beadf343016f9ae68964880fc12f7cd0c0204427),(leaf 49 0xf24503e59038413ebb3573176eae6001120b9740e104faecd34c5dba698085412e5d038413ebb35d3176eba6001120b804108ce01042438138914407eb7f343)⟩)⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(leaf 58 0x2069687d140f244f804acd6c33289a07c169840f17e256eb618040080e89e60837c13cd2c417ead33431024efa281e49ff2269038817d13cd106f84f348105fad4cd0c0604007),(leaf 15 0x1e61607cf30b03e816201f40b24407e138c2c417eb73343)⟩),(fork 0x240007 ⟨(leaf 36 0x1e59df0b6cd3316f6ae6012001ba071850e249f04a9c58827c594100f85666c96b33343),(leaf 29 0xf309bbe79277d854f385f953c903e64f240f9095aed2604bb3343)⟩)⟩),(fork 0x244027 ⟨(fork 0x244007 ⟨(leaf 57 0x206141fc5b6b998b7d773010959ada6063311b810440ae89e68e217f04f34c1c433ebdb34302279a3885fc12d6cd0c0644027),(leaf 34 0x50f38918afacd370ca2070e215f5da6e1810587100f85669b86adb343)⟩),(fork 0x17b343 (fork 1 (fork 1 ⟨(leaf 17 0x2cd364c99a3880fd669ae64cd1c407eb34cd300a2091c0422457),(leaf 49 0x59a6c98b34d7316699a62cd374c028822700a2091c04224572878807d769ae654f100faed334ca9e201f5da6e98051044e014412381)⟩)))⟩)⟩)⟩),(fork 0x20407 ⟨(leaf 51 0x34a24837e34a24807e04b613431c59242bf38b24837e44f28407e558bb1812b04d0c388147f8f38d204f87962882fc4b413430018101c0060427),(fork 0x24027 ⟨(leaf 37 0x349203f82671a40817c2558b49812661449017ca2261222df512100f85652c96b21343),(leaf 25 0x2ce94cc59f2b9800840ae71850e217f04ba1343)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k13 : CertifiedGoal eight := ⟨g13,(fork 0x400017 ⟨(fork 0x24427 ⟨(fork 0x224447 ⟨(fork 0x224427 ⟨(leaf 29 0xba048ff05858f385f895baf868183880fd0307105f84ad5b43),(leaf 31 0x16dad262df5e4c024003716f99a6020021ba058e203f40b1c417e138a1c407eb35b43)⟩),(fork 0x204447 ⟨(fork 0x204427 ⟨(fork 0x604447 ⟨(leaf 15 0x44b280fa481c20df05038b2847beb5db43),(leaf 44 0x44d2c3f8b6d6931a55327e0959af262df5e4c0442077020089dc5beb698040900e92070837c140e34417ebddb43)⟩),(leaf 19 0x2a89e209f5dabe1813ca1c407eaddb43)⟩),(leaf 37 0x55038413ebb57932c81c209f5dabb99740e104faed5b4cba03880fd76afa601042338041090e020103b8138a1c407eb7db43)⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(fork 0x640007 ⟨(leaf 54 0x59cb498b39793019000dc59cb998b3a5731672da6052010380c8006e020021ba279a4085fc12878887cb1e273f05652c96b4db43),(leaf 43 0x1034cbbe1672d262ce5e4c08200371672e662ce5dcc59cb69818c040e041001b8048086e04bcdb43)⟩),(leaf 33 0x42558be18140e100f9562f86acdb43)⟩),(fork 0x16db43 (fork 1 (fork 1 ⟨(leaf 47 0xc2e207f212ac5e4c042558bb983271a408b7c84ab16d300a0081c0420437),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x420437 ⟨(leaf 47 0x212ac5dcc1c48403e42558b698084ab17d300a0085c0280207),(leaf 15 0x34c881fc84ab1793)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x24427 ⟨(leaf 47 0x1672d262ce5e4c008227716749a600124039e69620df04d2ca105fae16d0c3891c7f8e24703e79a58837c12c16d0c0064447),(leaf 36 0x694481f0ab33030b90201f0956e686000020b811566606a85b43)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k14 : CertifiedGoal eight := ⟨g14,(fork 0x400017 ⟨(fork 0x204447 ⟨(fork 0x204427 ⟨(fork 0x604447 ⟨(fork 0x157b43 (fork 1 (fork 1 ⟨(leaf 12 0x153892042be54e139f82b3364b),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x400437 ⟨(leaf 47 0x5bbb998b6d7330009119c5bb6b98b6cd7316f9ae60214223808508ce2dddb4c5b6b698b7d6d30109209c04248470281011c0604407),(leaf 29 0xb7769316dad2602124238b7779316daf262df5e4c0228c47008a319c0604407)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0x1d7b43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x204807 ⟨(leaf 47 0x5bbb998b6d7330009119c5bbbb98b6d77316faee6041000b8104000e2dddb4c5b6b698b7d6d3008a319c0228c870301a9dc0802277),(leaf 29 0xb7769316dad2601146438b7779316daf262df5e4c04248070109209c0802277)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0xd7b43 (fork 1 (fork 1 ⟨(leaf 43 0x2a69607c256bbe1858f34b07e12b35f0c0b3370c84add7c30109109c0424447),(leaf 53 0x172c603e12b5df0c30896303f0959af860599b864256ebe18084884e021222381)⟩)))⟩),(fork 0x177b43 (fork 1 (fork 1 ⟨(fork 0x402077 ⟨(fork 0x208487 ⟨(leaf 43 0x95aeda61740c03e12b35b4c0b5e90c84add6d30108105c0420407),(leaf 47 0x256bbb985d0300f84acd77302d76c32d6cc3008c341c84add773000a219c0028887)⟩),(leaf 43 0x2aa1807c256bbc985953cc07e12b35e4c2ba67e7eb5ad0c84add7930109201c0424827)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x402077 ⟨(fork 0x208487 ⟨(fork 0x208467 ⟨(leaf 51 0x95aefa61a4c603e12b35f4c0b5b70cb5f70c04204172d7b430009119c84add7d3000a219c0028887),(leaf 47 0x256bb698693180f84acd6d302d7a432d7cc30091001c84add6d30108105c0420407)⟩),(leaf 51 0x95aeee61948603e12b35dcc0b5db0cb5b30cb5f30c0230ce7008c341c84add773000a219c0028887)⟩),(leaf 43 0x2eb0c07c256bbc9861744607e12b35e4c2dae9e7eb5ad0c84add7930109201c0424827)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x17b43 (fork 1 (fork 1 ⟨(leaf 41 0x26616483f012b6960d434b241f922c9101f84256b6c1a8616483f24592203f54d100f84accd83000a121c0042277),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x417 ⟨(fork 0x42277 ⟨(fork 0x24867 ⟨(leaf 25 0x61344d13ecb089a27cca0201f095b6b86012b7d70c0024847),(leaf 41 0x309a2689f0212b5f70d9512344fb4ca4689f3488807c2566ee19a65240d83e04adddc3000a219c0028887)⟩),(leaf 12 0x2c89e683f58f340fa879207d720403ebaa59047c4ade5c3)⟩),(leaf 54 0x256d2c1ae81c683f2a71207c212b5b60d844e341f9638903eca0201f09599b06c2279c699f2c71207c12b7360c0028467000a121c0042277)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k12 : CertifiedGoal eight := ⟨g12,block_compact (ts:=decode 1 0x24447) (out:=[g13,g14]) (by decide +kernel) ⟨k13.valid,k14.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k10 : CertifiedGoal eight := ⟨g10,block_compact (ts:=decode 1 0x20427) (out:=[g11,g12]) (by decide +kernel) ⟨k11.valid,k12.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k6 : CertifiedGoal eight := ⟨g6,block_compact (ts:=decode 1 0x4002257) (out:=[g7,g10]) (by decide +kernel) ⟨k7.valid,k10.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k15 : CertifiedGoal eight := ⟨g15,(fork 0x400017 ⟨(fork 0x4002257 ⟨(fork 0x4202237 ⟨(fork 0x4202257 ⟨(leaf 15 0x34c24607e34c24513e04b25143),(leaf 58 0x1c694403f34a143f9c694403f34a140f81296c50c38b151f943ce2884fe02564bc1812a4c50c3ce2c91d6f9e71a5917fcf38d2c8bfe04b131430080101c0200427)⟩),(fork 0x4202017 ⟨(fork 0x4202037 ⟨(leaf 15 0x1a40e2abf34a20715ef9c690383f3481c507e04a5d943),(leaf 47 0x59cb618b3a4c30001905c59d2e1808044ae04aed9431e71650eb7ce28714df8e287141f81293650c0204027)⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(leaf 29 0x1e71648e17ce2c91c50be79c58e0fc30aa81fc4256ebe19e71a48df04af7943),(leaf 31 0xe34b141f9c38a07c5db4819544f288faede40c04020772879a509f5db4a18000082e04ab7943)⟩),(leaf 49 0xd30503e347140f8bb7313176da26200103b9438c0febb75732a81e711f5dba699644f388faedd74cb2479c0fd76e6a6410111b9040042e41001038480086e04b3f943)⟩)⟩)⟩),(fork 0x200427 ⟨(fork 0x200407 ⟨(leaf 58 0x1a5122abf34a245a7e34a24507e04a5c9431c5922abf38b24557e79c68ad7cb1e70a0fc5d5340f89592d8604a949430e18547e79c68ad7cf38d144f8796308dfc4b149430180101c0600427),(leaf 56 0x694281f0b397631674ac6020502b9c6144085fc12bb250c69848e2dbf349143f90349141f9562d860401594991a93250c0204027)⟩),(fork 0x204447 ⟨(fork 0x204427 ⟨(leaf 58 0x79c6942c7f0e28503e2e81e51ff5d03ca3fe12b35b0c5d65503c2f9928503ed2ea93f5858e345f895bad8601004139e69620df3cd2c41be134b28417eaf69430e2050fe79c68a27ce20503e79a58837c1295a50c0604447),(leaf 34 0x34c287142f8b34d83176cb86049a060a0fc05664b06ab6943)⟩),(fork 0x13e943 (fork 1 (fork 1 ⟨(leaf 17 0x2ccd64c599ab9912c403eb334d30082121c0402077),(leaf 49 0x2471207d66bb264cc140facd75cca18281f59ae699430503eb35dd30082119c0208487010081dc91a58827d76eae64cd2c413ebb74d326696209f5dbae9804108ce010424381)⟩)))⟩)⟩)⟩),(fork 0x4002257 ⟨(fork 0x4006257 ⟨(leaf 48 0xa016c3009500986000320b804ac01431830a07cc18503e012d0050c4006277),(leaf 15 0x30b2074be2c81c6142f804b60143)⟩),(fork 0x2407 ⟨(leaf 30 0x58c281f1118503e09500a66011402c96b20143),(leaf 39 0x2c818507e1548d285f84a01693486140f8aa4501f09402f26000211b804ba0143)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k5 : CertifiedGoal eight := ⟨g5,block_compact (ts:=decode 1 0x40017) (out:=[g6,g15]) (by decide +kernel) ⟨k6.valid,k15.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k20 : CertifiedGoal eight := ⟨g20,(fork 0x400017 ⟨(fork 0x4022037 ⟨(fork 0x4222017 ⟨(leaf 15 0xe24610df9c49df389180f9e588183f04b4d5c3),(fork 0x4220007 ⟨(leaf 45 0x81430ff01095afae604bb75c3081650ff40b280fa268c07c12ddd70c4220017),(leaf 31 0x2050c07d110303e04b7f5c3081a6140fd110303e44f280f84f34c281fab7d70c4200007)⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(fork 0x604007 ⟨(leaf 15 0x112891fe89448e7fd2450244fa4712403f04b535c3),(leaf 45 0x89c6146fd140e286f8084ad77630109599ac611202138140e30717ead35c3)⟩),(leaf 15 0x1034c28dfa069807d034c03e04b735c3)⟩),(leaf 42 0x1034a03e8143a1f0b224080fc256b699813cd2ca1d6faecd70c40c283fa06983fd03040c1fa279a5905fc12ccd70c0240007)⟩),(fork 0x244027 ⟨(leaf 55 0xb2079a515f5abee19640f284b3eb4ddc31101895d12040c1f813cc2c81035feadb5c31034a03e81a587f0165740f17e256b6b9a259007c12f6d70c0244007),(leaf 49 0x5abeb98b4dd73101088dc5abe698b4dcd3110a81dc5abee98b4ddd3101088dc028822700a2091d02040c1f8138710307eb7b5c3)⟩)⟩)⟩),(leaf 42 0x34a24713e69448e7fc26710183f59434c17e25666999c408183f04c1c40c1fac8570c34918417e69230ff38d2840c2f812b0570c4022037)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k21 : CertifiedGoal eight := ⟨g21,(fork 0x4020007 ⟨(fork 0x400017 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 45 0x40a20707e0212b5b58c05a6103c5f8959ad86002010b913481d2f84ad5dc3),(leaf 37 0x2ddb4cc5bbeb98b6dd73119088dc5b666980c8040e012001ba2610383f44c2074be13cb20707eb35dc3)⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(leaf 15 0x1230b03e04b5ddc3),(fork 0x1dddc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 55 0x5bbb998b7777336aa45b7f5b6bb98508446e0212b5b5cc242042701095aeda668b100fadb5b4c42420371b00081c2800037),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 25 0x1120703e5d348d07ebdd7c317b9b8600102138140b20707eadddc3)⟩),(leaf 49 0x4081c0f8bdd77317b9ae600102139851103ebdd6d317b99a632104139851103ebdd7d317b9ba600102139040042e4100103813cb20707eb7ddc3)⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(fork 0x640007 ⟨(leaf 37 0x4502c0f8b6d73316d9ae62df35cc840267716fada6052010380c8006e92071237c140710307eb4ddc3),(leaf 37 0x89a581f44e36ef8b6d73316daee62df5dcc482225716fada606301038104006e04bcddc3)⟩),(leaf 29 0x4256ebe1813c710307eacddc3)⟩),(fork 0x16ddc3 (fork 1 (fork 1 ⟨closed,(leaf 57 0x79c581f01095baee60e24381f212b75b4c04256ebe98050042e014010381)⟩)))⟩)⟩),(fork 0x4020017 ⟨(leaf 53 0x3ce280f8b6cd3316dbae62ded5cc208201716f99a630601038410006e40e300f84b85dc30f28803e79440e97cf2881c1f812c1770c4060007),(leaf 39 0x1c59407ce34b281f804adb3430095be686200102b8134710307ea85dc3)⟩)⟩),(fork 0x400017 ⟨(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(leaf 43 0x16eee662ddb5ccc26812dfd6d9ae6621132b8b776d33048807d6dada6421101b8940040e230001b813c710307eb57dc3),(leaf 43 0x40c240f85bbb998b77773309a04b7f5b6bb98904446e2dddb4cc12201f5b6b699844406e36001038500006e04bd7dc3)⟩),(leaf 57 0x1830303e12b5df0c32918183f0959af8617d8916485f599b864256ebe1908444ae421111b8138710307ead7dc3)⟩),(fork 0x177dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8200207 ⟨(fork 0x8200217 ⟨(leaf 47 0x95aefa61a4d12c1f84acd7d302d6dc32d7dc31108815c84add7d33008895cc022237),(leaf 43 0x95aeda61a4c303e12b35b4c0b5f30c84add6d31108815c4422037)⟩),(leaf 51 0x95aeee61948303e12b35dcc0b5db0cb5b30cb5f30d4222657508898dc84add7733008895cc022237)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x17dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8022017 ⟨(leaf 25 0x95b6b86012b7d70c8022037),(leaf 41 0x173ce9be084ad7dc361340f3a0fb0ba0783f02566ee1985cf03e04adddc33008895cc022237)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k19 : CertifiedGoal eight := ⟨g19,block_compact (ts:=decode 1 0x4022017) (out:=[g20,g21]) (by decide +kernel) ⟨k20.valid,k21.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k23 : CertifiedGoal eight := ⟨g23,(fork 0x400017 ⟨(fork 0x24007 ⟨(fork 0x224027 ⟨(fork 0x224007 ⟨(fork 0x624027 ⟨(fork 0x624007 ⟨(leaf 15 0x112470fe89230ff24712283f04b54dc3),(fork 0xd4dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x40217 ⟨(leaf 28 0x1095aed86012b35f0c0040237),(leaf 31 0x1095aeec60212b5b58c2240427)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 15 0x1034c1cdfa069807d034c03e04f34c18533eb74dc3)⟩),(fork 0x240007 ⟨(leaf 54 0x81a61497c5bbb498b6d793009000dc5bb6998b77d7316ed9a603201038048006e020021ba279a58a5fc12c79850657c05666c96b34dc3),(leaf 42 0x81a381f4063be1b6170fe212b5da4c0256b6998008086e04bb4dc3)⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(leaf 15 0x112ca03e92070a37d240e2c1f84b5cdc3),(fork 0x1dcdc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x204417 ⟨(leaf 49 0x2dddccc5bbbb980bce2280bf12b5b5cc242042716eeda602f2c881f12b5db4c0224427030188dc0802057),(leaf 24 0x2ddda4c3899a59bf75b400f895aef2665348a23eb6d793111181dc0802057)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 46 0xb4cdc32c81e68e57d6afb86101221396491301faf75f0cb2278a1fbf5e66e18404888e042ca267cbf54f287f85699b86adcdc3)⟩),(fork 0x17cdc3 (fork 1 (fork 1 ⟨(leaf 17 0x2d3364ca1c50b4fd699ae650e285a7eb4ccd30082091c0402457),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 41 0x55140e14cfaf75e4cba6801f5eebb99740e143f7ebccd730809111cc28801f5eeb698bcccd30908a01cc28801f5eebe98bccdd30809111c02082270082091c0402457),(leaf 41 0xb4cd932e794389f5a66b9973ca03eb57d730809109c5a66699844f1feb57cd30908a05c5a66e98b57dd30809109c02082270082091c0402457),closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(fork 0x640007 ⟨(leaf 54 0x40c24717e81848ff16dad262df5e4c064003716eee662ddb5cc5b6b698148040e032001b8080086e89e690297f04b1e48627c05666c96b4cdc3),(leaf 43 0x40d3076fe81a65df16dad262df5e4c082003716eee662ddddcc5b6b69818c040e041001b8048086e04bccdc3)⟩),(leaf 17 0xf38a1c8f9e714383f7b75f0c0bdbaf86accdc3)⟩),(fork 0x16cdc3 (fork 1 (fork 1 ⟨(leaf 57 0xba877ebaa7941fad6b43212b75e4c0b5db0cb5b30c42c2637212b75dcc0b5e90c84add6d300a0081c0420437),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x420437 ⟨(fork 0x280207 ⟨(leaf 47 0x2d7a432d7cc308a1001c84add6d302d6dc32d7dc31108815cb5ed0c4002217212b75f4c0280217),(leaf 25 0xb5db0cb5b30cb5f30c42c265710b098dc84add773)⟩),(leaf 17 0x32b1dfb6ca6707eb5ad0c84add793)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x24007 ⟨(fork 0x64027 ⟨(leaf 53 0x1c48e311f389187f8bacaa0785f3281e689f2c2c681f12b35a4c2a81e712cfc256b6998008086e04a1a48627c05666c96b04dc3),(leaf 43 0x38b2891ccf9c59448bf16dad262df5e4c008205716eda662ddf5cc5b66698018c46e004102b8004882e04b84dc3)⟩),(fork 0x84dc3 (fork 1 (fork 1 ⟨(leaf 12 0x898481f22612183f04acdb03),(leaf 48 0xd30a2475be698512385f143c903e095bb606012b36d0c0256eda1900044ee000020b81)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k24 : CertifiedGoal eight := ⟨g24,(fork 0x400017 ⟨(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(fork 0x156dc3 (fork 1 (leaf 58 0x3cc2481edf85bbb498b777932e8a0403f5b6bc98844802e030200b8b7773316edae62dddb4c0a042270181005c04004370254e2480caf80accd92d))),(leaf 49 0x7985903dbf0b7769316eef265d140807eb6d793110800dc080205716eee662ddddcc5bbb698180c46e040102b8040882e04bd6dc3)⟩),(fork 0xd6dc3 (fork 1 (fork 1 ⟨(leaf 25 0x2a58e183f095aef861520703e12b35f0c4420217),(leaf 48 0xe3481c8f9c68e07c2e58e183f095aef861820703e12b35f0c3040e07c256ebe18884046e221010b81)⟩)))⟩),(fork 0x176dc3 (fork 1 (fork 1 ⟨(fork 0x402457 ⟨(leaf 51 0x2c38607c256bbb985881c0f84acd7731009081c2c71a60617c256bb69858e34c20af84acd6d3110880dc0208247),(leaf 25 0x2aa0e183f59550a07e256bbc9855420713e12b35e4c4420037)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x402457 ⟨(fork 0x208247 ⟨(fork 0x208227 ⟨(leaf 38 0x651280f84ad77d30d268940fc2566be986881c0f84add7d31009085c4024207),(leaf 38 0x191c303e12b5db4c34810383f0959ada61a4081c1f84add6d31108815c4422037)⟩),(leaf 38 0x181c303e12b5ddcc3240e07c2566bb986481c0f84add7731009085c4024207)⟩),(leaf 38 0x1758e30a2be12b5de4c30ba2718557f0959af26185c81c4f84add7931108015c4420037)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x16dc3 (fork 1 (fork 1 ⟨(leaf 28 0x4912c913e1095adb062489859257c12b3360c8020617),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x417 ⟨(leaf 41 0x84ad7dc32a81a583f02566ee19534803e04adddc31009085c4024207),(leaf 41 0x2871207c212b5b60c54e240fb078e07c25666c18a9c481f04adcd83200818dc8020617)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k22 : CertifiedGoal eight := ⟨g22,block_compact (ts:=decode 1 0x24027) (out:=[g23,g24]) (by decide +kernel) ⟨k23.valid,k24.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k18 : CertifiedGoal eight := ⟨g18,block_compact (ts:=decode 1 0x4002037) (out:=[g19,g22]) (by decide +kernel) ⟨k19.valid,k22.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k25 : CertifiedGoal eight := ⟨g25,(fork 0x400017 ⟨(fork 0x4002037 ⟨(fork 0x4202017 ⟨(leaf 45 0xd288184f9a51031bf0ba8987f5d538c17e42566bb181293170c34718473e68e307f38d2840c2f812a5170c4202037),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(leaf 15 0x3c920613e79240c2fc04a565c3),(leaf 45 0x1e716303f3ce2c607e3cb20607e658591402f8d32a2037c84ad77633081620bf34bac1fda654406f96574c0f89599ac656002139038c218f84af65c3)⟩),(leaf 25 0x1c58c07ca1c696327f5abee18b4ddc32001895cf10303e04ab65c3)⟩),(leaf 49 0x34c180f8a1a301f5abeb98b4dd732001895caa28140fd6af9a62d3734c04060572a8a0503f5abee98b4ddd32001895c82002172080081ce10303e04b3e5c3)⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(fork 0x525c3 (fork 1 (fork 1 ⟨(leaf 5 0xa13323),(leaf 53 0x71038c2fc50bbb1985103c1f9a5d60fe21285b58c2a044470d2eb07f6da4c613e4250bb61a688e28067ca857c30181085c060420701)⟩))),(leaf 57 0x1c59440c67c50bbb1985103c1f821285b58c2c0641706da4c613e4250bb61a689428067ca177c30200895c08022370f34b146f84af25c3)⟩),(leaf 39 0x698510329f142db0658c288194f985540fec92281f21285f70c000041701142db06ab25c3)⟩),(fork 0x13a5c3 (fork 1 (fork 1 ⟨(leaf 57 0x44c180f9130603e9a277eb32d0c84a17d9302d77c32d6dc30083091c84a17d732aa24303f289e203eb4ed0c84a17cd30082091c0402457),(fork 1 ⟨closed,closed,closed,closed,closed,closed,(fork 0x402457 ⟨(fork 0x208247 ⟨(leaf 39 0xa92301f2baa503eb4ed0c84a17cd30ad0cbeb36d0cb76d0c020820721285f74c0208227),(leaf 25 0xb5df0cb5b70cb5f70c020c2270083091c84a17d73)⟩),(leaf 17 0x1538d2c92be0b72d0c84a17d93)⟩),closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x4002037 ⟨(leaf 55 0x61038c205f009509a662640e303f59320300cf84a85d730802001c04b805c30d30b244f3e012c0170c4006037),(leaf 41 0x1448f03e2524981888e301f04ac9343011492606a805c3)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k17 : CertifiedGoal eight := ⟨g17,block_compact (ts:=decode 1 0x40017) (out:=[g18,g25]) (by decide +kernel) ⟨k18.valid,k25.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k29 : CertifiedGoal eight := ⟨g29,(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(fork 0x4620007 ⟨(leaf 53 0x103cd158f8b7776316edac611202138b776c316daf86002011b8008042e44f30563e12b55f0c2040c28bf408180fa269007d13481850be12d55f0c4620017),(leaf 15 0x79858c285f3cc2c0fa058c07d02c6145f84b757c3)⟩),(fork 0x240007 ⟨(leaf 54 0x79c58a0fc5bbb498b6d793009000dc5bb6998b77d7316ed9a603201038048006e020021b812a71648617c05666c96b357c3),(fork 0x1b57c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x40437 ⟨(leaf 49 0xb76d3316efae60212b5f5cc446201716ed9a60212b5b34c80222370118081c0420037),(leaf 27 0x2ddda4c5bbbc98084ad7793110890dc0420037)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(leaf 15 0x1028903e04b5d7c3),(leaf 55 0x81850a27c5bbb498b7779316daf26122001b8500006e2dddccc5bbbb99928303eb76d730908109c5bbb698d80040e140001b8840086e04bdd7c3)⟩),(fork 0xdd7c3 (fork 1 (fork 1 ⟨(leaf 8 0xb6cdc37b3370c8062407),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x20427 ⟨(leaf 44 0x16d9b86f666e198490385faf3370c80624172018901c5bbee18636a8483f5baf864256bee19840e2c4faf5f70c44220371108805c0020407),(leaf 14 0x5bebe1bdbaf865d038b13ebdd7c3110880dc4422017)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x17d7c3 (fork 1 (fork 1 ⟨(fork 0x2400437 ⟨(leaf 47 0x16d9ae605aed86425666b9900c480e2db334c0b5b30c84acccd32018901c8200207),(leaf 23 0x2db364c0b34f0caeb2a583f12b3364c8062407)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400437 ⟨(fork 0x8200207 ⟨(fork 0x8200217 ⟨(fork 0x20427 ⟨(fork 0x20407 ⟨(leaf 33 0x5bbee98166be196ebe18048842e4256bee98bd7dd3200880dc8022017),(leaf 33 0x5b66e98166be196ebe18040800e425666e99a51240f5bebccdd32018905c8062407)⟩),(leaf 37 0x5bebe98166be196b6e196bee18c88006e322000b9095bafa665240f23ebdd7d3200880dc8022017)⟩),(fork 0x6420827 ⟨(fork 0x6420807 ⟨(leaf 29 0x16ef9a605ad9864256be698bd7cd3010890dc0422417),(leaf 29 0x5b6669816b6619095999a669440f23ebcccd32018905c8062407)⟩),(leaf 29 0x16fada605af9864256eb698bdd6d3010890dc0422417)⟩)⟩),(fork 0x20427 ⟨(fork 0x20407 ⟨(leaf 29 0x16efae605aed864256beb98bd7d73200880dc8022017),(leaf 29 0x16d9ae605aed86425666b98bccd732018905c8062407)⟩),(leaf 37 0x16faee605aed865ad9865af986810132ba0404c6e4256ebb98bdd773200880dc8022017)⟩)⟩),(fork 0x2420807 ⟨(leaf 29 0x16d9b2605ba786425666c98bccd932018905c8062407),(leaf 33 0x5bebc981669e196e9e188c0844e4256ebc98bdd7931108915c4422437)⟩)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(fork 0x640007 ⟨(leaf 54 0x1e49007c5b6b498b7d793019000dc5bbb998b76d7316dada6052010380c8006e020021ba071838df04a9c4060fc05666c96b4d7c3),(leaf 43 0x3cb240f9e59207c5b6b498b7d793020800dc5bbb998b7777316dada606301038104006e012021ba071838df04bcd7c3)⟩),(leaf 23 0x71a48a0fc5bebe18116faf86acd7c3)⟩),(leaf 53 0xd309141f8b7d79316faee62df5b4c5bebe98050042e01401038084086e045bebc98b7d77316fada601401038084086eb6d7c3)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k30 : CertifiedGoal eight := ⟨g30,(fork 0x4020017 ⟨(fork 0x4060007 ⟨(fork 0x1057c3 (fork 1 (fork 1 ⟨(leaf 12 0x4cc20307e02b3364b),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x40437 ⟨(leaf 49 0xb76d3316efae66995d2382f8212b5f5cc80a201716d99a60212b3334c40224071028081c4060037),(leaf 27 0x2db5a4c5bebc9b081e703f2eb2279c57cdb4ca027c84add793201890dc4060037)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 43 0x16dad262df5e4c208003716eda662ddf5cc5b66698c18040e104001b8804086e04b857c3)⟩),(leaf 35 0xc24803e616490285f16fb6062db6d0c5beda1880004ae000020b8116db606a857c3)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k28 : CertifiedGoal eight := ⟨g28,block_compact (ts:=decode 1 0x400017) (out:=[g29,g30]) (by decide +kernel) ⟨k29.valid,k30.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k31 : CertifiedGoal eight := ⟨g31,(fork 0x400017 ⟨(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(fork 0x1577c3 (fork 1 (leaf 58 0x16eed262ddde4c5b6bc99044006e230001b8b7773316edae62dddb4c4a00207118000dc04004370250d2070c2f80accd92d))),(leaf 49 0x1c50e07c2ddda4c5bbbc98b6d793110800dc280003716eee662ddddcc5bbb698d80040e140001b8840086e79a593f04bd77c3)⟩),(leaf 41 0xd30503e2dddf0c5b6be18b7d7c3110808dc4420217022dddf0c5b6be18884042ead77c3)⟩),(fork 0x1777c3 (fork 1 (fork 1 ⟨(leaf 35 0x16eef262db5e4c442003716eeee62db5dcc802021716eeda62db5b4c04200172080081c2400437),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400437 ⟨(leaf 53 0xb7777316daee62df5dcc80202372008085c5bbb698b6d6d316fada6021001b8084002e2dddf4c5b6be98b7d7d3200808dc80202172080085c8200207),(leaf 17 0x2ddde4c5b6bc98b7d7931108015c4420037)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x177c3 (leaf 58 0x1640e07cb288141f8b76d8316d9b062df360c80206372008185c5bbee18b6ddc316fbb86401011b9004042e000020b8116edb062db360c80206175))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k27 : CertifiedGoal eight := ⟨g27,block_compact (ts:=decode 1 0x4020007) (out:=[g28,g31]) (by decide +kernel) ⟨k28.valid,k31.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k32 : CertifiedGoal eight := ⟨g32,(fork 0x400017 ⟨(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(fork 0x517c3 (fork 1 (fork 1 ⟨(leaf 12 0x4d1307199f82b33323),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4600217 ⟨(leaf 40 0x5bbb619838c03e084ad76c31000901c5b6be1804acd7c31100901c4600237),(leaf 43 0x2a69831ff5bbbb18084ad77632180805c5bb6b18084ad6d63210088dc0a00427)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0xf17c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2800217 ⟨(leaf 40 0x16eed860212b5db0c400240716eef8661740e1be04ad77c30200805c2800237),(leaf 43 0x5bbbb18084ad77630200805c5bb6b18084ad6d63308088dcac00427)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0xb17c3 (fork 1 (fork 1 ⟨(leaf 34 0x2ddb60d55123060be5132c61be1095adb065544c913e02b56d83200088dc8002217),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 55 0x5bb6c1b0baa79aa7cb9c301f084ad6d83286961fd7adb06400111b9000442e2ddf70cb9e681f32b2a1fc4256bee19434b204faf5f70c44020371100805c0000417),(leaf 11 0x2471858d3fd6adb0648c2c9193fad5f70c0000417),closed,closed,closed⟩)⟩)))⟩),(fork 0x1397c3 (fork 1 (fork 1 ⟨(fork 0x2400437 ⟨(fork 0x8200207 ⟨(leaf 29 0x5bbe69816b6619095af9a648e30a13eb57cd3010090dc0402417),(leaf 29 0x16efae605aed864256beb99238a0feb57d73200080dc8002017)⟩),(leaf 29 0x16efb26916307f2858c07c59a7864256bec98b57d931100915c4402437)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400437 ⟨(fork 0x8200207 ⟨(fork 0x8200217 ⟨(leaf 33 0x5bbee98166be196ebe18040842e4256bee98bd7dd3200080dc8002017),(leaf 29 0x16ef9a605ad9864256be698bd7cd3010090dc0402417)⟩),(leaf 29 0x16efae605aed864256beb98bd7d73200080dc8002017)⟩),(leaf 29 0x16efb26a1c6982fcb1c6982fc5ba7864256bec98bd7d931100915c4402437)⟩),(leaf 23 0x2259440c9fd6afb2648b2863feb57d732679650d3fd6af9a64cf34b199fad5f74c82002172080081c2400437),closed,closed,closed⟩)⟩)))⟩),(fork 0x17c3 (fork 1 (fork 1 ⟨(leaf 18 0x3ce1c60c2fa47bbf056f6606296cc0c8002037),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 40 0x5bd981891a6160fd549df84adb303200080dc5bd9a1891a581f084adb343200080dc0000417),(leaf 27 0x2a4cc0c487180f84252d9a18a933432000895c0000417),closed,closed,closed⟩)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k26 : CertifiedGoal eight := ⟨g26,block_compact (ts:=decode 1 0x40017) (out:=[g27,g32]) (by decide +kernel) ⟨k27.valid,k32.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k16 : CertifiedGoal eight := ⟨g16,block_compact (ts:=decode 1 0x4002017) (out:=[g17,g26]) (by decide +kernel) ⟨k17.valid,k26.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k4 : CertifiedGoal eight := ⟨g4,block_compact (ts:=decode 1 0x4002237) (out:=[g5,g16]) (by decide +kernel) ⟨k5.valid,k16.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k37 : CertifiedGoal eight := ⟨g37,(fork 0x400017 ⟨(fork 0x22417 ⟨(fork 0x222407 ⟨(fork 0x222417 ⟨(leaf 15 0x71077ce20503e796101f04b354c3),(leaf 57 0x96da9861034ef8b6cd6316f6ac6012000b812b3530c2059287d02c9141fa2692103f04b4d4c30081001c0204027)⟩),(fork 0x220427 ⟨(fork 0x220407 ⟨(leaf 15 0x1e5123fcf28903e8182840fd030914253e138c2891425feb774c3),(fork 0x240007 ⟨(leaf 15 0x81848ff40c240fa279a5845fd13cd241f84f34c24253eb374c3),(leaf 43 0x409147f8b73d3300b492007c4ad3d730109081c5b5ab9800cc82e021001ba279a5845fc13c914207ebb74c3)⟩)⟩),(fork 0x200427 ⟨(leaf 45 0x40c2c907e2f6d30cb24681f5efa618044d02e44f240f84f30b2420beadf4c3081a59227c5b6eb9813cd2c9082faf7d30c0200407),(leaf 37 0x3c9140f9640e242cfebdb57317beae6001321b9640e242cfebdb4d32c9223fd7be9a6021303b8040088e04b7f4c3)⟩)⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(leaf 58 0x40d2c9182f83481e1fc4ad6d6301095afac6012000b913cc1822fe13cd2c608cfab4d30c2049031ff2269038417d13cd1822fe13cd20608cfad4d30c0604007),(leaf 15 0x798581f3cc2c0f902c6081f84e30b18233eb734c3)⟩),(fork 0x240007 ⟨(leaf 36 0xf30b1fe2dcf4cc5b5ab98048006e81c61438527c1005665a96b334c3),(leaf 26 0x792321f060f380f895a7a6604bb34c3)⟩)⟩),(fork 0x244027 ⟨(fork 0x244007 ⟨(leaf 57 0x206141fc5bb6998b6cd7301652400f895afae6021000b810440ae89e68e117f04f34c1c233ebdb4c302279a3845fc12d6d30c0644027),(leaf 34 0x143ce0c4fad5f30ca2070427d7bb9860414387081f8569b986adb4c3)⟩),(leaf 45 0x16afae650e2c707eb57cd300a2091ca1e68e115f5eeeb99440f3470b6faf7734c0288247022d375cc5a6e698051048eb7b4c3)⟩)⟩)⟩),(fork 0x22417 ⟨(leaf 58 0x1a512453f1a51241bf34a24807e04b614c30f38d21af9c59241bf0b94101f09599ac604ac14c3071028ff3ce34813e04b414c30018905c0062407),(fork 0x24027 ⟨(leaf 37 0x1a49031ff099c61037d634c03e2569e9981005665a96b214c3),(leaf 25 0x2dad4cc5b7ab9800840ae71850e117f04ba14c3)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k38 : CertifiedGoal eight := ⟨g38,(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(leaf 55 0x3cc287182f8b73d3316e7ae6012001ba058e30417d02c71827be138a1c6082facd730c1e48e303f016163ce17e256beb1a060e30417d03071827be12b5730c0220407),(fork 0x200427 ⟨(fork 0x200407 ⟨(leaf 57 0x89a587f16eda662ddb5cc05a4d103e256beb98084002e040012ba481c10df05038d085faf7730c112ca03e92070437c140e2ca09efad7730c0600427),(leaf 25 0x101c603e5913c60b3faf3730cb24381f5eee618008406e04f2871820beaddcc3)⟩),(leaf 37 0x3c7180f9640e182cfebcdd732c90e07d7bbae6002101b9640e182cfebcdcd317bb9a6022113b8040088e04e2871820beb7dcc3)⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(fork 0x640007 ⟨(leaf 54 0x206123fc5bb6998b6cd330100805c5bbeb98b6dd730190805c5bdab98148402e032001ba279a4045fc1005666e96b4dcc3),(leaf 43 0x81a65df16eee662db5ccc000200716eeee62db5dcc5bebb98104406e041100b8104006e04bcdcc3)⟩),(leaf 43 0x1e50c07c1a18203e4256e661810606080f9095b9986acdcc3)⟩),(fork 0x16dcc3 (fork 1 (fork 1 ⟨(leaf 31 0x606080f9095b9ae60c0c101f212b7334c0280207),(leaf 41 0x38a180f83430407c84adcd730686080f9095b99a6014010381)⟩)))⟩)⟩),(fork 0x20407 ⟨(leaf 47 0x16e7a662dcf5cc5b5ab98010446e004012b9e69610df04b85cc3071238c97ce247181f8134b1c609efac1730c0060427),(leaf 50 0xd289181f804acb34300959e686000121b81009596686a85cc3)⟩)⟩),(fork 0x400017 ⟨(fork 0x200427 ⟨(fork 0x200407 ⟨(fork 0x600427 ⟨(leaf 42 0x16eda662ddf5cc5b6eb980c4504e030020b81058c080f85666e96b57cc3),(leaf 31 0x5bbb998b7777316daee6041100b810004ae04bd7cc3)⟩),(fork 0xd7cc3 (fork 1 (fork 1 ⟨(leaf 35 0x251b2fad6cc3212b5b30c28232facccc3212b3330c0422407),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 51 0x138d97d6b6619095ad986159197d666619095999860da25040fc84adccc30108905c0422407),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x177cc3 (fork 1 (fork 1 ⟨(fork 0x200447 ⟨(leaf 35 0xb5b30c84ad6cd302d6cc3212b3334c0022827),(leaf 35 0xb5db0c84ad6d7302d76c3212b335cc0022827)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x200447 ⟨(leaf 51 0x16b6619095ad9a605ad9864256666983688407c84adccd30008a01c0022827),(leaf 51 0x16bb619095adae605aed86425666b983688407c84adcd730008a01c0022827)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x17cc3 (fork 1 (fork 1 ⟨(leaf 28 0x1138c241f81095a7b861430203e12b2d70c0022827),(leaf 51 0x1848c07c042569ee19758f344f9738203e12b2d70c02567ae18004500e001141381)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k36 : CertifiedGoal eight := ⟨g36,block_compact (ts:=decode 1 0x22407) (out:=[g37,g38]) (by decide +kernel) ⟨k37.valid,k38.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k39 : CertifiedGoal eight := ⟨g39,(fork 0x24027 ⟨(fork 0x400017 ⟨(fork 0x24007 ⟨(fork 0x224027 ⟨(fork 0x224007 ⟨(fork 0x624027 ⟨(leaf 58 0x1034b141f83481e1fc4ad6d6301095afac6012000b813cd2c5102dbead4cc3081028ff2269020417c12d5330c0624007),(leaf 15 0x798581f3cc2c0f902c510233e138c2c5102dbeb74cc3)⟩),(fork 0x240007 ⟨(leaf 36 0x3cc2c94be2dcf4cc5b9eb98048006e81c61420527c1005665a96b34cc3),(leaf 26 0x1e29df060f380f895a7a6604bb4cc3)⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(leaf 57 0x206141fc5bb6998b76d7301652400f895afae6021000b810040ae89e688117f04f34c10233ebdccc3040a240fa279a2045fc12d7330c0604027),(leaf 34 0x50f38313eb57cc32881c109f5ebe61810509100f856af986adccc3)⟩),(leaf 45 0xa1c481f5abeb99438b2440beb57cd30082091ca1e688115f5ebeb99440f3440b6faf5f34c02082470248d24408cfad5f5cc5abe698041048eb7ccc3)⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(fork 0x640007 ⟨(leaf 36 0xf2c81fe2ddb4cc5bbeb980c8006e81c60e20527c1058c1c4082f85666e96b4ccc3),(leaf 25 0xf30bbbe2dddccc5bbbb98104006e04bcccc3)⟩),(leaf 2 0x1ecccc3)⟩),(fork 0x16ccc3 (fork 1 (fork 1 ⟨(fork 0x420437 ⟨(leaf 53 0xa8e24607eb5cb0c84accd330b6b38c182fad76c3212b335cc0b5b30c84acccd300a0081c0040037),(leaf 17 0x88acbeb5a90c84accc93)⟩),(leaf 45 0xd3091830be1592301f5aed86425666b9816b6619095999a6014010381)⟩)))⟩)⟩),(fork 0x24007 ⟨(fork 0x64027 ⟨(leaf 37 0x69028ff099c61037d634c03e2569e9981005665a96b04cc3),(leaf 25 0x2dcf4cc5b9eb9801040ae718508117f04b84cc3)⟩),(leaf 53 0x30b2481835fe05b9b8642569da181152760605b9b8642569da18000082ea84cc3)⟩)⟩),(fork 0x400017 ⟨(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(leaf 36 0x2ddb4cc5bbeb980c0802e79a588117f04152c4081f85666e96b56cc3),(leaf 25 0x2dddccc5bbbb9810040ae79a588117f04d2ca10233ebd6cc3)⟩),(leaf 2 0x1ed6cc3)⟩),(fork 0x176cc3 (fork 1 (fork 1 ⟨(fork 0x402457 ⟨(leaf 53 0x2934603eb5cb0c84ad6d3302d76c3212b5b5cc0b5b30c84ad6cd30082091c0004017),(leaf 17 0x849cbeb5a90c84ad6c93)⟩),(leaf 45 0x30b18307e05aed864256b6b9816b6619095ad9a6010412381)⟩)))⟩),(leaf 56 0x2ca2060c2f82c20407c84ad3dc302012b4b60d240d2889fe1510203e42569ee18000082ea16cc3)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k35 : CertifiedGoal eight := ⟨g35,block_compact (ts:=decode 1 0x2417) (out:=[g36,g39]) (by decide +kernel) ⟨k36.valid,k39.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k40 : CertifiedGoal eight := ⟨g40,(fork 0x400017 ⟨(fork 0x2417 ⟨(fork 0x202407 ⟨(fork 0x202417 ⟨(leaf 58 0x69448aafc69448a6fcd289141f81297130c1c59229bf0095a5ac604a944c3070c287f3ce34513e04b144c30180905c0602407),(fork 0x204027 ⟨(leaf 37 0x38d3056be69238a6fc1650d305f895adac60414308092f85666646a4c4c3),(leaf 25 0xd28503e2db358c5bdab18080c0ae718510117f04aec4c3)⟩)⟩),(fork 0x200427 ⟨(fork 0x200407 ⟨(leaf 58 0xe287141f985d03daf8c2c71a2fc4ad6d631528503ecaca87f1095afac6060032b8f34b1c2e3e12bd930c1c40e28bf3ce34814af8f34b1c2e3e134b20709efa95930c0600427),(leaf 34 0x48d30a143d3eb53dc32471848457d79eb86041448c088f85696b86ab64c3)⟩),(leaf 45 0x918281f5a9eb992309141fad4f34c0200447179eae648e34b08cfaf3d34c0200447022d2d5cc816121f5a5a698040088eb3e4c3)⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(leaf 39 0x113cd141f942dac60c0c281f21285f58c0a04007011426646a524c3),(leaf 35 0x44f34507e50b6b18a12281f615503fb048a07c84a17d630301815c04af24c3)⟩),(leaf 39 0x91e48e285f2c9a41fd7204081f909427b8602284b60ce2c203e509ee18000082eab24c3)⟩),(fork 0x13a4c3 (fork 1 (fork 1 ⟨(fork 0x402457 ⟨(leaf 57 0xb4cf0c84a13d3302d77c32d6dc30083091c84a13d732aa24283f289e203eb4ed0c84a13cd30082091c0004017),(leaf 17 0xb4ad0c84a13c93)⟩),(leaf 53 0xb5df0cb5b70cb5f70c020c2270083091c84a13d732440a07ca27880fad3b4321284f34c020824701)⟩)))⟩)⟩),(fork 0x2417 ⟨(fork 0x6417 ⟨(leaf 30 0x58c281f089850c297f446140f84aa1533011425a96b004c3),(leaf 42 0x2c81c614cf82a91a50c2d7f09427a660b0e30a0fca669607c4a13d730002085c04b804c3)⟩),(leaf 36 0x7923860fd652686022aa4c0c3c6140f815949a18000082ea804c3)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k34 : CertifiedGoal eight := ⟨g34,block_compact (ts:=decode 1 0x40017) (out:=[g35,g40]) (by decide +kernel) ⟨k35.valid,k40.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k42 : CertifiedGoal eight := ⟨g42,(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(fork 0x220407 ⟨(leaf 57 0x38b285102f9c59407cf285081f9e50a20467c269650a119f5bab6183cc285102f8b76d6316efac6012000ba07162845fc138c28508cfab55b0c1e38a20bf3c7140fa060e103f04e30714233eb556c30188101c0620427),(fork 0x240007 ⟨(leaf 36 0x38b28811ef8b73d3316e7ae6012001b9e6964845fc1005665a96b356c3),(leaf 41 0x1c2881fc5b9e998b73d73015d0380f895a7ae602312038084006e79a592117f3cd100f84d2c914253ebb56c3)⟩)⟩),(fork 0x200427 ⟨(fork 0x200407 ⟨(leaf 47 0x79648827c5bb6998b76d7316efae6021000b810004ae81c60437d0389101f84e30b085faf75b0c0f24803e81c60437c138c24809efad75b0c0600427),(fork 0xdd6c3 (fork 1 (fork 1 ⟨(leaf 23 0x2ddf30c27132facccc3212b5f30c0022827),(leaf 39 0x38a24407e2ddf30c2a44803eb3330c84ad7cc32a79a109f5ebe618004500e00114138f34403e1)⟩)))⟩),(fork 0x17d6c3 (fork 1 (fork 1 ⟨(leaf 47 0x16efae605aed864256beb98004504e2ddf34c0b5b30c84ad7cd30108905c0200447),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x200447 ⟨(leaf 29 0x16ef9a605ad9864256be69953ce30233ebd7cd3010890dc0422417),(leaf 29 0x5bbeb9816bb619095afae654e30213ebd7d730008a01c0022827)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(fork 0x640007 ⟨(leaf 36 0xe20703e2ddb4cc5bbeb980c8006e79a58c117f3cd2c812ff84152c6081f85666e96b4d6c3),(leaf 25 0xe28803e2dddccc5bbbb98104006e79a58c117f3cd2c812ff84d2ca18233ebcd6c3)⟩),(leaf 23 0x1a40807c5b66618116d9986acd6c3)⟩),(leaf 47 0x1840807c5b66b98b6ccd300a0081c08b6cc9316d9a662db35cc5b66698050040e002001b8084086eb6d6c3)⟩)⟩),(fork 0x20407 ⟨(fork 0x60427 ⟨(leaf 52 0x1838a3fc60e2882fc5b9e998b73d730607140f9095a7ae60051413800c082e69648437c1005665a96b056c3),(leaf 25 0x30920710cf8b73d3316e7ae6004012b9a59210df04b856c3)⟩),(leaf 29 0xb207101f8b73b43022ccec0c5b9da18000082ea856c3)⟩)⟩),(fork 0x400017 ⟨(fork 0x200427 ⟨(fork 0x200407 ⟨(fork 0x600427 ⟨(leaf 36 0xb76d3316efae6030020b9c61410df38c2848be1050a080f85666e96b576c3),(leaf 25 0xb7773316eeee6040012b9c61410df38c2848be130a24217ebd76c3)⟩),(leaf 23 0x5bb6618116ed986ad76c3)⟩),(leaf 47 0x5bb6b98b76cd30080111c08b76c9316eda662ddb5cc5bb6698040088e000020b808000aeb776c3)⟩),(leaf 29 0x287100f8b73dc3022dcb60c5b9ee18000082ea176c3)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k43 : CertifiedGoal eight := ⟨g43,(fork 0x400017 ⟨(fork 0x200427 ⟨(fork 0x200407 ⟨(fork 0x600427 ⟨(fork 0x516c3 (fork 1 (fork 1 ⟨(leaf 12 0x2648407c2b33323),(leaf 50 0xc18547e69858ad7cc185101f8b76d6305d530b17e256b6b18080480e2ddf58c04256beb180c0504e05002038d2c9102e3e1)⟩))),(leaf 54 0x30814407e2ddb58c1754c2c5f895adac601014138b77d630c2aa07f608140f9095afac6040100b81800cae34b2440b8f84af16c3)⟩),(fork 0xb16c3 (fork 1 (fork 1 ⟨(leaf 53 0xb72d830095a5b0600012138b73dc30b26907f5c7080f9095a7b86491345a7ea26594385f2a694384cfd334b1c1f8ad4f70c04024170100901c0000417),(leaf 41 0x40b288143d3eb53dc316e7b86175130fec0e101f212b4f70c91850e115f5e9ee18080482e020120381)⟩)))⟩),(fork 0x1396c3 (fork 1 (fork 1 ⟨(fork 0x400057 ⟨(fork 0x417 ⟨(fork 0x200447 ⟨(leaf 29 0x5b9e6996553141f85ad98642569e699238c2422beb53cd3010090dc0402417),(leaf 29 0x16e7ae605aed8642569eb98b53d730000a01c0002827)⟩),(leaf 23 0xb73d3302d72c3212b4f4cc0002427)⟩),(leaf 23 0xb73c9340a140f9028503e9e4800fad6a43212b4f24c0402417)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x200447 ⟨(leaf 29 0x16e79a605ad98642569e699230b24233ebd3cd3010090dc0402417),(leaf 29 0x16e7ae605aed8642569eb98bd3d730000a01c0002827)⟩),(leaf 11 0x81448a1c1f5a9eb9902891c50f4fad4f34c0200447),closed,closed,closed⟩)⟩)))⟩),(fork 0x16c3 (fork 1 (fork 1 ⟨(leaf 37 0x25759818beb303000108dc3c6140f815b59a18a4b3430000a01c0000417),(leaf 39 0x3c6140f825259a18f20303eb6b343122ca03e09596686000140381)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k41 : CertifiedGoal eight := ⟨g41,block_compact (ts:=decode 1 0x40017) (out:=[g42,g43]) (by decide +kernel) ⟨k42.valid,k43.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k33 : CertifiedGoal eight := ⟨g33,block_compact (ts:=decode 1 0x2407) (out:=[g34,g41]) (by decide +kernel) ⟨k34.valid,k41.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k3 : CertifiedGoal eight := ⟨g3,block_compact (ts:=decode 1 0x4000237) (out:=[g4,g33]) (by decide +kernel) ⟨k4.valid,k33.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k48 : CertifiedGoal eight := ⟨g48,(fork 0x400017 ⟨(fork 0x4022037 ⟨(fork 0x4222017 ⟨(fork 0x4222037 ⟨(leaf 15 0x68e77cd1c403e04b35563),(fork 0x204027 ⟨(leaf 47 0x1e61df16daec62df5d8c004203716f9ac6212010b812b3558c1e51087cf288101f812d3558c0204007),(leaf 15 0x4b6d563)⟩)⟩),(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 15 0x1c4903fce24803e796201f04b77563),(fork 0x240007 ⟨(leaf 15 0x79c5900fc04b37563),(fork 0x1b7563 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x420037 ⟨(fork 0x4420217 ⟨(leaf 47 0x2da689e0fc4ad6d731801111c5b66b98044c82e01095afae612120138b6dd73101980dc4420237),(leaf 23 0x169244f07e256bbb98484804e2db5dcc4066037)⟩),(leaf 11 0x16eee662ddb4cc4000207)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(leaf 25 0x2db5dcc5b66b98884042e04bdf563),(leaf 37 0xf2ca201f8bdd6c317b99862f7730c5eda619844c4ae611011b9844042e40e200f84adf563)⟩),(fork 0x17f563 (fork 1 (fork 1 ⟨closed,(leaf 57 0x388100f953cd0febdd7732c89e68bf5ee6b9973cd0febddd7317b6ae6401312b9004046e401010b9540f345faf75b4cb2281e6a9f5ee6699740f345faf7734c5eda698884c4ee221012b8884046e210001381)⟩)))⟩)⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(fork 0x604007 ⟨(leaf 15 0x79038a7fc04b53563),(leaf 45 0x3ce3081be0212b5dd8c04256b6b18848042e04ad3563)⟩),(leaf 15 0x1c59407ce2ca03e04b73563)⟩),(fork 0x240007 ⟨(leaf 54 0x1c5943fc5bbb998b76d331000081c5b6bb98b6cd7316dbae6212011b8848042e012001b9e69648c5fc1055334b199f85666e96b33563),(leaf 42 0xe20543e02b20701f12b5dccc2a81e6c5f61038d07e256b6998800040e04d2c92055bebb3563)⟩)⟩),(fork 0x244027 ⟨(fork 0x244007 ⟨(fork 0x644027 ⟨(leaf 15 0x2071830df04b5b563),(fork 0x1db563 (leaf 58 0x3cb243f8b7773300b4922783f12b5ddcc086201716daee6041502b80b4c1e70bf12b5b5cc44202170208815d038c186f825))⟩),(fork 0xdb563 (fork 1 (fork 1 ⟨(leaf 25 0x569ad860a1a301f0ad3330c8204207),(leaf 37 0xa1c687f5abb619544e345fad5b30ca9c687f5abe619040842e4102103943cd0febdd6c317b9986410210381)⟩)))⟩),(fork 0x17b563 (fork 1 (fork 1 ⟨(leaf 23 0x918321f5a6bb98b4cd731001081c918321f5a6b699230643eb4ccd32118895c2288067),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 23 0xa1c60c27d7baee651038c18cfaf735cc40042072879c60c67d7bada65103ce306ffebdccd32118895c2288067),(leaf 35 0x16aeee62d5b5cc5abeb98800842e20021039434c284fad5db4caa2698519f5ab6699534c284fad5f34c84622772118895c2288067),closed,closed,closed⟩)⟩)))⟩)⟩)⟩),(fork 0x4022037 ⟨(fork 0x4062017 ⟨(leaf 45 0x69440e27cd30a1c1f9a51039bf05ce3098be42566bb1812b0558c68e204dfc012d0558c4062037),(leaf 15 0x61240e0fcc2481cdf9a612411f30920707e04b61563)⟩),(fork 0x24027 ⟨(leaf 53 0xc207144f8c20714ff82e69638df2a1c601f12b5dccc2671a58f7fd638c2c1f895ada66200010381005666e96b21563),(leaf 43 0x1840e07c16dae662db34cc400020716faee62df35cc5bdab9880844ae202111b800840ae04ba1563)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k50 : CertifiedGoal eight := ⟨g50,(fork 0x400017 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 45 0x38818507e0212b5dd8c04256b6b18848042e04ad5d63),(leaf 43 0x71a581f16eee662ddb4cc400020716eeee62ddb5cc5bbeb98848046e212010b8048006e79430a0fcf286152f84b35d63)⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(leaf 15 0x1028903e04b5dd63),(leaf 57 0xb7773316eeee60212b5ddcc282000701095adae6221010b8500006e04bddd63)⟩),(leaf 37 0xf18503e59038573ebcd6c32c92007d7bad86002101b9640e15cfaf3330c5ee6619490482e611010b8138918507eaddd63)⟩),(fork 0x17dd63 (fork 1 (fork 1 ⟨closed,(leaf 57 0x386140f963cd15cfaf35dccb24781f5eebb98008406e58f34573ebccd732c92278bf5ee6b98c10482e401010b963cd15cfaf35b4c5eeb69848840ae58f34573ebcccd32c92281ef7d7b99a6304120b8884046e210001381)⟩)))⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(fork 0x640007 ⟨(fork 0x14dd63 (fork 1 (fork 1 ⟨(leaf 12 0x2b3374b),(leaf 57 0xf38903e2dddccc5b6b998000400e2ddddcc5b6bb98b7d773019080dc064201716edae62db35cc5be6b98480482e12012038948042e032001b81)⟩))),(leaf 43 0x7985ddf16eee662db5ccc000200716eeee62db5dcc5bebb98104406e041100b8104006e04bcdd63)⟩),(leaf 47 0x71a481f2c5923fc2d7cc3212b75b0c0816be619095bad86acdd63)⟩),(fork 0x16dd63 (fork 1 (fork 1 ⟨(leaf 39 0x2d76c32d6cc308b0801c84add77302d7a43212b75b4c2280027),(leaf 57 0x34c240f816bb6196b661dd6d743667d6be618458402e11610039095baee658e3be16bd21d951e503f5af98611420039095bada6114001381)⟩)))⟩)⟩),(fork 0x4020017 ⟨(fork 0x4060007 ⟨(leaf 15 0x690301f1a40c2a5f34818507e04b05d63),(fork 0x185d63 (fork 1 (fork 1 ⟨closed,(leaf 57 0x1a61007c2dddccc5bb6998800040e2ddddcc5b6bb98410402e2ddb5cc5b66b98400480e2ddf5cc5b6eb98410402e004011b8010042e104001b8e30a03e1)⟩)))⟩),(fork 0x85d63 (fork 1 (fork 1 ⟨(leaf 48 0x22718403f513309220f9348c2c1f84acd7c348f34807e0b3370c84accdc35122c823e0b7370c84acddc3101008dc4040217),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4040217 ⟨(fork 0x4040237 ⟨(fork 0x4042257 ⟨(leaf 31 0x1b6501c5f9095b6b860db2381f212b7d70c4042277),(leaf 33 0x16e6e190959bb860da2381f212b7770c0042057)⟩),(leaf 33 0x599b86425666e183481c383f212b7370c2002437)⟩),(leaf 30 0x1654f3890be12b35f0cb1e71a0fc2d7dc3212b75f0c0042057)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k51 : CertifiedGoal eight := ⟨g51,(fork 0x400017 ⟨(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(leaf 54 0x5bbb998b7777316daee6431100b8b76d7316d9ae602112039140042e230001b81005666e96b57d63),(leaf 31 0x5bbb998b7777316daee6041100b8500006e04bd7d63)⟩),(fork 0xd7d63 (fork 1 (fork 1 ⟨(leaf 25 0xa14101f095aed861430a1c20be12b35b0c8022017),(leaf 53 0x1628203e12b5db0c2e814103f0959ad865ca1c0f85af9864256eb619004406e401100b81)⟩)))⟩),(fork 0x177d63 (fork 1 (fork 1 ⟨(leaf 51 0x95aeee6513300f942c7081f84acd7732008805c0256bb69850c2c7082f84acd6d3110880dc4200027),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4200027 ⟨(leaf 43 0x95aeda61740203e12b35b4c0b5f30c84add6d31108815c4422037),(leaf 51 0x256bbb985d0080f84acd7732e70e07c2d76c32d6cc3baca8e07eb5f30cc2220173088801c84add773200880dc8022017)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x17d63 (fork 1 (fork 1 ⟨(fork 0x8000237 ⟨(leaf 31 0x1330a201f8aa4887f1095adb8699c6103adf0b18581f212b3370c0022427),(leaf 35 0x1338c2c8b3e2a9221fcb5df0c84ad77c302cd7c3212b35f0c8022017)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8000237 ⟨(fork 0x8000257 ⟨(fork 0xc022237 ⟨(leaf 31 0x17490304faeb207185fc6983c7f9095b6b8654e300f995950fe212b7d70cc022257),(leaf 47 0xba479827c084ad7dc360f38c07e042566ee18084adddc3200880dc8022017)⟩),(leaf 47 0x2c89e719efc615503f884ad6dc35d240e33df868f340f909599b86aa47186fd738803e3481a07c84adcdc30008901c0022427)⟩),(leaf 57 0x55038d32cf8ba8987f2d77c3212b5df0d644f34cb3e0b35f0c84acd7c32c69807cc2aa07f2d6dc32d7dc32008815c84add7c3200880dc8022017)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k49 : CertifiedGoal eight := ⟨g49,block_compact (ts:=decode 1 0x4020007) (out:=[g50,g51]) (by decide +kernel) ⟨k50.valid,k51.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k47 : CertifiedGoal eight := ⟨g47,block_compact (ts:=decode 1 0x4022017) (out:=[g48,g49]) (by decide +kernel) ⟨k48.valid,k49.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k53 : CertifiedGoal eight := ⟨g53,(fork 0x400017 ⟨(fork 0x24007 ⟨(fork 0x224027 ⟨(fork 0x224007 ⟨(fork 0x624027 ⟨(fork 0x624007 ⟨(leaf 15 0x1e3883fc04b54d63),(leaf 45 0x3ce3051be0212b5dd8c04256b6b18848042e04e30a10333ead4d63)⟩),(leaf 15 0x1c59407ce2ca03e04d2ca10333eb74d63)⟩),(fork 0x240007 ⟨(leaf 54 0x71651097c5bbb998b76d331000081c5bbbb98b76d7316efae6212011b8848042e012001b9e6964865fc105532c90c2f85666e96b34d63),(leaf 42 0x3843be02b20701f590380f92b5dccc2a81e6c5f61038d07e256b6998800040e04bb4d63)⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(leaf 15 0x3c9200fa071818df04b5cd63),(leaf 57 0xf2c90fe2dddccc5bbbb980b2922783f12b5ddcc0822017016983ce17e256b6b98884042e040102ba071818df04bdcd63)⟩),(fork 0xdcd63 (fork 1 (fork 1 ⟨(leaf 25 0x15abb619334903e2ca1a406cfd650b208f8ad5b30c8224207),(leaf 37 0xa1c687f5abb619544e345fad5b30ca9c687f5abe619044842e4112103943cd0febd76c317ad986411210381)⟩)))⟩),(fork 0x17cd63 (fork 1 (fork 1 ⟨(leaf 23 0x2461018bf5abbb9923080c20beb56d731009081c9185101b3f5abb69923080c20beb56cd32108895c2208067),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 23 0xa1c60627d7aeee651038c0ccfaf5b5cc40242072879c60667d7aeda65103ce303ffebd6cd32108895c2208067),(leaf 35 0xa1a401f5abbb99544d201fad5b5cca9a401f5abeb98804842e20121039434c284fad5db4caa2698519f5ab6699534c284fad5f34c84222772108895c2208067),closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(fork 0x640007 ⟨(leaf 42 0x71438ff16eee662ddddcc5bb6b98948042e032001b9e6963065fc1005666e96b4cd63),(leaf 25 0xe2cabbe2dddccc5bbbb98104006e04bccd63)⟩),(leaf 37 0x69840a0fca9c614359f2a510284a7c2566b61812279850a17c99440a129f0959ad86accd63)⟩),(fork 0x16cd63 (fork 1 (fork 1 ⟨(leaf 51 0x44c3be2691240567c2566b49850814207e12b35ccc2a69630417c2566bb9854e34b1825fe12b35b4c2280027001000dc4420057),(leaf 35 0x30b20507e1514203e12b35dcca9a77ca9c48c115f0959ada6114001381)⟩)))⟩)⟩),(fork 0x24007 ⟨(fork 0x64027 ⟨(leaf 53 0x30714423e307107f82e69638df2a1c601f50e300f92b5dccc2671a58f7fd638c2c1f895ada66200010381092058e233f05666e96b04d63),(leaf 43 0x1849038a67c16eee662ddb4cc400020716eeee62ddb5cc5bbeb9881044ae204111b801040ae04b84d63)⟩),(fork 0x84d63 (fork 1 (fork 1 ⟨(fork 0x4000037 ⟨(leaf 48 0x89c60e0fd13cc1c1f9348c2050be12b5df0d23cd1c1fa481a383f0b5b70c84ad6dc351228723e0b3370c84ad7dc3101008dc4040217),(leaf 11 0x152ef062a5b60c8040237)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 52 0x55448d302f944cd2050be12b5df0cb2a99c605f0b5b70c84ad6dc302ccdc32dcdc3084089dc84ad7dc3101008dc4040217),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k54 : CertifiedGoal eight := ⟨g54,(fork 0x400017 ⟨(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(leaf 42 0x16eee662ddddcc5bb6b98940840e030200b81005666e96b56d63),(leaf 25 0x2dddccc5bbbb9810040ae04bd6d63)⟩),(leaf 37 0x1858a07c2848a103f095aed86042448a103f095aed86ad6d63)⟩),(fork 0x176d63 (fork 1 (fork 1 ⟨(leaf 51 0x40b3be0256bb4984c5080f84ad77330a185040fc256bbb9850c28207e12b5db4c22080670001005c4402077),(leaf 35 0xb28503e1414203e12b5ddcc28690103f095aeda6110403381)⟩)))⟩),(fork 0x16d63 (fork 1 (fork 1 ⟨(leaf 51 0x1e50e07d340f0fe5ad486a22793f5245087e2569bc1902c703e511403f96bbe19095aef864891c613e511403faa58607c84ad6dc31001085c4000037),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 49 0x289a261617caa4887f2d77c3212b5df0caa891a585f2c9a41fd730303e4256b6e1a891648d3fc084ad7dc3100108dc4004217),closed,closed,closed,closed⟩)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k52 : CertifiedGoal eight := ⟨g52,block_compact (ts:=decode 1 0x24027) (out:=[g53,g54]) (by decide +kernel) ⟨k53.valid,k54.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k46 : CertifiedGoal eight := ⟨g46,block_compact (ts:=decode 1 0x4002037) (out:=[g47,g52]) (by decide +kernel) ⟨k47.valid,k52.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k56 : CertifiedGoal eight := ⟨g56,(fork 0x4002037 ⟨(fork 0x4202017 ⟨(fork 0x4202037 ⟨(fork 0x4602017 ⟨(leaf 45 0x69440827cd30a20433e6944086fcaa2701f1738c262f959434c17e2569bb1812a5158c68a204e7c68a207f012c5158c4602037),(leaf 15 0x61240827cc248129f9849021bf30920407e04a5c563)⟩),(fork 0x204027 ⟨(leaf 40 0x6103092fcc2c818433e6103086fc04256bbb181092071624ff05666646a4c563),(leaf 31 0x610201f05b6bb18b7d7630101815c5be6b18880c4ae04aec563)⟩)⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(leaf 15 0x68e3092fc68e3082fc04a56563),(leaf 45 0x6984880fcd24403e698201f34918407e0c1c48e0fc84ad776306583c923e4256b6b18580042e04af6563)⟩),(fork 0xb6563 (fork 1 (fork 1 ⟨(leaf 25 0x9984880fc15a6be184502c407ea24581f0ad3370c4400237),(leaf 49 0x309100f8918592227f5abbe18b56dc3266164889fd6afb86220012b8880046e48d2c813ebdd7c32671a59067d7b9b862f6d70ca1a59027d7beb86400313b888004ae220011b81)⟩)))⟩),(fork 0x13e563 (fork 1 (fork 1 ⟨(leaf 35 0x81477d69aee644a3beb4cd73169bae6400011b9000042e40a3beb4d6d32251df5a66699128efad3734c4400257110008dc4200027),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4200027 ⟨(leaf 29 0x1234c285faf75b4c99c698529f5ee6699434c285faf7734c5eda698bdf4d311018a5c44062771100095c4400237),(leaf 29 0x48c283faf75dcc99c6142fd7b9ae650c283faf775cc5edab99544c9bebdf573200189dc8006257200008dc8000217)⟩),(leaf 35 0x916201f5abbb9933cb101fad5b5cc5abeb99000046e400010b922ca2044feb576d316ad9a64cb288113fad5f34c4400257110008dc4200027),closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(leaf 49 0x3061446fe61630a229f2a71a583f1714403e4250bbb195445137f8b8a201f21285b58c4a04207011426646a52563),(leaf 45 0x30920612df8a9c6960fd540e341f9720403e4250bbb1aca2681b6fcaa8810305f2e40807c84a16d631301895c04af2563)⟩),(fork 0xb2563 (fork 1 (fork 1 ⟨(leaf 17 0x284de0c50bbe18a16dc3110008dc4000037),(fork 1 ⟨closed,closed,closed,closed,closed,closed,(leaf 49 0xa206980fc2d7dc321285df0c183470c1f90942db8654818417e5d44c3fb038607c84a17dc31100095c4400237),closed,closed,closed⟩)⟩)))⟩),(fork 0x13a563 (fork 1 (fork 1 ⟨(fork 0x4402077 ⟨(fork 0x4017 ⟨(fork 0x2208067 ⟨(leaf 48 0x1550d3042be51334a242f84a176d32ca9c60857cae88c0fad3b4321285b34c2ba2303eb4ed0c84a17cd3210089dc8402257),(leaf 56 0x91a588dfc51334b242f84a177734ce2c46fe2caa41feb5df0ecaa41feb5b70c620846721285b5cd32c9104f82d77c32d6dc30883019c84a17d731001085c4004207)⟩),(leaf 30 0x4d230b182f84a1773302d33c321285b4cc4000207)⟩),(leaf 30 0x4912c707e9a488ed7c4a1769302d2b4321285b24c8402257)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,closed,(fork 0x2208067 ⟨(leaf 48 0x144cd1c1f84a176d30ae88c0fad3b4321285b34caa6275f2ba2303eb4ed0c84a17cd3210089dc8402257),(fork 0x4004207 ⟨(leaf 51 0xb2a718595f2caa41feb5df0edae51feb5b70cb5f70c62084471882119c84a16d7302d77c32d6dc32d7dc30883011c220c06721285f5cc4004217),(leaf 12 0x55434c2caf944cd181f84a17773)⟩)⟩),closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k57 : CertifiedGoal eight := ⟨g57,(fork 0x4002037 ⟨(fork 0x4006037 ⟨(leaf 43 0xa144081f9428807c4cc2c0fa689628817d448a245f8950ae66225923c5f51130707e12a134cc4000207011426e96b00563),(fork 0x180563 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,closed,(fork 0x2008007 ⟨(leaf 47 0xa1a6160fcb0c2880fc84a177731538c2c1f9834603e4250b6b985d44c3f884a17d730002081c0008227),(leaf 28 0x1434b03e10942ee6601285b4cc4000207)⟩),closed,closed,closed⟩)⟩)))⟩),(fork 0x80563 (fork 1 (fork 1 ⟨(leaf 50 0x2a95e0c5526c19000842e3ca14407e9225122895fd140a181f82b257c32028807d348b24512bfa4810288cfd344903e15926e19014403e80a201f490205119fa68a0589f0ac9770c40042171001081c4000037),(leaf 27 0x49030a204bfc92061440be3c8180fac95f0c810301f5926e19020603eb25dc31001085c400420701)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k55 : CertifiedGoal eight := ⟨g55,block_compact (ts:=decode 1 0x400017) (out:=[g56,g57]) (by decide +kernel) ⟨k56.valid,k57.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k45 : CertifiedGoal eight := ⟨g45,block_compact (ts:=decode 1 0x40017) (out:=[g46,g55]) (by decide +kernel) ⟨k46.valid,k55.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k61 : CertifiedGoal eight := ⟨g61,(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 57 0xd2891030be694481f389100f9c48818bf096eaec60e34b0d8f8b7776316edac6212010b8f34a0d8f84ad5763070c2062fce18403e796301f3cb1840c2f84b557631188005c4620007),(fork 0x240007 ⟨(leaf 54 0x6984860fc5bbb998b76d331000081c5bbbb98b76d7316efae6212011b8848042e012001b81005666e96b35763),(fork 0x1b5763 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x420037 ⟨(fork 0x4420217 ⟨(leaf 43 0x16edae602c2279a0fc4ad6d730008901c5bbeb98084ad7d731118805c4420237),(leaf 21 0x5bbbb980ae81e683f12b5ddcc4462017)⟩),(leaf 11 0x16eee662ddb4cc4000207)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(leaf 47 0x71440627c5bbb998b777732a40407d6edae6221010b8500006e04bdd76303881c0f812d75d8c4600007),(fork 0xdd763 (fork 1 (fork 1 ⟨(leaf 42 0x2dddb0c0256bb619004402e488080faddb30c0b5b30c84ad6cc30900901cc220217),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0xc220217 ⟨(fork 0xc220237 ⟨(leaf 29 0x16ef98605ad9864256be618bd7cc3200880dc8022017),(leaf 29 0x16ed98605ad9864256b6618bd6cc30900905c2402407)⟩),(leaf 24 0x2dddb0c0256bb619538c0febd76c3200880dc8022017)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x17d763 (fork 1 (fork 1 ⟨(fork 0x4200027 ⟨(leaf 42 0x2dddb4c2a69207c256bb698884406e2ddb34c2a98d9beb5b30c84ad6cd30000901c4420237),(leaf 42 0x2ddddcc0256bbb99004402e2ddb5cc0b5db0c84ad6d730000901c8020217)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4200027 ⟨(fork 0x4420237 ⟨(fork 0x4420257 ⟨(leaf 29 0x5bbe6985d654883f5ad9864256be698bd7cd31108815c4422037),(leaf 29 0x16ed9a617547cdf5ad9864256b669963ce34b53ebd6cd30000905c0002407)⟩),(leaf 24 0x2dddb4c3079207c256bb698bd76d31108815c4422037)⟩),(fork 0x8020217 ⟨(fork 0x8020237 ⟨(leaf 29 0x16efae605aed864256beb98bd7d73200880dc8022017),(leaf 29 0x16edae605aed864256b6b98bd6d730000905c0002407)⟩),(leaf 24 0x2ddddcc0256bbb99534b0febd7773200880dc8022017)⟩)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(fork 0x640007 ⟨(leaf 42 0x1a38c07c5bbb998b7777316edae6252010b80c8006e71850a37c1005666e96b4d763),(leaf 25 0x3491c0f8b7773316eeee6041001b9c61428df04bcd763)⟩),(leaf 23 0x6163860fc5b6b618116dad86acd763)⟩),(leaf 47 0x5943860fc5b6bb98b6d6d308a0009c08b6d69316dae662db5dcc5b6b698450004e002001b888400aeb6d763)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k62 : CertifiedGoal eight := ⟨g62,(fork 0x4020017 ⟨(fork 0x4060007 ⟨(fork 0x105763 (fork 1 (fork 1 ⟨(leaf 12 0x111841fe44f286119f82b3374b),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4060037 ⟨(fork 0x8060217 ⟨(leaf 43 0x5bb6b9985cf330f8d3270847c84ad6d730008901c5bbeb9985d654c2be084ad7d732028805c8060237),(leaf 21 0x16eeee65d638cc3e30b1c311f212b5ddcc80a2017)⟩),(leaf 11 0x16eee662ddb4cc4000207)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 43 0xb28603e16eee662ddb4cc400020716eeee62ddb5cc5bbeb98010046e004010b8410006e04b85763)⟩),(fork 0x85763 (leaf 58 0xa1c603e2891c60c2f8b777c316edb862ddf70c40402371010085c08b37783166db06402011b8b777c316edb862ddf70c40402371010085c40000375))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k60 : CertifiedGoal eight := ⟨g60,block_compact (ts:=decode 1 0x400017) (out:=[g61,g62]) (by decide +kernel) ⟨k61.valid,k62.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k63 : CertifiedGoal eight := ⟨g63,(fork 0x400017 ⟨(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(leaf 42 0x16eee662ddddcc5bb6b99140042e230001b81005666e96b57763),(leaf 25 0x2dddccc5bbbb98500006e696493f04bd7763)⟩),(leaf 23 0x1650607c5bbb618116eed86ad7763)⟩),(leaf 47 0x1448607c5bbbb98b776d31080009c08b7769316eee662ddddcc5bbb698840004e200001b808000aeb77763)⟩),(leaf 47 0x48c281f24818507e4903060fc5bbbe18b76dc316efb86400012b9000046e045b9bc18b777c316edb86400011b8800006ea17763)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k59 : CertifiedGoal eight := ⟨g59,block_compact (ts:=decode 1 0x4020007) (out:=[g60,g63]) (by decide +kernel) ⟨k60.valid,k63.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k65 : CertifiedGoal eight := ⟨g65,(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x4600007 ⟨(fork 0x51763 (fork 1 (fork 1 ⟨(leaf 12 0x44f285119f82b33323),(leaf 53 0xb1440dcf962881fcb1440c1f922ca10ffadddd8c1738c148f9095aeec6430100b8b76d63061734523e4256b6b18080480e450010b81)⟩))),(leaf 57 0x2c7100f9650807cb1c40c1f8b777632aa2669817cba8987f5ce30723e4256bbb18100402e487080faddb58c99c6140fcba8987f61734723e4256b6b18840480e160010b8c2880d8f84af1763)⟩),(fork 0xb1763 (fork 1 (fork 1 ⟨(fork 0x4000037 ⟨(fork 0x4400237 ⟨(leaf 34 0xb76dc32880e203f172c603e4256b6e18a26501f2a69648d3fd334a1fe2b56dc30000901c0002427),(leaf 36 0x5bbbe1944cd1c8f85aef864256bbe18a26501f2669607d334b03e2b577c3110080dc4402017)⟩),(leaf 23 0xb7378340a100f8a22807f2d6a43212b4de0c4002007)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4400237 ⟨(leaf 55 0x5bb6e183260c07c84ad6dc32661648c67d7adb8600012038000484e2ddf70c30aa81fc4256bee1932c9184faf5f70c44020371100805c4400257),(leaf 29 0x5bbbe1816bbe19095aef8648b24613ebd77c3110080dc4402017)⟩),(leaf 17 0x40a247113fad5df0c5ab6e1912891c44feb57dc31100095c4400237),closed,closed,closed⟩)⟩)))⟩),(fork 0x139763 (fork 1 (fork 1 ⟨(fork 0x400057 ⟨(fork 0x4000037 ⟨(fork 0x4200027 ⟨(fork 0x4400237 ⟨(fork 0x4400257 ⟨(leaf 29 0x5bbe699758f104f985540ff44997d6b6619095af9a64cf2c813eb57cd31100815c4402037),(leaf 29 0x16ed9a605ad9864256b669933cc2c82beb56cd30000905c0002407)⟩),(leaf 24 0xb776d30aa8612405f095aeda648e2c813eb576d31100815c4402037)⟩),(fork 0x8000217 ⟨(fork 0x8000237 ⟨(leaf 29 0x5bbeb985123bf5aed864256beb9933c80feb57d73200080dc8002017),(leaf 29 0x5bb6b99654f34b0be16bb619095adae64cf30813eb56d730000905c0002407)⟩),(leaf 24 0xb777732aa1c583f2aa1807c256bbb9923880feb57773200080dc8002017)⟩)⟩),(leaf 42 0xb7773309a45940fc256bb998800400e2ddb4cc2a96103eb5cb0c84ad6d330000901c4000207)⟩),(leaf 42 0x2ddda4c24894303f4d24466be256bb498880406e2ddb24c0b5a90c84ad6c930000901c4400237)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4200027 ⟨(fork 0x4400237 ⟨(fork 0x4400257 ⟨(leaf 29 0x5bbe698615503fd1265f5ad9864256be698bd7cd31100815c4402037),(leaf 29 0x16ed9a605ad9864256b6699330b28853ebd6cd30000905c0002407)⟩),(leaf 24 0xb776d30aa860c0fc256bb698bd76d31100815c4402037)⟩),(fork 0x8000217 ⟨(fork 0x8000237 ⟨(leaf 29 0x5bbeb985123bf5aed864256beb98bd7d73200080dc8002017),(leaf 29 0x16edae65953cd2c2f85aed864256b6b98bd6d730000905c0002407)⟩),(leaf 24 0xb777732aa1c583f2aa1807c256bbb9922880febd7773200080dc8002017)⟩)⟩),(leaf 35 0x2049021ff5abbb9913492049feb56d732249021ff5abeb99000046e400010b902481844feb576d316ad9a6449206113fad5f34c4400257110008dc4200027),closed,closed,closed⟩)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k66 : CertifiedGoal eight := ⟨g66,(fork 0x1763 (fork 1 (fork 1 ⟨(fork 0x4000037 ⟨(leaf 56 0x112481440be8a0481f450240f856daf8668e181f2935f0c8002037122881440be90a201f056d9b8670e181f293370c80020371014403e90a201f056dbb86293770c8002037200008dc8000217),(leaf 42 0x450240f84aed78317daf06100200b87942880fc599486425766c18becd830801005cc000237)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 56 0x16daf862471651267d244a03e9a2681f12b35f0c800203716d9b862679859267d330903e12b3370c800203716dbb862261207d330903e12b3770c8002037200008dc8000217),(leaf 38 0x22694483f450280fa481affc4a4d7c3248a0483f48e2c907e90a201f09499b8649140907e80a201f485100f84a4ddc3200008dc8000217),closed,closed,closed⟩)⟩)))⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k64 : CertifiedGoal eight := ⟨g64,block_compact (ts:=decode 1 0x400017) (out:=[g65,g66]) (by decide +kernel) ⟨k65.valid,k66.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k58 : CertifiedGoal eight := ⟨g58,block_compact (ts:=decode 1 0x40017) (out:=[g59,g64]) (by decide +kernel) ⟨k59.valid,k64.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k44 : CertifiedGoal eight := ⟨g44,block_compact (ts:=decode 1 0x4002017) (out:=[g45,g58]) (by decide +kernel) ⟨k45.valid,k58.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k2 : CertifiedGoal eight := ⟨g2,block_compact (ts:=decode 1 0x4000217) (out:=[g3,g44]) (by decide +kernel) ⟨k3.valid,k44.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k67 : CertifiedGoal eight := ⟨g67,(fork 0x40017 ⟨(fork 0x400017 ⟨(leaf 55 0x2b3684b00566e496000020b802b3694b00566e696000020b8080006eb33323),(leaf 16 0x5666506a13323)⟩),(fork 0x400017 ⟨(leaf 55 0x2b2c84b00565a496000020b860e101f02b2c94b00565a696000020b8080006eb29323),(leaf 27 0xaaca031759406000200b8aad283175a506000200b8000082ea01323)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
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
private def k80 : CertifiedGoal eight := ⟨g80,(fork 0x4022257 ⟨(fork 0x4222017 ⟨(leaf 15 0x4bedd43),(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 15 0xf30603e04bf7d43),(fork 0x1b7d43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x40437 ⟨(fork 0x462237 ⟨(leaf 51 0x3691607c256f9a9804adf7530ea8581f095bdaa6012b7f54c40e62771039895c0462257),(leaf 25 0x95b6ba61b3c903e12b7d74c40a6057)⟩),(leaf 51 0x5d1300f8d205920fda60e03e256d989804adf7130e26581f095bda26012b7f44c40a6097102981dc0422077)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 47 0x4b7fd430012b7f50c2069207c04bdfd431080005c4200007)⟩)⟩),(fork 0x200427 ⟨(leaf 15 0x71a510017f04becd43),(fork 0x204447 ⟨(fork 0x204427 ⟨(leaf 15 0x103cc2870be40f226f84bf6d43),(leaf 45 0x84adb4d3016573ce17e256fa698040502e04bb6d43)⟩),(fork 0x244447 ⟨(leaf 35 0x1540c2c1facd6d0c04aded43044b200f912c803e12f7b50c0244427),(leaf 37 0x166bb262cd75cc59ae698b35dd300a2119c0288487010881dc04b7ed43)⟩)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k81 : CertifiedGoal eight := ⟨g81,(fork 0x4022017 ⟨(fork 0x4022037 ⟨(fork 0x4220007 ⟨(leaf 15 0x3881d0f8e20703e04bb7743),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x1df743 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8622437 ⟨(leaf 47 0x84addcd301095b69a602e3481e2fc4adf4d31188a05c4622807),(leaf 15 0x84adccd3)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 15 0x2051007c04adf743)⟩),(leaf 15 0x1e51007c04b7f743)⟩)⟩),(fork 0x204027 ⟨(leaf 15 0x38a1d0f9c50e1fce28703e796484005f04bb3743),(fork 0x244027 ⟨(leaf 49 0x1540f284facd370d124703e04adb743081a501f0165740f17e256eb69a259207c12f6dd0c0244007),(leaf 37 0x59a6c99640f385facd35ccba489e47d6699a65d344f23eb34dd300a2089c02882470108915d024703e04b7b743)⟩)⟩)⟩),(fork 0x4020007 ⟨(fork 0x4020017 ⟨(fork 0x4200007 ⟨(leaf 58 0x896381f0256efa18065237bf84add7930db0b87f1095bafa6210021ba259238417c12f77d0c4200017),(leaf 15 0x102c703e04b7df43)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(fork 0x1cdf43 (fork 1 (leaf 58 0x81a77d034b03e5d23cb07eb7d7930d246f7f095baf26221102b8b7d6d316fafa61d6990fe212b75f4c48622370318085c024043744a08007e09))),(leaf 19 0x103cb03e176af8604acdf43)⟩),(leaf 37 0x79c581f0bb5793176aee62ed5b4c5dabe98050042e01401038084086e04b6df43)⟩)⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x1d7f43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4200437 ⟨(fork 0x6c00217 ⟨(fork 0x2824447 ⟨(leaf 40 0x5b6be9804acd7d3001199dc5bebe98084add7d30a0088dc2824427),(leaf 18 0x16eefa6012b5df4c2802237)⟩),(leaf 17 0x2dddb4c5b6b698b7d6d31089209c4224847)⟩),(leaf 56 0x5bbbc9804ad77930100815c5b6bc986d3440f84acd793001199dc5bebc986d130a57ee34701f12b75e4c04020570109201c0424827)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 31 0x3ce280f8aa0581f5ebbe18bcd7c317baf8602122138084888e04ad7f43)⟩),(fork 0x177f43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400437 ⟨(leaf 53 0xbd7773179aee62f75dcc40244271009111c5ebb698bcd6d317bada612124138484908e2f5df4cc26781f5e6be98bdd7d31009109c40244472080085c8200207),(leaf 17 0x2f5de4c5e6bc98bdd7930109201c0424827)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k79 : CertifiedGoal eight := ⟨g79,block_compact (ts:=decode 1 0x4022237) (out:=[g80,g81]) (by decide +kernel) ⟨k80.valid,k81.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k83 : CertifiedGoal eight := ⟨g83,(fork 0x20407 ⟨(fork 0x220427 ⟨(leaf 15 0x714284005f04bed343),(fork 0x224447 ⟨(fork 0x224427 ⟨(leaf 15 0x3cc180fa0512283f2051230bf7c4bf7343),(fork 0x1b7343 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 53 0x5bfab98084addcd301095b69a6613440f8212b7d34c02028170080a01c0460207),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x204447 ⟨(fork 0x204427 ⟨(fork 0x1df343 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0xc06a77 ⟨(fork 0x624c47 ⟨(leaf 47 0x212b7734c04256da6981f71a27e84adf4d30188309c0620c47),(leaf 15 0x84adccd3)⟩),(leaf 17 0x2df35cc5bdab98b7f5730109815c0422037)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 25 0x1030b241f9644f144faecd70c5dbae18004482e04adf343)⟩),(leaf 49 0x3c9180f9640e144faecd5cc5dbab98004482e5d038513ebb34d3176e9a6021504b9740e144faecd74c5dbae98004482e01042338041090e04b7f343)⟩)⟩)⟩),(fork 0x204027 ⟨(leaf 31 0x38b247f9c49df3ce003f9e51028402ff04bb3343071648ff1e40a10017c12fccd0c0204007),(fork 0x244027 ⟨(fork 0x244007 ⟨(leaf 35 0x3cc283f8b7d77301095bada6063311ba0510283f04bdb343),(leaf 23 0x143ce2472beb34dc32881c40a57d769b8604adb343)⟩),(leaf 53 0x1669b262cd35cc59a6698b34dd300a2089c02882470108915ca1e281f5da6b9953c503ebb4cd32a78a07d769ba601441138051048e04b7b343)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k84 : CertifiedGoal eight := ⟨g84,(fork 0x24447 ⟨(fork 0x24427 ⟨(fork 0x224447 ⟨(leaf 15 0x796284005f04bb5b43),(fork 0x204447 ⟨(fork 0x204427 ⟨(fork 0x1ddb43 (fork 1 (leaf 58 0xb7d7931a658491b7e095baf26021020b8b7d6d316fafa60212b75f4c08222370301aa5c020480744b28507e09))),(leaf 19 0xaa278a27d76af8604addb43)⟩),(leaf 37 0x1540e144faed5e4cb2070a27d76aee65d038513ebb56d32e810283f5dabe9804108ce0104243808040ee04b7db43)⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(leaf 37 0x1e61df1544a03eb397931672ee62ce5b4c59cbe9818c042e06301038048086e812284005f04bcdb43),(leaf 29 0x109562f8604acdb43)⟩),(fork 0x16db43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x420437 ⟨(leaf 47 0x212ac5dcc1c48503e42558b698084ab17d300a0085c0280207),(leaf 15 0x34c8a1fc84ab1793)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x204447 ⟨(fork 0x204427 ⟨(fork 0x1d7b43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x204807 ⟨(leaf 53 0xb7777316daee62df5dcc08200170208001c5bbb698b6d6d316fada601146338045190e2dddf4c5b6be98b7d7d30208005c08200070301aa5c0c06a77),(leaf 17 0x2ddde4c5b6bc98b7d7930109201c0424827)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 57 0x5cb1c0f84ad77c30c2258e0fc2566be181666e19095baf8602122138084888e04ad7b43)⟩),(fork 0x177b43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x402077 ⟨(fork 0x208487 ⟨(fork 0x208467 ⟨(leaf 51 0x95aefa61a4c703e12b35f4c0b5b70cb5f70c04204172d7b430009119c84add7d3000a219c0028887),(leaf 47 0x256bb6986931c0f84acd6d302d7a432d7cc30091001c84add6d30108105c0420407)⟩),(leaf 51 0x95aeee61948703e12b35dcc0b5db0cb5b30cb5f30c0230ce7008c341c84add773000a219c0028887)⟩),(leaf 43 0x2eb0e07c256bbc9861744707e12b35e4c2dae9e7eb5ad0c84add7930109201c0424827)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k82 : CertifiedGoal eight := ⟨g82,block_compact (ts:=decode 1 0x20427) (out:=[g83,g84]) (by decide +kernel) ⟨k83.valid,k84.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k78 : CertifiedGoal eight := ⟨g78,block_compact (ts:=decode 1 0x4002257) (out:=[g79,g82]) (by decide +kernel) ⟨k79.valid,k82.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k85 : CertifiedGoal eight := ⟨g85,(fork 0x4002257 ⟨(fork 0x4202237 ⟨(leaf 15 0x1859000df04afb143),(fork 0x4202017 ⟨(leaf 53 0xb3e4c3167cb862cfa50c59fca18081452e020513b808044ae04aed9431a51038c57cd2881c62be34a180f9c40e07c12bf650c4202037),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0xf7943 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x6c02237 ⟨(leaf 51 0x95b66861a61003ed30807f12b7cd0c42024170d3089e0fda6110fe256f6a1804adfd430a0189dc6c02257),(leaf 41 0x12b7370c0256dae186d85c3f884adf5c30a01815c6c02037)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 31 0xe34b181f9c38c07c5dbc818bb69432a8a0794b7d76f286020113b8000082e04ab7943)⟩),(leaf 55 0x698301f1a38c07c5dbe899438c0febb75732a81e711f5dba699644f388faedd74c5db9a98bb6d53176faa6410313b904044ae410111b9040042e41001038480086e04b3f943)⟩)⟩)⟩),(fork 0x200427 ⟨(leaf 35 0x59f2b19a6102805fc12bb250c30b247182f8c24603e69828037c12bf250c0200407),(fork 0x204447 ⟨(fork 0x204427 ⟨(leaf 55 0x38d30a1a3f8694301f1650f38c7bea1c50a0fc256e661854e28507e12b6d30c61738a3fe34baa4fd095be986000321b8080c0ae04af6943),(leaf 23 0x34c287182f8b34d83176cb8604ab6943)⟩),(leaf 53 0x2471207d66bb264cc180facd75cca18301f59ae699430603eb35dd30082119c0208487010081dc5dbab99334b144faedd34c99a58a27d76eba601042338041090e04b3e943)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k77 : CertifiedGoal eight := ⟨g77,block_compact (ts:=decode 1 0x40017) (out:=[g78,g85]) (by decide +kernel) ⟨k78.valid,k85.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k90 : CertifiedGoal eight := ⟨g90,(fork 0x4022037 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 15 0x2050e28812ff40a1c0f84bf75c3),(fork 0x1b75c3 (fork 1 (fork 1 ⟨closed,(leaf 57 0x79438ff010959bae60212b6d5cc05a61203e256fab9880cc0ae203301b81)⟩)))⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x1df5c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x426037 ⟨(leaf 31 0x349a2683f04256dab9984cd141f8212b7d5cc0426057),(leaf 31 0x10959bae6692447f8212b775cc0806277)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 15 0x8185940fd114403e44f280f84adf5c3)⟩),(leaf 15 0x1e50e07d014403e04b7f5c3)⟩)⟩),(fork 0x204027 ⟨(leaf 31 0xf38c288f9e51087d03c00fe8122880fc12ecd70c1e614425f20484003f40e20207e810281f12fcd70c0204007),(fork 0x244027 ⟨(fork 0x244007 ⟨(leaf 45 0x2069407d034b0fe5d2449f82d30875f12b335ccca268ff36c2e1fc5a610ebe256e6b990814d6e896481f04bdb5c3),(leaf 25 0x2c81e69457d6afb865903ca16cfad3770c440625744914407e04adb5c3)⟩),(leaf 49 0x16afae62d375cc404223716af9a62d3734c442a07716afba62d3774c404223700a2089c028824740914407e04b7b5c3)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k91 : CertifiedGoal eight := ⟨g91,(fork 0x4020007 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(leaf 15 0x792421f3c9200fa0604003f04bb5dc3),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x1dddc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x6c00207 ⟨(fork 0x6c00217 ⟨(leaf 34 0x715512396f84acd7d316fafa61f70ef884add7d30a08001c2842257),(fork 0x4242037 ⟨(leaf 43 0x5b6b698084acd6d30019111c5beb698084add6d31088101c4242057),(leaf 15 0x84ad76d3)⟩)⟩),(fork 0x2420427 ⟨(leaf 47 0x212b5b5cc0425666b987dc6c3f884adcd73012099dc0482657),(leaf 17 0x2ddddcc5b6bb99a4500feb7d7730a10895c2842237)⟩)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 25 0x1124803e2f75f0c5ee6e18004084e04adddc3)⟩),(leaf 49 0x1024803e2f75dcc5ee6b98004084e614440faf75b4c5ee6698c84104e614440faf75f4c5ee6e98004084e410010b9040040e04b7ddc3)⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(leaf 37 0x81a581f40d3be2db5dcc5bebb9890444ae2df5b4c5bebe9818c042e0630103a2504003f04bcddc3),(leaf 29 0x1095baf8604acddc3)⟩),(fork 0x16ddc3 (fork 1 (fork 1 ⟨closed,(leaf 57 0x79c581f01095baee60e24401f212b75b4c04256ebe98050042e014010381)⟩)))⟩)⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x1d7dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 53 0xb7777316daee62df5dcc4822257120888dc5bbb698b6d6d316fada6611102b9844406e2dddf4c5b6be98b7d7d31208895c48222371b00085c6c00207),closed,closed,closed,closed⟩)⟩))),(leaf 57 0x60c100f84ad77c30ca46080fc2566be185f62459417d666e19095baf86421112b9084446e04ad7dc3)⟩),(fork 0x177dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8200207 ⟨(fork 0x8200217 ⟨(leaf 47 0x95aefa61a4d12c1f84acd7d302d6dc32d7dc31108815c84add7d33008895cc022237),(leaf 43 0x95aeda61a4c403e12b35b4c0b5f30c84add6d31108815c4422037)⟩),(leaf 51 0x95aeee61948403e12b35dcc0b5db0cb5b30cb5f30d4222657508898dc84add7733008895cc022237)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k89 : CertifiedGoal eight := ⟨g89,block_compact (ts:=decode 1 0x4022017) (out:=[g90,g91]) (by decide +kernel) ⟨k90.valid,k91.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k92 : CertifiedGoal eight := ⟨g92,(fork 0x24027 ⟨(fork 0x24007 ⟨(fork 0x224027 ⟨(leaf 31 0xf38c208f9e39df40f003fa058c10017c12ed370c1e60e3fc80c1000fd03871820be12fd370c0224007),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x1dcdc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x204417 ⟨(fork 0xc06237 ⟨(fork 0xc06257 ⟨(leaf 50 0x1c51134653eeb681e2fc4ad77d316dafa6012b35f4c206846716fafa6012b75f4c082201712128a5c484a277),(leaf 21 0x16eeda602eaa801f12b5db4c0224427)⟩),(leaf 21 0x30ba050bf5bbbb980b8d2078bf12b5b5cc2420427)⟩),(leaf 31 0xd329a237da4d234b7be12b35e4cc2692252df5bebc9804add7930108105c4446097)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 35 0xb4cdc32c81e69057d6afb86101221396491301faf75f0cb2278c27bf5e66e18404888e04adcdc3)⟩),(fork 0x17cdc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 41 0x55140e18cfaf75e4cba6801f5eebb99740e184f7ebccd730809111cc28801f5eeb698bcccd30908a01cc28801f5eebe98bccdd30809111c02082270082091c0402457),(leaf 41 0xb4cd932e794409f5a66b9973ca03eb57d730809109c5a66699844f1feb57cd30908a05c5a66e98b57dd30809109c02082270082091c0402457),closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240007 ⟨(leaf 54 0x3ce28823e79c5100fdedd7c3025666e18798407f3cc3be55138a202fadf5e4c5bbbb98b6d6d316fafa6063010b818c040e012021ba048c10017c12f3370c0240017),(fork 0x16cdc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x420437 ⟨(fork 0x280207 ⟨(leaf 47 0x2d7a432d7cc308a1001c84add6d302d6dc32d7dc31108815cb5ed0c4002217212b75f4c0280217),(leaf 25 0xb5db0cb5b30cb5f30c42c265710b098dc84add773)⟩),(leaf 17 0x32b1dfb6ca6707eb5ad0c84add793)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x1d6dc3 (fork 1 (fork 1 ⟨closed,(leaf 57 0x7164900fc2ddde4cb207920fd6daf262df5e4c4420057110800dc5bbbb98b776d316eefa62db5f4c5bebe9890444ae241111b8180c4ae060311b8040882e78c1000fc1)⟩))),(leaf 52 0x38d24823e71a401f0b964080fc256bbe18609200f84acd7c30c12401f095baf86221011b8884042e04ad6dc3)⟩),(fork 0x176dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x402457 ⟨(fork 0x208247 ⟨(fork 0x208227 ⟨(leaf 38 0x651280f84ad77d30d268940fc2566be98689200f84add7d31009085c4024207),(leaf 38 0x1920403e12b5db4c34812403f0959ada61a409201f84add6d31108815c4422037)⟩),(leaf 38 0x1820403e12b5ddcc3249007c2566bb98649200f84add7731009085c4024207)⟩),(leaf 38 0x1758e30a2be12b5de4c30ba2718557f0959af26185c9204f84add7931108015c4420037)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k88 : CertifiedGoal eight := ⟨g88,block_compact (ts:=decode 1 0x4002037) (out:=[g89,g92]) (by decide +kernel) ⟨k89.valid,k92.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k93 : CertifiedGoal eight := ⟨g93,(fork 0x4002037 ⟨(fork 0x4202017 ⟨(leaf 15 0x307140f8c1c5101f9a61200df04aec5c3),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0xf65c3 (fork 1 (fork 1 ⟨closed,(leaf 57 0xe34b1c1f9c696383f1c590383f2e81e07ccaca87f1616480f895bbac660f2c517e697583fb6cae825f2cae981f12b6d58c34bac1fc4256fab18500c0ae140301b8f2481fe1)⟩))),(leaf 25 0x1c58e07ca1c6963a7f5abee18b4ddc32001895cf14403e04ab65c3)⟩),(leaf 49 0x34c1c0f8a1a381f5abeb98b4dd732001895caa28140fd6af9a62d3734c04060572a8a0503f5abee98b4ddd32001895c82002172080081ce14403e04b3e5c3)⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0xf25c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,(leaf 1 0x1c304003f),closed,closed,(fork 0x802237 ⟨(fork 0x802257 ⟨(leaf 47 0xc2eb2689dffd84d140e0bec2689c0fcdb498e27c84a177c36585d448effeca8920705f65448e07e71b50713e4250b6e1b2718503f0d94381f2cb092027c4a17dc30b0190dc2c06417),(leaf 31 0xc2689c0fc6da1c3f90942d9860d14381f2c2e887f1285f30c2402807)⟩),(leaf 15 0x2ca9440bf615503fb050e07caa89a07c4a17d63)⟩),closed,closed,closed⟩)⟩))),(leaf 35 0x1a61440ea7c50b6c19630a20753e615503fb248c07c84a17dc30000105c04ab25c3)⟩),(fork 0x13a5c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,closed,(fork 0x402457 ⟨(fork 0x208247 ⟨(leaf 39 0xa92381f2baa503eb4ed0c84a17cd30ad0cbeb36d0cb76d0c020820721285f74c0208227),(leaf 25 0xb5df0cb5b70cb5f70c020c2270083091c84a17d73)⟩),(leaf 17 0x1538d2c92be0b72d0c84a17d93)⟩),closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k87 : CertifiedGoal eight := ⟨g87,block_compact (ts:=decode 1 0x40017) (out:=[g88,g93]) (by decide +kernel) ⟨k88.valid,k93.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k96 : CertifiedGoal eight := ⟨g96,(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 15 0xe2c703e784001f3c7180f84bf57c3),(fork 0x1b57c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x40437 ⟨(fork 0x460207 ⟨(fork 0x460217 ⟨(leaf 43 0x5bb6e98084ad6dd3200888dc5bbee98084ad7dd31118805c2420407),(leaf 21 0x16ef9a602ca0701f12b5f34c4002417)⟩),(leaf 21 0xb1c69627d6efae60212b5f5cc4462017)⟩),(leaf 21 0xaa06960fd6eef260212b5de4c4422437)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x1dd7c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4200437 ⟨(fork 0x6c00207 ⟨(fork 0x6c00217 ⟨(fork 0x2420427 ⟨(leaf 43 0x5bb6e98084ad6dd3110088dc5bbee98084ad7dd30208805c2420407),(fork 0x6840217 ⟨(leaf 37 0x16dafa6012b35f4c806240716fafa61e30ef84add7d30208805c6840237),(leaf 21 0x16eefa60212b5df4c0822017)⟩)⟩),(leaf 49 0xb776d316ed9a60212b5b34c440223716ef9a60212b5f34c82224171188201c4620827)⟩),(leaf 33 0xb9e707f5bbbb98b76d733279c1fd6efae60212b5f5cc08220170908101c2420427)⟩),(leaf 56 0x16eef26348983fda44c28dfb6c9c07c4ad7793110890dc5b6bc98da260ff6d1310f84acd7932018901c5bebc98da689847db44c43e12b75e4c44224370910015c2440037)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0xdd7c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x20427 ⟨(leaf 44 0x16d9b86f666e198490385faf3370c80624172018901cb9c601f5bbee18636a8483f5baf864256bee19840e2c4faf5f70c44220371108805c0020407),(leaf 14 0xb1c601f5bebe1bdbaf865d038b13ebdd7c3110880dc4422017)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x17d7c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400437 ⟨(fork 0x8200207 ⟨(fork 0x8200217 ⟨(fork 0x20427 ⟨(fork 0x20407 ⟨(leaf 33 0x5bbee98166be196ebe18048842e4256bee98bd7dd3200880dc8022017),(leaf 33 0x5b66e98166be196ebe18040800e425666e99a51240f5bebccdd32018905c8062407)⟩),(leaf 41 0x16fafa6059af865baf86010200396b6e196bee18c88006e322000b9095bafa665240f23ebdd7d3200880dc8022017)⟩),(fork 0x6420827 ⟨(fork 0x6420807 ⟨(leaf 29 0x16ef9a605ad9864256be698bd7cd3010890dc0422417),(leaf 29 0x5b6669816b6619095999a669440f23ebcccd32018905c8062407)⟩),(leaf 29 0x16fada605af9864256eb698bdd6d3010890dc0422417)⟩)⟩),(fork 0x20427 ⟨(fork 0x20407 ⟨(leaf 29 0x16efae605aed864256beb98bd7d73200880dc8022017),(leaf 29 0x16d9ae605aed86425666b98bccd732018905c8062407)⟩),(leaf 37 0x16faee605aed865ad9865af986810132ba0404c6e4256ebb98bdd773200880dc8022017)⟩)⟩),(fork 0x2420807 ⟨(leaf 29 0x16d9b2605ba786425666c98bccd932018905c8062407),(leaf 33 0x5bebc981669e196e9e188c0844e4256ebc98bdd7931108915c4422437)⟩)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240007 ⟨(leaf 57 0x38d24607e4cd2c907eb7d7c302566be18716481f38b240f9440d241fadf5e4ca9c69227d6eeee62db5b4c5bebe9818c042e06301038048086e7901000fcf34603e12f35f0c0240017),(leaf 37 0xd309181f8b7d79316faee62df5b4c5bebe98050042e01401038084086e04b6d7c3)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k97 : CertifiedGoal eight := ⟨g97,(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x1d77c3 (fork 1 (fork 1 ⟨closed,(leaf 57 0x2ddde4c5b6bc98b7d7931108015c4420037286981fd6eeee62dddb4c5bbbe98b6d7d316fafa6041011b8104042e360010b8d80040e210021b9c10007ce30603e1)⟩))),(leaf 31 0x1a60c07c998501f5bbbe18b6d7c32861407d6faf86221011b8884042e04ad77c3)⟩),(fork 0x1777c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400437 ⟨(leaf 53 0xb7777316daee62df5dcc80202372008085c5bbb698b6d6d316fada6021001b8084002e2dddf4c5b6be98b7d7d3200808dc80202172080085c8200207),(leaf 17 0x2ddde4c5b6bc98b7d7931108015c4420037)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k95 : CertifiedGoal eight := ⟨g95,block_compact (ts:=decode 1 0x4020007) (out:=[g96,g97]) (by decide +kernel) ⟨k96.valid,k97.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k98 : CertifiedGoal eight := ⟨g98,(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0xf17c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2800217 ⟨(fork 0x2800237 ⟨(fork 0xac00427 ⟨(leaf 43 0x16edb866583cd1be6d85c3f884ad6dc3308088dc5bbee186d85c3f884ad7dc30200805cac00407),(leaf 21 0x5bbbe1ac8a079a67c697583fb6d226e1f212b5df0c0802017)⟩),(leaf 43 0x16ed98630ba271a5fcdb4387f212b5b30cc20223716ef98661758d07e3671207c84ad7cc31000901c6400827)⟩),(leaf 21 0x16efac62c79a592b7c212b5f58c0802017)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0xb17c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 55 0x5bb6c1b0baa79aa7cb9c381f084ad6d83286961fd7adb06400111b9000442e4cb240faddf70cb9e681f32b2a1fc4256bee19434b204faf5f70c44020371100805c0000417),(leaf 11 0x2471858f3fd6adb0648c2c91d3fad5f70c0000417),closed,closed,closed⟩)⟩)))⟩),(fork 0x1397c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400437 ⟨(fork 0x8200207 ⟨(fork 0x8200217 ⟨(leaf 33 0x5bbee98166be196ebe18040842e4256bee98bd7dd3200080dc8002017),(leaf 29 0x16ef9a605ad9864256be698bd7cd3010090dc0402417)⟩),(leaf 29 0x16efae605aed864256beb98bd7d73200080dc8002017)⟩),(leaf 29 0x16efb26a1c6982fcb1c6982fc5ba7864256bec98bd7d931100915c4402437)⟩),(leaf 23 0x2259440e9fd6afb2648b2873feb57d732679650f3fd6af9a64cf34b1d9fad5f74c82002172080081c2400437),closed,closed,closed⟩)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k94 : CertifiedGoal eight := ⟨g94,block_compact (ts:=decode 1 0x40017) (out:=[g95,g98]) (by decide +kernel) ⟨k95.valid,k98.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k86 : CertifiedGoal eight := ⟨g86,block_compact (ts:=decode 1 0x4002017) (out:=[g87,g94]) (by decide +kernel) ⟨k87.valid,k94.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k76 : CertifiedGoal eight := ⟨g76,block_compact (ts:=decode 1 0x4002237) (out:=[g77,g86]) (by decide +kernel) ⟨k77.valid,k86.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k102 : CertifiedGoal eight := ⟨g102,(fork 0x22407 ⟨(fork 0x22417 ⟨(fork 0x222407 ⟨(leaf 15 0x1c50610017ce2460c1f84bed4c3),(fork 0x220427 ⟨(fork 0x220407 ⟨(leaf 15 0x798481f3cc180fa0512183f40a2460ccf84bf74c3),(fork 0x1b74c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 49 0x2cae79c2fc4ad3d7306d12c60c2fb2aa64fd955327e4acb5730113189cba4601f5b7ab986cb18307e12b3d5cc0424207001990dc0066417),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x200427 ⟨(fork 0x200407 ⟨(fork 0x1df4c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x426037 ⟨(leaf 43 0x5bdab98084adb5730113189c5bfab98084adf5730201185c0426057),(leaf 55 0xb6ca078bf12b5f5cc0212b375cc000c24716fbae60212b775cc0804617020189dc0806257)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 25 0x40c2c907e2f6d30cb24681f5efa618044d02e44f240f84adf4c3)⟩),(leaf 37 0x3c9180f9640e243cfebdb57317beae6001321b9640e243cfebdb4d32c9223fd7be9a6021303b8040088e04b7f4c3)⟩)⟩)⟩),(fork 0x204027 ⟨(leaf 31 0x7123a1f3ce003f9e51018402ff04bb34c301e40610017cf3470c20be12fcd30c0204007),(fork 0x244027 ⟨(fork 0x244007 ⟨(fork 0x1db4c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 53 0x5be6b980b4c1e70bf12b5f5cc042566eb980994cef92b775cc082a077020a815c0420017),closed,closed,closed,closed⟩)⟩))),(leaf 23 0x143ce104fad5f30ca2070627d7bb98604adb4c3)⟩),(leaf 35 0x2d5f5cca1c5900fd6af9a60144123943cd2032bebddd732881e6901edf5eee698051048e04b7b4c3)⟩)⟩)⟩),(fork 0x20427 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(leaf 15 0x1c40e87ce20703e796184005f04bb5cc3),(fork 0x200427 ⟨(fork 0x200407 ⟨(fork 0x1ddcc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x420017 ⟨(leaf 47 0xb6ca078bf12b5f5cc042566eb99948d1fe1e6d927e84addd73021099dc0842657),(leaf 17 0x2ddb5cc5b66b98b7cd73012099dc0482657)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 25 0x1020703e5913c70f3faf3730cb24401f5eee618008406e04addcc3)⟩),(leaf 37 0x3c81c0f9640e1c3cfebcdd732c91007d7bbae6002101b9640e1c3cfebcdcd317bb9a6022113b8040088e04b7dcc3)⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(leaf 31 0x79877c5bbbb98b6d77316faee6041101b8104402e812184005f04bcdcc3),(leaf 29 0x794381f06870c0f9095b998604acdcc3)⟩),(leaf 45 0xe28703e0d0e181f212b735cc1a1c303e4256e6698050040e04b6dcc3)⟩)⟩),(fork 0x200427 ⟨(fork 0x200407 ⟨(leaf 31 0x16eeee62db5dcc5bebb98104406e041100b9e184003f04bd7cc3),(fork 0xd7cc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 51 0x138f97d6b6619095ad986159397d666619095999860da25060fc84adccc30108905c0422407),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x177cc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x200447 ⟨(leaf 51 0x16b6619095ad9a605ad9864256666983688607c84adccd30008a01c0022827),(leaf 51 0x16bb619095adae605aed86425666b983688607c84adcd730008a01c0022827)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k103 : CertifiedGoal eight := ⟨g103,(fork 0x24027 ⟨(fork 0x24007 ⟨(fork 0x224027 ⟨(leaf 31 0x1c31df3ce003f9e50a18402ff04bb4cc301e28610017c12fd330c0224007),(fork 0x204027 ⟨(fork 0x204007 ⟨(leaf 35 0xb76d73016573ce17e256beb98084002e81448a185f04bdccc3),(leaf 23 0x143ce104fad5f30ca2070627d7af98604adccc3)⟩),(leaf 35 0x1438903eb57d732871648a17d6af9a60104123943cd1432bebd7d732881e68a1edf5ebe698041048e04b7ccc3)⟩)⟩),(fork 0x240007 ⟨(leaf 22 0x7b3330c1c59df16eeee6790286100bfc12f3330c0240017),(leaf 49 0x34c247102f85648e07d6bb61909599ae605ad986425666698050040e04b6ccc3)⟩)⟩),(fork 0x204027 ⟨(leaf 22 0x7b5b30c05bbbb99c28610017c12f5b30c0204007),(leaf 49 0xc2c7101f816bb619095adae605ad9864256b6698041048e04b76cc3)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k101 : CertifiedGoal eight := ⟨g101,block_compact (ts:=decode 1 0x2417) (out:=[g102,g103]) (by decide +kernel) ⟨k102.valid,k103.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k104 : CertifiedGoal eight := ⟨g104,(fork 0x2417 ⟨(fork 0x202407 ⟨(leaf 35 0x898592309a7d6feac6698406017f3491c317e12bb130c0c24603e34b0c23fe12bf130c0202417),(fork 0x200427 ⟨(fork 0x200407 ⟨(leaf 52 0x69438c0fc1754d305f8959bac62a50c07d83c303ec2c6982fc4adb5632eb2a703f54a180f9858d305f895beac6040313b8100c4ae04af64c3),(leaf 23 0x48d30a184d3eb53dc32471848657d79eb8604ab64c3)⟩),(leaf 35 0x1230603eb53d7324612303f5a9e698040088e2f3d5cc91c696199f5e7a698040088e04b3e4c3)⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(leaf 29 0x2448c07d64d20feb12301f299e601f1285f58c3450c2002f84af24c3),(leaf 29 0x123c91c60be593483fae40a183f21284f70c04ab24c3)⟩),(leaf 57 0x2d77c32d6dc32d7dc30083089c020c24721284f5cc910301f289e203eb4ed0c84a13cd30082091c04b3a4c3)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k100 : CertifiedGoal eight := ⟨g100,block_compact (ts:=decode 1 0x40017) (out:=[g101,g104]) (by decide +kernel) ⟨k101.valid,k104.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k105 : CertifiedGoal eight := ⟨g105,(fork 0x40017 ⟨(fork 0x20427 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(leaf 51 0x346143f9334a201fadcf5cc05754d305f895a7ae602312039c48610017ce30503e12ed5b0c0d28603e7061000fc12fd5b0c0220407),(fork 0x200427 ⟨(fork 0x200407 ⟨(leaf 41 0x5bb6b98b77d730165738d17e256beb98104402e021000b9e490183f04bdd6c3),(leaf 43 0xe289141f8b77cc30a91200facccc3212b5f30ca9e68627d7af98600114038004504e3cd140f84add6c3)⟩),(fork 0x17d6c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x200447 ⟨(leaf 29 0x16ef9a605ad9864256be69953ce30333ebd7cd3010890dc0422417),(leaf 29 0x5bbeb9816bb619095afae654e30313ebd7d730008a01c0022827)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240007 ⟨(leaf 39 0x1a40a07c5b6661812b35b0c1a51007c91a610215f5bbbb99c38610017ce30503e12f35b0c0240017),(leaf 25 0xc20503e2db35cc5b66698050040e04b6d6c3)⟩)⟩),(fork 0x200427 ⟨(leaf 39 0x5bb661812b5db0c089858827d6eeee66861000fcd2c503e12f5db0c0200407),(leaf 25 0x2ddb5cc5bb6698040088e04b776c3)⟩)⟩),(fork 0x200427 ⟨(fork 0x200407 ⟨(leaf 35 0x44b286120faddf58c2c9a41fd620603e554cb285f895afac6040100b98184003f04af16c3),(leaf 45 0x102ca206134fad4f70c5b9ee185d44c3fb038607c84ad3dc32461438657d7a7b86020120b8080480e04ab16c3)⟩),(fork 0x1396c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x200447 ⟨(leaf 29 0x16e79a605ad98642569e699230b24333ebd3cd3010090dc0402417),(leaf 29 0x16e7ae605aed8642569eb98bd3d730000a01c0002827)⟩),(leaf 11 0x81448c241f5a9eb9902891c6134fad4f34c0200447),closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k99 : CertifiedGoal eight := ⟨g99,block_compact (ts:=decode 1 0x2407) (out:=[g100,g105]) (by decide +kernel) ⟨k100.valid,k105.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k75 : CertifiedGoal eight := ⟨g75,block_compact (ts:=decode 1 0x4000237) (out:=[g76,g99]) (by decide +kernel) ⟨k76.valid,k99.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k110 : CertifiedGoal eight := ⟨g110,(fork 0x4022037 ⟨(fork 0x4222017 ⟨(leaf 15 0x1a484003f04bed563),(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 15 0xe2c503e792401f3c9207f84bf7563),(fork 0x1b7563 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4420217 ⟨(fork 0x4420237 ⟨(fork 0x8066257 ⟨(leaf 43 0x5bdab980b8d2ca2567c4adb5732913121c5bfab98084adf5730909009c8066277),(leaf 55 0x212b5f5cc02daea93f12b375cc644c06716fbae60212b775cc24240271019815c4066037)⟩),(leaf 55 0xb4c1c68bf12b5b5cc02d2ca13f12b335cc644c06716f9ae602e34b28859f12b735cc6004447008990dc0226417)⟩),(leaf 55 0xb2b9c68bf12b5ddcc0212b35dcc644c0672e91607d6faee60212b75dcc24240271019815c4066037)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x1df563 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4420217 ⟨(fork 0x4420237 ⟨(fork 0x4426257 ⟨(leaf 43 0x5bdab98084adb5732913121c5bfab99a51003e084adf5731a01009c4426277),(leaf 55 0x212b5f5cc0212b375cc200c06716fbae60212b775cc68040270a01815c2806037)⟩),(leaf 55 0x212b5b5cc0212b335cc200c06716f9ae60212b735cca444447191190dc6446417)⟩),(leaf 55 0x212b5ddcc0212b35dcc200c06716faee6651400f8212b75dcc68040270a01815c2806037)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 43 0x1e594403f17bad862f7330c5eee618bdb4c317be986611313b9844c4ae611011b9844042e40e200f84adf563)⟩),(fork 0x17f563 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4200027 ⟨(leaf 29 0x1540f345faf75b4cb2281e6a9f5ee6699740f345faf7734c5eda698bdf4d311098a5c44262771108095c4420237),(leaf 29 0x54f343faf75dccb2279a2fd7b9ae65cf343faf775cc5edab99850f9bebdf573200989dc8026257200808dc8020217)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩),(fork 0x204027 ⟨(leaf 31 0x1a40c87ce3400fe712384005f04bb356301c384003f38c18207e12fcd58c0204007),(fork 0x244027 ⟨(fork 0x244007 ⟨(fork 0x1db563 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4420217 ⟨(leaf 47 0xb2b9c68bf12b5b5cc0425666b98084adcd730902915c240a437),(leaf 55 0xb2b9c68bf12b5ddcc692400f8212b35dcc002804716faee66903cd2c2f9c6580fe212b75dcc0862017020a81dc082a057)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 41 0x2871a1fd6aed8655138d17eb56cc32a71a1fd6af986410210b9040840e50f343faf75b0c5ee6619040840e04adb563)⟩),(fork 0x17b563 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 23 0xa1c60e27d7baee651038c1ccfaf735cc40042072879c60e67d7bada65103ce307ffebdccd32118895c2288067),(leaf 35 0x16aeee62d5b5cc5abeb98800842e20021039434c284fad5db4caa2698519f5ab6699534c284fad5f34c84622772118895c2288067),closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k111 : CertifiedGoal eight := ⟨g111,(fork 0x4020007 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(leaf 15 0x68e321f347180f9c504003f04bb5d63),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x1ddd63 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4420217 ⟨(leaf 47 0x212b5b5cc0425666b99a40c1fe084adcd732920905ca482407),(fork 0x6842017 ⟨(leaf 43 0x16daee60212b35dcc40640273079c1fd6faee66d138c23e084add7730a08001c6842037),(leaf 21 0x2e79c1fd6eeee60212b5ddcc2820007)⟩)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 37 0x3c7180f9640e19cfaf35b0cb24801f5eeb618008406e59038673ebcccc317b9986524120b9844042e04addd63)⟩),(fork 0x17dd63 (fork 1 (fork 1 ⟨closed,(leaf 57 0x387180f963cd19cfaf35dccb24781f5eebb98008406e58f34673ebccd732c92278bf5ee6b98c10482e401010b963cd19cfaf35b4c5eeb69848840ae58f34673ebcccd32c92281ef7d7b99a6304120b8884046e210001381)⟩)))⟩)⟩),(fork 0x240007 ⟨(fork 0x240017 ⟨(leaf 31 0x1c59df16eeee62db5dcc5bebb98104406e041100b9e404003f04bcdd63),(leaf 31 0x38d240f962c91fe16be619095bad8604acdd63)⟩),(fork 0x16dd63 (fork 1 (fork 1 ⟨closed,(leaf 57 0x34c240f816bb6196b661dd6d743667d6be618458402e11610039095baee658e3be16bd21d951e503f5af98611420039095bada6114001381)⟩)))⟩)⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(leaf 31 0x5bbbb98b6d77316faee6041101b8104402e704001f04bd7d63),(leaf 57 0x58a0c0f84ad76c30ba05060fc2566b619728803e16be619095bad86401101b9004402e04ad7d63)⟩),(fork 0x177d63 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4200027 ⟨(leaf 43 0x95aeda61740303e12b35b4c0b5f30c84add6d31108815c4422037),(leaf 51 0x256bbb985d00c0f84acd7732e71007c2d76c32d6cc3baca8e07eb5f30cc2220173088801c84add773200880dc8022017)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k109 : CertifiedGoal eight := ⟨g109,block_compact (ts:=decode 1 0x4022017) (out:=[g110,g111]) (by decide +kernel) ⟨k110.valid,k111.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k112 : CertifiedGoal eight := ⟨g112,(fork 0x24027 ⟨(fork 0x24007 ⟨(fork 0x224027 ⟨(leaf 31 0x1a29df38d003f9c48810017c12ed358c1a50a3fc7081000fce3051020be12fd358c0224007),(fork 0x204027 ⟨(fork 0x204007 ⟨(leaf 51 0xaa87102fd6eeee602cae71a2fc4ad77730208805c05858e345f895adae6221010b9e490203f04bdcd63),(leaf 41 0x2871a1fd6aed8655138d17eb56cc32a71a1fd6af986411210b9044840e50f343faf5db0c5eb6619044840e04adcd63)⟩),(fork 0x17cd63 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 23 0xa1c60827d7aeee651038c10cfaf5b5cc40242072879c60867d7aeda65103ce304ffebd6cd32108895c2208067),(leaf 35 0xa1a401f5abbb99544d201fad5b5cca9a401f5abeb98804842e20121039434c284fad5db4caa2698519f5ab6699534c284fad5f34c84222772108895c2208067),closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240007 ⟨(leaf 46 0x1a610303f2a71850f67ca9440c1a9f0959ad8604accd63069477c5bbbb99c38810017c12f3358c0240017),(leaf 39 0xc2c8181f85460c0f84acd7732a69df2a71238657c2566b698450004e04b6cd63)⟩)⟩),(fork 0x204027 ⟨(leaf 46 0x1858c07c2848c183f095aed8604ad6d63016eeee66881000fc12f5b58c0204007),(leaf 39 0x2ca180f85060c0f84ad77730a1a4060fc256bb69844100ce04b76d63)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k108 : CertifiedGoal eight := ⟨g108,block_compact (ts:=decode 1 0x4002037) (out:=[g109,g112]) (by decide +kernel) ⟨k109.valid,k112.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k113 : CertifiedGoal eight := ⟨g113,(fork 0x4002037 ⟨(fork 0x4202017 ⟨(leaf 53 0x2c8140f844b288153fadf5d8c5be6b18b7b56316feac6220514b8880c4ee220312b9858e00df308187f84aec56302c8140f985804fc12bf158c4202037),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0xf6563 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2c00217 ⟨(fork 0x2c00237 ⟨(fork 0x806257 ⟨(leaf 31 0x1b657412f96574c0f895b6ac61a5d60fe212b7d58c0806277),(leaf 31 0x1b68d2cdf96574c0f8959bac60dae881f2cae981f12b7758c0406057)⟩),(leaf 31 0x69934b37e5859203e25666b1834b20703f2c2c901f12b7358c4606437)⟩),(leaf 31 0x10959aec658f38d07e615503fb0692383f212b75d8c0406057)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 53 0xc24503e2461648a9fd6aef862d5b70c9985922a7f5abee1888004ae220011b9234b204faf75f0c99c696419f5ee6e18bdb5c328696409f5efae19000c4ee220012b8880046e04ab6563)⟩),(fork 0x13e563 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4200027 ⟨(leaf 29 0x1234c285faf75b4c99c698529f5ee6699434c285faf7734c5eda698bdf4d311018a5c44062771100095c4400237),(leaf 29 0x48c283faf75dcc99c6142fd7b9ae650c283faf775cc5edab99544c9bebdf573200189dc8006257200008dc8000217)⟩),(leaf 35 0x916281f5abbb9933cb141fad5b5cc5abeb99000046e400010b922ca2054feb576d316ad9a64cb288153fad5f34c4400257110008dc4200027),closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0xf2563 (fork 1 (fork 1 ⟨closed,(leaf 57 0x50d30a07ea1e6980fcb10281f21285dd8d651340cb7ea9c6140fd540e301f9720503e4250b6b1a661007ca9030a2fcb90281f2a20581f1285f58c4c062771301895c30408007e1)⟩))),(fork 0xb2563 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,closed,(leaf 49 0xa206980fc2d7dc321285df0c18347101f90942db8654818517e5d44c3fb038807c84a17dc31100095c4400237),closed,closed,closed⟩)⟩)))⟩),(fork 0x13a563 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,closed,(fork 0x2208067 ⟨(leaf 48 0x144cd1c1f84a176d30ae88c0fad3b4321285b34caa62f5f2ba2303eb4ed0c84a17cd3210089dc8402257),(fork 0x4004207 ⟨(leaf 51 0xb2a718595f2caa41feb5df0edae51feb5b70cb5f70c62084471882119c84a16d7302d77c32d6dc32d7dc30883011c220c06721285f5cc4004217),(leaf 12 0x55434c2caf944cd181f84a17773)⟩)⟩),closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k107 : CertifiedGoal eight := ⟨g107,block_compact (ts:=decode 1 0x40017) (out:=[g108,g113]) (by decide +kernel) ⟨k108.valid,k113.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k115 : CertifiedGoal eight := ⟨g115,(fork 0x4020007 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 15 0xc24503e684001f345100f84bf5763),(fork 0x1b5763 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4420217 ⟨(leaf 43 0x16edae602c2c6162fc4ad6d730008901c5bbeb98084ad7d731118805c4420237),(leaf 21 0x99859227d6eeee602baa79c627f12b5ddcc4462017)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0x1dd763 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4420217 ⟨(leaf 43 0x2a81a60bf5bb6b98084ad6d730900901c5bbeb98084ad7d730208805c4420237),(leaf 21 0x286981fd6eeee60212b5ddcc0822017)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0xdd763 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0xc220217 ⟨(fork 0xc220237 ⟨(leaf 29 0x16ef98605ad9864256be618bd7cc3200880dc8022017),(leaf 29 0x16ed98605ad9864256b6618bd6cc30900905c2402407)⟩),(leaf 24 0x2dddb0c0256bb619538c0febd76c3200880dc8022017)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x17d763 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4200027 ⟨(fork 0x4420237 ⟨(fork 0x4420257 ⟨(leaf 29 0x5bbe6985d654883f5ad9864256be698bd7cd31108815c4422037),(leaf 29 0x16ed9a617547cdf5ad9864256b669963ce34b53ebd6cd30000905c0002407)⟩),(leaf 24 0x2dddb4c3079207c256bb698bd76d31108815c4422037)⟩),(fork 0x8020217 ⟨(fork 0x8020237 ⟨(leaf 29 0x16efae605aed864256beb98bd7d73200880dc8022017),(leaf 29 0x16edae605aed864256b6b98bd6d730000905c0002407)⟩),(leaf 24 0x2ddddcc0256bbb99534b0febd7773200880dc8022017)⟩)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240007 ⟨(leaf 39 0x1858e203f16dad8604acd7630612381f16eeee668c1000fcd2c403e12f35d8c0240017),(leaf 25 0x2ca1c407e2db5dcc5b6b698450004e04b6d763)⟩)⟩),(fork 0x4200007 ⟨(leaf 39 0x1650807c5bbb61812b5dd8c05bbbb99810007cc28403e12f5dd8c4200017),(leaf 25 0xa24403e2ddddcc5bbb698840004e04b77763)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k116 : CertifiedGoal eight := ⟨g116,(fork 0x4200007 ⟨(fork 0x4200017 ⟨(fork 0xf1763 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2c00217 ⟨(leaf 43 0x91a5122cff5bb6b19338b241f975130fec2e60e47c84ad6d631080901c91a50a37d6efac62a716391f5d44c3f884ad7d630200805c2c00237),(leaf 21 0x5bbbb1944d230b0be593483fac696391f212b5dd8c0802017)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0xb1763 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4400237 ⟨(leaf 55 0x5bb6e183260c07c84ad6dc32661648c67d7adb8600012038000484e48d1c9faddf70c30aa81fc4256bee1932c9184faf5f70c44020371100805c4400257),(leaf 29 0x892381f5bbbe1816bbe19095aef8648b24613ebd77c3110080dc4402017)⟩),(leaf 17 0x40a247153fad5df0c5ab6e1912891c54feb57dc31100095c4400237),closed,closed,closed⟩)⟩)))⟩),(fork 0x139763 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4200027 ⟨(fork 0x4400237 ⟨(fork 0x4400257 ⟨(leaf 29 0x5bbe698615503fd1265f5ad9864256be698bd7cd31100815c4402037),(leaf 29 0x16ed9a605ad9864256b6699330b28853ebd6cd30000905c0002407)⟩),(leaf 24 0xb776d30aa860c0fc256bb698bd76d31100815c4402037)⟩),(fork 0x8000217 ⟨(fork 0x8000237 ⟨(leaf 29 0x5bbeb985123bf5aed864256beb98bd7d73200080dc8002017),(leaf 29 0x16edae65953cd2c2f85aed864256b6b98bd6d730000905c0002407)⟩),(leaf 24 0xb777732aa1c583f2aa1807c256bbb9922880febd7773200080dc8002017)⟩)⟩),(leaf 35 0x2049029ff5abbb9913492059feb56d732249029ff5abeb99000046e400010b902481854feb576d316ad9a6449206153fad5f34c4400257110008dc4200027),closed,closed,closed⟩)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k114 : CertifiedGoal eight := ⟨g114,block_compact (ts:=decode 1 0x40017) (out:=[g115,g116]) (by decide +kernel) ⟨k115.valid,k116.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k106 : CertifiedGoal eight := ⟨g106,block_compact (ts:=decode 1 0x4002017) (out:=[g107,g114]) (by decide +kernel) ⟨k107.valid,k114.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k74 : CertifiedGoal eight := ⟨g74,block_compact (ts:=decode 1 0x4000217) (out:=[g75,g106]) (by decide +kernel) ⟨k75.valid,k106.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k122 : CertifiedGoal eight := ⟨g122,(fork 0x400017 ⟨(fork 0x4022257 ⟨(fork 0x4222237 ⟨(leaf 31 0x4adb54301e7165005fc12ecd50c0200427),(leaf 47 0x4b6dd430f2c943e3cb240f812b3750c0204027038a240f812b7750c4222037)⟩),(fork 0x200427 ⟨(fork 0x200407 ⟨(leaf 31 0xf30b03e04adcd430012ed350c0600427),(leaf 47 0x4b6cd431034efa069df450003f812b3350c004bccd430081001c0204027)⟩),(leaf 47 0x782001f3cd040f84b36d4302058c07c12ddb50c004ad6d430181111c0204427)⟩)⟩),(leaf 15 0x4be8543)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k123 : CertifiedGoal eight := ⟨g123,(fork 0x4022017 ⟨(fork 0x400017 ⟨(fork 0x4022037 ⟨(fork 0x4222017 ⟨(fork 0x4222037 ⟨(leaf 31 0x1034c03e04add74302269238c17c12ed5d0c4622017),(fork 0x204027 ⟨(leaf 58 0x2271df44e300f86122c0f84adb4c301095be9861100413812b35d0c1138c281f812f35d0c0204007),(leaf 15 0x2069807c04b6d743)⟩)⟩),(leaf 47 0xf38c03e3cc280fa050e30217d0287181fbe12cddd0c1034c03e89838c0fc12dddd0c40b290f902ca03e04ad77431188001c4220017)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(leaf 47 0x20698503f40d300fa260c07c12dcdd0c44e310fa2718503f48c20607e92069037c12b4dd0c2271537d138903e04bd37430181001c0604027),(leaf 45 0x1e61df3cc280f8084adb4d3016573ce17e256fa698400100e816301f04b33743)⟩),(leaf 15 0x716501f1e08007cf34a041f84b5b743)⟩)⟩),(leaf 45 0x694481f01095be9a604ba1743034a240f812f85d0c4022037)⟩),(fork 0x4020007 ⟨(fork 0x400017 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 47 0x44e340fa4690303f48d200f84b75f431244f03e4cd180f9344e218f84ad5f43091e413f48f280fa6510303f04bd5f431188005c4620007),(fork 0x135f43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x400437 ⟨(leaf 47 0x212b7774c04256dae98084adf5d30990101c2640427),(leaf 15 0x84adcd93)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 15 0xf30b03e81640c085f40b20604cf84b5df43)⟩),(fork 0x14df43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x400437 ⟨(fork 0xa40217 ⟨(fork 0xa42037 ⟨(fork 0x2a40427 ⟨(leaf 43 0x5bdae98084adb5d32108995c5bfae98084adf5d3118088dc2a40407),(leaf 15 0x84adddd3)⟩),(leaf 5 0xb7cdd3)⟩),(leaf 11 0x16f69a62dfd34c2000807)⟩),(leaf 21 0xaa06960fd6faf261a5d60fe212b7364c0642437)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x4020017 ⟨(leaf 55 0x5d03cd2caf965503cb2be095b9b26012b6d74d63cd2c8f983cb1fe1095beba630402038804086e790301f04b85f43),(leaf 25 0x71a5940fce2ca03e2ecdc0c5dbba18000082e04a85f43)⟩)⟩),(fork 0x400017 ⟨(fork 0x157f43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x400437 ⟨(fork 0x4a00217 ⟨(fork 0x4a02037 ⟨(fork 0x4a20427 ⟨(leaf 43 0x5bdae98084adb5d30110995c5bfae98084adf5d3118088dc4a20407),(fork 0x4624447 ⟨(leaf 43 0x5b6ee98084acddd3001199dc5beee98084adddd3118088dc4624427),(leaf 21 0x16efba60212b5f74c4602237)⟩)⟩),(leaf 17 0x2ddb74c5b66e98b7cdd3010a111c0428467)⟩),(leaf 29 0xb77cd316db9a62df734c04248270109211c5bda698b7f4d30008201c0020827)⟩),(fork 0x4602437 ⟨(leaf 47 0x3681407c84ad6d93071140a07e5a61003e25666c983892007cb492007c4adcd93010a111c0428467),(leaf 17 0x2ddde4c5b6bc98b7d7931089201c4224827)⟩)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0x17f43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 53 0xbd7b03179b6062f76c0c0028887000a229c5ed9818004910e2f5ed0c5e6da18bddb43000a221c00288a717b66862f7cd0c00248670009221c0000417),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k121 : CertifiedGoal eight := ⟨g121,block_compact (ts:=decode 1 0x4022237) (out:=[g122,g123]) (by decide +kernel) ⟨k122.valid,k123.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k124 : CertifiedGoal eight := ⟨g124,(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(fork 0x220407 ⟨(leaf 31 0xf30b03e04add3430207982805fc12ed4d0c0620427),(leaf 51 0x802001f04b6d3431034ef8aa079a58d5fd67cac604acd343040d2c907e8a050a017f2258a07c4bcd3430081001c0204027)⟩),(leaf 47 0xe2c903e782001f3cd040f84b3734303cc2c0fa008007c12ddcd0c0f28903e04ad73430189111c0224427)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(fork 0x604007 ⟨(leaf 15 0x1034803e890281f04bd3343),(leaf 55 0x40d2d0f81a40f0fe256e66183681e1fc4adb4c301095be986030120b8040482e04ad3343)⟩),(leaf 15 0x1e61607cf30b03e816281f04b73343)⟩),(leaf 19 0xe2cef85bfab99e71438a049f04b33343)⟩),(leaf 15 0x1c08007ce309041f84b5b343)⟩)⟩),(leaf 35 0x167cae669838a017f04ba13430309200f869640a127f12f84d0c0020407)⟩),(fork 0x24447 ⟨(fork 0x400017 ⟨(fork 0x24427 ⟨(fork 0x224447 ⟨(fork 0x224427 ⟨(fork 0x624447 ⟨(fork 0x624427 ⟨(leaf 15 0x1138903e91238a0fd24501c5e3e91238a6fc4bd5b43),(fork 0xd5b43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 57 0x4256ebe18388a01fc4adcdc30751403f895b6b860212b7d70c0642037009080dc0242017),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 15 0x1034c03e89838a0fd1307145f84b75b43)⟩),(leaf 49 0xb7d79316f69a62dfd34c000243716f9ba62ded74c5bfae980c8406e012101b80c8042e020021ba058e283f04b35b43)⟩),(leaf 15 0x38b280f9e08007cf347041f84b5db43)⟩),(leaf 55 0x99e501f59cbc98b3e57316749a62cf934c00024371672fa62ce974c59f2e98148406e052100b8148042e05201038080086e702001f04b4db43)⟩),(fork 0x24427 ⟨(leaf 37 0xb39793167c9a62ce974c59f2e98010c4ee006354b8004900e70e281f04b85b43),(leaf 32 0x1a51207c2accc0c2e40a07c255b9a18000082e04a85b43)⟩)⟩),(fork 0x400017 ⟨(fork 0x157b43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x400437 ⟨(fork 0xa04047 ⟨(fork 0xa04027 ⟨(fork 0xa00427 ⟨(leaf 47 0x5bb6e98b6cdd316f9ba60214223808508ce2ddf74c5b6ee98b7ddd3018a219c062888716f6ba62dfd74c0a248470289219c0a00407),(leaf 17 0x2dddf4c5b6be98b7d7d3018a219c0628887)⟩),(leaf 47 0x5bb6698b6ccd316f99a60214223808508ce2ddf34c5b6e698b7dcd30109209c042484716f69a62dfd34c00208070008209c0002437)⟩),(leaf 29 0xb77d7316dbae62df75cc0628867018a221c5bdab98b7f5730289211c0a24867)⟩),(leaf 17 0x2ddde4c5b6bc98b7d793008a311c0228c67)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0x17b43 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x417 ⟨(fork 0x42277 ⟨(fork 0x24867 ⟨(leaf 25 0xcb089a27cca0281f095b6b86012b7d70c0024847),(leaf 41 0x84ad7dc334ca4689f3488a07c2566ee19a65240d83e04adddc3000a219c0028887)⟩),(leaf 12 0x58f340fa879207d720503ebaa59047c4ade5c3)⟩),(leaf 54 0x256d2c18a9c481f084ad6d831638903eca0281f09599b06c2279c699f2c71207c12b7360c0028467000a121c0042277)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k120 : CertifiedGoal eight := ⟨g120,block_compact (ts:=decode 1 0x4002257) (out:=[g121,g124]) (by decide +kernel) ⟨k121.valid,k124.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k128 : CertifiedGoal eight := ⟨g128,(fork 0x400017 ⟨(fork 0x4022037 ⟨(fork 0x4222017 ⟨(leaf 31 0xf3050fe79877cf305101f812b3570c0f30903e81e58037d02c91fe12f3570c0204007),(leaf 31 0x1e718531f2008007d038a041f84b775c3079650ff3cb280f812b5d70c4620007)⟩),(fork 0x204007 ⟨(fork 0x604027 ⟨(fork 0x604007 ⟨(leaf 15 0x2079a50df40d240f912891c8f84bd35c3),(fork 0xd35c3 (fork 1 (fork 1 ⟨closed,(leaf 57 0x1034b28dfa079a50df01095bbac6075a77e84adb563016d94d03fe256fab180c8406e032100b81)⟩)))⟩),(leaf 15 0xf30b28df9e61607cf30b03e04b735c3)⟩),(leaf 15 0x38b283f9c696503f38b14407e782001f3cd287042f84b335c3)⟩)⟩),(leaf 15 0x34c2c9153f8c245101f9a61000df34b248093f84ba15c3)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k129 : CertifiedGoal eight := ⟨g129,(fork 0x4020007 ⟨(fork 0x400017 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(fork 0x4620007 ⟨(fork 0x4620017 ⟨(leaf 15 0x132881d2f84bd5dc3),(fork 0xd5dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x40217 ⟨(fork 0x40237 ⟨(fork 0x2240427 ⟨(fork 0x2240407 ⟨(leaf 47 0x84adddc301095b6b86030beca47fc4adf5c3019080dc0642017),(leaf 15 0x84adcdc3)⟩),(leaf 15 0x2f38b247fc4add7c3)⟩),(fork 0x2200827 ⟨(fork 0x602407 ⟨(leaf 31 0x1095b69860303cc21f12b7d30c0602417),(leaf 31 0x10959b9860212b7730c4202037)⟩),(leaf 31 0x1095999860212b7330c8002677)⟩)⟩),(fork 0x642017 ⟨(leaf 31 0x4256dab180bce2ca1bf12b7d58c0642037),(leaf 47 0x212b5f58c042566eb18084addd631090895c4242237)⟩)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 15 0x2281c4fd138d03e04b75dc3)⟩),(fork 0x135dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x640207 ⟨(leaf 47 0x5b6e698b7dcd31000815c5bda698b7f4d3000090dc000241716f9ba62df774c5bdae98b7f5d3019080dc06420170890101c0640217),(leaf 23 0x5bbeb98b6dd73119088dc5bdab98b7f573019080dc0642017)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 15 0x3cc2c0fa008007d03881c10be81c28227c4b5ddc3)⟩),(fork 0x14ddc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,(leaf 1 0x782001f),(fork 0xa40207 ⟨(leaf 53 0xb7ccd316fb9a62ded34c5bfa698000486e000120b8400100e2df5f4c5be6e98b7ddd316f6ba62dfd74c0a420370290805c2a404070a90109c0a40217),(leaf 23 0x5b6eb98b7dd731190895c5bdab98b7f573029080dc0a42017)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x4020017 ⟨(fork 0x185dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x60c0207 ⟨(leaf 41 0x2df734c5bda698b7f4d3100890dc402241716f9ba62df774c5bdae98b7f5d3082080dc20820171820101c60c0217),(leaf 17 0x2db75cc5bdab98b7f573082080dc2082017)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 39 0x1c59407c012b6cd0c0256f9a1880040ae04a85dc3)⟩)⟩),(fork 0x400017 ⟨(fork 0x157dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4a00207 ⟨(fork 0x4a00217 ⟨(fork 0xa00427 ⟨(leaf 47 0x5bb6e98b6cdd316f9ba6621133b98844cae2ddf74c5b6ee98b7ddd33188895cc62223716f6ba62dfd74c8a220372288805c0a00407),(leaf 17 0x2dddf4c5b6be98b7d7d33188895cc622237)⟩),(leaf 47 0x5bb6698b6ccd316f99a6621133b98844cae2ddf34c5b6e698b7dcd32108815c842203716f69a62dfd34c40224371008905c2000807)⟩),(leaf 29 0xb77d7316dbae62df75ccc622257318888dc5bdab98b7f573228880dc8a22017)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0x17dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8022017 ⟨(leaf 25 0x95b6b86012b7d70c8022037),(leaf 41 0x173ce9be084ad7dc361340f3a0fb0ba0783f02566ee1985cf03e04adddc33008895cc022237)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k127 : CertifiedGoal eight := ⟨g127,block_compact (ts:=decode 1 0x4022017) (out:=[g128,g129]) (by decide +kernel) ⟨k128.valid,k129.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k130 : CertifiedGoal eight := ⟨g130,(fork 0x24027 ⟨(fork 0x400017 ⟨(fork 0x24007 ⟨(fork 0x224027 ⟨(fork 0x224007 ⟨(fork 0x624027 ⟨(fork 0x624007 ⟨(leaf 15 0x89c481f44e240f92182001f84bd4dc3),(fork 0xd4dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x40217 ⟨(fork 0x40237 ⟨(fork 0x2240427 ⟨(fork 0x2240407 ⟨(leaf 31 0x10959bb860212b7770c4242257),(leaf 31 0x109599b86027575a6f92b7370c8002677)⟩),(leaf 31 0x10959af860212b75f0c4242257)⟩),(leaf 31 0x1095ad9860212b5f30c2200827)⟩),(leaf 15 0x2db28a02fc4ad7d63)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 15 0x1034c1cdfa069807d034c03e441000f84b74dc3)⟩),(leaf 55 0xf38c2879fe79c60e0fc5bebc98b77d7316ef9a62db374c5be6e990404cee2db774c5beee988c844ae112020380c8042e03201038080086e81e58c017f40e307053f84b34dc3)⟩),(leaf 15 0xe2ca03e782001f3cd2c7053f84b5cdc3)⟩),(leaf 55 0x34c2891d6f9a51207c99e614385f5bebc98b77d7316d99a62db734c200080716fafa62df374c5beee98548080e15202138148042e05201038080086e702001f38c28704af84b4cdc3)⟩),(fork 0x24007 ⟨(leaf 43 0xd3091c8f9a612383f16faf262ddf5cc5b6e698b7cdd316fbba6104120b8018c4ae006311b8004882e38c246093f9c60407c4b84dc3),(leaf 52 0x34c2891d6f9a61448e17c50f240f8256ed81804acdb430095bb686400113b8000082e04a84dc3)⟩)⟩),(fork 0x400017 ⟨(fork 0x156dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x400437 ⟨(fork 0xa04227 ⟨(fork 0xa04207 ⟨(leaf 53 0xb777d316dafa62df5f4c46242171189081c5bb6e98b6cdd316f9ba6421032b90840c6e2ddf74c5b6ee98b7ddd31189085c46242070a81109c2a04447),(leaf 11 0x16ed9a62ddf34c2000807)⟩),(leaf 5 0xb77d73)⟩),(leaf 17 0x4ce2c707eb777932871a403f5b6bc98b7d793108900dc4224017)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0x16dc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x417 ⟨(leaf 41 0x84ad7dc32a81a583f02566ee19534803e04adddc31009085c4024207),(leaf 41 0x2871207c212b5b60c54e240fb078e07c25666c18a9c481f04adcd83200818dc8020617)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k126 : CertifiedGoal eight := ⟨g126,block_compact (ts:=decode 1 0x4002037) (out:=[g127,g130]) (by decide +kernel) ⟨k127.valid,k130.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k131 : CertifiedGoal eight := ⟨g131,(fork 0x4020007 ⟨(fork 0x400017 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(fork 0x4620007 ⟨(fork 0x4620017 ⟨(leaf 15 0x1034803e884001f448180f84bd57c3),(fork 0xd57c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 53 0x5903cd13eb77d6316ed9862ddf30c220082716daf862df5f0c024023716d9b862df370c400065716dbb862df770c02402370890101c2240427001008dc0040217),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 15 0x79c60cc7cf30b03e802001f40b180f84b757c3)⟩),(leaf 55 0x71a58c0fca206960fd6faf2654e34b13eb77d7316ef9a62db374c5be6e988400cae2db774c5beee980c8046e112020380c8042e03201038080086e782001f04b357c3)⟩),(leaf 15 0xd28903e702001f04b5d7c3)⟩),(leaf 55 0x1849007c91c5920fd6faf264cc2c913eb77d7316d99a62db734c200080716fafa62df374c5beee98548080e15202138148042e05201038080086e682001f04b4d7c3)⟩),(fork 0x4020017 ⟨(leaf 43 0x16faf264cc2c83feb77d7316db9a62df374c5beee98c10080e306010b8c18040e201021b9a10007cd2c6081f84b857c3),(leaf 31 0x309200f9859240c17c5bed818b6db4316fb686200012b8000082e04a857c3)⟩)⟩),(fork 0x400017 ⟨(fork 0x1577c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x400437 ⟨(fork 0x4a00207 ⟨(fork 0x4a00217 ⟨(leaf 53 0xb777d316dafa62df5f4c86202372188085c5bb6e98b6cdd316f9ba6421032b90840c6e2ddf74c5b6ee98b7ddd3218808dc86202170280101c0a00427),(leaf 11 0x16ed9a62ddf34c2000807)⟩),(leaf 5 0x122ca0feb77d73)⟩),(leaf 17 0x48d280faddde4c5b6bc98b7d7932088015c8220037)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 49 0x590381f2ca20607e2ddb60c5b66c18b7cd83200818dc802061716efb862db770c5beee19004046e401010b8000082e04a177c3)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k125 : CertifiedGoal eight := ⟨g125,block_compact (ts:=decode 1 0x4002017) (out:=[g126,g131]) (by decide +kernel) ⟨k126.valid,k131.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k119 : CertifiedGoal eight := ⟨g119,block_compact (ts:=decode 1 0x4002237) (out:=[g120,g125]) (by decide +kernel) ⟨k120.valid,k125.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k133 : CertifiedGoal eight := ⟨g133,(fork 0x2417 ⟨(fork 0x22407 ⟨(fork 0x400017 ⟨(fork 0x22417 ⟨(fork 0x222407 ⟨(fork 0x222417 ⟨(leaf 31 0x7985a1f3cc2c0f812b7530c081e606017f40b20307e12ed530c0622407),(leaf 51 0x2008007c12db530c2069df2a81e696257f5bfab1812b3530c1034b241fa28141805fd12c90c5f84bcd4c30081001c0204027)⟩),(leaf 47 0x71648ff38b240f9e08007cf349041f84b374c307985920fcf30b03e802001f40b24307e12ddd30c1e5123fcf28903e40e3090f8f84ad74c30188109c0220407)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(fork 0x604007 ⟨(leaf 15 0x40d200f912060c1f84bd34c3),(leaf 52 0x81a592305f00959bac61b4902c70d7f84adb5630da058e185f095beac6032101b80c8402e44f3060cbf84ad34c3)⟩),(leaf 15 0x798581f3cc2c0f902c60c1f84b734c3)⟩),(leaf 19 0x71648c0fc5b7ab99e714386049f3ca2460d4f84b334c3)⟩),(leaf 15 0x702001f38c246042f9c61220257c4b5b4c3)⟩)⟩),(leaf 35 0x5b7ab99a60e1805fcd2460c5f84ba14c334c2c9223f984901fc309200f8d2c80c24fe12f8530c0022417)⟩),(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(fork 0x220407 ⟨(fork 0x620427 ⟨(fork 0x620407 ⟨(leaf 15 0x1138903e91238c185f4891c60def84bd5cc3),(fork 0xd5cc3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 54 0x171a45017e256beb1871434307e12b3758c02420170e266860fc256dab1870d0c0f84adf563019080dc0642017),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 15 0x2069807d034c03e89838c185f44c1c60def84b75cc3)⟩),(leaf 31 0x1e61438c17c5b9eb98b6b57316deae6032101b80c8402e81638c185f40b1c60def84b35cc3)⟩),(leaf 15 0xe2ca03e782001f3cd1c6042f84b5dcc3)⟩),(leaf 37 0x34a240f8b77d7316dbae6032100b8b7b57316feae6052101b8148402e702001f38c28404af9c61420257c4b4dcc3)⟩),(fork 0x20407 ⟨(leaf 31 0x69448e305f16e7ae62dad5cc5b7ab9801044ae004111b9c38c183f04b85cc3),(leaf 39 0x34a24607e012b2cd0c025679a18000486e04a85cc3)⟩)⟩),(fork 0x400017 ⟨(leaf 37 0x2ddf5cc5b6eb980c4504e2ded5cc5bfab98144500e05114139a08007cd2c4044f9a59020257c4b57cc3),(leaf 55 0x612301f01095a7b865d63cd13e5ce0c0f84acb5c300959eb8600114038004504e04a17cc3)⟩)⟩)⟩),(fork 0x24027 ⟨(fork 0x400017 ⟨(fork 0x24007 ⟨(fork 0x224027 ⟨(fork 0x224007 ⟨(fork 0x624027 ⟨(leaf 45 0x2079a3085fc0595d03c5f895afac604ad4cc3040d200f911430800be12f5330c0624007),(leaf 15 0x1e61607cf30b03e401000f84b74cc3)⟩),(leaf 19 0x1c69630817c5b9eb99e714286049f04b34cc3)⟩),(leaf 15 0xd28903e702001f04b5ccc3)⟩),(leaf 19 0x612401f16efae6682001f04b4ccc3)⟩),(leaf 51 0x30b2481845fe05b9b8642569da1812a1330c05b9eb99a60a1805fc12e1330c0024007)⟩),(leaf 49 0x1651030817c1614303e42569ee181285b30c05bbeb99808007cc2861012be12d5b30c0400017)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k134 : CertifiedGoal eight := ⟨g134,(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(fork 0x220407 ⟨(leaf 51 0x1c594283f38b280f9e08007cf2850c1f84b756c3079850a0fca1e718215f5bbeb19038b143e3e12b55b0c0f30703e8061000fd01c50c1f84bd56c30188101c0620427),(leaf 19 0x694281f2469850857d6e7ae6702001f04b356c3)⟩),(leaf 15 0xc24803e682001f04b5d6c3)⟩),(leaf 19 0x1640e07c816510215f5bbeb99808007cc28814406bf84b4d6c3)⟩),(leaf 39 0x1640e283f16e768604a856c302059438907d6e7ae66061000fcc2850c20be12e15b0c0020407)⟩),(leaf 39 0x50e281f16e7b8604a176c301e512209f5bbeb99608007cb2451012be12d5db0c0400017)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k132 : CertifiedGoal eight := ⟨g132,block_compact (ts:=decode 1 0x2407) (out:=[g133,g134]) (by decide +kernel) ⟨k133.valid,k134.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k118 : CertifiedGoal eight := ⟨g118,block_compact (ts:=decode 1 0x4000237) (out:=[g119,g132]) (by decide +kernel) ⟨k119.valid,k132.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k138 : CertifiedGoal eight := ⟨g138,(fork 0x400017 ⟨(fork 0x4022037 ⟨(fork 0x4222017 ⟨(fork 0x4222037 ⟨(leaf 31 0x716521f38b280f812b7558c079c58037c12ed558c4622017),(fork 0x204027 ⟨(leaf 53 0xf30ef953ce30a2beb7d76316f9ac62ded58c5bfab1884844ae212011b8848042e04acd56303cc28807e81e48037d02881fe12f3558c0204007),(leaf 15 0x782001f04b6d563)⟩)⟩),(leaf 47 0x1a614403f1c08007ce30a2014fe12cdd58c1c696431f1e08007cf28803e12ddd58c1c4903fce24803e04ad75631188001c4220017)⟩),(fork 0x204027 ⟨(fork 0x204007 ⟨(fork 0x604027 ⟨(fork 0x604007 ⟨(leaf 15 0xf30703e04bd3563),(fork 0xd3563 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4240217 ⟨(fork 0x4240237 ⟨(fork 0x4642237 ⟨(leaf 31 0x1095b6ac60212b7d58c4642257),(leaf 31 0x10959bac60212b7758c0242037)⟩),(leaf 31 0x109599ac60212b7358c2002417)⟩),(leaf 31 0x10959aec60212b75d8c0242037)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 15 0x1c59407ce2ca03e04b73563)⟩),(leaf 43 0x1a614403f16faee62df35cc5beeb98b7b57316feae6232112b88c8446e212011b8848042e71a48c017f04b33563)⟩),(leaf 15 0x1a08007cd2c92014fe69640227c4b5b563)⟩)⟩),(leaf 53 0x2c81c0f84502c707eb7d77316f9ae62ded5cc5bfab98808c4ee202112b8808446e61630037c12e8558c0616013f30a1c23fe614101f12f8558c4022037)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k139 : CertifiedGoal eight := ⟨g139,(fork 0x4020007 ⟨(fork 0x400017 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(fork 0x4620007 ⟨(fork 0x4620017 ⟨(leaf 15 0x11206152f84bd5d63),(fork 0xd5d63 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4240217 ⟨(fork 0x4240237 ⟨(fork 0x4642237 ⟨(leaf 31 0x1095b6ac60212b7d58c4642257),(leaf 47 0x212b5f58c042566eb18084addd63009080dc0242017)⟩),(leaf 47 0x212b5b58c0425666b18084adcd630800905c2002407)⟩),(leaf 47 0x212b5dd8c042566bb18084add763009080dc0242017)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 15 0x1e7184fcf30b03e04b75d63)⟩),(fork 0x135d63 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4240217 ⟨(leaf 47 0x5bb6b98b6cd7316f9ae6110120b8440480e2ddf5cc5b6eb98b7dd73019080dc064201716f6ae62dfd5cc4642257119088dc4240237),(leaf 17 0x2ddddcc5b6bb98b7d773019080dc0642017)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 15 0xd28903e702001f38c185042f9c6021fc4b5dd63)⟩),(fork 0x14dd63 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4a40217 ⟨(leaf 47 0x5bb6b98b6cd7316f9ae6120120b8480480e554307faddf5cc5b6eb98b7dd73019080dc064201716f6ae62dfd5cc4a42257129088dc4a40237),(leaf 17 0x2ddddcc5b6bb98b7d773019080dc0642017)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x4020017 ⟨(fork 0x185d63 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x80217 ⟨(leaf 47 0x16edae62db35cc5be6b98400482e10012039550d301faddf5cc5b6eb98b7dd73082080dc208201716f6ae62dfd5cc0082257002088dc0080237),(leaf 17 0x2ddddcc5b6bb98b7d773082080dc2082017)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0x85d63 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4040217 ⟨(fork 0x4040237 ⟨(fork 0x4042257 ⟨(leaf 31 0x1b6501c5f9095b6b860db2381f212b7d70c4042277),(leaf 33 0x16e6e190959bb860da2381f212b7770c0042057)⟩),(leaf 33 0x599b86425666e183481c383f212b7370c2002437)⟩),(leaf 30 0x1654f3890be12b35f0cb1e71a0fc2d7dc3212b75f0c0042057)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x400017 ⟨(fork 0x157d63 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8a00217 ⟨(leaf 47 0x5bb6b98b6cd7316f9ae6021120b8084480e50e2c9faddf5cc5b6eb98b7dd73218880dc862201716f6ae650e2c9fadfd5ccca22257328888dc8a00237),(leaf 17 0x2ddddcc5b6bb98b7d773218880dc8622017)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0x17d63 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8000237 ⟨(fork 0x8000257 ⟨(fork 0xc022237 ⟨(leaf 31 0x17490304faeb207185fc6983c7f9095b6b8654e300f995950fe212b7d70cc022257),(leaf 47 0xba479827c084ad7dc360f38c07e042566ee18084adddc3200880dc8022017)⟩),(leaf 47 0x2c89e719efc615503f884ad6dc35d240e33df868f340f909599b86aa47186fd738803e3481a07c84adcdc30008901c0022427)⟩),(leaf 57 0x55038d32cf8ba8987f2d77c3212b5df0d644f34cb3e0b35f0c84acd7c32c69807cc2aa07f2d6dc32d7dc32008815c84add7c3200880dc8022017)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k137 : CertifiedGoal eight := ⟨g137,block_compact (ts:=decode 1 0x4022017) (out:=[g138,g139]) (by decide +kernel) ⟨k138.valid,k139.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k140 : CertifiedGoal eight := ⟨g140,(fork 0x24027 ⟨(fork 0x400017 ⟨(fork 0x24007 ⟨(fork 0x224027 ⟨(fork 0x224007 ⟨(fork 0x624027 ⟨(fork 0x624007 ⟨(leaf 15 0x3cc1c0f90102001f84bd4d63),(fork 0xd4d63 (fork 1 (fork 1 ⟨closed,(leaf 57 0x79c60a37c04256bbb18084ad6d630169848f3fe256beb18848046e212010b81)⟩)))⟩),(leaf 15 0x1c59407ce2ca03e3c1000f84b74d63)⟩),(leaf 31 0x69850a0fc5bbbb98b76d7316efae6212011b8848042e71a488017f38c285053f84b34d63)⟩),(leaf 15 0xc24803e682001f34b245053f84b5cd63)⟩),(leaf 31 0x1640e07c5bbbb98b76d7316efae6252011b8948042e602001f30a20504af98510283efc4b4cd63)⟩),(fork 0x24007 ⟨(leaf 31 0x1650e291f08a058e0fd6eeee62ddb5cc5bbeb9881044ae204111b9858800df30a1c4093f84b84d63),(fork 0x84d63 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 52 0x55448d302f944cd2050be12b5df0cb2a99c605f0b5b70c84ad6dc302ccdc32dcdc3084089dc84ad7dc3101008dc4040217),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x400017 ⟨(leaf 31 0x16eeee62ddb5cc5bbeb98940842e25021039608007cb245044f9648c283efc4b56d63),(fork 0x16d63 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 49 0x289a261617caa4887f2d77c3212b5df0caa891a585f2c9a41fd730403e4256b6e1a891648d3fc084ad7dc3100108dc4004217),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k136 : CertifiedGoal eight := ⟨g136,block_compact (ts:=decode 1 0x4002037) (out:=[g137,g140]) (by decide +kernel) ⟨k137.valid,k140.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k141 : CertifiedGoal eight := ⟨g141,(fork 0x4020007 ⟨(fork 0x400017 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(fork 0x4620007 ⟨(leaf 47 0x1c696231f2871a589f5bbbb18b76d632a89c58df5bbeb18848046e212010b8f34a118f84ad5763038b180f9e10007cf18403e12f55d8c4620017),(leaf 15 0x698508c7cd28903e702001f389100f84b75763)⟩),(leaf 31 0x18592203f24616489f5bbbb98b76d7316efae6212011b8848042e682001f34b244053f84b35763)⟩),(leaf 15 0xb20703e602001f30a204053f84b5d763)⟩),(leaf 31 0x50e301f20512389f5bbbb98b76d7316efae6252011b8948042e582001f2c91c404af9648e20367c4b4d763)⟩),(fork 0x4020017 ⟨(leaf 31 0x81448c7fd6eeee62ddb5cc5bbeb98010046e004010b9610007cb244081f9648807c4b85763),(leaf 31 0x50e301f1448e30817c812381f5bbbe18b76dc32248e07d6efb86202011b8808042e04a85763)⟩)⟩),(fork 0x400017 ⟨(leaf 31 0x16eeee62ddb5cc5bbeb99140046e450010b9408007ca204044f9440a20367c4b57763),(leaf 31 0x48c281f24818507e4903080fc5bbbe18b76dc316efb86400012b9000046e04a17763)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k135 : CertifiedGoal eight := ⟨g135,block_compact (ts:=decode 1 0x4002017) (out:=[g136,g141]) (by decide +kernel) ⟨k136.valid,k141.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k117 : CertifiedGoal eight := ⟨g117,block_compact (ts:=decode 1 0x4000217) (out:=[g118,g135]) (by decide +kernel) ⟨k118.valid,k135.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k145 : CertifiedGoal eight := ⟨g145,(fork 0x40017 ⟨(fork 0x4002257 ⟨(fork 0x4022237 ⟨(fork 0x400017 ⟨(fork 0x4022257 ⟨(leaf 47 0x3ccabe79877c8143020fc12ccd50c3cb2bbf903cc281fa061407c12b4d50c02004070e26af9e71607cf38b18ff812b3550c4222257),(leaf 47 0xe2cef8f38d2872be782001f04b4cd4302059007c12cd350c3c9abe79277d030803e04ad4d430180101c0200407)⟩),(fork 0x4022257 ⟨(leaf 31 0x1e716511f3ce287f9c594483f012b6150c1e714489f012ec150c4062237),(leaf 47 0x716481f012da150c3cc243fa0792009f012b2150c3cc2891e7f804bc85430008101c0020427)⟩)⟩),(leaf 47 0xc247055f8c24704df9a08007c12c85d0ce34a252f8d289055f9c692403f38d24707e04b6174338d2881d9f8d207055f9c698511e7c04ac17431018805c4022037)⟩),(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(leaf 47 0x38b3be38b28607e782001f04b4d34303cc2c607e816281f04b353430f26af8f24603e04ad53430188101c0220407),(leaf 15 0x34a3be1c08007ce30a041f84b53343)⟩),(fork 0x20407 ⟨(leaf 47 0xe2ca241f812d84d0c3cc28937e40f24013e04ac13430f309188f804bc13430018101c0060427),(leaf 15 0xd2890fe38d24013e702001f04b21343)⟩)⟩),(leaf 15 0x59440e0dbf2c8051f8b2010fe602001f04b05b43)⟩)⟩),(fork 0x400017 ⟨(fork 0x4002257 ⟨(fork 0x4202237 ⟨(fork 0x4202257 ⟨(leaf 31 0x79c59447cf38b288f9e7143fce2ca181f812a5c50c0f38a184f812e9450c4602237),(leaf 47 0xe2c60fe79c5920fce2c603e04a5b1430f30647e40f2c902ff812a4c50c40f30a216fa079c6137fc04b931430080101c0200427)⟩),(leaf 47 0x34a20637e34a20607e04a4d9431c59432bf38b286a7e38b28607e04a5d9431c49032bf3ce2c9219f9e71649017cf38b2480be04a959431180805c4202037)⟩),(fork 0x200427 ⟨(fork 0x200407 ⟨(leaf 47 0xe2ca1a9f8e2ca181f81297250c3cc28657e40f18013e04a949430f30719bf804b949430180101c0600427),(leaf 15 0x1a61440d6fcd2860fe38d18013e702001f04a4c943)⟩),(leaf 15 0x1859240d6fcc2460fe69858c27cc24603e682001f34b040f84a56943)⟩)⟩),(leaf 42 0x9402f26012e8050c2c81c607e012f8050c4002257)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k146 : CertifiedGoal eight := ⟨g146,(fork 0x4002017 ⟨(fork 0x40017 ⟨(fork 0x4002037 ⟨(fork 0x4022017 ⟨(fork 0x400017 ⟨(fork 0x4022037 ⟨(leaf 47 0xf30b0fe7985a1f3cc2c707e81638a202bfc12d3570c40d303fa069887d034c1c1f812cd570c40a1c597e81477c04ad55c3118880dc4222037),(leaf 15 0xe2ca1fe7165107fc782001f3cd2c8042f84b535c3)⟩),(fork 0x4022037 ⟨(leaf 47 0x1e616553f3cc280f9e61651bf3cc2ca07e04b615c31034b285fbe81a5946fc04ac15c31140d1c50be81a50e47c04bc15c3101880dc4062017),(leaf 15 0xe2ca204f9c59441ff3ce28013e04b215c3)⟩)⟩),(leaf 15 0xc248065f984900abf30920137e682001f04b05dc3)⟩),(leaf 31 0x30920723e61238ff34c24013e682001f04b04dc30c2480fe61238ff1a08007c12d5370c0400017)⟩),(fork 0x400017 ⟨(fork 0x4002037 ⟨(fork 0x4202017 ⟨(fork 0x4202037 ⟨(leaf 47 0x79858eafcf30b1c1f9e61639bf3cc2c707e04a5c5c31034b1c4fa069639bf012a5170d140d212f9020703e81a40e2fc04b945c3118080dc4602017),(leaf 15 0xe2c91c4f9c59239bf3ce1c013e04a4c5c3)⟩),(leaf 15 0x34a24713e69448e2fc702001f04a565c3)⟩),(fork 0x525c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,closed,(fork 0x604207 ⟨(fork 0x604217 ⟨(leaf 47 0x195950fe212a15f0cc2eb1e685f34bac1fc425426e1985d63cd0be697583fb440e07c84a85dc30a81109c2a04447),(leaf 31 0xba481a0fccaca87f6991c3f90942d9860c90381f21285f30c2200827)⟩),(leaf 15 0x2e40e07c84a17d63)⟩),closed,closed,closed⟩)⟩)))⟩),(fork 0x4002037 ⟨(leaf 29 0x309207142f891240e0fc212a175cc04b805c3),(leaf 37 0x553400f894926062440e07c12b24d0c04a805c3)⟩)⟩)⟩),(fork 0x40017 ⟨(fork 0x400017 ⟨(leaf 15 0x59038c2fcb20703e602001f30a1c6042f84b557c3),(fork 0x1057c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x40437 ⟨(fork 0x40a0207 ⟨(fork 0x40a0217 ⟨(leaf 43 0x16f9ba60db4c9e27c84adcdd3200888dc5beee98084adddd32028805c0060407),(leaf 21 0x16db9a60212b3734c4022407)⟩),(leaf 21 0x9965107fd6efae65d650f302f8212b5f5cc80a2017)⟩),(leaf 21 0x16faf262899c69857c212b75e4c8062437)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x400017 ⟨(fork 0x517c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4600217 ⟨(fork 0x4600237 ⟨(fork 0xa00427 ⟨(fork 0xa00407 ⟨(leaf 43 0x5b6ee18084acddc31100901c5beee18084adddc32180805c4a00237),(leaf 43 0x5b66e18084accdc31100901c5be6e18084adcdc3210088dc4000657)⟩),(leaf 43 0x5b6be18697583f884acd7c31100901c5bebe18084add7c32180805c4a00237)⟩),(leaf 43 0x16ed98661540d33ef8d32387f212b5b30c840223716ef9860d32c1a27c84ad7cc31000901c2200827)⟩),(leaf 21 0x16efac60212b5f58c8602017)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0x17c3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 40 0x5bd981899c6980fd64ddf84adb303200080dc5bd9a1899c601f084adb343200080dc0000417),(leaf 31 0x1220703e1094b66860b2a681f212a4cd0c8002257),closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k144 : CertifiedGoal eight := ⟨g144,block_compact (ts:=decode 1 0x4002237) (out:=[g145,g146]) (by decide +kernel) ⟨k145.valid,k146.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k147 : CertifiedGoal eight := ⟨g147,(fork 0x2407 ⟨(fork 0x40017 ⟨(fork 0x2417 ⟨(fork 0x22407 ⟨(fork 0x400017 ⟨(fork 0x22417 ⟨(leaf 47 0x716521f38b28607e782001f04b4d4c307985a1f3cc2c607e816181f04b354c3079277cf24603e04ad54c30188905c0222417),(leaf 15 0x69448e7fc702001f38c287042f84b534c3)⟩),(fork 0x22417 ⟨(leaf 47 0x1c5944d3f1c59449bf38b28907e04b614c3103ce25af9e61449bf40f24013e04ac14c340f38c263f879848c47c04bc14c30018905c0062407),(leaf 15 0x1a51239ff38d24013e702001f04b214c3)⟩)⟩),(leaf 15 0xc2c81c37be1640e0abf2c81c137e602001f04b05cc3)⟩),(leaf 31 0x1640c3fcc2c8004f9808007c12c1330c1640c3fc602001f30a18107e12d5330c0400017)⟩),(fork 0x400017 ⟨(fork 0x2417 ⟨(fork 0x202407 ⟨(fork 0x202417 ⟨(leaf 47 0x71650cafc71650c6fce2ca181f81297130c1e61431bf40f18013e04a944c3079838c2fc04b944c30180905c0602407),(leaf 15 0xe34c19af9a51031bf38d18013e702001f04a4c4c3)⟩),(leaf 15 0x61240cafcc24818df9849030bf1a08007cd2c8041f84a564c3)⟩),(leaf 29 0xa8e301f291c581f1285f58c301000f84a524c3)⟩),(leaf 49 0x40a20407eb29343012a0130c02a40e303f2a245942fc4a13d73012e0130c0002417)⟩)⟩),(fork 0x40017 ⟨(leaf 51 0xa1c6145f902891c483eb73d730547180f9095a7ae600514139608007c12c15b0c1438c28bf287180f9608007cb2461410be12d55b0c0400017),(fork 0x400017 ⟨(leaf 35 0xa1c6141f9028918483eb77d630547180f9095afac603014139608007cb245041f84a516c3),(leaf 43 0x101c603e09496686409100fadacd0c4cc2c0f825659a18000500e04a016c3)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k143 : CertifiedGoal eight := ⟨g143,block_compact (ts:=decode 1 0x4000237) (out:=[g144,g147]) (by decide +kernel) ⟨k144.valid,k147.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k148 : CertifiedGoal eight := ⟨g148,(fork 0x4002017 ⟨(fork 0x40017 ⟨(fork 0x4002037 ⟨(fork 0x4022017 ⟨(fork 0x400017 ⟨(fork 0x4022037 ⟨(leaf 47 0x6944a1f34a24507e702001f04b4d5630716521f38b28507e04b35563071077c04ad5563118880dc4222037),(leaf 15 0x61240c7fc682001f34b246042f84b53563)⟩),(fork 0x4022037 ⟨(leaf 47 0x1a512403f34a24837e71a51247cd289201f812d8558c71649027ce34b201f9c59241bf3ce2808be04ac15631c40a07c79c58a47c04bc1563101880dc4062017),(leaf 15 0x18490309f1849031ff34c20013e682001f04b21563)⟩)⟩),(leaf 15 0x1438c0abf28718137e582001f04b05d63)⟩),(leaf 31 0x1438c291f1438a3fcb287004f9608007c12c1358c1438a3fc582001f2c914107e12d5358c0400017)⟩),(fork 0x400017 ⟨(fork 0x4002037 ⟨(fork 0x4202017 ⟨(fork 0x4202037 ⟨(leaf 47 0x69448a27cd289169f9a51229bf34a24507e04a5c5631c592289f38d2c914cf9c59229bf3ce2808be04a945633ce2c64be70c281f38b1856fe71630a2fc04b94563118080dc4602017),(leaf 15 0x1848e2cbf30b24714cf9848e29bf34c14013e682001f04a4c563)⟩),(leaf 15 0x59038b2fcb2881c533e59038a2fc602001f04a56563)⟩),(fork 0x52563 (fork 1 (fork 1 ⟨closed,(leaf 57 0x50e30adfca24718553e4cc2c907e2a30a07c84a1776328696483f1618503e4250b6b182c30a07c84a17d631281085c4a042070b04003e1)⟩)))⟩),(fork 0x4002037 ⟨(fork 0x180563 (fork 1 (fork 1 ⟨closed,(leaf 57 0x99c6160fca8e30a0fc84a17773144d22c1f9730703e4250b6b98593483f884a17d730002081c00082270b28027e1)⟩))),(leaf 31 0x1448e30a1aff2891c6142f9024703eb257c32248e07d649b864491c0fac9770c40042171001081c04a80563)⟩)⟩)⟩),(fork 0x40017 ⟨(fork 0x400017 ⟨(leaf 15 0x48c2882fc918503e502001f288144042f84b55763),(fork 0x105763 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8060217 ⟨(leaf 43 0x5bb6b99550c2b0f8bac58a47c84ad6d730008901c5bbeb99551348a2be084ad7d732028805c8060237),(leaf 21 0x81240c7fd6eeee65132cac3e2a996311f212b5ddcc80a2017)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x400017 ⟨(fork 0x51763 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8a00217 ⟨(leaf 43 0x5bb6b182eb16311f212b5b58c04024072261228df5bbeb18084ad7d632180805c8a00237),(leaf 21 0x2049029ff5bbbb182a614311f212b5dd8c8602017)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0x1763 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 56 0x16daf862679859467d348b03ea24701f12b35f0c800203716d9b862881a61467d434a03e12b3370c800203716dbb862469407d434a03e12b3770c8002037200008dc8000217),(leaf 38 0x24716503f4912c0fa689cffc4a4d7c326922503f4cf30a07e98c281f09499b864d244a07e88c281f4c6140f84a4ddc3200008dc8000217),closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k142 : CertifiedGoal eight := ⟨g142,block_compact (ts:=decode 1 0x4000217) (out:=[g143,g148]) (by decide +kernel) ⟨k143.valid,k148.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k149 : CertifiedGoal eight := ⟨g149,(fork 0x4000217 ⟨(fork 0x4000237 ⟨(fork 0x4002237 ⟨(fork 0x40017 ⟨(fork 0x4002257 ⟨(leaf 47 0x301000f84b485430d309208f9a6100b5f012cc150c1a61207c04ad05431018895c4022257),(leaf 15 0xa18147e2ca2416be582001f04b41343)⟩),(fork 0x400017 ⟨(fork 0x4002257 ⟨(leaf 47 0x682001f04b131430e34a248f8e349184f812c9450c0e34a03e04ac51431180895c4202257),(leaf 15 0x2c7191f98594335f30b28613e602001f04b14943)⟩),(fork 0x4002257 ⟨(leaf 47 0xc2481c60be012d8050c004ac014338d287f9a50e303f004bc0143100189dc4006257),(leaf 15 0x58e301f30b1c600af804b20143)⟩)⟩)⟩),(leaf 15 0x241000f84b005c3)⟩),(leaf 47 0x51230a015f0a04003e12c0130c0502001f04b144c30100005c102828fc920705af9208007c12d0530c0040017)⟩),(leaf 47 0x10288183f205100f9240a20057c241000f84b00563102881b9f0482001f04b145630100005c1c4051f8e2028fc81c605af9008007c12d0558c0040017)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k150 : CertifiedGoal eight := ⟨g150,(leaf 15 0x4b40143)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k68 : CertifiedGoal eight := ⟨g68,block_compact (ts:=decode 1 0x1) (out:=[g69,g70,g71,g72,g73,g74,g117,g142,g149,g150]) (by decide +kernel) ⟨k69.valid,k70.valid,k71.valid,k72.valid,k73.valid,k74.valid,k117.valid,k142.valid,k149.valid,k150.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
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
private def g2 : Goal := ⟨[cf0,cf1],.piece .first nine.row⟩
private def g3 : Goal := ⟨[cf0,cf1,cf2],.piece .first nine.row⟩
private def g4 : Goal := ⟨[cf0,cf1,cf2,cf3],.piece .first nine.row⟩
private def g5 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4],.piece .first nine.row⟩
private def g6 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf5],.piece .first nine.row⟩
private def g7 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf5,cf6],.piece .first nine.row⟩
private def g8 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf5,cf7],.piece .first nine.row⟩
private def g9 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf8],.piece .first nine.row⟩
private def g10 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf8,cf9],.piece .first nine.row⟩
private def g11 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf8,cf10],.piece .first nine.row⟩
private def g12 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf8,cf10,cf6],.piece .first nine.row⟩
private def g13 : Goal := ⟨[cf0,cf1,cf2,cf3,cf4,cf8,cf10,cf7],.piece .first nine.row⟩
private def g14 : Goal := ⟨[cf0,cf1,cf2,cf3,cf11],.piece .first nine.row⟩
private def g15 : Goal := ⟨[cf0,cf1,cf2,cf3,cf11,cf12],.piece .first nine.row⟩
private def g16 : Goal := ⟨[cf0,cf1,cf2,cf3,cf11,cf13],.piece .first nine.row⟩
private def g17 : Goal := ⟨[cf0,cf1,cf2,cf14],.piece .first nine.row⟩
private def g18 : Goal := ⟨[cf0,cf1,cf2,cf14,cf6],.piece .first nine.row⟩
private def g19 : Goal := ⟨[cf0,cf1,cf2,cf14,cf6,cf4],.piece .first nine.row⟩
private def g20 : Goal := ⟨[cf0,cf1,cf2,cf14,cf6,cf11],.piece .first nine.row⟩
private def g21 : Goal := ⟨[cf0,cf1,cf2,cf14,cf7],.piece .first nine.row⟩
private def g22 : Goal := ⟨[cf0,cf1,cf15],.piece .first nine.row⟩
private def g23 : Goal := ⟨[cf0,cf1,cf15,cf3],.piece .first nine.row⟩
private def g24 : Goal := ⟨[cf0,cf1,cf15,cf3,cf9],.piece .first nine.row⟩
private def g25 : Goal := ⟨[cf0,cf1,cf15,cf3,cf9,cf6],.piece .first nine.row⟩
private def g26 : Goal := ⟨[cf0,cf1,cf15,cf3,cf9,cf7],.piece .first nine.row⟩
private def g27 : Goal := ⟨[cf0,cf1,cf15,cf3,cf10],.piece .first nine.row⟩
private def g28 : Goal := ⟨[cf0,cf1,cf15,cf3,cf10,cf6],.piece .first nine.row⟩
private def g29 : Goal := ⟨[cf0,cf1,cf15,cf3,cf10,cf7],.piece .first nine.row⟩
private def g30 : Goal := ⟨[cf0,cf1,cf15,cf14],.piece .first nine.row⟩
private def g31 : Goal := ⟨[cf0,cf16],.piece .first nine.row⟩
private def g32 : Goal := ⟨[cf17],.wide true nine.row⟩
private def g33 : Goal := ⟨[cf17,cf18,cf19],.piece .first nine.row⟩
private def g34 : Goal := ⟨[cf17,cf20,cf21],.piece .first nine.row⟩
private def g35 : Goal := ⟨[cf17,cf22,cf23],.piece .first nine.row⟩
private def g36 : Goal := ⟨[cf17,cf24,cf25],.piece .first nine.row⟩
private def g37 : Goal := ⟨[cf17,cf26,cf27],.piece .first nine.row⟩
private def g38 : Goal := ⟨[cf17,cf28,cf29],.piece .first nine.row⟩
private def g39 : Goal := ⟨[cf17,cf28,cf29,cf2],.piece .first nine.row⟩
private def g40 : Goal := ⟨[cf17,cf28,cf29,cf2,cf3],.piece .first nine.row⟩
private def g41 : Goal := ⟨[cf17,cf28,cf29,cf2,cf3,cf4],.piece .first nine.row⟩
private def g42 : Goal := ⟨[cf17,cf28,cf29,cf2,cf3,cf4,cf5],.piece .first nine.row⟩
private def g43 : Goal := ⟨[cf17,cf28,cf29,cf2,cf3,cf4,cf8],.piece .first nine.row⟩
private def g44 : Goal := ⟨[cf17,cf28,cf29,cf2,cf3,cf4,cf8,cf9],.piece .first nine.row⟩
private def g45 : Goal := ⟨[cf17,cf28,cf29,cf2,cf3,cf4,cf8,cf10],.piece .first nine.row⟩
private def g46 : Goal := ⟨[cf17,cf28,cf29,cf2,cf3,cf11],.piece .first nine.row⟩
private def g47 : Goal := ⟨[cf17,cf28,cf29,cf2,cf14],.piece .first nine.row⟩
private def g48 : Goal := ⟨[cf17,cf28,cf29,cf15],.piece .first nine.row⟩
private def g49 : Goal := ⟨[cf17,cf28,cf29,cf15,cf3],.piece .first nine.row⟩
private def g50 : Goal := ⟨[cf17,cf28,cf29,cf15,cf3,cf9],.piece .first nine.row⟩
private def g51 : Goal := ⟨[cf17,cf28,cf29,cf15,cf3,cf10],.piece .first nine.row⟩
private def g52 : Goal := ⟨[cf17,cf28,cf29,cf15,cf14],.piece .first nine.row⟩
private def g53 : Goal := ⟨[cf17,cf30,cf31],.piece .first nine.row⟩
private def g54 : Goal := ⟨[cf17,cf30,cf31,cf2],.piece .first nine.row⟩
private def g55 : Goal := ⟨[cf17,cf30,cf31,cf2,cf3],.piece .first nine.row⟩
private def g56 : Goal := ⟨[cf17,cf30,cf31,cf2,cf3,cf4],.piece .first nine.row⟩
private def g57 : Goal := ⟨[cf17,cf30,cf31,cf2,cf3,cf4,cf5],.piece .first nine.row⟩
private def g58 : Goal := ⟨[cf17,cf30,cf31,cf2,cf3,cf4,cf8],.piece .first nine.row⟩
private def g59 : Goal := ⟨[cf17,cf30,cf31,cf2,cf3,cf11],.piece .first nine.row⟩
private def g60 : Goal := ⟨[cf17,cf30,cf31,cf2,cf14],.piece .first nine.row⟩
private def g61 : Goal := ⟨[cf17,cf30,cf31,cf15],.piece .first nine.row⟩
private def g62 : Goal := ⟨[cf17,cf32,cf33],.piece .first nine.row⟩
private def g63 : Goal := ⟨[cf17,cf32,cf33,cf2],.piece .first nine.row⟩
private def g64 : Goal := ⟨[cf17,cf32,cf33,cf2,cf4],.piece .first nine.row⟩
private def g65 : Goal := ⟨[cf17,cf32,cf33,cf2,cf11],.piece .first nine.row⟩
private def g66 : Goal := ⟨[cf17,cf32,cf33,cf15],.piece .first nine.row⟩
private def g67 : Goal := ⟨[cf17,cf34,cf35],.piece .first nine.row⟩
private def g68 : Goal := ⟨[cf17,cf36,cf18],.piece .first nine.row⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k7 : CertifiedGoal nine := ⟨g7,(fork 0x4402237 ⟨(fork 0x4422217 ⟨(fork 0x400017 ⟨(fork 0x4422237 ⟨(leaf 27 0x12b7f54cedf54c402000736dd531008801cccd54c4022217),(fork 0x200427 ⟨(leaf 29 0x1b66a9889877d130ef9669b1812b3354cd3354c02040170081001ccd354c0200407),(leaf 43 0xacd6d0d130303e04aded533ded530091101cedb54ccdb54c0240007376d530081101c0204427)⟩)⟩),(leaf 29 0x6d0aa6798507f3cc251f9e6121fca14d8c40e2c81be12b2154cd2154c00204070008109ccc154c4422237)⟩),(fork 0x4422007 ⟨(fork 0x400017 ⟨(fork 0x4422017 ⟨(leaf 41 0x112c803e90e181f0256fba99efba98800002e66eea62010003879477cf2880fe5b9ac681840e0fc12b35d4c4022007),(leaf 55 0xacd370d13470c1f813c70c0fab6dd4cf6dd4cd6dd4c06440070091005cccdd4c81e581f40a3be816501f44d24707e89a381f04ad37530081005c0204007)⟩),(leaf 11 0x3a17533217530009001cd85d4c4422017)⟩),(fork 0x4420007 ⟨(fork 0x400017 ⟨(fork 0x4420017 ⟨(leaf 27 0x48c1c0f812b77d4cf77d4cd77d4c42000071000005ccd7d4c4020007),(leaf 35 0x3289a07c15dabe1813cd24707eacdf533cdf5334df530190001c0240017)⟩),(leaf 45 0xf38c2c1f9e718583f3cb240fac89c611f2c896383f015d9ba1ac71648e17cb16381f656280f815dbba18448082e04e2891c1faa17d4ce17d4c4420017)⟩),(fork 0x400017 ⟨(fork 0x4000017 ⟨(leaf 7 0xf5fd4cd5fd4c4200007),(fork 0xd7f53 (fork 1 (fork 1 ⟨closed,(leaf 57 0x1844e308fac60e07da30703e415ebbe18ca47187fd748c1c1fb6918383f20af35f0d728703e64e307fae60e07db30703e415eebe18084880e021221381)⟩)))⟩),(fork 0x17f53 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x24867 ⟨(leaf 27 0x30aa27b7f5912c3fac89607d94070feca0681f0af6cd0c00af7cd0c0024847),(leaf 41 0x2bd7b4332b2481e67c6911c3f82bcdb431740b03e6921c0f82bddb43000a211c0028867)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩),(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(leaf 53 0x1b69a980368a0739f056726c6005674ac6002001b812b34d4cd34d4c02040170081001ccd4d4c0220407),(leaf 57 0x1030a1c1f8015d9a618015dba618044508e04f30a1c40beadf3533df3530081101cedcd4ccdcd4c02400073773530089101c0224427)⟩),(fork 0x204007 ⟨(leaf 37 0x7666a66666a601200039b99a9889c621f1669b196ebb18008006e92068a37c12b4cd4cd4cd4c06040170181001c0204017),(leaf 50 0xacd370c00aed330c09669986adb3533db35335b3530191001c0244017)⟩)⟩),(leaf 33 0x7426a66426a600120039b09a98f30a255f9e61449bf1589b1a071628df04e30a105fab04d4cd04d4c00604070018109c0020407)⟩),(fork 0x24427 ⟨(fork 0x400017 ⟨(fork 0x24407 ⟨(leaf 57 0x1944d1fe0aed5f0c09e696403f56eda99eeda99aeda980c0884e010220399ada9816eb61a2690283f04f34a2050bead5b530089101c0224427),(leaf 31 0xac5b0cac5f0c040025702562d86acdb533cdb5334db530190001c0240017)⟩),(leaf 31 0xe2ca03e714401f0accd0cadcd0c000041702566686a85b53385b53305b530019109c0024407)⟩),(fork 0x400017 ⟨(leaf 55 0xb5db0cb35b0cb75b0c00248470009219cb5df0cb35f0cb75f0c04244070109109c0400257025aed8659ad865bad860012423800490cead7b533d7b53357b530181109c0204407),(fork 0x17b53 (fork 1 (fork 1 ⟨(leaf 11 0x2da5c32d6dc32ccdc3000a111c0042257),(leaf 49 0x694481f34a240f85b4b865bcb86000020b96b6e19666e196e6e18005084e001422396bee1966ee196eee18005104e001442396dae196fae18004904e00124238000082e002112b81)⟩)))⟩)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k8 : CertifiedGoal nine := ⟨g8,(fork 0x400017 ⟨(fork 0x4402237 ⟨(fork 0x4002217 ⟨(leaf 41 0x79c5922fce2c647e716307f38b183f9c58c07c094b62a6798323f3cc191f9e60c8fd03ce19af964b61812a4c54cc4c54c02004070080109cc9454c4002237),(fork 0x4002007 ⟨(fork 0x4002017 ⟨(leaf 15 0x1c49032bf38b24819ef9c49031bf38920607e796181f04a5d953),(fork 0x204007 ⟨(leaf 15 0x40f2c823e81e61642df3cb20637e3cb20607e04a4d953),(leaf 55 0x2079c60c57c2e920703f34798503f056726c65d6403f805674ac6020101b80159d2618080446e04e20303eaed953)⟩)⟩),(fork 0x4000017 ⟨(leaf 17 0x3ce2ca202f9c59440c17c5bad8604af7953),(leaf 41 0x15db4a18c2a801f015dbca1808044ae04ab7953)⟩)⟩)⟩),(fork 0x200427 ⟨(fork 0x200407 ⟨(leaf 37 0x1c594353f0f28403e094b92a6798343f3cc1a1f9e60d0fc592ec604a949533149530180101c0600427),(fork 0x204007 ⟨(leaf 20 0x1c59436ff38a183f8ac4d8c09652bc6a4c953),(leaf 41 0x716301f38d288182f9e71a58c57c2a81e683f0159c9b19550f0fe0159d2b18080406e04aec953)⟩)⟩),(fork 0x204407 ⟨(leaf 37 0x71448d2fce2891a5f9c512303f38a180f9669b196ebb1810044ae792281f04af69530e2460fe79c68c27ce24603e79a58a37c1295a54c0604427),(leaf 42 0x698490305f1a61440c17c4d2380f80acd370c00aed970c09664b86ab6953)⟩)⟩)⟩),(leaf 37 0x1d00a99900a98000484e6c02a669850e305f34a2071b1f9009b19402b18000082e012b0054cd0054c44062371101885c4402237)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k6 : CertifiedGoal nine := ⟨g6,block_compact (ts:=decode 1 0x40017) (out:=[g7,g8]) (by decide +kernel) ⟨k7.valid,k8.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k10 : CertifiedGoal nine := ⟨g10,(fork 0x40017 ⟨(fork 0x4402017 ⟨(fork 0x4422007 ⟨(fork 0x400017 ⟨(fork 0x4422017 ⟨(leaf 27 0x81a581f445100f812b7d74cedd74cddd74c40200171008001cd3574c4022007),(fork 0x204007 ⟨(leaf 37 0x766ba6666ba601200039b9ae9891e6966fd244f2c6f96b9b19666b18008006e4d13891be12b4d74cd4d74c06040170181001c0204017),(fork 0x244017 ⟨(leaf 3 0x3db5d3),(fork 0xdb5d3 (fork 1 (fork 1 ⟨closed,(leaf 57 0x1d40f03e82b57cc303a81e07d0569b986220301381c49003e82b4ddc30100095d1345101f81)⟩)))⟩)⟩)⟩),(leaf 19 0x3215d338a1eef9c50f77ce287145f9c50e3fcf38b1440be7962880fc134b1c5102fab0574c4422017)⟩),(fork 0x4420007 ⟨(fork 0x400017 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(leaf 25 0x66bba6112c9201f966bb196b6b184c8084e48e2484be12b5774c4020017),(leaf 49 0x449200fb048807da40e24433ec1c601f60e100fb691007c15ee6618d26701f60e300fb691007c15eebe1808004ae04adddd33dddd335ddd31080001c4000017)⟩),(leaf 29 0x5bad865baf86020012b813c814407eacddd33cddd334ddd30190001c0240017)⟩),(leaf 29 0xf38c2c1f9e59207c5b66865be686220101b8138814407ea85dd3385dd3305dd31118001c4420017)⟩),(fork 0x400017 ⟨(leaf 45 0x5aed8659ad865bad8644110039104404e5aef8659af865baf86461111b9184442e020012b8138814407ead7dd33d7dd3357dd31080001c4000017),(leaf 33 0x38d2ca07e716501f16bee1966ee196eee19984446e661110b96dae196fae19104402e4411003879a501f134814407ea17dd3)⟩)⟩)⟩),(fork 0x24007 ⟨(fork 0x400017 ⟨(fork 0x24017 ⟨(fork 0x224007 ⟨(leaf 45 0x1da6e999a6e98048000e6e9ba62489e411f4913c81be5ae6c65aeec65adac613202138008006e59ad86002011b812b5374cd5374c06240170189001c0224017),(fork 0x204017 ⟨(leaf 7 0xf7374cd7374c0604007),(fork 0xdcdd3 (fork 1 (fork 1 ⟨(leaf 4 0xb4ccc3),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 31 0xe2c6960fd057999861734b03edb4681f20af75f0c0400257),(leaf 47 0x7103c0fa0ad5f30c0eae98ff415a66e18082b57dc30889101c0400257),closed,closed,closed⟩)⟩)))⟩)⟩),(leaf 31 0x79c5900fcb75b0cb75f0c0400257025bad86accdd33ccdd334cdd30190001c0240017)⟩),(leaf 31 0xe34a201f9c694403f38d2ca216f9c69651017cb36d0cb76d0c88022570259b686a84dd3384dd3304dd30019001c0024017)⟩),(fork 0x400017 ⟨(leaf 47 0x1c69007cb5db0cb35b0c44200272d77c32cd7c32dd7c3120808dc48202170100095c096bb61966b618884004ead6dd33d6dd3356dd30181001c0204017),(leaf 43 0x34a240f9a6144909fcd30a2485be6985100fcb5b70cb3370cb7370c88206372208185cb5f70cb3770cb7770c44242371109085c22044170e30920ff896b6e19666e191040c2ea16dd3)⟩)⟩)⟩),(fork 0x400017 ⟨(fork 0x4402017 ⟨(fork 0x4002007 ⟨(leaf 33 0x1c696383f0e2c91cdf9669b181293174ce20747e7103a3f3881c573e710387f3ce2c5102f812a5174c4002017),(fork 0x4000017 ⟨(leaf 37 0x3cb24707e5ae6c6599ac6120001b9038c258f84af65d30f2891c4f9e51238bf01295974c4200007),(leaf 41 0xa92381f02b57dc30c2a801f610380f82b4ddc32201885cf14403e04ab65d3)⟩)⟩),(fork 0x204017 ⟨(fork 0x604007 ⟨(leaf 31 0x38a1c0f9c692383f38920717e42e6c642eec642dac6170221380c0806e50ad86030211b879a58c37c2426bc6a525d3),(leaf 29 0x1c50e07ce28747e716512399f217363217763216d630a01909c08020372176c3020088dc04af25d3)⟩),(leaf 23 0x10b6e190bee18400082e0242db86ab25d3)⟩)⟩),(leaf 29 0x1859240e17cc2c92070be49268659268602492686a805d33805d33005d31101801c4402017)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k12 : CertifiedGoal nine := ⟨g12,(fork 0x4420007 ⟨(fork 0x400017 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 3 0x3557d3),(fork 0xd57d3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x40237 ⟨(leaf 15 0x82b6d6c3),(leaf 43 0x20addcd8c1d513448f82b77763075a553442f82b76d630990109c0040037)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 3 0x3757d3)⟩),(leaf 7 0xed5f4ccd5f4c0240007)⟩),(fork 0x4000017 ⟨(leaf 7 0xf75f4cd75f4c4200007),(fork 0xdd7d3 (fork 1 (fork 1 ⟨(leaf 17 0x5ce2c407e0adb330cb3330c8862427),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x400257 ⟨(fork 0x20427 ⟨(fork 0x20407 ⟨(leaf 33 0x15bbee196bee18082bd7dc31208805c4822007),(leaf 33 0x56d9b86599b8607d955307e82bccdc32218901c8862427)⟩),(leaf 33 0x15bebe196ebe18082bdd7c31208805c4822007)⟩),(leaf 51 0xda4881f056d998659998644312138015bbe6196be6181e60e106fa0af5f30c44224271108911c0220847)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240017 ⟨(leaf 7 0xf35f4cd35f4c0640007),(leaf 53 0x71a50c0fc00adf5b0c00adf5f0c04002571e69407c20056fad86acd7d3)⟩)⟩),(fork 0x4420017 ⟨(leaf 7 0xe15f4cc15f4c4460007),(leaf 53 0x1a614483f34c289182f9a61448c17c00adb6d0c00adf6d0c4400257020056db686a857d3)⟩)⟩),(fork 0x400017 ⟨(fork 0x4000017 ⟨(leaf 7 0xf5df4cd5df4c4200007),(fork 0xd77d3 (fork 1 (fork 1 ⟨(leaf 39 0x376d73a67979fb6cd731108011c82b776c31424803e37cd7320adb5b0c4420027),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x400257 ⟨(fork 0x4820217 ⟨(fork 0x4820237 ⟨(leaf 37 0x37d77337cd731108009cdf5b4cdf334c422446737d7d337cdd31108009c0802257020088dc82b7d7c3),(leaf 25 0xdf5dcf0add03edf5b4cdf5f4c668241719a0901c82b6d7c3)⟩),(leaf 49 0x377773c2fb47fb6d773bedadffb7d7731308195c4c20637bed3bedddb4cdb5b4f0bac7fedf5b4c44242171109081cdddf4cdb5f4cdf5f4c4c20657130818dc0802257020088dc82b777c3)⟩),(leaf 39 0xddb5cecaa8e7edb35cc442004720adddb0c5cc28807e37cd7320adb5b0c4420027)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x177d3 (fork 1 (fork 1 ⟨(leaf 27 0x2b76dc324896489f00adb370c8820617),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x417 ⟨(leaf 41 0x142c903e02b77dc31854e244f80adb770c54e24807e02b7ddc3220808dc8820217),(leaf 41 0xa1e701f50e2c907e02b76dc32a81c07d85490fe02b6cdc31524803e02b7cdc3220818dc8820617)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k13 : CertifiedGoal nine := ⟨g13,(fork 0x400017 ⟨(fork 0x4000017 ⟨(fork 0x4200007 ⟨(fork 0x517d3 (fork 1 (fork 1 ⟨(leaf 4 0xb335e3),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4200237 ⟨(leaf 19 0x20adb5b0cb35b0c4802427),(leaf 55 0xd32393f20addcd8cb5cd8c440202706903cd1d4f82b777632d77632000801c6481d1f80addb58cb5b58c8c022170280109c4200037)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0xf17d3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400237 ⟨(leaf 19 0xa9e48fbfccb0393f20adddb0cb5db0c4402447),(leaf 55 0xd32393f20addcd8cb5cd8c440202706903cd1d4f82b777632d77630200801cb923a3f6491c3f80addb58cb5b58cc8022172800109c2400037)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0xb17d3 (fork 1 (fork 1 ⟨(leaf 22 0x133079be00addb70cb5b70cb56dc32200885c8802207),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2000417 ⟨(leaf 31 0xaddf70cb5f70c55440ddfeaa0687f02bd7dc31200805c4802007),(leaf 31 0x2b76dc32d6dc3615400f95510377fb0aa069bf02bd6dc32200885c8802207)⟩),(leaf 27 0x1338d2c90be00ad5b70d324703e2638c07c0ad5f70c2000417),closed,closed,closed⟩)⟩)))⟩),(leaf 44 0x2ca207182f9640e303f25b343293343220088dc4881c0f80adecd0cb6cd0c88020171850c07c25bd9a192d9a19100402ea017d3)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k11 : CertifiedGoal nine := ⟨g11,block_compact (ts:=decode 1 0x40017) (out:=[g12,g13]) (by decide +kernel) ⟨k12.valid,k13.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k9 : CertifiedGoal nine := ⟨g9,block_compact (ts:=decode 1 0x4402007) (out:=[g10,g11]) (by decide +kernel) ⟨k10.valid,k11.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k5 : CertifiedGoal nine := ⟨g5,block_compact (ts:=decode 1 0x4402217) (out:=[g6,g9]) (by decide +kernel) ⟨k6.valid,k9.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k15 : CertifiedGoal nine := ⟨g15,(fork 0x40017 ⟨(fork 0x2407 ⟨(fork 0x22427 ⟨(fork 0x400017 ⟨(fork 0x22407 ⟨(fork 0x222427 ⟨(leaf 53 0x1b6a699130ae7e0368a0703f056d92c60da281c0fc15bd8b18008006e05034c2860bffab3534cd3534c02040170081001ccd534c0222407),(fork 0x220427 ⟨(leaf 11 0x3b74d33374d30090001cddd34c0220407),(fork 0x200407 ⟨(leaf 3 0x3df4d3),(leaf 55 0x1028603e1b6174cd5be057b62c63069df015ef8b18080c06e0d2c89a47da58d03e15edab1808804ae04adf4d3)⟩)⟩)⟩),(fork 0x204007 ⟨(leaf 37 0x1d9a69999a698048000e6e69a61138c2870be5ad2c65af2c6002001b9240d1c22fe140e30708cfab4d34cd4d34c06040170181001c0204017),(leaf 52 0x5d528407ec94201f26143be2b57963061440c23e0af7758c0969b2c6adb4d33db4d335b4d30191001c0244017)⟩)⟩),(leaf 33 0x1d0a69990a698004800e6c29a63cc28957e81e712d7cf30a24df9664b1a07161845fc138c28308cfab0534cd0534c00624070018909c0022407)⟩),(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(leaf 21 0x19ae6984081c0f96bcb1a281e6845fd120703e12b5734c0220407),(leaf 51 0x2040e07c5d234b37eba46960fce2c6960fd0579bac66995d207eb9a58ff5cd2c0fb492207c15eeeb18088446e04f34b2070beaddcd33ddcd335dcd30180109c0200407)⟩),(leaf 27 0x2dcd63025b9ac6acdcd33cdcd334dcd30190001c0240017)⟩),(leaf 31 0xe2ca03e714401f0b2c90cb3c90c000241702596486a85cd3385cd3305cd30018109c0020407)⟩),(fork 0x400017 ⟨(leaf 39 0x1c68807cb5b58cb3358cb7358c04224070108909c096b6b19666b18084484ead7cd33d7cd3357cd30180109c0200407),(leaf 31 0x34a240f9a51207c6985080fcb4f30cb2d30cb3d30c00228270008a11c0969e61965a618004508ea17cd3)⟩)⟩)⟩),(fork 0x24007 ⟨(fork 0x400017 ⟨(fork 0x24017 ⟨(fork 0x224007 ⟨(leaf 37 0x7699a66699a601200039ba669844e30607e5ad2c65af2c6002001b812b5334cd5334c06240170189001c0224017),(leaf 54 0x2ea8e30817d91c403e4c2877c56af2c62a81c614cfd530a03e20af5f58c096af2c6adccd33dccd335ccd30181001c0204017)⟩),(leaf 31 0x71438ff1c69438817cb3358c09664b19666b18080006eacccd33cccd334ccd30190001c0240017)⟩),(leaf 31 0xd24703e69448e47c698512388bfcb4e90c0949d21969d218008006ea84cd3384cd3304cd30019001c0024017)⟩),(leaf 55 0xc24803e61240e47c61648e205f2d3cc3025a59865a7986000020ba85b34c1a60e203f2d6d63025ad2c65adac6020001bab5b34cf5b34cd5b34c06040070081005c0400017)⟩)⟩),(fork 0x400017 ⟨(fork 0x2407 ⟨(fork 0x202427 ⟨(fork 0x202407 ⟨(leaf 37 0x716301f0e2ca18df809a59418467d4b89a6798301f3cc28657e3cc28637e5a5ac604e30a0c233ea944d33144d30180901c0602427),(fork 0x204007 ⟨(leaf 20 0xe28603e3ce3466be71440c6fcb5a58c09664bc6a4c4d3),(leaf 41 0x716301f38d286102f9e71a335f3ce34b1a8f8015b64b18015bd8b18080406e04aec4d3)⟩)⟩),(fork 0x200407 ⟨(leaf 37 0x1c512309f38a24613e79c692315f38a20607e5ad2c65af2c6040012b8f2c803e12bd934ce24603e712301f389180f9c49030bf3ce34918af81295934c0600427),(leaf 42 0x2640c07d634a03e0ad4f30c1638a1fe0af3d30c09696986ab64d3)⟩)⟩),(fork 0x204017 ⟨(leaf 45 0x692301f349191f885a58c85e58c0802037012bc934cd24603e69238dbfc42d2c642f2c6030201b809092f1a94934c0604007),(leaf 23 0xc20603e109e6180909661909e618000082eab24d3)⟩)⟩),(leaf 44 0x1640e303f2ca2071845fe0547180f905652486025524865949218000806ea804d33804d33004d30001909c0002407)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k16 : CertifiedGoal nine := ⟨g16,(fork 0x40017 ⟨(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(leaf 57 0x1dab6999ab698048000e6eada61018503e0056ed2c60d18101f056ef2c6002001ba27983045fd118503e13cd2c608cfab55b4cd55b4c06204070188109c0220407),(fork 0x200407 ⟨(leaf 7 0xf75b4cd75b4c0600427),(fork 0xdd6d3 (fork 1 (fork 1 ⟨(leaf 17 0x99a48ff00adde58cb5e58c0802017),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x440257 ⟨(leaf 33 0x15bbeb196beb18082bd7d630108901c0422427),(leaf 33 0x15bbcb196bcb185d2400f882bd7963020080dc0802017)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240017 ⟨(leaf 7 0xf35b4cd35b4c0640007),(leaf 53 0x1a48a07c00adb358c08015b64b18015b66b18080006eacd6d3)⟩)⟩),(fork 0x20407 ⟨(leaf 7 0xe15b4cc15b4c0060427),(leaf 53 0xc24803e61240a0fc61240a0fc00adce90c696481f0801599d218015b9d218000082ea856d3)⟩)⟩),(fork 0x400017 ⟨(fork 0x200407 ⟨(leaf 7 0xf5db4cd5db4c0600427),(leaf 53 0xaddb58c08015bb4b18015bb6b18080006ead76d3)⟩),(leaf 53 0xb20703e590381f1640a07c00adcf30c08015b96618015b9e618000082ea176d3)⟩)⟩),(fork 0x400017 ⟨(fork 0x200407 ⟨(fork 0x600427 ⟨(leaf 52 0xc1c647e60e323f1838c283f05d4309f82b769632d69630100909c50e1a6f80adde58cb5e58c02028270180105c09664bc6a516d3),(leaf 49 0x1840c07cc20603e30818507e0056ed2c65ad2c601014238015bbcb196bcb18080480e040012b9a59210df349140f84af16d3)⟩),(fork 0xb16d3 (fork 1 (fork 1 ⟨(leaf 40 0xadcb30cb4b30c0002447002b73cc32d3cc32d4f30c00028270000a11c0000417),(leaf 53 0x58c281f0446140fa859007c15a9e618015b9e61969e619548e31bfaa7181fd338c204fac6103fc15e9e618000504e000142381)⟩)))⟩),(fork 0x16d3 (fork 1 (leaf 58 0x1438c283f28718507e24b2432280e303f151c603e415b59219659218000504e2c9140f84bac90d11c603e88e301f1440203e0afac90d024203eb6b2430000105c000425724b2430000a09d)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k14 : CertifiedGoal nine := ⟨g14,block_compact (ts:=decode 1 0x2427) (out:=[g15,g16]) (by decide +kernel) ⟨k15.valid,k16.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k4 : CertifiedGoal nine := ⟨g4,block_compact (ts:=decode 1 0x4400237) (out:=[g5,g14]) (by decide +kernel) ⟨k5.valid,k14.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k19 : CertifiedGoal nine := ⟨g19,(fork 0x4420217 ⟨(fork 0x400017 ⟨(fork 0x4420237 ⟨(fork 0x4020217 ⟨(leaf 53 0x6768a6788181f3cc10373e3cc0c3f969661812acd14d03ca20467e7881a3f40f30a216f9e510207f7c04a534530080101c020042738d287116f9c69438817c38d2840e0f81293514c4020237),(leaf 57 0x3880c0f83059007c15db6218015dbe21808404ae04acfc533cfc531000005ceb714ccb714c024000733dc531008005c4020007)⟩),(fork 0x200427 ⟨(leaf 45 0x7598a66598a6012000399e6299e6070fcf30387e3cc28337e5a5ac604ab4c5340f207159f9e3868fd03cc1c653e78e187f40f38c16ff81295314c06004070180109c0200407),(leaf 50 0x698490185f000acd6d0c1628903eb18501f0aedc90c09666486acec533cec5334ec530190109c0240407)⟩)⟩),(fork 0x4420237 ⟨(leaf 41 0x1a612425f34c24823e3092070c2f8094b08a6698510387b7cd2881c3c7e212cc32a14c30000105c04a90453310453111808dc4460217),(leaf 41 0x1848e183f3091c307e6123860fc85a58c85e90c00406570d2c9186f9a59207c4ae84530d30b1c3a3e5092c61a59230df09092f1a92114c0020427)⟩)⟩),(fork 0x4420007 ⟨(fork 0x400017 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(leaf 21 0x196b298e206143b3e38818313e596ac679630a0fc12ad594c4020017),(leaf 49 0x1c69630657ce34b1850d7f9c68607ce2460c1f8015d9a61854f147f815dba618044108e04acf6533cf65334f6531080001c4000017)⟩),(leaf 50 0x54eabe00acd370d538c148f8a2671587c0aed330c09669986acb6533cb65334b6530190001c0240017)⟩),(fork 0x4420017 ⟨(leaf 37 0x1a61240617cd3092030be6984060fcd2481830be5992c65b62c6114001b9c6144fc12b8594ce346152f8d2061437be71a614379f38d30a17cf81290594c4460007),(leaf 21 0x1859240617cc2c92030be24ec432cec430249d886aa1653)⟩)⟩),(fork 0x400017 ⟨(fork 0x4000017 ⟨(leaf 7 0xf4f94cd4f94c4200007),(fork 0xd3e53 (fork 1 (fork 1 ⟨(leaf 9 0xb56cc32d3330c0420427),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 45 0x1334b24567e99a48a47c415eb661850f349156f882bcccc350d1c523e28692291f5cf340f82bdccc30108101c0420427),(leaf 31 0x1056adb86020ad3370c0420427),closed,closed,closed⟩)⟩)))⟩),(fork 0x13e53 (fork 1 (fork 1 ⟨(leaf 9 0xb53b432d2cd0c0020867),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 41 0x2460a07c0af4ed0caa4718dfc58d143f82bcb343002bcf3430008211c0020867),(leaf 27 0x2489807d220303e910181f02b53f432489a603f2a91a07d544d1fe0ad2dd0c4420427),closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k20 : CertifiedGoal nine := ⟨g20,(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(fork 0x220407 ⟨(fork 0x620427 ⟨(leaf 57 0x788181f3cc2840f1f903ce103a3eb22807f0056d4ac60c96101f056dcac6002001b8138c28408cfaad494c7881a3f40f3836be788187f3c710307e8183840fc1295494c0620407),(leaf 3 0x33d253)⟩),(leaf 7 0xeb494ccb494c0240007)⟩),(leaf 31 0xad858cad958c04402570256c2c6acf2533cf25334f2530180109c0200407)⟩),(leaf 31 0xc2c814383e61640a185f0ac958c09590b19592b18080006eacb2533cb25334b2530190001c0240017)⟩),(fork 0x20407 ⟨(fork 0x60427 ⟨(leaf 20 0x60e206dfcd30b1c3a3e2b216334b2421be09650bc6a41253),(leaf 41 0x3092070edf82638607c056742c655334b17e99c3860fd31c303eb10107f0567c2c6004012b9a59210df1a59207c4ae1253)⟩),(leaf 36 0x1651038a1e9f2ca2071435fe02a38607c82b2e8430255d086794101f5974218008006eaa1253)⟩)⟩),(fork 0x400017 ⟨(leaf 51 0x2ca1850e0f9650c28617c2d6d632ccd632dcd630108101c0420427025ad2c65992c6021021396b6b19666b196e6b18084080e02102138080006ead3a533d3a53353a530180109c0200407),(leaf 47 0xa2471850f4f9448e30a1aff1448e28617cb3930cb4f30cb2d30cb3d30c00208270008211c00402570259498659c986000020b969661969e61965a618004108e000020b800804aea13a53)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k18 : CertifiedGoal nine := ⟨g18,block_compact (ts:=decode 1 0x4400237) (out:=[g19,g20]) (by decide +kernel) ⟨k19.valid,k20.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k21 : CertifiedGoal nine := ⟨g21,(fork 0x400017 ⟨(fork 0x4400237 ⟨(fork 0x4000217 ⟨(fork 0x4000237 ⟨(leaf 51 0x1a612425f0d3081fe612408185f0250b8299a61420617cd288103c7e0015959219569218000082e04a85053305053108008dc4200217),(fork 0x200427 ⟨(leaf 20 0xc2c81030be6103081e3f1a61620747cb2958c096496c6a13053),(leaf 41 0x608181f3040c0f8c2440c1f9334703eb18581f015b52618015b74a180800cae04abb053)⟩)⟩),(fork 0x4000017 ⟨(fork 0x4200007 ⟨(leaf 15 0x60e3081e3f1838c207f7cc1c61030be04a15853),(leaf 55 0xc2c81030be30b10307e0056d4ac650f340fa879a07c056dcac6120001b8015b72618480042e04abd853)⟩),(leaf 23 0xab310cab710c040025702559886aad853)⟩)⟩),(fork 0x200407 ⟨(fork 0x600427 ⟨(leaf 20 0x2ca1840c2f962881b9f1859420747cb2958c096496c6a14853),(leaf 41 0x58e2060fcb1c40c1f851234c23e908181f015b52b19448d308fa4688183f015b72b1810004ae04abc853)⟩),(leaf 23 0xa2461030be0ab490c09549219569218080006eaac853)⟩)⟩),(leaf 42 0x92061440d7f8015900218025400865900218000082ea80053380053300053110018dc4400237)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k17 : CertifiedGoal nine := ⟨g17,block_compact (ts:=decode 1 0x40017) (out:=[g18,g21]) (by decide +kernel) ⟨k18.valid,k21.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k3 : CertifiedGoal nine := ⟨g3,block_compact (ts:=decode 1 0x4017) (out:=[g4,g17]) (by decide +kernel) ⟨k4.valid,k17.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k25 : CertifiedGoal nine := ⟨g25,(fork 0x4402017 ⟨(fork 0x4422007 ⟨(fork 0x400017 ⟨(fork 0x4422017 ⟨(fork 0x4022007 ⟨(fork 0x4022017 ⟨(leaf 3 0x335573),(fork 0x204007 ⟨(fork 0x204017 ⟨(leaf 3 0x34d573),(fork 0xcd573 (leaf 58 0x8164f3f40f2c0f80e20781f415b69b181d40f03e82b7d763002b7cd631010085c0040037089e581f25))⟩),(leaf 3 0x36d573)⟩)⟩),(fork 0x4020007 ⟨(leaf 11 0x3b75733375730090001cddd5cc4020017),(fork 0x4000017 ⟨(leaf 3 0x3df573),(fork 0xdf573 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 57 0x2c89807cd18181f20af75d8c5d2300f9a59003e0af7358c1b5d003e0af7758c1b5d003e0af6d58c8826217220808dc8820217),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩),(fork 0x204007 ⟨(leaf 41 0x1d9ab9999ab98048000e6e6ae640d2c957e16b9b196bbb196b6b18808042e002001b844d2faf92b4d5ccd4d5cc06040170181001c0204017),(fork 0x244017 ⟨(leaf 7 0xf6d5ccd6d5cc0644007),(fork 0xdb573 (fork 1 (fork 1 ⟨(leaf 9 0xb4d7632d3358c4404217),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 29 0xaa0581f3258607c82bdd7632e11df54b0c217ea96101f6143cb23e0af7358c4404217),(leaf 47 0x20ad5dd8c0dac801f415ab6b18082b57d63110108dc4404217),closed,closed,closed⟩)⟩)))⟩)⟩)⟩),(leaf 33 0x1d0ab9990ab98004800e6c2ae6716487f38b24813e71a5900fce2c920df9669b183cd2c9f92b055ccd055cc44620171118801c4422017)⟩),(fork 0x4420007 ⟨(fork 0x400017 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(leaf 25 0x19aeb9879277cf1c603e5aeec65adac6202010b812b575cc4020017),(fork 0x4000017 ⟨(leaf 7 0xf775ccd775cc4200007),(fork 0xddd73 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8820217 ⟨(leaf 29 0x1748c081fb6d144fdc58a03e82bccd631730a1c233eb98101f69245017e0af7358ca682407),(leaf 31 0x5d2310fae918503f6d230a07ee2c501f415e6bb18ba261447d730a03ed98501f20af75d8c2042017)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(leaf 27 0xe34a03e71a501f2dd763025baec6acdd733cdd7334dd730190001c0240017)⟩),(fork 0x4420017 ⟨(leaf 7 0xe175ccc175cc4460007),(leaf 55 0x1a48e07c6985120fcb35b0cb75b0c44020372cccc32dccc30880905cb3730cb7730c44020372db4c32df4c32200895c8802237220008dc88002170259ad8659998659b986440011b9100042ea85d73)⟩)⟩),(fork 0x400017 ⟨(leaf 39 0x34c200f8b5dd8cb35d8cb75d8c48220171208801c096bbb1966bb18904400ead7d733d7d73357d731080001c4000017),(fork 0x17d73 (fork 1 (fork 1 ⟨(leaf 15 0xb5db0cb35b0c88220072d6cc32cccc30008911c8800237),(leaf 53 0xc24803e16bb61966b6196eb619104402e441100396b66196666196e6618004484e001122396be61966e6196ee619104402e441100396da6196fa619984446e661110b910004ae440011b81)⟩)))⟩)⟩)⟩),(fork 0x24007 ⟨(fork 0x400017 ⟨(fork 0x24017 ⟨(fork 0x224007 ⟨(leaf 41 0x1da6b999a6b98048000e6e9ae640f34623e16b9b196bbb196b6b18808042e002001b844d2faf92b535ccd535cc06240170189001c0224017),(fork 0x204017 ⟨(leaf 7 0xf735ccd735cc0604007),(fork 0xdcd73 (fork 1 (fork 1 ⟨(leaf 9 0x48d2864beb5776348e34a199fad5b58c4424217),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 31 0x59540b3fea96481f64b240f9057aeec6615261faa79a584cfd52c203e695400fa0af5b58c4424217),(leaf 47 0x20ad5dd8c0dac801f415ab6b18082b57d63110908dc4424217),closed,closed,closed⟩)⟩)))⟩)⟩),(leaf 31 0x34c180f8b35d8c09669b1966bb18080006eaccd733ccd7334cd730190001c0240017)⟩),(leaf 51 0xc2c8181f9859240cb7c616490305f2d76c32d6cc32d7cc3220008dc88002170252ed865aed86002001b94b66196b6618008006e5af986440011b9100042ea84d73384d73304d730019001c0024017)⟩),(fork 0x400017 ⟨(leaf 31 0xc2c718ff9858c07cb5dd8c096b9b196bbb18080006ead6d733d6d73356d730181001c0204017),(leaf 35 0xb20703e59440e32df2ca207193f96510303f2d76c32d6cc32d7cc32200095c8800237025a6d865aed86220001b96b6619100046ea16d73)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k26 : CertifiedGoal nine := ⟨g26,(fork 0x400017 ⟨(fork 0x4402017 ⟨(fork 0x4002007 ⟨(fork 0x4002017 ⟨(leaf 37 0x1a60a07cd28914df8094b8ae671a58a0fce2c9144f9c696283f38b24537e5a6ec604a945733145731080805c4202007),(fork 0x204007 ⟨(leaf 20 0xd309141f9a48e2cbf34c24507e69238a6fcb5cd8c1c61207c9666bc6a4c573),(fork 0xec573 (leaf 58 0x69228647c71a6142d1f2899e48a17c613140f9056da6c65503ce17eaa0701f3228607c82b7d7632aa1c1fc02b7cd631201885c0402037025))⟩)⟩),(fork 0x4000017 ⟨(leaf 41 0x1a61240a17c5ae6c65aeec65adac6140010b8480006e04af65731a40e2cbf1a40e28bf0129595cc4200007),(fork 0xb6573 (fork 1 (fork 1 ⟨(leaf 9 0xb4d6c32d3330c8800237),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 57 0x2e6903fc82bdd6c350f34b13e2aa1e689f5d3340f82bdccc30b2a81a27d850d03e0af6d30d734903e1834203e0af7d30cc8062372200095c8800237),(leaf 43 0x131c503eb8e281f20ad5db0c2838a07d738c03e0ad5b30c5d650d8bea0e281f02b57cc32200095c8800237),closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x204017 ⟨(leaf 53 0x1840a07cc2481c5b7e610287f217363217763216d631401885c0802037034923af92bc95ccc20503e60e30adfcc2c7141f90b9b190bbb190b6b188c0842e030201b81a58e07c909af1a9495cc0604007),(leaf 35 0x2ca1c507e42ed8642d98642f986440012b9100046e02426d8642ed86220001b90b6619100046eab2573)⟩)⟩),(fork 0x4402017 ⟨(leaf 7 0xe015ccc015cc4406007),(fork 0x80573 (fork 1 (fork 1 ⟨(leaf 22 0xa95b0cb256c3000100dca9330d024403eb24cc3000100dcf24403eb25cc3220008dc8800217),(leaf 57 0xa2471850be51238c284bfca2471850be1330b03ea8c281f20ac95b0c2430a07d618503e415926618486140fac30a07c82b25cc3220008dc880021701)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k24 : CertifiedGoal nine := ⟨g24,block_compact (ts:=decode 1 0x40017) (out:=[g25,g26]) (by decide +kernel) ⟨k25.valid,k26.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k28 : CertifiedGoal nine := ⟨g28,(fork 0x4420007 ⟨(fork 0x400017 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 3 0x355773),(fork 0xd5773 (leaf 58 0x1e28807c0415bb9b18082b7776306922c0f82b76d631010085c0040037025))⟩),(leaf 3 0x375773)⟩),(leaf 7 0xed5dcccd5dcc0240007)⟩),(fork 0x4000017 ⟨(leaf 7 0xf75dccd75dcc4200007),(fork 0xdd773 (fork 1 (fork 1 ⟨(leaf 39 0x36d77320adddd8cb5dd8c4822007002b76d632d6d630800909c8820217),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8820217 ⟨(fork 0x8820237 ⟨(leaf 33 0x15bbeb196beb18082bd7d631208805c4822007),(leaf 33 0x56edac65adac62eb2577c71648f07e82bd6d630800901c2002427)⟩),(leaf 41 0x6eeee66daee631200139056eeec65aeec62caa27b7f082bd77631208805c4822007)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x240017 ⟨(leaf 7 0xf35dccd35dcc0640007),(fork 0xcd773 (fork 1 (fork 1 ⟨(leaf 35 0xce5ccc82b6d363037d77320adb5d8c0400037),(leaf 27 0x616401f30b20407e06faee6415b6bb181)⟩)))⟩)⟩),(fork 0x4420017 ⟨(leaf 7 0xe15dccc15dcc4460007),(fork 0x85773 (fork 1 (fork 1 ⟨(fork 0x8800217 ⟨(leaf 41 0x2b36cc3002b76cc30880105c00addf30c8800237),(leaf 35 0xdcf4cc82b376c30377d7320adddb0c4400037)⟩),(leaf 55 0x2ca207102f8b2881c40be06efae6415bbb618015bb6618015bbe619100046e440010b81)⟩)))⟩)⟩),(fork 0x400017 ⟨(fork 0x4000017 ⟨(leaf 7 0xf5ddccd5ddcc4200007),(fork 0xd7773 (fork 1 (fork 1 ⟨(leaf 43 0xdddcccdb5ccc002004720addcd8c0ddddccdb5dcc042002720adddd8c0400037),(leaf 31 0x594301f2ca100f81bbbb99b6bb98084004e415bbbb181)⟩)))⟩),(fork 0x17773 (fork 1 (fork 1 ⟨(leaf 49 0x376d3320adcdb0c0ddb5cc82b776c3110000dc81e387f00addb30c8800237),(leaf 55 0xa1c603e2891c407e06edae6415bbb61923491c1faaa24383f015bb661921c603e912381f015bbe61910004ae440011b81)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k29 : CertifiedGoal nine := ⟨g29,(fork 0x400017 ⟨(fork 0x4000017 ⟨(fork 0x4200007 ⟨(fork 0x51773 (fork 1 (fork 1 ⟨(leaf 4 0xb335e3),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 57 0x1334503e5cd28563e415bb9b196b9b18880404e2871a30a17cc0c281f20adddd8cb5dd8c8002007144c6141f80addb58cb5b58c04024272080085c4200037),closed,closed,closed,closed⟩)⟩))),(fork 0xf1773 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 57 0x1534a158f9734a158f9056ee6c65ae6c622010138b1c68e2bdf3038a07c82b777632d77630200801c593347154f80addb58cb5b58c40024270a00085c2400037),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0xb1773 (fork 1 (fork 1 ⟨(fork 0x8800237 ⟨(leaf 22 0x4d22c513e00addb30cb5b30cb56cc30000909c0002447),(leaf 48 0x1128503e376d3320adcdb0cb4db0c4402027132ca141f8ddb5cc82b776c32d76c3449107fad5db0c88020172200801c4400037)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8800237 ⟨(fork 0x8800257 ⟨(leaf 31 0x547140f80addf30cb5f30c5133cbdfea1e587f02bd7cc32200805c8802007),(leaf 31 0x54d24714cf80addb30cb5b30c28798589f5cc2c3f82bd6cc30000909c0002447)⟩),(leaf 37 0x2861238a67c6edae6415bbb6196bb6184ce2c3fae7161fc82bd76c32200805c8802007)⟩),(leaf 43 0x2261737c445100faa28807c82b576c348d2c907e55444bc3e90a201f54c280f82b56cc34891c5116f890a201f02b57cc32200095c8800237),closed,closed,closed⟩)⟩)))⟩),(fork 0x1773 (fork 1 (fork 1 ⟨(fork 0x8800217 ⟨(leaf 35 0xbb330c55244907eaa48920fc0afb330cb6ccc3110000dc220403724ccc32200805cb6dcc324dcc32200805c8800237),(leaf 30 0xbb5b0c289a230a17cdb34cc82bed6c32db5b0c4400037088100dc935b0c8802017)⟩),(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8800217 ⟨(leaf 39 0x2489830a57c90c281f1056d9986599986440100b9218503e486140f882b6dcc32cdcc32200805c8800237),(leaf 19 0x4502c614afa281630a17d118503ea8c281f20adb5b0cb35b0c8802017)⟩),(leaf 11 0x24d6c324ccc324dcc3220008dc8800217),closed,closed,closed⟩)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k27 : CertifiedGoal nine := ⟨g27,block_compact (ts:=decode 1 0x40017) (out:=[g28,g29]) (by decide +kernel) ⟨k28.valid,k29.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k23 : CertifiedGoal nine := ⟨g23,block_compact (ts:=decode 1 0x4402007) (out:=[g24,g27]) (by decide +kernel) ⟨k24.valid,k27.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k30 : CertifiedGoal nine := ⟨g30,(fork 0x40017 ⟨(fork 0x4420007 ⟨(fork 0x400017 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 15 0x3ce1844be70c206163f38610397e38610307e04a55173),(fork 0xb5173 (leaf 58 0xe10303e71648627ce34b0c1f9e71a20747c5903ca07e1056d2ec659140f28afac81e503f082b79763001000dc00ade958c4440237025))⟩),(leaf 3 0x33d173)⟩),(leaf 7 0xeb45cccb45cc0240007)⟩),(leaf 39 0x30b0c0f8ac5d8cac958cad958c88202372208085c0958bb19592b19104042eacf1733cf17334f1731080001c4000017)⟩),(leaf 31 0xb2870c1f8ac5d8c09589b1958bb18080006eacb1733cb17334b1730190001c0240017)⟩),(fork 0x4420017 ⟨(fork 0x4460007 ⟨(leaf 20 0x58c20615bf2c610317e2b136306142040fc9652bc6a41173),(fork 0xe1173 (leaf 58 0xb2871830be58e3060fcb2860c1f891a3060fd548803e1056726c659338d320f9330703eb8e3060fc82b39763595303f9330703e02b3a56308b0085c228003730a209f8c28803e25))⟩),(fork 0xa1173 (fork 1 (fork 1 ⟨(leaf 22 0xae5b0cb396c3001000dcae930cb3a4c3001000dcb3e4c3220008dc8800217),(leaf 53 0x2891c60c2f9448e30612ff2891c60c2f82258a07d518303e4159cb6180159d261848b140f8159f2619100046e440010b81)⟩)))⟩)⟩),(fork 0x400017 ⟨(leaf 51 0x50a181f28914307e2d77632cd7632dd7631208005c4820007025ae6c659a6c6221001396bbb1966bb196ebb18904002e24100038080006ead39733d39733539731080001c4000017),(fork 0x13973 (fork 1 (fork 1 ⟨(leaf 31 0xb25b0cb65b0c44000372d36c32d76c32cd6c32208001c4400037089000dcb6930cb5b30cb3330c0020447089000dc8800237),(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 55 0xb65b0cb5db0cb35b0cb75b0c88200172208001c22400372da4c32de4c32200095cb5b30cb3330cb7330c00204270008111cb5f30cb3730cb7730c88200172208001cb6d30cb7d30ccc202373308085c8800257089000dc8800237),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x400017 ⟨(fork 0x4000017 ⟨(fork 0x4200007 ⟨(leaf 20 0xa1440dcf9428818567ca1440dcf9651220747cb25d8c0964b6c6a14173),(fork 0xbc173 (leaf 58 0xa2461030be1230b03e5840c0f9056d2ec648d30b13e918581f2c20607c82b79763090000dc00ade958c0800237025))⟩),(leaf 47 0x2481840c2f8ad5b0cad330cacd30cadd30c8800257220008dc88002170254ad8656ad86020001b95266195a6618080006e566986440011b9100042eaac173)⟩),(fork 0x173 (fork 1 (fork 1 ⟨(leaf 21 0x2816c32c05b0c44000372a04c32c8130c22004172404c3220008dc8800217),(leaf 45 0x2404c3078a2060fd31440c1f905602d86005640986580986440011b9100042e01)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k22 : CertifiedGoal nine := ⟨g22,block_compact (ts:=decode 1 0x4017) (out:=[g23,g30]) (by decide +kernel) ⟨k23.valid,k30.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k2 : CertifiedGoal nine := ⟨g2,block_compact (ts:=decode 1 0x4400217) (out:=[g3,g22]) (by decide +kernel) ⟨k3.valid,k22.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k31 : CertifiedGoal nine := ⟨g31,(fork 0x4017 ⟨(leaf 35 0x1549619a306091f005752586000201ba804ccc592d61966b586002001ba84cccc0040017),(leaf 23 0x40958640b586000020ba8004cc40b58642b586002001ba84a4cc0040017)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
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
private def k42 : CertifiedGoal nine := ⟨g42,(fork 0x40017 ⟨(fork 0x4402237 ⟨(fork 0x4422217 ⟨(fork 0x4422237 ⟨(leaf 31 0x4adfd533dfd531000005cedf54cfdf54c40200171008001cfb754c4022007),(leaf 43 0xacd6d0d130403e04aded533ded530091101cedb54cfdb54c02044070081109cfb354c0200427)⟩),(fork 0x4422007 ⟨(fork 0x4422017 ⟨(leaf 23 0x2059207d120403e04adf7533df7531000005ceddd4c4020007),(leaf 35 0x2b34dc344d20407e04adb7533db7530091005cecdd4c0204007)⟩),(fork 0x4420007 ⟨(leaf 51 0xca2681f0576af8604acdf533cdf530090005c1130803e04addf533ddf531000005c4420017),(fork 0x4000017 ⟨(leaf 3 0x3d7f53),(fork 0xd7f53 (fork 1 (fork 1 ⟨closed,(leaf 57 0x1844e308fac61007da30803e415ebbe18ca47187fd748c201fb6918403f20af35f0d72c803e64e307fae61007db30803e415eebe18084880e021221381)⟩)))⟩)⟩)⟩)⟩),(fork 0x20427 ⟨(fork 0x20407 ⟨(leaf 57 0x1030a201f8015d9a618015dba618044508e04adf3533df3530081101cedcd4cfdcd4c02244070089109cfb4d4c0220427),(leaf 51 0x159a6e18015da661812b6cd4cf6cd4c02440173b33533f33530081005c0204007)⟩),(fork 0x24427 ⟨(fork 0x24407 ⟨(leaf 35 0xca268ff0576af8604addb533ddb530081101ced6d4c0224427),(leaf 25 0x562d86562f86020012b812b36d4cf36d4c0240017)⟩),(leaf 41 0x5aed8659ad865bad860012423800490ce5aef8659af865baf8602122038084884e020012b812b5ed4cf5ed4c0204407)⟩)⟩)⟩),(fork 0x4402237 ⟨(fork 0x4002217 ⟨(leaf 15 0x1838807cc1c403e69848037cd2c8081f84afb153),(fork 0x4002007 ⟨(fork 0x4002017 ⟨(leaf 15 0x71a381f38b1c407e04afd953),(fork 0xed953 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 55 0x2a79a07d550e1c8f80acf958c00acf930c00acfa50c5d23c0f80acfe50c040a2370100895c0402237),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x4000017 ⟨(leaf 53 0xf38b2880be716510385f16e66196da6196fa618000c84e100121396e6e196dae196fae18480c02e320100b96d9a196f9a18800480e5bda865bfa86120311b8c80446e320110b848004ae04af7953),(leaf 41 0x15db4a18c2a801f015dbca1808044ae04ab7953)⟩)⟩)⟩),(fork 0x200427 ⟨(leaf 43 0x694381f34c2881c2f84ce300fa691a391f0159f2b19c6923005fc714301f12bb254cd28703e694381f0d2881c50be71a30037c12bf254c0200407),(fork 0x204407 ⟨(leaf 25 0x1a5123cbf34a24797e69448e0fcd28703e5b9ac65b6ac65beac6040511b81814cae712301f1c48c1fc4af6953),(leaf 39 0x34c2481c2f8d30a2070be2691c07c05669b8600576cb8604ab6953)⟩)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k44 : CertifiedGoal nine := ⟨g44,(fork 0x40017 ⟨(fork 0x4402017 ⟨(fork 0x4422007 ⟨(fork 0x4422017 ⟨(leaf 27 0x818581f446140f812b7d74cf7d74c40000173b75d33f75d31008005c4020007),(fork 0x204007 ⟨(leaf 7 0xecd74cfcd74c0204017),(fork 0x244017 ⟨(leaf 3 0x3db5d3),(fork 0xdb5d3 (fork 1 (fork 1 ⟨closed,(leaf 57 0x1c40f03e82b57cc301056afb86020ad3770c48062170100095d1346141f81)⟩)))⟩)⟩)⟩),(fork 0x4420007 ⟨(fork 0x4420017 ⟨(leaf 49 0x44a240fb050a07da40e28533ec1c601f60e140fb691207c15ee6618d26701f60e300fb691207c15eebe1808004ae04adddd33dddd31000005ced774c4020007),(leaf 25 0x5bad865baf86020012b812b3774cf3774c0240017)⟩),(leaf 41 0x5aed8659ad865bad8644110039104404e5aef8659af865baf86461111b9184442e020012b812b5f74cf5f74c4000017)⟩)⟩),(fork 0x24007 ⟨(fork 0x24017 ⟨(fork 0x224007 ⟨(leaf 7 0xed374cfd374c0224017),(fork 0x204017 ⟨(leaf 3 0x3dcdd3),(fork 0xdcdd3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 31 0xe2c6960fd057999861734b03edb4681f20af75f0c0400257),(leaf 47 0x7103c0fa0ad5f30c0eae98ff415a66e18082b57dc30889101c0400257),closed,closed,closed⟩)⟩)))⟩)⟩),(leaf 25 0x3ce2c907e5bad865baf86020012b812b3374cf3374c0240017)⟩),(leaf 37 0x38d240f96bb61966b618884004e5aef8659af865baf86241011b8904042e020012b812b5b74cf5b74c0204017)⟩)⟩),(fork 0x4402017 ⟨(fork 0x4002007 ⟨(leaf 15 0x71a610295f34818507e71a50037ce309081f9c48c07c4aec5d3),(fork 0x4000017 ⟨(leaf 25 0x38b24807e5bbac65b6ac65beac6120300b8480c00e3ca247f84af65d3),(leaf 41 0xa92401f02b57dc30c2a801f610380f82b4ddc32201885cf18503e04ab65d3)⟩)⟩),(fork 0x204017 ⟨(leaf 45 0x1a51007cd28847e6984902fc85b58c85f58c28064072176c3216cc3217cc30800a11c20028672177c3216dc3217dc30a01901c28064270200895c08022370e1c2001f9c60487c4af25d3),(leaf 21 0x216dc3217dc30800105c04ab25d3)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k45 : CertifiedGoal nine := ⟨g45,(fork 0x40017 ⟨(fork 0x4420007 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(leaf 7 0xed5f4cfd5f4c4020017),(fork 0x4000017 ⟨(leaf 3 0x3dd7d3),(fork 0xdd7d3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x400257 ⟨(fork 0x20427 ⟨(fork 0x20407 ⟨(leaf 33 0x15bbee196bee18082bd7dc31208805c4822007),(leaf 33 0x56d9b86599b8607d955307e82bccdc32218901c8862427)⟩),(leaf 33 0x15bebe196ebe18082bdd7c31208805c4822007)⟩),(leaf 51 0xda4881f056d998659998644312138015bbe6196be6181e60e146fa0af5f30c44224271108911c0220847)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(leaf 45 0x38d28707e0056fad860056faf86020012b8f34a03e12b35f4cf35f4c0240017)⟩),(fork 0x4000017 ⟨(leaf 3 0x3d77d3),(fork 0xd77d3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x400257 ⟨(fork 0x4820217 ⟨(fork 0x4820237 ⟨(leaf 37 0x37d77337cd731108009cdf5b4cdf334c422446737d7d337cdd31108009c0802257020088dc82b7d7c3),(leaf 25 0xdf5dcf0add03edf5b4cdf5f4c668241719a0901c82b6d7c3)⟩),(leaf 49 0x377773c2fb47fb6d773bedadffb7d7731308195c4c20637bed3bedddb4cdb5b4f0bac7fedf5b4c44242171109081cdddf4cdb5f4cdf5f4c4c20657130818dc0802257020088dc82b777c3)⟩),(leaf 39 0xddb5cecaa8e7edb35cc442004720adddb0c5cc28907e37cd7320adb5b0c4420027)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(fork 0x4000017 ⟨(fork 0xf17d3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2400237 ⟨(fork 0x2400257 ⟨(leaf 55 0xd32413f20adddf0cb5df0c0802007002b76dc32d6dc33200885c00addf70cb5f70c08020072800101ca000427),(leaf 53 0x58e248dfe02b776c32d76c31100911c5d124807e02b76cc32d6cc33200885c00addf30cb5f30c44024471880211c6200867)⟩),(leaf 35 0x2aa16403f00addb58cb5b58cc802217002b77d632d7d630200801ca000407)⟩),closed,closed,closed,closed⟩)⟩))),(fork 0xb17d3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x2000417 ⟨(leaf 31 0xaddf70cb5f70c55440ddfeaa0687f02bd7dc31200805c4802007),(leaf 31 0x2b76dc32d6dc3615400f95510377fb0aa069bf02bd6dc32200885c8802207)⟩),(leaf 27 0x1338d2c90be00ad5b70d324803e2640e07c0ad5f70c2000417),closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k43 : CertifiedGoal nine := ⟨g43,block_compact (ts:=decode 1 0x4402007) (out:=[g44,g45]) (by decide +kernel) ⟨k44.valid,k45.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k41 : CertifiedGoal nine := ⟨g41,block_compact (ts:=decode 1 0x4402217) (out:=[g42,g43]) (by decide +kernel) ⟨k42.valid,k43.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k46 : CertifiedGoal nine := ⟨g46,(fork 0x2427 ⟨(fork 0x40017 ⟨(fork 0x2407 ⟨(fork 0x22427 ⟨(fork 0x22407 ⟨(fork 0x222427 ⟨(leaf 3 0x3ed4d3),(fork 0x220427 ⟨(leaf 7 0xedd34cfdd34c0220407),(fork 0x200407 ⟨(leaf 3 0x3df4d3),(leaf 55 0x40a1c0f8015ef8b19b6984d20bec26681f36ba2691f6d7340f857b6ac63099a07cda4881f057beac60013203808804ae04adf4d3)⟩)⟩)⟩),(leaf 53 0xbaa50a0fd928503e4c2877c56af2c60c2881847c15eeeb1812b6d34cf6d34c02440173b34d33f34d30081005c0204007)⟩),(fork 0x20427 ⟨(fork 0x20407 ⟨(leaf 51 0x2049007c5d234b37eba46960fce2c6960fd0579bac66995d207eb9a58ff5cd2c0fb492207c15eeeb18088446e04addcd33ddcd30080101ced734c0220427),(leaf 21 0x16e6b1812b3734cf3734c0240017)⟩),(leaf 29 0x38d140f96b6b19666b196e6b18084480e0211213812b5f34cf5f34c0200407)⟩)⟩),(fork 0x24007 ⟨(fork 0x24017 ⟨(leaf 55 0x5d5207142fb240a07c9850ef8ad5e58c55038c299faa61407c415ebeb1812b7334cf7334c02040173b4cd33f4cd30089005c0224007),(leaf 21 0xe2881fe38d288142f9666b1812b3334cf3334c0240017)⟩),(leaf 21 0x349207f8d308141f96b6b1812b5b34cf5b34c0204017)⟩)⟩),(fork 0x2407 ⟨(fork 0x202427 ⟨(leaf 43 0x694381f34c287142f9c6983b5f38d30a207afe2691a391f0b24687f15bf8b19c6921805fce2880c5f84aec4d334a1c0f9a50e07ce34c2872be34a1c407e71a18037c12bf134c0202407),(fork 0x200407 ⟨(leaf 25 0x69448e27cd2891c4f9c69848e57cd2881c1f966cb196d8b196f8b18080c06e020300b8e2480c5f9c61207c4af64d3),(leaf 39 0x1320703eb1a501f056a79860b1c50ff0579e98604ab64d3)⟩)⟩),(leaf 35 0x3081c0f8427986025592699848e07cc24747e2179630d1830800be12bc934c0204017)⟩)⟩),(fork 0x40017 ⟨(fork 0x20427 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(leaf 7 0xed5b4cfd5b4c0220407),(fork 0x200407 ⟨(leaf 3 0x3dd6d3),(fork 0xdd6d3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x440257 ⟨(leaf 33 0x15bbeb196beb18082bd7d630108901c0422427),(leaf 33 0x15bbcb196bcb185d2400f882bd7963020080dc0802017)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(leaf 31 0x349180f8015b66b1812b35b4cf35b4c0240017)⟩),(leaf 31 0x15bb6b1812b5db4cf5db4c0200407)⟩),(fork 0x200407 ⟨(leaf 31 0x1640e07cb20703e58e301f2c81c607e0056ef2c65af2c6020120398184003f30a183082f9850c07c4af16d3),(leaf 57 0x1638c07c111c603ea16401f056a79860056e79865a798655238c6fea9c607f4ce30813eb1840ff057a798600014138000508e04ab16d3)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k40 : CertifiedGoal nine := ⟨g40,block_compact (ts:=decode 1 0x4400237) (out:=[g41,g46]) (by decide +kernel) ⟨k41.valid,k46.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k47 : CertifiedGoal nine := ⟨g47,(fork 0x40017 ⟨(fork 0x4400237 ⟨(fork 0x4420217 ⟨(fork 0x4420237 ⟨(leaf 57 0x388100f83059007c15db6218015dbe21808404ae04acfc533cfc531000005ceb714cef714c40200171008001ceed14c4020217),(leaf 51 0xd3092040be00159ada182c51207d630a03e15db921812b3b14cf3b14c02404073acc533bcc530080101c0200427)⟩),(fork 0x4420007 ⟨(fork 0x4420017 ⟨(leaf 49 0x1c69638857ce34b1c6117f9c68807ce247101f8015d9a61854f187f815dba618044108e04acf6533cf6531000005ceb594c4020007),(leaf 43 0xa9d57c0159a6e1aa718311f144ce2b0f815da661812b2d94cf2d94c0240017)⟩),(fork 0x4000017 ⟨(leaf 3 0x3d3e53),(fork 0xd3e53 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 45 0x1334b24667e99a48c47c415eb661850f349196f882bcccc350d20623e28692311f5cf340f82bdccc30108101c0420427),(leaf 31 0x1056adb86020ad3370c0420427),closed,closed,closed⟩)⟩)))⟩)⟩)⟩),(fork 0x20427 ⟨(leaf 55 0xc2c818483e61640c205f0ac958c095964a67964a6012000b815b0b195b2b1808804ae04acf2533cf2530080101ceb494cef494c02204070088109c0020407),(leaf 29 0x1650e30907cb2871840be16b6b19666b196e6b18084080e0210213812b4e94cf4e94c0200407)⟩)⟩),(fork 0x4400237 ⟨(fork 0x4000217 ⟨(leaf 43 0x58a201f2c5100f8b2881440be4502c5119f8056df286308187f84abb053059440a205f012afc14c4000237),(fork 0x4000017 ⟨(fork 0xbd853 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 55 0x4912c5119f80adb958c00adb930c00adba50cba8781f00adbe50c2400257090008dc2400217),closed,closed,closed,closed⟩)⟩))),(leaf 21 0x156621956e21808004ae04aad853)⟩)⟩),(leaf 45 0x289185102f82ad243025564299438a203f28714407e289185102f881e50a233f099e507f15b72b1812af214c0200407)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k39 : CertifiedGoal nine := ⟨g39,block_compact (ts:=decode 1 0x4017) (out:=[g40,g47]) (by decide +kernel) ⟨k40.valid,k47.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k50 : CertifiedGoal nine := ⟨g50,(fork 0x40017 ⟨(fork 0x4402017 ⟨(fork 0x4422007 ⟨(fork 0x4422017 ⟨(fork 0x4022007 ⟨(leaf 3 0x3ed573),(fork 0x4020007 ⟨(leaf 7 0xedd5ccfdd5cc4020017),(fork 0x4000017 ⟨(leaf 3 0x3df573),(fork 0xdf573 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8820217 ⟨(leaf 55 0x5d2300f9a59003e0af7358c1b5d003e0af7758c1c61003e0af6d58cc9957d950c03e7102c307e0af7d58c88262372209885c8820237),(leaf 15 0xb22601f3460807c82bdd763)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩),(fork 0x204007 ⟨(leaf 7 0xecd5ccfcd5cc0204017),(fork 0x244017 ⟨(leaf 3 0x3db573),(fork 0xdb573 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 29 0xaa0581f3258807c82bdd7632e19df54b10317ea96181f6143cb23e0af7358c4404217),(leaf 47 0x20ad5dd8c0dac801f415ab6b18082b57d63110108dc4404217),closed,closed,closed⟩)⟩)))⟩)⟩)⟩),(fork 0x4420007 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(leaf 3 0x3b5d73),(fork 0x4000017 ⟨(leaf 3 0x3ddd73),(fork 0xddd73 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8820217 ⟨(leaf 29 0x1748c0c1fb6d144fdc58a03e82bccd631730a20333eb98181f69245017e0af7358ca682407),(leaf 31 0x5d2310fae918503f6d230a07ee2c501f415e6bb18ba261447d730a03ed98501f20af75d8c2042017)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(leaf 21 0x71a501f38d280f96ebb1812b375ccf375cc0240017)⟩),(leaf 29 0x698481f16bbb1966bb196ebb18904402e2411003812b5f5ccf5f5cc4000017)⟩)⟩),(fork 0x24007 ⟨(fork 0x24017 ⟨(fork 0x224007 ⟨(leaf 7 0xed35ccfd35cc0224017),(fork 0x204017 ⟨(leaf 3 0x3dcd73),(fork 0xdcd73 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 31 0x59540b3fea96481f64b240f9057aeec6615261faa79a586cfd52c303e695400fa0af5b58c4424217),(leaf 47 0x20ad5dd8c0dac801f415ab6b18082b57d63110908dc4424217),closed,closed,closed⟩)⟩)))⟩)⟩),(leaf 21 0x698381f166bb1812b335ccf335cc0240017)⟩),(leaf 21 0x1859039ff30b1c0f96bbb1812b5b5ccf5b5cc0204017)⟩)⟩),(fork 0x4402017 ⟨(fork 0x4002007 ⟨(fork 0x4002017 ⟨(leaf 15 0x698013f34b090f84afc573),(fork 0xec573 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 57 0x2671a07cb8c201f20adf5d8ca26687f00adf358c00aded58ca92301f550340f80adfd58c480a237120188dc4806217),closed,closed,closed,closed⟩)⟩)))⟩),(fork 0x4000017 ⟨(leaf 45 0x616490305f166bb196ebb18080c02e599ac65b9ac62103203966eb196eeb18080c02e5b6ac65beac6040311b8100c42e140011b8500042e3481c7f9a59007c4af6573),(fork 0xb6573 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 57 0x2e6903fc82bdd6c350f34b13e2aa1e689f5d3340f82bdccc30b2a81a27d850d03e0af6d30d734903e1834303e0af7d30cc8062372200095c8800237),(leaf 43 0x131c603eb8e301f20ad5db0c2838c07d738c03e0ad5b30c5d650d8bea0e301f02b57cc32200095c8800237),closed,closed,closed⟩)⟩)))⟩)⟩),(leaf 51 0xb287181f90bb6190b66190be61910004ae440011b809564ae6590301f2ca207194f9640c1fc85dd8c85b58c85f58c50062371401885c30508007e30a1c0f92bc95cc0204017)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k51 : CertifiedGoal nine := ⟨g51,(fork 0x40017 ⟨(fork 0x4420007 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(leaf 7 0xed5dccfd5dcc4020017),(fork 0x4000017 ⟨(leaf 3 0x3dd773),(fork 0xdd773 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8820217 ⟨(fork 0x8820237 ⟨(leaf 33 0x15bbeb196beb18082bd7d631208805c4822007),(leaf 33 0x56edac65adac62eb2577c71648f07e82bd6d630800901c2002427)⟩),(leaf 41 0x6eeee66daee631200139056eeec65aeec62caa27b7f082bd77631208805c4822007)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩),(leaf 35 0x616401f30b20507e06faee6415b6bb1812b35dccf35dcc0240017)⟩),(leaf 39 0x594381f2ca140f81bbbb99b6bb98084004e415bbbb1812b5ddccf5ddcc4000017)⟩),(fork 0x4000017 ⟨(fork 0xf1773 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 55 0xb0e301f20adddd8cb5dd8c08020071348603e02b76d632d6d631000909c00addf58cb5f58c08020070a0008dc2800217),closed,closed,closed,closed⟩)⟩))),(fork 0xb1773 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8800237 ⟨(fork 0x8800257 ⟨(leaf 31 0x547180f80addf30cb5f30c5133cbdfea1e587f02bd7cc32200805c8802007),(leaf 31 0x54d24718cf80addb30cb5b30c28798589f5cc2c3f82bd6cc30000909c0002447)⟩),(leaf 37 0x2861238c67c6edae6415bbb6196bb6184ce2c3fae7161fc82bd76c32200805c8802007)⟩),(leaf 43 0x2261737c446140faa30a07c82b576c348d2c907e55444bc3e90c281f54c280f82b56cc34891c6156f890c281f02b57cc32200095c8800237),closed,closed,closed⟩)⟩)))⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k49 : CertifiedGoal nine := ⟨g49,block_compact (ts:=decode 1 0x4402007) (out:=[g50,g51]) (by decide +kernel) ⟨k50.valid,k51.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k52 : CertifiedGoal nine := ⟨g52,(fork 0x40017 ⟨(fork 0x4420007 ⟨(fork 0x4420017 ⟨(leaf 37 0x616201f158bb19592b195b2b19104046e441010b812b3c5ccf3c5cc40000173ad1733bd1731008005c4020007),(leaf 21 0x1650e203f158bb1812b2c5ccf2c5cc0240017)⟩),(leaf 29 0x286100f9448c203f16bbb1966bb196ebb18904002e2410003812b4e5ccf4e5cc4000017)⟩),(fork 0x4000017 ⟨(leaf 57 0x248185102f840b280f9414403e415bcbb19340c281f8056f4ac62261407c056fcac6040012b8100046e512013f04abc173),(leaf 29 0x49030a205f15ab6195a661959a6195ba61910004ae440011b9100042e04aac173)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k48 : CertifiedGoal nine := ⟨g48,block_compact (ts:=decode 1 0x4017) (out:=[g49,g52]) (by decide +kernel) ⟨k49.valid,k52.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k38 : CertifiedGoal nine := ⟨g38,block_compact (ts:=decode 1 0x4400217) (out:=[g39,g48]) (by decide +kernel) ⟨k39.valid,k48.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k57 : CertifiedGoal nine := ⟨g57,(fork 0x4402237 ⟨(fork 0x4422217 ⟨(fork 0x400017 ⟨(fork 0x4422237 ⟨(leaf 55 0xdb754c81e601f40c290fa061487d030a03e04acdd530081001c0818201f04addd531008805c004adb5533b35530080109c4022217),(fork 0x200427 ⟨(leaf 43 0x36cd531130efa261df491003f812b3354cf3354c02040170081001c0898381f04adcd533b4d530180109c0200407),(leaf 23 0x336d53376d5302279a40df04ad6d530181109c0204407)⟩)⟩),(leaf 3 0x3e8553)⟩),(fork 0x4422007 ⟨(fork 0x400017 ⟨(fork 0x4422017 ⟨(fork 0x4022007 ⟨(leaf 49 0x1b6ba99244d03e92279a0fd234b0fe5b6ac65beac61320203a689c60df04acd7533cd7530081005c0204007044e340fa4690383f04add7533b57531088801c4022017),(leaf 23 0xcddd4cdddd4c44c2d0f8920713f04ad77531088001c4020017)⟩),(leaf 31 0x35b753333753373753123cd43e91e6960fd33491c1fa689c48df04ad37533d37530181005c06040070081005c0204007)⟩),(leaf 7 0xe85d4cf85d4c4422017)⟩),(fork 0x4420007 ⟨(fork 0x400017 ⟨(leaf 35 0x34df5335df53335f53375f53050e1c0f812b57d4cf57d4c42200171088001c40200171008001c4420017),(leaf 45 0x3ce30b07e79c6160fcf2c903eb2271847cb2258e0fc05766e86b1c592385f2c58e07d958a03e0576ee86112020b812a17d4ce17d4c4420017)⟩),(fork 0x400017 ⟨(leaf 3 0x357f53),(fork 0x17f53 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x24867 ⟨(leaf 27 0x30aa27b7f5912c3fac89607d94070feca0681f0af6cd0c00af7cd0c0024847),(leaf 41 0x2bd7b4332b2481e67c6911c3f82bcdb431740b03e6921c0f82bddb43000a211c0028867)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩),(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(fork 0x220427 ⟨(leaf 55 0x6da6a602eb22703f3458c07c159f2b1812b34d4cf34d4c02040170081001c0898281f04add3533b53530188109c0220407),(leaf 23 0x337353377353040b280fa279a30df04ad73530189109c0224407)⟩),(leaf 41 0x1ad9a99999a99b99a9889c621f16e6b196dab196fab180c8402e012100ba481a30df04ad33533d33530181005c06040070081005c0204007)⟩),(leaf 7 0xe84d4cf84d4c0020407)⟩),(fork 0x24427 ⟨(fork 0x400017 ⟨(fork 0x24407 ⟨(fork 0x224427 ⟨(leaf 57 0x66b6a66eb6a605bad865b99865b69865be98603012138040484e010122396ebe196e6e196dae196fae180c8402e012100b8048400e002012ba689c40c5fc12b56d4cf56d4c06244070189109c0224407),(leaf 3 0x35db53)⟩),(leaf 3 0x34db53)⟩),(leaf 25 0x716501f38a200f856668656e686000020b812a16d4ce16d4c0024407)⟩),(leaf 57 0x694481f34a240f85b4b865bcb86000020b96b6e19666e196e6e18005084e001422396bee1966ee196eee18005104e001442396dae196fae18004904e00124238000082e002112b81285ed4cd5ed4c0400017)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k58 : CertifiedGoal nine := ⟨g58,(fork 0x4402007 ⟨(fork 0x4402017 ⟨(fork 0x4422007 ⟨(fork 0x400017 ⟨(fork 0x4422017 ⟨(leaf 39 0x3775d3081858ff40c2c0f812b5d74c4220007081477c04acd5d33cd5d30081005c4022007),(leaf 37 0x666ba66e6ba62271859bf45038b1be5bbac65b6ac65beac6032100b80c8400e4903491be12b4d74cf4d74c06040170181001c0204017)⟩),(leaf 3 0x3a15d3)⟩),(fork 0x4420007 ⟨(fork 0x400017 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 3 0x3d5dd3),(fork 0xd5dd3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x40237 ⟨(leaf 39 0xb75b0cb7330cb7730cb6d30cb7d30c06024270180911c26008470980219cb75f0cb7370cb7770cb6d70cb7d70c06420170190801c26404070990109c0040257),(leaf 27 0x2ccd632dcd632200995cb5f58cb3758cb7758c40422371010885cb6d58cb7d58c06420170190801c2640407)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 3 0x375dd3)⟩),(leaf 3 0x335dd3)⟩),(leaf 3 0x35ddd3)⟩),(leaf 3 0x34ddd3)⟩),(leaf 25 0xf38c2c1f9e59207c5b66865be686220101b812a1774ce1774c4420017)⟩),(leaf 37 0x38d2ca07e716501f16bee1966ee196eee19984446e661110b96dae196fae19104402e4411003879a501f1285f74cd5f74c0400017)⟩)⟩),(fork 0x24007 ⟨(fork 0x400017 ⟨(fork 0x24017 ⟨(fork 0x224007 ⟨(leaf 57 0x19a6e99ba6e9892279047d244f206f96b6b196beb184c8080e59ad8659998659b986130042384c010ce5baf865b9b865bbb86132020384c8084e002012b8008046e4d13871be12b5374cf5374c06240170189001c0224017),(leaf 3 0x35cdd3)⟩),(leaf 3 0x34cdd3)⟩),(leaf 25 0x71a5100fce34a201f9c696510b7ce34b2880be59b6865bb686440112b812a1374ce1374c0024017)⟩),(leaf 41 0x694481f34c289213f9a614490b7cd30a201f96b6e19666e196e6e191040c6e441030b96bee1966ee196eee18884846e221210b8440882e1c61241ff1285b74cd5b74c0400017)⟩)⟩),(fork 0x4420007 ⟨(fork 0x400017 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 3 0x3d57d3),(fork 0xd57d3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x40237 ⟨(fork 0x40257 ⟨(leaf 41 0x75446ef82b7d7c3002b7cdc30794340f82b7ddc30990101c2640427),(leaf 41 0x2b6d6c3002b6ccc30793340f82b6dcc30980211c2600867)⟩),(leaf 27 0xaddb58c00addf58c2640407)⟩),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 3 0x3757d3)⟩),(leaf 3 0x3357d3)⟩),(leaf 3 0x35d7d3)⟩),(leaf 3 0x34d7d3)⟩),(leaf 45 0xd30a241f9a61448e17cd30a2470be0056db6860056fb686220012b812a15f4ce15f4c4420017)⟩),(fork 0x400017 ⟨(leaf 3 0x3577d3),(fork 0x177d3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x417 ⟨(leaf 41 0x142c903e02b77dc31854e244f80adb770c54e24807e02b7ddc3220808dc8820217),(leaf 41 0xa1e701f50e2c907e02b76dc32a81c07d85490fe02b6cdc31524803e02b7cdc3220818dc8820617)⟩),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k56 : CertifiedGoal nine := ⟨g56,block_compact (ts:=decode 1 0x4402217) (out:=[g57,g58]) (by decide +kernel) ⟨k57.valid,k58.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k59 : CertifiedGoal nine := ⟨g59,(fork 0x2427 ⟨(fork 0x2407 ⟨(fork 0x22427 ⟨(fork 0x400017 ⟨(fork 0x22407 ⟨(fork 0x222427 ⟨(leaf 55 0x1b6a699130ae7e03458607c15bf8b1812b3534cf3534c02040170081001c2069887c04add4d33b54d30188909c0222407),(leaf 23 0xcdd34cddd34c205943fd02ca03e04ad74d30188109c0220407)⟩),(leaf 41 0x6b69a66669a66e69a61138c2870be59b2c65b62c65be2c6012101b8048402e4903470cbf84ad34d33d34d30181005c06040070081005c0204007)⟩),(leaf 7 0xe8534cf8534c0022407)⟩),(fork 0x20427 ⟨(fork 0x400017 ⟨(leaf 49 0x69b9a66bb9a666b9a66eb9a61220703e5af2c659b2c6002100b96d8b196f8b18048406e012100ba6922707afd320703e12b5734cf5734c06204070188109c02204070088109c0020407),(leaf 25 0x716501f38a200f859648659e486000120b812a1734ce1734c0020407)⟩),(leaf 29 0x694481f34a240f8d30a141f969e61965a61967a618004504e001142381285f34cd5f34c0400017)⟩)⟩),(fork 0x24007 ⟨(fork 0x400017 ⟨(leaf 37 0x1a66699ae66999a6699ba669845038714bf96bcb1812b5334cf5334c06240170189001c02240170089001c0024017),(leaf 21 0x1a48e07cd2891c8f8d30a247157f969d21812a1334ce1334c0024017)⟩),(leaf 21 0x612401f30920723e30b247142f969e6181285b34cd5b34c0400017)⟩)⟩),(fork 0x20427 ⟨(fork 0x400017 ⟨(leaf 47 0x1a6b699aeb6999ab699bab69840d1a6f83260607c15bbcb1812b55b4cf55b4c06204070188109c02204070088109c0020407),(leaf 31 0x1849007cc248181f8c248181f8015b9d218d2c903e12a15b4ce15b4c0020407)⟩),(leaf 31 0x1640e07cb20703e2c8180f8015b9e6181285db4cd5db4c0400017)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k55 : CertifiedGoal nine := ⟨g55,block_compact (ts:=decode 1 0x4400237) (out:=[g56,g59]) (by decide +kernel) ⟨k56.valid,k59.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k60 : CertifiedGoal nine := ⟨g60,(fork 0x4400237 ⟨(fork 0x4420217 ⟨(fork 0x400017 ⟨(fork 0x4420237 ⟨(fork 0x4020217 ⟨(fork 0x4020237 ⟨(leaf 31 0x1e7143fc04ab74530e1c447e79c50e0fc3ce34a1be79438ff12bb514c4220217),(leaf 35 0xced14cf30447e798223f1e6081fd03c4004f812acd14c3ce28407e79851023df40f38c10afa079200df20511d7c4af34530080101c0200427)⟩),(leaf 23 0x32dc5333dc533ce2c9219f9c49022bf1c49021bf38920407e04ab5c531088001c4020017)⟩),(leaf 43 0xd3b14ccb314ccf314cf30487e798243f1e61421bf40f2c502ff812ad314d03cc1c67be7983894fd03c7145f9e60e20bf40f38c16ffa079c28df04af4c530180101c06004270080101c0200427)⟩),(leaf 33 0x1651038817cb2881c40be59440e205f217e430c2c6006f9840a3fc4ae845300c08003e12be114c4420237)⟩),(fork 0x4420007 ⟨(fork 0x400017 ⟨(leaf 49 0x696ca669eca665aca667aca681630a219f40614407e40d2c613ef967ab1812ad594c45020614cfa281a40c17d140d2050be89030a0fc12bd594c42200171088001c40200171008001c4420017),(leaf 37 0x616490205f30b248102f893b10cb3b10c09542ca6616490205f30b248102f98590203f309206102f96f8b19a61628df34c2c663e68c2a1f12b8594c4420017)⟩),(fork 0x400017 ⟨(leaf 3 0x353e53),(fork 0x13e53 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 41 0x2460a07c0af4ed0caa4718dfc58d143f82bcb343002bcf3430008211c0020867),(leaf 27 0x2489807d220403e910201f02b53f432489a603f2a91a07d544d1fe0ad2dd0c4420427),closed,closed,closed⟩)⟩)))⟩)⟩)⟩),(fork 0x20427 ⟨(fork 0x400017 ⟨(fork 0x20407 ⟨(leaf 55 0x69e4a665a4a667a4a6798201f3cc28457e03058607c15b72b1812ad494cf30403e798201f0f307101fa078600df04af52530188101c06204270088101c0220427),(leaf 3 0x34b253)⟩),(leaf 57 0x1651038a269f2ca2071445fe02a38807c82b2e843025509299651038a269f2ca2071445fe59438a205f08a058e233f447100fa84061fca205940fc567c2c661618037c614386127f12b8494c0020407)⟩),(leaf 33 0x51238c289a7ca247185117f8a2471440be59c9865a798659698659e98600104138004108e002012b81284e94cd4e94c0400017)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k54 : CertifiedGoal nine := ⟨g54,block_compact (ts:=decode 1 0x4017) (out:=[g55,g60]) (by decide +kernel) ⟨k55.valid,k60.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k61 : CertifiedGoal nine := ⟨g61,(fork 0x4017 ⟨(fork 0x4402007 ⟨(fork 0x4402017 ⟨(fork 0x4422007 ⟨(fork 0x400017 ⟨(fork 0x4422017 ⟨(fork 0x4022007 ⟨(fork 0x4022017 ⟨(leaf 19 0x12b755cced55cc4222007),(fork 0x204007 ⟨(fork 0x204017 ⟨(leaf 3 0x3cd573),(fork 0xcd573 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 57 0x7103c0fa0adf5d8c00adf358c00aded58c1c24303e0adfd58c4042237101008dc4040217),closed,closed,closed,closed⟩)⟩)))⟩),(leaf 3 0x36d573)⟩)⟩),(leaf 23 0xcdd5ccddd5cc3ce280f9e5123fcf28903e04ad75731088001c4020017)⟩),(fork 0x204007 ⟨(leaf 57 0x199ab99b9ab99034b255f859aec65baec6012100b9666b196e6b18440480e59bac65bbac6012100b96dab196fab18848446e212110b8808046e202010b844d2faf92b4d5ccf4d5cc06040170181001c0204017),(leaf 3 0x35b573)⟩)⟩),(leaf 7 0xe855ccf855cc4422017)⟩),(fork 0x4420007 ⟨(fork 0x400017 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 3 0x3d5d73),(leaf 57 0x5aeec659aec65baec6012100b8048400e5adac6599ac65b9ac611012038440484e5afac659bac65bbac6012100b8048400e5b6ac65beac6212111b8848442e202011b8808042e04ad5d73)⟩),(leaf 3 0x375d73)⟩),(leaf 3 0x335d73)⟩),(leaf 3 0x35dd73)⟩),(leaf 3 0x34dd73)⟩),(leaf 49 0xd24703e34c28907e59ad865bad86220101b96666196e6618440482e59b9865bb986220101b96da6196fa61910044ae440111b9100046e440010b812a175cce175cc4420017)⟩),(fork 0x400017 ⟨(leaf 3 0x357d73),(leaf 57 0x309200f85aed8659ad865bad86441100b9104400e5ad9865999865b998600112138004488e5af98659b9865bb986441100b9104400e5b69865be986661111b9984442e440012b9100046e04a17d73)⟩)⟩)⟩),(fork 0x24007 ⟨(fork 0x400017 ⟨(leaf 45 0x699ae66b9ae6669ae66e9ae640f34623e16bbb196b6b196beb18808046e202010b844d2faf92b535ccf535cc06240170189001c02240170089001c0024017),(leaf 29 0x61640c0fcc2c92065be30b248182f96bb6196b66196be619100046e440010b812a135cce135cc0024017)⟩),(leaf 29 0x590381f2ca207196f9651038c9fcb288181f96bb6196b66196be61910004ae440011b81285b5ccd5b5cc0400017)⟩)⟩),(fork 0x4420007 ⟨(fork 0x400017 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 3 0x3d5773),(leaf 57 0x1056eeec60d22581f056edac60056efac6202011b8808042e04ad5773)⟩),(leaf 3 0x375773)⟩),(leaf 3 0x335773)⟩),(leaf 3 0x35d773)⟩),(leaf 3 0x34d773)⟩),(fork 0x4420017 ⟨(leaf 3 0x385773),(fork 0x85773 (leaf 58 0x59440e285f1651038a17c0ddf5cc82b776c3002b76cc3002b77cc3220008dc8800217025))⟩)⟩),(fork 0x400017 ⟨(leaf 3 0x357773),(fork 0x17773 (leaf 58 0x1438c07c51238a0fc0ddb5cc82b776c324692383f55448707e02b76cc32438c07d224703e02b77cc32200095c8800237025))⟩)⟩)⟩),(fork 0x4420007 ⟨(fork 0x400017 ⟨(fork 0x4420017 ⟨(fork 0x4020007 ⟨(fork 0x4020017 ⟨(fork 0x4220007 ⟨(fork 0x4220017 ⟨(leaf 15 0x1c58807ce34403e1e7004fc78d57c4af5173),(leaf 57 0xe34b101f9c592209f38d2c407e1540f281f8415bcbb1985513ca0be015bd2b18b227940fcc92181f056fcac6222012b8888046e04ab5173)⟩),(leaf 3 0x33d173)⟩),(leaf 3 0x32d173)⟩),(leaf 3 0x34f173)⟩),(leaf 3 0x34b173)⟩),(fork 0x4420017 ⟨(leaf 57 0xa2471840be28918407e288a0617f7c896381f54718407e4159cbb1aaa161fc0159d2b1a858e07d218403e48b1c0faa3861fc159f2b18458046e116010b965004fc5923047fcb24303e4ae1173),(leaf 57 0xa2471840be51238c206bfca2471840be0896281f546100f905672d86005674986122c503e0567c986440011b9100042e04aa1173)⟩)⟩),(fork 0x400017 ⟨(leaf 3 0x353973),(fork 0x13973 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 55 0xb65b0cb5db0cb35b0cb75b0c88200172208001c22400372da4c32de4c32200095cb5b30cb3330cb7330c00204270008111cb5f30cb3730cb7730c88200172208001cb6d30cb7d30ccc202373308085c8800257089000dc8800237),closed,closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k53 : CertifiedGoal nine := ⟨g53,block_compact (ts:=decode 1 0x4400217) (out:=[g54,g61]) (by decide +kernel) ⟨k54.valid,k61.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k64 : CertifiedGoal nine := ⟨g64,(fork 0x4402217 ⟨(fork 0x40017 ⟨(fork 0x4402237 ⟨(fork 0x4422217 ⟨(fork 0x400017 ⟨(fork 0x4422237 ⟨(leaf 35 0x3335531e595dfcf2caefe012b4d54c02004070012b3554c4022237),(leaf 23 0xd3354ccd354c79357cf26af804ad4d530180101c0200407)⟩),(leaf 43 0x3685533cc283f9e6128fcf3090fe81e48027c40e2c81be12b2154cf2154c00204070008109ce2ca0fe79c59447cf38a1fe7165120fc04ad85533b05531118885c4422237)⟩),(leaf 23 0x3217533617533481f9f8d207055f804ac17531118801c4422017)⟩),(fork 0x20427 ⟨(leaf 55 0x3213533613531e6144abf3cc28937e40f24013e81c58a37c12b04d4cf04d4c00604070018109c002040735335334d3533353531e4d5f3c9abe3c9180fa0612283f04ad53530188101c02204070008101c0400017),(leaf 3 0x305b53)⟩)⟩),(fork 0x400017 ⟨(fork 0x4402237 ⟨(fork 0x4002217 ⟨(leaf 55 0x3ce2c917e716323f38b183f9c58c1fce2c603e782001f04a5b1533cc191f9e60c8fcf30647e81e70cd7d03c6004f812a4c54ce4c54c02004070080109c1e7143fc04a971533a51531080885c4002237),(leaf 47 0xd28818df8702001f04a4d9531c696303f38b286a7e38b28607e782001f04a5d9533ce2c9219f9c49032bf3ce2c9219f9c49031bf38920607e04a959531080801c4002017)⟩),(fork 0x200427 ⟨(leaf 51 0x694323f34a183f8e346004f9c08007c1293254c38b286a7e1e50807c1297254cf30687e798343f3cc1a1f903c6004f812a5254ce5254c06004070180109c0200407),(leaf 15 0x1859240d6fcc2460fe69858c27cc24603e682001f34b040f84a56953)⟩)⟩),(leaf 7 0xe8054cf8054c4402237)⟩)⟩),(fork 0x4402007 ⟨(fork 0x40017 ⟨(fork 0x4402017 ⟨(fork 0x4422007 ⟨(leaf 55 0x3215d33615d340d2c3fa079a59467d034b285fbe81a5946fd1305101f889e281f12b0574cf0574c44620171118801c44220173535d334d5d33355d3081477c04ad55d31088805c40220171108805c0400017),(leaf 3 0x305dd3)⟩),(leaf 7 0xc1374cd5374c0400017)⟩),(fork 0x400017 ⟨(fork 0x4402017 ⟨(fork 0x4002007 ⟨(leaf 51 0x38d2c707e1c59239bf3ce1c013e04a4c5d31e718383f1e61639bf01297174d03cd1c1fa079a383f40d2c713e81a58e6fd1305101f812a5174ce5174c42020171080801c4002017),(leaf 15 0xd28703e69448e2fc702001f04a565d3)⟩),(leaf 33 0x18592383f085b58c85f58c2e044072856c3284cc3285cc30980211c2600867018108dc341000f84a525d3)⟩),(leaf 23 0xc2c92070be616490385f2493432c9343012a0174ce0174c4402017)⟩)⟩),(fork 0x40017 ⟨(leaf 7 0xc15f4cd55f4c0400017),(fork 0x400017 ⟨(fork 0x517d3 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x4200237 ⟨(fork 0x4200257 ⟨(leaf 53 0xadf5f0cb75f0c8002007002b7cdc32dcdc32300885c00adf770cb7770c80020070280101c0a00427),(leaf 53 0xadb5b0cb35b0c4802427002b6ccc32cccc31200909c00adb730cb3730c48024270980211c2600867)⟩),(leaf 35 0xa14381f00addb58cb5b58c8c02217002b77d632d7d632000801c0a00407)⟩),closed,closed,closed,closed⟩)⟩))),(leaf 37 0x59440e305f2c81c607e4b6686526686440111b8015bd9a196d9a19100402e30a180f84a017d3)⟩)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k65 : CertifiedGoal nine := ⟨g65,(fork 0x2427 ⟨(fork 0x40017 ⟨(fork 0x2407 ⟨(fork 0x22427 ⟨(leaf 55 0xc8534cd8534c798512afd03ce25af9e61449bf40f24013e81c58637c12b0534cf0534c00624070018909c00224073534d334d4d33354d31e4d5f1e49df3c9180fa0612183f04ad54d30188901c02224070008901c0400017),(leaf 3 0x305cd3)⟩),(leaf 7 0xc1334cd5334c0400017)⟩),(fork 0x400017 ⟨(fork 0x2407 ⟨(fork 0x202427 ⟨(leaf 51 0x34a180f9a51034bf38d3066be69440c6fce346004f9c08007c1293134ce2c603e1c59431bf1e08007c1297134cf30603e79850cafc79850c6fd03c6004f812a5134ce5134c06024070180909c0202407),(leaf 15 0x309180f9848c07c61240c2fc682001f04a564d3)⟩),(leaf 17 0x590301f085e58c301000f84a524d3)⟩),(leaf 33 0xb207181f9651038c22ff02a38c07c82b29243012a0134ce0134c0002407)⟩)⟩),(fork 0x40017 ⟨(leaf 7 0xc15b4cd55b4c0400017),(fork 0x400017 ⟨(leaf 31 0x50e323f0a1c6141f88a0301f015bbcb196bcb18040504e582001f04a516d3),(leaf 35 0x50e30a0fca1c6141f892c90c151c603e415b59219659218000504e2c9140f84a016d3)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k63 : CertifiedGoal nine := ⟨g63,block_compact (ts:=decode 1 0x4400237) (out:=[g64,g65]) (by decide +kernel) ⟨k64.valid,k65.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k66 : CertifiedGoal nine := ⟨g66,(fork 0x4402007 ⟨(fork 0x40017 ⟨(fork 0x4402017 ⟨(fork 0x4422007 ⟨(leaf 55 0xc855ccd855cce2c90fe71649027ce34b201f9c59241bf3ce20013e0f34b27e4ac15733c15731118805c44620071108805cd4d5ccd355cccd55cc388abe71077c04ad55731088805c40220171108805c0400017),(leaf 3 0x305d73)⟩),(leaf 7 0xc135ccd535cc0400017)⟩),(fork 0x400017 ⟨(fork 0x4402017 ⟨(fork 0x4002007 ⟨(leaf 51 0x30b24507e30b24507e61238a6fcd305004f9a08007c129315cc34c140f9a51229bf1c08007c129715cce34b141f9c592289f38d2c507e71648a6fcf385004f812a515cce515cc42020171080801c4002017),(leaf 15 0x590281f0602001f04a56573)⟩),(leaf 25 0x1448e283f085dd8c85b58c85f58c46042371181085c2c1000f84a52573)⟩),(fork 0x4402017 ⟨(leaf 3 0x380573),(fork 0x80573 (fork 1 (fork 1 ⟨closed,(leaf 57 0xa2471850be51238c286bfca2471850be1330b03ea8c281f20ac95b0c2430a07d618503e415926618486140fac30a07c82b25cc3220008dc880021701)⟩)))⟩)⟩)⟩),(fork 0x40017 ⟨(leaf 7 0xc15dccd55dcc0400017),(fork 0x400017 ⟨(fork 0x51773 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(leaf 55 0xa8c281f20adddd8cb5dd8c80020071244503e02b76d632d6d630100909c00addf58cb5f58c8002007208008dc8200217),closed,closed,closed,closed⟩)⟩))),(fork 0x1773 (fork 1 (fork 1 ⟨closed,(fork 1 ⟨closed,closed,closed,closed,closed,(fork 0x8800217 ⟨(leaf 39 0x90c281f1056d9986599986440100b8486140f882b6dcc32cdcc32200805c8800237),(leaf 19 0x2281630a17d118503ea8c281f20adb5b0cb35b0c8802017)⟩),(leaf 11 0x24d6c324ccc324dcc3220008dc8800217),closed,closed,closed⟩)⟩)))⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k62 : CertifiedGoal nine := ⟨g62,block_compact (ts:=decode 1 0x4400217) (out:=[g63,g66]) (by decide +kernel) ⟨k63.valid,k66.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k67 : CertifiedGoal nine := ⟨g67,(fork 0x4400217 ⟨(fork 0x4017 ⟨(fork 0x4400237 ⟨(fork 0x4402217 ⟨(fork 0x40017 ⟨(leaf 27 0x34135334855333055338d287114f9c694391f1c694203f012b4154c4462237110888dc4402237),(leaf 55 0x32015336015338d2c81c2f9c59240f8fc012b0054cf0054c44062371101885c44022373149533131533251533881d1f83ce2c407e04ac5153108088dc4002237110088dc0400017)⟩),(leaf 3 0x3005d3)⟩),(leaf 11 0x3004d33144d30100005cd0534c0040017)⟩),(fork 0x40017 ⟨(fork 0x4400237 ⟨(fork 0x4420217 ⟨(fork 0x400017 ⟨(fork 0x4420237 ⟨(leaf 47 0x38d289159f9a2888fc69448a27df1c08007c1294d14cf38b28567e79c5942a9f0f38a14483e04a4d4533ce2c8154f83ce2c507e04a95453108808dc4020237),(leaf 15 0xd30920667e612308afcd30b11af9849030867c682001f04a54c53)⟩),(leaf 51 0x34c2c8128f9a61020057c341000f84a4845338d2894be71a51247c694490205f01296114ce34b248136f9c5924098fc012a4114ce4114c44602371118085c4420237)⟩),(leaf 15 0xa1c6055f8582001f04a41653)⟩),(leaf 31 0x1438a237f2ca247128f8b2871002be582001f04a41253285111f942888fcb28911af942881fca1c5101f9608007c1295494c0400017)⟩),(fork 0x400017 ⟨(fork 0x4400237 ⟨(fork 0x4000217 ⟨(leaf 51 0xc2c91440be61238a263f1a61628947cd3051002be682001f04a1305338d2894be1c6923fcd2891440be04a1705338d2c5102f9c5922898fc012a1414ce1414c42002371080085c4000237),(leaf 15 0x59038a263f0b2071440be602001f04a15853)⟩),(leaf 15 0x2891c5102f9430a239f1651228947cb2851002be582001f04a14853)⟩),(leaf 31 0x51238c288bfc00ac8010c012a0014ce0014c4400237)⟩)⟩)⟩),(fork 0x4017 ⟨(leaf 11 0x3005733145730100005cd055cc0040017),(fork 0x40017 ⟨(leaf 31 0x48c2881dbf24614417e28918400af9408007c28814307e4a411731230a2078fc91440fe48a207f1408007c129545cc0400017),(fork 0x400017 ⟨(leaf 15 0x918511cf9230a20767c918511cf8a2451002be502001f04a14173),(leaf 49 0x90130c2030a203f50614407e41580b618015902619602619100046e440010b804a00173)⟩)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k68 : CertifiedGoal nine := ⟨g68,(leaf 15 0xc0014cc1414c04000173104530010005cd0054c0004017)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k32 : CertifiedGoal nine := ⟨g32,block_compact (ts:=decode 1 0x1) (out:=[g33,g34,g35,g36,g37,g38,g53,g62,g67,g68]) (by decide +kernel) ⟨k33.valid,k34.valid,k35.valid,k36.valid,k37.valid,k38.valid,k53.valid,k62.valid,k67.valid,k68.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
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

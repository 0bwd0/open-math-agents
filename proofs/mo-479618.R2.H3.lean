import OMAReductions.R_mo_479618_R2

/-!
# Expected mass of the randomized Pascal triangle

For every bias from 41/200 through 1, a three-cell potential grows by a
factor of at least 10001/10000 in expectation at every generation. The proof
below checks the 24 possible parent orders and the four Bernstein coefficients
of each local drift bound, using rational supporting slopes on subdivided cones.
Source https://mathoverflow.net/questions/479618
Credit @Oceanswave
-/


namespace PascalRowUpdate
open OMA.S_mo_479618 DriftBoundary

theorem combine_left (h : Bool) (x : ℕ) : combine h 0 x = x := by
  cases h <;> simp [combine,Nat.dist]
theorem combine_right (h : Bool) (x : ℕ) : combine h x 0 = x := by
  cases h <;> simp [combine,Nat.dist]


theorem sum_three (f : (Fin 3 → Bool) → ℝ) :
    ∑ e, f e = f ![false,false,false]+f ![false,false,true]+f ![false,true,false]+
      f ![false,true,true]+f ![true,false,false]+f ![true,false,true]+f ![true,true,false]+
      f ![true,true,true] := by
  classical
  rw [show (Finset.univ : Finset (Fin 3 → Bool)) = {![false,false,false],![false,false,true],
    ![false,true,false],![false,true,true],![true,false,false],![true,false,true],
    ![true,true,false],![true,true,true]} by decide]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
  ring


/-- Extend a finite row to all integer columns. Each step then has the same
two-parent formula everywhere, and summing any shifted copy recovers the row mass. -/
theorem padded_rows :
    ∃ entry : (ℕ × ℕ → Bool) → ℕ → ℤ → ℕ,
      (∀ c n j, entry c n j = if 0 ≤ j then (row c n).getD j.toNat 0 else 0) ∧
      (∀ c n j, entry c (n+1) j = combine (c (n+1,j.natAbs)) (entry c n (j-1)) (entry c n j)) ∧
      (∀ c (n k N : ℕ), k+n < N → ∑ j ∈ Finset.range N, entry c n ((j:ℤ)-k) = (row c n).sum) := by
  let entry (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) : ℕ :=
    if 0 ≤ j then (row c n).getD j.toNat 0 else 0
  have entry_nat (c : ℕ × ℕ → Bool) (n j : ℕ) :
      entry c n (j : ℤ) = (row c n).getD j 0 := by simp [entry]

  have entry_above (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) (hj : (n : ℤ) < j) :
      entry c n j = 0 := by
    simp [entry,show 0 ≤ j by omega,List.getD_eq_getElem?_getD,List.getElem?_eq_none
      (show (row c n).length ≤ j.toNat by rw [row_length]; omega)]
  have entry_succ (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) :
      entry c (n+1) j = combine (c (n+1,j.natAbs)) (entry c n (j-1)) (entry c n j) := by
    by_cases hj : j < 0
    · simp only [entry,if_neg (show ¬ 0 ≤ j by omega),if_neg (show ¬ 0 ≤ j-1 by omega),combine_left]
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
    cases k with
    | zero =>
      rw [entry_nat,entry_nat,left_edge,left_edge]
      simp [entry,combine_left]
    | succ k =>
      rw [show (↑(k+1) : ℤ)-1 = (k : ℤ) by omega,entry_nat,entry_nat,entry_nat]
      by_cases hk : k < n
      · rw [List.getD_eq_getElem _ _ (by rw [row_length]; omega)]
        simp only [row,List.getElem_ofFn,show ¬ (k+1=0 ∨ k+1=n+1) by omega,if_false,
          Nat.add_one_sub_one,Int.natAbs_natCast]
      · by_cases he : k = n
        · subst k
          rw [right_edge,right_edge,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [row_length])]
          simp [combine_right]
        · have he₁ : (row c (n+1)).length ≤ k+1 := by rw [row_length]; omega
          have he₂ : (row c n).length ≤ k := by rw [row_length]; omega
          simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none he₁,List.getElem?_eq_none he₂,
            List.getElem?_eq_none (Nat.le_succ_of_le he₂),combine_left]
  have entry_sum (c : ℕ × ℕ → Bool) (n k N : ℕ) (hs : k+n < N) :
      ∑ j ∈ Finset.range N, entry c n ((j:ℤ)-k) = (row c n).sum := by
    let l := row c n
    have hl : l.length = n+1 := row_length _ _
    have hN : N = k+(n+1)+(N-(k+(n+1))) := by omega
    rw [hN,Finset.sum_range_add,Finset.sum_range_add]
    have hpre : ∑ j ∈ Finset.range k, entry c n ((j:ℤ)-k) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have := Finset.mem_range.mp hj
      simp only [entry,if_neg (show ¬ 0 ≤ (j:ℤ)-k by omega)]
    have hpost : ∑ j ∈ Finset.range (N-(k+(n+1))),
        entry c n ((↑(k+(n+1)+j):ℤ)-k) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      apply entry_above
      omega
    rw [hpre,hpost,zero_add,add_zero]
    simp only [Nat.cast_add,add_sub_cancel_left,entry_nat]
    change ∑ j ∈ Finset.range (n+1), l.getD j 0 = l.sum
    rw [← hl,← Fin.sum_univ_eq_sum_range,← Fin.sum_ofFn]
    have he : List.ofFn (fun j : Fin l.length => l.getD j 0) = l := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp [List.getD_eq_getElem _ _ hj]
    rw [he]
  exact ⟨entry,fun _ _ _ => rfl,entry_succ,entry_sum⟩

end PascalRowUpdate

namespace PascalSupport

abbrev Four := Fin 4 → ℤ

def dot (t A : Four) : ℤ := ∑ j, t j*A j

theorem dot_le {a b t : Four} (ht : ∀ j, 0 ≤ t j) (h : ∀ j, a j ≤ b j) : dot t a ≤ dot t b :=
  Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (ht j))

end PascalSupport


namespace PascalMasks

open PascalSupport

def level (k : ℕ) : Four := fun j => if j.val ≤ k then 1 else 0

def gap (a b : ℕ) : Four :=
  if b ≤ a then level a-level b else level b-level a

def headBit (mask j : ℕ) : Bool := (mask / (2^(2-j))) % 2 = 1

def gate (h : Bool) (a b : ℤ) := if h then a+b else |a-b|

def gateVec (h : Bool) (a b : ℕ) : Four := if h then level a+level b else gap a b

theorem dot_add (a b t : Four) : dot t (a+b) = dot t a + dot t b := by
  simp [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem dot_sub (a b t : Four) : dot t (a-b) = dot t a - dot t b := by
  simp [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
theorem dot_level_mono (t : Four) (ht : ∀ j, 0 ≤ t j) {a b : ℕ} (h : a ≤ b) :
    dot t (level a) ≤ dot t (level b) := by
  apply dot_le ht
  intro j
  simp only [level]
  split <;> split <;> omega

theorem dot_gap (a b : ℕ) (t : Four) (ht : ∀ j, 0 ≤ t j) :
    dot t (gap a b) = abs (dot t (level a)-dot t (level b)) := by
  unfold gap
  split
  · rename_i h
    rw [dot_sub,abs_of_nonneg (sub_nonneg.mpr (dot_level_mono t ht h))]
  · rename_i h
    rw [dot_sub,abs_of_nonpos (sub_nonpos.mpr (dot_level_mono t ht (le_of_not_ge h)))]
    ring

theorem dot_gate (h : Bool) (a b : ℕ) (t : Four) (ht : ∀ j, 0 ≤ t j) :
    dot t (gateVec h a b) = gate h (dot t (level a)) (dot t (level b)) := by
  cases h <;> simp [gateVec,gate,dot_add,dot_gap,ht]

end PascalMasks


namespace PascalData

def ranks : ℕ → Fin 4 → ℕ
  | 0 => ![0,1,2,3]
  | 1 => ![0,1,3,2]
  | 2 => ![0,2,1,3]
  | 3 => ![0,2,3,1]
  | 4 => ![0,3,1,2]
  | 5 => ![0,3,2,1]
  | 6 => ![1,0,2,3]
  | 7 => ![1,0,3,2]
  | 8 => ![1,2,0,3]
  | 9 => ![1,2,3,0]
  | 10 => ![1,3,0,2]
  | 11 => ![1,3,2,0]
  | 12 => ![2,0,1,3]
  | 13 => ![2,0,3,1]
  | 14 => ![2,1,0,3]
  | 15 => ![2,1,3,0]
  | 16 => ![2,3,0,1]
  | 17 => ![2,3,1,0]
  | 18 => ![3,0,1,2]
  | 19 => ![3,0,2,1]
  | 20 => ![3,1,0,2]
  | 21 => ![3,1,2,0]
  | 22 => ![3,2,0,1]
  | 23 => ![3,2,1,0]
  | _ => ![0,1,2,3]

end PascalData


namespace PascalOrder

open PascalSupport PascalMasks PascalData

set_option maxHeartbeats 3000000 in
theorem ordered (x : Fin 4 → ℤ) (hx : ∀ j, 0 ≤ x j) :
    ∃ (idx : Fin 24) (T : Four), (∀ j, 0 ≤ T j) ∧ ∀ j, dot T (level (ranks idx j)) = x j := by
  have ha := hx 0
  have hb := hx 1
  have hc := hx 2
  have hd := hx 3
  rcases le_total (x 0) (x 1) with h01 | h10
  · rcases le_total (x 2) (x 3) with h23 | h32
    · rcases le_total (x 0) (x 2) with h02 | h20
      · rcases le_total (x 1) (x 2) with h12 | h21
        · refine ⟨0, ![x 0,x 1-x 0,x 2-x 1,x 3-x 2], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 0)*1+(x 1-x 0)*0+(x 2-x 1)*0+(x 3-x 2)*0 = x 0; ring
            · change (x 0)*1+(x 1-x 0)*1+(x 2-x 1)*0+(x 3-x 2)*0 = x 1; ring
            · change (x 0)*1+(x 1-x 0)*1+(x 2-x 1)*1+(x 3-x 2)*0 = x 2; ring
            · change (x 0)*1+(x 1-x 0)*1+(x 2-x 1)*1+(x 3-x 2)*1 = x 3; ring
        · rcases le_total (x 1) (x 3) with h13 | h31
          · refine ⟨2, ![x 0,x 2-x 0,x 1-x 2,x 3-x 1], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 0)*1+(x 2-x 0)*0+(x 1-x 2)*0+(x 3-x 1)*0 = x 0; ring
              · change (x 0)*1+(x 2-x 0)*1+(x 1-x 2)*1+(x 3-x 1)*0 = x 1; ring
              · change (x 0)*1+(x 2-x 0)*1+(x 1-x 2)*0+(x 3-x 1)*0 = x 2; ring
              · change (x 0)*1+(x 2-x 0)*1+(x 1-x 2)*1+(x 3-x 1)*1 = x 3; ring
          · refine ⟨4, ![x 0,x 2-x 0,x 3-x 2,x 1-x 3], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 0)*1+(x 2-x 0)*0+(x 3-x 2)*0+(x 1-x 3)*0 = x 0; ring
              · change (x 0)*1+(x 2-x 0)*1+(x 3-x 2)*1+(x 1-x 3)*1 = x 1; ring
              · change (x 0)*1+(x 2-x 0)*1+(x 3-x 2)*0+(x 1-x 3)*0 = x 2; ring
              · change (x 0)*1+(x 2-x 0)*1+(x 3-x 2)*1+(x 1-x 3)*0 = x 3; ring
      · rcases le_total (x 0) (x 3) with h03 | h30
        · rcases le_total (x 1) (x 3) with h13 | h31
          · refine ⟨8, ![x 2,x 0-x 2,x 1-x 0,x 3-x 1], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 2)*1+(x 0-x 2)*1+(x 1-x 0)*0+(x 3-x 1)*0 = x 0; ring
              · change (x 2)*1+(x 0-x 2)*1+(x 1-x 0)*1+(x 3-x 1)*0 = x 1; ring
              · change (x 2)*1+(x 0-x 2)*0+(x 1-x 0)*0+(x 3-x 1)*0 = x 2; ring
              · change (x 2)*1+(x 0-x 2)*1+(x 1-x 0)*1+(x 3-x 1)*1 = x 3; ring
          · refine ⟨10, ![x 2,x 0-x 2,x 3-x 0,x 1-x 3], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 2)*1+(x 0-x 2)*1+(x 3-x 0)*0+(x 1-x 3)*0 = x 0; ring
              · change (x 2)*1+(x 0-x 2)*1+(x 3-x 0)*1+(x 1-x 3)*1 = x 1; ring
              · change (x 2)*1+(x 0-x 2)*0+(x 3-x 0)*0+(x 1-x 3)*0 = x 2; ring
              · change (x 2)*1+(x 0-x 2)*1+(x 3-x 0)*1+(x 1-x 3)*0 = x 3; ring
        · refine ⟨16, ![x 2,x 3-x 2,x 0-x 3,x 1-x 0], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 2)*1+(x 3-x 2)*1+(x 0-x 3)*1+(x 1-x 0)*0 = x 0; ring
            · change (x 2)*1+(x 3-x 2)*1+(x 0-x 3)*1+(x 1-x 0)*1 = x 1; ring
            · change (x 2)*1+(x 3-x 2)*0+(x 0-x 3)*0+(x 1-x 0)*0 = x 2; ring
            · change (x 2)*1+(x 3-x 2)*1+(x 0-x 3)*0+(x 1-x 0)*0 = x 3; ring
    · rcases le_total (x 0) (x 3) with h03 | h30
      · rcases le_total (x 1) (x 2) with h12 | h21
        · rcases le_total (x 1) (x 3) with h13 | h31
          · refine ⟨1, ![x 0,x 1-x 0,x 3-x 1,x 2-x 3], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 0)*1+(x 1-x 0)*0+(x 3-x 1)*0+(x 2-x 3)*0 = x 0; ring
              · change (x 0)*1+(x 1-x 0)*1+(x 3-x 1)*0+(x 2-x 3)*0 = x 1; ring
              · change (x 0)*1+(x 1-x 0)*1+(x 3-x 1)*1+(x 2-x 3)*1 = x 2; ring
              · change (x 0)*1+(x 1-x 0)*1+(x 3-x 1)*1+(x 2-x 3)*0 = x 3; ring
          · refine ⟨3, ![x 0,x 3-x 0,x 1-x 3,x 2-x 1], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 0)*1+(x 3-x 0)*0+(x 1-x 3)*0+(x 2-x 1)*0 = x 0; ring
              · change (x 0)*1+(x 3-x 0)*1+(x 1-x 3)*1+(x 2-x 1)*0 = x 1; ring
              · change (x 0)*1+(x 3-x 0)*1+(x 1-x 3)*1+(x 2-x 1)*1 = x 2; ring
              · change (x 0)*1+(x 3-x 0)*1+(x 1-x 3)*0+(x 2-x 1)*0 = x 3; ring
        · refine ⟨5, ![x 0,x 3-x 0,x 2-x 3,x 1-x 2], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 0)*1+(x 3-x 0)*0+(x 2-x 3)*0+(x 1-x 2)*0 = x 0; ring
            · change (x 0)*1+(x 3-x 0)*1+(x 2-x 3)*1+(x 1-x 2)*1 = x 1; ring
            · change (x 0)*1+(x 3-x 0)*1+(x 2-x 3)*1+(x 1-x 2)*0 = x 2; ring
            · change (x 0)*1+(x 3-x 0)*1+(x 2-x 3)*0+(x 1-x 2)*0 = x 3; ring
      · rcases le_total (x 0) (x 2) with h02 | h20
        · rcases le_total (x 1) (x 2) with h12 | h21
          · refine ⟨9, ![x 3,x 0-x 3,x 1-x 0,x 2-x 1], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 3)*1+(x 0-x 3)*1+(x 1-x 0)*0+(x 2-x 1)*0 = x 0; ring
              · change (x 3)*1+(x 0-x 3)*1+(x 1-x 0)*1+(x 2-x 1)*0 = x 1; ring
              · change (x 3)*1+(x 0-x 3)*1+(x 1-x 0)*1+(x 2-x 1)*1 = x 2; ring
              · change (x 3)*1+(x 0-x 3)*0+(x 1-x 0)*0+(x 2-x 1)*0 = x 3; ring
          · refine ⟨11, ![x 3,x 0-x 3,x 2-x 0,x 1-x 2], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 3)*1+(x 0-x 3)*1+(x 2-x 0)*0+(x 1-x 2)*0 = x 0; ring
              · change (x 3)*1+(x 0-x 3)*1+(x 2-x 0)*1+(x 1-x 2)*1 = x 1; ring
              · change (x 3)*1+(x 0-x 3)*1+(x 2-x 0)*1+(x 1-x 2)*0 = x 2; ring
              · change (x 3)*1+(x 0-x 3)*0+(x 2-x 0)*0+(x 1-x 2)*0 = x 3; ring
        · refine ⟨17, ![x 3,x 2-x 3,x 0-x 2,x 1-x 0], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 3)*1+(x 2-x 3)*1+(x 0-x 2)*1+(x 1-x 0)*0 = x 0; ring
            · change (x 3)*1+(x 2-x 3)*1+(x 0-x 2)*1+(x 1-x 0)*1 = x 1; ring
            · change (x 3)*1+(x 2-x 3)*1+(x 0-x 2)*0+(x 1-x 0)*0 = x 2; ring
            · change (x 3)*1+(x 2-x 3)*0+(x 0-x 2)*0+(x 1-x 0)*0 = x 3; ring
  · rcases le_total (x 2) (x 3) with h23 | h32
    · rcases le_total (x 0) (x 3) with h03 | h30
      · rcases le_total (x 0) (x 2) with h02 | h20
        · refine ⟨6, ![x 1,x 0-x 1,x 2-x 0,x 3-x 2], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 1)*1+(x 0-x 1)*1+(x 2-x 0)*0+(x 3-x 2)*0 = x 0; ring
            · change (x 1)*1+(x 0-x 1)*0+(x 2-x 0)*0+(x 3-x 2)*0 = x 1; ring
            · change (x 1)*1+(x 0-x 1)*1+(x 2-x 0)*1+(x 3-x 2)*0 = x 2; ring
            · change (x 1)*1+(x 0-x 1)*1+(x 2-x 0)*1+(x 3-x 2)*1 = x 3; ring
        · rcases le_total (x 1) (x 2) with h12 | h21
          · refine ⟨12, ![x 1,x 2-x 1,x 0-x 2,x 3-x 0], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 1)*1+(x 2-x 1)*1+(x 0-x 2)*1+(x 3-x 0)*0 = x 0; ring
              · change (x 1)*1+(x 2-x 1)*0+(x 0-x 2)*0+(x 3-x 0)*0 = x 1; ring
              · change (x 1)*1+(x 2-x 1)*1+(x 0-x 2)*0+(x 3-x 0)*0 = x 2; ring
              · change (x 1)*1+(x 2-x 1)*1+(x 0-x 2)*1+(x 3-x 0)*1 = x 3; ring
          · refine ⟨14, ![x 2,x 1-x 2,x 0-x 1,x 3-x 0], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 2)*1+(x 1-x 2)*1+(x 0-x 1)*1+(x 3-x 0)*0 = x 0; ring
              · change (x 2)*1+(x 1-x 2)*1+(x 0-x 1)*0+(x 3-x 0)*0 = x 1; ring
              · change (x 2)*1+(x 1-x 2)*0+(x 0-x 1)*0+(x 3-x 0)*0 = x 2; ring
              · change (x 2)*1+(x 1-x 2)*1+(x 0-x 1)*1+(x 3-x 0)*1 = x 3; ring
      · rcases le_total (x 1) (x 2) with h12 | h21
        · refine ⟨18, ![x 1,x 2-x 1,x 3-x 2,x 0-x 3], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 1)*1+(x 2-x 1)*1+(x 3-x 2)*1+(x 0-x 3)*1 = x 0; ring
            · change (x 1)*1+(x 2-x 1)*0+(x 3-x 2)*0+(x 0-x 3)*0 = x 1; ring
            · change (x 1)*1+(x 2-x 1)*1+(x 3-x 2)*0+(x 0-x 3)*0 = x 2; ring
            · change (x 1)*1+(x 2-x 1)*1+(x 3-x 2)*1+(x 0-x 3)*0 = x 3; ring
        · rcases le_total (x 1) (x 3) with h13 | h31
          · refine ⟨20, ![x 2,x 1-x 2,x 3-x 1,x 0-x 3], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 2)*1+(x 1-x 2)*1+(x 3-x 1)*1+(x 0-x 3)*1 = x 0; ring
              · change (x 2)*1+(x 1-x 2)*1+(x 3-x 1)*0+(x 0-x 3)*0 = x 1; ring
              · change (x 2)*1+(x 1-x 2)*0+(x 3-x 1)*0+(x 0-x 3)*0 = x 2; ring
              · change (x 2)*1+(x 1-x 2)*1+(x 3-x 1)*1+(x 0-x 3)*0 = x 3; ring
          · refine ⟨22, ![x 2,x 3-x 2,x 1-x 3,x 0-x 1], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 2)*1+(x 3-x 2)*1+(x 1-x 3)*1+(x 0-x 1)*1 = x 0; ring
              · change (x 2)*1+(x 3-x 2)*1+(x 1-x 3)*1+(x 0-x 1)*0 = x 1; ring
              · change (x 2)*1+(x 3-x 2)*0+(x 1-x 3)*0+(x 0-x 1)*0 = x 2; ring
              · change (x 2)*1+(x 3-x 2)*1+(x 1-x 3)*0+(x 0-x 1)*0 = x 3; ring
    · rcases le_total (x 0) (x 2) with h02 | h20
      · rcases le_total (x 0) (x 3) with h03 | h30
        · refine ⟨7, ![x 1,x 0-x 1,x 3-x 0,x 2-x 3], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 1)*1+(x 0-x 1)*1+(x 3-x 0)*0+(x 2-x 3)*0 = x 0; ring
            · change (x 1)*1+(x 0-x 1)*0+(x 3-x 0)*0+(x 2-x 3)*0 = x 1; ring
            · change (x 1)*1+(x 0-x 1)*1+(x 3-x 0)*1+(x 2-x 3)*1 = x 2; ring
            · change (x 1)*1+(x 0-x 1)*1+(x 3-x 0)*1+(x 2-x 3)*0 = x 3; ring
        · rcases le_total (x 1) (x 3) with h13 | h31
          · refine ⟨13, ![x 1,x 3-x 1,x 0-x 3,x 2-x 0], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 1)*1+(x 3-x 1)*1+(x 0-x 3)*1+(x 2-x 0)*0 = x 0; ring
              · change (x 1)*1+(x 3-x 1)*0+(x 0-x 3)*0+(x 2-x 0)*0 = x 1; ring
              · change (x 1)*1+(x 3-x 1)*1+(x 0-x 3)*1+(x 2-x 0)*1 = x 2; ring
              · change (x 1)*1+(x 3-x 1)*1+(x 0-x 3)*0+(x 2-x 0)*0 = x 3; ring
          · refine ⟨15, ![x 3,x 1-x 3,x 0-x 1,x 2-x 0], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 3)*1+(x 1-x 3)*1+(x 0-x 1)*1+(x 2-x 0)*0 = x 0; ring
              · change (x 3)*1+(x 1-x 3)*1+(x 0-x 1)*0+(x 2-x 0)*0 = x 1; ring
              · change (x 3)*1+(x 1-x 3)*1+(x 0-x 1)*1+(x 2-x 0)*1 = x 2; ring
              · change (x 3)*1+(x 1-x 3)*0+(x 0-x 1)*0+(x 2-x 0)*0 = x 3; ring
      · rcases le_total (x 1) (x 2) with h12 | h21
        · rcases le_total (x 1) (x 3) with h13 | h31
          · refine ⟨19, ![x 1,x 3-x 1,x 2-x 3,x 0-x 2], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 1)*1+(x 3-x 1)*1+(x 2-x 3)*1+(x 0-x 2)*1 = x 0; ring
              · change (x 1)*1+(x 3-x 1)*0+(x 2-x 3)*0+(x 0-x 2)*0 = x 1; ring
              · change (x 1)*1+(x 3-x 1)*1+(x 2-x 3)*1+(x 0-x 2)*0 = x 2; ring
              · change (x 1)*1+(x 3-x 1)*1+(x 2-x 3)*0+(x 0-x 2)*0 = x 3; ring
          · refine ⟨21, ![x 3,x 1-x 3,x 2-x 1,x 0-x 2], ?_, ?_⟩
            · intro i; fin_cases i <;> simp <;> omega
            · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
              · change (x 3)*1+(x 1-x 3)*1+(x 2-x 1)*1+(x 0-x 2)*1 = x 0; ring
              · change (x 3)*1+(x 1-x 3)*1+(x 2-x 1)*0+(x 0-x 2)*0 = x 1; ring
              · change (x 3)*1+(x 1-x 3)*1+(x 2-x 1)*1+(x 0-x 2)*0 = x 2; ring
              · change (x 3)*1+(x 1-x 3)*0+(x 2-x 1)*0+(x 0-x 2)*0 = x 3; ring
        · refine ⟨23, ![x 3,x 2-x 3,x 1-x 2,x 0-x 1], ?_, ?_⟩
          · intro i; fin_cases i <;> simp <;> omega
          · intro j; fin_cases j <;> simp only [dot,Fin.sum_univ_four]
            · change (x 3)*1+(x 2-x 3)*1+(x 1-x 2)*1+(x 0-x 1)*1 = x 0; ring
            · change (x 3)*1+(x 2-x 3)*1+(x 1-x 2)*1+(x 0-x 1)*0 = x 1; ring
            · change (x 3)*1+(x 2-x 3)*1+(x 1-x 2)*0+(x 0-x 1)*0 = x 2; ring
            · change (x 3)*1+(x 2-x 3)*0+(x 1-x 2)*0+(x 0-x 1)*0 = x 3; ring

end PascalOrder


namespace PascalBias

open PascalSupport PascalMasks OMA.S_mo_479618

def mix (t : ℝ) (i : Fin 4) : ℝ :=
  (Nat.choose 3 i : ℝ)*t^i.val*(1-t)^(3-i.val)

def outcome (p : ℝ) (mask : ℕ) : ℝ :=
  (if headBit mask 0 then p else 1-p)*(if headBit mask 1 then p else 1-p)*
    (if headBit mask 2 then p else 1-p)

theorem mix_total (t : ℝ) : ∑ i : Fin 4, mix t i = 1 := by
  norm_num [mix,Fin.sum_univ_four,Nat.choose] <;> ring

theorem gate_nat (b : Bool) (x y : ℕ) : gate b x y = (combine b x y : ℤ) := by
  cases b
  · simp only [gate,combine,Bool.false_eq_true,↓reduceIte,Nat.dist]
    by_cases h : x ≤ y
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (by omega)]
      ring
    · have h' := le_of_not_ge h
      rw [Nat.sub_eq_zero_of_le h',add_zero,Nat.cast_sub h',abs_of_nonneg (by omega)]
  · simp [gate,combine]

theorem cube_eq (p : ℝ) (f : Bool → Bool → Bool → ℝ) :
    (∑ m : Fin 8, outcome p m * f (headBit m 0) (headBit m 1) (headBit m 2)) =
    ∑ v : Fin 3 → Bool, (∏ i, if v i then p else 1-p)*f (v 0) (v 1) (v 2) := by
  rw [PascalRowUpdate.sum_three]
  have hh (x y : Bool) : Matrix.vecHead (Matrix.vecTail ![x,y]) = y := rfl
  have last (a b c : Bool) : ![a,b,c] (2:Fin 3) = c := rfl
  norm_num [Fin.sum_univ_succ,Fin.prod_univ_three,headBit,outcome,last,hh]
  <;> ring

end PascalBias


namespace PascalFlux

open OMA.S_mo_479618

def cell (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) : ℕ :=
  if 0 ≤ j then (row c n).getD j.toNat 0 else 0

theorem padded : (∀ c n j, cell c (n+1) j =
    combine (c (n+1,j.natAbs)) (cell c n (j-1)) (cell c n j)) ∧
    (∀ c (n k N : ℕ), k+n < N →
      ∑ j ∈ Finset.range N, cell c n ((j:ℤ)-k) = (row c n).sum) := by
  obtain ⟨e,he,hr,hs⟩ := PascalRowUpdate.padded_rows
  have hid : e = cell := funext₂ (fun c n => funext (he c n))
  subst e
  exact ⟨hr,hs⟩

theorem cell_neg (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) (h : j < 0) : cell c n j = 0 := by
  simp only [cell,if_neg (not_le.mpr h)]

theorem cell_above (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) (hj : (n:ℤ) < j) : cell c n j = 0 := by
  simp [cell,show 0 ≤ j by omega,List.getD_eq_getElem?_getD,List.getElem?_eq_none
    (show (row c n).length ≤ j.toNat by rw [DriftBoundary.row_length]; omega)]

def ticket (n : ℕ) (j : ℤ) : ℕ := if j < 0 then n+6+j.natAbs else j.toNat

theorem ticket_succ (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) :
    cell c (n+1) j = combine (c (n+1,ticket n j)) (cell c n (j-1)) (cell c n j) := by
  rw [padded.1]
  by_cases h : j<0
  · rw [cell_neg _ _ _ h,cell_neg _ _ _ (by omega),PascalRowUpdate.combine_left,
      PascalRowUpdate.combine_left]
  · have he : j.natAbs = j.toNat := by omega
    simp [ticket,h,he]

end PascalFlux


namespace PascalExpectation

open OMA.S_mo_479618 DriftBoundary PascalFiniteLaw PascalRowUpdate PascalFlux MeasureTheory ProbabilityTheory

abbrev Hist (n : ℕ) := Fin (n+1) × Fin (n+1)
def loc {n : ℕ} (j : Hist n) : ℕ × ℕ := (j.1.val,j.2.val)
def extend {n : ℕ} (e : Hist n → Bool) (i : ℕ × ℕ) : Bool :=
  if h : i.1 ≤ n ∧ i.2 ≤ n then e (⟨i.1,by omega⟩,⟨i.2,by omega⟩) else false

theorem hist_id (c : ℕ × ℕ → Bool) (n : ℕ) :
    row (extend (n:=n) (fun i => c (loc i))) n = row c n := by
  apply row_agrees
  intro i j hi _ hj
  simp [extend,loc,hi,show j ≤ n by omega]

theorem cell_id (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) :
    cell (extend (n:=n) (fun i => c (loc i))) n j = cell c n j := by
  simp only [cell,hist_id]

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool)

theorem row_test (hm : ∀ i, Measurable (C i)) (n : ℕ) (f : (ℤ → ℕ) → ℝ) :
    Integrable (fun ω => f (cell (fun i => C i ω) n)) μ := by
  let H (ω : Ω) (j : Hist n) := C (loc j) ω
  let F (e : Hist n → Bool) := f (cell (extend e) n)
  have hH : Measurable H := measurable_pi_lambda _ (fun j => hm _)
  have hF : Integrable F (μ.map H) := .of_finite
  apply (hF.comp_aemeasurable hH.aemeasurable).congr
  exact .of_forall (fun ω => congrArg f (funext (cell_id (fun i => C i ω) n)))

end PascalExpectation


namespace PascalFinish

open OMA.S_mo_479618 DriftBoundary PascalFiniteLaw PascalRowUpdate PascalFlux PascalExpectation MeasureTheory ProbabilityTheory Filter

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool)

theorem mass_test (hm : ∀ i, Measurable (C i)) (n : ℕ) :
    Integrable (fun ω => ((row (fun i => C i ω) n).sum : ℝ)) μ := by
  apply (row_test μ C hm n (fun x => (∑ j ∈ Finset.range (n+1), (x j : ℝ)))).congr
  refine .of_forall fun ω => ?_
  have h := padded.2 (fun i => C i ω) n 0 (n+1) (by omega)
  simpa using congrArg ((↑) : ℕ → ℝ) h

end PascalFinish


/-! Integer certificates for piecewise linear inequalities on four-dimensional cones. -/
namespace PascalCone
abbrev IVec := Fin 4 → ℤ
abbrev RVec := Fin 4 → ℝ
abbrev Rays := Fin 4 → IVec
abbrev Term := ℤ × IVec

def dot (a b : IVec) : ℤ := a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3

theorem dot_eq_sum (a b : IVec) : dot a b = ∑ j, a j*b j := by
  simp only [dot,Fin.sum_univ_four]
noncomputable def value (a : IVec) (x : RVec) : ℝ := ∑ j, (a j : ℝ) * x j
noncomputable def mix (V : Rays) (t : RVec) : RVec := fun k => ∑ j, t j * (V j k : ℝ)

theorem value_mix (h : IVec) (V : Rays) (t : RVec) :
    value h (mix V t) = ∑ j, t j * (dot h (V j) : ℝ) := by
  simp only [value,mix,dot_eq_sum,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable def termsValue (fs : List Term) (x : RVec) : ℝ :=
  (fs.map (fun f => (f.1 : ℝ) * |value f.2 x|)).sum

def denominator : ℤ := 65536

def lowerTerm (w s d : ℤ) : ℤ := if w ≤ 0 then denominator*w*|d| else w*s*d

theorem term_bound (w s : ℤ) (hs : |s| ≤ denominator) (h : IVec)
    (V : Rays) (t : RVec) (ht : ∀ j, 0 ≤ t j) :
    (∑ j, t j * (lowerTerm w s (dot h (V j)) : ℝ)) ≤
      (denominator : ℝ) * w * |value h (mix V t)| := by
  have hD : (0:ℝ) ≤ denominator := by norm_num [denominator]
  have hs' : |(s:ℝ)| ≤ denominator := by exact_mod_cast hs
  rw [value_mix]
  by_cases hw : w ≤ 0
  · simp only [lowerTerm,if_pos hw,Int.cast_mul,Int.cast_abs]
    have htriangle : |∑ j, t j * (dot h (V j):ℝ)| ≤ ∑ j, t j * |(dot h (V j):ℝ)| := by
      simpa only [abs_mul,abs_of_nonneg (ht _)] using
        (Finset.abs_sum_le_sum_abs (fun j => t j * (dot h (V j):ℝ)) Finset.univ)
    have hn : (denominator:ℝ) * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD (by exact_mod_cast hw)
    calc
      _ = ((denominator:ℝ)*w)*(∑ j, t j * |(dot h (V j):ℝ)|) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
      _ ≤ _ := mul_le_mul_of_nonpos_left htriangle hn
  · simp only [lowerTerm,if_neg hw,Int.cast_mul]
    have hw' : 0 ≤ (w:ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hw))
    let x := ∑ j, t j * (dot h (V j):ℝ)
    have hx : (s:ℝ)*x ≤ (denominator:ℝ)*|x| := calc
      _ ≤ |(s:ℝ)*x| := le_abs_self _
      _ = |(s:ℝ)| * |x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hs' (abs_nonneg _)
    calc
      _ = (w:ℝ) * ((s:ℝ)*x) := by
        simp only [x,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
      _ ≤ _ := by simpa only [x,mul_left_comm,mul_assoc,mul_comm] using mul_le_mul_of_nonneg_left hx hw'

def bounds (fs : List Term) (slopes : List ℤ) (v : IVec) : ℤ :=
  match fs with
  | [] => 0
  | (w,h)::rest => lowerTerm w (slopes.headD 0) (dot h v) + bounds rest slopes.tail v

theorem bounds_sound (fs : List Term) (slopes : List ℤ) (hs : ∀ s ∈ slopes, |s| ≤ denominator)
    (V : Rays) (t : RVec) (ht : ∀ j, 0 ≤ t j) :
    (∑ j, t j * (bounds fs slopes (V j) : ℝ)) ≤ (denominator:ℝ)*termsValue fs (mix V t) := by
  induction fs generalizing slopes with
  | nil => simp [bounds, termsValue]
  | cons f fs ih =>
    rcases f with ⟨w,h⟩
    have hh : |slopes.headD 0| ≤ denominator := by
      cases slopes with
      | nil => decide
      | cons s ss => exact hs s (by simp)
    have htail : ∀ s ∈ slopes.tail, |s| ≤ denominator := by
      intro s hmem
      exact hs s (List.mem_of_mem_tail hmem)
    simp only [bounds,Int.cast_add,mul_add,Finset.sum_add_distrib]
    unfold termsValue
    simp only [List.map_cons,List.sum_cons,mul_add]
    have h := add_le_add (term_bound w _ hh h V t ht) (ih _ htail)
    simpa only [termsValue,mul_assoc] using h

theorem leaf_sound (linear : IVec) (fs : List Term) (slopes : List ℤ)
    (hs : ∀ s ∈ slopes, |s| ≤ denominator) (V : Rays)
    (hv : ∀ j, 0 ≤ denominator * dot linear (V j) + bounds fs slopes (V j))
    (t : RVec) (ht : ∀ j, 0 ≤ t j) :
    0 ≤ value linear (mix V t) + termsValue fs (mix V t) := by
  have h := Finset.sum_nonneg (s:=Finset.univ) fun (j : Fin 4) _ =>
    mul_nonneg (ht j) (show (0:ℝ) ≤ (denominator:ℝ)*dot linear (V j) + bounds fs slopes (V j) by exact_mod_cast hv j)
  simp only [mul_add,Finset.sum_add_distrib] at h
  have hl : (∑ j, t j * ((denominator:ℝ)*dot linear (V j))) =
      (denominator:ℝ)*value linear (mix V t) := by
    rw [value_mix,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [hl] at h
  have hb := bounds_sound fs slopes hs V t ht
  norm_num [denominator] at h hb
  linarith


/-- The narrow side of an edge cut, expressed in the new ray generators. -/
theorem replace_ray (V : Rays) (i j : Fin 4) (hij : i ≠ j) (v : IVec)
    (a b g : ℤ) (ha : 0 < a) (hg : 0 < g)
    (hv : ∀ k, g*v k = a*V i k + b*V j k)
    (t : RVec) (ht : ∀ k, 0 ≤ t k) (side : t i * b ≤ t j * a) :
    ∃ u : RVec, (∀ k, 0 ≤ u k) ∧ mix V t = mix (Function.update V i v) u := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  let u : RVec := fun k => if k=i then t i*g/a else if k=j then t j - t i*b/a else t k
  refine ⟨u,?_,?_⟩
  · intro k
    dsimp only [u]
    split_ifs
    · exact div_nonneg (mul_nonneg (ht _) hg'.le) ha'.le
    · exact sub_nonneg.mpr ((div_le_iff₀ ha').mpr side)
    · exact ht _
  · funext k
    have term (l : Fin 4) :
        u l * ((Function.update V i v l k : ℤ):ℝ) =
        t l * (V l k:ℝ) +
          (if l=i then t i*g/a * (v k:ℝ) - t i * (V i k:ℝ) else 0) -
          (if l=j then t i*b/a * (V j k:ℝ) else 0) := by
      by_cases hi : l=i
      · subst l
        simp [u,hij]
      by_cases hj : l=j
      · subst l
        simp [u,hi]
        ring
      · simp [u,hi,hj]
    simp only [mix,term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    have rel : (g:ℝ)*v k = (a:ℝ)*V i k + (b:ℝ)*V j k := by exact_mod_cast hv k
    field_simp [ha'.ne']
    linear_combination -t i * rel

/-- Unpack common slopes from two-bit tags, with explicit values for tag 3. -/
def unpack : ℕ → ℕ → List ℤ → List ℤ
  | 0, _, _ => []
  | n+1, tags, extra =>
      match tags%4 with
      | 0 => 0 :: unpack n (tags/4) extra
      | 1 => denominator :: unpack n (tags/4) extra
      | 2 => (-denominator) :: unpack n (tags/4) extra
      | _ => extra.headD 0 :: unpack n (tags/4) extra.tail

inductive Tree where
  | leaf (slopes : List ℤ)
  | split (i j : Fin 4) (v : IVec) (a b g : ℤ) (left right : Tree)

def valid (linear : IVec) (fs : List Term) (V : Rays) : Tree → Bool
  | .leaf slopes => slopes.all (fun s => decide (|s| ≤ denominator)) &&
      decide (∀ j, 0 ≤ denominator * dot linear (V j) + bounds fs slopes (V j))
  | .split i j v a b g l r =>
      decide (i ≠ j ∧ 0 < a ∧ 0 < b ∧ 0 < g ∧ ∀ k, g*v k = a*V i k + b*V j k) &&
        valid linear fs (Function.update V i v) l && valid linear fs (Function.update V j v) r

theorem valid_sound (linear : IVec) (fs : List Term) (T : Tree) (V : Rays)
    (ok : valid linear fs V T = true) (t : RVec) (ht : ∀ j, 0 ≤ t j) :
    0 ≤ value linear (mix V t) + termsValue fs (mix V t) := by
  induction T generalizing V t with
  | leaf slopes =>
    simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact leaf_sound linear fs slopes ok.1 V ok.2 t ht
  | split i j v a b g l r ihl ihr =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hij,ha,hb,hg,hv⟩,hl⟩,hr⟩ := ok
    rcases le_total (t i * (b:ℝ)) (t j * (a:ℝ)) with h|h
    · obtain ⟨u,hu,he⟩ := replace_ray V i j hij v a b g ha hg hv t ht h
      rw [he]
      exact ihl _ hl u hu
    · obtain ⟨u,hu,he⟩ := replace_ray V j i hij.symm v b a g hb hg
        (fun k => (hv k).trans (add_comm _ _)) t ht h
      rw [he]
      exact ihr _ hr u hu

def axes : Rays := fun i k => if i=k then 1 else 0

theorem orthant (linear : IVec) (fs : List Term) (T : Tree)
    (h : valid linear fs axes T = true) (x : RVec) (hx : ∀ j, 0 ≤ x j) :
    0 ≤ value linear x + termsValue fs x := by
  have he : mix axes x = x := by
    funext k
    simp [mix,axes,mul_ite]
  simpa only [he] using valid_sound linear fs T axes h x hx


def Good (linear : IVec) (fs : List Term) (V : Rays) : Prop :=
  ∀ (x : RVec), (∀ j, 0 ≤ x j) → 0 ≤ value linear (mix V x) + termsValue fs (mix V x)

def Matches (V L R : Rays) (i j : Fin 4) (v : IVec) (a b g : ℤ) : Prop :=
  i ≠ j ∧ 0<a ∧ 0<b ∧ 0<g ∧ (∀ k, g*v k = a*V i k + b*V j k) ∧
    (∀ k h, L k h = Function.update V i v k h) ∧ (∀ k h, R k h = Function.update V j v k h)

instance (V L R : Rays) (i j : Fin 4) (v : IVec) (a b g : ℤ) :
    Decidable (Matches V L R i j v a b g) := by unfold Matches; infer_instance

theorem join (linear : IVec) (fs : List Term) (V L R : Rays) (i j : Fin 4) (v : IVec) (a b g : ℤ)
    (geom : Matches V L R i j v a b g) (hl : Good linear fs L) (hr : Good linear fs R) :
    Good linear fs V := by
  obtain ⟨hij,ha,hb,hg,hv,hL,hR⟩ := geom
  have el : L = Function.update V i v := funext fun k => funext (hL k)
  have er : R = Function.update V j v := funext fun k => funext (hR k)
  subst L; subst R
  intro t ht
  rcases le_total (t i * (b:ℝ)) (t j * (a:ℝ)) with h|h
  · obtain ⟨u,hu,he⟩ := replace_ray V i j hij v a b g ha hg hv t ht h
    rw [he]
    exact hl u hu
  · obtain ⟨u,hu,he⟩ := replace_ray V j i hij.symm v b a g hb hg (fun k => (hv k).trans (add_comm _ _)) t ht h
    rw [he]
    exact hr u hu


end PascalCone


namespace PascalForms
open PascalCone

structure Form where
  linear : IVec
  terms : List Term

noncomputable def eval (f : Form) (x : RVec) := value f.linear x + termsValue f.terms x

def plus (a b : IVec) : IVec := fun k => a k+b k
def times (c : ℤ) (v : IVec) : IVec := fun k => c*v k
def zero : IVec := fun _ => 0

theorem eval_plus (a b : IVec) (x : RVec) : value (plus a b) x = value a x + value b x := by
  simp [value,plus,add_mul,Finset.sum_add_distrib]

theorem eval_times (c : ℤ) (v : IVec) (x : RVec) : value (times c v) x = (c:ℝ)*value v x := by
  simp [value,times,Finset.mul_sum,mul_assoc]

theorem eval_nonneg (a : IVec) (x : RVec) (ha : ∀ j, 0 ≤ a j) (hx : ∀ j, 0 ≤ x j) :
    0 ≤ value a x := Finset.sum_nonneg (fun j _ => mul_nonneg (by exact_mod_cast ha j) (hx j))

theorem eval_nonpos (a : IVec) (x : RVec) (ha : ∀ j, a j ≤ 0) (hx : ∀ j, 0 ≤ x j) :
    value a x ≤ 0 := Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha j) (hx j))

def formAdd (f g : Form) : Form := ⟨plus f.linear g.linear, f.terms ++ g.terms⟩
def formScale (c : ℤ) (f : Form) : Form :=
  ⟨times c f.linear, f.terms.map fun (w,v) => (c*w,v)⟩

theorem eval_add (f g : Form) (x : RVec) : eval (formAdd f g) x = eval f x + eval g x := by
  simp [eval,formAdd,eval_plus,termsValue]
  ring

theorem eval_scale (c : ℤ) (f : Form) (x : RVec) : eval (formScale c f) x = (c:ℝ)*eval f x := by
  have h (fs : List Term) :
      termsValue (fs.map (fun a => (c*a.1,a.2))) x = (c:ℝ)*termsValue fs x := by
    induction fs with
    | nil => simp [termsValue]
    | cons f fs ih =>
      simp only [List.map_cons,termsValue,List.sum_cons,Int.cast_mul] at ih ⊢
      rw [ih]
      ring
  simp only [eval,formScale,eval_times,mul_add]
  congr 1
  exact h f.terms

/-- Explain each absolute form either by its sign on the orthant or by a signed
    integer multiple of a member of the reduced list. -/
inductive Source where
  | positive | negative | multiple (index : Nat) (factor : ℤ)

def routes (raw : List Term) (norms : Array IVec) (wires : List Source) :
    Option (IVec × List (Nat × ℤ)) :=
  match raw,wires with
  | [],[] => some (zero,[])
  | (w,v)::rs,wire::ws => do
    let (lin,out) ← routes rs norms ws
    match wire with
    | .positive =>
      if ∀ j, 0 ≤ v j then some (plus (times w v) lin,out) else none
    | .negative =>
      if ∀ j, v j ≤ 0 then some (plus (times (-w) v) lin,out) else none
    | .multiple i m =>
      if i < norms.size ∧ ∀ j, v j=m*(norms[i]?.getD zero) j then
        some (lin,(i,w*|m|)::out)
      else none
  | _,_ => none

noncomputable def routed (ns : Array IVec) (ls : List (Nat × ℤ)) (x : RVec) : ℝ :=
  (ls.map fun (i,w) => (w:ℝ)*|value (ns[i]?.getD zero) x|).sum

theorem routes_sound (raw : List Term) (norms : Array IVec) (wires : List Source)
    (lin : IVec) (ls : List (Nat × ℤ)) (hr : routes raw norms wires = some (lin,ls))
    (x : RVec) (hx : ∀ j, 0 ≤ x j) :
    termsValue raw x = value lin x + routed norms ls x := by
  induction raw generalizing wires lin ls with
  | nil =>
    cases wires <;> simp [routes] at hr
    obtain ⟨rfl,rfl⟩ := hr
    simp [termsValue,routed,value,zero]
  | cons f rs ih =>
    obtain ⟨w,v⟩ := f
    cases wires with
    | nil => simp [routes] at hr
    | cons wire ws =>
      cases hh : routes rs norms ws with
      | none => simp [routes,hh] at hr
      | some pair =>
        obtain ⟨l,y⟩ := pair
        have eq := ih ws l y hh
        cases wire with
        | positive =>
          by_cases hsign : ∀ j, 0 ≤ v j
          · simp [routes,hh,hsign] at hr
            obtain ⟨rfl,rfl⟩ := hr
            simp only [termsValue,List.map_cons,List.sum_cons] at eq ⊢
            rw [eq,eval_plus,eval_times,abs_of_nonneg (eval_nonneg v x hsign hx)]
            ring
          · simp [routes,hh,hsign] at hr
        | negative =>
          by_cases hsign : ∀ j, v j ≤ 0
          · simp [routes,hh,hsign] at hr
            obtain ⟨rfl,rfl⟩ := hr
            simp only [termsValue,List.map_cons,List.sum_cons] at eq ⊢
            rw [eq,eval_plus,eval_times,abs_of_nonpos (eval_nonpos v x hsign hx)]
            push_cast
            ring
          · simp [routes,hh,hsign] at hr
        | multiple i m =>
          by_cases hv : i < norms.size ∧ ∀ j, v j=m*(norms[i]?.getD zero) j
          · simp [routes,hh,hv] at hr
            obtain ⟨rfl,rfl⟩ := hr
            have ev : v = times m (norms[i]?.getD zero) := funext hv.2
            simp only [termsValue,List.map_cons,List.sum_cons] at eq ⊢
            rw [eq,ev,eval_times,abs_mul]
            simp only [routed,List.map_cons,List.sum_cons,Int.cast_mul,Int.cast_abs]
            ring
          · simp [routes,hh,hv] at hr


def coefficient (i : ℕ) (ls : List (Nat × ℤ)) : ℤ :=
  (ls.map fun term => if term.1=i then term.2 else 0).sum

def packed (ns : Array IVec) (ls : List (Nat × ℤ)) : List Term :=
  List.ofFn fun (i : Fin ns.size) => (coefficient i ls, ns[i.val])

theorem aggregate (ns : Array IVec) (ls : List (Nat × ℤ)) (x : RVec) :
    routed ns ls x = termsValue (packed ns ls) x := by
  have expand : termsValue (packed ns ls) x =
      ∑ i : Fin ns.size, (coefficient i ls:ℝ)*|value (ns[i.val]) x| := by
    simp [termsValue,packed,List.map_ofFn,Function.comp_def,Fin.sum_ofFn]
  rw [expand]
  clear expand
  induction ls with
  | nil => simp [routed,coefficient]
  | cons head tail ih =>
    rcases head with ⟨k,w⟩
    have hh (i : Fin ns.size) : coefficient i ((k,w)::tail) =
        (if k=i.val then w else 0) + coefficient i tail := by simp [coefficient]
    simp only [routed,List.map_cons,List.sum_cons] at ih ⊢
    simp only [hh,Int.cast_add,add_mul,Finset.sum_add_distrib,← ih,add_left_inj]
    by_cases hk : k < ns.size
    · let j : Fin ns.size := ⟨k,hk⟩
      rw [Finset.sum_eq_single j]
      · simp [j,hk]
      · intro i _ hij
        have hne : k ≠ i.val := by intro h; exact hij (Fin.ext h.symm)
        simp [hne]
      · simp
    · have hn : ∀ i : Fin ns.size, k ≠ i.val := by intro i he; exact hk (he ▸ i.isLt)
      simp [hk,hn,value,zero]

def clean (fs : List Term) := fs.filter fun f => f.1 ≠ 0

theorem clean_eval (fs : List Term) (x : RVec) : termsValue (clean fs) x = termsValue fs x := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    rcases f with ⟨w,h⟩
    by_cases hw : w=0
    · subst w; simpa [clean,termsValue] using ih
    · simp [clean,hw,termsValue] at ih ⊢
      exact ih

def sameTerms (a b : List Term) : Bool :=
  match a,b with
  | [],[] => true
  | (w,v)::l,(c,h)::r => decide (w=c ∧ ∀ j, v j=h j) && sameTerms l r
  | _,_ => false

theorem same_sound (a b : List Term) (h : sameTerms a b = true) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [sameTerms]
  | cons f xs ih =>
    cases b with
    | nil => simp [sameTerms] at h
    | cons g ys =>
      cases f; cases g
      simp only [sameTerms,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨rfl,h⟩,tail⟩ := h
      rw [funext h,ih _ tail]

def compresses (raw target : Form) (ns : Array IVec) (wires : List Source) : Bool :=
  match routes raw.terms ns wires with
  | none => false
  | some (lin,ls) => decide (∀ k, plus raw.linear lin k = target.linear k) &&
      sameTerms (clean (packed ns ls)) target.terms

theorem compresses_sound (raw target : Form) (ns : Array IVec) (wires : List Source)
    (ok : compresses raw target ns wires = true) (x : RVec) (hx : ∀ j, 0 ≤ x j) :
    eval raw x = eval target x := by
  cases h : routes raw.terms ns wires with
  | none => simp [compresses,h] at ok
  | some pair =>
    obtain ⟨l,y⟩ := pair
    simp only [compresses,h,Bool.and_eq_true,decide_eq_true_eq] at ok
    have hl := funext ok.1
    have hterms := same_sound _ _ ok.2
    unfold eval
    rw [routes_sound _ _ _ _ _ h x hx,aggregate,← clean_eval (packed ns y),hterms,
      ← add_assoc,← eval_plus,hl]

end PascalForms


namespace PascalGrowth205Observable
open PascalCone PascalForms
abbrev Feature := ℤ × ℤ × ℤ × ℤ × ℤ

def features : List Feature := [
  (0,1,-3,0,693),
  (0,1,-1,-45759,0),
  (0,2,-3,-656,0),
  (0,2,-1,0,4195),
  (0,3,-2,0,2070),
  (1,-3,-3,23171,0),
  (1,-3,-1,0,-3973),
  (1,-3,1,10910,0),
  (1,-3,2,992,0),
  (1,-3,3,0,-747),
  (1,-2,-2,2949,0),
  (1,-2,-1,0,-632),
  (1,-2,1,47260,0),
  (1,-2,2,3026,0),
  (1,-2,3,11525,0),
  (1,-1,-3,0,2170),
  (1,0,-3,0,443),
  (1,0,-1,14023,0),
  (1,1,-3,0,27),
  (1,3,-2,9250,0),
  (2,-3,-3,9135,0),
  (2,-3,-2,10348,-2801),
  (2,-3,2,5780,0),
  (2,-1,2,3062,0),
  (2,0,-3,0,-159),
  (2,1,-3,16756,0),
  (2,2,-3,0,-781),
  (2,3,-3,4890,0),
  (3,-2,-3,8132,0),
  (3,-2,3,4979,0),
  (3,-1,-3,3022,0),
  (3,-1,3,4787,0)]

def linear3 (a b c : ℤ) (x y z : IVec) := plus (plus (times a x) (times b y)) (times c z)

def pairTerms (flow : Bool) (x y z : IVec) (feature : Feature) : List Term :=
  let (a,b,c,w,f) := feature
  if (if flow then f else w) = 0 then [] else
  [(if flow then f else w,linear3 a b c x y z),
   (if flow then -f else w,linear3 c b a x y z)]

def observe (flow : Bool) (x y z : IVec) : Form :=
  ⟨if flow then linear3 0 0 0 x y z else linear3 0 0 0 x y z,
    features.flatMap (pairTerms flow x y z)⟩

/-- The three-site potential and transfer, in the integer units of the certificate. -/
noncomputable def observable (flow : Bool) (x y z : ℝ) : ℝ :=
  (if flow then 0 else 0*(x+z)) +
    (features.map fun (a,b,c,w,f) =>
      (if flow then (f:ℝ) else w)*|a*x+b*y+c*z| +
      (if flow then -(f:ℝ) else w)*|c*x+b*y+a*z|).sum

theorem eval_linear3 (a b c : ℤ) (x y z : IVec) (t : RVec) :
    value (linear3 a b c x y z) t = a*value x t + b*value y t + c*value z t := by
  simp only [linear3,eval_plus,eval_times]

theorem eval_observe (flow : Bool) (x y z : IVec) (t : RVec) :
    eval (observe flow x y z) t = observable flow (value x t) (value y t) (value z t) := by
  have term (l : List Feature) : termsValue (l.flatMap (pairTerms flow x y z)) t =
      (l.map fun (a,b,c,w,f) =>
        (if flow then (f:ℝ) else w)*|a*value x t+b*value y t+c*value z t| +
        (if flow then -(f:ℝ) else w)*|c*value x t+b*value y t+a*value z t|).sum := by
    induction l with
    | nil => simp [termsValue]
    | cons h ls ih =>
      obtain ⟨a,b,c,w,f⟩ := h
      cases flow
      · by_cases hw : w=0 <;> simp [termsValue,pairTerms,eval_linear3,hw] at ih ⊢ <;> linarith only [ih]
      · by_cases hf : f=0 <;> simp [termsValue,pairTerms,eval_linear3,hf] at ih ⊢ <;> linarith only [ih]
  simp only [eval,observe,observable,term]
  cases flow <;> simp [eval_linear3] <;> ring

def parent (a b c d : IVec) : Form :=
  formAdd (formAdd (observe false a b c) (formScale 2 (observe true a b c)))
    (formAdd (observe false b c d) (formScale (-2) (observe true b c d)))

noncomputable def parentValue (a b c d : ℝ) : ℝ :=
  observable false a b c + 2*observable true a b c +
    (observable false b c d - 2*observable true b c d)

theorem eval_parent (a b c d : IVec) (x : RVec) :
    eval (parent a b c d) x = parentValue (value a x) (value b x) (value c x) (value d x) := by
  simp only [parent,parentValue,eval_add,eval_scale,eval_observe]
  push_cast
  ring

def weights (i m : ℕ) : ℤ :=
  let k := (m/4)%2 + (m/2)%2 + m%2
  if i ≤ k then ((3*1000^i)/(Nat.choose 3 i) * k.choose i * 205^(k-i)*795^(3-k) : ℕ) else 0

def child (rank : Fin 4 → ℕ) (mask : ℕ) : Form :=
  observe false (PascalMasks.gateVec (PascalMasks.headBit mask 0) (rank 0) (rank 1))
    (PascalMasks.gateVec (PascalMasks.headBit mask 1) (rank 1) (rank 2))
    (PascalMasks.gateVec (PascalMasks.headBit mask 2) (rank 2) (rank 3))

def children (rank : Fin 4 → ℕ) (ctrl : ℕ) : List ℕ → Form
  | [] => ⟨zero,[]⟩
  | m::ms => if weights ctrl m = 0 then children rank ctrl ms else formAdd (formScale (20000*weights ctrl m) (child rank m)) (children rank ctrl ms)

def raw (rank : Fin 4 → ℕ) (ctrl : ℕ) : Form :=
  formAdd (formScale (-30003000000000) (parent (PascalMasks.level (rank 0)) (PascalMasks.level (rank 1))
    (PascalMasks.level (rank 2)) (PascalMasks.level (rank 3))))
    (children rank ctrl (List.range 8))

end PascalGrowth205Observable


namespace PascalGrowth205Bias
open PascalGrowth205Observable PascalForms PascalCone
open PascalMasks PascalBias OMA.S_mo_479618

/-- Each ordered cone and each of the four mixtures has a nonnegative surplus. -/
def Controls : Prop := ∀ (i : Fin 24) (k : Fin 4) (t : RVec), (∀ j, 0 ≤ t j) →
    0 ≤ eval (raw (PascalData.ranks i) k) t

noncomputable def outcomeValue (x : IVec) (m : ℕ) :=
  observable false (gate (headBit m 0) (x 0) (x 1)) (gate (headBit m 1) (x 1) (x 2))
    (gate (headBit m 2) (x 2) (x 3))

theorem cast_value (a t : IVec) :
    value a (fun j => (t j:ℝ)) = (PascalSupport.dot t a : ℝ) := by
  simp only [value,PascalSupport.dot,Int.cast_sum,Int.cast_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem child_eq (rank : Fin 4 → ℕ) (m : ℕ) (t : IVec) (ht : ∀ j, 0 ≤ t j)
    (x : IVec) (hx : ∀ j, PascalSupport.dot t (level (rank j)) = x j) :
    eval (child rank m) (fun j => (t j:ℝ)) = outcomeValue x m := by
  simp only [child,eval_observe,cast_value,dot_gate _ _ _ _ ht,hx,outcomeValue]

theorem children_eq (rank : Fin 4 → ℕ) (k : ℕ) (ms : List ℕ) (t : IVec) (ht : ∀ j, 0 ≤ t j)
    (x : IVec) (hx : ∀ j, PascalSupport.dot t (level (rank j)) = x j) :
    eval (children rank k ms) (fun j => (t j:ℝ)) =
    (ms.map fun m => (20000:ℝ)*weights k m*outcomeValue x m).sum := by
  induction ms with
  | nil => simp [children,eval,zero,value,termsValue]
  | cons m ms ih =>
    by_cases hz : weights k m = 0
    · simp [children,hz,ih]
    · simp only [children,hz,if_false,eval_add,eval_scale,child_eq _ _ _ ht _ hx,ih,
        Int.cast_mul,Int.cast_ofNat,List.map_cons,List.sum_cons]

theorem ctrl_bound (hc : Controls) (x : IVec) (hx : ∀ j, 0 ≤ x j) (k : Fin 4) :
    (30003000000000:ℝ)*parentValue (x 0) (x 1) (x 2) (x 3) ≤
      20000*∑ m : Fin 8, (weights k m:ℝ)*outcomeValue x m := by
  obtain ⟨i,t,ht,he⟩ := PascalOrder.ordered x hx
  have bound := hc i k (fun j => (t j:ℝ)) (fun j => by exact_mod_cast ht j)
  simp only [raw,eval_add,eval_scale,eval_parent,cast_value,he,children_eq _ _ _ t ht x he] at bound
  have convertSum : ((List.range 8).map (fun m => (20000:ℝ)*weights k m*outcomeValue x m)).sum =
      20000*∑ m : Fin 8, (weights k m:ℝ)*outcomeValue x m := by
    have eqsum (g : ℕ → ℝ) (n : ℕ) : ((List.range n).map g).sum = ∑ m ∈ Finset.range n, g m := by
      induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
    rw [eqsum,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [convertSum] at bound
  push_cast at bound
  linarith

theorem mix_weight (t : ℝ) (m : Fin 8) :
    outcome (t+(1-t)*(41/200)) m = ∑ i : Fin 4, PascalBias.mix t i*((weights i m:ℝ)/3000000000) := by
  fin_cases m <;> norm_num [Fin.sum_univ_four,PascalBias.mix,weights,Nat.choose,outcome,headBit] <;> ring

theorem local_gate (hc : Controls) (p : ℝ) (hp : 41/200 ≤ p) (hp' : p ≤ 1) (x : IVec) (hx : ∀ j, 0 ≤ x j) :
    (10001/20000:ℝ)*parentValue (x 0) (x 1) (x 2) (x 3) ≤
      ∑ m : Fin 8, outcome p m * outcomeValue x m := by
  let t := (1000*p-205)/795
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht' : t ≤ 1 := by dsimp [t]; linarith
  have hm (i : Fin 4) : 0 ≤ PascalBias.mix t i := by unfold PascalBias.mix; positivity
  have idp : p = t+(1-t)*(41/200) := by dsimp [t]; ring
  let P := (10001/20000:ℝ)*parentValue (x 0) (x 1) (x 2) (x 3)
  have hb (i : Fin 4) : P ≤ ∑ m : Fin 8, ((weights i m:ℝ)/3000000000)*outcomeValue x m := by
    simp only [P,div_mul_eq_mul_div,← Finset.sum_div]
    linarith only [ctrl_bound hc x hx i]
  calc
    P = ∑ i : Fin 4, PascalBias.mix t i*P := by rw [← Finset.sum_mul,mix_total,one_mul]
    _ ≤ ∑ i : Fin 4, PascalBias.mix t i * ∑ m : Fin 8, ((weights i m:ℝ)/3000000000)*outcomeValue x m :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (hm i))
    _ = _ := by
      simp only [Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm,idp]
      simp only [mix_weight,Finset.sum_mul]

theorem cube (hc : Controls) (p : ℝ) (hp : 41/200 ≤ p) (hp' : p ≤ 1) (a b c d : ℕ) :
    0 ≤ ∑ v : Fin 3 → Bool, (∏ i, if v i then p else 1-p) *
      (observable false (combine (v 0) a b) (combine (v 1) b c) (combine (v 2) c d) -
        (10001/20000:ℝ)*parentValue a b c d) := by
  let x : IVec := ![a,b,c,d]
  have hx : ∀ j, 0 ≤ x j := by intro j; fin_cases j <;> exact Int.natCast_nonneg _
  have h := local_gate hc p hp hp' x hx
  rw [← cube_eq p (fun i j k => observable false (combine i a b) (combine j b c) (combine k c d) -
    (10001/20000:ℝ)*parentValue a b c d)]
  have hmass : ∑ m : Fin 8, outcome p m = 1 := by
    norm_num [Fin.sum_univ_succ,outcome,headBit]; ring
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hmass,one_mul,sub_nonneg]
  have e0 : x 0 = (a:ℤ) := rfl
  have e1 : x 1 = (b:ℤ) := rfl
  have e2 : x 2 = (c:ℤ) := rfl
  have e3 : x 3 = (d:ℤ) := rfl
  simpa only [outcomeValue,e0,e1,e2,e3,gate_nat,Int.cast_natCast] using h

end PascalGrowth205Bias


namespace PascalGrowth205Rows
open PascalGrowth205Observable PascalGrowth205Bias PascalFlux OMA.S_mo_479618
open MeasureTheory ProbabilityTheory

noncomputable def triple (f : ℝ → ℝ → ℝ → ℝ) (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) : ℝ :=
  f (cell c n (j-2)) (cell c n (j-1)) (cell c n j)

noncomputable def E := triple (observable false)

noncomputable def G (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) : ℝ :=
  parentValue (cell c n (j-3)) (cell c n (j-2)) (cell c n (j-1)) (cell c n j)

noncomputable def energy (c : ℕ × ℕ → Bool) (n : ℕ) := ∑ j ∈ Finset.range (n+3), E c n j

theorem zero_obs (b : Bool) : observable b 0 0 0 = 0 := by
  cases b <;> norm_num [observable,features]

theorem endpoints (f : ℝ → ℝ → ℝ → ℝ) (hf : f 0 0 0 = 0) (c : ℕ × ℕ → Bool) (n : ℕ) :
    triple f c n (-1) = 0 ∧ triple f c n (n+3) = 0 := by
  constructor
  · norm_num [triple,cell_neg,hf]
  · dsimp only [triple]
    rw [cell_above _ _ _ (by omega),cell_above _ _ _ (by omega),cell_above _ _ _ (by omega)]
    simpa using hf

theorem sum_parent (c : ℕ × ℕ → Bool) (n : ℕ) :
    (∑ j ∈ Finset.range (n+4), G c n j) = 2*energy c n := by
  let f (x y z : ℝ) := observable false x y z + 2*observable true x y z
  let H := triple f c n
  have hend := endpoints f (by simp [f,zero_obs]) c n
  have eend := (endpoints (observable false) (zero_obs _) c n).2
  have step (j : ℕ) : G c n j = 2*E c n j + (H ((j:ℤ)-1)-H j) := by
    simp only [G,E,H,triple,f,parentValue,show (j:ℤ)-1-2=j-3 by ring,show (j:ℤ)-1-1=j-2 by ring]
    ring
  have tel (k : ℕ) : (∑ j ∈ Finset.range k, (H ((j:ℤ)-1)-H j)) = H (-1)-H ((k:ℤ)-1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; simp
  simp only [step,Finset.sum_add_distrib,← Finset.mul_sum,tel]
  have h1 : H (-1)=0 := hend.1
  have h2 : H (↑(n+4)-1)=0 := by
    rw [show (↑(n+4):ℤ)-1=(n:ℤ)+3 by omega]
    exact hend.2
  have e2 : E c n (↑(n+3))=0 := by simpa [E] using eend
  rw [h1,h2,sub_self,add_zero,show n+4=(n+3)+1 by omega,Finset.sum_range_succ,e2,add_zero]
  rfl

open PascalExpectation in
theorem test {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (n : ℕ) (j : ℤ) :
    Integrable (fun ω => E (fun i => C i ω) n j) μ ∧ Integrable (fun ω => G (fun i => C i ω) n j) μ :=
  ⟨row_test μ C hm n (fun x => observable false (x (j-2)) (x (j-1)) (x j)),
   row_test μ C hm n (fun x => parentValue (x (j-3)) (x (j-2)) (x (j-1)) (x j))⟩

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool)
open PascalExpectation PascalFiniteLaw

theorem local_expected (hc : Controls) (hp : 41/200 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n : ℕ) (j : ℤ) :
    (10001/20000:ℝ)*(∫ ω, G (fun i => C i ω) n j ∂μ) ≤ ∫ ω, E (fun i => C i ω) (n+1) j ∂μ := by
  let fresh : Fin 3 → ℕ × ℕ := ![(n+1,ticket n (j-2)),(n+1,ticket n (j-1)),(n+1,ticket n j)]
  let index : Hist n ⊕ Fin 3 → ℕ × ℕ := Sum.elim loc fresh
  have hinj (a b : ℤ) (h : a < b) (hg : b ≤ a+2) : ticket n a ≠ ticket n b := by
    unfold ticket; split_ifs <;> omega
  have h01 := hinj (j-2) (j-1) (by omega) (by omega)
  have h02 := hinj (j-2) j (by omega) (by omega)
  have h12 := hinj (j-1) j (by omega) (by omega)
  have inj : Function.Injective index := by
    intro x y he
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))
      | inr y => have hh := congrArg Prod.fst he; fin_cases y <;> simp [index,fresh,loc] at hh <;> omega
    | inr x =>
      cases y with
      | inl y => have hh := congrArg Prod.fst he; fin_cases x <;> simp [index,fresh,loc] at hh <;> omega
      | inr y => fin_cases x <;> fin_cases y <;> first | rfl | (simp [index,fresh,h01,h02,h12,h01.symm,h02.symm,h12.symm] at he)
  let D (e : Hist n → Bool) (t : Fin 3 → Bool) :=
    let a := cell (extend e) n (j-3)
    let b := cell (extend e) n (j-2)
    let c := cell (extend e) n (j-1)
    let d := cell (extend e) n j
    (observable false (combine (t 0) a b) (combine (t 1) b c) (combine (t 2) c d) : ℝ) -
      (10001/20000:ℝ)*parentValue a b c d
  have hv := past_future_nonneg μ p (by linarith) hp' (fun i => C (index i))
    (fun i => hm _) (hi.precomp inj) (fun i => h _) D (fun e => cube hc p hp hp' _ _ _ _)
  have hid (ω : Ω) : D (fun k => C (index (.inl k)) ω) (fun k => C (index (.inr k)) ω) =
      E (fun i => C i ω) (n+1) j - (10001/20000:ℝ)*G (fun i => C i ω) n j := by
    simp only [D,index,Sum.elim_inl,Sum.elim_inr,cell_id (fun i => C i ω) n,fresh,E,G,triple,
      ticket_succ _ n,show j-2-1=j-3 by ring,show j-1-1=j-2 by ring]
    rfl
  simp_rw [hid] at hv
  rw [integral_sub (test μ C hm _ _).1 ((test μ C hm _ _).2.const_mul _),integral_const_mul,sub_nonneg] at hv
  exact hv

noncomputable def expectedEnergy (n : ℕ) := ∫ ω, energy (fun i => C i ω) n ∂μ

theorem energy_rec (hc : Controls) (hp : 41/200 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n : ℕ) :
    (10001/10000:ℝ)*expectedEnergy μ C n ≤ expectedEnergy μ C (n+1) := by
  have hv := Finset.sum_le_sum (s:=Finset.range (n+4)) (fun (j : ℕ) _ =>
    local_expected μ p C hc hp hp' hm hi h n (j:ℤ))
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun (j : ℕ) _ => (test μ C hm n (j:ℤ)).2),
    ← integral_finsetSum _ (fun (j : ℕ) _ => (test μ C hm (n+1) (j:ℤ)).1)] at hv
  simp_rw [PascalGrowth205Rows.sum_parent,integral_const_mul] at hv
  change (10001/20000:ℝ)*(2*expectedEnergy μ C n) ≤ expectedEnergy μ C (n+1) at hv
  linarith

end PascalGrowth205Rows


namespace PascalGrowth205Growth
open PascalGrowth205Observable PascalGrowth205Bias PascalGrowth205Rows PascalFlux OMA.S_mo_479618
open MeasureTheory ProbabilityTheory Filter

private theorem affine_abs (a b c : ℤ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |a*x+b*y+c*z| ≤ (|a|:ℤ)*x+(|b|:ℤ)*y+(|c|:ℤ)*z := by
  have h₁ := abs_add_le ((a:ℝ)*x) ((b:ℝ)*y)
  have h₂ := abs_add_le ((a:ℝ)*x+b*y) ((c:ℝ)*z)
  simp only [abs_mul,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg hz] at h₁ h₂
  push_cast
  linarith

private theorem two_terms (a b c w : ℤ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (w:ℝ)*|a*x+b*y+c*z| + (w:ℝ)*|c*x+b*y+a*z| ≤
      ((|w| *(|a| + |c|):ℤ):ℝ)*(x+z) + ((2*|w| *|b|:ℤ):ℝ)*y := by
  have h := add_le_add (affine_abs a b c x y z hx hy hz) (affine_abs c b a x y z hx hy hz)
  have hs := mul_le_mul_of_nonneg_left h (abs_nonneg (w:ℝ))
  have hw := mul_le_mul_of_nonneg_right (le_abs_self (w:ℝ)) (add_nonneg
    (abs_nonneg ((a:ℝ)*x+b*y+c*z)) (abs_nonneg ((c:ℝ)*x+b*y+a*z)))
  push_cast at *
  linarith only [hs,hw]

def ends (l : List Feature) := (l.map fun (a,_,c,w,_) => |w| *(|a| + |c|)).sum
def middle (l : List Feature) := (l.map fun (_,b,_,w,_) => 2*|w| *|b|).sum

theorem pointwise (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    observable false x y z ≤ 735733*(x+z)+907736*y := by
  have bound (l : List Feature) :
      (l.map fun (a,b,c,w,_) => (w:ℝ)*|a*x+b*y+c*z|+(w:ℝ)*|c*x+b*y+a*z|).sum ≤
        (ends l:ℝ)*(x+z)+(middle l:ℝ)*y := by
    induction l with
    | nil => simp [ends,middle]
    | cons h l ih =>
      obtain ⟨a,b,c,w,f⟩ := h
      have he : ends ((a,b,c,w,f)::l) = |w| *(|a| + |c|)+ends l := rfl
      have hm : middle ((a,b,c,w,f)::l) = 2*|w| *|b|+middle l := rfl
      simp only [List.map_cons,List.sum_cons,he,hm,Int.cast_add,add_mul]
      linarith only [two_terms a b c w x y z hx hy hz,ih]
  have he : ends features = 735733 := by decide +kernel
  have hm : middle features = 907736 := by decide +kernel
  have h := bound features
  rw [he,hm] at h
  simp only [observable,Bool.false_eq_true,if_false]
  push_cast at h
  linarith

theorem mass_upper (c : ℕ × ℕ → Bool) (n : ℕ) :
    energy c n ≤ 2379202*((row c n).sum : ℝ) := by
  have hs (k : ℕ) (hk : k+n<n+3) : (∑ j ∈ Finset.range (n+3), (cell c n ((j:ℤ)-k):ℝ)) = (row c n).sum := by
    exact_mod_cast padded.2 c n k (n+3) hk
  have h0 := hs 0 (by omega)
  have h1 := hs 1 (by omega)
  have h2 := hs 2 (by omega)
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,sub_zero] at h0 h1 h2
  have h := Finset.sum_le_sum (s:=Finset.range (n+3)) fun (j:ℕ) _ =>
    pointwise (cell c n ((j:ℤ)-2)) (cell c n ((j:ℤ)-1)) (cell c n j) (by positivity) (by positivity) (by positivity)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,h0,h1,h2] at h
  change (∑ j ∈ Finset.range (n+3), observable false _ _ _) ≤ _
  linarith

theorem seed (c : ℕ × ℕ → Bool) : energy c 0 = 2000010 := by
  norm_num [energy,E,triple,Finset.sum_range_succ,cell,row,observable,features]

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool)

noncomputable def mass (n : ℕ) := ∫ ω, ((row (fun i => C i ω) n).sum:ℝ) ∂μ

theorem mass_growth (hc : Controls) (hp : 41/200 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n : ℕ) :
    (2000010/2379202:ℝ)*(10001/10000:ℝ)^n ≤ mass μ C n := by
  have he (k : ℕ) : 2000010*(10001/10000:ℝ)^k ≤ expectedEnergy μ C k := by
    induction k with
    | zero => simp [expectedEnergy,seed]
    | succ k ih =>
      rw [pow_succ]
      have h' := energy_rec μ p C hc hp hp' hm hi h k
      linarith only [h',mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 10001/10000)]
  have hint : Integrable (fun ω => energy (fun i => C i ω) n) μ :=
    integrable_finsetSum _ (fun (j : ℕ) _ => (test μ C hm n j).1)
  have hb := integral_mono hint ((PascalFinish.mass_test μ C hm n).const_mul 2379202)
    (fun ω => mass_upper (fun i => C i ω) n)
  rw [integral_const_mul] at hb
  change expectedEnergy μ C n ≤ 2379202*mass μ C n at hb
  linarith only [hb,he n]

end PascalGrowth205Growth

namespace PascalGrowth205Certificate
open PascalCone PascalForms PascalGrowth205Observable

/-- Four signed five-bit coordinates, least significant coordinate first. -/
def vector (n : ℕ) : IVec := fun i => ((n / 32^i.val % 32 : ℕ) : ℤ) - 16

/-- Route sign-definite forms directly. Other codes select an indexed
primitive form and its signed integer scale. -/
def route (n : ℕ) : Source :=
  if n=0 then .positive else if n=1 then .negative
  else .multiple ((n-2)/16) (((n-2)%16 : ℕ) - (8 : ℤ))

def terms (basis : Array IVec) (weights : List ℤ) : List Term :=
  ((weights.zip basis.toList).filter (fun term => term.1 ≠ 0))

def weightTable : Array ℤ := #[-29762976000000000,-4571133478500000000,-24876504000000000,698549865817500000,657820468350000000,29906411760000000,88905250282500000,2849550443100000000,91226614905000000,347451003562500000,512772240000000,1112404485900000000,278865230625000000,285200714812500000,311967287190000000,348506169300000000,184623856470000000,505153059930000000,94971147187500000,147421727325000000,245160222210000000,300209726115000000,91106024535000000,288633050595000000,275398257487500000,-90669066000000000,-9540954000000000,1620162000000000,19681968000000000,-44824482000000000,46864686000000000,-90789078000000000,-346834680000000000,9540954000000000,-1620162000000000,-104530452000000000,44824482000000000,-46864686000000000,-251725170000000000,124212420000000000,251725170000000000,-654665460000000000,9802457325000000,1562094465000000,33588951930000000,-243984396000000000,16301346210000000,-1654104000000000,23102928562500000,19961732115000000,18311952487500000,26582658000000000,180129210682500000,41584158000000000,74427390405000000,-345784575000000000,130259594070000000,23492748465000000,18542480625000000,-146714670000000000,23173089300000000,12276124470000000,11977440187500000,47607409530000000,169626661650000000,7711716240000000,22925253217500000,-277527750000000000,734789736900000000,23523844095000000,89594283937500000,1988555760000000,-485378173500000000,463721894100000000,71908644375000000,-26582658000000000,-41584158000000000,-409530589500000000,11278921650000000,6065896905000000,189474083100000000,20743523190000000,5911543282500000,130213020000000000,-478547850000000000,-88478847000000000,-238403838000000000,-130213020000000000,-142394238000000000,238403838000000000,4203491790000000,-274077405000000000,6057878535000000,19191968595000000,46448412817500000,77412570885000000,73542322687500000,80444394810000000,89866370700000000,46449097312500000,38014407675000000,4781394375000000,43740208350000000,-6414696000000000,63217415790000000,-695199513000000000,71014645012500000,5348958810000000,1524360217500000,4721950012500000,11977263682500000,-3414300199500000000,-8292168000000000,2501328000000000,592847643000000000,31877910000000000,19726494000000000,7619973000000000,109232364000000000,53012508000000000,-5930568000000000,75131475000000000,64916202000000000,59551065000000000,292893025500000000,121020147000000000,211804218000000000,38199591000000000,60300750000000000,75359640000000000,39922356000000000,38951025000000000,77410422000000000,275815710000000000,12539376000000000,37276834500000000,1194780060000000000,38250153000000000,145681762500000000,6466848000000000,-914643352500000000,1153523217000000000,116924625000000000,-838795768500000000,55019130000000000,616175880000000000,67458612000000000,19224531000000000,20504838000000000,19700418000000000,62412906000000000,151051749000000000,125874099000000000,127801102500000000,130803894000000000,146124180000000000,75526987500000000,61812045000000000,23323875000000000,142244580000000000,-12568632000000000,102792546000000000,115470967500000000,26092482000000000,7435903500000000,23033902500000000,58425676500000000,-2835883560000000000,12201600000000000,1162596000000000000,77751000000000000,48113400000000000,37170600000000000,266420400000000000,129298800000000000,-18499200000000000,183247500000000000,158332200000000000,145246500000000000,147075000000000000,183804000000000000,97371600000000000,95002500000000000,15772800000000000,-765491892000000000,1948799400000000000,-689644308000000000,268386000000000000,1502868000000000000,164533200000000000,46889100000000000,100023600000000000,48049800000000000,152226600000000000,368418900000000000,60147000000000000,113775000000000000,346938000000000000,-10430400000000000,127280400000000000,36272700000000000,112360500000000000,285003300000000000,59520000000000000,5671200000000000000,181320000000000000,-39360000000000000,-37923792000000000,37923792000000000,1309200000000000000,487920000000000000,293400000000000000,555000000000000000,620880000000000000,176940000000000000,548100000000000000,1390260000000000000,-527606772000000000,1063546389000000000,35449213770000000,24489415312500000,53582860230000000,274247811000000000,-183738372000000000,5957358937500000,2527677675000000,-298769874000000000,-287248722000000000,-511022436000000000,354515463000000000,115281996000000000,44906893500000000,106558962000000000,537347337000000000,29060287500000000,12330135000000000,-502730268000000000,281175600000000000,37219800000000000,142188000000000000,445931400000000000,141757500000000000,181560000000000000,693600000000000000,691500000000000000,157224184650000000,40542085350000000,74142180000000000,8661302070000000,1564162095000000,42250254000000000,7630059000000000,206098800000000000,1005360000000000000,2920268432100000000,97292511810000000,5975450700000000,1009037547900000000,25088006190000000,253549863000000000,29148540000000000,1732127397000000000,45880212000000000,790897200000000000,1682760000000000000,70717989000000000,36623904975000000,11823086565000000,92896825635000000,45850506435000000,142029290025000000,360258421365000000,119102130000000000,38449062000000000,302103498000000000,74553669000000000,230941935000000000,585786051000000000,290493000000000000,93778200000000000,736837800000000000,205367379660000000,33019647660000000,107380968000000000,261904800000000000,28114409812500000,109029052687500000,91428975000000000,177283012500000000,222997500000000000]
def weight (indices : List ℕ) := indices.map (fun i => weightTable[i]?.getD 0)

def coordinateTable : Array ℕ := #[476688,509456,444944,510480,439856,570928,603696,473648,539184,571952,604720,637488,474672,540208,508464,478768,439888,472656,505424,570960,603728,571984,540240,605776,443984,509520,510544,446032,478800,472688,440944,539248,572016,637552,441968,474736,638576,444016,445040,478832,511600,538065,539089,540113,541137,542161,538097,542193,543217,440881,473649,506417,539185,571953,441905,540209,572977,605745,476721,509489,510513,540241,468466,437746,470514,538098,440818,539122,571890,637426,474610,540146,572914,508402,541170,443890,542194,607730,640498,643570,503314,538130,474642,605714,508434,476690,439858,570930,603698,473650,539186,571954,604722,637490,474674,540210,508466,478770,441938,507474,540242,573010,442962,476754,509522,474738,573042,509554,445042,477810,510578,474770,573074,508562,444050,478866,511634,474802,444082,540179,539187,540211,540243,508531,476787,509555,510579,438836,539188,441908,474676,638516,509492,444980,510516,439892,472660,505428,570964,603732,571988,605780,443988,509524,510548,446036,478804,474740,573044,509556,445044,477812,510580,476820,445076,478900,511668,510676,509684,445172,540245,510645,472694,440950,539254,572022,637558,441974,474742,638582,444022,445046,478838,511606,474774,573078,508566,444054,478870,511638,478902,511670,478966,446230,478998,479030,511798,474808,444088,510680,478968,509690,445178,446234,479002,479036,511804,341552,472624,505392,408112,506416,507440,572976,341584,374352,407120,538192,506448,507472,573008,476752,374384,375408,473712,506480,409200,605808,476784,510576,439761,473553,507345,574929,439793,574961,608753,474673,507441,442929,475697,507473,370162,439794,375282,473586,506354,507378,573938,476658,574962,673266,578034,405010,439826,572946,509458,341554,472626,505394,408114,506418,507442,572978,474706,605778,510546,508530,476818,573106,508594,476850,507411,473651,507443,507475,504372,473652,409140,605748,508468,341588,374356,407124,538196,506452,573012,476756,508532,510612,509620,509652,510708,507477,374390,375414,473718,506486,409206,605814,476790,510582,476822,509622,573112,508600,476856,509656,510714,437808,475696,477744,438864,442960,508496,445008,511568,475760,479856,513648,539121,538129,539153,568818,475634,606706,543218,575986,479730,472594,570898,506386,507410,511506,437810,475698,477746,508498,440946,604786,637586,443026,479922,475763,602676,506420,540212,475700,513588,438868,507476,442964,508500,445012,511572,440948,604788,442004,475828,511700,513780,475766,479862,513654,637590,443030,475830,477942,445206,480054,513846,479928,511704,477944,513786,445210,480060,513852,342576,409136,476720,509488,510512,511536,343632,474704,377424,411216,512592,377456,410224,508528,378480,512624,440785,506321,571857,441841,572913,605681,510545,373234,471538,569842,441842,378354,477682,674290,671250,442898,411154,342578,409138,476722,509490,510514,511538,477874,512690,508435,476723,509491,510547,408116,604724,507444,704052,476724,512564,343636,474708,540244,377428,411220,512596,509588,512724,512756,510549,377462,410230,508534,378486,512630,477880,512696,512728,512762,470576,504400,473585,439825,473617,339442,608754,741874,407058,505362,540178,470578,408178,572018,375442,340532,504404,408180,572020,605844,375446,476886,510710,510712,478736,671280,512560,441936,638544,704080,474609,442897,475665,342514,605682,738802,409106,671282,512562,411250,378514,343604,441940,638548,704084,411252,378518,478934,512758,512760,440880,605744,444976,444048,510608,478864,445104,446128,478896,478928,511696,540145,541169,468370,572818,503218,474546,508338,437714,470482,439762,570834,603602,474578,508370,573906,443858,607698,640466,604658,440882,605746,444978,444018,539155,607700,438772,439796,472564,505332,570868,603636,509428,607732,444916,510452,543220,641524,571924,474644,572948,509460,510484,477748,444020,445108,446132,472598,440886,539190,571958,637494,474678,572982,478774,511542,441942,474710,638550,508502,478806,511574,445110,446134,511702,474712,444056,510616,478872,509594,445114,446138,478906,478940,511708,375344,409168,476816,510640,507377,370066,474514,404914,572850,573874,341458,472530,505298,572882,476626,673234,408050,509426,375346,476786,473619,509396,504308,341492,374260,407028,538100,575988,608756,707060,506388,572980,409172,476788,510644,374294,375350,473654,506422,409174,605782,509526,510646,573016,508536,509560,476824,510650,479792,513616,437650,637330,440754,604594,568786,442834,639442,472562,570866,479794,475762,511666,479986,475667,438740,602612,440820,604660,441844,475636,606708,511540,513620,475764,513812,637462,444950,475702,477750,479798,442966,513622,479990,513814,477816,511672,479992,445082,513818,479996,513820,470418,375186,407986,571826,339410,407026,505330,504276,340468,408052,571892,605684,375318,476726,510518,510584,438832,471600,442928,474768,443024,509584,442032,443056,475824,476880,510672,571794,476562,471474,504242,509362,436690,440786,605650,575954,609746,609778,438834,471602,442930,441970,605652,436724,442868,639476,577012,610804,505364,472628,441972,442036,443060,605718,476694,471606,505398,442934,472662,506454,476758,442038,443062,510678,476760,573048,474776,443032,509592,605850,510618,442042,443066,475834,476892,510684,504368,573072,605872,440722,640402,438706,607666,571858,441810,576978,577010,504370,605810,509618,476914,441812,609780,472596,505396,605812,605876,510740,441878,472630,505430,510550,605878,476918,510742,474744,573080,509624,476920,442010,605882,510746,476924,510748]
def coordinate (indices : List ℕ) := indices.map (fun i => coordinateTable[i]?.getD 0)


def signedSlopes : ℕ → ℕ → ℕ → ℕ → List ℤ → List ℤ
  | 0, _, _, _, _ => []
  | n+1, active, signs, gaps, values =>
    if active%2=0 then 0 :: signedSlopes n (active/2) signs gaps values
    else if gaps%256=1 then values.headD 0 :: signedSlopes n (active/2) (signs/2) (gaps/256) values.tail
    else (if signs%2=0 then PascalCone.denominator else -PascalCone.denominator) ::
      signedSlopes n (active/2) (signs/2) (if gaps=0 then 0 else gaps-1) values

end PascalGrowth205Certificate

namespace PascalGrowth205Case_0_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196]).map vector).toArray
def target : Form := ⟨![-5954748110340000000,-10072506561480000000,-14104636431082500000,-2459021123985000000], terms basis (weight [0,1,2,0,3,4,5,6,0,7,8,9,10,1,11,12,13,14,12,5,15,8,0,16,17,10,18,19,14,19,20,2,9,21,22,17,23,22,20,24,3,25,26,27,28,29,30,31,32,25,33,34,35,36,37,38,31,32,39,40,41,41,42,43,44,45,46,47,48,49,50,51,52,48,53,54,55,56,57,46,58,59,60,61,62,63,52,64,65,66,67,68,69,70,71,72,73,74,45,75,76,55,59,67,77,58,64,78,48,79,80,81,65,82,56,60,71,50,57,83,84,85,86,87,88,85,89,90,91,92,44,93,94,95,70,96,97,74,65,98,69,63,56,71,99,100,97,101,102,102,70,69,68,91,103,71,102,66,94,104,105,105,100,104,103,70,95,57,56,54,57,104,106,52,107,71,108,44,98,65,65,64,74,100,97,106,52,109,92,82,58,110,46,42,81,50,94])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 197 200867255504570999388409139288685765394802486308545088184048 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,1] 1 1 1
(.split 1 2 ![0,1,1,1] 1 1 1
(.split 0 2 ![2,0,3,3] 2 3 1
(.split 1 3 ![0,2,2,5] 2 3 1
(.leaf (support 4182957175676790166215938446342655598575519 2819855 [23480,-6069,23094]))
(.split 1 2 ![0,1,2,2] 1 1 1
(.leaf (support 1395342716664013641468457863801106907446687 0 []))
(.leaf (support 4236956141395767930140682993258347915 11269 [-60954,-18521]))))
(.split 0 3 ![3,0,0,2] 3 2 1
(.split 0 1 ![3,9,9,11] 1 9 1
(.split 1 3 ![0,1,1,7] 1 6 1
(.split 0 3 ![1,3,3,26] 1 67 3
(.leaf (support 174378139599385200019075160110297169819 92 [-61182]))
(.split 0 1 ![3,10,10,18] 11 11 11
(.leaf (support 1578500149812033242258469559003659659 16389 [-33406,-31714]))
(.split 0 3 ![2,6,6,11] 41 11 67
(.leaf (support 1578500149812033242258469559003659659 16389 [-31898,-1304]))
(.leaf (support 1578458314860905465929193785638665611 6661 [-25707,60710])))))
(.split 1 3 ![0,2,2,3] 11 1 6
(.split 0 3 ![3,10,10,18] 11 11 11
(.leaf (support 4236956141401208096328948825618267531 4101 [-42688,32370]))
(.leaf (support 1578500147350055810614403143546584459 22277 [-35079,55839])))
(.leaf (support 1578500147349980252750677229223165323 2829317 [-42422,8271,25126]))))
(.split 2 3 ![2,0,3,16] 1 13 1
(.leaf (support 166153569339356790799329861628468619 6492 [-47925,2732]))
(.split 0 1 ![6,3,3,7] 30 6 18
(.split 1 3 ![97,225,258,451] 25 11 1
(.leaf (support 29957872614785762958935211915 4467973 [-26075,1091,14084]))
(.leaf (support 69866242306398106009680887179 6661 [-16674,-48497])))
(.leaf (support 29957872614785762958935211915 6295813 [-27954,49248,32346])))))
(.split 0 1 ![2,1,1,1] 4 2 2
(.split 3 1 ![3,9,9,11] 1 9 1
(.split 0 1 ![1,3,3,3] 1 5 2
(.leaf (support 249230319075914035163068185381584267 20485 [-51687,9747]))
(.split 0 3 ![21,18,18,20] 18 2 2
(.leaf (support 29942674858852988743544094091 23301 [-45038,-30956]))
(.leaf (support 77371410516165909345877407 94 [-41289]))))
(.split 3 1 ![6,3,3,7] 30 6 18
(.split 0 2 ![10,4,7,7] 8 2 2
(.leaf (support 30252161049265937212908912011 4266501 [-23470,-14339,56379]))
(.leaf (support 9980891724799049778864471435 11525 [26484,-57630])))
(.split 3 2 ![27,0,18,28] 5 6 1
(.leaf (support 77371262942054973352066443 6661 [-41851,-61971]))
(.leaf (support 1189037275464482187 6661 [1866,-21109])))))
(.split 0 2 ![2,0,1,1] 8 2 6
(.split 3 2 ![27,0,18,28] 5 6 1
(.leaf (support 77371262939803173538381215 16 [30519]))
(.leaf (support 1189037275464482187 6661 [1866,-21109])))
(.split 0 1 ![4,1,1,1] 2 1 1
(.leaf (support 16596504558987 1645061 [1355,-2632,23415]))
(.leaf (support 751975819 6661 [-20513,23458])))))))
(.split 1 3 ![0,3,0,2] 3 2 1
(.split 0 2 ![2,1,1,1] 4 2 2
(.split 0 3 ![2,1,1,17] 1 16 1
(.split 1 2 ![0,6,3,5] 1 3 1
(.split 1 3 ![0,2,1,12] 1 31 3
(.leaf (support 185011963568144326645058724666361912715 21 [29329]))
(.split 2 0 ![2,7,7,23] 12 2 2
(.leaf (support 1578459585006652140231312811552284041 30 [47418]))
(.leaf (support 1578459585006652140231312811552284041 30722 [-29338,8792]))))
(.split 2 3 ![0,2,1,12] 1 31 3
(.leaf (support 11963408204630299784273427220126631561 9 [16282]))
(.split 2 0 ![14,79,43,179] 12 7 1
(.leaf (support 11441583442591894857149714665353 3870 [24170,51277]))
(.leaf (support 1495392976474896428862131664554434185 3593 [39273,-44740])))))
(.split 0 2 ![1,3,3,3] 1 5 2
(.split 1 2 ![0,6,3,5] 1 3 1
(.split 1 3 ![14,79,43,179] 12 7 1
(.leaf (support 1578458317356052799751188387815628171 13361 [-23373,13517]))
(.leaf (support 1578458317356051616854006135496252555 2569481 [4987,50112,-42011])))
(.split 0 1 ![3,21,9,17] 3 4 1
(.split 0 3 ![86,277,133,629] 12 25 1
(.split 2 3 ![14,79,43,179] 12 7 1
(.leaf (support 11421776401963328772751328677769 30 [-43224]))
(.leaf (support 1495382795656013345894750894155762825 1033 [11877,-33610])))
(.leaf (support 1300378640175764133884545080457 533 [32965,-45767])))
(.split 0 3 ![26,43,43,155] 12 7 1
(.split 1 3 ![86,277,133,629] 12 25 1
(.leaf (support 1578459585006652140231312811552284041 30 [47418]))
(.leaf (support 32728039947534732387846069385 9 [-18441])))
(.leaf (support 69866241126096140634819796105 1794 [20969,-26972])))))
(.split 0 1 ![2,4,1,3] 3 3 3
(.split 2 3 ![26,43,43,155] 12 7 1
(.split 0 3 ![34,53,17,121] 12 5 1
(.leaf (support 11421776401963328772751328677769 30 [-43224]))
(.leaf (support 232113916003844828519600009 23 [-17640])))
(.split 2 1 ![3,21,9,17] 3 4 1
(.leaf (support 10445119240397605964680924297 5178377 [-54849,-55490,-55067]))
(.split 0 2 ![5,11,5,9] 4 2 2
(.leaf (support 30252159868963690088193203337 2623234 [20374,-36068,45947]))
(.leaf (support 10135634230576260895960341641 20489 [-24668,-50366])))))
(.split 0 3 ![6,3,3,5] 46 2 16
(.split 2 3 ![26,43,43,155] 12 7 1
(.split 1 3 ![34,53,17,121] 12 5 1
(.leaf (support 77371262942054991606717835 39 [-47787]))
(.leaf (support 232113916003844828522749065 265 [-35801,-33029])))
(.split 1 2 ![5,11,5,9] 4 2 2
(.leaf (support 29942674859142345019468422281 1794 [13064,-43032]))
(.leaf (support 232113916003844828522749065 21769 [-40809,-34402]))))
(.split 0 2 ![1,1,1,1] 4 2 10
(.split 1 2 ![5,11,5,9] 4 2 2
(.leaf (support 9980891724799753466172021897 1794 [-46027,61503]))
(.leaf (support 77371262942617939814259849 1794 [8807,55885])))
(.leaf (support 1263346685824867465 5113602 [6428,64984,31015])))))))
(.split 0 3 ![3,0,0,2] 3 2 1
(.split 2 3 ![2,1,1,17] 1 16 1
(.leaf (support 11421776401963328772752939290505 6934 [7133,-24023]))
(.split 2 3 ![6,3,3,5] 46 2 16
(.split 2 1 ![6,12,3,11] 3 9 3
(.leaf (support 12611514309147003854106267529 14879 [-2649,-34151]))
(.leaf (support 77371411093031557209923465 796 [45046,61449])))
(.split 2 1 ![2,4,1,3] 3 3 3
(.split 3 1 ![6,12,3,11] 3 9 3
(.leaf (support 1840370663493341065 0 []))
(.leaf (support 1263909635778288777 265 [-16732,-3072])))
(.leaf (support 1191289091786939529 1794 [39450,-37879])))))
(.split 2 1 ![2,4,1,3] 3 3 3
(.split 0 1 ![3,3,0,2] 3 1 1
(.leaf (support 1840370388078562953 9 [-23163]))
(.split 0 2 ![7,8,2,6] 3 2 1
(.leaf (support 1155260295301697417 0 []))
(.leaf (support 80875145 9 [45005]))))
(.split 0 1 ![7,8,2,6] 3 2 1
(.leaf (support 1191289091786939529 1794 [39450,-37879]))
(.split 0 2 ![5,1,1,1] 3 1 1
(.split 0 1 ![63,39,15,31] 7 4 1
(.leaf (support 36045418622229641 13321 [-14620,-36540]))
(.split 3 2 ![5,1,1,3] 3 3 3
(.leaf (support 16535703919753 1836802 [30554,-8450,-46891]))
(.leaf (support 3298614713481 2230018 [52724,-6396,-20424]))))
(.split 0 1 ![11,4,1,3] 15 1 2
(.leaf (support 3298614713481 8713 [3781,146]))
(.leaf (support 79830409 4866 [48200,37436]))))))))
(.split 0 2 ![2,1,1,1] 4 2 2
(.split 0 2 ![1,3,3,3] 1 5 2
(.split 3 2 ![0,6,3,5] 1 3 1
(.split 1 2 ![0,2,1,1] 2 2 2
(.leaf (support 249230319095255667685281259753315467 0 []))
(.leaf (support 30271502682077805629897972873 24066 [-37023,19049])))
(.split 0 3 ![3,21,9,17] 3 4 1
(.leaf (support 32747382760648566454569933961 0 []))
(.leaf (support 30271502682077805629897972873 6402 [-11732,-30862]))))
(.split 0 3 ![2,4,1,3] 3 3 3
(.split 2 3 ![3,21,9,17] 3 4 1
(.leaf (support 10445119240397887439590399113 95 [60822]))
(.split 0 2 ![5,11,5,9] 4 2 2
(.leaf (support 10135634230576260621082303625 3026690 [-12143,-35375,-13911]))
(.leaf (support 10135634230576260621011000457 49 [-12138]))))
(.split 0 2 ![1,1,1,1] 4 2 10
(.split 3 2 ![5,11,5,9] 4 2 2
(.leaf (support 10135634230576260621082303625 12034 [-29574,-28766]))
(.leaf (support 77371262942758677302484105 2 [5481])))
(.leaf (support 1263346685824736393 21762 [6279,32309])))))
(.split 0 3 ![3,3,0,2] 3 1 1
(.split 2 3 ![2,4,1,3] 3 3 3
(.leaf (support 689014519233511425 0 []))
(.leaf (support 1189037291973123209 2 [48080])))
(.split 0 2 ![5,1,1,1] 3 1 1
(.leaf (support 7739610766473 10754 [20332,-64061]))
(.leaf (support 79699081 2050 [19446,16767])))))))
(.split 1 2 ![0,1,1,0] 1 1 1
(.split 0 2 ![2,0,3,0] 2 3 1
(.split 1 3 ![0,1,2,1] 1 1 1
(.split 0 3 ![2,0,10,7] 1 7 1
(.split 3 2 ![0,0,2,1] 1 1 1
(.split 1 3 ![0,1,4,2] 1 1 1
(.leaf (support 1393971949968047125525678533407643508211199 2066 [-36214,5571]))
(.leaf (support 1393971285354049233067742081504113368038911 120 [11766])))
(.split 1 2 ![0,1,4,2] 1 1 1
(.leaf (support 1393981919179283162994953973707657078570495 39 [-49475]))
(.split 1 3 ![0,1,4,3] 1 2 1
(.leaf (support 1393981919179283162994953973707657078570495 80 [10700]))
(.leaf (support 1393971285354049233067668726873382757399999 2823 [-39696,-15752])))))
(.leaf (support 174710445885281885761263099894722264575 928538 [41336,-29674,-14695])))
(.leaf (support 1393971285354049228231743655140417316388095 26 [39920])))
(.split 0 3 ![2,0,3,3] 2 3 1
(.split 1 3 ![0,1,2,1] 1 1 1
(.split 2 3 ![2,0,10,7] 1 7 1
(.split 1 3 ![0,1,4,3] 1 2 1
(.leaf (support 1395342716339967981197829485906881618836927 0 []))
(.leaf (support 174378138886340492422960975915740364223 13074 [-4388,-47633])))
(.leaf (support 1578499117383943184553788436117519807 26642 [27258,30099])))
(.split 1 0 ![4,5,11,6] 5 2 1
(.leaf (support 1578499117383943184553788436117519807 26642 [29679,45117]))
(.leaf (support 249230556779744450445407567011183871 28681 [-28559,59468]))))
(.split 0 1 ![2,1,1,0] 4 2 2
(.split 0 3 ![26,8,23,15] 8 5 1
(.split 0 1 ![26,48,63,15] 1 40 1
(.split 1 3 ![4,5,11,6] 5 2 1
(.split 0 3 ![6,8,13,5] 8 40 48
(.leaf (support 69556756140772970026818928063 7 [-40208]))
(.leaf (support 69402013672753287549457333503 0 [])))
(.leaf (support 83076898830960906915457289687203071 9 [-28632])))
(.split 1 3 ![6,8,13,5] 8 40 48
(.leaf (support 69402013617412773853351968255 817 [17814,49088]))
(.leaf (support 9980891579528706128229760255 9 [48171]))))
(.split 3 1 ![26,48,63,15] 1 40 1
(.leaf (support 77371269785327537580211455 5913 [-38336,-7358]))
(.leaf (support 77371262867763188329413887 9497 [-37085,-26580]))))
(.split 1 3 ![26,8,23,15] 8 5 1
(.split 0 3 ![2,0,1,1] 8 2 6
(.leaf (support 29787932355668725507496803839 0 []))
(.split 0 1 ![77,16,46,30] 25 2 1
(.leaf (support 77371265173518356922433023 0 []))
(.leaf (support 230882815 1050 [-39811,-42315]))))
(.split 0 3 ![77,16,46,30] 25 2 1
(.leaf (support 1188966906200128767 9 [44224]))
(.leaf (support 230751487 8201 [-773,11369])))))))
(.split 1 3 ![0,1,1,1] 1 1 1
(.split 0 3 ![2,0,3,3] 2 3 1
(.split 2 3 ![0,1,2,1] 1 1 1
(.split 1 3 ![0,1,2,2] 1 1 1
(.split 2 3 ![0,1,4,3] 1 2 1
(.leaf (support 1395342716339970456775676601763791303277983 0 []))
(.leaf (support 4236955425866425282566658110206836159 10770 [-9140,14255])))
(.split 1 0 ![2,1,4,4] 1 1 1
(.leaf (support 4236955425866424987995213683157433791 18 [2013]))
(.split 0 2 ![2,2,6,5] 1 1 1
(.split 1 2 ![0,2,3,2] 1 1 1
(.leaf (support 4236955108953699336180649247222332863 18 [53038]))
(.leaf (support 4236954950497374307651974060134399391 528 [62738,63362])))
(.leaf (support 1578498958927542561844325030079643039 15 [52668])))))
(.split 2 0 ![4,5,11,6] 5 2 1
(.split 1 0 ![2,1,4,4] 1 1 1
(.leaf (support 1578499117383943184553788436117519807 26642 [26547,43228]))
(.split 0 3 ![2,2,6,5] 1 1 1
(.split 2 3 ![4,7,15,8] 1 2 1
(.split 1 3 ![0,2,3,2] 1 1 1
(.leaf (support 4236955108953699336180649247222332863 18 [53038]))
(.leaf (support 1578498958927542561844359939573710239 6242 [47230,-19579])))
(.leaf (support 1578458394108335258503512045071121823 15 [-60357])))
(.leaf (support 1578458394108335258503476860699032991 783 [-64340,49248]))))
(.split 0 3 ![4,7,15,8] 1 2 1
(.split 1 3 ![0,2,3,2] 1 1 1
(.leaf (support 1578499117383867627266523274080746687 28937 [677,-37193]))
(.split 0 3 ![4,15,27,16] 1 4 1
(.split 2 3 ![0,3,4,2] 2 2 2
(.leaf (support 1578498958927542561844359939573709983 1595657 [-46985,57607,-43443]))
(.leaf (support 1578458394108335258503512045071121567 1545 [185,-60192])))
(.leaf (support 1578458394108335258503512045071121567 1545 [185,-60192]))))
(.leaf (support 249230398323418205008084267379489951 28681 [-10306,-6388])))))
(.split 0 1 ![2,1,1,1] 4 2 2
(.split 0 2 ![2,6,6,1] 1 5 1
(.split 0 3 ![36,30,69,44] 5 13 1
(.split 2 3 ![4,5,11,6] 5 2 1
(.split 0 1 ![36,66,105,80] 1 36 1
(.split 2 1 ![4,10,16,11] 1 5 1
(.leaf (support 1578458394108335258503476860699032991 783 [-64947,5178]))
(.leaf (support 249230319095255690166124837253217695 13586 [22301,-23430])))
(.leaf (support 249230319075912858605546696748367263 12050 [46116,-13199])))
(.split 0 1 ![36,66,105,80] 1 36 1
(.split 2 0 ![36,84,123,80] 36 2 2
(.leaf (support 249230319095255672296967415753883039 12815 [-52690,-64944]))
(.leaf (support 249230398323418205008084267379489951 28681 [-10306,-6388])))
(.split 2 1 ![36,84,123,80] 36 2 2
(.leaf (support 249230319075912876764060394306207167 0 []))
(.leaf (support 69556756140773286686150950079 27657 [-14271,-2045])))))
(.split 3 1 ![36,66,105,80] 1 36 1
(.split 0 3 ![540,1074,1581,1076] 36 13 1
(.split 2 3 ![36,84,123,80] 36 2 2
(.leaf (support 249230319095255672297002600125971615 3278345 [-47441,-54050,-10552]))
(.leaf (support 249230319095255671720541847822548127 12815 [-32831,29394])))
(.leaf (support 249230319095255671720541847822548127 12815 [-31893,41598])))
(.split 0 1 ![540,1074,1581,1076] 36 13 1
(.split 2 1 ![36,84,123,80] 36 2 2
(.leaf (support 249230319075912858605581881120423327 12560 [-29396,-48865]))
(.leaf (support 83076819293313382829774627418471615 20489 [-14595,46601])))
(.leaf (support 69556756122326542612441398463 1587209 [881,-41450,49112])))))
(.split 2 3 ![30,48,69,29] 8 7 1
(.split 0 1 ![1,3,3,3] 1 5 2
(.split 2 1 ![30,78,99,59] 1 30 1
(.split 2 3 ![102,39,180,160] 1 87 2
(.leaf (support 1578458314880171540589088320168017311 0 []))
(.split 2 1 ![30,117,138,98] 1 39 1
(.split 3 2 ![1098,1950,3171,2461] 39 87 6
(.leaf (support 249230319095255667685281397326495135 0 []))
(.leaf (support 249230319095256848276902114737929631 0 [])))
(.split 2 3 ![114,195,306,206] 198 39 87
(.split 3 1 ![1098,1950,3171,2461] 39 87 6
(.leaf (support 249230319095255671720506663450475679 9 [-24619]))
(.leaf (support 83076819602798374204340438061579679 26128 [-63628,22162])))
(.leaf (support 83076819602798374493696714120133791 9 [35198])))))
(.split 1 3 ![114,195,306,206] 5 39 2
(.split 2 3 ![36,30,69,44] 5 69 8
(.leaf (support 249230319075912858317316320596655519 3078 [55607,64088]))
(.leaf (support 83076819602798374204340438061612191 774 [39321,-3951])))
(.leaf (support 69866241132149013581072989343 0 []))))
(.split 0 3 ![10,4,7,7] 8 2 2
(.split 0 2 ![6,6,9,5] 30 10 100
(.split 2 3 ![36,30,69,44] 5 69 8
(.leaf (support 29787932355671698603530812831 2566 [27387,45555]))
(.leaf (support 69556756117714539934665178271 774 [-3329,15710])))
(.leaf (support 29787932355671698603530812831 2566 [27387,45555])))
(.split 0 2 ![50,58,79,39] 30 3 3
(.split 3 2 ![6,6,9,5] 30 10 100
(.leaf (support 29787932355671980078373305535 0 []))
(.leaf (support 9980891724799771058492161183 12047 [-26180,34555])))
(.split 0 1 ![1,1,1,1] 4 2 10
(.leaf (support 9980891724799771058492161183 12047 [-26180,34555]))
(.leaf (support 77371262939961519721446591 8732 [-61134,53133]))))))
(.split 0 1 ![1,3,3,3] 1 5 2
(.leaf (support 69885583945551078023885765791 0 []))
(.split 0 3 ![50,58,79,39] 30 3 3
(.leaf (support 29942674860582652475296726175 15 [-39148]))
(.leaf (support 77371262942213319535115423 20239 [10198,-59451]))))))
(.split 0 2 ![2,1,1,0] 4 2 2
(.split 0 3 ![26,8,23,15] 8 5 1
(.split 1 2 ![2,6,6,1] 1 5 1
(.split 0 2 ![26,48,63,15] 1 40 1
(.split 1 3 ![30,48,69,29] 8 7 1
(.split 2 3 ![4,5,11,6] 5 2 1
(.split 0 3 ![6,8,13,5] 8 40 48
(.split 1 3 ![36,30,69,44] 5 69 8
(.leaf (support 69556756140773251501795638719 7 [50394]))
(.leaf (support 69556756122326542612441398463 14345 [-37657,-23329])))
(.leaf (support 83076898830960906915457289687203007 519 [56228,9400])))
(.leaf (support 83076898830960906915457289687203007 519 [56228,9400])))
(.leaf (support 69421356338438973064285846783 0 [])))
(.split 1 3 ![30,48,69,29] 8 7 1
(.split 2 3 ![6,8,13,5] 8 40 48
(.split 1 3 ![36,30,69,44] 5 69 8
(.leaf (support 69402013617412773853351968255 817 [17814,49088]))
(.leaf (support 29787932360280569872191126719 22281 [3420,42764])))
(.leaf (support 9980891579528706128212982975 519 [50664,43525])))
(.leaf (support 77371265245663929019989183 21769 [60266,17893]))))
(.split 2 3 ![30,48,69,29] 8 7 1
(.split 1 3 ![10,4,7,7] 8 2 2
(.split 1 2 ![6,6,9,5] 30 10 100
(.split 2 3 ![36,30,69,44] 5 69 8
(.leaf (support 29787932355671135653577424063 9 [-58969]))
(.leaf (support 29787932360280569872191126719 22281 [3420,42764])))
(.leaf (support 9980891727105051255191436479 22025 [-62063,-44390])))
(.split 1 2 ![50,58,79,39] 30 3 3
(.split 3 2 ![6,6,9,5] 30 10 100
(.leaf (support 9980891727102799455377751231 9 [36482]))
(.leaf (support 9980891577222862981560302783 1801 [64643,20843])))
(.leaf (support 77371262939961519855664319 11792 [35027,56368]))))
(.split 1 3 ![50,58,79,39] 30 3 3
(.leaf (support 77371265245663929019989183 21769 [60266,17893]))
(.leaf (support 77371262939820782233124031 8732 [-46535,50692])))))
(.split 3 2 ![26,48,63,15] 1 40 1
(.leaf (support 77371262939961519654337695 6 [5642]))
(.split 1 2 ![130,170,215,71] 26 3 1
(.leaf (support 77371262867763188329413887 2428937 [41557,39685,-26580]))
(.leaf (support 77371262939820782233091263 3088 [-26864,-60009])))))
(.split 2 3 ![26,8,23,15] 8 5 1
(.split 0 3 ![2,0,1,1] 8 2 6
(.leaf (support 77371262867745578963582367 3855 [8976,15243]))
(.split 0 2 ![77,16,46,30] 25 2 1
(.leaf (support 1189037274927611295 15 [-4665]))
(.leaf (support 214056351 6671 [6174,29512]))))
(.split 0 3 ![77,16,46,30] 25 2 1
(.leaf (support 1188966906183351487 0 []))
(.split 0 1 ![5,1,1,1] 3 1 1
(.leaf (support 7731155057823 2688521 [4509,-54049,12433]))
(.leaf (support 213974207 2097671 [33870,-10663,11369]))))))))
(.split 0 3 ![2,1,1,1] 4 2 2
(.split 0 3 ![1,3,3,3] 1 5 2
(.split 1 2 ![0,2,1,0] 1 1 1
(.split 1 3 ![0,7,5,3] 2 3 1
(.leaf (support 83076819622141188184026579950640287 118 [63604]))
(.leaf (support 69885583940939391867943918751 24 [46370])))
(.split 2 3 ![0,7,5,3] 2 3 1
(.split 1 3 ![0,2,1,1] 2 2 2
(.leaf (support 249230319095255667685316444058295435 0 []))
(.leaf (support 69885583946127538638674730127 24 [11012])))
(.leaf (support 69885583940939391867943918735 24 [46370]))))
(.split 0 2 ![2,6,6,1] 1 5 1
(.split 1 2 ![0,2,1,0] 1 1 1
(.leaf (support 69885583940939391867943918751 24 [46370]))
(.split 1 3 ![1,5,3,3] 4 2 2
(.leaf (support 69885583940939391867943918735 4869 [-25961,46370]))
(.split 0 1 ![2,14,6,1] 1 8 1
(.leaf (support 10154976897845841014380563599 13 [8366]))
(.leaf (support 10154977045131563227905268879 23045 [-13756,-64278])))))
(.split 0 1 ![2,4,1,1] 1 3 1
(.split 1 3 ![1,5,3,3] 4 2 2
(.split 0 3 ![4,10,7,7] 4 8 4
(.leaf (support 9980891727107056626760162447 5 [-14565]))
(.leaf (support 77371262944218828664478863 4613 [-14232,-17683])))
(.split 2 1 ![2,14,6,1] 1 8 1
(.leaf (support 10135634082426163938371570827 13 [-51970]))
(.leaf (support 77371262944218828664478863 14597 [-18089,43316]))))
(.split 1 3 ![4,10,7,7] 4 8 4
(.leaf (support 77371262942776269421419663 2960389 [-32563,34184,974]))
(.split 0 2 ![6,4,4,3] 14 1 5
(.split 1 2 ![8,22,19,4] 2 6 2
(.leaf (support 77371262942776269421419663 11269 [-28286,-52861]))
(.split 1 2 ![4,10,7,2] 8 4 12
(.leaf (support 77371262943057744389741711 4869 [-32828,-28657]))
(.split 2 3 ![12,30,21,14] 7 8 5
(.leaf (support 77371262942776269421419663 5 [34517]))
(.split 0 2 ![62,56,50,31] 9 2 1
(.leaf (support 77371253719404232554060943 1708549 [-14324,-37032,60638]))
(.leaf (support 77371253719404232558255247 2626309 [-8724,57571,39013]))))))
(.leaf (support 1189037291906014351 12037 [24856,38158])))))))
(.split 0 2 ![2,1,1,0] 4 2 2
(.split 3 2 ![2,6,6,1] 1 5 1
(.split 0 2 ![1,3,3,0] 1 5 2
(.leaf (support 96714073896325074321932319 1286 [-7567,27068]))
(.split 3 1 ![2,14,6,1] 1 8 1
(.leaf (support 36590707590299727 11525 [-65206,-20757]))
(.leaf (support 1190075162150569023 11271 [-56473,-3475]))))
(.split 3 1 ![2,4,1,1] 1 3 1
(.split 2 1 ![2,14,6,1] 1 8 1
(.leaf (support 36168495125233679 1541 [-48880,461]))
(.leaf (support 36590707590302735 14341 [-40176,-56209])))
(.split 3 2 ![6,4,4,3] 14 1 5
(.split 1 2 ![8,22,19,4] 2 6 2
(.leaf (support 77371262939961519654321311 6 [-16375]))
(.split 1 2 ![30,62,20,15] 41 1 3
(.leaf (support 1189195621567831183 4613 [-24164,31034]))
(.leaf (support 1189037291893431439 4613 [-8823,-38271]))))
(.leaf (support 36115787286584463 2494981 [-6410,-64991,-46626])))))
(.split 0 3 ![5,1,1,1] 3 1 1
(.split 3 1 ![2,4,1,1] 1 3 1
(.split 0 1 ![5,7,1,1] 1 6 1
(.leaf (support 36045349822923791 1797 [-40848,58705]))
(.leaf (support 7739535269007 4869 [4383,12043])))
(.leaf (support 7739535269007 2102021 [4856,6552,-7061])))
(.split 3 1 ![5,7,1,1] 1 6 1
(.leaf (support 118 2561 [35914,7889]))
(.leaf (support 7311 4613 [-19279,-42154])))))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,713,1,2569,985,985,137,361,1,1945,217,217,0,763,0,1227,1,0,1451,0,1,2057,1,1929,779,779,0,0,1,0,1307,0,1,1049,0,0,1,665,0,0,1,1193,891,0,843,0,1,1961,0,731,1,1529,1,1913,1,1145,1,697,1,1929,1,681,747,0,1,0,1,841,1,2585,969,969,9,57,1,2009,25,25,0,907,0,1627,1,0,1659,0,1,2457,1,1993,923,923,0,0,1,0,1643,0,1,1577,0,0,1,793,0,0,1,1609,955,0,939,0,1,2025,0,859,1,1673,1,1977,1,1593,1,825,1,1993,1,809,875,0,27,217,43,505,75,649,91,91,107,315,123,425,155,155,171,347,187,523,235,233,251,297,267,633,283,457,331,331,379,379,395,569,443,473,491,617,539,539,555,601,587,587,1,217,1,505,1,1163,1707,1707,0,1803,1,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,0,0,0,1675,0,2475,0,1,2985,2905,2905,2889,2873,1,2521,2441,2441,2425,2313,2409,2153,235,233,2923,0,1,2969,1,2953,2857,2857,1369,1369,1835,1243,2939,0,1,2553,2137,2137,1257,1897,1209,1209,1,0,1,0,1,2537,2393,2393,1513,2297,1,1817,1545,1545,0,1353,0,1177,1,0,1691,0,1,1881,1,1785,1321,1321,0,0,1,0,267,0,1,1275,0,0,1,0,0,0,27,1529,43,2633,1387,2777,1403,1403,1419,2219,1435,2313,1467,1467,1483,2251,1499,2651,1547,1545,1563,2201,2171,2761,2187,2345,2235,2235,2267,2267,2283,2697,2331,2601,2619,2745,2667,2667,2683,2729,2715,2715,1,1529,1,2633,1,2121,2379,2379,0,2811,1,1353,0,0,0,0,0,0,1,0,1,1289,1,1129,1,0,0,0,0,0,1,1033,1,1001,1,0,0,0,1,0,0,0,1675,0,2475,1081,1,3145,2505,2505,2489,1865,1,3033,1769,1769,1753,425,1737,1099,1547,1545,3051,0,1,3129,1,3113,1849,1849,1339,1339,2843,2089,3099,0,1067,3081,1115,1115,2075,3017,2107,2107,1,0,1,1081,1,3065,1721,1721,201,409,1,2825,233,233,0,0,0,0,1,0,2363,0,1,3001,1,2793,0,0,0,0,1,0,2171,0,1,2041,0,0,1,1017,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 0) 0) PascalGrowth205Case_0_0.target PascalGrowth205Case_0_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 0) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_0_0.nonnegative x hx

end PascalGrowth205Case_0_0

namespace PascalGrowth205Case_0_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,1,2,3,8,12,13,14,16,22,25,26,31,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196]).map vector).toArray
def target : Form := ⟨![12802377945000000000,7550944717500000000,1177733668500000000,6647347861500000000], terms basis (weight [0,111,112,0,0,113,111,114,115,0,113,116,112,25,26,27,28,29,30,31,32,25,33,34,35,36,37,38,31,32,39,40,41,41,115,117,118,45,119,120,121,122,123,51,124,121,53,125,55,126,127,119,128,59,129,130,131,132,124,133,134,135,67,136,137,138,139,140,141,142,45,75,76,55,59,67,143,128,133,144,121,116,145,146,134,147,126,129,139,123,127,83,84,85,86,87,88,85,89,148,91,149,118,150,151,152,138,153,154,142,134,155,137,132,126,139,156,157,154,158,159,159,138,137,136,91,160,139,159,135,151,161,105,105,157,161,160,138,152,127,126,125,127,161,162,124,163,139,164,118,155,134,134,133,142,157,154,162,124,165,149,147,128,166,119,115,146,123,151])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 169 748288838209848848687146377893856783936927044046240 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 15585187096372368167610083510712231 3479317 [13300,25752,-50508]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,265,1,2121,537,537,73,153,1,1497,105,105,0,315,0,779,1,0,1003,0,1,1609,1,1481,331,331,0,0,1,0,859,0,1,601,0,0,1,217,0,0,1,745,443,0,395,0,1,1513,0,283,1,1081,1,1465,1,697,1,249,1,1481,1,233,299,0,1,0,1,393,1,2137,521,521,9,57,1,1561,25,25,0,459,0,1179,1,0,1211,0,1,2009,1,1545,475,475,0,0,1,0,1195,0,1,1129,0,0,1,345,0,0,1,1161,507,0,491,0,1,1577,0,411,1,1225,1,1529,1,1145,1,377,1,1545,1,361,427,0,1,105,1,201,1,715,1259,1259,0,1355,1,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,0,0,0,1227,0,2027,0,1,2537,2457,2457,2441,2425,1,2073,1993,1993,1977,1865,1961,1705,123,121,2475,0,1,2521,1,2505,2409,2409,921,921,1387,795,2491,0,1,2105,1689,1689,809,1449,761,761,1,0,1,0,1,2089,1945,1945,1065,1849,1,1369,1097,1097,0,905,0,729,1,0,1243,0,1,1433,1,1337,873,873,0,0,1,0,139,0,1,827,0,0,1,0,0,0,27,1081,43,2185,939,2329,955,955,971,1771,987,1865,1019,1019,1035,1803,1051,2203,1099,1097,1115,1753,1723,2313,1739,1897,1787,1787,1819,1819,1835,2249,1883,2153,2171,2297,2219,2219,2235,2281,2267,2267,1,1081,1,2185,1,1673,1931,1931,0,2363,1,905,0,0,0,0,0,0,1,0,1,841,1,681,1,0,0,0,0,0,1,585,1,553,1,0,0,0,1,0,0,0,1227,0,2027,633,1,2697,2057,2057,2041,1417,1,2585,1321,1321,1305,185,1289,651,1099,1097,2603,0,1,2681,1,2665,1401,1401,891,891,2395,1641,2651,0,619,2633,667,667,1627,2569,1659,1659,1,0,1,633,1,2617,1273,1273,89,169,1,2377,121,121,0,0,0,0,1,0,1915,0,1,2553,1,2345,0,0,0,0,1,0,1723,0,1,1593,0,0,1,569,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 0) 1) PascalGrowth205Case_0_1.target PascalGrowth205Case_0_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 0) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_0_1.nonnegative x hx

end PascalGrowth205Case_0_1

namespace PascalGrowth205Case_0_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,1,3,8,12,13,14,16,22,25,26,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,73,74,76,79,80,81,82,83,84,90,94,95,96,98,99,100,101,102,103,104,105,107,108,109,110,111,113,115,116,117,119,120,121,122,123,124,125,126,127,128,129,130,131,132,135,143,147,148,149,153,154,155,156,158,160,161,164,174,175,176,177,187,188,189,190,191,192,193,194,195,196]).map vector).toArray
def target : Form := ⟨![22706675724000000000,19475045334000000000,11973775872000000000,10434690894000000000], terms basis (weight [0,167,0,0,168,167,169,170,0,168,171,25,26,27,28,29,30,31,32,25,33,34,35,36,37,38,31,32,39,40,41,41,170,172,173,45,174,175,176,177,178,51,176,53,55,174,179,59,180,181,182,67,183,184,185,45,75,76,55,59,67,186,179,187,176,171,188,189,190,180,183,178,83,84,85,86,87,88,85,89,191,91,192,173,193,194,195,183,196,197,197,91,198,183,197,194,105,105,198,199,183,200,173,201,192,190,179,202,174,170,189,178,194])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 113 10384031689278945291270629379630800 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 10322618466466396079 1074 [-1600,6780]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,233,1,1545,505,505,57,137,1,1193,89,89,0,283,0,715,1,0,827,0,1,1305,1,1177,299,299,0,0,1,0,763,0,1,569,0,0,1,185,0,0,1,697,411,0,363,0,1,1209,0,251,1,857,1,1161,1,665,1,217,1,1177,1,201,267,0,1,0,1,361,1,1561,489,489,9,41,1,1257,25,25,0,427,0,939,1,0,971,0,1,1465,1,1241,443,443,0,0,1,0,955,0,1,889,0,0,1,313,0,0,1,921,475,0,459,0,1,1273,0,379,1,985,1,1225,1,905,1,345,1,1241,1,329,395,0,1,0,1,0,1,1529,1449,1449,841,1401,1,1097,873,873,0,809,0,681,1,0,1003,0,1,1145,1,1081,777,777,0,0,1,0,123,0,1,731,0,0,1,0,0,0,1,857,1,1577,1,1369,1435,1435,0,1611,1,809,0,0,0,0,0,0,1,0,1,745,1,649,1,0,0,0,0,0,1,553,1,521,1,0,0,0,1,0,0,0,987,0,1483,601,1,1801,1513,1513,1497,1129,1,1689,1065,1065,1049,169,1033,619,875,873,1707,0,1,1785,1,1769,1113,1113,795,795,1643,1337,1755,0,587,1737,635,635,1323,1673,1355,1355,1,0,1,601,1,1721,1017,1017,73,153,1,1625,105,105,0,0,0,0,1,0,1419,0,1,1657,1,1593,0,0,0,0,1,0,1387,0,1,1289,0,0,1,537,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 0) 2) PascalGrowth205Case_0_2.target PascalGrowth205Case_0_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 0) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_0_2.nonnegative x hx

end PascalGrowth205Case_0_2

namespace PascalGrowth205Case_0_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,1,3,8,12,13,14,22,25,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,65,67,71,74,76,81,90,95,98,99,100,101,102,103,104,107,119,120,121,122,123,124,125,126,127,128,135,147,153,160,161,174,176,187,191]).map vector).toArray
def target : Form := ⟨![26794851924000000000,27129273534000000000,23894228472000000000,12724577094000000000], terms basis (weight [0,167,0,0,203,167,204,0,203,25,26,27,28,29,30,31,32,25,33,34,35,36,37,38,31,32,39,40,41,41,205,45,206,51,53,55,59,67,207,45,75,76,55,59,67,208,209,83,84,85,86,87,88,85,89,210,91,211,212,91,105,105,213,214,215,216])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 66 69661925353818708304 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 2015103 23 [-6185]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,201,1,969,473,473,57,121,1,793,89,89,0,251,0,571,1,0,603,0,1,905,1,777,267,267,0,0,1,0,587,0,1,505,0,0,1,153,0,0,1,553,379,0,331,0,1,809,0,219,1,617,1,761,1,537,1,185,1,777,1,169,235,0,1,0,1,329,1,985,457,457,9,41,1,857,25,25,0,395,0,683,1,0,715,0,1,953,1,841,411,411,0,0,1,0,699,0,1,633,0,0,1,281,0,0,1,665,443,0,427,0,1,873,0,347,1,729,1,825,1,649,1,313,1,841,1,297,363,0,1,0,1,521,1,1049,745,745,73,137,1,1017,105,105,0,0,0,0,1,0,939,0,1,1033,1,1001,0,0,0,0,1,0,923,0,1,889,0,0,1,489,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 0) 3) PascalGrowth205Case_0_3.target PascalGrowth205Case_0_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 0) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_0_3.nonnegative x hx

end PascalGrowth205Case_0_3

namespace PascalGrowth205Case_1_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [3,197,198,199,200,7,201,8,9,202,203,14,204,205,206,17,18,207,208,209,210,211,25,212,213,214,215,32,216,34,217,218,219,220,221,222,44,223,224,225,226,49,50,51,52,53,54,227,228,57,229,230,58,60,231,232,63,64,233,234,235,236,68,70,237,72,74,238,239,240,78,241,242,243,244,245,84,246,247,248,249,250,89,251,90,91,252,253,96,254,99,100,255,103,256,105,106,257,107,110,111,112,113,258,259,260,261,262,263,264,265,125,266,267,268,129,269,270,132,134,271,272,273,136,137,274,275,276,277,143,147,148,278,149,152,153,279,280,281,282,283,161,284,285,286,287,165,288,167,289,290,291,174,175,176,292,293,294,295,296,297,298]).map vector).toArray
def target : Form := ⟨![-98548714860000000,-2029005336675000000,-8138814683602500000,-11886250372635000000], terms basis (weight [217,3,4,5,6,0,7,8,9,1,10,218,24,14,12,5,15,42,8,0,16,17,81,19,20,2,9,21,22,17,23,22,20,25,26,27,28,29,30,31,32,36,35,34,33,25,32,31,38,37,29,31,28,27,41,42,44,43,45,46,47,48,49,52,51,50,53,48,54,55,56,57,46,58,59,219,220,221,52,64,65,66,67,68,69,70,72,71,222,55,76,75,45,55,53,64,58,68,58,48,65,81,69,56,50,70,57,83,84,85,86,223,90,91,92,44,93,224,106,95,106,97,74,65,98,225,69,63,56,97,102,101,80,74,70,226,103,65,98,104,105,227,100,104,103,70,95,57,56,54,57,104,71,107,79,44,71,109,48,92,60,46])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 162 5845979936520244267668096544161792665979205451230 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 3 ![0,1,0,1] 1 1 1
(.split 0 3 ![2,0,0,3] 2 3 1
(.split 2 3 ![0,0,1,2] 1 2 1
(.split 1 3 ![0,1,0,2] 1 1 1
(.leaf (support 24273000307639621981331259941371679 1779484 [-365,3436,13890]))
(.split 1 2 ![0,3,1,5] 3 1 1
(.split 0 2 ![6,0,7,23] 3 7 1
(.split 1 2 ![0,3,2,7] 3 3 3
(.leaf (support 356600291566992547513837891199352639 13327 [-42367,51653]))
(.leaf (support 3503812863791116755057247210356543 0 [])))
(.leaf (support 258625772523523096329698684878623 17174 [37292,52990])))
(.split 1 0 ![2,1,0,4] 1 1 1
(.leaf (support 258625772523523096329698685140767 22 [49941]))
(.leaf (support 258605965482285787690867816537887 3342 [36521,-64817])))))
(.split 1 3 ![0,3,1,5] 3 1 1
(.split 2 3 ![0,0,2,1] 3 1 2
(.split 2 1 ![0,1,1,2] 3 3 9
(.split 0 3 ![6,0,7,23] 3 7 1
(.split 1 3 ![0,3,2,7] 3 3 3
(.leaf (support 24293283326504099158755156157988671 67 [45293]))
(.leaf (support 3524095273394769001941933879918399 0 [])))
(.leaf (support 2854775751633838233011387755069247 5715 [33268,32193])))
(.split 0 2 ![3,0,7,8] 3 7 2
(.split 1 3 ![0,3,4,8] 3 1 1
(.leaf (support 24293283326504172945740247089217343 7 [-17943]))
(.split 1 2 ![0,3,5,7] 3 1 1
(.leaf (support 3524095887524364152622085196939135 52 [28795]))
(.leaf (support 2875058780207509546125472455917375 0 []))))
(.leaf (support 3524095887566864298036511792627519 6697 [23596,42388]))))
(.split 0 2 ![2,0,7,3] 1 7 1
(.split 2 1 ![0,6,5,10] 3 2 1
(.split 3 1 ![0,1,1,2] 3 3 9
(.leaf (support 2875053828447352404604372792311615 0 []))
(.split 2 3 ![0,2,3,4] 3 6 9
(.split 1 3 ![0,3,5,7] 3 1 1
(.leaf (support 2875058780207510699055773088677759 3892 [39888,65001]))
(.leaf (support 2875058780207509546134268481830719 0 [])))
(.leaf (support 2875058780207509546134268481830719 0 []))))
(.split 2 1 ![0,3,4,5] 3 1 2
(.split 1 3 ![0,2,3,4] 3 6 9
(.leaf (support 2875058780207510699055773088677759 52 [26022]))
(.leaf (support 2875058780207509546134268481830719 0 [])))
(.leaf (support 2875053828447353557534673492049791 52 [22140]))))
(.split 0 3 ![3,0,7,8] 3 7 2
(.split 3 1 ![0,1,1,2] 3 3 9
(.leaf (support 258622989576286919915177376415551 3165 [128,57402]))
(.split 1 3 ![0,3,5,7] 3 1 1
(.leaf (support 2875058780207510699055773155786623 23 [64090]))
(.leaf (support 2875058780207509546134268548939583 7 [-60195]))))
(.leaf (support 258622989576286919915177376415551 16923 [60133,3718])))))
(.split 1 2 ![0,1,1,1] 1 1 1
(.split 0 2 ![2,0,7,3] 1 7 1
(.split 2 3 ![0,6,5,10] 3 2 1
(.split 1 3 ![0,3,2,4] 3 1 2
(.leaf (support 278905399179938590347920720723775 0 []))
(.leaf (support 278910350939505436058661611437887 18 [46853])))
(.split 2 3 ![0,3,4,5] 3 1 2
(.leaf (support 2875053828447352404613168885202751 0 []))
(.leaf (support 2875053828447353557534673492049791 52 [62550]))))
(.split 1 0 ![2,3,3,6] 3 1 1
(.leaf (support 258622989576286919915177376415551 16923 [60133,3718]))
(.split 1 3 ![0,3,2,4] 3 1 2
(.leaf (support 258622987158435271678719772262207 0 []))
(.leaf (support 258622989575696624113614763654975 25095 [39967,58942])))))
(.split 2 1 ![0,2,1,2] 1 1 1
(.split 2 0 ![2,4,2,7] 2 1 1
(.split 1 0 ![2,1,0,4] 1 1 1
(.leaf (support 258601013722147092913824816873247 93 [-17614]))
(.leaf (support 258601013722128646169768220040991 4328718 [19248,-8320,-24681])))
(.split 2 3 ![0,9,4,11] 3 1 1
(.leaf (support 258605967900137426930004590731039 19214 [3330,2423]))
(.split 1 0 ![2,10,2,13] 6 1 1
(.leaf (support 258601013722124034493628217311007 11538 [3745,47777]))
(.leaf (support 258601013722124034493628217302815 2950158 [-15580,22146,-39915])))))
(.split 2 0 ![2,3,3,6] 3 1 1
(.split 1 0 ![2,4,2,7] 2 1 1
(.leaf (support 258601013722147092913824816873247 1113 [62948,-16358]))
(.leaf (support 258602563565029392134248618049311 19218 [334,-8976])))
(.leaf (support 258627322365815676200503198924607 12050 [26505,30475])))))))
(.split 0 2 ![2,0,3,0] 2 3 1
(.split 1 2 ![0,1,1,1] 1 1 1
(.split 3 2 ![2,0,7,3] 1 7 1
(.leaf (support 278905396761493189788381813997439 112 [-36262]))
(.split 1 3 ![2,3,3,6] 3 1 1
(.leaf (support 96342046377938925652910265794367 5127 [-42936,19152]))
(.leaf (support 258603180117211798106740346126143 7 [-21103]))))
(.split 0 1 ![2,6,3,6] 1 6 1
(.split 2 1 ![0,2,1,2] 1 1 1
(.split 2 3 ![2,4,2,7] 2 1 1
(.split 0 3 ![6,4,2,11] 2 7 3
(.leaf (support 96341581999289744737432688533279 11534 [39867,-45754]))
(.leaf (support 96341736892910671092154602364703 1038 [2904,-5457])))
(.leaf (support 96341736892910671093254113992479 5899278 [-17307,26804,-49727])))
(.split 2 3 ![2,3,3,6] 3 1 1
(.split 1 3 ![2,4,2,7] 2 1 1
(.leaf (support 15212098478303980389166342520639 18 [-46776]))
(.leaf (support 96341736892910671093254114033471 23058 [47449,-42982])))
(.leaf (support 258601323207134432299453540532031 0 []))))
(.split 2 3 ![2,3,3,6] 3 1 1
(.split 0 3 ![2,0,1,2] 3 6 9
(.leaf (support 15212098478303980389166342520639 18 [-46776]))
(.leaf (support 15212098478303975869069745782591 22 [5567])))
(.leaf (support 15212407963313801735330283978559 1445639 [14647,52158,-8637])))))
(.split 0 1 ![2,1,0,1] 4 2 2
(.split 2 1 ![2,6,3,6] 1 6 1
(.split 0 2 ![22,36,15,36] 6 5 1
(.split 0 1 ![22,58,15,58] 1 22 1
(.split 0 3 ![102,116,30,203] 2 29 1
(.split 2 3 ![6,4,2,11] 2 7 3
(.leaf (support 96341581999289672679838583496479 27 [-22169]))
(.leaf (support 15211943735799078723831234830111 5833742 [9570,-5909,39625])))
(.leaf (support 15211943584683063041626436280095 2688014 [5945,35797,-9379])))
(.split 1 3 ![102,116,30,203] 2 29 1
(.split 0 2 ![22,46,21,46] 4 22 6
(.leaf (support 15211943509125190290920672116511 10514 [-13207,-48643]))
(.leaf (support 15211943509125185787321044746015 18 [10489])))
(.leaf (support 15211943584683054034427181547295 4649 [-63994,46576]))))
(.split 0 1 ![1,3,0,3] 1 5 2
(.split 2 1 ![22,58,15,58] 1 22 1
(.leaf (support 15211943509125127240525889019679 0 []))
(.leaf (support 15211943509125118233326634147615 1038 [-9012,-17411])))
(.split 0 2 ![22,26,9,26] 22 3 5
(.leaf (support 135701923451104451980959519 1038 [-39509,-16928]))
(.split 0 3 ![6,1,0,7] 2 4 2
(.leaf (support 135701923451104451980959519 1038 [-39509,-16928]))
(.split 0 1 ![3,2,0,2] 7 1 5
(.split 0 2 ![88,70,9,70] 22 1 1
(.leaf (support 19342813277167588306591519 17426 [20400,11895]))
(.leaf (support 19342813277163190260080415 6418 [-51270,-1764])))
(.split 0 2 ![48,29,3,29] 61 1 3
(.split 0 3 ![150,74,7,112] 7 19 3
(.split 1 2 ![88,70,9,70] 22 1 1
(.leaf (support 19342813277167588306591519 17426 [20400,11895]))
(.leaf (support 163328573708967711 18 [-15072])))
(.leaf (support 163328573708967711 11560 [-12356,-61732])))
(.leaf (support 163256005404794655 0 []))))))))
(.split 0 1 ![22,26,9,26] 8 3 1
(.split 2 3 ![2,0,1,2] 3 6 9
(.split 0 1 ![22,36,15,36] 6 22 8
(.split 0 1 ![22,46,21,46] 4 22 6
(.leaf (support 15211943509125190290920672116511 10514 [-13207,-48643]))
(.leaf (support 15211943509125185787321044746015 18 [10489])))
(.leaf (support 58330670995768184799772447 18 [-21813])))
(.split 0 1 ![22,36,15,36] 6 22 8
(.leaf (support 135853039250614965587476287 6689 [17412,-42708]))
(.split 2 0 ![74,78,39,78] 8 6 2
(.leaf (support 58330670995768176209870623 18 [51901]))
(.leaf (support 135701923523163136940638015 13319 [-12116,64698])))))
(.split 2 0 ![14,6,3,6] 1 6 1
(.split 0 3 ![6,1,0,7] 2 4 2
(.split 2 3 ![26,4,2,29] 2 25 3
(.leaf (support 58330670995768184799772447 18 [-21813]))
(.split 2 0 ![146,50,21,98] 7 8 1
(.leaf (support 58028439504835721897197343 18 [26393]))
(.leaf (support 19342813277092821515910943 7952 [-34645,-28989]))))
(.split 0 1 ![48,29,3,29] 61 1 3
(.split 0 1 ![16,13,3,13] 13 16 61
(.split 2 3 ![146,50,21,98] 7 8 1
(.split 0 3 ![130,94,21,112] 7 3 1
(.leaf (support 19342813277167588306591519 4457486 [6737,32362,46998]))
(.leaf (support 19342813277162640504266527 1038 [-4219,64480])))
(.split 2 1 ![73,52,21,52] 13 5 4
(.leaf (support 19342813277162640504266527 1038 [-4219,64480]))
(.leaf (support 163258204964790047 1038 [44649,54638]))))
(.leaf (support 163258204964790047 7442 [-8552,-11802])))
(.leaf (support 19140817328807711 1038 [65361,-44887]))))
(.split 2 3 ![2,0,1,2] 3 6 9
(.split 0 3 ![26,4,2,29] 2 25 3
(.leaf (support 58330670995768184799772447 18 [-21813]))
(.split 1 2 ![50,13,24,52] 1 39 2
(.leaf (support 163256005404852031 22 [58768]))
(.leaf (support 19342813277092821515910943 7952 [-34645,-28989]))))
(.split 1 2 ![50,13,63,13] 1 39 2
(.leaf (support 163256005404720959 1042 [52832,-61461]))
(.split 0 3 ![30,6,11,22] 2 16 2
(.leaf (support 58028439612851744209960767 47 [4523]))
(.split 2 1 ![74,78,39,78] 8 113 39
(.leaf (support 163329123464789791 85 [-34181]))
(.leaf (support 163258754720661311 12551 [59552,-51501])))))))))
(.split 0 3 ![3,0,0,1] 7 1 3
(.split 2 1 ![14,6,3,6] 1 6 1
(.split 1 3 ![6,1,0,7] 2 4 2
(.leaf (support 163256005471944479 22 [19735]))
(.leaf (support 19140817328807711 1038 [25121,-37555])))
(.split 2 3 ![2,0,1,2] 3 6 9
(.leaf (support 163256005471944511 22 [19735]))
(.leaf (support 163256005404720959 1042 [52832,-61461]))))
(.split 2 1 ![14,6,3,6] 1 6 1
(.split 0 2 ![13,2,1,2] 25 1 3
(.leaf (support 310606569247 10510 [18615,50381]))
(.leaf (support 26746655 14 [56222])))
(.split 0 1 ![11,4,2,4] 5 2 3
(.leaf (support 19140817328865087 22 [-58249]))
(.split 0 1 ![13,2,1,2] 15 1 2
(.split 0 2 ![19,2,10,2] 5 15 5
(.leaf (support 19140817328865087 3847 [-15395,21482]))
(.leaf (support 26787647 31 [-33249])))
(.leaf (support 28901183 6151 [-42232,46990])))))))))
(.split 1 2 ![0,1,1,0] 1 1 1
(.split 0 2 ![2,0,3,0] 2 3 1
(.split 3 2 ![0,1,1,1] 1 1 1
(.leaf (support 278905396761477048922501690228479 10561 [-63298,64508]))
(.split 0 3 ![2,6,3,6] 1 6 1
(.split 2 3 ![0,2,1,2] 1 1 1
(.leaf (support 96341736892910671102050207014431 24078 [-358,-39806]))
(.leaf (support 96342046377921068907875530227263 23823 [22553,36156])))
(.leaf (support 15212098478304556859809955642943 17174 [2738,-42584]))))
(.split 0 3 ![2,1,0,1] 4 2 2
(.split 2 3 ![2,6,3,6] 1 6 1
(.split 0 3 ![1,3,0,3] 1 5 2
(.leaf (support 15211943735798781487355323227679 8729 [-52483,-12872]))
(.split 0 2 ![22,36,15,36] 6 5 1
(.leaf (support 15211943735798781487355323227679 2231054 [-1816,-43838,32445]))
(.split 0 2 ![22,26,9,26] 22 3 5
(.leaf (support 58330670995768176193052191 2830 [-7411,11058]))
(.split 1 0 ![4,3,1,2] 1 2 1
(.split 0 3 ![3,2,0,2] 7 1 5
(.leaf (support 163333521511292447 13090 [1999,-49198]))
(.split 0 2 ![48,29,3,29] 61 1 3
(.leaf (support 163329123464781343 85 [-52463]))
(.leaf (support 19140817848901151 0 []))))
(.leaf (support 19342813313196385308778015 4000526 [2795,15448,-35501]))))))
(.split 0 3 ![22,36,15,36] 6 5 1
(.leaf (support 135853039250614965587476031 6689 [17412,-42708]))
(.split 2 0 ![14,6,3,6] 1 6 1
(.split 0 3 ![22,26,9,26] 22 3 5
(.split 2 3 ![110,118,51,118] 22 16 6
(.leaf (support 58028439540864518899383839 25 [-6578]))
(.split 1 0 ![22,30,13,26] 8 2 2
(.leaf (support 163329123464789535 85 [-34181]))
(.split 2 1 ![14,36,33,6] 1 30 1
(.leaf (support 58028439540864518899383871 25 [-14874]))
(.leaf (support 19342813277092821515910687 47 [42953])))))
(.split 1 0 ![4,3,1,2] 1 2 1
(.split 0 3 ![48,29,3,29] 61 1 3
(.split 2 3 ![73,52,21,52] 13 5 4
(.leaf (support 163329123464781343 18190 [55139,-43656]))
(.leaf (support 163258204964789791 14 [-9261])))
(.leaf (support 19140817848901151 0 [])))
(.split 1 3 ![22,30,13,26] 8 2 2
(.leaf (support 163329123464789535 85 [-34181]))
(.leaf (support 163263152750345759 15385 [52342,49691])))))
(.split 0 1 ![14,22,19,6] 1 16 1
(.leaf (support 135853039250614965587476031 9494 [22673,16847]))
(.split 0 2 ![10,2,9,2] 2 16 6
(.leaf (support 135701923523163136940637759 9494 [16987,23413]))
(.split 0 3 ![110,118,51,118] 22 16 6
(.leaf (support 58028439612851744209960511 10287 [38217,58190]))
(.leaf (support 19342813277092821515943487 2351 [45039,54641]))))))))
(.split 0 1 ![2,1,1,0] 4 2 2
(.split 2 3 ![14,6,3,6] 1 6 1
(.split 1 3 ![4,3,1,2] 1 2 1
(.leaf (support 19140815701425695 0 []))
(.leaf (support 19141367604739647 42 [-40088])))
(.split 3 1 ![14,22,19,6] 1 16 1
(.leaf (support 127233260509527807 1310997 [-36301,46516,48394]))
(.leaf (support 19140817328864831 3847 [-51368,58655]))))
(.split 2 3 ![14,6,3,6] 1 6 1
(.split 0 2 ![13,2,1,2] 25 1 3
(.leaf (support 310606568991 10510 [18615,50381]))
(.leaf (support 26746399 6 [29954])))
(.split 0 3 ![11,4,2,4] 5 2 3
(.leaf (support 19140817328864831 7 [-58249]))
(.split 0 3 ![13,2,1,2] 15 1 2
(.split 0 2 ![19,2,10,2] 5 15 5
(.leaf (support 19140817328864831 3847 [16044,-9957]))
(.leaf (support 26787391 31 [-33249])))
(.leaf (support 26803839 2326 [-42232,46990]))))))))
(.split 0 3 ![2,1,0,1] 4 2 2
(.split 0 3 ![1,3,0,3] 1 5 2
(.split 2 3 ![0,3,1,2] 1 2 1
(.split 1 2 ![0,6,1,2] 3 1 1
(.leaf (support 15211943735798790538535034686991 4869 [13282,11074]))
(.split 1 3 ![0,2,0,1] 1 1 1
(.leaf (support 5070738782857156380088677699083 104 [0]))
(.leaf (support 59010691747409037664194059 20 [-54807]))))
(.split 1 2 ![0,2,1,0] 1 1 1
(.split 1 0 ![2,12,3,6] 3 2 1
(.leaf (support 136381944238166071943106079 0 []))
(.leaf (support 136533060319195542715375167 0 [])))
(.split 1 3 ![0,6,1,2] 3 1 1
(.split 2 0 ![2,12,3,6] 3 2 1
(.leaf (support 15211943735798790538526444752399 7429 [8278,23390]))
(.leaf (support 5070738933972955326552817536527 2559749 [-14740,-1363,-51654])))
(.split 2 0 ![2,12,3,6] 3 2 1
(.leaf (support 59010691747409037664194059 20 [-54807]))
(.leaf (support 58557344663569784981425679 20 [26819]))))))
(.split 2 3 ![2,9,3,6] 3 2 1
(.split 0 2 ![16,48,15,33] 3 5 1
(.split 1 2 ![2,12,3,6] 3 1 1
(.leaf (support 136381944229168759703084575 0 []))
(.split 0 1 ![16,112,15,33] 1 64 1
(.leaf (support 59010691747409037664194059 20 [-54807]))
(.leaf (support 59010691773832492513496591 20997 [37265,-19148]))))
(.split 2 1 ![16,112,15,33] 1 64 1
(.split 3 1 ![1,7,0,3] 1 4 1
(.leaf (support 19140678253547019 20 [-48492]))
(.split 0 3 ![3,2,0,2] 7 1 5
(.leaf (support 163333530084445707 85 [-44518]))
(.leaf (support 19140680409943563 42 [-43406]))))
(.split 0 3 ![3,2,0,2] 7 1 5
(.leaf (support 163333521486122511 4002565 [28025,-64494,-53712]))
(.split 0 2 ![48,32,3,29] 112 1 5
(.leaf (support 163333521486122511 20485 [10663,50289]))
(.leaf (support 19213385607941643 0 []))))))
(.split 0 2 ![2,6,5,1] 1 5 1
(.split 1 2 ![0,2,1,0] 1 1 1
(.leaf (support 136533060028713366749974047 20 [58218]))
(.split 3 1 ![2,20,3,6] 1 11 1
(.leaf (support 226673718545139598622735 1285 [-50768,-46782]))
(.leaf (support 59010691773867676884012559 3845 [-13371,-61176]))))
(.split 0 3 ![16,32,9,23] 5 3 1
(.split 3 1 ![2,20,3,6] 1 11 1
(.split 0 1 ![16,80,9,23] 1 48 1
(.leaf (support 151115998934413351059983 1541 [-44731,58265]))
(.leaf (support 19342813313223873090031119 4101 [-789,38858])))
(.leaf (support 58330670995830848346394127 2101253 [-5213,27050,52214])))
(.split 2 0 ![4,3,1,2] 1 9 5
(.split 3 1 ![16,80,9,23] 1 48 1
(.split 2 1 ![4,10,1,2] 1 7 1
(.leaf (support 19140678253547019 20 [-48492]))
(.leaf (support 19140817840508431 9477 [35491,-22026])))
(.leaf (support 163329123439611407 4869 [25652,-40981])))
(.split 3 1 ![16,80,9,23] 1 48 1
(.split 0 1 ![4,10,1,2] 1 7 1
(.leaf (support 151115998934413351059983 1541 [-44731,58265]))
(.leaf (support 19147964664516111 1773317 [-17504,-24497,-27282])))
(.leaf (support 163352213182746127 4198405 [-12222,33004,44830]))))))))
(.split 0 2 ![2,1,1,0] 4 2 2
(.split 3 2 ![2,6,5,1] 1 5 1
(.split 0 2 ![1,3,3,0] 1 5 2
(.leaf (support 226673864912127488163903 9738 [41680,1249]))
(.leaf (support 1161051798241343 11530 [7910,-58235])))
(.split 2 3 ![4,3,1,2] 1 9 5
(.split 0 3 ![6,3,1,2] 1 2 1
(.split 2 1 ![4,10,1,2] 1 7 1
(.leaf (support 1126417182494223 4101 [51884,-40075]))
(.leaf (support 19140815691976207 1380357 [26101,-40307,51818])))
(.split 2 1 ![4,10,1,2] 1 7 1
(.split 3 1 ![6,12,1,2] 1 9 1
(.leaf (support 1126966937780239 1285 [-46184,-53375]))
(.leaf (support 1126417182494223 4101 [1624,47277])))
(.leaf (support 19140815691451919 1445637 [-12398,3500,49361]))))
(.split 3 1 ![4,10,1,2] 1 7 1
(.leaf (support 1161051798241343 11530 [7910,-58235]))
(.leaf (support 19143564470521359 3845 [-29516,62611])))))
(.split 2 3 ![6,3,1,2] 1 2 1
(.split 0 2 ![15,3,1,2] 9 1 1
(.split 2 1 ![6,12,1,2] 1 9 1
(.leaf (support 1576463 6661 [63854,-50135]))
(.leaf (support 35703492111 987909 [35695,-13031,55457])))
(.leaf (support 1576459 1816 [43384,41789])))
(.split 0 3 ![15,3,1,2] 9 1 1
(.split 3 1 ![6,12,1,2] 1 9 1
(.leaf (support 1342180879 7941 [8587,-5914]))
(.leaf (support 1342705167 7941 [-5001,-17312])))
(.split 3 1 ![15,21,1,2] 1 18 1
(.leaf (support 31 6 [-20614]))
(.leaf (support 544303 918021 [13662,-27987,12317])))))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,585,1,2249,873,873,89,313,1,1753,153,153,0,635,0,1115,1,0,1323,0,1,1817,1,1737,651,651,0,0,1,0,1195,0,1,937,0,0,1,537,0,0,1,1065,779,0,683,0,1,1769,0,603,1,1385,1,1721,1,1033,1,569,1,1737,1,553,619,0,0,0,841,681,1,1,1,1,1,1,1,1,1,1,827,763,1499,1435,1,0,0,0,1,1,1,1,747,747,1787,1787,9,0,0,0,1,1481,2171,2171,1,729,2267,2267,1513,1449,0,0,0,0,1,1,811,667,1,1,1,1,1,1465,857,697,1,1,1,713,795,0,0,153,11,409,27,1,43,43,59,251,75,1,107,107,123,299,139,427,187,185,0,233,203,1,219,1,267,267,331,331,347,473,0,377,395,521,443,443,459,505,491,491,1,153,1,409,1,1019,1531,1531,2203,1611,1,1227,1563,1563,0,1643,0,1691,1,0,2137,0,1,1899,1,2075,2219,2219,0,0,1,0,1,0,1,0,0,0,1,0,0,0,0,0,2187,0,1,1,1,1,1,1,1,1,1,1,1,1,2153,1,187,185,0,0,1,1,1,1,1,1,1241,1241,1659,1131,0,0,1,2233,1913,1913,1145,1705,1097,1097,1,0,1,0,1,1,1,1,1401,1,1,1,1,1,0,1,0,1081,1,0,1547,0,1,1673,1,1625,1209,1209,0,0,1,0,283,0,1,1163,0,0,1,0,0,0,0,1385,11,2313,1259,1,1275,1275,1291,1979,1307,1,1339,1339,1355,2027,1371,2331,1419,1417,0,1961,1931,1,1947,1,1995,1995,2043,2043,2059,2377,0,2281,2299,2425,2347,2347,2363,2409,2395,2395,1,1385,1,2313,1,1,2091,2091,2507,2443,1,1,2123,2123,0,2475,0,2539,1,0,1577,1177,1,1049,1,363,2571,2571,0,0,1,905,1,889,1,0,0,0,1,0,0,0,0,0,2187,969,1,1,1,1,1,1,1,1,1,1,1,1,1593,987,1419,1417,0,0,1,1,1,1,1,1,1211,1211,2491,1849,0,0,955,2585,1003,1003,1835,2553,1867,1867,1,0,1,969,1,1,1,1,169,1,1,1,1,1,0,1227,0,1883,1,0,2107,0,1,2521,1,2457,1243,1243,0,0,1,0,2011,0,1,1801,0,0,1,921,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 1) 0) PascalGrowth205Case_1_0.target PascalGrowth205Case_1_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 1) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_1_0.nonnegative x hx

end PascalGrowth205Case_1_0

namespace PascalGrowth205Case_1_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [3,7,202,203,14,207,209,25,214,220,221,222,44,223,224,225,226,49,50,51,52,53,54,227,228,57,229,230,58,60,231,232,63,64,233,234,235,236,68,70,237,72,74,238,239,240,78,241,242,243,244,245,84,246,247,248,249,250,89,251,90,91,252,253,96,254,99,100,255,103,256,105,106,257,107,110,111,112,113,258,259,260,261,262,263,264,265,125,266,267,268,129,269,270,132,134,271,272,273,136,137,274,275,276,277,143,147,148,278,149,152,153,279,280,281,282,283,161,284,285,286,287,165,288,167,289,290,291,174,175,176,292,293,294,295,296,297,298]).map vector).toArray
def target : Form := ⟨![26394925110000000000,17937235434000000000,8097765340500000000,384959529000000000], terms basis (weight [228,0,111,113,229,115,0,146,112,25,26,27,28,29,30,31,32,36,35,34,33,25,32,31,38,37,29,31,28,27,41,115,118,117,45,119,120,121,122,124,51,123,53,121,125,55,126,127,119,128,59,230,231,232,124,133,134,135,67,136,137,138,140,139,233,55,76,75,45,55,53,133,128,136,128,121,134,146,137,126,123,138,127,83,84,85,86,223,148,91,149,118,150,234,162,152,162,154,142,134,155,235,137,132,126,154,159,158,145,142,138,226,160,134,155,161,105,227,157,161,160,138,152,127,126,125,127,161,139,163,116,118,139,165,121,149,129,119])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 138 348447557480349795083290132532226602195128 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 3 ![0,1,0,1] 1 1 1
(.split 0 3 ![1,0,0,5] 1 5 1
(.leaf (support 153098212170862820688005692414 60 [-55133]))
(.leaf (support 171366562014420419385752542 8229 [-8916,-31410])))
(.leaf (support 5454374902556432670023219701 29 [32725])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,201,1,1865,489,489,25,105,1,1369,41,41,0,251,0,731,1,0,939,0,1,1433,1,1353,267,267,0,0,1,0,811,0,1,553,0,0,1,153,0,0,1,681,395,0,299,0,1,1385,0,219,1,1001,1,1337,1,649,1,185,1,1353,1,169,235,0,0,0,457,297,1,1,1,1,1,1,1,1,1,1,443,379,1115,1051,1,0,0,0,1,1,1,1,363,363,1403,1403,9,0,0,0,1,1097,1787,1787,1,345,1883,1883,1129,1065,0,0,0,0,1,1,427,283,1,1,1,1,1,1081,473,313,1,1,1,329,411,0,1,41,1,137,1,635,1147,1147,1819,1227,1,843,1179,1179,0,1259,0,1307,1,0,1753,0,1,1515,1,1691,1835,1835,0,0,1,0,1,0,1,0,0,0,1,0,0,0,0,0,1803,0,1,1,1,1,1,1,1,1,1,1,1,1,1769,1,75,73,0,0,1,1,1,1,1,1,857,857,1275,747,0,0,1,1849,1529,1529,761,1321,713,713,1,0,1,0,1,1,1,1,1017,1,1,1,1,1,0,1,0,697,1,0,1163,0,1,1289,1,1241,825,825,0,0,1,0,91,0,1,779,0,0,1,0,0,0,0,1001,11,1929,875,1,891,891,907,1595,923,1,955,955,971,1643,987,1947,1035,1033,0,1577,1547,1,1563,1,1611,1611,1659,1659,1675,1993,0,1897,1915,2041,1963,1963,1979,2025,2011,2011,1,1001,1,1929,1,1,1707,1707,2123,2059,1,1,1739,1739,0,2091,0,2155,1,0,1193,793,1,665,1,123,2187,2187,0,0,1,521,1,505,1,0,0,0,1,0,0,0,0,0,1803,585,1,1,1,1,1,1,1,1,1,1,1,1,1209,603,1035,1033,0,0,1,1,1,1,1,1,827,827,2107,1465,0,0,571,2201,619,619,1451,2169,1483,1483,1,0,1,585,1,1,1,1,57,1,1,1,1,1,0,843,0,1499,1,0,1723,0,1,2137,1,2073,859,859,0,0,1,0,1627,0,1,1417,0,0,1,537,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 1) 1) PascalGrowth205Case_1_1.target PascalGrowth205Case_1_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 1) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_1_1.nonnegative x hx

end PascalGrowth205Case_1_1

namespace PascalGrowth205Case_1_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [3,7,202,203,207,209,25,220,221,222,44,223,224,225,226,49,50,51,52,53,54,227,228,57,229,230,58,60,231,232,63,64,233,234,235,236,68,237,72,74,238,240,242,243,244,245,84,246,89,252,253,96,254,99,100,255,103,256,106,107,110,112,259,262,263,264,265,125,266,267,268,129,269,270,274,147,148,278,153,279,283,161,286,174,175,176,292,293,294,295,296,297,298]).map vector).toArray
def target : Form := ⟨![34996528098000000000,33297968808000000000,16731327249000000000,7716367326000000000], terms basis (weight [236,0,167,168,170,0,189,25,26,27,28,29,30,31,32,36,35,34,33,25,32,31,38,37,29,31,28,27,41,170,173,172,45,174,175,176,177,51,178,53,176,55,174,179,59,237,238,239,67,184,183,240,55,76,75,45,55,53,179,179,176,189,178,83,84,85,86,223,191,91,192,173,193,241,195,197,196,188,226,198,105,227,198,183,199,171,173,183,201,176,192,180,174])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 93 9894150272043581532342097496 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 4201639495958382 53 [-26884]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,169,1,1289,457,457,25,89,1,1049,41,41,0,219,0,667,1,0,779,0,1,1113,1,1033,235,235,0,0,1,0,715,0,1,521,0,0,1,121,0,0,1,633,363,0,267,0,1,1065,0,187,1,793,1,1017,1,601,1,153,1,1033,1,137,203,0,0,0,425,265,1,1,1,1,1,1,1,1,1,1,411,347,907,843,1,0,0,0,1,1,1,1,331,331,1083,1083,9,0,0,0,1,889,1259,1259,1,313,1307,1307,921,857,0,0,0,0,1,1,395,251,1,1,1,1,1,873,441,281,1,1,1,297,379,0,1,0,1,0,1,1,1,1,809,1,1,1,1,1,0,1,0,649,1,0,939,0,1,1001,1,985,729,729,0,0,1,0,75,0,1,683,0,0,1,0,0,0,1,793,1,1321,1,1,1211,1211,1403,1339,1,1,1243,1243,0,1371,0,1435,1,0,953,697,1,617,1,107,1467,1467,0,0,1,489,1,473,1,0,0,0,1,0,0,0,0,0,1275,553,1,1,1,1,1,1,1,1,1,1,1,1,969,571,827,825,0,0,1,1,1,1,1,1,731,731,1387,1145,0,0,539,1481,587,587,1131,1449,1163,1163,1,0,1,553,1,1,1,1,57,1,1,1,1,1,0,747,0,1179,1,0,1227,0,1,1417,1,1353,763,763,0,0,1,0,1195,0,1,1097,0,0,1,505,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 1) 2) PascalGrowth205Case_1_2.target PascalGrowth205Case_1_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 1) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_1_2.nonnegative x hx

end PascalGrowth205Case_1_2

namespace PascalGrowth205Case_1_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [3,7,202,203,209,220,221,222,44,223,224,225,226,49,50,51,52,53,54,227,228,57,229,230,58,60,231,64,233,235,237,74,240,244,84,246,89,252,254,99,100,255,103,256,262,263,264,265,125,266,267,270,274,148,153,283,161,175,294]).map vector).toArray
def target : Form := ⟨![37774703298000000000,44508724908000000000,22745057049000000000,13289810226000000000], terms basis (weight [236,0,167,203,0,25,26,27,28,29,30,31,32,36,35,34,33,25,32,31,38,37,29,31,28,27,41,205,45,206,51,53,55,59,242,243,67,207,55,76,75,45,55,53,83,84,85,86,223,210,91,244,211,212,226,105,227,213,215])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 59 448697556101309832 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 261114 0 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,137,1,889,425,425,25,73,1,745,41,41,0,187,0,523,1,0,587,0,1,809,1,729,203,203,0,0,1,0,539,0,1,457,0,0,1,89,0,0,1,505,331,0,235,0,1,761,0,155,1,601,1,713,1,489,1,121,1,729,1,105,171,0,0,0,393,233,1,1,1,1,1,1,1,1,1,1,379,315,683,619,1,0,0,0,1,1,1,1,299,299,779,779,9,0,0,0,1,665,875,875,1,281,907,907,697,633,0,0,0,0,1,1,363,219,1,1,1,1,1,649,409,249,1,1,1,265,347,0,1,0,1,473,1,1,1,1,57,1,1,1,1,1,0,555,0,827,1,0,859,0,1,937,1,921,571,571,0,0,1,0,843,0,1,793,0,0,1,441,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 1) 3) PascalGrowth205Case_1_3.target PascalGrowth205Case_1_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 1) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_1_3.nonnegative x hx

end PascalGrowth205Case_1_3

namespace PascalGrowth205Case_2_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,299,198,203,300,14,301,302,17,20,208,209,22,303,304,305,28,306,30,214,33,34,36,307,37,38,308,309,41,42,43,44,45,46,310,48,311,312,50,51,52,54,228,55,57,229,58,60,61,63,313,66,235,236,67,69,71,314,74,315,75,76,78,316,317,318,79,319,320,321,82,322,323,324,248,90,253,325,96,326,98,254,100,101,255,102,327,256,328,329,105,106,257,107,109,330,111,331,113,115,116,118,332,121,333,123,125,126,127,334,335,128,129,336,131,337,133,338,339,136,139,275,340,341,342,343,146,344,345,346,147,148,278,149,151,347,153,348,280,349,159,350,160,161,163,286,166,167,169,351,170,171,352,353,354,174,355,176,178,179,356,293,357,358,184,359,360,188,361,362,363,192,364,365,194,366,367]).map vector).toArray
def target : Form := ⟨![-9205733199855000000,-9130594054432500000,-17008986611265000000,1610842997392500000], terms basis (weight [236,3,6,4,10,11,12,24,14,81,12,79,236,17,10,245,14,6,20,19,46,22,92,17,22,20,24,3,29,28,27,26,25,32,31,30,36,31,39,41,35,37,40,38,30,25,33,34,34,54,52,46,42,48,55,46,53,44,51,56,43,47,57,45,48,50,49,63,66,58,60,79,82,52,66,55,64,71,73,74,59,67,76,67,59,45,77,75,48,58,79,64,80,78,58,42,60,56,71,81,82,57,50,223,88,89,85,87,95,106,70,226,92,103,92,44,90,94,106,97,97,74,69,56,71,246,97,66,70,74,69,102,68,102,101,103,91,71,102,66,104,94,227,105,104,100,104,57,57,56,57,104,106,52,100,98,44,65,107,108,65,64,74,100,97,106,52,92,109,82,58,46,110,42,81,50,94])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 177 191561942591379879953743215683366682295259739004596222 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 0 2 ![2,0,1,0] 2 1 1
(.split 1 2 ![0,2,1,0] 2 1 1
(.split 2 3 ![0,0,2,1] 2 1 1
(.split 1 3 ![0,6,3,4] 3 4 1
(.split 0 3 ![6,0,3,4] 3 4 1
(.split 1 2 ![0,12,24,17] 2 9 1
(.split 0 2 ![12,0,24,17] 4 18 2
(.leaf (support 998706049398513212276236465107308507 28163 [50516,3038]))
(.leaf (support 162299318418646287219381901139931 3151 [-36114,62770])))
(.split 1 3 ![0,2,1,12] 1 32 3
(.leaf (support 162299318418646287219381901139931 3151 [-36114,62770]))
(.leaf (support 162299008931865578443237053107931 17174 [4705,30542]))))
(.split 0 2 ![4,0,8,3] 4 6 2
(.split 1 2 ![0,12,24,17] 2 9 1
(.split 3 2 ![12,0,24,17] 4 18 2
(.leaf (support 334092051506055279859553253293236191 0 []))
(.leaf (support 162299318720877742121939683188703 0 [])))
(.leaf (support 39732102652215051659042820059 1915158 [9471,33120,-46245])))
(.split 1 0 ![9,3,6,2] 1 9 2
(.split 0 2 ![4,0,4,1] 8 2 6
(.leaf (support 38836744372990548718325727 22 [54167]))
(.leaf (support 108649462950207455 0 [])))
(.split 1 2 ![36,48,96,59] 8 9 1
(.leaf (support 38836744372990548718325727 22 [54167]))
(.leaf (support 38836744377494146197950411 1769987 [45429,-13360,59365]))))))
(.split 0 2 ![4,0,8,3] 4 6 2
(.split 1 2 ![0,4,8,3] 2 3 1
(.split 3 2 ![0,12,24,17] 2 9 1
(.leaf (support 334092051506054099412052671753555935 19222 [10119,41228]))
(.leaf (support 162299318719106854692512827379675 27139 [24362,-6772])))
(.split 1 0 ![12,16,32,9] 8 3 1
(.leaf (support 162299318719106854692512827379675 27139 [24362,-6772]))
(.leaf (support 486818027120029268780564402079691 6490371 [30274,35732,-52183]))))
(.split 0 2 ![4,0,4,1] 8 2 6
(.split 1 2 ![12,16,32,9] 8 3 1
(.leaf (support 116510228296744570609930203 23811 [12204,12041]))
(.leaf (support 38836744386505195890870219 2307 [-47542,-38119])))
(.split 0 3 ![12,6,9,4] 12 2 2
(.leaf (support 38836744386505195890870219 2307 [-47542,-38119]))
(.leaf (support 112027575119710159 16908 [-24092,57474]))))))
(.split 0 2 ![1,0,2,0] 2 6 4
(.split 1 3 ![0,4,8,3] 2 3 1
(.split 0 2 ![1,0,5,0] 1 3 1
(.split 0 3 ![1,0,9,2] 1 2 1
(.leaf (support 503491132658983587348409005736136655 5 [-59382]))
(.leaf (support 503491131416207844496335439939964879 9733 [-25941,36034])))
(.split 0 3 ![3,0,10,2] 3 2 1
(.split 2 3 ![3,0,19,2] 3 2 1
(.leaf (support 334741166598758038160749450912272351 7003 [-52676,40831]))
(.leaf (support 167289909826077755548983603599708111 27141 [31408,31745])))
(.split 0 2 ![1,0,3,0] 2 1 3
(.leaf (support 1135934361391388748448134827282399 24598 [64292,25126]))
(.leaf (support 162378700416108568098666765557727 22294 [54881,3903])))))
(.split 1 2 ![0,1,2,0] 1 3 2
(.split 0 2 ![1,0,5,0] 1 3 1
(.leaf (support 503491131416207844496335439939964879 44 [59515]))
(.split 0 2 ![1,0,3,0] 2 1 3
(.leaf (support 167289433834505872861424017362325455 0 []))
(.leaf (support 119423586895204707088755265487 0 []))))
(.leaf (support 581342515065646266024134607 21516 [33872,-4286]))))
(.split 0 3 ![4,0,8,3] 4 6 2
(.split 1 3 ![0,4,8,3] 2 3 1
(.split 2 3 ![3,0,10,2] 3 2 1
(.leaf (support 1785131783151942171979983528857567 2374934 [17945,46576,-55359]))
(.leaf (support 119423586286462152656340062159 5 [-26791])))
(.split 1 0 ![12,16,32,9] 8 3 1
(.leaf (support 40196632402725411519269375967 0 []))
(.leaf (support 40195423772197815062796109775 12 [44735]))))
(.split 0 3 ![4,0,4,1] 8 2 6
(.split 1 3 ![12,16,32,9] 8 3 1
(.leaf (support 271857495876813972368723935 17174 [11830,-54277]))
(.leaf (support 116510232894917045672413135 19468 [-8542,40230])))
(.split 0 2 ![1,0,1,0] 2 2 6
(.leaf (support 39139275587485957844043719 84748 [-6405,-39533,38367]))
(.leaf (support 112027575119710159 16908 [-24092,57474])))))))
(.split 1 3 ![0,1,0,5] 1 5 1
(.split 2 3 ![0,2,1,12] 1 12 1
(.split 0 3 ![6,0,3,4] 3 4 1
(.leaf (support 38837924961233257051668475 0 []))
(.split 0 1 ![26,4,13,20] 13 4 1
(.leaf (support 38836744374116139267735291 0 []))
(.split 0 2 ![16,2,9,12] 32 4 4
(.leaf (support 39731518849648472674590752507 0 []))
(.leaf (support 36028850240430047 0 [])))))
(.split 2 1 ![0,30,13,20] 13 4 1
(.split 0 1 ![26,4,13,20] 13 4 1
(.leaf (support 39731498180082017451725499099 2896 [48213,-33101]))
(.split 0 2 ![56,30,41,20] 56 2 2
(.split 0 3 ![112,74,89,124] 32 112 16
(.leaf (support 39731498180082017451725499099 2896 [20216,-4216]))
(.leaf (support 38836744376388037500407515 0 [])))
(.split 0 3 ![16,2,9,12] 32 4 4
(.split 2 3 ![112,74,89,124] 32 112 16
(.leaf (support 39731518849657479908339449595 0 []))
(.leaf (support 108649875398922187 5 [-47237])))
(.leaf (support 36028850238328783 4357 [-12406,12233])))))
(.split 2 3 ![0,6,3,4] 32 4 12
(.split 0 1 ![56,30,41,20] 56 2 2
(.split 0 3 ![112,74,89,124] 32 112 16
(.leaf (support 40970042682277205041211968219 17678 [3392,-46267]))
(.leaf (support 40045667900298256328624843 0 [])))
(.split 0 2 ![12,6,9,4] 12 2 2
(.split 0 3 ![48,30,39,52] 32 24 8
(.split 1 3 ![112,74,89,124] 32 112 16
(.leaf (support 40970042682277064303723612891 8718 [-24693,-59448]))
(.leaf (support 38836744385396338414258907 0 [])))
(.leaf (support 38836742071670928193555147 0 [])))
(.split 0 3 ![16,2,9,12] 32 4 4
(.split 2 3 ![48,30,39,52] 32 24 8
(.split 1 3 ![112,74,89,124] 32 112 16
(.leaf (support 40969439999476928704657719035 0 []))
(.leaf (support 108649875398922187 5 [-47237])))
(.leaf (support 151115838353503859445723 0 [])))
(.leaf (support 108649600521015263 0 [])))))
(.split 0 1 ![56,30,41,20] 56 2 2
(.leaf (support 151115844002794602431179 41 [33616]))
(.split 0 3 ![12,6,9,4] 12 2 2
(.leaf (support 151115844002794602955467 86 [48818]))
(.leaf (support 36028850238326735 0 [])))))))
(.split 0 3 ![26,4,13,20] 13 4 1
(.split 1 3 ![0,1,0,1] 4 1 5
(.split 2 3 ![0,30,13,20] 13 4 1
(.leaf (support 39732102642991824766312852187 21766 [28991,45137]))
(.leaf (support 40045667899167956227656395 3333 [26336,-9554])))
(.split 1 0 ![26,20,13,20] 16 1 1
(.leaf (support 40045667899167956227656395 3333 [26336,-9554]))
(.leaf (support 115425066049145035 18438 [-21647,-52060]))))
(.split 1 0 ![4,1,2,0] 1 2 1
(.split 0 2 ![4,2,3,0] 4 2 2
(.leaf (support 108649600521013195 6924 [-64074,-53723]))
(.leaf (support 36028850237018063 5 [-19623])))
(.split 1 3 ![26,20,13,20] 16 1 1
(.leaf (support 108649600521013195 6924 [-64074,-53723]))
(.leaf (support 36592006483083979 12 [55121])))))))
(.split 1 3 ![0,3,0,2] 3 2 1
(.split 2 3 ![6,0,3,4] 3 4 1
(.split 0 3 ![3,0,0,2] 3 2 1
(.split 2 1 ![6,18,3,16] 3 18 3
(.leaf (support 6244252975620826638341204203 7941 [-24777,-7213]))
(.leaf (support 49717078203220593476315387 20746 [47821,-3546])))
(.split 0 1 ![3,3,0,2] 3 1 1
(.leaf (support 113173231879923963 15378 [43454,-22240]))
(.leaf (support 4925691 6410 [-64253,61539]))))
(.split 0 1 ![3,3,0,2] 3 1 1
(.split 2 1 ![8,3,4,2] 4 1 1
(.split 0 3 ![3,1,1,2] 4 4 12
(.split 3 1 ![6,6,3,8] 3 6 3
(.leaf (support 113173266235460299 2054 [49288,-16574]))
(.leaf (support 36591869044133835 5 [-43757])))
(.leaf (support 36612038210422987 1704966 [-812,-58856,-30737])))
(.split 0 2 ![15,3,6,2] 1 6 1
(.leaf (support 36028850237018063 5 [-38595]))
(.leaf (support 36028884194101963 2309 [9320,34573]))))
(.split 1 2 ![15,3,6,2] 1 6 1
(.split 0 2 ![3,0,1,0] 1 1 1
(.leaf (support 17718775759 2232581 [11624,-31399,-7004]))
(.split 0 1 ![21,3,6,2] 6 1 1
(.leaf (support 17717727199 8726 [24182,32067]))
(.leaf (support 2035679 534 [-28065,43453]))))
(.split 0 3 ![10,0,3,4] 4 1 1
(.leaf (support 36028884194101963 2309 [9320,34573]))
(.leaf (support 724939 590339 [52250,8071,50928]))))))
(.split 2 3 ![8,3,4,2] 4 1 1
(.split 0 2 ![15,3,4,2] 7 1 1
(.leaf (support 86100738251 11786 [24762,-7108]))
(.leaf (support 75 518 [62652,-62483])))
(.split 1 2 ![4,1,2,0] 1 2 1
(.split 0 2 ![3,0,1,0] 1 1 1
(.leaf (support 538904527 56 [-61162]))
(.split 0 3 ![15,3,4,2] 7 1 1
(.leaf (support 17717725135 21 [39238]))
(.leaf (support 985031 0 []))))
(.leaf (support 721867 3 [62000]))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,649,473,1,1,1,1,1,1,1,1,1,1,603,555,1211,875,1,0,0,0,1,1,1,1,539,539,1659,1659,201,0,0,0,1,1017,1787,1787,1,521,2283,2283,1321,905,0,0,0,0,1,1,587,459,1,1,1,1,1,937,777,489,1,1,1,505,571,0,1,1,1,1,1,2297,633,633,0,0,1,1705,0,0,0,0,0,0,1,0,1307,1339,1,2185,1,1673,0,0,0,0,1,9,1291,1355,1,1369,0,0,1,729,0,0,1,1,683,699,619,651,1,1689,0,0,1,1385,1,1721,1,1401,1,761,1,1673,1,745,667,715,1,1,1,1,27,441,59,59,0,0,43,281,0,0,0,0,0,0,91,89,107,169,123,425,139,265,0,0,0,0,219,377,251,313,299,409,0,0,347,393,0,0,1,1,1,1,1,811,1467,1467,0,0,1,1099,0,0,0,0,0,0,1,0,2073,0,1,1755,1,1931,0,0,0,0,1,0,2473,0,1,2347,0,0,1,2379,0,0,1387,0,2171,1819,1,2665,2585,2585,2569,2521,1,2233,2121,2121,2089,1961,2057,1769,91,89,2603,0,1,2649,1,2633,2489,2489,1081,1081,1563,955,2619,0,1,2249,1737,1737,1001,1625,793,793,1,0,1,1819,1,2265,2137,2137,1241,1993,1,1609,1257,1257,0,1145,0,857,1,0,1515,0,1,1641,1,1593,1129,1129,0,0,1,0,251,0,1,891,0,0,1,1835,0,0,1,1,1,1,1179,2457,1227,1227,0,0,1195,2041,0,0,0,0,0,0,1259,1257,1275,1945,1899,2441,1915,2025,0,0,0,0,1979,2393,2011,2329,2315,2425,0,0,2363,2409,0,0,1,1,1,1,1,1881,2107,2107,0,0,1,1161,0,0,0,0,0,0,1,0,1433,1113,1,1049,1,155,0,0,0,0,1,921,1529,841,1,331,0,0,1,363,0,0,1387,0,2171,985,1,2825,2217,2217,2201,1577,1,2713,1481,1481,1449,185,1417,1035,1259,1257,2731,0,1,2809,1,2793,1545,1545,0,0,2507,1849,2779,0,827,2745,1067,1067,1803,2681,0,0,1,0,1,985,1,2761,1497,1497,73,233,1,2553,89,89,0,0,0,0,1,0,2155,0,1,2697,1,2537,0,0,0,0,1,0,2011,0,1,1865,0,0,1,969,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 2) 0) PascalGrowth205Case_2_0.target PascalGrowth205Case_2_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 2) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_2_0.nonnegative x hx

end PascalGrowth205Case_2_0

namespace PascalGrowth205Case_2_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,300,14,20,209,22,304,305,33,36,41,42,43,44,45,46,310,48,311,312,50,51,52,54,228,55,57,229,58,60,61,63,313,66,235,236,67,69,71,314,74,315,75,76,78,316,317,318,79,319,320,321,82,322,323,324,248,90,253,325,96,326,98,254,100,101,255,102,327,256,328,329,105,106,257,107,109,330,111,331,113,115,116,118,332,121,333,123,125,126,127,334,335,128,129,336,131,337,133,338,339,136,139,275,340,341,342,343,146,344,345,346,147,148,278,149,151,347,153,348,280,349,159,350,160,161,163,286,166,167,169,351,170,171,352,353,354,174,355,176,178,179,356,293,357,358,184,359,360,188,361,362,363,192,364,365,194,366,367]).map vector).toArray
def target : Form := ⟨![10107083559000000000,2093089758000000000,-12621766338000000000,4919388406500000000], terms basis (weight [236,113,114,146,116,236,113,115,119,149,29,28,27,26,25,32,31,30,36,31,39,41,35,37,40,38,30,25,33,34,34,125,124,119,115,121,55,119,53,118,51,126,117,120,127,45,121,123,122,132,135,128,129,116,147,124,135,55,133,139,141,142,59,67,76,67,59,45,143,75,121,128,116,133,145,144,128,115,129,126,139,146,147,127,123,223,88,89,85,87,152,162,138,226,149,160,149,118,148,151,162,154,154,142,137,126,139,247,154,135,138,142,137,159,136,159,158,160,91,139,159,135,161,151,227,105,161,157,161,127,127,126,127,161,162,124,157,155,118,134,163,164,134,133,142,157,154,162,124,149,165,147,128,119,166,115,146,123,151])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 159 730750818601150054755184996350733498745955425246 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,2,1] 2 1 1
(.leaf (support 44434022428407814964134750927647 48 [-40253]))
(.leaf (support 4455967447477122135041819769823 12080 [21043,-59288])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,361,185,1,1,1,1,1,1,1,1,1,1,315,267,923,587,1,0,0,0,1,1,1,1,251,251,1371,1371,89,0,0,0,1,729,1499,1499,1,233,1995,1995,1033,617,0,0,0,0,1,1,299,171,1,1,1,1,1,649,489,201,1,1,1,217,283,0,1,1,1,1,1,2009,345,345,0,0,1,1417,0,0,0,0,0,0,1,0,1019,1051,1,1897,1,1385,0,0,0,0,1,9,1003,1067,1,1081,0,0,1,441,0,0,1,1,395,411,331,363,1,1401,0,0,1,1097,1,1433,1,1113,1,473,1,1385,1,457,379,427,1,1,1,1,1,523,1179,1179,0,0,1,811,0,0,0,0,0,0,1,0,1785,0,1,1467,1,1643,0,0,0,0,1,0,2185,0,1,2059,0,0,1,2091,0,0,1099,0,1883,1531,1,2377,2297,2297,2281,2233,1,1945,1833,1833,1801,1673,1769,1481,43,41,2315,0,1,2361,1,2345,2201,2201,793,793,1275,667,2331,0,1,1961,1449,1449,713,1337,505,505,1,0,1,1531,1,1977,1849,1849,953,1705,1,1321,969,969,0,857,0,569,1,0,1227,0,1,1353,1,1305,841,841,0,0,1,0,123,0,1,603,0,0,1,1547,0,0,1,1,1,1,891,2169,939,939,0,0,907,1753,0,0,0,0,0,0,971,969,987,1657,1611,2153,1627,1737,0,0,0,0,1691,2105,1723,2041,2027,2137,0,0,2075,2121,0,0,1,1,1,1,1,1593,1819,1819,0,0,1,873,0,0,0,0,0,0,1,0,1145,825,1,761,1,59,0,0,0,0,1,633,1241,553,1,139,0,0,1,155,0,0,1099,0,1883,697,1,2537,1929,1929,1913,1289,1,2425,1193,1193,1161,73,1129,747,971,969,2443,0,1,2521,1,2505,1257,1257,0,0,2219,1561,2491,0,539,2457,779,779,1515,2393,0,0,1,0,1,697,1,2473,1209,1209,25,105,1,2265,41,41,0,0,0,0,1,0,1867,0,1,2409,1,2249,0,0,0,0,1,0,1723,0,1,1577,0,0,1,681,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 2) 1) PascalGrowth205Case_2_1.target PascalGrowth205Case_2_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 2) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_2_1.nonnegative x hx

end PascalGrowth205Case_2_1

namespace PascalGrowth205Case_2_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,300,14,20,209,22,304,305,33,36,41,42,43,44,45,46,310,48,311,312,50,51,52,54,228,55,57,229,58,60,61,66,235,236,67,69,71,314,74,75,76,316,317,318,79,321,82,322,323,90,325,96,98,254,100,101,255,102,327,256,328,329,105,257,107,109,330,111,113,115,116,332,121,333,123,125,126,128,129,336,131,337,133,338,342,343,148,149,151,347,153,348,280,350,160,161,355,178,179,188,361,362,363,192,364,365,194,366,367]).map vector).toArray
def target : Form := ⟨![16949100168000000000,12151020333000000000,-9167871666000000000,7041319329000000000], terms basis (weight [236,168,169,189,171,236,168,170,174,192,29,28,27,26,25,32,31,30,36,31,39,41,35,37,40,38,30,25,33,34,34,174,170,176,55,174,53,173,51,172,175,45,176,178,177,179,180,171,190,55,183,185,59,67,76,67,59,45,186,75,176,179,171,188,187,179,170,180,183,189,190,178,223,88,89,85,87,226,192,198,192,173,191,194,183,195,197,197,196,198,91,183,197,194,227,105,173,199,200,192,201,190,179,174,202,170,189,178,194])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 109 648975828401825145961908438178782 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 660309095521156063 0 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,361,185,1,1,1,1,1,1,1,1,1,1,315,267,795,555,1,0,0,0,1,1,1,1,251,251,1163,1163,89,0,0,0,1,665,1243,1243,1,233,1515,1515,873,585,0,0,0,0,1,1,299,171,1,1,1,1,1,617,489,201,1,1,1,217,283,0,1,1,1,1,1,1529,345,345,0,0,1,1209,0,0,0,0,0,0,1,0,859,891,1,1449,1,1177,0,0,0,0,1,9,843,907,1,921,0,0,1,441,0,0,1,1,395,411,331,363,1,1193,0,0,1,937,1,1225,1,953,1,473,1,1177,1,457,379,427,1,0,1,1275,1,1497,1401,1401,809,1353,1,1129,825,825,0,761,0,537,1,0,1051,0,1,1145,1,1113,745,745,0,0,1,0,123,0,1,571,0,0,1,1291,0,0,1,1,1,1,1,1337,1387,1387,0,0,1,777,0,0,0,0,0,0,1,0,985,729,1,697,1,59,0,0,0,0,1,601,1065,521,1,139,0,0,1,155,0,0,939,0,1435,649,1,1737,1481,1481,1465,1097,1,1625,1017,1017,1001,73,969,683,827,825,1643,0,1,1721,1,1705,1081,1081,0,0,1547,1305,1691,0,507,1657,715,715,1259,1593,0,0,1,0,1,649,1,1673,1033,1033,25,105,1,1577,41,41,0,0,0,0,1,0,1419,0,1,1609,1,1561,0,0,0,0,1,0,1371,0,1,1321,0,0,1,633,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 2) 2) PascalGrowth205Case_2_2.target PascalGrowth205Case_2_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 2) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_2_2.nonnegative x hx

end PascalGrowth205Case_2_2

namespace PascalGrowth205Case_2_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,300,14,22,304,41,42,43,44,45,46,310,48,311,312,50,51,52,54,228,55,57,229,58,60,61,67,71,74,75,76,316,90,98,254,100,101,255,102,327,256,107,121,333,123,125,126,128,133,343,151,153,160,161,178,179,361,364]).map vector).toArray
def target : Form := ⟨![22256838168000000000,21999750633000000000,-6166810266000000000,10196674329000000000], terms basis (weight [236,203,204,236,203,29,28,27,26,25,32,31,30,36,31,39,41,35,37,40,38,30,25,33,34,34,55,53,51,205,206,45,55,59,67,76,67,59,45,208,75,209,223,88,89,85,87,226,210,211,212,91,227,105,213,214,215,216])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 58 272206644394897622 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 89055 0 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,281,105,1,1,1,1,1,1,1,1,1,1,235,187,523,427,1,0,0,0,1,1,1,1,171,171,683,683,57,0,0,0,1,505,763,763,1,153,843,843,569,441,0,0,0,0,1,1,219,91,1,1,1,1,1,457,409,121,1,1,1,137,203,0,1,1,1,1,1,857,265,265,0,0,1,729,0,0,0,0,0,0,1,0,555,587,1,825,1,697,0,0,0,0,1,9,539,603,1,617,0,0,1,361,0,0,1,1,315,331,251,283,1,713,0,0,1,633,1,745,1,649,1,393,1,697,1,377,299,347,1,0,1,489,1,921,665,665,25,73,1,889,41,41,0,0,0,0,1,0,811,0,1,905,1,873,0,0,0,0,1,0,795,0,1,777,0,0,1,473,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 2) 3) PascalGrowth205Case_2_3.target PascalGrowth205Case_2_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 2) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_2_3.nonnegative x hx

end PascalGrowth205Case_2_3

namespace PascalGrowth205Case_3_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [3,368,369,13,203,14,370,371,301,372,373,374,375,22,23,376,304,377,26,28,306,378,379,380,307,381,382,37,39,383,384,221,385,42,386,387,388,389,49,50,51,52,53,54,227,57,229,230,58,59,60,390,391,392,393,235,394,70,237,71,72,73,238,395,75,240,78,396,317,397,321,322,398,399,400,401,402,95,253,96,403,404,326,405,406,254,99,100,101,255,103,256,257,107,109,110,258,115,116,407,408,409,410,411,412,125,413,335,414,129,415,131,416,270,417,418,419,420,421,141,422,342,423,146,344,424,278,149,151,152,153,425,156,426,427,428,161,429,430,351,431,432,170,172,433,292,178,179,181,434,435,436,437]).map vector).toArray
def target : Form := ⟨![142928165040000000,379387307640000000,-6987630633097500000,-11491002583830000000], terms basis (weight [236,3,6,79,12,218,0,1,4,7,5,24,17,19,248,14,81,12,0,5,8,15,20,22,22,20,19,17,2,9,25,26,27,28,29,30,31,32,29,28,27,26,25,32,31,30,36,31,35,38,34,41,46,54,46,52,45,47,51,53,55,48,48,42,44,50,56,43,49,57,221,220,74,59,58,52,66,249,74,222,67,72,64,68,65,55,53,51,47,45,55,76,48,58,64,68,56,65,69,57,70,83,84,85,86,223,92,95,92,44,106,56,100,224,91,90,106,56,100,44,97,97,74,65,69,98,70,74,102,80,226,103,65,98,104,105,227,104,57,57,104,100,56,103,70,44,71,79,71,92,48,60,46])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 153 11406696417210267794109238398723737715396575038 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 3 ![0,1,0,1] 1 1 1
(.split 2 3 ![0,0,1,1] 1 1 1
(.split 0 3 ![2,0,0,3] 2 3 1
(.split 1 3 ![0,1,0,2] 1 1 1
(.split 0 3 ![1,0,0,5] 1 7 2
(.split 2 3 ![0,0,1,2] 1 1 1
(.split 1 3 ![0,1,0,5] 1 3 1
(.leaf (support 395367704272820767085896157492215 18 [52370]))
(.leaf (support 395357800752488028292424000205811 12050 [-31700,42266])))
(.split 2 1 ![0,1,2,4] 2 1 1
(.split 2 0 ![1,2,4,13] 4 2 2
(.leaf (support 394086126847127509719015447393267 18961 [10695,-20354]))
(.leaf (support 30271641916832832957788031087415 7 [-52176])))
(.split 2 0 ![1,0,4,9] 4 1 1
(.split 1 0 ![1,2,4,13] 4 2 2
(.leaf (support 395357490663034617582459287369719 0 []))
(.leaf (support 395357495498719305181714200721271 0 [])))
(.leaf (support 354792521548837266684990497552183 0 [])))))
(.split 2 3 ![1,0,4,9] 4 1 1
(.leaf (support 8720304785424746939210534876151 10258 [35429,-11910]))
(.split 2 1 ![0,1,2,4] 2 1 1
(.split 2 0 ![4,1,2,10] 1 2 1
(.leaf (support 8720304785424746939210534876151 10258 [35429,-11910]))
(.leaf (support 29003991316604459441103252026231 11066 [-4384,43043])))
(.split 2 0 ![2,0,3,6] 3 1 1
(.leaf (support 8715198282688907769419176671095 35 [46137]))
(.leaf (support 30271492010327357455266251339575 0 []))))))
(.split 2 0 ![2,0,3,6] 3 1 1
(.split 0 3 ![2,1,0,5] 1 1 1
(.split 2 3 ![2,1,3,8] 1 1 1
(.leaf (support 8081528026967011575737335215091 1594 [49797,-849]))
(.leaf (support 8081372944452290597340820861811 3350 [53799,50087])))
(.split 1 0 ![2,1,0,4] 1 1 1
(.leaf (support 3010770537977679652993141372919 103 [18671]))
(.leaf (support 8081372944452290597340820861811 3350 [53799,50087]))))
(.split 2 3 ![0,1,2,4] 2 1 1
(.split 1 2 ![0,2,2,5] 2 2 2
(.leaf (support 29002753376562859210619882369843 13063 [-60824,45145]))
(.split 0 3 ![2,1,3,8] 1 1 1
(.leaf (support 8715353327081702737255170110259 406279 [-62690,33257,31838]))
(.leaf (support 8081372982231222460315162440503 3847 [-58038,58559]))))
(.leaf (support 8081372982231222460315162440503 22 [58559])))))
(.split 0 2 ![2,0,1,1] 4 2 2
(.split 0 2 ![1,0,3,3] 1 5 2
(.split 2 1 ![0,1,1,2] 1 1 1
(.split 0 1 ![1,3,3,6] 1 3 1
(.split 2 3 ![4,1,1,8] 1 2 1
(.split 0 3 ![5,1,1,9] 1 7 3
(.leaf (support 3010768120964754789676689970163 21 [-22169]))
(.leaf (support 3010770543539372991371187909427 3847 [-59096,48055])))
(.split 3 2 ![2,1,1,5] 2 2 4
(.leaf (support 3010770543539372991371187909427 5312263 [-56465,57228,-19205]))
(.leaf (support 3010770543539372991371187909427 3847 [-58277,50911]))))
(.split 0 3 ![1,0,1,2] 3 3 9
(.split 1 3 ![5,1,1,9] 1 7 3
(.split 2 3 ![4,1,1,8] 1 2 1
(.leaf (support 3010770537977643624196122408823 0 []))
(.split 1 2 ![5,3,3,13] 2 4 2
(.leaf (support 8081372982231222460315162440503 3847 [-63340,-9419]))
(.leaf (support 3010770537682495719016769647607 0 []))))
(.split 3 2 ![5,3,3,13] 2 4 2
(.leaf (support 3010770543539372991371190006583 24583 [-44904,-18364]))
(.leaf (support 3010770543539372991371190006583 7 [-49323]))))
(.leaf (support 8081372982231222460315164505911 0 []))))
(.split 0 3 ![1,0,1,2] 3 3 9
(.split 2 3 ![2,0,3,6] 3 1 1
(.split 1 3 ![4,1,1,8] 1 2 1
(.leaf (support 3010770538051430600490960680951 0 []))
(.leaf (support 8081372982231222460315162440503 3847 [-63340,-9419])))
(.leaf (support 8715198584616000403076697323319 0 [])))
(.leaf (support 8715198584617081266987266242359 0 []))))
(.split 0 3 ![8,0,3,6] 3 1 1
(.split 0 1 ![8,15,3,21] 1 15 1
(.split 2 3 ![1,0,1,2] 3 3 9
(.leaf (support 3010770538816970479687343862647 22 [50464]))
(.leaf (support 3010770538816970479687343862583 22 [50464])))
(.split 2 3 ![1,0,1,2] 3 3 9
(.leaf (support 97944242046282673132729207 19478 [-55092,47945]))
(.leaf (support 97944242046282673132729143 19478 [-55092,47945]))))
(.split 3 1 ![8,15,3,21] 1 15 1
(.split 0 1 ![2,5,1,6] 1 5 1
(.leaf (support 3010768120964754789693870854963 0 []))
(.leaf (support 158554269270574957877400466231 0 [])))
(.leaf (support 20554100124592371308229427 37 [3311])))))
(.split 0 1 ![2,1,0,1] 4 2 2
(.split 2 1 ![2,5,1,6] 1 5 1
(.split 0 1 ![1,3,0,3] 1 5 2
(.leaf (support 3010768120964754789676689970163 21 [-22169]))
(.split 0 3 ![10,2,0,11] 2 3 1
(.leaf (support 2693855469727105396235199902707 0 []))
(.split 0 2 ![30,19,1,20] 14 1 1
(.split 0 2 ![10,17,3,20] 2 40 14
(.leaf (support 97944242118340266632729587 0 []))
(.leaf (support 1208925827516869152396083 7687 [-34939,-61745])))
(.split 0 1 ![3,2,0,2] 7 1 5
(.leaf (support 1208925827516869152396083 7687 [-34939,-61745]))
(.leaf (support 7884604573537267 0 []))))))
(.split 2 3 ![8,0,3,6] 3 1 1
(.split 0 3 ![10,2,0,11] 2 3 1
(.leaf (support 20554100124733177516061491 8199 [-63982,-51210]))
(.split 0 1 ![30,19,1,20] 14 1 1
(.split 0 1 ![10,17,3,20] 2 40 14
(.leaf (support 20554100124592371308229427 7687 [-25924,-21455]))
(.leaf (support 7884647791645491 3935751 [-32077,18129,-58281])))
(.leaf (support 7884613365855027 594951 [-36959,49662,10281]))))
(.leaf (support 7884613431907123 3861 [-32745,-61622]))))
(.split 0 3 ![3,0,0,1] 7 1 3
(.split 2 3 ![8,0,3,6] 3 1 1
(.split 1 3 ![6,1,0,7] 2 4 2
(.leaf (support 1208925827499243079596023 4626 [54792,26955]))
(.leaf (support 7882414342599539 22 [49451])))
(.leaf (support 6756505845822263 790279 [-8869,16670,55269])))
(.split 0 2 ![4,0,1,1] 2 1 1
(.leaf (support 2252906218451767 3847 [-6482,14627]))
(.leaf (support 13423411 462343 [-7776,-49442,39827])))))))
(.split 0 1 ![2,1,0,1] 4 2 2
(.split 0 2 ![2,1,3,1] 1 3 1
(.split 2 1 ![0,2,1,2] 1 2 1
(.split 0 1 ![2,9,3,9] 1 8 1
(.leaf (support 3010768163466089164317687305011 14872 [-17595,16589]))
(.split 0 3 ![2,1,11,9] 1 8 1
(.leaf (support 3010770581317620307184979825459 8216 [48414,56448]))
(.split 0 2 ![2,17,11,17] 1 8 1
(.leaf (support 3010770581317620307184988214035 0 []))
(.leaf (support 1230176477094901579535127 18955 [28673,2123])))))
(.split 1 2 ![0,1,4,1] 1 7 2
(.split 0 3 ![2,1,11,9] 1 8 1
(.leaf (support 3644572014593322999807003606815 15887 [3505,42194]))
(.leaf (support 1234900580838853582788383 4391692 [-51535,39563,-60509])))
(.split 0 3 ![2,1,11,9] 1 8 1
(.leaf (support 3010770892995600591641071343383 83 [10630]))
(.split 0 1 ![2,17,11,17] 1 8 1
(.leaf (support 3010770590764145687983777666839 4 [58051]))
(.split 1 2 ![6,59,65,59] 3 8 1
(.leaf (support 20577711957411838015837983 17167 [-65029,-11741]))
(.leaf (support 1230176477094901579535127 15883 [-8635,-38868])))))))
(.split 2 1 ![2,6,3,6] 1 5 1
(.split 0 3 ![6,3,4,7] 3 4 1
(.leaf (support 3010768120964682732099823489843 1057048 [-10812,-22364,-11938]))
(.split 0 1 ![1,3,0,3] 1 5 2
(.leaf (support 2693855470907625381725647688499 8472 [65,-56853]))
(.split 0 1 ![3,2,0,2] 7 1 5
(.leaf (support 1208925827516937863451443 3864 [9449,63673]))
(.split 0 2 ![30,20,3,20] 14 1 1
(.leaf (support 7902308688745267 81 [-24124]))
(.leaf (support 7884647791612723 0 []))))))
(.split 0 3 ![6,3,4,7] 3 4 1
(.split 2 3 ![2,1,11,9] 1 8 1
(.leaf (support 2693855475629991864595292902195 24 [-17613]))
(.leaf (support 1230176477094626701629207 11815 [60038,12490])))
(.split 2 0 ![4,2,1,2] 1 5 3
(.split 0 1 ![30,20,3,20] 14 1 1
(.split 2 1 ![3,2,1,2] 14 2 20
(.leaf (support 7902308688745267 81 [-28885]))
(.leaf (support 2252949225755443 0 [])))
(.leaf (support 2252914597581619 36 [-62475])))
(.split 0 1 ![3,2,1,2] 14 2 20
(.leaf (support 7884716502700819 19206 [63926,-34347]))
(.leaf (support 7882466476708631 0 [])))))))
(.split 0 3 ![3,0,2,2] 3 2 1
(.split 1 3 ![6,3,4,7] 3 4 1
(.split 1 2 ![6,3,17,7] 1 13 1
(.split 0 2 ![3,0,7,2] 1 5 1
(.leaf (support 475396853577882355527512260383 0 []))
(.leaf (support 158479320592710781761125906207 0 [])))
(.leaf (support 158479320592701776623455467287 0 [])))
(.split 1 2 ![2,1,3,1] 1 3 1
(.split 3 2 ![6,3,17,7] 1 13 1
(.split 0 2 ![3,0,8,2] 1 6 1
(.leaf (support 1244345313803493357395743 13087 [35358,64810]))
(.leaf (support 1211287010034911754876703 0 [])))
(.leaf (support 1211287009753436776060695 561 [13442,1572])))
(.split 2 1 ![4,2,1,2] 1 5 3
(.leaf (support 2252914597581619 36 [-62475]))
(.leaf (support 6756548853125907 11526 [59139,-25954])))))
(.split 0 2 ![1,0,1,0] 1 1 1
(.split 1 2 ![2,1,3,1] 1 3 1
(.split 3 2 ![3,0,8,2] 1 6 1
(.leaf (support 16530046271783037583135 0 []))
(.leaf (support 2361190137639372357407 0 [])))
(.split 2 1 ![4,2,1,2] 1 5 3
(.split 0 1 ![5,2,1,2] 1 2 1
(.leaf (support 2252914866017075 36 [59593]))
(.leaf (support 2251830923645719 8196 [59008,42718])))
(.leaf (support 2251865283384087 11 [53187]))))
(.split 0 3 ![4,0,1,1] 5 1 2
(.split 2 1 ![5,2,1,2] 1 2 1
(.leaf (support 2252912450097971 1304 [64041,54576]))
(.leaf (support 2251813206905623 4 [39237])))
(.split 2 1 ![5,2,1,2] 1 2 1
(.split 0 2 ![12,2,1,2] 7 1 1
(.leaf (support 4534850355 52 [63381]))
(.leaf (support 13390643 0 [])))
(.split 0 1 ![12,2,1,2] 7 1 1
(.split 0 2 ![26,2,15,2] 1 14 1
(.leaf (support 13393220375 12292 [52764,18230]))
(.split 0 2 ![20,2,9,2] 6 8 14
(.leaf (support 13124784919 52 [59386]))
(.leaf (support 4467741463 0 []))))
(.split 1 2 ![26,2,15,2] 1 14 1
(.leaf (support 8159007 24 [23033]))
(.leaf (support 5002007 5124 [8891,61431]))))))))))
(.split 0 3 ![2,1,0,1] 4 2 2
(.split 0 2 ![2,1,3,1] 1 3 1
(.split 2 3 ![0,2,1,2] 1 2 1
(.split 0 3 ![2,9,3,9] 1 8 1
(.split 1 3 ![0,2,0,1] 1 1 1
(.leaf (support 3010768120964754790243617231139 0 []))
(.leaf (support 2693855513408923728102209900803 20 [62697])))
(.split 0 2 ![2,17,11,17] 1 8 1
(.leaf (support 2693855513408923728102209900803 20 [62697]))
(.split 3 1 ![2,17,3,9] 1 8 1
(.leaf (support 1230176477094901574816515 16660 [39587,-24403]))
(.leaf (support 1230176477094901579535111 85 [36990])))))
(.split 3 2 ![0,1,4,1] 1 7 2
(.leaf (support 1282123092746320299955983 16147 [-26914,38262]))
(.split 1 2 ![0,3,4,1] 4 2 2
(.split 0 3 ![2,17,11,17] 1 8 1
(.leaf (support 475469390306479920839987581703 4868 [18564,44610]))
(.split 3 2 ![6,59,65,59] 3 8 1
(.leaf (support 20615490889274795177563919 9495 [61354,29079]))
(.leaf (support 1230176477094901575340807 12823 [13286,-48464]))))
(.split 0 3 ![2,17,11,17] 1 8 1
(.split 2 3 ![0,13,9,11] 1 5 1
(.leaf (support 2693855513408923728102209900803 20 [62697]))
(.leaf (support 158476903921077725884456390915 3338 [-3615,15646])))
(.leaf (support 1230176477094901574816515 16660 [39587,-24403]))))))
(.split 2 3 ![2,9,3,9] 1 8 1
(.split 0 3 ![1,3,0,3] 1 5 2
(.split 1 3 ![0,2,0,1] 1 1 1
(.leaf (support 2693855470907697439319148744995 0 []))
(.leaf (support 20574170182607409605005603 23 [-54807])))
(.split 0 1 ![2,4,0,1] 1 3 1
(.leaf (support 20555280716675931028082979 14355 [-63953,41060]))
(.split 0 2 ![48,32,3,32] 23 1 1
(.leaf (support 7902583566651683 18186 [1121,-62371]))
(.split 0 3 ![3,2,0,2] 7 1 5
(.leaf (support 7902583566651683 18186 [-1921,-41087]))
(.leaf (support 3381045739409699 0 []))))))
(.split 2 0 ![4,2,1,2] 1 5 3
(.split 2 1 ![4,7,1,2] 1 5 1
(.split 0 1 ![2,4,0,1] 1 3 1
(.leaf (support 20572989590946560560353539 3345926 [-4679,-16982,-5055]))
(.split 0 3 ![48,32,3,32] 23 1 1
(.leaf (support 7902583566651683 18186 [1121,-62371]))
(.leaf (support 3381013527679267 6666 [-11545,-19923]))))
(.split 0 3 ![48,32,3,32] 23 1 1
(.split 2 3 ![96,64,29,64] 23 2 1
(.split 1 3 ![84,169,31,74] 19 4 1
(.leaf (support 7902308688745251 10791 [65304,-56129]))
(.leaf (support 7884647783223555 1030 [-49098,-31517])))
(.leaf (support 2255145833091331 1030 [-47079,-50872])))
(.leaf (support 2252946809835779 1030 [-57591,-39800]))))
(.split 0 1 ![4,7,1,2] 1 5 1
(.split 3 1 ![2,17,3,9] 1 8 1
(.leaf (support 1211287010035049185940231 20 [-18351]))
(.leaf (support 1211287011181015184724227 19210 [-55905,19768])))
(.split 2 3 ![2,6,3,6] 3 5 8
(.split 0 3 ![96,64,29,64] 23 2 1
(.split 1 3 ![84,169,31,74] 19 4 1
(.leaf (support 7902308688745251 10791 [-12719,-50807]))
(.leaf (support 7884716502700803 19206 [19314,-21769])))
(.split 0 2 ![3,2,1,2] 14 2 20
(.leaf (support 7884716502700803 19206 [19314,-21769]))
(.leaf (support 2252949225755395 9222 [-3147,63227]))))
(.split 0 3 ![3,2,1,2] 14 2 20
(.leaf (support 7884716502700803 81 [-34347]))
(.leaf (support 2252949225755395 0 []))))))))
(.split 0 2 ![1,0,1,0] 1 1 1
(.split 3 2 ![2,1,3,1] 1 3 1
(.leaf (support 1225454694950509094117135 9235 [-30157,37584]))
(.split 0 3 ![5,2,1,2] 1 2 1
(.split 2 3 ![4,2,1,2] 1 5 3
(.split 2 1 ![4,7,1,2] 1 5 1
(.split 0 1 ![5,8,1,2] 1 6 1
(.leaf (support 2255102878699811 23 [-48492]))
(.leaf (support 2252912450097411 1030 [-26724,-32321])))
(.leaf (support 2252912450097411 1704966 [-30851,-39800,32114])))
(.split 0 1 ![5,8,1,2] 1 6 1
(.leaf (support 2252947077746947 2570 [-45118,62015]))
(.leaf (support 2252912718533379 36 [-27450]))))
(.split 3 1 ![5,8,1,2] 1 6 1
(.leaf (support 6896271113851663 11 [-54451]))
(.leaf (support 2251830386774791 1566 [16500,-661])))))
(.split 2 3 ![5,2,1,2] 1 2 1
(.split 0 2 ![12,2,1,2] 7 1 1
(.split 2 1 ![5,8,1,2] 1 6 1
(.split 0 1 ![12,15,1,2] 1 13 1
(.leaf (support 2255102878699811 23 [-48492]))
(.leaf (support 5001475 1030 [-65459,7073])))
(.leaf (support 4534849795 2032646 [-25736,-50017,-14028])))
(.split 2 1 ![12,15,1,2] 1 13 1
(.leaf (support 4477219 2068 [43384,41789]))
(.leaf (support 5001507 10 [-41452]))))
(.split 0 3 ![12,2,1,2] 7 1 1
(.split 3 1 ![5,8,1,2] 1 6 1
(.split 0 1 ![12,15,1,2] 1 13 1
(.leaf (support 65464700687 0 []))
(.split 0 2 ![26,2,15,2] 1 14 1
(.leaf (support 30970748687 19 [-46173]))
(.leaf (support 807687 4868 [15981,-61299]))))
(.split 0 2 ![26,2,15,2] 1 14 1
(.leaf (support 13393220359 12292 [52764,18230]))
(.split 0 2 ![20,2,9,2] 6 8 14
(.leaf (support 13124784903 52 [59386]))
(.leaf (support 4534850311 4642 [60707,64995])))))
(.split 3 1 ![12,15,1,2] 1 13 1
(.leaf (support 3855 0 []))
(.split 3 2 ![26,2,15,2] 1 14 1
(.leaf (support 794383 0 []))
(.leaf (support 5001987 11 [-48102])))))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,537,1,2169,825,825,105,297,1,1657,121,121,0,587,0,971,1,0,1291,0,1,1833,1,1641,603,603,0,0,1,0,1179,0,1,905,0,0,1,489,0,0,1,953,795,0,779,0,1,1673,0,555,1,1305,1,1625,1,937,1,521,1,1641,1,505,571,0,0,0,633,777,1,1,1,1,1,1,1,1,1,1,715,763,1371,1451,0,1,0,0,1,1,1,1,699,699,1691,1691,0,9,0,0,1433,1,2091,2091,681,1,2187,2187,1385,1465,0,0,0,0,1,1,619,747,1,1,1,1,1401,1,649,809,1,1,665,1,0,731,1,121,1,457,27,1,139,139,171,315,43,1,155,155,0,331,0,475,91,89,75,281,187,1,251,1,347,347,0,0,203,441,219,425,363,409,0,0,379,393,0,0,1,121,1,457,1,891,1515,1515,2123,1563,1,1147,1531,1531,0,1579,0,1611,1,0,2041,1163,1,1771,1,1947,2139,2139,0,0,1,1787,1,1803,1,0,0,0,1,0,0,0,0,0,2107,0,1,1,1,1,1,1,1,1,1,1,1,1,2025,1,91,89,0,0,1,1,1,1,1,1,1129,1129,1547,1067,0,0,1,2153,1721,1721,1113,1593,857,857,0,0,1417,0,1,1,1,1,1,1,1,1,1,1,59,1,0,1001,1,0,0,0,1,1,1,1,1,1,0,0,1913,0,0,0,1,875,0,0,1,1739,0,0,1,1305,1,2297,1211,1,1323,1323,1355,1979,1227,1,1339,1339,0,1995,0,2315,1275,1273,1259,1961,1867,1,1931,1,2011,2011,0,0,1883,2281,1899,2265,2203,2249,0,0,2219,2233,0,0,1,1305,1,2297,1,1,2059,2059,2379,2347,1,1,2075,2075,0,2363,0,2411,1,0,1497,1193,1,1049,1,267,2427,2427,0,0,1,1033,1,1017,1,0,0,0,1,0,0,0,0,0,2107,921,1,1,1,1,1,1,1,1,1,1,1,1,1481,987,1275,1273,0,0,1,1,1,1,1,1,0,0,2331,1753,0,0,843,2441,1099,1099,1707,2393,0,0,0,0,1417,921,1,1,1,1,1,1,1,1,1,1,1243,1147,0,1819,1,0,0,0,1,1,1,1,1131,1131,0,0,233,0,0,0,1,1849,0,0,1,1081,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 3) 0) PascalGrowth205Case_3_0.target PascalGrowth205Case_3_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 3) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_3_0.nonnegative x hx

end PascalGrowth205Case_3_0

namespace PascalGrowth205Case_3_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [3,13,14,370,371,23,304,26,39,384,221,385,42,386,387,388,389,49,50,51,52,53,54,227,57,229,230,58,59,60,390,391,392,393,235,394,70,237,71,72,73,238,395,75,240,78,396,317,397,321,322,398,399,400,401,402,95,253,96,403,404,326,405,406,254,99,100,101,255,103,256,257,107,109,110,258,115,116,407,408,409,410,411,412,125,413,335,414,129,415,131,416,270,417,418,419,420,421,141,422,342,423,146,344,424,278,149,151,152,153,425,156,426,427,428,161,429,430,351,431,432,170,172,433,292,178,179,181,434,435,436,437]).map vector).toArray
def target : Form := ⟨![27395488485000000000,19181167047000000000,7382389053000000000,-576479643000000000], terms basis (weight [236,116,229,0,111,250,146,0,112,25,26,27,28,29,30,31,32,29,28,27,26,25,32,31,30,36,31,35,38,34,41,119,125,119,124,45,120,51,53,55,121,121,115,118,123,126,117,122,127,232,231,142,59,128,124,135,251,142,233,67,140,133,136,134,55,53,51,120,45,55,76,121,128,133,136,126,134,137,127,138,83,84,85,86,223,149,152,149,118,162,126,157,234,91,148,162,126,157,118,154,154,142,134,137,155,138,142,159,145,226,160,134,155,161,105,227,161,127,127,161,157,126,160,138,118,139,116,139,149,121,129,119])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 132 5439136704068311593107814025270336968806 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,1] 1 1 1
(.split 1 3 ![0,1,0,1] 1 1 1
(.split 0 3 ![1,0,0,5] 1 5 1
(.leaf (support 2475880071540640968506793435 0 []))
(.leaf (support 13829571889560928132980187 85 [28451])))
(.leaf (support 3768253680 2577 [0,0])))
(.leaf (support 3288463857 1509396 [0,0,0])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,201,1,1833,489,489,57,121,1,1321,73,73,0,251,0,635,1,0,955,0,1,1497,1,1305,267,267,0,0,1,0,843,0,1,569,0,0,1,153,0,0,1,617,459,0,443,0,1,1337,0,219,1,969,1,1289,1,601,1,185,1,1305,1,169,235,0,0,0,297,441,1,1,1,1,1,1,1,1,1,1,379,427,1035,1115,0,1,0,0,1,1,1,1,363,363,1355,1355,0,9,0,0,1097,1,1755,1755,345,1,1851,1851,1049,1129,0,0,0,0,1,1,283,411,1,1,1,1,1065,1,313,473,1,1,329,1,0,395,1,73,1,137,1,555,1179,1179,1787,1227,1,811,1195,1195,0,1243,0,1275,1,0,1705,827,1,1435,1,1611,1803,1803,0,0,1,1451,1,1467,1,0,0,0,1,0,0,0,0,0,1771,0,1,1,1,1,1,1,1,1,1,1,1,1,1689,1,43,41,0,0,1,1,1,1,1,1,793,793,1211,731,0,0,1,1817,1385,1385,777,1257,521,521,0,0,1081,0,1,1,1,1,1,1,1,1,1,1,27,1,0,665,1,0,0,0,1,1,1,1,1,1,0,0,1577,0,0,0,1,539,0,0,1,1403,0,0,1,969,1,1961,875,1,987,987,1019,1643,891,1,1003,1003,0,1659,0,1979,939,937,923,1625,1531,1,1595,1,1675,1675,0,0,1547,1945,1563,1929,1867,1913,0,0,1883,1897,0,0,1,969,1,1961,1,1,1723,1723,2043,2011,1,1,1739,1739,0,2027,0,2075,1,0,1161,857,1,713,1,107,2091,2091,0,0,1,697,1,681,1,0,0,0,1,0,0,0,0,0,1771,585,1,1,1,1,1,1,1,1,1,1,1,1,1145,651,939,937,0,0,1,1,1,1,1,1,0,0,1995,1417,0,0,507,2105,763,763,1371,2057,0,0,0,0,1081,585,1,1,1,1,1,1,1,1,1,1,907,811,0,1483,1,0,0,0,1,1,1,1,795,795,0,0,89,0,0,0,1,1513,0,0,1,745,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 3) 1) PascalGrowth205Case_3_1.target PascalGrowth205Case_3_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 3) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_3_1.nonnegative x hx

end PascalGrowth205Case_3_1

namespace PascalGrowth205Case_3_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [3,13,370,371,23,304,26,384,221,385,42,386,387,388,389,49,50,51,52,53,54,227,57,229,230,58,59,60,390,391,393,394,70,237,71,72,73,238,395,75,240,396,317,321,322,399,400,95,96,403,404,254,99,100,101,255,103,256,257,107,409,410,411,412,125,413,414,129,270,417,418,141,151,152,153,425,428,161,172,292,178,179,181,434,435,436,437]).map vector).toArray
def target : Form := ⟨![37994995002000000000,35769404112000000000,22751986677000000000,7930143582000000000], terms basis (weight [236,171,0,167,252,189,0,25,26,27,28,29,30,31,32,29,28,27,26,25,32,31,30,36,31,35,38,34,41,174,174,45,175,51,53,55,176,176,170,173,178,172,177,239,238,59,179,238,240,67,184,55,53,51,175,45,55,76,176,179,83,84,85,86,223,192,192,173,241,91,191,173,197,188,226,198,105,227,198,173,183,171,183,192,176,180,174])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 87 154156306309149348430288434 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 70295577384701 8462 [27930,-22872]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,169,1,1225,457,457,41,105,1,1001,57,57,0,219,0,571,1,0,795,0,1,1113,1,985,235,235,0,0,1,0,731,0,1,505,0,0,1,121,0,0,1,553,427,0,411,0,1,1017,0,187,1,809,1,969,1,537,1,153,1,985,1,137,203,0,0,0,265,409,1,1,1,1,1,1,1,1,1,1,347,395,827,907,0,1,0,0,1,1,1,1,331,331,1035,1035,0,9,0,0,889,1,1195,1195,313,1,1243,1243,841,921,0,0,0,0,1,1,251,379,1,1,1,1,857,1,281,441,1,1,297,1,0,363,0,0,873,0,1,1,1,1,1,1,1,1,1,1,27,1,0,601,1,0,0,0,1,1,1,1,1,1,0,0,1145,0,0,0,1,491,0,0,1,1067,0,0,1,809,1,1257,1,1,1163,1163,1323,1291,1,1,1179,1179,0,1307,0,1355,1,0,953,745,1,649,1,91,1371,1371,0,0,1,633,1,617,1,0,0,0,1,0,0,0,0,0,1211,521,1,1,1,1,1,1,1,1,1,1,1,1,937,587,779,777,0,0,1,1,1,1,1,1,0,0,1275,1081,0,0,475,1385,683,683,1051,1337,0,0,0,0,873,521,1,1,1,1,1,1,1,1,1,1,763,715,0,1099,1,0,0,0,1,1,1,1,699,699,0,0,73,0,0,0,1,1129,0,0,1,665,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 3) 2) PascalGrowth205Case_3_2.target PascalGrowth205Case_3_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 3) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_3_2.nonnegative x hx

end PascalGrowth205Case_3_2

namespace PascalGrowth205Case_3_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [3,370,371,23,26,384,221,385,42,386,387,388,389,49,50,51,52,53,54,227,57,229,230,58,59,60,390,394,70,237,71,72,396,321,322,399,95,403,404,254,99,100,101,255,103,256,409,410,411,412,125,270,417,418,153,428,161]).map vector).toArray
def target : Form := ⟨![48813005202000000000,49749526812000000000,36303779277000000000,12914491482000000000], terms basis (weight [236,0,167,253,0,25,26,27,28,29,30,31,32,29,28,27,26,25,32,31,30,36,31,35,38,34,41,45,206,51,53,55,205,243,242,59,242,67,207,55,53,51,206,45,55,76,83,84,85,86,223,244,91,210,226,105,227])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 57 11332766745544072 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 524222 0 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,137,1,889,425,425,25,73,1,777,41,41,0,187,0,507,1,0,603,0,1,841,1,761,203,203,0,0,1,0,571,0,1,441,0,0,1,89,0,0,1,489,395,0,379,0,1,793,0,155,1,617,1,745,1,473,1,121,1,761,1,105,171,0,0,0,233,377,1,1,1,1,1,1,1,1,1,1,315,363,635,715,0,1,0,0,1,1,1,1,299,299,811,811,0,9,0,0,697,1,875,875,281,1,907,907,649,729,0,0,0,0,1,1,219,347,1,1,1,1,665,1,249,409,1,1,265,1,0,331,0,0,681,457,1,1,1,1,1,1,1,1,1,1,587,555,0,827,1,0,0,0,1,1,1,1,539,539,0,0,57,0,0,0,1,857,0,0,1,521,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 3) 3) PascalGrowth205Case_3_3.target PascalGrowth205Case_3_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 3) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_3_3.nonnegative x hx

end PascalGrowth205Case_3_3

namespace PascalGrowth205Case_4_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,438,199,12,300,14,371,372,439,205,18,208,209,22,303,304,25,213,31,32,216,217,307,218,219,220,221,222,44,223,224,440,226,441,442,50,51,52,54,228,55,57,229,58,60,231,443,64,234,235,236,67,68,237,314,74,315,239,240,241,317,444,242,445,446,447,321,448,245,246,449,249,89,94,325,96,404,405,98,254,99,101,255,102,327,103,256,450,451,105,106,257,110,452,112,331,113,261,264,333,123,125,126,453,266,267,335,268,415,269,337,134,454,272,137,275,421,341,342,143,455,456,147,148,278,152,457,153,348,280,281,282,283,161,285,164,165,288,289,351,290,291,458,175,355,176,356,293,459,460,296,297,461,298]).map vector).toArray
def target : Form := ⟨![-912573542475000000,3585661928745000000,-7297371429030000000,-2306897958682500000], terms basis (weight [217,3,6,4,5,254,255,9,24,81,14,12,236,79,248,5,15,46,19,20,92,22,248,92,46,29,28,27,26,25,32,31,30,36,31,35,41,39,30,38,40,37,25,26,27,34,52,54,46,55,48,42,46,53,56,51,44,57,47,43,48,45,49,50,66,63,58,79,60,256,52,66,55,64,65,257,258,70,59,67,76,67,59,45,72,47,51,58,48,64,79,68,48,42,60,44,65,43,223,84,86,85,83,106,95,226,70,92,103,92,56,104,106,97,97,74,69,44,65,98,74,70,102,69,80,224,103,91,65,69,98,90,227,105,104,100,104,57,57,44,57,104,100,98,56,71,71,79,103,70,92,60,48,46])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 154 22479134571353110893778219847427946369706356734 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 0 3 ![2,0,0,3] 2 3 1
(.split 1 3 ![0,2,0,3] 2 3 1
(.split 2 0 ![2,0,6,3] 6 1 1
(.split 2 3 ![1,0,3,11] 1 19 2
(.leaf (support 209331503351882350813750469392383 330305 [-62909,18946,-4634]))
(.split 0 3 ![19,0,3,38] 9 1 1
(.split 2 3 ![2,0,6,7] 15 8 19
(.leaf (support 209331511228807226293298430081023 0 []))
(.leaf (support 41991728477167405464160828768191 2556687 [32202,-8140,-53045])))
(.leaf (support 41991728326051678012331645059007 3855 [54809,-40288]))))
(.split 2 3 ![0,0,2,1] 2 1 1
(.split 0 3 ![1,0,3,11] 1 19 2
(.split 1 3 ![0,1,0,5] 1 7 2
(.leaf (support 18069005928227347772685747945471935 20999 [46254,-49671]))
(.leaf (support 868826784353377176216613862883231 65 [-6431])))
(.split 0 3 ![2,0,6,7] 15 8 19
(.leaf (support 868826784353377176216613862883231 65 [-6431]))
(.leaf (support 858685579551551339878740330397599 18962 [-9600,62071]))))
(.split 2 1 ![0,2,6,3] 6 1 1
(.leaf (support 858685579551551339878740328300447 18 [-10493]))
(.leaf (support 131679565615487339900293263376287 11073 [-7933,32851])))))
(.split 1 2 ![0,1,2,0] 1 2 1
(.split 2 3 ![0,2,6,3] 6 1 1
(.split 1 0 ![2,3,6,3] 6 2 2
(.split 0 2 ![5,7,21,18] 5 7 2
(.split 1 2 ![10,29,72,36] 5 7 1
(.leaf (support 42308641126929316598823984144287 10002 [54814,40040]))
(.leaf (support 41991090012919162460498582345631 11793 [-22735,-64113])))
(.leaf (support 41991085177220495124500065927071 1058590 [-15343,-10718,55341])))
(.split 1 3 ![0,5,6,3] 6 2 2
(.split 0 2 ![10,29,72,36] 5 7 1
(.leaf (support 42308641126929316598823984142223 2110469 [-46989,26730,55922]))
(.leaf (support 41991090012919162460498582345631 795153 [-15236,-52320,-54208])))
(.split 0 2 ![10,29,72,36] 5 7 1
(.leaf (support 42308950611941443786901922750351 24325 [-5896,-16660]))
(.leaf (support 41991090012926081113227107213199 21765 [-7559,19292])))))
(.split 2 0 ![2,0,6,3] 6 1 1
(.split 1 0 ![2,3,6,3] 6 2 2
(.split 0 3 ![5,7,21,18] 5 7 2
(.leaf (support 41991708982943417962554366336927 85 [-1365]))
(.leaf (support 40723434577287413628182717644703 18206 [-47774,-28652])))
(.split 0 3 ![10,29,72,36] 5 7 1
(.split 1 2 ![4,5,22,6] 5 2 1
(.leaf (support 42308950461120864237503850717087 0 []))
(.leaf (support 42308950611941443784702899494799 3810565 [-5974,-57703,-17024])))
(.split 1 2 ![4,5,22,6] 5 2 1
(.leaf (support 41991708982945723802814802010015 0 []))
(.leaf (support 41991090012926081115426130468751 21765 [-6715,33372])))))
(.split 1 3 ![0,9,22,6] 5 2 1
(.split 1 2 ![0,3,10,2] 1 8 3
(.split 3 2 ![0,2,10,3] 1 4 1
(.split 0 2 ![2,0,10,3] 1 4 1
(.leaf (support 45479324799672520636293809414031 26117 [-26867,-64833]))
(.leaf (support 42942785659019979128398972166031 5 [-34583])))
(.leaf (support 42942785659019979128398972166031 5 [-34583])))
(.leaf (support 42942785583462115402484648746911 0 [])))
(.split 1 0 ![4,5,22,6] 5 2 1
(.split 3 2 ![0,3,10,2] 1 8 3
(.split 1 2 ![4,5,30,6] 1 8 1
(.split 0 2 ![2,0,10,3] 1 4 1
(.leaf (support 45479305305743679350398367276943 1919237 [-25739,-20870,-63356]))
(.leaf (support 42942766316206865294332176867215 20485 [-34892,34740])))
(.leaf (support 42942766316206865294332176867215 20485 [-34892,34740])))
(.leaf (support 42942785507904251676570325327759 18693 [-33898,-44557])))
(.split 0 2 ![4,5,30,6] 1 8 1
(.leaf (support 45479305305743679350398367276943 26117 [5698,-64981]))
(.leaf (support 42942766089533238087792187641743 0 [])))))))
(.split 1 0 ![4,3,0,6] 3 2 1
(.split 2 0 ![2,3,6,3] 6 2 2
(.leaf (support 40723434558098188105506354468767 3135 [43402,-4786]))
(.split 2 1 ![4,9,12,6] 12 2 2
(.leaf (support 40723434558098152076709334456223 75 [-9306]))
(.split 2 3 ![0,5,6,3] 6 2 2
(.leaf (support 40723439412690933059001342269343 4656401 [-29337,-6483,56673]))
(.leaf (support 40723439412690898153905743824783 0 [])))))
(.split 2 3 ![0,5,6,3] 6 2 2
(.split 0 2 ![52,74,42,99] 13 7 1
(.leaf (support 41991082287127598737558155334543 673285 [43605,20695,-24408]))
(.leaf (support 158612319035567507580339392783 773 [-7568,-42018])))
(.split 2 0 ![4,9,12,6] 12 2 2
(.split 0 3 ![52,74,42,99] 13 7 1
(.leaf (support 158612328480298221588535613327 19205 [53809,52911]))
(.leaf (support 1251502089878712300640143 8197 [29968,-25472])))
(.leaf (support 4302075899605271644734343 0 [])))))))
(.split 0 2 ![1,0,1,0] 2 2 2
(.split 1 2 ![0,1,2,0] 1 2 1
(.split 0 2 ![1,0,2,0] 2 2 2
(.split 2 3 ![2,0,6,3] 6 1 1
(.split 1 3 ![2,3,6,3] 6 2 2
(.split 0 3 ![5,0,6,3] 6 2 2
(.leaf (support 40723434577287413625983692291999 789522 [34530,10729,-25416]))
(.split 0 1 ![6,3,14,3] 4 1 1
(.leaf (support 163880361333347108826619807 98 [-51207]))
(.leaf (support 163842582401484151664910239 11028 [45701,19500]))))
(.split 0 2 ![9,0,22,6] 5 2 1
(.split 1 2 ![4,5,22,6] 5 2 1
(.leaf (support 41991708982945686648117876211615 0 []))
(.leaf (support 40723439412697815682383629229967 21509 [-14526,-28329])))
(.split 0 3 ![6,3,14,3] 4 1 1
(.split 0 1 ![6,7,22,3] 1 4 1
(.leaf (support 40723439412697815682108751323023 1249029 [-8952,-9127,-40574]))
(.leaf (support 158620205389863148195821363087 2832901 [-19621,-13350,60142])))
(.split 3 1 ![6,7,22,3] 1 4 1
(.leaf (support 158620205394474834214249275279 1135621 [-4880,-12833,36590]))
(.split 1 2 ![90,63,286,51] 9 4 1
(.leaf (support 158620205389863148195821363087 2821893 [-25122,-39866,54500]))
(.leaf (support 163842582402610051572277135 0 [])))))))
(.split 0 2 ![1,0,5,0] 1 3 1
(.split 1 3 ![4,5,22,6] 5 2 1
(.split 1 2 ![4,5,30,6] 1 8 1
(.leaf (support 126608943720350325016565719736223 0 []))
(.leaf (support 41675115565019669736011705851807 91 [-19208])))
(.split 3 2 ![4,5,30,6] 1 8 1
(.split 0 3 ![13,5,75,6] 9 1 1
(.leaf (support 45479305305743643320776714592143 4465157 [-905,-31469,-63407]))
(.leaf (support 126608943720350325016565719736207 139781 [1974,36639,23178])))
(.leaf (support 42942766089690035411594085638031 8709 [-5074,36677]))))
(.split 1 3 ![4,5,22,6] 5 2 1
(.split 0 2 ![1,0,3,0] 2 1 3
(.leaf (support 41674486810256674539969373511583 0 []))
(.leaf (support 158929652782161640952343535519 106 [3903])))
(.split 0 2 ![1,0,3,0] 2 1 3
(.leaf (support 41674486810256674539969373511567 5 [-8724]))
(.leaf (support 158929652634587688362667122575 2506501 [-6841,56403,-23972]))))))
(.split 1 3 ![2,3,6,3] 6 2 2
(.split 0 3 ![8,0,6,3] 6 1 1
(.split 2 3 ![5,0,6,3] 6 2 2
(.split 0 1 ![4,2,6,3] 7 14 21
(.leaf (support 40723434558102763760528739639199 14610 [36309,-26350]))
(.leaf (support 156003456345200805495029663 15890 [-64752,-1568])))
(.split 0 1 ![4,2,6,3] 7 14 21
(.split 2 1 ![6,3,14,3] 4 1 1
(.leaf (support 163880361333347108826619807 98 [-51207]))
(.leaf (support 163842582401484151664910239 20 [41026])))
(.leaf (support 4245482440015525418352543 0 []))))
(.split 0 1 ![11,6,19,6] 7 2 1
(.split 3 1 ![4,2,6,3] 7 14 21
(.split 2 1 ![6,3,14,3] 4 1 1
(.leaf (support 163880361333347108826619807 15143 [13182,49633]))
(.leaf (support 159006879123025634966085535 16148 [41433,-56073])))
(.leaf (support 4245482422001264347815839 0 [])))
(.split 0 1 ![7,3,11,3] 3 1 2
(.leaf (support 4245482422001126908862367 0 []))
(.leaf (support 1827630782771868558401439 5182 [-15453,56151])))))
(.split 0 3 ![11,6,19,6] 7 2 1
(.split 2 3 ![6,3,14,3] 4 1 1
(.leaf (support 163880361333347108826619791 15143 [13182,49633]))
(.leaf (support 159006879123025634966085519 16148 [41433,-56073])))
(.split 0 3 ![7,3,11,3] 3 1 2
(.leaf (support 4245484745858672069418895 20 [13403]))
(.leaf (support 1827630782771868558401423 5182 [-15453,56151]))))))
(.split 1 3 ![4,3,0,6] 3 2 1
(.split 2 3 ![2,3,6,3] 6 2 2
(.split 0 3 ![8,0,6,3] 6 1 1
(.split 0 2 ![4,2,6,3] 7 14 21
(.leaf (support 40723434558098188105506354468767 3135 [43402,-4786]))
(.leaf (support 156003451733514787067641759 1125650 [-24057,50103,22244])))
(.split 0 1 ![16,3,12,6] 12 1 1
(.split 0 2 ![58,38,90,45] 7 31 3
(.split 3 2 ![4,2,6,3] 7 14 21
(.leaf (support 40723434558098152074510311200671 8490 [-36806,-5732]))
(.leaf (support 1827630800786335250882463 5394 [3121,-54589])))
(.leaf (support 1827630800786335249833887 4882 [33513,-6412])))
(.split 0 2 ![11,6,19,6] 7 2 1
(.split 1 2 ![58,38,90,45] 7 31 3
(.leaf (support 159025766282551429257731999 98 [57058]))
(.leaf (support 1827630800786404506312607 82 [15305])))
(.split 0 2 ![7,3,11,3] 3 1 2
(.leaf (support 1827630782771868022054815 0 []))
(.leaf (support 1827630782771868557877151 20 [-63420]))))))
(.split 0 1 ![16,3,12,6] 12 1 1
(.split 2 1 ![4,9,12,6] 12 2 2
(.split 0 3 ![58,38,90,45] 7 31 3
(.leaf (support 40723434558098152074510311200671 8490 [-36806,-5732]))
(.leaf (support 1827630782772005459826575 8709 [-36090,-13368])))
(.split 0 3 ![58,38,90,45] 7 31 3
(.leaf (support 159044655749045857792008079 23813 [-4472,43823]))
(.split 0 2 ![24,20,49,9] 3 31 2
(.leaf (support 159025766282551429257731983 5 [10074]))
(.leaf (support 1827630782772005459828623 1379589 [312,-17232,54747])))))
(.split 0 3 ![11,6,19,6] 7 2 1
(.split 1 3 ![58,38,90,45] 7 31 3
(.leaf (support 159025766283114379211153295 17925 [-3327,-46081]))
(.split 1 2 ![24,20,49,9] 3 31 2
(.leaf (support 158987987350688197218115471 8709 [11682,-26165]))
(.leaf (support 1827630782772005459959695 6405 [-12937,-56729]))))
(.split 1 2 ![24,20,49,9] 3 31 2
(.split 0 3 ![7,3,11,3] 3 1 2
(.leaf (support 4245482440015662855724943 0 []))
(.leaf (support 1827630782771868557877135 20 [-63420])))
(.split 0 3 ![7,3,11,3] 3 1 2
(.leaf (support 1827630782772005459959695 6405 [-12937,-56729]))
(.leaf (support 1827630782771868021006223 659205 [-5375,-60525,-48774])))))))
(.split 0 3 ![16,3,12,6] 12 1 1
(.split 2 3 ![4,9,12,6] 12 2 2
(.split 1 0 ![16,9,12,6] 12 2 2
(.leaf (support 1827630782772005459826575 8709 [-36090,-13368]))
(.leaf (support 1251502089878712300640143 8197 [29968,-25472])))
(.split 1 0 ![16,9,12,6] 12 2 2
(.split 0 2 ![24,20,49,9] 3 31 2
(.leaf (support 1827555842874206014769031 5394 [-41727,-10540]))
(.leaf (support 1827630782772005459957647 5 [14312])))
(.leaf (support 1827555843437155967928199 11047 [50561,-31271]))))
(.split 1 3 ![16,9,12,6] 12 2 2
(.split 3 2 ![24,20,49,9] 3 31 2
(.leaf (support 618704963157239383691151 62 [-41601]))
(.leaf (support 618704963157238846300047 3845 [19158,5886])))
(.split 1 0 ![2,1,2,0] 1 2 1
(.leaf (support 14170572216639171825551 80 [-63180]))
(.leaf (support 1827555843437155967928199 11047 [50561,-31271])))))))
(.split 1 3 ![4,3,0,6] 3 2 1
(.split 0 2 ![2,0,1,0] 1 1 1
(.split 2 3 ![8,0,6,3] 6 1 1
(.split 0 3 ![14,0,6,3] 6 1 1
(.leaf (support 1213723130569282033156031 0 []))
(.split 0 1 ![28,3,12,6] 12 1 1
(.leaf (support 4797310954652858433439 0 []))
(.leaf (support 4573975294230431 0 []))))
(.split 2 1 ![16,3,12,6] 12 1 1
(.split 0 1 ![28,3,12,6] 12 1 1
(.leaf (support 4797311095390344691615 0 []))
(.leaf (support 4573983883640735 0 [])))
(.leaf (support 73800698215465467807 0 []))))
(.split 0 3 ![3,0,0,1] 7 1 3
(.split 2 3 ![14,0,6,3] 6 1 1
(.leaf (support 74944471783196458943 3607303 [54445,9443,38216]))
(.split 2 1 ![28,3,12,6] 12 1 1
(.leaf (support 73787046678962223039 0 []))
(.leaf (support 6519504799 0 []))))
(.split 0 1 ![7,1,0,2] 17 1 3
(.split 2 1 ![28,3,12,6] 12 1 1
(.leaf (support 70383853485983 8978 [60012,52006]))
(.leaf (support 2216673183 33 [-46013])))
(.split 0 2 ![3,0,1,0] 1 1 1
(.leaf (support 4364156831 5408 [8411,50121]))
(.leaf (support 2080671 0 []))))))
(.split 0 2 ![3,0,1,0] 2 1 1
(.split 2 3 ![16,3,12,6] 12 1 1
(.split 0 3 ![37,12,7,24] 7 4 1
(.split 1 2 ![16,9,12,6] 12 2 2
(.leaf (support 4797310954652856260511 0 []))
(.leaf (support 4722371056853410157455 1836549 [-920,39163,-41015])))
(.split 0 3 ![40,3,12,6] 41 1 4
(.split 1 2 ![8,7,6,3] 11 1 2
(.leaf (support 4503614752397199 1903877 [-16344,-49155,-10123]))
(.leaf (support 2223347599 7173 [25867,-58385])))
(.split 0 2 ![49,3,23,6] 11 1 1
(.split 1 2 ![8,7,6,3] 11 1 2
(.leaf (support 4503614752399247 10757 [-44684,-10123]))
(.leaf (support 6518448015 12293 [59767,54491])))
(.split 1 0 ![6,1,2,0] 1 2 1
(.leaf (support 68132751 6917 [-6918,-39448]))
(.leaf (support 6518448015 12293 [59767,54491]))))))
(.split 0 3 ![49,3,23,6] 11 1 1
(.split 1 3 ![16,9,12,6] 12 2 2
(.leaf (support 13721920642457503 0 []))
(.split 1 2 ![2,1,2,0] 1 2 1
(.leaf (support 13721920374017927 0 []))
(.leaf (support 4503606162458503 18 [-63032]))))
(.split 0 2 ![2,0,1,0] 1 1 2
(.split 1 2 ![2,1,2,0] 1 2 1
(.leaf (support 13721911767830407 0 []))
(.leaf (support 4503606162327431 1804 [27213,57702])))
(.split 1 0 ![6,1,2,0] 1 2 1
(.leaf (support 68128655 6917 [-9370,-61162]))
(.leaf (support 4503606162327431 1804 [27213,57702]))))))
(.split 0 3 ![7,1,0,2] 17 1 3
(.split 2 3 ![40,3,12,6] 12 1 1
(.split 2 3 ![37,12,7,24] 7 41 12
(.leaf (support 70384137572623 773 [-50819,-726]))
(.leaf (support 2223282063 1051653 [25408,-57815,-29982])))
(.split 2 0 ![19,1,4,2] 4 1 1
(.leaf (support 67475343 920837 [37983,38342,-56812]))
(.leaf (support 67604367 4877 [57508,-17013]))))
(.split 2 3 ![19,1,4,2] 4 1 1
(.leaf (support 299919 1541 [7771,-10111]))
(.leaf (support 165775 17 [-38541]))))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,569,425,1,1,1,1,1,1,1,1,1,1,555,507,1163,795,1,0,0,0,1,1,1,1,491,491,1579,1579,201,0,0,0,1,985,1691,1691,1,473,2123,2123,1289,857,0,0,0,0,1,1,539,411,1,1,1,1,1,889,729,441,1,1,1,457,523,0,1,1,1,1,2137,1,585,585,0,0,1625,1,0,0,0,0,0,0,0,1,1307,1275,2041,1,1593,1,0,0,0,0,9,1,1323,1259,1337,1,0,0,681,1,0,0,1,1,651,635,603,571,1609,1,0,0,1353,1,1641,1,1385,1,713,1,1593,1,697,1,667,619,0,1,9,1,27,1,59,59,75,251,43,1,91,91,107,0,123,0,0,1,0,185,139,1,171,1,267,267,0,0,0,1,0,297,315,1,0,0,347,1,0,0,1353,1,2377,1,1,747,1435,1435,2059,1547,1,1035,1467,1467,2075,0,2395,0,1209,1211,1929,0,1,1659,1,1819,2091,2091,0,0,2313,1771,2281,0,2265,2155,0,0,2249,2203,0,0,0,0,2027,1739,1,1,1,1,1,1,1,1,1,1,1977,1865,1945,1705,0,1,0,0,1,1,1,1,2297,2297,1049,1049,0,875,0,0,1785,1,1673,1673,921,1,761,761,0,0,1369,1739,1,1,1,1,1,1,1,1,1,1,107,1081,1483,809,1209,1211,0,0,1,1,1,1,1097,1097,0,0,1881,2235,0,0,2457,779,0,0,2409,1723,0,0,0,1,9,1,1131,1,1179,1179,1195,1899,1147,1,1211,1211,1227,0,1243,0,0,1,0,1849,1803,1,1835,1,1915,1915,0,0,0,1,0,2169,2187,1,0,0,2219,1,0,0,1353,1,2377,1,1,1,1963,1963,2347,2331,1,1,1995,1995,2363,0,2443,0,89,91,1401,1065,1,1017,1,155,2427,2427,0,0,1529,905,1497,825,393,283,0,0,377,331,0,0,0,0,2027,937,1,1,1,1,1,1,1,1,1,1,1449,217,1417,971,0,1,0,0,1,1,1,1,1513,1513,0,0,0,1,0,0,843,1,1003,1003,1755,1,0,0,0,0,1369,937,1,1,1,1,1,1,1,1,1,1,1227,0,2011,0,89,91,0,0,1,1,1,1,1115,1115,0,0,233,363,0,0,2105,1,0,0,1561,953,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 4) 0) PascalGrowth205Case_4_0.target PascalGrowth205Case_4_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 4) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_4_0.nonnegative x hx

end PascalGrowth205Case_4_0

namespace PascalGrowth205Case_4_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,14,371,205,209,22,303,213,216,307,218,219,220,221,222,44,223,224,440,226,441,442,50,51,52,54,228,55,57,229,58,60,231,443,64,234,235,236,67,68,237,314,74,315,239,240,241,317,444,242,445,446,447,321,448,245,246,449,249,89,94,325,96,404,405,98,254,99,101,255,102,327,103,256,450,451,105,106,257,110,452,112,331,113,261,264,333,123,125,126,453,266,267,335,268,415,269,337,134,454,272,137,275,421,341,342,143,455,456,147,148,278,152,457,153,348,280,281,282,283,161,285,164,165,288,289,351,290,291,458,175,355,176,356,293,459,460,296,297,461,298]).map vector).toArray
def target : Form := ⟨![25845250341000000000,17116341466500000000,-4330133595000000000,-3077228931000000000], terms basis (weight [228,259,116,146,236,116,250,119,149,250,149,119,29,28,27,26,25,32,31,30,36,31,35,41,39,30,38,40,37,25,26,27,34,124,125,119,55,121,115,119,53,126,51,118,127,120,117,121,45,122,123,135,132,128,116,129,260,124,135,55,133,134,261,262,138,59,67,76,67,59,45,140,120,51,128,121,133,116,136,121,115,129,118,134,117,223,84,86,85,83,162,152,226,138,149,160,149,126,161,162,154,154,142,137,118,134,155,142,138,159,137,145,234,160,91,134,137,155,148,227,105,161,157,161,127,127,118,127,161,157,155,126,139,139,116,160,138,149,129,121,119])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 141 2744034981854627794650661602469231734583278 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,2] 1 2 1
(.split 1 3 ![0,1,0,5] 1 5 1
(.split 0 3 ![1,0,0,5] 1 5 1
(.leaf (support 5060273148625636484790234312695 1314052 [0,0,0]))
(.leaf (support 106019270267786015516726783999 79 [52875])))
(.split 1 2 ![0,1,1,2] 2 2 2
(.leaf (support 106019270267786015516726783999 79 [52875]))
(.leaf (support 26791111922416138271781203959 4660 [49592,12207]))))
(.split 1 3 ![0,1,1,2] 2 2 2
(.split 0 3 ![1,0,1,2] 2 2 2
(.leaf (support 154724966004224695760156749053 0 []))
(.leaf (support 35262236333470188682426051837 90 [12059])))
(.leaf (support 35262236333470188682560269565 90 [55750]))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,361,217,1,1,1,1,1,1,1,1,1,1,347,299,955,587,1,0,0,0,1,1,1,1,283,283,1371,1371,73,0,0,0,1,777,1483,1483,1,265,1915,1915,1081,649,0,0,0,0,1,1,331,203,1,1,1,1,1,681,521,233,1,1,1,249,315,0,1,1,1,1,1929,1,377,377,0,0,1417,1,0,0,0,0,0,0,0,1,1099,1067,1833,1,1385,1,0,0,0,0,9,1,1115,1051,1129,1,0,0,473,1,0,0,1,1,443,427,395,363,1401,1,0,0,1145,1,1433,1,1177,1,505,1,1385,1,489,1,459,411,1145,1,2169,1,1,539,1227,1227,1851,1339,1,827,1259,1259,1867,0,2187,0,1001,1003,1721,0,1,1451,1,1611,1883,1883,0,0,2105,1563,2073,0,2057,1947,0,0,2041,1995,0,0,0,0,1819,1531,1,1,1,1,1,1,1,1,1,1,1769,1657,1737,1497,0,1,0,0,1,1,1,1,2089,2089,841,841,0,667,0,0,1577,1,1465,1465,713,1,553,553,0,0,1161,1531,1,1,1,1,1,1,1,1,1,1,43,873,1275,601,1001,1003,0,0,1,1,1,1,889,889,0,0,1673,2027,0,0,2249,571,0,0,2201,1515,0,0,0,1,9,1,923,1,971,971,987,1691,939,1,1003,1003,1019,0,1035,0,0,1,0,1641,1595,1,1627,1,1707,1707,0,0,0,1,0,1961,1979,1,0,0,2011,1,0,0,1145,1,2169,1,1,1,1755,1755,2139,2123,1,1,1787,1787,2155,0,2235,0,25,27,1193,857,1,809,1,59,2219,2219,0,0,1321,697,1289,617,185,123,0,0,169,139,0,0,0,0,1819,729,1,1,1,1,1,1,1,1,1,1,1241,89,1209,763,0,1,0,0,1,1,1,1,1305,1305,0,0,0,1,0,0,635,1,795,795,1547,1,0,0,0,0,1161,729,1,1,1,1,1,1,1,1,1,1,1019,0,1803,0,25,27,0,0,1,1,1,1,907,907,0,0,105,155,0,0,1897,1,0,0,1353,745,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 4) 1) PascalGrowth205Case_4_1.target PascalGrowth205Case_4_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 4) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_4_1.nonnegative x hx

end PascalGrowth205Case_4_1

namespace PascalGrowth205Case_4_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,14,371,205,209,22,303,213,216,307,218,219,220,221,222,44,223,224,440,226,441,442,50,51,52,54,228,55,57,229,58,60,231,234,235,236,67,68,237,74,315,240,241,317,444,242,445,321,448,245,246,89,96,404,98,254,99,101,255,102,327,103,256,450,451,106,110,452,112,331,261,264,333,123,125,126,267,268,415,269,341,147,278,152,457,153,282,283,161,351,176,356,293,459,296,297,461,298]).map vector).toArray
def target : Form := ⟨![36568234032000000000,29068655997000000000,1098699282000000000,867496197000000000], terms basis (weight [236,263,171,189,236,171,252,174,192,252,192,174,29,28,27,26,25,32,31,30,36,31,35,41,39,30,38,40,37,25,26,27,34,174,55,176,170,174,53,51,173,175,172,176,45,177,178,179,171,180,239,55,240,238,59,67,76,67,59,45,184,175,51,179,176,171,176,170,180,173,172,223,84,86,85,83,226,192,198,192,173,197,188,241,198,91,191,227,105,173,183,183,171,198,192,180,176,174])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 98 306486460577037594043176480750 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,2] 1 2 1
(.leaf (support 285905593586150911 10 [-19167]))
(.leaf (support 32624102908751101 0 [])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,361,217,1,1,1,1,1,1,1,1,1,1,347,299,827,555,1,0,0,0,1,1,1,1,283,283,1147,1147,73,0,0,0,1,713,1227,1227,1,265,1403,1403,905,617,0,0,0,0,1,1,331,203,1,1,1,1,1,633,521,233,1,1,1,249,315,0,1,1,1,1,1417,1,377,377,0,0,1193,1,0,0,0,0,0,0,0,1,923,891,1369,1,1161,1,0,0,0,0,9,1,939,875,953,1,0,0,473,1,0,0,1,1,443,427,395,363,1177,1,0,0,969,1,1209,1,1001,1,505,1,1161,1,489,1,459,411,0,0,985,1259,1,1,1,1,1,1,1,1,1,1,43,777,1067,569,841,843,0,0,1,1,1,1,793,793,0,0,1289,1435,0,0,1561,539,0,0,1513,1243,0,0,969,1,1497,1,1,1,1307,1307,1467,1451,1,1,1323,1323,1483,0,1547,0,25,27,1017,761,1,745,1,59,1531,1531,0,0,1113,649,1081,585,185,123,0,0,169,139,0,0,0,0,1355,665,1,1,1,1,1,1,1,1,1,1,1049,89,1033,699,0,1,0,0,1,1,1,1,1097,1097,0,0,0,1,0,0,603,1,731,731,1275,1,0,0,0,0,985,665,1,1,1,1,1,1,1,1,1,1,859,0,1339,0,25,27,0,0,1,1,1,1,811,811,0,0,105,155,0,0,1385,1,0,0,1129,681,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 4) 2) PascalGrowth205Case_4_2.target PascalGrowth205Case_4_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 4) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_4_2.nonnegative x hx

end PascalGrowth205Case_4_2

namespace PascalGrowth205Case_4_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,14,209,303,307,220,221,222,44,223,224,440,226,441,442,50,51,52,54,228,55,57,229,58,60,231,235,237,74,240,241,444,246,89,404,98,254,99,101,255,102,327,103,256,261,264,333,123,125,126,267,152,153,282,283,161]).map vector).toArray
def target : Form := ⟨![48261730032000000000,38690302497000000000,5361648282000000000,5060278497000000000], terms basis (weight [236,264,236,253,253,29,28,27,26,25,32,31,30,36,31,35,41,39,30,38,40,37,25,26,27,34,55,53,51,206,205,45,243,55,242,59,67,76,67,59,45,207,206,51,205,223,84,86,85,83,226,244,91,210,227,105])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 56 11848360270377178 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,2] 1 2 1
(.leaf (support 2088927 0 []))
(.leaf (support 7135 0 [])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,249,105,1,1,1,1,1,1,1,1,1,1,235,187,539,427,1,0,0,0,1,1,1,1,171,171,731,731,41,0,0,0,1,505,811,811,1,153,875,875,601,441,0,0,0,0,1,1,219,91,1,1,1,1,1,457,409,121,1,1,1,137,203,0,1,1,1,1,889,1,265,265,0,0,777,1,0,0,0,0,0,0,0,1,619,587,841,1,745,1,0,0,0,0,9,1,635,571,649,1,0,0,361,1,0,0,1,1,331,315,283,251,761,1,0,0,665,1,793,1,697,1,393,1,745,1,377,1,347,299,0,0,681,473,1,1,1,1,1,1,1,1,1,1,555,0,827,0,25,27,0,0,1,1,1,1,523,523,0,0,57,75,0,0,857,1,0,0,713,489,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 4) 3) PascalGrowth205Case_4_3.target PascalGrowth205Case_4_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 4) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_4_3.nonnegative x hx

end PascalGrowth205Case_4_3

namespace PascalGrowth205Case_5_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,1,3,462,7,202,463,14,301,372,15,373,464,465,209,466,467,376,304,25,26,306,378,379,380,307,381,218,384,221,385,42,386,387,468,389,469,470,49,50,51,52,53,54,56,57,58,59,60,390,391,392,393,471,70,237,71,72,472,73,238,239,76,77,473,396,317,397,321,474,448,245,246,89,252,475,96,403,326,405,97,406,476,98,254,99,100,101,102,103,104,256,257,477,109,110,478,114,116,407,411,123,124,125,126,413,335,414,479,130,336,269,270,417,132,418,480,340,481,482,422,342,143,344,424,278,483,151,152,153,155,156,426,427,428,161,429,430,351,431,290,484,177,179,180,181,485,486,434,436,487,437]).map vector).toArray
def target : Form := ⟨![360525842670000000,4811119322640000000,-6212987655097500000,-1713910445617500000], terms basis (weight [0,1,0,2,3,18,12,265,4,7,5,8,9,248,24,17,19,81,14,12,236,5,15,46,92,92,46,248,29,28,27,26,25,32,31,30,36,31,25,26,27,28,29,30,31,32,35,38,41,34,46,54,46,52,55,53,51,47,45,48,48,56,42,44,50,57,49,43,221,66,249,74,58,52,220,74,222,55,64,68,65,69,70,45,47,51,53,55,59,67,72,76,48,58,64,68,42,44,65,43,223,83,84,85,86,92,95,92,106,56,100,44,70,226,103,104,44,106,56,100,97,97,74,65,98,224,74,102,80,91,65,69,98,90,227,105,104,57,57,104,44,100,56,71,71,79,103,70,92,60,48,46])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 152 5619721775219343821760290537529193796973101040 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,1] 1 1 1
(.split 1 3 ![0,2,0,3] 2 3 1
(.split 0 3 ![2,0,0,3] 2 3 1
(.split 0 3 ![1,0,0,5] 1 7 2
(.split 2 3 ![0,0,1,2] 1 1 1
(.leaf (support 192610850962420881499093848614651 14345 [-19552,-55516]))
(.split 2 0 ![1,0,4,9] 4 1 1
(.leaf (support 192610850924641949635582636189435 0 []))
(.leaf (support 10064174083772298349800549312091 20486 [-42364,46961]))))
(.split 2 3 ![1,0,4,9] 4 1 1
(.leaf (support 9435281163223279332351694202619 17170 [-45522,1178]))
(.split 2 0 ![2,0,3,6] 3 1 1
(.leaf (support 7844217367097595614211853838075 0 []))
(.leaf (support 9428801169715498472833334175323 18438 [-42470,-53766])))))
(.split 0 2 ![3,0,2,2] 3 2 1
(.split 2 3 ![2,0,3,6] 3 1 1
(.split 0 1 ![3,2,2,5] 4 4 4
(.leaf (support 2773614963518447386679951812187 12550 [-47265,5946]))
(.split 0 2 ![23,0,22,34] 5 4 1
(.leaf (support 2773614944629557911486908393051 17670 [-47792,-42562]))
(.split 0 3 ![13,0,6,12] 3 2 1
(.leaf (support 79857419143991720736848668283 0 []))
(.leaf (support 9682147174885416658331227 0 [])))))
(.split 0 1 ![6,10,4,19] 4 10 2
(.leaf (support 8161131376891828894603786610267 0 []))
(.leaf (support 2773614963519023842969784215131 72 [23447]))))
(.split 0 1 ![4,2,0,3] 8 2 2
(.split 2 1 ![3,2,2,5] 4 4 4
(.leaf (support 9682073387913880373323387 467767 [11411,-27197,-33715]))
(.split 2 3 ![13,0,6,12] 3 2 1
(.leaf (support 9682147174854904942225147 0 []))
(.leaf (support 9682073387873937179567707 0 []))))
(.split 0 2 ![4,0,1,1] 5 1 2
(.split 2 3 ![13,0,6,12] 3 2 1
(.split 0 3 ![28,0,5,17] 5 4 1
(.leaf (support 9682147174850232017806971 0 []))
(.leaf (support 41505244547173377627 17414 [20272,-8686])))
(.leaf (support 36893558528745989723 0 [])))
(.split 0 3 ![3,0,0,1] 7 1 3
(.split 2 3 ![28,0,5,17] 5 4 1
(.leaf (support 9486238210284182300667 0 []))
(.leaf (support 10208732763 6 [-8698])))
(.leaf (support 8185435 6 [-25559])))))))
(.split 0 3 ![4,2,0,3] 8 2 2
(.split 0 3 ![1,2,0,3] 4 12 16
(.leaf (support 2773614965879730411582154089051 4392198 [33649,17699,2563]))
(.split 0 2 ![4,2,12,15] 1 12 1
(.leaf (support 2773614963518538021660836767323 16902 [37456,-30604]))
(.leaf (support 9682031882739753042059795 0 []))))
(.split 0 2 ![3,0,2,2] 3 2 1
(.split 3 2 ![4,2,12,15] 1 12 1
(.leaf (support 10307745444112518737569291 0 []))
(.leaf (support 9682073387878610101888603 6 [27218])))
(.split 0 3 ![11,2,0,3] 7 1 1
(.leaf (support 9678120539 6 [28212]))
(.leaf (support 8152667 6 [50797]))))))
(.split 0 3 ![3,0,2,2] 3 2 1
(.split 0 2 ![3,0,7,2] 1 5 1
(.leaf (support 237696122274948470728671637003 2558979 [47797,-29474,-63629]))
(.leaf (support 10288857707558555426252299 2370 [27453,-56405])))
(.split 0 2 ![1,0,1,0] 1 1 1
(.split 3 2 ![3,0,8,2] 1 6 1
(.leaf (support 7085285263895141580303 52 [-40411]))
(.leaf (support 1161101353709067 11267 [46614,-5337])))
(.split 0 3 ![4,0,1,1] 5 1 2
(.leaf (support 12511372811 12 [-49614]))
(.leaf (support 8154639 13 [29206]))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,745,473,1,1,1,1,1,1,1,1,1,1,603,555,1243,875,1,0,0,0,1,1,1,1,539,539,1611,1611,329,0,0,0,1,937,1819,1819,1,521,2155,2155,1465,889,0,0,0,0,1,1,587,459,1,1,1,1,1,905,793,489,1,1,1,505,571,0,0,1,665,1,2169,1,777,777,41,9,1657,1,25,25,715,0,1403,0,0,1,0,1435,2073,1,1641,1,731,731,0,0,0,1,0,1419,1337,1,0,0,617,1,0,0,1385,1,0,763,0,747,1673,1,683,0,1449,1,1625,1,1369,1,649,1,1641,1,633,1,0,699,25,1,57,1,75,1,139,139,171,347,91,1,155,155,187,0,203,0,0,1,107,313,235,1,299,1,363,363,0,0,251,1,267,1,0,1,0,0,0,1,0,0,1449,1,2345,1,1,859,1515,1515,2091,1579,1,1115,1531,1531,2107,0,2363,0,1225,1227,2025,1147,1,1739,1,1931,2123,2123,0,0,2281,1755,2265,1771,2233,2187,0,0,2217,2203,0,0,0,0,0,1835,1,1,1,1,1,1,1,1,1,1,1,1,1,1801,0,1,0,0,1,1,1,1,1,1,1097,1097,0,987,0,0,1849,1,1705,1705,1049,1,825,825,0,0,1353,1835,1,1,1,1,1,1,1,1,1,1,91,1,1483,953,1225,1227,0,0,1,1,1,1,1,1,0,0,1865,2251,0,0,2425,811,0,0,2377,1691,0,0,25,1,57,1,1179,1,1259,1259,1291,1979,1195,1,1275,1275,1307,0,1323,0,0,1,1211,1961,1883,1,1947,1,1995,1995,0,0,1899,1,1915,1,0,1,0,0,0,1,0,0,1449,1,2345,1,1,1,2043,2043,2315,2299,1,1,2059,2059,2331,0,2411,0,121,123,1497,1161,1,1033,1,283,2395,2395,0,0,1561,1017,1545,1001,425,379,0,0,409,395,0,0,0,0,0,921,1,1,1,1,1,1,1,1,1,1,1,1,1,971,0,1,0,0,1,1,1,1,1,1,0,0,0,1785,0,0,843,1,1067,1067,1723,1,0,0,0,0,1353,921,1,1,1,1,1,1,1,1,1,1,1195,1131,2011,0,121,123,0,0,1,1,1,1,1099,1099,0,0,217,443,0,0,2137,1,0,0,1593,1081,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 5) 0) PascalGrowth205Case_5_0.target PascalGrowth205Case_5_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 5) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_5_0.nonnegative x hx

end PascalGrowth205Case_5_0

namespace PascalGrowth205Case_5_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,1,3,462,202,14,465,376,26,379,380,307,381,218,384,221,385,42,386,387,468,389,469,470,49,50,51,52,53,54,56,57,58,59,60,390,391,392,393,471,70,237,71,72,472,73,238,239,76,77,473,396,317,397,321,474,448,245,246,89,252,475,96,403,326,405,97,406,476,98,254,99,100,101,102,103,104,256,257,477,109,110,478,114,116,407,411,123,124,125,126,413,335,414,479,130,336,269,270,417,132,418,480,340,481,482,422,342,143,344,424,278,483,151,152,153,155,156,426,427,428,161,429,430,351,431,290,484,177,179,180,181,485,486,434,436,487,437]).map vector).toArray
def target : Form := ⟨![27598035609000000000,19229291322000000000,7471991979000000000,-1086592230000000000], terms basis (weight [0,111,0,112,116,259,250,146,236,119,149,149,119,250,29,28,27,26,25,32,31,30,36,31,25,26,27,28,29,30,31,32,35,38,41,34,119,125,119,124,55,53,51,120,45,121,121,126,115,118,123,127,122,117,232,135,251,142,128,124,231,142,233,55,133,136,134,137,138,45,120,51,53,55,59,67,140,76,121,128,133,136,115,118,134,117,223,83,84,85,86,149,152,149,162,126,157,118,138,226,160,161,118,162,126,157,154,154,142,134,155,234,142,159,145,91,134,137,155,148,227,105,161,127,127,161,118,157,126,139,139,116,160,138,149,129,121,119])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 138 343000596632040028183611483003490832334576 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,1] 1 1 1
(.split 1 3 ![0,1,0,5] 1 5 1
(.split 0 3 ![1,0,0,5] 1 5 1
(.leaf (support 11756803145824580888539428863 90 [0]))
(.leaf (support 575864905995604561313380351 64 [429])))
(.leaf (support 1813822663377541734365640703 4147 [50301,34759])))
(.leaf (support 75166121485 57 [0])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,521,249,1,1,1,1,1,1,1,1,1,1,379,331,1019,651,1,0,0,0,1,1,1,1,315,315,1387,1387,137,0,0,0,1,713,1595,1595,1,297,1931,1931,1241,665,0,0,0,0,1,1,363,235,1,1,1,1,1,681,569,265,1,1,1,281,347,0,0,1,441,1,1945,1,553,553,41,9,1433,1,25,25,491,0,1179,0,0,1,0,1211,1849,1,1417,1,507,507,0,0,0,1,0,1195,1113,1,0,0,393,1,0,0,1161,1,0,539,0,523,1449,1,459,0,1225,1,1401,1,1145,1,425,1,1417,1,409,1,0,475,1225,1,2121,1,1,635,1291,1291,1867,1355,1,891,1307,1307,1883,0,2139,0,1001,1003,1801,923,1,1515,1,1707,1899,1899,0,0,2057,1531,2041,1547,2009,1963,0,0,1993,1979,0,0,0,0,0,1611,1,1,1,1,1,1,1,1,1,1,1,1,1,1577,0,1,0,0,1,1,1,1,1,1,873,873,0,763,0,0,1625,1,1481,1481,825,1,601,601,0,0,1129,1611,1,1,1,1,1,1,1,1,1,1,75,1,1259,729,1001,1003,0,0,1,1,1,1,1,1,0,0,1641,2027,0,0,2201,587,0,0,2153,1467,0,0,25,1,57,1,955,1,1035,1035,1067,1755,971,1,1051,1051,1083,0,1099,0,0,1,987,1737,1659,1,1723,1,1771,1771,0,0,1675,1,1691,1,0,1,0,0,0,1,0,0,1225,1,2121,1,1,1,1819,1819,2091,2075,1,1,1835,1835,2107,0,2187,0,89,91,1273,937,1,809,1,123,2171,2171,0,0,1337,793,1321,777,201,155,0,0,185,171,0,0,0,0,0,697,1,1,1,1,1,1,1,1,1,1,1,1,1,747,0,1,0,0,1,1,1,1,1,1,0,0,0,1561,0,0,619,1,843,843,1499,1,0,0,0,0,1129,697,1,1,1,1,1,1,1,1,1,1,971,907,1787,0,89,91,0,0,1,1,1,1,875,875,0,0,105,219,0,0,1913,1,0,0,1369,857,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 5) 1) PascalGrowth205Case_5_1.target PascalGrowth205Case_5_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 5) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_5_1.nonnegative x hx

end PascalGrowth205Case_5_1

namespace PascalGrowth205Case_5_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,1,3,202,14,465,376,26,379,380,307,381,218,384,221,385,42,386,387,468,389,469,470,49,50,51,52,53,54,56,57,58,59,60,390,391,393,70,237,71,72,472,73,238,76,77,473,317,397,321,448,246,252,96,403,98,254,99,100,101,102,103,104,256,257,477,478,114,407,411,123,124,125,126,413,414,269,417,132,480,278,151,152,153,427,428,161,290,179,180,181,485,434,436,487,437]).map vector).toArray
def target : Form := ⟨![37232311002000000000,30837794667000000000,22127375277000000000,3342856482000000000], terms basis (weight [0,167,0,171,263,252,189,236,174,192,192,174,252,29,28,27,26,25,32,31,30,36,31,25,26,27,28,29,30,31,32,35,38,41,34,174,174,55,53,51,175,45,176,176,170,173,178,177,172,239,238,179,238,240,55,45,175,51,53,55,59,67,184,76,176,179,170,173,172,223,83,84,85,86,192,192,173,226,198,173,241,197,188,91,191,227,105,173,183,183,171,198,192,180,176,174])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 96 76626083666696412140238069624 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 8859855978608639 54 [-46603]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,505,233,1,1,1,1,1,1,1,1,1,1,363,315,875,603,1,0,0,0,1,1,1,1,299,299,1115,1115,121,0,0,0,1,665,1243,1243,1,281,1371,1371,1017,617,0,0,0,0,1,1,347,219,1,1,1,1,1,633,553,249,1,1,1,265,331,0,0,1,425,1,1385,1,537,537,41,9,1161,1,25,25,475,0,955,0,0,1,0,987,1337,1,1145,1,491,491,0,0,0,1,0,971,889,1,0,0,377,1,0,0,937,1,0,523,0,507,1177,1,443,0,1001,1,1129,1,921,1,409,1,1145,1,393,1,0,459,0,0,905,1259,1,1,1,1,1,1,1,1,1,1,59,1,1035,681,857,859,0,0,1,1,1,1,1,1,0,0,1273,1403,0,0,1529,571,0,0,1481,1195,0,0,1001,1,1465,1,1,1,1307,1307,1435,1419,1,1,1323,1323,1451,0,1515,0,73,75,1049,825,1,745,1,107,1499,1499,0,0,1081,729,1065,713,185,139,0,0,169,155,0,0,0,0,0,649,1,1,1,1,1,1,1,1,1,1,1,1,1,699,0,1,0,0,1,1,1,1,1,1,0,0,0,1225,0,0,587,1,763,763,1211,1,0,0,0,0,905,649,1,1,1,1,1,1,1,1,1,1,843,811,1291,0,73,75,0,0,1,1,1,1,795,795,0,0,89,203,0,0,1353,1,0,0,1097,777,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 5) 2) PascalGrowth205Case_5_2.target PascalGrowth205Case_5_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 5) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_5_2.nonnegative x hx

end PascalGrowth205Case_5_2

namespace PascalGrowth205Case_5_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,1,3,14,465,26,218,384,221,385,42,386,387,468,389,469,470,49,50,51,52,53,54,56,57,58,59,60,390,70,237,71,72,472,397,321,448,252,403,98,254,99,100,101,102,103,104,256,407,411,123,124,125,126,417,278,153,427,428,161]).map vector).toArray
def target : Form := ⟨![48450365202000000000,39242057667000000000,34935779277000000000,7490371482000000000], terms basis (weight [0,167,0,264,253,236,253,29,28,27,26,25,32,31,30,36,31,25,26,27,28,29,30,31,32,35,38,41,34,55,53,51,206,45,205,243,242,242,55,45,206,51,53,55,59,67,207,76,205,223,83,84,85,86,226,244,91,210,227,105])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 60 181558217973220184 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 4190175 0 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,409,137,1,1,1,1,1,1,1,1,1,1,267,219,619,475,1,0,0,0,1,1,1,1,203,203,795,795,89,0,0,0,1,537,875,875,1,185,939,939,761,489,0,0,0,0,1,1,251,123,1,1,1,1,1,505,457,153,1,1,1,169,235,0,0,1,329,1,953,1,441,441,41,9,841,1,25,25,379,0,699,0,0,1,0,731,905,1,825,1,395,395,0,0,0,1,0,715,633,1,0,0,281,1,0,0,681,1,0,427,0,411,857,1,347,0,745,1,809,1,665,1,313,1,825,1,297,1,0,363,0,0,649,521,1,1,1,1,1,1,1,1,1,1,603,587,891,0,57,59,0,0,1,1,1,1,571,571,0,0,73,107,0,0,921,1,0,0,777,553,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 5) 3) PascalGrowth205Case_5_3.target PascalGrowth205Case_5_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 5) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_5_3.nonnegative x hx

end PascalGrowth205Case_5_3

namespace PascalGrowth205Case_6_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [3,488,8,9,11,12,203,489,14,370,371,490,301,372,15,373,465,375,466,305,26,28,306,37,491,492,493,494,495,496,497,498,384,221,385,42,386,43,44,46,387,499,388,389,500,48,311,52,58,59,61,390,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,65,235,67,68,517,69,394,237,71,72,73,239,76,316,81,82,448,245,399,246,518,90,91,93,94,253,519,96,403,404,520,326,405,97,406,254,100,327,521,114,115,522,119,409,121,410,411,122,412,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,128,269,417,133,541,134,480,420,481,343,146,344,542,425,279,543,544,155,160,428,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,170,177,178,560,561,180,485,562,563,564,565,566,567,568,569,570,571,572]).map vector).toArray
def target : Form := ⟨![-7352798132805000000,-17111759762227500000,-13146244202220000000,1409489431522500000], terms basis (weight [255,20,217,9,21,81,10,16,218,0,1,9,8,7,15,5,22,17,23,2,0,5,4,17,22,6,12,20,19,14,24,3,25,33,34,35,36,41,39,30,37,38,31,32,40,37,25,26,39,40,27,41,42,52,58,60,48,43,44,52,64,65,71,79,66,54,56,57,59,66,67,68,69,70,45,75,76,55,80,63,67,59,45,58,72,64,59,78,46,47,48,49,81,65,61,222,67,77,48,79,80,60,71,266,51,267,56,57,74,84,86,87,85,88,85,83,89,106,90,96,97,74,65,98,71,97,95,70,103,104,69,101,102,102,69,91,63,91,70,69,68,92,44,93,103,71,102,56,268,269,104,100,97,105,105,100,104,103,70,95,107,71,98,65,57,56,54,108,65,64,44,57,74,104,100,97,270,271,109,92,82,58,110,46,42,81,50,94])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 188 392318858244703379582194320508753187214630076257176910331 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,1] 1 1 1
(.split 1 3 ![0,1,0,1] 1 1 1
(.split 0 2 ![1,0,1,1] 1 1 1
(.split 0 3 ![1,0,1,7] 1 6 1
(.split 1 2 ![0,2,1,3] 2 1 1
(.leaf (support 2507151731055485611402439700368942980492179 7758 [57247,-17964]))
(.leaf (support 65615112626669582684460505709333231528851 5114891 [-23412,51538,15681])))
(.split 0 2 ![1,0,5,5] 1 4 1
(.split 1 2 ![0,2,1,3] 2 1 1
(.leaf (support 764544130078060407354969832279487110015890 0 []))
(.leaf (support 65593512651376440035359879438725764967315 24599 [-34134,-3138])))
(.split 1 0 ![1,2,1,3] 2 1 1
(.leaf (support 1344893949374063009934097061742734227 1510942 [-34897,-65164,39714]))
(.leaf (support 65593512651376440035359879438725764967315 24599 [-34134,-3138])))))
(.split 0 1 ![2,1,0,1] 2 1 1
(.split 1 2 ![1,2,1,3] 2 1 1
(.split 0 3 ![2,1,0,12] 1 11 1
(.split 2 3 ![1,0,1,7] 1 6 1
(.leaf (support 1427971334328604165256405201523141523 11 [4246]))
(.leaf (support 1344893949374063009934097061742734227 4875 [51176,-33725])))
(.split 0 3 ![4,2,0,5] 19 3 11
(.split 0 1 ![7,8,3,14] 2 6 2
(.leaf (support 1344812819735648403252401272737590163 5051147 [43896,-29871,6741]))
(.leaf (support 2545241106762697451045678574483 1593099 [11562,-14076,40928])))
(.split 0 1 ![7,8,3,11] 2 3 1
(.split 3 2 ![5,2,1,6] 2 2 2
(.leaf (support 635899861688873052776786835 2562571 [30368,5808,-50851]))
(.leaf (support 635937640620736078653778835 18955 [-25573,15499])))
(.split 0 2 ![5,2,1,3] 2 1 1
(.split 3 2 ![5,2,1,6] 2 2 2
(.leaf (support 7253713086754215261203347 4000779 [19145,50480,-23755]))
(.leaf (support 7253703863382178406427539 6667 [-8247,-16347])))
(.split 0 1 ![5,4,1,5] 4 1 3
(.leaf (support 7253703863382178406427539 6667 [-8247,-16347]))
(.leaf (support 2417853010971072030665619 18443 [-11639,32716])))))))
(.split 0 3 ![4,2,0,9] 2 7 1
(.leaf (support 1427971334328604165256405201518947219 3083 [-10936,-6715]))
(.split 0 1 ![1,2,0,2] 1 3 2
(.leaf (support 15579754740939784931396661956935571 0 []))
(.split 0 3 ![4,2,0,5] 8 3 7
(.leaf (support 2862772651576681670893993028499 11 [-50262]))
(.split 0 2 ![7,8,3,11] 2 3 1
(.leaf (support 10558762989085749389896280979 16651 [-46841,54113]))
(.split 0 1 ![1,1,0,1] 1 1 3
(.leaf (support 626223723542101184009759635 11 [-52474]))
(.split 0 2 ![5,4,1,5] 4 1 3
(.leaf (support 7253556289429657717402515 797963 [-28569,19037,7661]))
(.leaf (support 1227626621310430099 267787 [-26047,-40766,-54380])))))))))
(.split 0 3 ![3,0,0,2] 3 2 1
(.split 1 3 ![2,1,0,12] 1 11 1
(.split 2 3 ![1,0,1,7] 1 6 1
(.leaf (support 118217259009529889128339 57 [-9309]))
(.leaf (support 2535318243635264475064223755155 26379 [57037,-8480])))
(.split 1 2 ![5,2,1,3] 2 1 1
(.split 1 3 ![109,45,19,141] 19 7 1
(.leaf (support 2535318243635264475613946014611 3851 [46210,-643]))
(.leaf (support 1155498108240358291 593163 [18827,-38131,64803])))
(.split 1 3 ![4,2,0,5] 19 3 11
(.split 2 3 ![109,45,19,141] 19 7 1
(.leaf (support 317538993324688322003082379155 0 []))
(.leaf (support 1155498107162422163 11 [-30980])))
(.leaf (support 324802741365651 1313035 [-36941,20312,-60471])))))
(.split 1 2 ![5,2,1,3] 2 1 1
(.split 0 2 ![2,0,1,1] 2 2 2
(.leaf (support 1153246307352931219 3339 [25955,-60339]))
(.leaf (support 5073811 4363 [23559,53881])))
(.leaf (support 879507 330763 [-8050,56931,53881]))))))
(.split 0 1 ![2,1,0,0] 2 1 1
(.split 0 2 ![2,1,3,3] 2 6 2
(.split 1 2 ![0,1,2,2] 1 2 1
(.split 3 0 ![2,6,3,8] 5 1 1
(.leaf (support 4086345244245368362040899336265294230 67 [-16303]))
(.split 3 1 ![0,4,2,5] 3 1 1
(.leaf (support 21867228501405813370096704155373536043922 0 []))
(.leaf (support 65604478782346694741610403157001659769747 12 [41911]))))
(.split 1 2 ![0,2,1,1] 3 1 2
(.split 3 0 ![2,6,3,8] 5 1 1
(.split 0 2 ![2,4,9,9] 1 3 1
(.split 2 1 ![0,1,1,1] 1 1 3
(.leaf (support 4086345249351833242864534940591088018 0 []))
(.leaf (support 21782157828506326145032566041004287746454 24595 [17484,34307])))
(.split 0 1 ![4,8,9,9] 2 3 1
(.leaf (support 4086345249351833095290582346619707666 1283 [-3883,-52046]))
(.leaf (support 1344812502861570340483755040879960470 0 []))))
(.split 3 2 ![0,4,2,5] 3 1 1
(.split 2 1 ![0,1,1,1] 1 1 3
(.leaf (support 4086345602164744439774374039144915218 0 []))
(.leaf (support 21782157828506326145032566041004287746454 1264915 [17186,-6458,38794])))
(.leaf (support 1427889689745704250914659225045066515 0 []))))
(.split 3 0 ![2,6,3,8] 5 1 1
(.split 1 0 ![2,6,3,3] 5 1 1
(.split 0 2 ![4,8,9,9] 2 3 1
(.leaf (support 15576901405161985638260275050209554 0 []))
(.leaf (support 15579435855283387445699262365589906 4099 [-21722,32993])))
(.leaf (support 98656504516138676182351738637934867 28426 [-30185,46429])))
(.leaf (support 1427885252968598729745271116938617619 780 [41607,-34863])))))
(.split 3 2 ![2,6,3,8] 5 1 1
(.split 1 2 ![2,6,3,3] 5 1 1
(.split 0 3 ![64,47,9,24] 29 3 1
(.split 0 3 ![22,26,9,24] 8 63 29
(.split 0 2 ![42,46,23,48] 5 8 3
(.split 2 1 ![2,4,3,3] 2 3 5
(.leaf (support 36267785219607977915343122 21000 [-6641,-28074]))
(.leaf (support 5192296894802612848138472097079698 856067 [-886,62225,-13298])))
(.leaf (support 655237804862298115364905234 0 [])))
(.split 0 2 ![174,112,116,141] 5 101 3
(.split 3 2 ![42,46,23,48] 5 8 3
(.split 0 1 ![174,358,203,213] 2 261 5
(.split 2 1 ![2,4,3,3] 2 3 5
(.leaf (support 36267775996218348874522898 8 [9191]))
(.leaf (support 5192296894802612848138472097079698 7427 [-2634,-1109])))
(.leaf (support 36267785219607975767859602 5315843 [-15523,-14671,-9310])))
(.leaf (support 16924962774315481060892946 7225 [-7653,26704])))
(.leaf (support 7253556073283259587371282 17679 [-36510,-21053]))))
(.split 0 2 ![8,4,3,3] 9 3 3
(.split 3 2 ![174,112,116,141] 5 101 3
(.split 0 2 ![6,3,4,4] 5 7 9
(.split 0 1 ![6,12,7,7] 2 9 5
(.split 3 1 ![174,358,203,213] 2 261 5
(.leaf (support 15576900515397304759228133221097878 32 [39036]))
(.leaf (support 36267785219607975767859602 7427 [-49497,-63890])))
(.leaf (support 36267775888149547856191890 209411 [-7523,22079,3811])))
(.leaf (support 16924962774315481060892690 0 [])))
(.leaf (support 7253556073283259587371282 17679 [-36510,-21053])))
(.leaf (support 2417851641903238281699346 83 [-51221]))))
(.split 0 3 ![64,47,9,24] 29 3 1
(.split 0 3 ![22,26,9,24] 8 63 29
(.leaf (support 10558758266719433641722651411 25103 [-14805,-43226]))
(.leaf (support 7253556289438451662594835 10511 [35174,14960])))
(.leaf (support 2417851641903240429174802 9008 [-65054,916]))))
(.split 0 3 ![8,7,0,3] 4 3 1
(.split 0 3 ![2,6,0,5] 1 17 4
(.leaf (support 15577219439695351434889070746020627 9743 [-11245,-44455]))
(.split 0 2 ![82,110,27,96] 8 9 1
(.leaf (support 5192307572035599258636676709229331 9743 [2014,64441]))
(.leaf (support 7253556325467248681558803 18444 [1439,64502]))))
(.split 0 2 ![64,47,9,24] 29 3 1
(.split 3 2 ![82,110,27,96] 8 9 1
(.split 0 2 ![22,26,9,24] 8 63 29
(.leaf (support 10558758266719433641722651411 25103 [-14805,-43226]))
(.leaf (support 7253556289438451662594835 10511 [35174,14960])))
(.leaf (support 7253556289438451662594835 56 [2936])))
(.leaf (support 1125869707853825 0 []))))))
(.split 0 2 ![1,0,1,1] 1 1 1
(.split 1 2 ![2,1,3,3] 2 6 2
(.split 0 2 ![1,0,5,5] 1 4 1
(.split 3 1 ![2,6,3,8] 5 1 1
(.leaf (support 4086345244168072665143445972046340502 8992 [25693,-54389]))
(.leaf (support 65604478782425922904124667635332692075411 12 [59381])))
(.split 3 1 ![2,6,3,8] 5 1 1
(.leaf (support 1344807432220483801333977318702211990 1512736 [-45556,15822,8071]))
(.split 3 2 ![1,10,5,15] 10 1 1
(.leaf (support 1427889252559555293103642528229122962 19479 [-43664,-10687]))
(.leaf (support 15579436435605707362015625545018259 99 [26403])))))
(.split 1 3 ![8,7,0,3] 4 3 1
(.split 1 0 ![23,14,7,13] 2 7 1
(.split 3 2 ![2,6,3,8] 5 1 1
(.split 1 3 ![110,110,55,124] 8 18 2
(.leaf (support 16924972105756316786779026 21505 [1229,55821]))
(.split 1 2 ![33,19,22,28] 5 25 5
(.leaf (support 16924962882384279932003218 1 [52904]))
(.leaf (support 7253556217372059384177554 9747 [47858,-42769]))))
(.split 3 0 ![1,2,1,3] 2 1 1
(.split 1 2 ![110,110,55,124] 8 18 2
(.leaf (support 16924962882384279931741075 3347 [-21902,-44622]))
(.split 1 3 ![4,4,2,5] 2 18 16
(.leaf (support 36267785219590387877569426 0 []))
(.leaf (support 7253556217372059384177554 9747 [47858,-42769]))))
(.split 1 3 ![23,32,7,31] 1 18 1
(.leaf (support 11951440811491929615396530963 99 [33421]))
(.split 1 2 ![110,110,55,124] 8 18 2
(.leaf (support 10558758266719275316343499667 0 []))
(.split 1 0 ![4,4,2,5] 2 18 16
(.leaf (support 655237952436233117150505875 0 []))
(.leaf (support 7253556289429653422105363 1311752 [33901,-47443,11557])))))))
(.split 1 2 ![18,14,7,12] 5 7 3
(.split 3 2 ![2,6,3,8] 5 1 1
(.split 0 3 ![110,110,55,124] 8 18 2
(.split 1 2 ![24,17,16,21] 5 15 5
(.leaf (support 36267785183561586562851218 9491 [2375,-50798]))
(.leaf (support 16924962846355485060260755 56 [-25827])))
(.split 0 2 ![33,19,22,28] 5 25 5
(.leaf (support 16924962774297888874848658 19 [-629]))
(.leaf (support 7253556073265667401343378 0 []))))
(.split 0 3 ![23,32,7,31] 1 18 1
(.split 1 3 ![18,43,7,41] 1 29 1
(.leaf (support 11951440811491929615396530963 99 [33421]))
(.leaf (support 16924962846355485060260243 56 [-51070])))
(.split 0 2 ![110,110,55,124] 8 18 2
(.leaf (support 16924962846355485060260755 56 [-25827]))
(.leaf (support 7253556289429655569589011 8204 [11646,53570])))))
(.split 0 3 ![23,32,7,31] 1 18 1
(.split 2 3 ![18,43,7,41] 1 29 1
(.split 1 3 ![2,4,0,3] 1 9 4
(.leaf (support 11951440811491929615396530963 99 [33421]))
(.leaf (support 7253556325467248681560851 84 [38422])))
(.leaf (support 7253556325467248681558803 0 [])))
(.leaf (support 7253556145314465346235155 4367 [-49506,19308])))))
(.split 1 2 ![8,4,3,3] 9 3 3
(.split 3 2 ![18,14,7,12] 5 7 3
(.split 1 2 ![6,3,4,4] 5 7 9
(.leaf (support 16924962774297888874848658 19 [-629]))
(.leaf (support 7253556073186433844666770 1829 [-5954,58360])))
(.split 3 0 ![23,14,7,13] 2 7 1
(.leaf (support 2417852794727916608971154 0 []))
(.leaf (support 2577222909042962 0 []))))
(.split 3 0 ![23,14,7,13] 2 7 1
(.split 1 0 ![5,2,1,1] 2 1 1
(.leaf (support 2295128920187282 0 []))
(.leaf (support 2577222909042962 15 [-7528])))
(.leaf (support 2577222909042962 15 [-7528]))))))
(.split 0 3 ![2,1,0,1] 2 1 1
(.split 1 3 ![8,7,0,3] 4 3 1
(.split 3 2 ![1,2,1,3] 2 1 1
(.split 1 2 ![23,14,7,13] 2 7 1
(.split 0 3 ![7,8,3,11] 2 3 1
(.split 1 3 ![4,4,2,5] 2 18 16
(.leaf (support 36272655160025847199196051 0 []))
(.leaf (support 7253556217372059384177555 9747 [38998,8768])))
(.leaf (support 2577154189583251 1181452 [-18582,853,-48000])))
(.split 1 3 ![25,32,9,33] 2 9 1
(.split 0 3 ![7,8,3,11] 2 3 1
(.split 2 3 ![4,4,2,5] 2 18 16
(.leaf (support 655237952436233117150505875 0 []))
(.leaf (support 16924962846346686819754899 44 [51738])))
(.split 0 1 ![57,48,9,49] 16 1 1
(.leaf (support 7253556289429653422107539 0 []))
(.leaf (support 74705185691167635 0 []))))
(.split 0 3 ![57,48,9,49] 16 1 1
(.leaf (support 7253556145314465346233107 1114892 [-31485,-51312,-46673]))
(.leaf (support 74705185422732051 5384 [47841,-43812])))))
(.split 0 3 ![1,2,0,2] 1 3 2
(.split 1 3 ![2,6,0,5] 1 17 4
(.leaf (support 15579754740897283633200368730794899 0 []))
(.split 1 2 ![25,32,9,33] 2 9 1
(.leaf (support 10558758266719275316343237523 0 []))
(.leaf (support 7253556325467248681560851 15 [34476]))))
(.split 0 2 ![7,8,3,11] 2 3 1
(.split 1 2 ![25,32,9,33] 2 9 1
(.leaf (support 10558758266719275316343499667 0 []))
(.split 1 0 ![201,189,21,134] 19 7 1
(.leaf (support 7253556289429655569591059 56 [-15281]))
(.leaf (support 7253556325467248681560851 15 [34476]))))
(.split 0 3 ![1,1,0,1] 1 1 3
(.split 1 2 ![201,189,21,134] 19 7 1
(.leaf (support 7253556289429655569591059 56 [-15281]))
(.leaf (support 626223723542101179714513683 33 [30313])))
(.split 1 2 ![201,189,21,134] 19 7 1
(.split 0 2 ![5,4,1,5] 4 1 3
(.leaf (support 7253556289429655569591059 12296 [46791,52472]))
(.leaf (support 74705184348990227 0 [])))
(.leaf (support 2647590579481363 0 [])))))))
(.split 3 2 ![23,14,7,13] 2 7 1
(.split 1 2 ![5,2,1,1] 2 1 1
(.leaf (support 8143392236307 10504 [-63992,-54089]))
(.leaf (support 325353033704211 780 [28077,-16476])))
(.leaf (support 325353033704211 780 [28077,-16476]))))
(.split 1 2 ![5,2,1,1] 2 1 1
(.split 3 2 ![5,2,1,3] 2 1 1
(.split 0 2 ![2,0,1,1] 2 2 2
(.leaf (support 8144465977618 1283 [1226,-42317]))
(.leaf (support 25491 4099 [16939,54823])))
(.leaf (support 25363 1032 [-16618,-21079])))
(.leaf (support 11027 0 [])))))))
(.split 0 2 ![2,0,3,0] 2 3 1
(.split 1 3 ![0,1,2,2] 1 2 1
(.split 0 3 ![2,0,10,7] 1 7 1
(.split 1 2 ![0,1,3,2] 1 1 1
(.split 3 2 ![0,0,2,1] 1 1 1
(.leaf (support 21793020113237120982938917822490243784886 3844 [27434,-11668]))
(.leaf (support 21878049247722125772564735103109586772150 0 [])))
(.leaf (support 21867249270256528073583855599205461811350 9 [58868])))
(.split 0 1 ![2,7,17,14] 1 7 1
(.split 1 2 ![0,1,3,2] 1 1 1
(.leaf (support 21782178597376074233289813010048278880438 19475 [57963,29131]))
(.leaf (support 21867249270256528054694389667726880956566 9 [58868])))
(.split 1 2 ![2,7,24,14] 1 7 1
(.leaf (support 21782178597376074233215953976159402746046 12307 [16789,21949]))
(.leaf (support 4086345248578120573042921963712962742 19 [37827])))))
(.split 1 3 ![0,2,1,1] 3 1 2
(.split 0 3 ![2,7,17,14] 1 7 1
(.split 1 2 ![0,2,4,1] 1 3 1
(.split 3 2 ![0,1,3,2] 1 1 1
(.leaf (support 21782178597376074233289813010048278880438 19475 [57963,29131]))
(.split 3 1 ![0,2,4,3] 4 1 3
(.leaf (support 21782178597396500243938021925321602785430 0 []))
(.leaf (support 21782178597396655024221846446418912632982 0 []))))
(.split 3 1 ![0,1,1,1] 1 1 3
(.leaf (support 21782157828189413494753571300988998934678 3127 [46519,31204]))
(.split 3 2 ![0,2,4,3] 4 1 3
(.leaf (support 21782178597396654674766744728442201202838 0 []))
(.leaf (support 21867249189443801940837201668869780955542 107 [-61260])))))
(.split 1 2 ![0,2,4,1] 1 3 1
(.split 3 2 ![2,7,24,14] 1 7 1
(.leaf (support 21782178597376074233216026033753440673982 67 [7016]))
(.leaf (support 21782157828188639782229017797596878495894 12307 [59747,41104])))
(.leaf (support 4086345248578120573042921946533093526 9015 [-24872,4892]))))
(.leaf (support 1448658465023181291175262393636773910 4730372 [-60788,-11788,48498]))))
(.split 0 1 ![2,1,0,0] 2 1 1
(.split 0 3 ![2,1,3,3] 2 6 2
(.split 1 3 ![0,1,2,2] 1 2 1
(.split 2 3 ![2,0,10,7] 1 7 1
(.leaf (support 4086345244245368362040899336265294230 67 [-16303]))
(.split 2 1 ![2,7,17,14] 1 7 1
(.leaf (support 21782157828188639820081736636853174165910 0 []))
(.leaf (support 1427889257008288827235307843152273590 26387 [-35599,22079]))))
(.split 1 3 ![0,2,1,1] 3 1 2
(.split 2 3 ![2,7,17,14] 1 7 1
(.split 0 3 ![2,4,9,9] 1 3 1
(.split 3 1 ![0,1,1,1] 1 1 3
(.leaf (support 21782157828189413494753571300988998934678 0 []))
(.leaf (support 21867249189423994900208347354095243256214 19 [32840])))
(.split 0 1 ![4,8,9,9] 2 3 1
(.leaf (support 21782157828189413494753571300988998934678 14857 [49332,55743]))
(.leaf (support 1427889252056528667778936522202702230 0 []))))
(.split 0 1 ![4,8,9,9] 2 3 1
(.leaf (support 4086345248578120573042921946533093526 9015 [-24872,4892]))
(.leaf (support 1427889257008288827235307843152273590 26387 [-35599,22079]))))
(.split 1 0 ![2,6,3,3] 5 1 1
(.split 0 3 ![4,8,9,9] 2 3 1
(.leaf (support 5192306914379805845851009089298454 0 []))
(.leaf (support 15576900554082930914838672773767318 12297 [-65229,-35588])))
(.leaf (support 15576905583209618244433101344219158 15 [-35177])))))
(.split 1 3 ![2,6,3,3] 5 1 1
(.split 0 3 ![8,4,3,3] 9 3 3
(.split 0 3 ![6,3,4,4] 5 7 9
(.split 0 1 ![6,12,7,7] 2 9 5
(.leaf (support 5192306798327649502167140562657686 114 [-20916]))
(.leaf (support 36267775960207144041603094 2883848 [-62124,-65446,37106])))
(.leaf (support 16924962774315481060892690 3 [-19923])))
(.leaf (support 7253554920361754980515858 7427 [-44333,52976])))
(.leaf (support 7253554920361754980515858 7427 [-44333,52976]))))
(.split 0 3 ![2,0,3,3] 2 3 1
(.split 1 3 ![2,1,3,3] 2 6 2
(.split 2 3 ![2,0,10,7] 1 7 1
(.leaf (support 4086345243549102497926803192848081302 67 [-1614]))
(.leaf (support 15579435855283389643103432822513854 0 [])))
(.split 1 3 ![8,4,3,3] 9 3 3
(.split 1 3 ![6,3,4,4] 5 7 9
(.leaf (support 36272507477651991623917750 0 []))
(.leaf (support 2417852794736162946179478 19 [49038])))
(.split 1 0 ![22,8,9,9] 8 3 1
(.leaf (support 2417852794736162946179478 19 [49038]))
(.leaf (support 7869856489490 3075 [35266,-54463])))))
(.split 1 3 ![22,8,9,9] 8 3 1
(.split 0 3 ![2,0,1,1] 8 2 6
(.leaf (support 2417852794445891876446358 2569 [23767,-37230]))
(.leaf (support 24726 3079 [56878,37196])))
(.leaf (support 24630 65799 [49924,1565,42990])))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,2457,601,601,0,0,1,1801,0,0,0,0,0,0,1,0,1131,1291,1,2169,1,1753,0,0,0,0,1,41,1099,1307,1,1321,0,0,1,745,0,0,1,1,667,715,571,619,1,1769,0,0,1,1353,1,1849,1,1673,1,809,1,1753,1,761,635,731,1,0,1,569,1,2473,825,825,153,329,1,1833,169,169,0,683,0,1243,1,0,1547,0,1,2201,1,1817,699,699,0,0,1,0,1387,0,1,1193,0,0,1,521,0,0,1,1225,795,0,779,0,1,1865,0,587,1,1561,1,1785,1,1209,1,553,1,1817,1,537,651,0,171,0,315,41,1,505,361,361,345,249,1,409,217,217,201,9,185,59,139,137,427,0,1,489,1,473,233,233,123,123,379,281,459,0,27,441,75,75,267,393,299,299,1,0,1,41,1,859,1371,1371,0,1499,1,1035,0,0,0,0,0,0,1,0,1,0,1,1883,1,2011,0,0,0,0,1,0,1,0,1,0,0,0,1,0,0,0,1563,0,2315,2059,1,2841,2713,2713,2697,2617,1,2393,2249,2249,2233,2153,2217,2041,139,137,2763,0,1,2825,1,2809,2601,2601,1273,1273,1707,1067,2795,0,2073,2409,2025,2025,1081,1721,1049,1049,1,0,1,2059,1,2377,2137,2137,1001,1993,1,1689,1257,1257,0,1017,0,905,1,0,1339,0,1,1657,1,1481,889,889,0,0,1,0,1,0,1,0,0,0,1,0,0,0,171,1353,315,2521,955,2841,971,971,987,1963,1115,2393,1147,1147,1163,2091,1179,2539,1531,1529,1739,1945,1915,2825,1931,2441,1979,1979,2187,2187,2363,2649,2427,2489,2507,2777,2555,2555,2635,2745,2667,2667,1,1353,1,2521,1,2377,2123,2123,0,2587,1,1689,0,0,0,0,0,0,1,0,1,873,1,1657,1,89,0,0,0,0,1,937,1,841,1,0,0,0,1,0,0,0,1563,0,2315,1433,1,3001,2345,2345,2329,1641,1,2889,1609,1609,1593,9,1577,1451,1531,1529,2907,0,1,2985,1,2969,1625,1625,1515,1515,2731,2281,2955,0,1419,2937,1467,1467,2267,2873,2299,2299,1,0,1,1433,1,2921,1401,1401,0,107,1,2681,0,0,0,0,0,0,1,0,2107,0,1,2857,1,2569,0,0,0,0,1,0,1915,0,1,1897,0,0,1,921,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 6) 0) PascalGrowth205Case_6_0.target PascalGrowth205Case_6_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 6) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_6_0.nonnegative x hx

end PascalGrowth205Case_6_0

namespace PascalGrowth205Case_6_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [3,8,12,203,14,370,371,305,26,384,221,385,42,386,43,44,46,387,499,388,389,500,48,311,52,58,59,61,390,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,65,235,67,68,517,69,394,237,71,72,73,239,76,316,81,82,448,245,399,246,518,90,91,93,94,253,519,96,403,404,520,326,405,97,406,254,100,327,521,114,115,522,119,409,121,410,411,122,412,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,128,269,417,133,541,134,480,420,481,343,146,344,542,425,279,543,544,155,160,428,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,170,177,178,560,561,180,485,562,563,564,565,566,567,568,569,570,571,572]).map vector).toArray
def target : Form := ⟨![10936099020000000000,-5381387946000000000,-2014772167500000000,6172232532000000000], terms basis (weight [116,228,146,113,229,0,111,112,0,25,33,34,35,36,41,39,30,37,38,31,32,40,37,25,26,39,40,27,41,115,124,128,129,121,117,118,124,133,134,139,116,135,125,126,127,59,135,67,136,137,138,45,75,76,55,145,132,67,59,45,128,140,133,59,144,119,120,121,122,146,134,130,233,67,143,121,116,145,129,139,272,51,273,126,127,142,84,86,87,85,88,85,83,89,162,148,153,154,142,134,155,139,154,152,138,160,161,137,158,159,159,137,91,132,91,138,137,136,149,118,150,160,139,159,126,274,275,161,157,154,105,105,157,161,160,138,152,163,139,155,134,127,126,125,164,134,133,118,127,142,161,157,154,276,277,165,149,147,128,166,119,115,146,123,151])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 165 46768052368724749038481035293192051317051658183709 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,1] 1 1 1
(.leaf (support 12886346941507945307483018360827 3614 [-64726,-57487]))
(.leaf (support 18158513856219967730 1115651 [0,0,0])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,2089,233,233,0,0,1,1433,0,0,0,0,0,0,1,0,763,923,1,1801,1,1385,0,0,0,0,1,25,731,939,1,953,0,0,1,377,0,0,1,1,299,347,203,251,1,1401,0,0,1,985,1,1481,1,1305,1,441,1,1385,1,393,267,363,1,0,1,201,1,2105,457,457,89,137,1,1465,105,105,0,315,0,875,1,0,1179,0,1,1833,1,1449,331,331,0,0,1,0,1019,0,1,825,0,0,1,153,0,0,1,857,427,0,411,0,1,1497,0,219,1,1193,1,1417,1,841,1,185,1,1449,1,169,283,0,1,0,1,25,1,491,1003,1003,0,1131,1,667,0,0,0,0,0,0,1,0,1,0,1,1515,1,1643,0,0,0,0,1,0,1,0,1,0,0,0,1,0,0,0,1195,0,1947,1691,1,2473,2345,2345,2329,2249,1,2025,1881,1881,1865,1785,1849,1673,75,73,2395,0,1,2457,1,2441,2233,2233,905,905,1339,699,2427,0,1705,2041,1657,1657,713,1353,681,681,1,0,1,1691,1,2009,1769,1769,633,1625,1,1321,889,889,0,649,0,537,1,0,971,0,1,1289,1,1113,521,521,0,0,1,0,1,0,1,0,0,0,1,0,0,0,107,985,123,2153,587,2473,603,603,619,1595,747,2025,779,779,795,1723,811,2171,1163,1161,1371,1577,1547,2457,1563,2073,1611,1611,1819,1819,1995,2281,2059,2121,2139,2409,2187,2187,2267,2377,2299,2299,1,985,1,2153,1,2009,1755,1755,0,2219,1,1321,0,0,0,0,0,0,1,0,1,505,1,1289,1,41,0,0,0,0,1,569,1,473,1,0,0,0,1,0,0,0,1195,0,1947,1065,1,2633,1977,1977,1961,1273,1,2521,1241,1241,1225,9,1209,1083,1163,1161,2539,0,1,2617,1,2601,1257,1257,1147,1147,2363,1913,2587,0,1051,2569,1099,1099,1899,2505,1931,1931,1,0,1,1065,1,2553,1033,1033,0,59,1,2313,0,0,0,0,0,0,1,0,1739,0,1,2489,1,2201,0,0,0,0,1,0,1547,0,1,1529,0,0,1,553,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 6) 1) PascalGrowth205Case_6_1.target PascalGrowth205Case_6_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 6) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_6_1.nonnegative x hx

end PascalGrowth205Case_6_1

namespace PascalGrowth205Case_6_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [3,8,12,203,370,371,26,384,221,385,42,386,43,44,46,387,499,388,389,500,48,311,52,58,59,61,390,501,503,504,505,506,507,511,512,65,67,394,237,71,72,73,76,316,81,82,448,399,246,518,90,91,93,94,519,96,403,404,520,326,405,97,406,254,100,327,522,119,409,121,410,411,122,412,524,525,530,534,537,538,539,128,417,480,420,481,343,146,344,425,160,428,547,550,551,557,170,563,564,565,566,567,568,569,570,571,572]).map vector).toArray
def target : Form := ⟨![22455239754000000000,6337278072000000000,10162660287000000000,11913773094000000000], terms basis (weight [171,236,189,168,0,167,0,25,33,34,35,36,41,39,30,37,38,31,32,40,37,25,26,39,40,27,41,170,179,180,176,172,173,183,171,59,67,45,75,76,55,188,67,59,45,179,184,59,187,174,175,176,177,189,181,240,67,186,176,171,188,180,183,278,51,279,84,86,87,85,88,85,83,89,191,195,183,198,196,197,197,91,91,192,173,193,198,183,197,280,105,105,198,199,183,200,173,201,192,190,179,202,174,170,189,178,194])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 107 162250526468366468204468715940109 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 32716853700722170 853541 [-20634,-11224,-6479]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,1449,201,201,0,0,1,1113,0,0,0,0,0,0,1,0,587,683,1,1305,1,1065,0,0,0,0,1,25,571,699,1,713,0,0,1,345,0,0,1,1,267,315,171,219,1,1081,0,0,1,745,1,1161,1,1033,1,409,1,1065,1,361,235,331,1,0,1,169,1,1465,425,425,73,105,1,1145,89,89,0,283,0,651,1,0,907,0,1,1321,1,1129,299,299,0,0,1,0,763,0,1,601,0,0,1,121,0,0,1,633,395,0,379,0,1,1177,0,187,1,921,1,1097,1,617,1,153,1,1129,1,137,251,0,1,0,1,1243,1,1433,1289,1289,537,1225,1,1049,665,665,0,553,0,489,1,0,731,0,1,1017,1,857,473,473,0,0,1,0,1,0,1,0,0,0,1,0,0,0,1,745,1,1481,1,1433,1275,1275,0,1515,1,1049,0,0,0,0,0,0,1,0,1,457,1,1017,1,41,0,0,0,0,1,521,1,441,1,0,0,0,1,0,0,0,923,0,1387,809,1,1705,1417,1417,1401,1001,1,1593,969,969,953,9,937,827,891,889,1611,0,1,1689,1,1673,985,985,875,875,1547,1353,1659,0,795,1641,843,843,1339,1577,1371,1371,1,0,1,809,1,1625,777,777,0,59,1,1529,0,0,0,0,0,0,1,0,1259,0,1,1561,1,1497,0,0,0,0,1,0,1211,0,1,1193,0,0,1,505,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 6) 2) PascalGrowth205Case_6_2.target PascalGrowth205Case_6_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 6) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_6_2.nonnegative x hx

end PascalGrowth205Case_6_2

namespace PascalGrowth205Case_6_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [8,203,370,371,26,384,221,385,42,386,43,44,46,387,499,388,389,500,48,311,52,58,59,61,390,506,65,67,394,237,71,72,76,316,81,448,399,246,90,403,404,100,522,119,409,121,410,411,122,412,524,525,537,128,417,160,428,550,557,563,567]).map vector).toArray
def target : Form := ⟨![26243096754000000000,22733485272000000000,21523655487000000000,18514817094000000000], terms basis (weight [236,203,0,167,0,25,33,34,35,36,41,39,30,37,38,31,32,40,37,25,26,39,40,27,41,205,59,67,45,75,76,55,67,59,45,207,59,209,206,67,208,51,84,86,87,85,88,85,83,89,210,211,212,91,91,105,105,213,214,215,216])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 61 2170456981438077506 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 98846 6 [0]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,889,169,169,0,0,1,729,0,0,0,0,0,0,1,0,443,523,1,857,1,681,0,0,0,0,1,9,427,539,1,553,0,0,1,313,0,0,1,1,235,283,139,187,1,697,0,0,1,569,1,777,1,665,1,377,1,681,1,329,203,299,1,0,1,137,1,905,393,393,41,73,1,761,57,57,0,251,0,507,1,0,635,0,1,873,1,745,267,267,0,0,1,0,587,0,1,457,0,0,1,89,0,0,1,489,363,0,347,0,1,793,0,155,1,649,1,713,1,473,1,121,1,745,1,105,219,0,1,0,1,617,1,969,601,601,0,27,1,937,0,0,0,0,0,0,1,0,843,0,1,953,1,921,0,0,0,0,1,0,827,0,1,809,0,0,1,409,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 6) 3) PascalGrowth205Case_6_3.target PascalGrowth205Case_6_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 6) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_6_3.nonnegative x hx

end PascalGrowth205Case_6_3

namespace PascalGrowth205Case_7_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [573,7,201,9,12,203,14,372,574,465,23,25,26,218,575,576,384,221,385,42,386,222,44,224,387,468,577,389,500,226,441,469,470,50,58,231,390,578,579,580,581,582,506,507,583,584,585,586,512,513,587,516,588,233,589,235,236,67,68,70,237,71,472,238,590,240,444,244,82,322,245,246,591,89,251,91,94,253,96,403,405,99,101,327,256,257,592,107,258,593,262,264,411,265,594,595,596,597,598,526,527,599,530,531,533,600,601,602,603,537,538,539,267,604,270,417,134,605,480,141,143,144,278,606,149,607,283,428,608,609,610,611,548,550,551,612,554,613,557,614,290,292,615,616,617,618,619,620]).map vector).toArray
def target : Form := ⟨![-1602323390400000000,-2406508116090000000,2072003169487500000,-2371185498397500000], terms basis (weight [20,217,9,21,10,281,11,9,22,17,23,10,217,17,22,20,36,35,34,33,25,41,39,30,32,31,38,37,40,37,25,29,31,26,28,27,27,42,52,58,60,48,44,43,52,64,65,71,66,79,54,56,57,59,66,67,68,69,70,55,76,75,45,80,63,67,59,45,64,72,58,58,46,47,48,49,65,282,257,55,48,51,266,258,53,70,56,256,57,84,86,85,223,83,106,90,106,97,74,65,98,225,97,71,95,70,103,104,69,102,101,74,91,63,80,226,70,92,44,93,65,103,224,56,98,104,105,227,100,104,103,70,95,71,107,57,56,54,79,71,44,57,104,109,48,60,92,46])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 148 356810304129979293586645180661604302684024829 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 0 3 ![2,0,0,3] 2 3 1
(.split 1 3 ![0,1,0,2] 1 2 1
(.split 0 2 ![2,0,7,3] 1 7 1
(.split 2 3 ![0,0,2,1] 2 1 1
(.split 0 1 ![2,3,7,9] 3 9 3
(.leaf (support 422660537969033857055056193379755 0 []))
(.leaf (support 341530821566897823557979058396587 1027 [-42607,-12542])))
(.split 2 1 ![0,1,3,2] 3 1 1
(.leaf (support 532345880355970100953828280747 80 [-23648]))
(.leaf (support 41196201799588831902404898440127 19 [0]))))
(.split 2 3 ![2,0,7,14] 1 11 1
(.leaf (support 483135276285534544328151260651 14862 [54122,-10318]))
(.split 2 1 ![2,3,7,9] 3 9 3
(.leaf (support 522439941007132348068287733227 13334 [-39677,-38089]))
(.leaf (support 482825857377301155524181155243 53 [-3610])))))
(.split 1 3 ![0,2,0,1] 3 1 2
(.split 0 2 ![2,0,7,3] 1 7 1
(.split 1 2 ![0,2,3,1] 1 3 1
(.split 2 3 ![0,1,3,2] 3 1 1
(.split 0 3 ![2,3,7,9] 3 9 3
(.split 1 3 ![0,1,1,1] 3 3 9
(.leaf (support 5603258380185784371527441957291 18188 [3776,41765]))
(.leaf (support 552150805363775926781682893231 0 [])))
(.leaf (support 552150500761914400839438942655 0 [])))
(.leaf (support 631380174433487033682296816575 0 [])))
(.split 0 3 ![2,3,7,9] 3 9 3
(.split 3 1 ![0,1,0,1] 1 1 3
(.leaf (support 532344076406767487995408794027 75 [13966]))
(.split 2 3 ![0,1,1,1] 3 3 9
(.leaf (support 532346494258406710656688439723 8967 [-45742,-13246]))
(.leaf (support 532343471943853172683147559339 0 []))))
(.leaf (support 532343462499120206926678311339 53 [30300]))))
(.split 1 0 ![1,1,0,2] 3 3 6
(.split 2 3 ![2,3,7,9] 3 9 3
(.split 1 3 ![3,4,0,8] 3 1 1
(.leaf (support 522439941007132348068289830379 14099 [65037,-37548]))
(.leaf (support 482825781818842963255138175403 1543 [37261,-41093])))
(.leaf (support 482825781818842963255138175403 1543 [37261,-41093])))
(.split 2 3 ![2,3,7,9] 3 9 3
(.split 0 3 ![1,3,0,6] 1 2 1
(.split 3 1 ![0,1,0,1] 1 1 3
(.split 0 1 ![1,13,0,11] 1 5 1
(.leaf (support 532344076406762984395781423531 5685 [-38413,35785]))
(.leaf (support 522440556092484439181966164395 1287 [-59766,63646])))
(.leaf (support 522440556092484439181966164459 3872524 [51062,-28672,20575])))
(.split 2 1 ![2,37,7,26] 1 17 1
(.split 3 1 ![1,13,0,11] 1 5 1
(.leaf (support 165913143576924979886285636075 12 [49370]))
(.split 3 2 ![62,217,7,386] 60 1 1
(.split 0 3 ![362,517,7,986] 300 1 1
(.leaf (support 522440556092479935582338793963 10508 [39809,-12276]))
(.leaf (support 165913143576924981007272100331 0 [])))
(.split 3 1 ![3,11,0,19] 14 1 5
(.split 0 2 ![362,517,7,986] 300 1 1
(.leaf (support 522440556092479935582338793963 10508 [39325,-12338]))
(.split 0 3 ![18,26,0,49] 15 1 1
(.leaf (support 522440556092488661323796693483 10508 [37467,-10883]))
(.leaf (support 165913143576924979886285636075 12 [49370]))))
(.leaf (support 522440554911888033385655814635 0 [])))))
(.split 0 3 ![3,4,0,8] 5 1 2
(.split 0 2 ![31,43,35,101] 7 5 1
(.split 3 1 ![62,217,7,386] 60 1 1
(.leaf (support 522440556092479935582338793899 2688263 [-50278,52651,-48673]))
(.leaf (support 522439951629574631863017785835 0 [])))
(.split 3 1 ![62,217,7,386] 60 1 1
(.leaf (support 522440556092479935582338793963 10508 [37689,-8089]))
(.leaf (support 522439950448983011145672542699 0 []))))
(.leaf (support 165913207328872781200984359339 22284 [11575,40573])))))
(.leaf (support 165913207328872781200984359339 22284 [28949,48836])))))
(.split 1 0 ![4,3,0,6] 3 2 1
(.split 0 2 ![2,0,7,3] 1 7 1
(.split 1 2 ![4,3,20,6] 1 20 1
(.leaf (support 532343460137936895140289823119 5682 [-33304,-51974]))
(.leaf (support 7437312214119558865337958827 1600 [932,36650])))
(.split 3 0 ![1,1,0,2] 3 3 6
(.leaf (support 7456655617529203290737985963 18183 [42221,22436]))
(.leaf (support 7437312214119558865270849963 407815 [50788,-33079,5306]))))
(.split 0 2 ![4,3,20,6] 1 20 1
(.leaf (support 314466317816348714451251741071 4689 [-61086,30503]))
(.split 1 0 ![2,6,0,3] 9 1 2
(.leaf (support 7437312214119558865337958827 1600 [932,36650]))
(.leaf (support 7427869261264907482868203915 10243 [-21254,23947])))))))
(.split 0 2 ![2,0,3,0] 2 3 1
(.split 1 3 ![4,3,0,6] 3 2 1
(.split 1 2 ![4,3,20,6] 1 20 1
(.split 3 2 ![2,0,7,3] 1 7 1
(.leaf (support 195623769447758658622679335871 0 []))
(.leaf (support 165912980646076165546630110635 3 [-48084])))
(.leaf (support 7456806733256928897781186987 2307 [48243,-57613])))
(.split 3 2 ![4,3,20,6] 1 20 1
(.leaf (support 37138732435569531474019860623 1029 [-60187,-10154]))
(.split 1 3 ![2,6,0,3] 9 1 2
(.leaf (support 7437312214119559964748661163 13075 [57804,45362]))
(.leaf (support 7427869261264907482868203915 10243 [-21254,23947])))))
(.split 0 1 ![2,1,0,0] 2 1 1
(.split 1 3 ![2,6,0,3] 6 1 1
(.split 0 3 ![10,3,0,6] 3 2 1
(.split 1 3 ![4,3,0,6] 3 9 6
(.leaf (support 258254575640676850091 11 [0]))
(.split 0 1 ![10,6,0,7] 8 5 9
(.leaf (support 258254566887633961419 8710 [-48646,-9873]))
(.leaf (support 258254575683626582443 1287 [1613,-1671]))))
(.split 0 1 ![22,26,0,9] 8 3 1
(.split 3 1 ![10,6,0,7] 8 5 9
(.leaf (support 258254558091473568137 6402 [58512,48668]))
(.leaf (support 36893629163975721355 0 [])))
(.leaf (support 566378889 1282 [-12717,28197]))))
(.leaf (support 36893488469537701897 4354 [-55095,36474])))
(.split 1 3 ![10,3,0,6] 3 2 1
(.split 0 3 ![3,0,0,1] 7 1 3
(.leaf (support 36893629161819757995 0 []))
(.split 0 1 ![7,1,0,2] 11 1 3
(.leaf (support 140738449000879 0 []))
(.leaf (support 7615 1034 [21394,-36851]))))
(.split 0 3 ![7,1,0,2] 11 1 3
(.leaf (support 557990283 4614 [64809,14617]))
(.leaf (support 397 131842 [-28497,-10678,-47685])))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,2025,345,345,0,0,1,1465,0,0,0,0,0,0,1,0,891,1051,1,1801,1,1433,0,0,0,0,1,25,859,1067,1,1081,0,0,1,489,0,0,1,1,427,459,283,363,1,1449,0,0,1,1113,1,1497,1,1305,1,569,1,1433,1,537,379,475,0,0,553,281,1,1,1,1,1,1,1,1,1,1,523,411,1275,955,1,0,0,0,1,1,1,1,395,395,1483,1483,201,0,0,0,1,1001,1851,1851,1,329,2043,2043,1353,969,0,0,0,0,1,1,507,267,1,1,1,1,1,985,585,297,1,1,1,313,443,0,0,0,203,25,1,1,1,1,1,1,1,1,1,1,1,1,121,43,107,105,0,0,1,1,1,1,1,1,91,91,219,153,0,0,11,249,59,59,139,233,171,171,1,0,1,25,1,619,1099,1099,1931,1227,1,779,1259,1259,0,1339,0,1371,1,0,1785,0,1,1515,1,1643,1995,1995,0,0,1,0,1,0,1,0,0,0,1,0,0,0,0,0,1947,1707,1,1,1,1,1,1,1,1,1,1,1,1,1865,1689,107,105,0,0,1,1,1,1,1,1,1033,1033,1387,827,0,0,1721,2009,1673,1673,841,1417,809,809,1,0,1,1707,1,1,1,1,761,1657,1,1,1017,1017,0,793,0,665,1,0,1131,0,1,1321,1,1241,649,649,0,0,1,0,1,0,1,0,0,0,1,0,0,0,0,1113,203,2089,715,1,731,731,747,1595,875,1,907,907,923,1739,939,2107,1259,1257,0,1577,1547,1,1563,1,1611,1611,1819,1819,1979,2185,0,2057,2075,2281,2123,2123,2171,2265,2203,2203,1,1113,1,2089,1,1,1755,1755,2235,2139,1,1,1835,1835,0,2219,0,2315,1,0,1145,633,1,1321,1,89,2331,2331,0,0,1,681,1,601,1,0,0,0,1,0,0,0,0,0,1947,1177,1,1,1,1,1,1,1,1,1,1,1,1,1289,1195,1259,1257,0,0,1,1,1,1,1,1,1243,1243,2251,1897,0,0,1163,2361,1211,1211,1883,2345,1915,1915,1,0,1,1177,1,1,1,1,187,75,1,1,107,107,0,1339,0,1963,1,0,1771,0,1,2297,1,2153,1403,1403,0,0,1,0,1627,0,1,1529,0,0,1,697,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 7) 0) PascalGrowth205Case_7_0.target PascalGrowth205Case_7_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 7) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_7_0.nonnegative x hx

end PascalGrowth205Case_7_0

namespace PascalGrowth205Case_7_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [7,12,203,14,25,26,384,221,385,42,386,222,44,224,387,468,577,389,500,226,441,469,470,50,58,231,390,578,579,580,581,582,506,507,583,584,585,586,512,513,587,516,588,233,589,235,236,67,68,70,237,71,472,238,590,240,444,244,82,322,245,246,591,89,251,91,94,253,96,403,405,99,101,327,256,257,592,107,258,593,262,264,411,265,594,595,596,597,598,526,527,599,530,531,533,600,601,602,603,537,538,539,267,604,270,417,134,605,480,141,143,144,278,606,149,607,283,428,608,609,610,611,548,550,551,612,554,613,557,614,290,292,615,616,617,618,619,620]).map vector).toArray
def target : Form := ⟨![23707900110000000000,879872028000000000,4916159949000000000,-4097215722000000000], terms basis (weight [228,113,146,114,113,228,36,35,34,33,25,41,39,30,32,31,38,37,40,37,25,29,31,26,28,27,27,115,124,128,129,121,118,117,124,133,134,139,135,116,125,126,127,59,135,67,136,137,138,55,76,75,45,145,132,67,59,45,133,140,128,128,119,120,121,122,134,283,261,55,121,51,272,262,53,138,126,260,127,84,86,85,223,83,162,148,162,154,142,134,155,235,154,139,152,138,160,161,137,159,158,142,91,132,145,226,138,149,118,150,134,160,234,126,155,161,105,227,157,161,160,138,152,139,163,127,126,125,116,139,118,127,161,165,121,129,149,119])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 138 348447562626932903893208184239847951839838 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 3 ![0,1,0,2] 1 2 1
(.split 0 3 ![1,0,0,5] 1 5 1
(.leaf (support 412754431610385751930235156477 0 []))
(.leaf (support 510195855559629785087866869 10284 [-43038,-48524])))
(.leaf (support 510195855559075633395921909 723009 [-32567,-26419,46961])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,1865,185,185,0,0,1,1305,0,0,0,0,0,0,1,0,731,891,1,1641,1,1273,0,0,0,0,1,9,699,907,1,921,0,0,1,329,0,0,1,1,267,299,123,203,1,1289,0,0,1,953,1,1337,1,1145,1,409,1,1273,1,377,219,315,0,0,393,121,1,1,1,1,1,1,1,1,1,1,363,251,1115,795,1,0,0,0,1,1,1,1,235,235,1323,1323,89,0,0,0,1,841,1691,1691,1,169,1883,1883,1193,809,0,0,0,0,1,1,347,107,1,1,1,1,1,825,425,137,1,1,1,153,283,0,1,0,1,9,1,459,939,939,1771,1067,1,619,1099,1099,0,1179,0,1211,1,0,1625,0,1,1355,1,1483,1835,1835,0,0,1,0,1,0,1,0,0,0,1,0,0,0,0,0,1787,1547,1,1,1,1,1,1,1,1,1,1,1,1,1705,1529,59,57,0,0,1,1,1,1,1,1,873,873,1227,667,0,0,1561,1849,1513,1513,681,1257,649,649,1,0,1,1547,1,1,1,1,601,1497,1,1,857,857,0,633,0,505,1,0,971,0,1,1161,1,1081,489,489,0,0,1,0,1,0,1,0,0,0,1,0,0,0,0,953,91,1929,555,1,571,571,587,1435,715,1,747,747,763,1579,779,1947,1099,1097,0,1417,1387,1,1403,1,1451,1451,1659,1659,1819,2025,0,1897,1915,2121,1963,1963,2011,2105,2043,2043,1,953,1,1929,1,1,1595,1595,2075,1979,1,1,1675,1675,0,2059,0,2155,1,0,985,473,1,1161,1,41,2171,2171,0,0,1,521,1,441,1,0,0,0,1,0,0,0,0,0,1787,1017,1,1,1,1,1,1,1,1,1,1,1,1,1129,1035,1099,1097,0,0,1,1,1,1,1,1,1083,1083,2091,1737,0,0,1003,2201,1051,1051,1723,2185,1755,1755,1,0,1,1017,1,1,1,1,75,27,1,1,59,59,0,1179,0,1803,1,0,1611,0,1,2137,1,1993,1243,1243,0,0,1,0,1467,0,1,1369,0,0,1,537,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 7) 1) PascalGrowth205Case_7_1.target PascalGrowth205Case_7_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 7) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_7_1.nonnegative x hx

end PascalGrowth205Case_7_1

namespace PascalGrowth205Case_7_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [7,12,203,14,25,26,384,221,385,42,386,222,44,224,387,468,577,389,500,226,441,469,470,50,58,231,390,578,580,581,582,506,507,586,513,233,235,70,237,71,472,238,240,444,244,322,245,246,591,89,251,91,253,96,403,405,99,101,327,256,107,593,262,264,411,265,595,599,531,601,537,538,267,270,417,605,480,141,144,278,283,428,610,550,551,557,614,290,616,617,618,619,620]).map vector).toArray
def target : Form := ⟨![31580038128000000000,9442804149000000000,15044568864000000000,2666907741000000000], terms basis (weight [236,168,189,169,168,236,36,35,34,33,25,41,39,30,32,31,38,37,40,37,25,29,31,26,28,27,27,170,179,180,176,173,172,183,171,59,67,55,76,75,45,188,67,59,45,184,179,179,174,175,176,177,284,240,55,176,51,278,238,53,239,84,86,85,223,83,191,195,183,198,197,196,91,188,226,192,173,193,198,241,105,227,198,183,199,171,183,173,201,176,180,192,174])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 93 9894731365356320808698655326 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 10035645175300093 45 [38095]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,1289,185,185,0,0,1,1017,0,0,0,0,0,0,1,0,587,683,1,1161,1,985,0,0,0,0,1,9,571,699,1,713,0,0,1,329,0,0,1,1,267,299,123,203,1,1001,0,0,1,729,1,1049,1,905,1,409,1,985,1,377,219,315,0,0,393,121,1,1,1,1,1,1,1,1,1,1,363,251,875,603,1,0,0,0,1,1,1,1,235,235,1035,1035,89,0,0,0,1,649,1195,1195,1,169,1307,1307,953,617,0,0,0,0,1,1,347,107,1,1,1,1,1,633,425,137,1,1,1,153,283,0,1,0,1,1115,1,1,1,1,537,1097,1,1,665,665,0,553,0,489,1,0,747,0,1,921,1,841,473,473,0,0,1,0,1,0,1,0,0,0,1,0,0,0,1,729,1,1321,1,1,1131,1131,1387,1339,1,1,1179,1179,0,1371,0,1435,1,0,761,457,1,921,1,41,1451,1451,0,0,1,505,1,441,1,0,0,0,1,0,0,0,0,0,1259,793,1,1,1,1,1,1,1,1,1,1,1,1,889,811,859,857,0,0,1,1,1,1,1,1,843,843,1403,1225,0,0,779,1481,827,827,1211,1465,1243,1243,1,0,1,793,1,1,1,1,75,27,1,1,59,59,0,939,0,1275,1,0,1147,0,1,1417,1,1353,971,971,0,0,1,0,1083,0,1,1065,0,0,1,521,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 7) 2) PascalGrowth205Case_7_2.target PascalGrowth205Case_7_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 7) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_7_2.nonnegative x hx

end PascalGrowth205Case_7_2

namespace PascalGrowth205Case_7_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [7,12,14,25,26,384,221,385,42,386,222,44,224,387,468,577,389,500,226,441,469,470,50,58,231,390,507,233,235,70,237,71,472,240,444,244,322,89,403,99,327,256,107,593,262,264,411,265,595,599,538,267,417,278,283,428,551,616]).map vector).toArray
def target : Form := ⟨![37222948128000000000,15125193849000000000,20255444064000000000,5069477241000000000], terms basis (weight [236,203,204,203,236,36,35,34,33,25,41,39,30,32,31,38,37,40,37,25,29,31,26,28,27,27,205,59,67,55,76,75,45,67,59,45,207,206,55,51,242,53,243,84,86,85,223,83,210,211,212,91,226,244,105,227,213,215])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 58 227299290157029678 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 1540095 16 [23636]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,873,169,169,0,0,1,729,0,0,0,0,0,0,1,0,459,539,1,825,1,697,0,0,0,0,1,9,443,555,1,569,0,0,1,313,0,0,1,1,251,283,107,187,1,713,0,0,1,585,1,761,1,633,1,393,1,697,1,361,203,299,0,0,377,105,1,1,1,1,1,1,1,1,1,1,347,235,619,475,1,0,0,0,1,1,1,1,219,219,747,747,73,0,0,0,1,521,843,843,1,153,891,891,665,489,0,0,0,0,1,1,331,91,1,1,1,1,1,505,409,121,1,1,1,137,267,0,1,0,1,601,1,1,1,1,59,27,1,1,43,43,0,651,0,859,1,0,811,0,1,921,1,905,683,683,0,0,1,0,795,0,1,777,0,0,1,425,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 7) 3) PascalGrowth205Case_7_3.target PascalGrowth205Case_7_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 7) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_7_3.nonnegative x hx

end PascalGrowth205Case_7_3

namespace PascalGrowth205Case_8_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [2,488,7,201,11,12,202,300,14,370,301,15,373,621,465,22,466,303,304,25,622,307,491,494,496,41,221,385,42,43,44,45,46,310,387,577,499,389,48,311,312,469,52,58,61,390,623,624,625,626,504,506,627,584,511,586,628,512,513,629,514,516,630,631,67,394,70,71,72,472,73,74,238,240,316,317,321,245,399,84,246,518,89,251,90,93,94,252,325,96,326,97,406,632,100,256,633,109,114,634,635,636,409,121,411,412,637,524,638,526,529,639,640,641,642,643,531,532,601,535,603,537,538,539,335,128,415,270,417,644,480,421,481,341,342,143,645,646,151,154,543,155,156,647,160,428,648,649,546,610,549,550,650,651,552,652,554,556,653,557,614,654,351,177,560,180,181,655,656,657,564,658,659,660,568,570,661,662,663]).map vector).toArray
def target : Form := ⟨![-10833207586185000000,-6345556168080000000,-10912237173000000000,5527137976740000000], terms basis (weight [245,46,42,9,20,15,8,5,254,236,12,14,6,24,92,217,22,248,5,4,3,248,92,46,81,36,39,41,35,34,33,25,32,31,37,40,38,30,37,29,31,25,28,33,27,34,52,42,48,58,60,54,52,66,79,64,56,71,65,44,57,43,63,66,55,59,67,76,67,59,80,75,68,69,45,70,58,64,45,77,78,46,42,48,55,46,60,79,71,73,58,81,82,50,53,75,44,74,43,82,50,88,89,223,85,87,106,95,106,97,97,70,74,103,71,65,98,104,225,90,74,69,102,102,70,226,69,68,91,66,92,103,92,56,71,102,94,44,101,246,90,97,66,94,227,105,100,100,104,100,104,98,65,74,97,106,57,57,44,65,64,52,56,57,104,107,108,106,52,58,92,82,109,42,46,81,110,50,94])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 179 766247770366039088496525333500832263730981058279079423 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 0 2 ![1,0,1,0] 2 2 2
(.split 1 2 ![0,1,2,0] 1 2 1
(.split 2 3 ![0,0,2,1] 2 1 1
(.split 1 3 ![0,2,4,3] 2 3 1
(.split 0 3 ![1,0,1,7] 1 7 1
(.leaf (support 45929765440004720194641649527413055983 110 [15286]))
(.split 0 2 ![2,0,4,1] 4 2 2
(.leaf (support 672402538196957011998693623097565694 11319 [3566,53646]))
(.split 0 1 ![9,4,17,6] 9 2 1
(.leaf (support 7788530398560023604346743098548734 1321 [15219,38680]))
(.split 0 3 ![2,0,2,1] 13 1 7
(.leaf (support 2596232920450708811628373964595710 80 [-49151]))
(.leaf (support 264453613334537104384510 0 []))))))
(.split 0 2 ![2,0,4,1] 4 2 2
(.leaf (support 8437577411815334110879924099277054 10505 [-42111,-12967]))
(.split 0 3 ![3,2,7,3] 6 2 2
(.leaf (support 7788451172815356962024241921843454 9 [-23625]))
(.split 0 1 ![3,1,5,0] 3 1 1
(.leaf (support 5266043095876536160921641214 8457 [539,63434]))
(.leaf (support 264453613334537238012158 17929 [-27397,-15544]))))))
(.split 0 2 ![1,0,2,0] 2 2 2
(.split 0 2 ![1,0,5,0] 1 3 1
(.leaf (support 2033433511934663177051822357412372734 8457 [-52921,30517]))
(.split 0 3 ![3,0,10,2] 3 2 1
(.leaf (support 683436328715607993633893311781593342 27145 [-43233,8191]))
(.split 0 2 ![1,0,3,0] 2 1 3
(.leaf (support 18822081378232141177864389467889918 9 [-37635]))
(.leaf (support 2596153695310804838706588439077118 25865 [-20388,3903])))))
(.split 0 3 ![2,0,4,1] 4 2 2
(.split 2 3 ![3,0,10,2] 3 2 1
(.leaf (support 8437578649755373396260198998401278 26889 [-44167,15908]))
(.leaf (support 5266043391024441340274467070 9 [-1387])))
(.split 0 1 ![3,1,5,0] 3 1 1
(.leaf (support 5266043095876536160921706750 9 [1297]))
(.leaf (support 868916523141851825365246 17929 [-39376,64370]))))))
(.split 0 3 ![2,0,2,1] 2 1 1
(.split 1 3 ![0,2,0,1] 2 1 1
(.split 2 3 ![0,2,4,3] 2 3 1
(.leaf (support 625430218658616815090966767 19721 [-45520,-51709]))
(.split 1 0 ![4,2,4,3] 2 4 2
(.split 0 2 ![6,4,14,3] 3 4 1
(.leaf (support 930835103838762510753767678 21513 [15656,-63721]))
(.leaf (support 5263625243642833949742375422 13372 [61162,176])))
(.leaf (support 2596148741132498010337621468815598 5506053 [-13293,32014,40590]))))
(.split 3 0 ![4,2,4,3] 2 4 2
(.split 0 2 ![2,1,4,1] 3 3 3
(.leaf (support 1775611464357039904432382 80 [-64566]))
(.split 1 0 ![2,1,2,1] 2 2 2
(.leaf (support 1775610311394853334327806 0 []))
(.leaf (support 2380072933584219645411438 0 []))))
(.leaf (support 311865084195509423216566510 5893 [-9968,59912]))))
(.split 3 2 ![2,1,4,1] 3 3 3
(.split 0 2 ![3,2,7,0] 3 2 1
(.leaf (support 5263625244219294702045798654 0 []))
(.split 1 0 ![2,1,2,0] 1 2 1
(.leaf (support 264453613334536164270334 79 [35926]))
(.leaf (support 4797924428152932420026494 0 []))))
(.split 1 0 ![2,1,2,0] 1 2 1
(.leaf (support 264453036873783860846846 17929 [-20492,35926]))
(.split 1 3 ![2,1,2,1] 2 2 2
(.leaf (support 566684491778025135841534 9 [0]))
(.leaf (support 2380072716866079764250750 0 [])))))))
(.split 0 1 ![2,1,0,0] 2 1 1
(.split 0 3 ![2,1,0,12] 1 12 1
(.split 2 3 ![2,0,2,1] 2 1 1
(.split 2 3 ![1,0,1,7] 1 13 2
(.leaf (support 736008479287624417683885914901755567 18227 [-38588,5402]))
(.split 1 0 ![1,12,0,6] 23 1 2
(.leaf (support 1624494295752230718972143 10505 [-6816,-19620]))
(.split 1 3 ![1,13,1,7] 13 1 1
(.leaf (support 1624494295752230718972143 10505 [-5558,-12688]))
(.split 1 2 ![2,1,2,1] 2 2 2
(.leaf (support 1624494295752230718972143 9 [8632]))
(.leaf (support 1624494295712648568807662 46 [-52059]))))))
(.split 2 0 ![25,1,23,12] 23 1 1
(.split 1 0 ![1,12,0,6] 23 1 2
(.leaf (support 1624494295752230718972143 10505 [-6765,-16217]))
(.split 1 3 ![2,1,2,1] 2 2 2
(.leaf (support 1624494295752230718972143 9 [8632]))
(.leaf (support 415568476098019360547054 9 [54877]))))
(.split 1 2 ![2,1,2,0] 1 2 1
(.leaf (support 264452748643407709102206 9 [-22426]))
(.split 1 3 ![2,1,2,1] 2 2 2
(.leaf (support 113337021192163043614974 12809 [20709,63093]))
(.leaf (support 415568476098019360547054 9 [54877]))))))
(.split 2 3 ![25,1,23,12] 23 1 1
(.split 1 3 ![1,12,0,6] 23 1 2
(.split 0 3 ![6,3,0,4] 32 4 12
(.leaf (support 1624494151355567666405615 2621705 [-5403,61232,-6302]))
(.split 1 2 ![9,4,8,6] 21 24 69
(.leaf (support 141229354426606 9 [40752]))
(.leaf (support 183616420184103 18436 [-43919,44533]))))
(.split 3 2 ![9,4,8,6] 21 24 69
(.split 1 2 ![50,23,46,24] 21 2 1
(.leaf (support 141229354426606 9 [40752]))
(.leaf (support 144034001584142 2622721 [-59832,-62055,61353])))
(.leaf (support 183616420184103 18436 [-43919,44533]))))
(.split 1 2 ![2,1,2,0] 1 2 1
(.split 0 2 ![4,1,2,0] 1 2 1
(.leaf (support 422726208643326 9 [-5928]))
(.leaf (support 141229287317742 4617 [33957,13290])))
(.split 1 3 ![50,23,46,24] 21 2 1
(.leaf (support 141229354426606 9 [40752]))
(.leaf (support 141834978328590 467974 [-51167,-49370,-7481]))))))
(.split 0 2 ![2,0,1,0] 1 1 1
(.split 2 3 ![2,0,2,1] 2 1 1
(.split 1 3 ![6,3,0,4] 3 4 1
(.split 0 3 ![6,0,3,4] 3 4 1
(.leaf (support 113338462064746377617903 18186 [-42212,51157]))
(.leaf (support 70892167678 38 [1721])))
(.split 1 2 ![4,1,2,1] 2 2 2
(.leaf (support 70892167678 38 [1721]))
(.split 3 0 ![18,3,6,4] 1 6 1
(.leaf (support 70892134526 0 []))
(.leaf (support 79482101999 0 [])))))
(.split 1 3 ![4,1,2,1] 2 2 2
(.leaf (support 422704533070334 0 []))
(.leaf (support 422695942545662 0 []))))
(.split 1 3 ![6,3,0,4] 3 4 1
(.split 2 3 ![6,0,3,4] 3 4 1
(.leaf (support 8108015 19 [-4015]))
(.split 1 2 ![18,3,6,4] 1 6 1
(.split 0 2 ![3,0,1,0] 1 1 1
(.leaf (support 8446462 32 [-61162]))
(.leaf (support 57854 0 [])))
(.leaf (support 41455 0 []))))
(.split 3 2 ![18,3,6,4] 1 6 1
(.split 0 2 ![3,0,1,0] 1 1 1
(.leaf (support 8446206 5897 [15652,-61162]))
(.leaf (support 126 0 [])))
(.leaf (support 8367 0 [])))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,457,681,1,1,1,1,1,1,1,1,1,1,539,651,1035,1355,0,1,0,0,1,1,1,1,523,523,1659,1659,0,249,0,0,1193,1,2011,2011,505,1,2315,2315,1081,1513,0,0,0,0,1,1,411,635,1,1,1,1,1145,1,473,713,1,1,489,1,0,619,1,1,1,1,1,2329,441,441,0,0,1,1673,0,0,0,0,0,0,1,0,1067,1099,1,2057,1,1625,0,0,0,0,1,153,1051,1115,1,1257,0,0,1,665,0,0,1,1,571,587,427,459,1,1641,0,0,1,1273,1,1689,1,1529,1,729,1,1625,1,697,555,603,1,0,1,251,1,329,313,313,121,297,1,201,137,137,0,105,0,57,1,0,171,0,1,217,1,185,89,89,0,0,1,0,11,0,1,75,0,0,1,267,0,0,1,0,1,251,1,843,891,891,1851,939,1,1019,1163,1163,0,1179,0,1211,1,0,1801,0,1,1739,1,1771,1867,1867,0,0,1,0,2345,0,1,2411,0,0,1,2523,0,0,1275,0,1819,2107,1,2585,2569,2569,2441,2553,1,2073,2041,2041,1945,2025,1785,1993,1,0,2459,0,1,2489,1,2473,2425,2425,1001,1001,907,0,2363,0,1,1881,1721,1721,1,969,825,825,1,0,1,2107,1,2185,2169,2169,1417,2153,1,1481,1433,1433,0,1401,0,1337,1,0,1451,0,1,1497,1,1465,1385,1385,0,0,1,0,11,0,1,1371,0,0,1,2123,0,0,1,1,1,1,747,2697,1243,1243,0,0,859,2281,0,0,0,0,0,0,1435,1433,1563,1929,1707,2681,1755,2265,0,0,0,0,2139,2601,2235,2393,2379,2633,0,0,2507,2617,0,0,1,1,1,1,1,2297,1963,1963,0,0,1,1593,0,0,0,0,0,0,139,137,793,1225,1,1609,1,393,0,0,0,0,953,1545,761,1321,27,377,0,0,235,361,0,0,1275,1,1819,1,1,2857,1977,1977,1833,921,1,2745,1129,1129,873,0,777,0,1435,1433,2715,0,1,2841,1,2809,809,809,0,0,2539,2201,2779,41,1307,2793,0,0,2091,2729,0,0,1,1,1,1,1,2825,1289,1289,0,0,1,2665,0,0,0,0,0,0,139,137,2219,0,1,2761,1,2649,0,0,0,0,283,345,2235,1899,1913,2249,0,0,985,1577,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 8) 0) PascalGrowth205Case_8_0.target PascalGrowth205Case_8_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 8) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_8_0.nonnegative x hx

end PascalGrowth205Case_8_0

namespace PascalGrowth205Case_8_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [2,488,7,14,370,465,22,303,307,491,494,496,41,221,385,42,43,44,45,46,310,387,577,499,389,48,311,312,469,52,58,61,390,623,624,625,626,504,506,627,584,511,586,628,512,513,629,514,516,630,631,67,394,70,71,72,472,73,74,238,240,316,317,321,245,399,84,246,518,89,251,90,93,94,252,325,96,326,97,406,632,100,256,633,109,114,634,635,636,409,121,411,412,637,524,638,526,529,639,640,641,642,643,531,532,601,535,603,537,538,539,335,128,415,270,417,644,480,421,481,341,342,143,645,646,151,154,543,155,156,647,160,428,648,649,546,610,549,550,650,651,552,652,554,556,653,557,614,654,351,177,560,180,181,655,656,657,564,658,659,660,568,570,661,662,663]).map vector).toArray
def target : Form := ⟨![7274101998000000000,-7956663637500000000,-12702601182000000000,3455547828000000000], terms basis (weight [115,119,115,259,236,149,228,250,250,149,119,146,36,39,41,35,34,33,25,32,31,37,40,38,30,37,29,31,25,28,33,27,34,124,115,121,128,129,125,124,135,116,133,126,139,134,118,127,117,132,135,55,59,67,76,67,59,145,75,136,137,45,138,128,133,45,143,144,119,115,121,55,119,129,116,139,141,128,146,147,123,53,75,118,142,117,147,123,88,89,223,85,87,162,152,162,154,154,138,142,160,139,134,155,161,235,148,142,137,159,159,138,226,137,136,91,135,149,160,149,126,139,159,151,118,158,247,148,154,135,151,227,105,157,157,161,157,161,155,134,142,154,162,127,127,118,134,133,124,126,127,161,163,164,162,124,128,149,147,165,115,119,146,166,123,151])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 166 93536104781010630919986002624613313443723273715631 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,2,1] 2 1 1
(.leaf (support 414363340390377177100882821381183 2622502 [63781,-21885,40435]))
(.leaf (support 253293124308166562746740678524030 4915493 [27874,-26172,32795])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,249,473,1,1,1,1,1,1,1,1,1,1,331,443,827,1147,0,1,0,0,1,1,1,1,315,315,1451,1451,0,105,0,0,985,1,1803,1803,297,1,2107,2107,873,1305,0,0,0,0,1,1,203,427,1,1,1,1,937,1,265,505,1,1,281,1,0,411,1,1,1,1,1,2121,233,233,0,0,1,1465,0,0,0,0,0,0,1,0,859,891,1,1849,1,1417,0,0,0,0,1,73,843,907,1,1049,0,0,1,457,0,0,1,1,363,379,219,251,1,1433,0,0,1,1065,1,1481,1,1321,1,521,1,1417,1,489,347,395,1,0,1,107,1,635,683,683,1643,731,1,811,955,955,0,971,0,1003,1,0,1593,0,1,1531,1,1563,1659,1659,0,0,1,0,2137,0,1,2203,0,0,1,2315,0,0,1067,0,1611,1899,1,2377,2361,2361,2233,2345,1,1865,1833,1833,1737,1817,1577,1785,1,0,2251,0,1,2281,1,2265,2217,2217,793,793,699,0,2155,0,1,1673,1513,1513,1,761,617,617,1,0,1,1899,1,1977,1961,1961,1209,1945,1,1273,1225,1225,0,1193,0,1129,1,0,1243,0,1,1289,1,1257,1177,1177,0,0,1,0,11,0,1,1163,0,0,1,1915,0,0,1,1,1,1,539,2489,1035,1035,0,0,651,2073,0,0,0,0,0,0,1227,1225,1355,1721,1499,2473,1547,2057,0,0,0,0,1931,2393,2027,2185,2171,2425,0,0,2299,2409,0,0,1,1,1,1,1,2089,1755,1755,0,0,1,1385,0,0,0,0,0,0,59,57,585,1017,1,1401,1,185,0,0,0,0,745,1337,553,1113,27,169,0,0,91,153,0,0,1067,1,1611,1,1,2649,1769,1769,1625,713,1,2537,921,921,665,0,569,0,1227,1225,2507,0,1,2633,1,2601,601,601,0,0,2331,1993,2571,41,1099,2585,0,0,1883,2521,0,0,1,1,1,1,1,2617,1081,1081,0,0,1,2457,0,0,0,0,0,0,59,57,2011,0,1,2553,1,2441,0,0,0,0,123,137,2027,1691,1705,2041,0,0,777,1369,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 8) 1) PascalGrowth205Case_8_1.target PascalGrowth205Case_8_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 8) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_8_1.nonnegative x hx

end PascalGrowth205Case_8_1

namespace PascalGrowth205Case_8_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [2,488,7,14,370,465,22,303,307,491,494,496,41,221,385,42,43,44,45,46,310,387,577,499,389,48,311,312,469,52,58,61,390,624,625,626,504,511,512,629,516,67,394,70,71,72,472,73,74,316,321,399,84,246,518,89,251,90,93,94,252,325,96,326,97,406,632,100,256,633,114,634,635,636,409,121,411,412,641,642,601,535,538,539,128,417,480,421,481,342,143,645,646,151,154,543,647,160,428,653,180,181,657,564,658,659,660,568,570,661,662,663]).map vector).toArray
def target : Form := ⟨![16528374864000000000,-6784881099000000000,-8770636122000000000,5106800829000000000], terms basis (weight [170,174,170,263,236,192,236,252,252,192,174,189,36,39,41,35,34,33,25,32,31,37,40,38,30,37,29,31,25,28,33,27,34,170,176,179,180,171,183,173,172,55,59,67,76,67,59,188,75,45,179,45,186,187,174,170,176,55,174,180,171,183,185,179,189,190,178,53,75,173,172,190,178,88,89,223,85,87,198,183,195,191,197,197,226,91,192,198,192,183,197,194,173,196,195,191,194,227,105,173,199,200,179,192,190,201,170,174,189,202,178,194])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 112 5191821276212373779661368525471663 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 4788670144224099454 25 [-44570]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,249,473,1,1,1,1,1,1,1,1,1,1,331,443,667,923,0,1,0,0,1,1,1,1,315,315,1211,1211,0,105,0,0,793,1,1355,1355,297,1,1563,1563,713,1081,0,0,0,0,1,1,203,427,1,1,1,1,777,1,265,505,1,1,281,1,0,411,1,1,1,1,1,1577,233,233,0,0,1,1225,0,0,0,0,0,0,1,0,699,731,1,1369,1,1177,0,0,0,0,1,73,683,747,1,825,0,0,1,457,0,0,1,1,363,379,219,251,1,1193,0,0,1,841,1,1241,1,1097,1,521,1,1177,1,489,347,395,1,0,1,1403,1,1465,1449,1449,985,1433,1,1049,1001,1001,0,969,0,905,1,0,1019,0,1,1065,1,1033,953,953,0,0,1,0,11,0,1,939,0,0,1,1419,0,0,1,1,1,1,1,1545,1323,1323,0,0,1,1145,0,0,0,0,0,0,59,57,569,809,1,1161,1,185,0,0,0,0,633,1113,537,889,27,169,0,0,91,153,0,0,843,1,1259,1,1,1785,1337,1337,1273,617,1,1673,761,761,601,0,553,0,1003,1001,1643,0,1,1769,1,1737,585,585,0,0,1595,1481,1707,41,875,1721,0,0,1387,1657,0,0,1,1,1,1,1,1753,857,857,0,0,1,1625,0,0,0,0,0,0,59,57,1499,0,1,1689,1,1609,0,0,0,0,123,137,1515,1291,1305,1529,0,0,649,1129,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 8) 2) PascalGrowth205Case_8_2.target PascalGrowth205Case_8_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 8) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_8_2.nonnegative x hx

end PascalGrowth205Case_8_2

namespace PascalGrowth205Case_8_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [14,370,22,303,307,41,221,385,42,43,44,45,46,310,387,577,499,389,48,311,312,469,52,58,61,390,516,67,394,70,71,72,472,74,316,399,84,246,90,100,256,114,636,409,121,411,412,601,535,128,417,151,154,543,160,428,180,181,659,661]).map vector).toArray
def target : Form := ⟨![18871176264000000000,-3875244699000000000,-7762671522000000000,6742354329000000000], terms basis (weight [264,236,236,253,253,36,39,41,35,34,33,25,32,31,37,40,38,30,37,29,31,25,28,33,27,34,205,55,59,67,76,67,59,75,45,45,208,209,55,53,75,205,88,89,223,85,87,211,210,226,91,212,211,210,227,105,213,214,215,216])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 60 1097060472856937593 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 87551 0 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,137,361,1,1,1,1,1,1,1,1,1,1,219,331,443,619,0,1,0,0,1,1,1,1,203,203,715,715,0,41,0,0,553,1,795,795,185,1,875,875,489,633,0,0,0,0,1,1,91,315,1,1,1,1,537,1,153,393,1,1,169,1,0,299,1,1,1,1,1,889,121,121,0,0,1,729,0,0,0,0,0,0,1,0,475,507,1,809,1,681,0,0,0,0,1,25,459,523,1,569,0,0,1,345,0,0,1,1,251,267,107,139,1,697,0,0,1,585,1,745,1,649,1,409,1,681,1,377,235,283,1,1,1,1,1,953,601,601,0,0,1,921,0,0,0,0,0,0,11,9,827,0,1,937,1,905,0,0,0,0,59,73,843,763,777,857,0,0,425,665,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 8) 3) PascalGrowth205Case_8_3.target PascalGrowth205Case_8_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 8) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_8_3.nonnegative x hx

end PascalGrowth205Case_8_3

namespace PascalGrowth205Case_9_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,665,1,2169,777,777,9,41,1,1657,25,25,0,715,0,1403,1,0,1435,0,1,2073,1,1641,731,731,0,0,1,0,1419,0,1,1337,0,0,1,617,0,0,1,1385,763,0,747,0,1,1673,0,683,1,1449,1,1625,1,1369,1,649,1,1641,1,633,699,0,0,0,473,745,1,1,1,1,1,1,1,1,1,1,555,603,875,1243,0,1,0,0,1,1,1,1,539,539,1611,1611,0,329,0,0,937,1,1819,1819,521,1,2155,2155,889,1465,0,0,0,0,1,1,459,587,1,1,1,1,905,1,489,793,1,1,505,1,0,571,1,25,1,57,1,75,139,139,347,171,1,91,155,155,0,187,0,203,1,0,313,107,1,235,1,299,363,363,0,0,1,251,1,267,1,0,0,0,1,0,0,0,1,25,1,57,1,1179,1259,1259,1979,1291,1,1195,1275,1275,0,1307,0,1323,1,0,1961,1211,1,1883,1,1947,1995,1995,0,0,1,1899,1,1915,1,0,0,0,1,0,0,0,0,0,1835,0,1,1,1,1,1,1,1,1,1,1,1,1,1801,1,1,0,0,0,1,1,1,1,1,1,1097,1097,987,0,0,0,1,1849,1705,1705,1,1049,825,825,0,0,921,0,1,1,1,1,1,1,1,1,1,1,1,1,971,1,1,0,0,0,1,1,1,1,1,1,0,0,1785,0,0,0,1,843,1067,1067,1,1723,0,0,1,1449,1,2345,859,1,1515,1515,1579,2091,1115,1,1531,1531,0,2107,0,2363,1227,1225,1147,2025,1739,1,1931,1,2123,2123,0,0,1755,2281,1771,2265,2187,2233,0,0,2203,2217,0,0,1,1449,1,2345,1,1,2043,2043,2299,2315,1,1,2059,2059,0,2331,0,2411,123,121,1161,1497,1033,1,283,1,2395,2395,0,0,1017,1561,1001,1545,379,425,0,0,395,409,0,0,0,0,1835,1353,1,1,1,1,1,1,1,1,1,1,1,91,953,1483,1227,1225,0,0,1,1,1,1,1,1,0,0,2251,1865,0,0,811,2425,0,0,1691,2377,0,0,0,0,921,1353,1,1,1,1,1,1,1,1,1,1,1131,1195,0,2011,123,121,0,0,1,1,1,1,1099,1099,0,0,443,217,0,0,1,2137,0,0,1081,1593,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 9) 0) PascalGrowth205Case_5_0.target PascalGrowth205Case_5_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 9) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_5_0.nonnegative x hx

end PascalGrowth205Case_9_0

namespace PascalGrowth205Case_9_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,441,1,1945,553,553,9,41,1,1433,25,25,0,491,0,1179,1,0,1211,0,1,1849,1,1417,507,507,0,0,1,0,1195,0,1,1113,0,0,1,393,0,0,1,1161,539,0,523,0,1,1449,0,459,1,1225,1,1401,1,1145,1,425,1,1417,1,409,475,0,0,0,249,521,1,1,1,1,1,1,1,1,1,1,331,379,651,1019,0,1,0,0,1,1,1,1,315,315,1387,1387,0,137,0,0,713,1,1595,1595,297,1,1931,1931,665,1241,0,0,0,0,1,1,235,363,1,1,1,1,681,1,265,569,1,1,281,1,0,347,1,25,1,57,1,955,1035,1035,1755,1067,1,971,1051,1051,0,1083,0,1099,1,0,1737,987,1,1659,1,1723,1771,1771,0,0,1,1675,1,1691,1,0,0,0,1,0,0,0,0,0,1611,0,1,1,1,1,1,1,1,1,1,1,1,1,1577,1,1,0,0,0,1,1,1,1,1,1,873,873,763,0,0,0,1,1625,1481,1481,1,825,601,601,0,0,697,0,1,1,1,1,1,1,1,1,1,1,1,1,747,1,1,0,0,0,1,1,1,1,1,1,0,0,1561,0,0,0,1,619,843,843,1,1499,0,0,1,1225,1,2121,635,1,1291,1291,1355,1867,891,1,1307,1307,0,1883,0,2139,1003,1001,923,1801,1515,1,1707,1,1899,1899,0,0,1531,2057,1547,2041,1963,2009,0,0,1979,1993,0,0,1,1225,1,2121,1,1,1819,1819,2075,2091,1,1,1835,1835,0,2107,0,2187,91,89,937,1273,809,1,123,1,2171,2171,0,0,793,1337,777,1321,155,201,0,0,171,185,0,0,0,0,1611,1129,1,1,1,1,1,1,1,1,1,1,1,75,729,1259,1003,1001,0,0,1,1,1,1,1,1,0,0,2027,1641,0,0,587,2201,0,0,1467,2153,0,0,0,0,697,1129,1,1,1,1,1,1,1,1,1,1,907,971,0,1787,91,89,0,0,1,1,1,1,875,875,0,0,219,105,0,0,1,1913,0,0,857,1369,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 9) 1) PascalGrowth205Case_5_1.target PascalGrowth205Case_5_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 9) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_5_1.nonnegative x hx

end PascalGrowth205Case_9_1

namespace PascalGrowth205Case_9_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,425,1,1385,537,537,9,41,1,1161,25,25,0,475,0,955,1,0,987,0,1,1337,1,1145,491,491,0,0,1,0,971,0,1,889,0,0,1,377,0,0,1,937,523,0,507,0,1,1177,0,443,1,1001,1,1129,1,921,1,409,1,1145,1,393,459,0,0,0,233,505,1,1,1,1,1,1,1,1,1,1,315,363,603,875,0,1,0,0,1,1,1,1,299,299,1115,1115,0,121,0,0,665,1,1243,1243,281,1,1371,1371,617,1017,0,0,0,0,1,1,219,347,1,1,1,1,633,1,249,553,1,1,265,1,0,331,0,0,649,0,1,1,1,1,1,1,1,1,1,1,1,1,699,1,1,0,0,0,1,1,1,1,1,1,0,0,1225,0,0,0,1,587,763,763,1,1211,0,0,1,1001,1,1465,1,1,1307,1307,1419,1435,1,1,1323,1323,0,1451,0,1515,75,73,825,1049,745,1,107,1,1499,1499,0,0,729,1081,713,1065,139,185,0,0,155,169,0,0,0,0,1259,905,1,1,1,1,1,1,1,1,1,1,1,59,681,1035,859,857,0,0,1,1,1,1,1,1,0,0,1403,1273,0,0,571,1529,0,0,1195,1481,0,0,0,0,649,905,1,1,1,1,1,1,1,1,1,1,811,843,0,1291,75,73,0,0,1,1,1,1,795,795,0,0,203,89,0,0,1,1353,0,0,777,1097,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 9) 2) PascalGrowth205Case_5_2.target PascalGrowth205Case_5_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 9) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_5_2.nonnegative x hx

end PascalGrowth205Case_9_2

namespace PascalGrowth205Case_9_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,1,329,1,953,441,441,9,41,1,841,25,25,0,379,0,699,1,0,731,0,1,905,1,825,395,395,0,0,1,0,715,0,1,633,0,0,1,281,0,0,1,681,427,0,411,0,1,857,0,347,1,745,1,809,1,665,1,313,1,825,1,297,363,0,0,0,137,409,1,1,1,1,1,1,1,1,1,1,219,267,475,619,0,1,0,0,1,1,1,1,203,203,795,795,0,89,0,0,537,1,875,875,185,1,939,939,489,761,0,0,0,0,1,1,123,251,1,1,1,1,505,1,153,457,1,1,169,1,0,235,0,0,521,649,1,1,1,1,1,1,1,1,1,1,587,603,0,891,59,57,0,0,1,1,1,1,571,571,0,0,107,73,0,0,1,921,0,0,553,777,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 9) 3) PascalGrowth205Case_5_3.target PascalGrowth205Case_5_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 9) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_5_3.nonnegative x hx

end PascalGrowth205Case_9_3

namespace PascalGrowth205Case_10_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [1,573,201,8,9,13,203,300,14,370,372,574,209,23,303,304,307,575,576,220,221,385,42,222,44,223,224,440,387,577,499,389,226,441,442,469,50,58,231,390,664,665,666,667,581,668,507,585,511,586,628,512,513,629,587,588,669,670,235,394,70,237,72,472,73,74,238,76,317,444,321,82,399,84,591,89,251,90,91,95,253,325,96,403,405,99,104,256,633,107,110,258,636,409,264,411,412,671,672,595,597,527,673,674,675,642,643,530,533,534,602,603,537,538,539,267,335,336,270,417,605,340,141,341,342,646,149,152,607,283,428,676,609,547,548,551,650,677,678,612,613,653,557,614,351,292,615,618,679,619,620]).map vector).toArray
def target : Form := ⟨![-1729449151110000000,-1677402588960000000,-1216371554895000000,-1602482628930000000], terms basis (weight [255,20,9,42,46,8,15,10,11,217,9,22,217,92,17,10,17,22,20,36,35,41,39,34,33,25,32,31,30,38,40,37,37,29,31,25,28,26,27,27,52,42,58,48,60,52,54,66,64,79,44,65,71,56,43,57,66,63,55,59,67,76,67,59,68,75,80,69,70,45,58,64,45,72,46,55,48,42,46,79,60,65,257,47,48,53,258,51,56,256,70,57,84,86,223,85,83,106,106,95,97,97,74,70,103,65,71,98,90,225,104,74,102,69,69,226,70,69,80,91,92,103,92,44,65,56,98,224,104,227,105,100,104,100,104,98,71,103,70,57,57,56,71,79,44,57,104,60,48,92,46])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 151 2854319115781225994966199600835297546326765055 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 0 3 ![2,0,0,3] 2 3 1
(.split 1 3 ![0,1,0,2] 1 2 1
(.split 2 0 ![2,0,6,3] 6 1 1
(.split 2 3 ![1,0,3,11] 1 19 2
(.leaf (support 12737553143509693332503018796935 15121 [47016,-41624]))
(.split 2 1 ![6,8,18,25] 3 8 1
(.split 0 2 ![30,4,9,53] 54 2 4
(.leaf (support 12736325479321572047690456298927 14090 [-50798,-61595]))
(.leaf (support 12736315241249339815185281382279 77 [-48432])))
(.split 0 3 ![19,0,3,38] 9 1 1
(.leaf (support 12736325479339948985969941083583 12807 [-1068,-41619]))
(.split 0 1 ![30,4,9,53] 54 2 4
(.leaf (support 2595120677514111522196501755311 0 []))
(.leaf (support 2595110996644377137735349499327 84 [44778]))))))
(.split 2 3 ![0,0,1,2] 1 2 1
(.split 0 3 ![1,0,3,11] 1 19 2
(.leaf (support 2915024275397750957777006524036999 0 []))
(.split 0 1 ![6,8,18,25] 3 8 1
(.leaf (support 13371388757253906243471487727023 86 [-37059]))
(.leaf (support 12736325479321587810289420006846 21511 [-26704,8504]))))
(.split 2 1 ![0,1,3,2] 3 1 1
(.split 0 1 ![6,8,18,25] 3 8 1
(.leaf (support 114863346852487471311729935185327 0 []))
(.leaf (support 12736325484043954293159602615742 414727 [-16701,24104,5731])))
(.split 0 2 ![2,0,10,3] 1 4 1
(.leaf (support 120408812784138156212786170854910 86 [-15086]))
(.leaf (support 12975267254439092476553823944190 10512 [-64728,-51502]))))))
(.split 2 0 ![2,0,6,3] 6 1 1
(.split 1 0 ![2,6,0,3] 6 1 1
(.split 1 3 ![6,26,0,25] 3 8 1
(.split 2 3 ![6,8,18,25] 3 8 1
(.split 1 0 ![12,13,0,26] 3 27 6
(.split 1 2 ![38,45,46,113] 17 23 9
(.split 0 2 ![30,4,9,53] 54 2 4
(.leaf (support 13370150779435686748439076337551 0 []))
(.split 0 3 ![6,2,0,13] 3 2 1
(.leaf (support 12736325479321211759720535094671 12042 [-43359,-46681]))
(.leaf (support 2595111006088819630713243366831 10 [38937]))))
(.split 0 3 ![6,2,0,13] 3 2 1
(.split 1 3 ![3,4,0,8] 3 9 12
(.leaf (support 12736325479321211759721071965583 12042 [-62751,-35789]))
(.leaf (support 2595111006088819630713511802255 104 [54474])))
(.leaf (support 2595111006088819630713243366831 10 [38937]))))
(.split 1 2 ![6,17,9,25] 27 27 54
(.split 0 2 ![38,45,46,113] 17 23 9
(.leaf (support 13370150892772482337311098303887 0 []))
(.split 0 3 ![3,4,0,8] 3 9 12
(.leaf (support 12736325517097837779669019948431 339722 [-24352,-18858,-17549]))
(.leaf (support 2595110401623603980390239197063 0 []))))
(.split 1 3 ![2,15,0,21] 1 19 3
(.split 0 1 ![246,382,0,683] 19 9 1
(.split 0 1 ![108,271,0,434] 7 165 19
(.leaf (support 13370146057066537783153978644359 1780239 [15855,-46449,43645]))
(.leaf (support 13370146057066537783016539707271 6969 [-4420,-57376])))
(.split 0 3 ![3,4,0,8] 3 9 12
(.leaf (support 13370155728473094700049937356167 12042 [-53069,-9298]))
(.leaf (support 2595110439402534717447494064007 0 []))))
(.split 0 3 ![246,382,0,683] 19 9 1
(.split 0 3 ![108,271,0,434] 7 165 19
(.leaf (support 13370146208182409350170701338503 57 [-16027]))
(.leaf (support 2595111119423308285860776908679 0 [])))
(.leaf (support 2595110514960398443361817466759 0 []))))))
(.split 1 3 ![6,17,9,25] 27 27 54
(.split 0 3 ![30,4,9,53] 54 2 4
(.leaf (support 2595111006088819630713511769519 1328144 [-9469,-17713,-34185]))
(.split 0 1 ![32,17,9,64] 13 1 1
(.leaf (support 2595111006088819630713511769519 17424 [49948,21601]))
(.leaf (support 2595110392181467331039237436863 9260 [-8000,-41696]))))
(.split 1 2 ![6,13,9,17] 9 27 18
(.split 0 3 ![32,17,9,64] 13 1 1
(.leaf (support 2595120677493070704738232595887 0 []))
(.leaf (support 2595110392181176857659365062079 5435 [39088,-43379])))
(.split 1 0 ![12,13,0,26] 3 27 6
(.leaf (support 2595111006086513787704289686927 10 [-63634]))
(.leaf (support 2595111119423309376576311661959 1290 [-5960,-14219]))))))
(.split 1 0 ![4,3,0,6] 3 9 6
(.split 3 2 ![6,13,9,17] 9 27 18
(.split 1 2 ![18,10,14,27] 10 7 3
(.leaf (support 2595110392181176857659365062079 5435 [39088,-43379]))
(.leaf (support 2595110401623603980389433898383 1546 [43044,-58733])))
(.split 3 0 ![12,13,0,26] 3 27 6
(.leaf (support 2595110401623603980389433898383 1546 [43044,-58733]))
(.leaf (support 2594800916613781509421607556999 0 []))))
(.split 1 2 ![2,3,3,3] 9 9 18
(.split 3 2 ![6,13,9,17] 9 27 18
(.split 0 2 ![18,10,14,27] 10 7 3
(.leaf (support 2594811192483251611469321491903 0 []))
(.leaf (support 59499716157323832328108004751 0 [])))
(.leaf (support 59499716157322706428201145735 1290 [-56967,8005])))
(.leaf (support 59498505755763565902262310279 15114 [-44146,24283])))))
(.split 1 3 ![0,2,0,1] 3 1 2
(.split 0 3 ![6,26,0,25] 3 8 1
(.split 1 2 ![1,3,3,3] 9 3 6
(.split 0 2 ![6,13,9,17] 9 27 18
(.split 2 3 ![6,8,18,25] 3 8 1
(.split 1 3 ![3,13,9,17] 3 4 1
(.split 0 3 ![6,17,9,25] 3 12 3
(.leaf (support 13370155728475472565468825277839 0 []))
(.leaf (support 13370150779433311099653355099567 4921 [27288,57984])))
(.leaf (support 13370150779433311099653355099567 1337 [45938,4768])))
(.leaf (support 12736325479319196398905003505071 14597 [-21555,-55415])))
(.split 2 3 ![6,17,9,25] 3 12 3
(.split 0 3 ![2,15,0,21] 1 19 3
(.split 1 3 ![3,13,9,17] 3 4 1
(.leaf (support 13370155728473166757781414221191 1290 [-42519,53206]))
(.split 1 0 ![9,39,19,47] 19 4 3
(.leaf (support 13370146057066537783153978644359 6969 [-33153,57199]))
(.leaf (support 12736325517097837779823630357903 0 []))))
(.split 1 3 ![9,39,19,47] 19 4 3
(.leaf (support 13370146057066537783153978644359 57 [-32625]))
(.leaf (support 2595111119423309376730930484615 0 []))))
(.leaf (support 2595111043865445650816607065479 0 []))))
(.split 3 1 ![0,1,0,1] 1 1 3
(.leaf (support 13370155884311188634885668344967 0 []))
(.split 0 3 ![2,15,0,21] 1 19 3
(.split 2 3 ![3,13,9,17] 3 4 1
(.leaf (support 13370155728473166757781414221191 1290 [-64370,59601]))
(.split 2 0 ![9,39,19,47] 19 4 3
(.leaf (support 13370155728473166757781414221191 10 [-65074]))
(.leaf (support 13370150897492182724540322682247 0 []))))
(.split 2 3 ![9,39,19,47] 19 4 3
(.leaf (support 13370146208182409350170701338503 57 [-39860]))
(.leaf (support 12736320756952423082405627041159 0 []))))))
(.split 0 2 ![2,3,3,3] 9 9 18
(.split 1 2 ![1,3,3,3] 9 3 6
(.split 3 2 ![6,13,9,17] 9 27 18
(.leaf (support 2595120677493361186931377862078 53 [-46911]))
(.leaf (support 2594801521076692442790720574863 0 [])))
(.leaf (support 2594801634413488066846577792135 0 [])))
(.leaf (support 59422458241626965574477026435 0 []))))
(.split 1 2 ![4,9,12,6] 9 2 1
(.split 0 2 ![2,3,3,3] 9 9 18
(.split 3 2 ![1,3,3,3] 9 3 6
(.leaf (support 2594811197205874799534906676670 2055 [-30644,-37580]))
(.leaf (support 59500363121495956827102123151 0 [])))
(.leaf (support 59422991869039529844386169991 0 [])))
(.leaf (support 59422954090111009402572899518 84 [-11923])))))
(.split 2 3 ![0,1,3,2] 3 1 1
(.split 1 3 ![0,2,0,1] 3 1 2
(.split 1 0 ![1,3,3,3] 9 3 6
(.split 0 3 ![6,8,18,25] 3 8 1
(.split 1 3 ![3,13,9,17] 3 4 1
(.leaf (support 13370155733195823687642661148047 2902 [-8809,9008]))
(.leaf (support 13449378946669955431052865312190 1255951 [-57396,-8009,-7698])))
(.leaf (support 13449378946669955431052865312190 2697743 [-64169,2406,23616])))
(.split 1 2 ![0,1,1,1] 3 3 9
(.split 0 3 ![3,13,9,17] 3 4 1
(.leaf (support 13449422581336315693369795696015 0 []))
(.leaf (support 13449398327262073185670860248510 21263 [55093,30253])))
(.split 3 1 ![0,1,0,1] 1 1 3
(.leaf (support 13370155884311188652477854389383 0 []))
(.split 0 3 ![3,13,9,17] 3 4 1
(.leaf (support 13370194565215121877743651657095 1290 [-8383,60847]))
(.leaf (support 13370155733195461183057021506959 0 []))))))
(.split 1 0 ![4,9,12,6] 9 2 1
(.split 3 0 ![1,3,3,3] 9 3 6
(.split 1 2 ![12,47,96,58] 3 20 1
(.leaf (support 13449378946669955431052865312190 10767 [-64169,-5473]))
(.leaf (support 2832805169758534193380537013758 15 [-11374])))
(.split 3 2 ![0,1,1,1] 3 3 9
(.split 1 2 ![12,47,96,58] 3 20 1
(.leaf (support 13449378946670027488646903240126 98 [-54602]))
(.leaf (support 2674039359719886935686748443838 0 [])))
(.leaf (support 2594811234984547740835297236111 0 []))))
(.split 1 2 ![0,5,6,4] 3 2 1
(.split 3 2 ![0,1,1,1] 3 3 9
(.split 0 2 ![12,47,96,58] 3 20 1
(.leaf (support 13607857070142241090116297561534 0 []))
(.leaf (support 2674348844729717287954736354494 0 [])))
(.leaf (support 2594811234984550010227296965775 0 [])))
(.leaf (support 3466632925502931773697864635582 16679 [60737,48847])))))
(.split 1 0 ![4,9,12,6] 9 2 1
(.split 1 3 ![12,47,96,58] 3 20 1
(.leaf (support 13924924424925223206322389786110 3025423 [-51032,37688,-59455]))
(.split 1 2 ![4,9,32,6] 1 20 1
(.leaf (support 8220496723898190899587225386494 10814 [54019,-17581]))
(.leaf (support 2832805169758534193380537013758 15 [-11374]))))
(.split 1 3 ![0,5,6,4] 3 2 1
(.split 0 3 ![12,47,96,58] 3 20 1
(.leaf (support 18995526825838212869903240535550 15 [60700]))
(.leaf (support 18361701525724026111560851004926 0 [])))
(.leaf (support 18995217359717785416586122628350 13 [-23220])))))))
(.split 0 2 ![1,0,1,0] 2 2 2
(.split 1 2 ![0,1,2,0] 1 2 1
(.split 0 2 ![1,0,2,0] 2 2 2
(.split 2 3 ![2,0,6,3] 6 1 1
(.split 1 3 ![2,2,4,3] 6 3 3
(.split 0 3 ![5,0,6,3] 6 2 2
(.leaf (support 59498497787061724720242554303 0 []))
(.leaf (support 19817321146621188414356479486 96 [9715])))
(.split 0 2 ![9,0,22,6] 5 2 1
(.leaf (support 2674039350275433183641075588606 3546383 [43115,42603,44057]))
(.leaf (support 19817325868987671284001676542 22281 [-45323,-23434]))))
(.split 0 2 ![1,0,5,0] 1 3 1
(.split 3 2 ![2,0,10,3] 1 4 1
(.leaf (support 8220187229443600550945579998590 6159 [16780,30517]))
(.leaf (support 2832517435968714922050228461054 5391 [37689,25811])))
(.split 0 2 ![1,0,3,0] 2 1 3
(.leaf (support 297193265921683441102502632958 16911 [44235,44723]))
(.split 0 3 ![9,0,22,6] 5 2 1
(.leaf (support 297193265921683441102502632958 16911 [44235,44723]))
(.leaf (support 19817325869302923257917611262 5309961 [51587,-8201,-23781]))))))
(.split 1 3 ![2,2,4,3] 6 3 3
(.split 0 3 ![8,0,6,3] 6 1 1
(.split 2 3 ![5,0,6,3] 6 2 2
(.split 0 1 ![30,14,40,27] 4 14 2
(.leaf (support 59498497786735213747258193343 0 []))
(.leaf (support 3467990003567505601982 1552 [47647,-37118])))
(.split 2 1 ![9,4,18,6] 5 2 1
(.leaf (support 19807045277149960483387110910 96 [43124]))
(.leaf (support 4648588379650268757502 0 []))))
(.split 0 1 ![10,2,12,3] 8 1 1
(.split 2 1 ![9,4,18,6] 5 2 1
(.leaf (support 19807045277149960483387110910 96 [43124]))
(.leaf (support 4648588379650268757502 0 [])))
(.leaf (support 1106813236014468201982 0 []))))
(.split 0 3 ![10,2,12,3] 8 1 1
(.split 0 1 ![10,6,20,3] 3 12 3
(.leaf (support 19817325868987671284001676542 22281 [-45323,-23434]))
(.leaf (support 19807045277149960483923957246 11061 [-58207,51047])))
(.split 0 1 ![3,2,7,0] 3 2 1
(.split 3 1 ![10,6,20,3] 3 12 3
(.leaf (support 19817325869014692881766419582 0 []))
(.leaf (support 4648588098175292022014 9 [-25726])))
(.leaf (support 1106813236014468177150 15881 [60972,64370]))))))
(.split 1 3 ![2,6,0,3] 6 1 1
(.split 2 3 ![2,2,4,3] 6 3 3
(.split 1 0 ![11,6,9,3] 1 9 1
(.split 0 3 ![8,0,6,3] 6 1 1
(.split 1 3 ![28,12,18,15] 6 9 3
(.split 0 2 ![30,14,40,27] 4 14 2
(.leaf (support 19807044096556088515909539263 6471 [-54719,61579]))
(.leaf (support 3467990003567505601982 397057 [59892,53309,-34408])))
(.split 0 2 ![27,7,29,18] 5 7 2
(.split 1 2 ![48,38,70,45] 4 26 2
(.leaf (support 19807045277147708683565536702 0 []))
(.leaf (support 3467988877667860878782 0 [])))
(.leaf (support 1106805354758061561342 14607 [37324,25045]))))
(.split 0 2 ![10,2,12,3] 8 1 1
(.split 3 2 ![27,7,29,18] 5 7 2
(.split 1 2 ![48,38,70,45] 4 26 2
(.leaf (support 19807045277149960483923973630 96 [52076]))
(.leaf (support 4648581624285179024894 0 [])))
(.leaf (support 1106805354758061561342 14607 [37324,25045])))
(.leaf (support 1106805354715111890430 0 []))))
(.split 1 3 ![4,3,0,6] 3 9 6
(.split 0 3 ![28,12,18,15] 6 9 3
(.leaf (support 19807044096554962684722697647 6471 [-41950,35828]))
(.split 0 1 ![5,3,3,3] 9 9 27
(.leaf (support 19807044096554962684722681263 1652751 [-52211,-19034,10313]))
(.split 0 2 ![48,38,70,45] 4 26 2
(.leaf (support 19807045277147708752821884350 96 [48339]))
(.leaf (support 3467988877668398273726 15881 [-751,2112])))))
(.split 0 3 ![5,3,3,3] 9 9 27
(.split 3 2 ![30,26,28,45] 4 7 1
(.leaf (support 19807045277146583419850724767 9734 [-19381,18431]))
(.leaf (support 59421125058539226302141830543 1645839 [63902,16947,63377])))
(.split 0 2 ![48,38,70,45] 4 26 2
(.leaf (support 19807045277146583402670855359 8969 [-57966,17349]))
(.leaf (support 3467988878304053433486 0 []))))))
(.split 0 3 ![10,2,12,3] 8 1 1
(.split 0 3 ![4,2,6,3] 4 12 16
(.leaf (support 59421730997191937230930580670 2294279 [29311,50459,53765]))
(.split 1 0 ![28,21,27,15] 11 9 4
(.split 0 2 ![10,6,20,3] 3 12 3
(.leaf (support 59421730997196440280810525950 19209 [26350,25397]))
(.leaf (support 4648583594575664651774 49 [18682])))
(.leaf (support 59421730997191936681174766782 519 [34517,62036]))))
(.split 1 0 ![11,6,9,3] 1 9 1
(.split 0 2 ![3,2,7,0] 3 2 1
(.split 3 2 ![10,6,20,3] 3 12 3
(.leaf (support 613833864669955289384062 0 []))
(.leaf (support 4648588098175292022014 9 [-25726])))
(.leaf (support 516517425655762521342 14605 [-64248,-57375])))
(.split 1 3 ![28,21,27,15] 11 9 4
(.split 3 2 ![10,6,20,3] 3 12 3
(.leaf (support 613833864669955289384062 0 []))
(.leaf (support 4648581342810739709182 0 [])))
(.leaf (support 4648581624509054714942 16903 [12983,65033]))))))
(.split 3 0 ![11,6,9,3] 1 9 1
(.split 0 2 ![3,2,7,0] 3 2 1
(.leaf (support 4648583594627733259390 49 [-3664]))
(.split 1 0 ![2,1,2,0] 1 2 1
(.leaf (support 516509403618917878910 0 []))
(.leaf (support 4648579655008851460126 0 []))))
(.leaf (support 4648581624509054714942 16903 [12983,65033])))))
(.split 0 1 ![2,1,0,0] 2 1 1
(.split 1 3 ![2,6,0,3] 6 1 1
(.split 0 3 ![10,3,0,6] 3 2 1
(.split 1 2 ![11,6,9,3] 1 9 1
(.split 1 3 ![28,12,18,15] 6 9 3
(.split 2 3 ![8,0,6,3] 6 1 1
(.leaf (support 737870328148065187247 0 []))
(.leaf (support 147574522144456316350 2055 [-53633,26434])))
(.leaf (support 147574522144456316094 519 [-35608,-48469])))
(.split 1 3 ![4,3,0,6] 3 9 6
(.split 2 3 ![28,12,18,15] 6 9 3
(.leaf (support 3099053573980934788527 6934 [18305,-39630]))
(.split 2 1 ![5,3,3,3] 9 9 27
(.leaf (support 3099053574530690078095 0 []))
(.leaf (support 737870332546111641007 0 []))))
(.split 0 1 ![10,6,0,7] 8 5 9
(.split 2 3 ![5,3,3,3] 9 9 27
(.leaf (support 3099053574600217466247 336394 [8041,-4162,48405]))
(.leaf (support 3172840550895055672455 0 [])))
(.split 2 3 ![5,3,3,3] 9 9 27
(.leaf (support 3099053856074386773383 1807 [-10204,64054]))
(.leaf (support 147574522187405989055 9 [14367]))))))
(.split 1 2 ![11,6,9,3] 1 9 1
(.split 0 2 ![4,1,2,0] 1 2 1
(.split 2 3 ![19,3,9,6] 9 1 1
(.leaf (support 565156733392062 0 []))
(.leaf (support 6605094919422 1124617 [18634,-44007,-61870])))
(.leaf (support 2206775772302 3073 [-3376,-53556])))
(.split 0 1 ![22,26,0,9] 8 3 1
(.split 3 1 ![10,6,0,7] 8 5 9
(.leaf (support 737870328766805185671 12822 [-60259,-31799]))
(.leaf (support 147574518339111621767 0 [])))
(.leaf (support 2206775772302 3073 [-3376,-53556])))))
(.split 3 2 ![11,6,9,3] 1 9 1
(.split 1 2 ![2,1,2,0] 1 2 1
(.leaf (support 6605092815998 0 []))
(.leaf (support 6605630210078 5899 [13938,-4672])))
(.leaf (support 7267055173635 16643 [-35075,33088]))))
(.split 2 3 ![8,0,6,3] 6 1 1
(.split 1 3 ![10,3,0,6] 3 2 1
(.split 0 3 ![3,0,0,1] 7 1 3
(.leaf (support 565152438220223 14858 [39651,19570]))
(.split 0 2 ![9,0,2,1] 19 1 3
(.leaf (support 1111684606 2837 [30789,65052]))
(.leaf (support 63407 0 []))))
(.split 0 2 ![9,0,2,1] 19 1 3
(.split 1 2 ![34,9,12,6] 9 2 1
(.leaf (support 1107432958 4367 [5967,-15975]))
(.split 1 0 ![24,3,4,2] 3 2 1
(.leaf (support 1073878206 1114631 [-9948,-46132,-4912]))
(.leaf (support 1140987023 1115141 [40338,50599,10812]))))
(.split 0 3 ![7,1,0,2] 11 1 3
(.split 1 2 ![24,3,4,2] 3 2 1
(.leaf (support 136639 4111 [63266,-13875]))
(.leaf (support 1140987015 0 [])))
(.leaf (support 5343 265 [45613,36157])))))
(.split 0 2 ![2,0,1,0] 1 1 1
(.split 1 3 ![34,9,12,6] 9 2 1
(.leaf (support 6604691217662 394761 [43847,-32902,-18594]))
(.leaf (support 6604624104702 0 [])))
(.split 0 3 ![9,0,2,1] 19 1 3
(.split 1 3 ![34,9,12,6] 9 2 1
(.leaf (support 1107432958 4367 [5967,-15975]))
(.split 1 0 ![24,3,4,2] 3 2 1
(.leaf (support 1073878206 1114631 [-49816,-33642,-4912]))
(.leaf (support 1073876222 26 [-12414]))))
(.split 0 2 ![3,0,1,0] 1 1 1
(.split 1 2 ![6,1,2,0] 1 2 1
(.leaf (support 2147630590 2831 [32909,-7004]))
(.leaf (support 136382 519 [-54585,55539])))
(.leaf (support 1182 1543 [-38746,-57699])))))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,329,585,1,1,1,1,1,1,1,1,1,1,443,555,939,1211,0,1,0,0,1,1,1,1,427,427,1515,1515,0,201,0,0,1113,1,1851,1851,409,1,2075,2075,985,1369,0,0,0,0,1,1,315,539,1,1,1,1,1049,1,377,617,1,1,393,1,0,523,1,1,1,1,2089,1,345,345,0,0,1529,1,0,0,0,0,0,0,0,1,1003,971,1913,1,1481,1,0,0,0,0,153,1,1019,955,1161,1,0,0,569,1,0,0,1,1,491,475,363,331,1497,1,0,0,1177,1,1545,1,1401,1,633,1,1481,1,601,1,507,459,0,0,153,203,1,1,1,1,1,1,1,1,1,1,11,89,171,41,137,139,0,0,1,1,1,1,105,105,0,0,233,267,0,0,297,27,0,0,281,187,0,0,1177,0,2201,203,1,731,779,779,1691,827,1,907,1035,1035,1835,1083,2219,1099,1321,1323,1641,0,1,1579,1,1611,1723,1723,0,0,2265,2011,2105,0,2345,2123,0,0,2329,2235,0,0,0,0,1675,1947,1,1,1,1,1,1,1,1,1,1,1817,1881,1657,1865,137,139,0,0,1,1,1,1,2169,2169,921,921,859,1419,0,0,2057,1769,1593,1593,1465,889,745,745,0,0,1337,1947,1,1,1,1,1,1,1,1,1,1,11,1273,1355,1225,1321,1323,0,0,1,1,1,1,1289,1289,0,0,1977,2315,0,0,2409,1195,0,0,2393,1931,0,0,0,1,153,1,651,1,1147,1147,1307,1995,763,1,1323,1323,1387,0,1451,0,0,1,0,1785,1563,1,1627,1,2027,2027,0,0,0,1,0,2137,2155,1,0,0,2251,1,0,0,1177,1,2201,1,1,1,1803,1803,2187,2283,1,1,1899,1899,2299,0,2379,0,0,1,681,1129,1,1,1,1,2363,2363,0,0,809,1,665,1241,75,1,0,0,219,1,0,0,0,1,1675,1,1,1,1,1,1705,841,1,1,1065,1065,793,0,697,0,0,1,0,0,1,1,1,1,713,713,0,0,0,1,0,57,1259,1,0,0,1963,1,0,0,0,1,1337,1,1,1,1,1,123,251,1,1,139,139,1387,0,2043,0,0,1,0,0,1,1,1,1,1435,1435,0,0,0,1,0,1755,1737,1,0,0,873,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 10) 0) PascalGrowth205Case_10_0.target PascalGrowth205Case_10_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 10) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_10_0.nonnegative x hx

end PascalGrowth205Case_10_0

namespace PascalGrowth205Case_10_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [1,8,9,300,14,370,209,23,304,220,221,385,42,222,44,223,224,440,387,577,499,389,226,441,442,469,50,58,231,390,664,665,666,667,581,668,507,585,511,586,628,512,513,629,587,588,669,670,235,394,70,237,72,472,73,74,238,76,317,444,321,82,399,84,591,89,251,90,91,95,253,325,96,403,405,99,104,256,633,107,110,258,636,409,264,411,412,671,672,595,597,527,673,674,675,642,643,530,533,534,602,603,537,538,539,267,335,336,270,417,605,340,141,341,342,646,149,152,607,283,428,676,609,547,548,551,650,677,678,612,613,653,557,614,351,292,615,618,679,619,620]).map vector).toArray
def target : Form := ⟨![24047754438000000000,1231096236000000000,-3798547947000000000,-3678935056500000000], terms basis (weight [116,115,119,113,114,228,228,149,113,36,35,41,39,34,33,25,32,31,30,38,40,37,37,29,31,25,28,26,27,27,124,115,128,121,129,124,125,135,133,116,118,134,139,126,117,127,135,132,55,59,67,76,67,59,136,75,145,137,138,45,128,133,45,140,119,55,121,115,119,116,129,134,261,120,121,53,262,51,126,260,138,127,84,86,223,85,83,162,162,152,154,154,142,138,160,134,139,155,148,235,161,142,159,137,137,226,138,137,145,91,149,160,149,118,134,126,155,234,161,227,105,157,161,157,161,155,139,160,138,127,127,126,139,116,118,127,161,129,121,149,119])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 141 2787421011505103510709179297690720260084639 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,2] 1 2 1
(.split 1 3 ![0,1,0,2] 1 2 1
(.split 0 3 ![1,0,0,5] 1 5 1
(.leaf (support 4748196219099374434932453801947 42 [0]))
(.leaf (support 250743088802088189507872734683 76 [52875])))
(.split 1 2 ![0,3,2,4] 3 2 1
(.leaf (support 250743088802088189507872734683 76 [52875]))
(.leaf (support 13056783406428204568489729945 1124131 [40106,33862,-22775]))))
(.split 2 3 ![0,0,2,1] 3 1 2
(.split 1 3 ![0,3,2,4] 3 2 1
(.leaf (support 92286159310644644854663462367 2892 [46988,28785]))
(.leaf (support 13288922883167241390589460382 10799 [-54098,-11822])))
(.split 0 3 ![3,0,10,5] 3 5 1
(.split 1 3 ![0,3,4,2] 3 2 1
(.leaf (support 117587373476351588448298057726 0 []))
(.leaf (support 8646798870023513078799253502 0 [])))
(.leaf (support 8027526618925919284056014846 0 [])))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,169,425,1,1,1,1,1,1,1,1,1,1,283,395,779,1051,0,1,0,0,1,1,1,1,267,267,1355,1355,0,105,0,0,953,1,1691,1691,249,1,1915,1915,825,1209,0,0,0,0,1,1,155,379,1,1,1,1,889,1,217,457,1,1,233,1,0,363,1,1,1,1,1929,1,185,185,0,0,1369,1,0,0,0,0,0,0,0,1,843,811,1753,1,1321,1,0,0,0,0,89,1,859,795,1001,1,0,0,409,1,0,0,1,1,331,315,203,171,1337,1,0,0,1017,1,1385,1,1241,1,473,1,1321,1,441,1,347,299,1017,0,2041,107,1,571,619,619,1531,667,1,747,875,875,1675,923,2059,939,1161,1163,1481,0,1,1419,1,1451,1563,1563,0,0,2105,1851,1945,0,2185,1963,0,0,2169,2075,0,0,0,0,1515,1787,1,1,1,1,1,1,1,1,1,1,1657,1721,1497,1705,73,75,0,0,1,1,1,1,2009,2009,761,761,699,1259,0,0,1897,1609,1433,1433,1305,729,585,585,0,0,1177,1787,1,1,1,1,1,1,1,1,1,1,11,1113,1195,1065,1161,1163,0,0,1,1,1,1,1129,1129,0,0,1817,2155,0,0,2249,1035,0,0,2233,1771,0,0,0,1,89,1,491,1,987,987,1147,1835,603,1,1163,1163,1227,0,1291,0,0,1,0,1625,1403,1,1467,1,1867,1867,0,0,0,1,0,1977,1995,1,0,0,2091,1,0,0,1017,1,2041,1,1,1,1643,1643,2027,2123,1,1,1739,1739,2139,0,2219,0,0,1,521,969,1,1,1,1,2203,2203,0,0,649,1,505,1081,43,1,0,0,123,1,0,0,0,1,1515,1,1,1,1,1,1545,681,1,1,905,905,633,0,537,0,0,1,0,0,1,1,1,1,553,553,0,0,0,1,0,25,1099,1,0,0,1803,1,0,0,0,1,1177,1,1,1,1,1,59,139,1,1,75,75,1227,0,1883,0,0,1,0,0,1,1,1,1,1275,1275,0,0,0,1,0,1595,1577,1,0,0,713,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 10) 1) PascalGrowth205Case_10_1.target PascalGrowth205Case_10_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 10) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_10_1.nonnegative x hx

end PascalGrowth205Case_10_1

namespace PascalGrowth205Case_10_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [1,8,9,300,14,370,209,23,304,220,221,385,42,222,44,223,224,440,387,577,499,389,226,441,442,469,50,58,231,390,665,666,667,581,586,628,513,587,235,394,70,237,72,472,74,238,444,321,399,84,591,89,251,90,91,95,253,96,403,405,99,104,256,107,636,409,264,411,412,675,643,533,534,537,267,270,417,605,340,141,341,152,283,428,650,677,557,614,351,618,679,619,620]).map vector).toArray
def target : Form := ⟨![34952087328000000000,10426798749000000000,3458203626000000000,3664400841000000000], terms basis (weight [171,170,174,168,169,236,236,192,168,36,35,41,39,34,33,25,32,31,30,38,40,37,37,29,31,25,28,26,27,27,170,179,176,180,171,173,183,172,55,59,67,76,67,59,75,188,45,179,45,184,174,55,176,170,174,171,180,240,175,176,53,238,51,239,84,86,223,85,83,198,183,191,195,197,226,188,91,192,198,192,173,241,227,105,183,198,183,171,173,180,176,192,174])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 93 9849930032147034121625162655 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,2] 1 2 1
(.leaf (support 11170692516544473 6172 [52923,45706]))
(.leaf (support 1616294965133310 24 [43544])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,169,425,1,1,1,1,1,1,1,1,1,1,283,395,619,827,0,1,0,0,1,1,1,1,267,267,1067,1067,0,105,0,0,745,1,1195,1195,249,1,1323,1323,665,969,0,0,0,0,1,1,155,379,1,1,1,1,713,1,217,457,1,1,233,1,0,363,1,1,1,1,1337,1,185,185,0,0,1081,1,0,0,0,0,0,0,0,1,683,651,1225,1,1033,1,0,0,0,0,89,1,699,635,777,1,0,0,409,1,0,0,1,1,331,315,203,171,1049,1,0,0,793,1,1097,1,1001,1,473,1,1033,1,441,1,347,299,0,0,937,1259,1,1,1,1,1,1,1,1,1,1,11,889,955,841,921,923,0,0,1,1,1,1,905,905,0,0,1289,1419,0,0,1481,811,0,0,1465,1243,0,0,793,1,1369,1,1,1,1179,1179,1355,1387,1,1,1211,1211,1403,0,1451,0,0,1,505,761,1,1,1,1,1435,1435,0,0,569,1,489,857,43,1,0,0,123,1,0,0,0,1,1115,1,1,1,1,1,1129,585,1,1,729,729,553,0,521,0,0,1,0,0,1,1,1,1,537,537,0,0,0,1,0,25,875,1,0,0,1275,1,0,0,0,1,937,1,1,1,1,1,59,139,1,1,75,75,987,0,1307,0,0,1,0,0,1,1,1,1,1019,1019,0,0,0,1,0,1163,1145,1,0,0,601,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 10) 2) PascalGrowth205Case_10_2.target PascalGrowth205Case_10_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 10) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_10_2.nonnegative x hx

end PascalGrowth205Case_10_2

namespace PascalGrowth205Case_10_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [300,14,370,209,304,220,221,385,42,222,44,223,224,440,387,577,499,389,226,441,442,469,50,58,231,390,587,235,394,70,237,72,472,74,444,399,84,89,403,99,104,256,107,636,409,264,411,412,533,534,267,417,152,283,428]).map vector).toArray
def target : Form := ⟨![47553028128000000000,16842273849000000000,5104267026000000000,6793457241000000000], terms basis (weight [203,204,236,236,203,36,35,41,39,34,33,25,32,31,30,38,40,37,37,29,31,25,28,26,27,27,205,55,59,67,76,67,59,75,45,45,207,55,206,53,242,51,243,84,86,223,85,83,210,211,226,91,244,227,105])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 55 5497008504784179 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,2] 1 2 1
(.leaf (support 179199 20 [1438]))
(.leaf (support 5119 0 [])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,105,361,1,1,1,1,1,1,1,1,1,1,219,331,443,603,0,1,0,0,1,1,1,1,203,203,731,731,0,57,0,0,553,1,811,811,185,1,859,859,489,633,0,0,0,0,1,1,91,315,1,1,1,1,537,1,153,393,1,1,169,1,0,299,1,1,1,1,873,1,121,121,0,0,745,1,0,0,0,0,0,0,0,1,507,475,825,1,697,1,0,0,0,0,41,1,523,459,569,1,0,0,345,1,0,0,1,1,267,251,139,107,713,1,0,0,585,1,761,1,665,1,409,1,697,1,377,1,283,235,0,1,617,1,1,1,1,1,11,75,1,1,27,27,651,0,843,0,0,1,0,0,1,1,1,1,683,683,0,0,0,1,0,795,777,1,0,0,425,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 10) 3) PascalGrowth205Case_10_3.target PascalGrowth205Case_10_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 10) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_10_3.nonnegative x hx

end PascalGrowth205Case_10_3

namespace PascalGrowth205Case_11_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,777,633,1,1,1,1,1,1,1,1,1,1,763,715,1451,1371,1,0,0,0,1,1,1,1,699,699,1691,1691,9,0,0,0,1,1433,2091,2091,1,681,2187,2187,1465,1385,0,0,0,0,1,1,747,619,1,1,1,1,1,1401,809,649,1,1,1,665,731,0,0,1,537,1,2169,1,825,825,297,105,1657,1,121,121,587,0,971,0,0,1,0,1291,1833,1,1641,1,603,603,0,0,0,1,0,1179,905,1,0,0,489,1,0,0,953,1,0,795,0,779,1673,1,555,0,1305,1,1625,1,937,1,521,1,1641,1,505,1,0,571,121,1,457,1,1,27,139,139,315,171,1,43,155,155,331,0,475,0,89,91,281,75,1,187,1,251,347,347,0,0,441,203,425,219,409,363,0,0,393,379,0,0,1305,1,2297,1,1,1211,1323,1323,1979,1355,1,1227,1339,1339,1995,0,2315,0,1273,1275,1961,1259,1,1867,1,1931,2011,2011,0,0,2281,1883,2265,1899,2249,2203,0,0,2233,2219,0,0,0,0,0,2107,1,1,1,1,1,1,1,1,1,1,1,1,1,2025,89,91,0,0,1,1,1,1,1,1,1129,1129,1067,1547,0,0,2153,1,1721,1721,1593,1113,857,857,0,0,921,2107,1,1,1,1,1,1,1,1,1,1,1,1,987,1481,1273,1275,0,0,1,1,1,1,1,1,0,0,1753,2331,0,0,2441,843,1099,1099,2393,1707,0,0,121,1,457,1,891,1,1515,1515,1563,2123,1147,1,1531,1531,1579,0,1611,0,0,1,1163,2041,1771,1,1947,1,2139,2139,0,0,1787,1,1803,1,0,1,0,0,0,1,0,0,1305,1,2297,1,1,1,2059,2059,2347,2379,1,1,2075,2075,2363,0,2411,0,0,1,1193,1497,1049,1,267,1,2427,2427,0,0,1033,1,1017,1,0,1,0,0,0,1,0,0,0,0,0,1417,1,1,1,1,1,1,1,1,1,1,1,59,1001,0,0,1,0,0,1,1,1,1,1,1,0,0,0,1913,0,0,875,1,0,0,1739,1,0,0,0,0,921,1417,1,1,1,1,1,1,1,1,1,1,1147,1243,1819,0,0,1,0,0,1,1,1,1,1131,1131,0,0,0,233,0,0,1849,1,0,0,1081,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 11) 0) PascalGrowth205Case_3_0.target PascalGrowth205Case_3_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 11) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_3_0.nonnegative x hx

end PascalGrowth205Case_11_0

namespace PascalGrowth205Case_11_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,441,297,1,1,1,1,1,1,1,1,1,1,427,379,1115,1035,1,0,0,0,1,1,1,1,363,363,1355,1355,9,0,0,0,1,1097,1755,1755,1,345,1851,1851,1129,1049,0,0,0,0,1,1,411,283,1,1,1,1,1,1065,473,313,1,1,1,329,395,0,0,1,201,1,1833,1,489,489,121,57,1321,1,73,73,251,0,635,0,0,1,0,955,1497,1,1305,1,267,267,0,0,0,1,0,843,569,1,0,0,153,1,0,0,617,1,0,459,0,443,1337,1,219,0,969,1,1289,1,601,1,185,1,1305,1,169,1,0,235,969,1,1961,1,1,875,987,987,1643,1019,1,891,1003,1003,1659,0,1979,0,937,939,1625,923,1,1531,1,1595,1675,1675,0,0,1945,1547,1929,1563,1913,1867,0,0,1897,1883,0,0,0,0,0,1771,1,1,1,1,1,1,1,1,1,1,1,1,1,1689,41,43,0,0,1,1,1,1,1,1,793,793,731,1211,0,0,1817,1,1385,1385,1257,777,521,521,0,0,585,1771,1,1,1,1,1,1,1,1,1,1,1,1,651,1145,937,939,0,0,1,1,1,1,1,1,0,0,1417,1995,0,0,2105,507,763,763,2057,1371,0,0,73,1,137,1,555,1,1179,1179,1227,1787,811,1,1195,1195,1243,0,1275,0,0,1,827,1705,1435,1,1611,1,1803,1803,0,0,1451,1,1467,1,0,1,0,0,0,1,0,0,969,1,1961,1,1,1,1723,1723,2011,2043,1,1,1739,1739,2027,0,2075,0,0,1,857,1161,713,1,107,1,2091,2091,0,0,697,1,681,1,0,1,0,0,0,1,0,0,0,0,0,1081,1,1,1,1,1,1,1,1,1,1,1,27,665,0,0,1,0,0,1,1,1,1,1,1,0,0,0,1577,0,0,539,1,0,0,1403,1,0,0,0,0,585,1081,1,1,1,1,1,1,1,1,1,1,811,907,1483,0,0,1,0,0,1,1,1,1,795,795,0,0,0,89,0,0,1513,1,0,0,745,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 11) 1) PascalGrowth205Case_3_1.target PascalGrowth205Case_3_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 11) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_3_1.nonnegative x hx

end PascalGrowth205Case_11_1

namespace PascalGrowth205Case_11_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,409,265,1,1,1,1,1,1,1,1,1,1,395,347,907,827,1,0,0,0,1,1,1,1,331,331,1035,1035,9,0,0,0,1,889,1195,1195,1,313,1243,1243,921,841,0,0,0,0,1,1,379,251,1,1,1,1,1,857,441,281,1,1,1,297,363,0,0,1,169,1,1225,1,457,457,105,41,1001,1,57,57,219,0,571,0,0,1,0,795,1113,1,985,1,235,235,0,0,0,1,0,731,505,1,0,0,121,1,0,0,553,1,0,427,0,411,1017,1,187,0,809,1,969,1,537,1,153,1,985,1,137,1,0,203,0,0,521,1211,1,1,1,1,1,1,1,1,1,1,1,1,587,937,777,779,0,0,1,1,1,1,1,1,0,0,1081,1275,0,0,1385,475,683,683,1337,1051,0,0,809,1,1257,1,1,1,1163,1163,1291,1323,1,1,1179,1179,1307,0,1355,0,0,1,745,953,649,1,91,1,1371,1371,0,0,633,1,617,1,0,1,0,0,0,1,0,0,0,0,0,873,1,1,1,1,1,1,1,1,1,1,1,27,601,0,0,1,0,0,1,1,1,1,1,1,0,0,0,1145,0,0,491,1,0,0,1067,1,0,0,0,0,521,873,1,1,1,1,1,1,1,1,1,1,715,763,1099,0,0,1,0,0,1,1,1,1,699,699,0,0,0,73,0,0,1129,1,0,0,665,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 11) 2) PascalGrowth205Case_3_2.target PascalGrowth205Case_3_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 11) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_3_2.nonnegative x hx

end PascalGrowth205Case_11_2

namespace PascalGrowth205Case_11_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,377,233,1,1,1,1,1,1,1,1,1,1,363,315,715,635,1,0,0,0,1,1,1,1,299,299,811,811,9,0,0,0,1,697,875,875,1,281,907,907,729,649,0,0,0,0,1,1,347,219,1,1,1,1,1,665,409,249,1,1,1,265,331,0,0,1,137,1,889,1,425,425,73,25,777,1,41,41,187,0,507,0,0,1,0,603,841,1,761,1,203,203,0,0,0,1,0,571,441,1,0,0,89,1,0,0,489,1,0,395,0,379,793,1,155,0,617,1,745,1,473,1,121,1,761,1,105,1,0,171,0,0,457,681,1,1,1,1,1,1,1,1,1,1,555,587,827,0,0,1,0,0,1,1,1,1,539,539,0,0,0,57,0,0,857,1,0,0,521,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 11) 3) PascalGrowth205Case_3_3.target PascalGrowth205Case_3_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 11) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_3_3.nonnegative x hx

end PascalGrowth205Case_11_3

namespace PascalGrowth205Case_12_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,680,681,198,199,7,201,8,202,203,682,300,14,16,17,208,209,23,303,211,34,683,684,685,686,687,688,689,690,220,221,42,222,43,44,223,224,46,499,500,225,48,226,311,50,52,228,231,61,691,692,693,694,695,696,584,585,697,586,698,628,629,587,699,700,392,233,65,236,67,70,237,74,76,240,316,317,701,79,244,81,321,82,448,702,703,248,249,89,251,252,253,704,325,96,100,103,104,705,106,111,331,522,262,119,263,264,121,265,122,706,707,595,527,599,641,708,642,643,709,530,710,711,712,603,537,127,713,267,335,128,135,136,275,141,341,277,714,148,457,425,279,715,716,348,283,160,717,718,719,720,551,721,650,722,723,613,653,724,614,167,174,355,725,726,356,459,727,728,729,730,731,732,733,734,735,736,737,738,739]).map vector).toArray
def target : Form := ⟨![-8641928513835000000,-15854577895740000000,-9606643876590000000,3741823173660000000], terms basis (weight [245,9,15,8,5,0,7,236,1,12,20,81,218,2,5,4,0,248,22,17,17,12,22,6,19,20,14,24,3,25,33,39,34,41,35,36,37,37,40,38,31,30,32,25,39,33,40,41,34,52,42,60,48,58,54,71,79,52,66,56,43,57,44,64,65,63,45,59,80,67,66,75,76,67,55,59,68,69,70,59,45,78,58,77,48,60,79,71,67,80,77,58,46,81,222,75,266,267,56,74,74,57,88,87,89,88,85,85,89,87,106,95,70,71,103,96,90,97,97,104,74,65,98,69,102,101,70,69,91,68,91,103,71,102,56,92,44,56,101,246,269,268,100,104,97,105,105,100,100,98,65,74,104,107,65,64,44,57,56,108,44,74,57,100,104,97,270,271,109,58,58,92,82,42,110,42,46,81,50,94])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 180 1532495540732079963474675884844894714143616687937609311 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 2 ![0,1,1,0] 1 1 1
(.split 0 2 ![1,0,5,0] 1 5 1
(.split 1 2 ![0,1,2,0] 1 1 1
(.leaf (support 5615178225668408244247521228593880997374 10321 [39168,-33434]))
(.split 1 3 ![0,1,1,1] 1 1 1
(.leaf (support 174834479684721958275456914675576318 2570 [55530,27399]))
(.leaf (support 8031844069087466349242429009333758 20497 [43393,-45570]))))
(.split 0 1 ![3,1,1,0] 3 1 1
(.split 0 3 ![3,1,1,4] 1 4 1
(.split 0 2 ![29,6,61,24] 6 11 1
(.split 1 0 ![29,50,105,24] 44 1 1
(.split 1 3 ![29,50,105,140] 1 116 1
(.leaf (support 8034458597532527087275220085227518 69 [-5692]))
(.leaf (support 2839547210538473927141586049805822 20 [-35915])))
(.split 1 3 ![0,1,1,1] 1 1 1
(.split 0 3 ![29,50,105,140] 1 116 1
(.leaf (support 174834479684721958275456914676101118 1 [-21605]))
(.split 0 3 ![29,50,105,32] 108 8 116
(.leaf (support 2839547210547918660107325340233214 6097418 [14152,64536,16885]))
(.leaf (support 8031844069082741676916618869911038 11793 [-21910,-55332]))))
(.leaf (support 8031844069082748594445646510984702 3670798 [-31978,551,9797]))))
(.split 0 1 ![3,6,6,4] 1 5 1
(.split 1 2 ![29,50,105,24] 44 1 1
(.split 0 2 ![277,294,569,296] 44 5 1
(.split 1 3 ![29,50,105,140] 1 116 1
(.leaf (support 2839542258171492692571737043283903 20 [-65166]))
(.split 0 1 ![41,54,109,40] 44 264 484
(.leaf (support 2839547210536112743900151227198974 13332 [-34067,-21295]))
(.leaf (support 2839542258171492692571737043348991 2570 [31692,48291]))))
(.split 0 3 ![1,2,2,7] 1 17 3
(.split 1 3 ![29,50,105,140] 1 116 1
(.leaf (support 2839542258171492692571737043283903 20 [20112]))
(.split 2 1 ![41,54,109,40] 44 264 484
(.split 2 3 ![655,904,1839,1030] 108 28 8
(.split 0 1 ![51,94,149,178] 44 2 2
(.leaf (support 2839547210538473927141586049740286 1802 [350,-20626]))
(.leaf (support 2839547210536112743900151227723711 0 [])))
(.leaf (support 2839547210536112743900151227133375 4064007 [-3175,20781,-51575])))
(.leaf (support 2839542258171492692571737043807743 1802 [47470,-5361]))))
(.split 0 3 ![1,2,2,3] 4 5 17
(.split 2 1 ![41,54,109,40] 44 264 484
(.leaf (support 2839547210536112743900151227133375 15882 [45318,-49042]))
(.leaf (support 2839542258171492692571737043283391 10 [11126])))
(.leaf (support 243392590963887407287605875748287 725311 [-61169,15527,-54818])))))
(.split 0 3 ![1,2,2,7] 1 17 3
(.split 2 3 ![29,50,105,140] 1 116 1
(.split 1 3 ![0,1,1,1] 1 1 1
(.leaf (support 196942306157538000762762008985644991 0 []))
(.leaf (support 8680881176399608965576170565316031 97 [-51818])))
(.split 1 3 ![29,166,221,140] 116 1 1
(.split 0 2 ![51,94,149,178] 44 2 2
(.leaf (support 2839547210538473927141586050264574 4097 [-28088,11963]))
(.leaf (support 8680980211602751795998162495253951 10 [-17877])))
(.leaf (support 2839547210538473927141586049740223 10 [44159]))))
(.split 0 3 ![1,2,2,3] 4 5 17
(.leaf (support 2839547210538473927141586049740223 10 [44159]))
(.leaf (support 243392591568350317094920463093183 19726 [-37823,-56561])))))
(.split 1 2 ![277,294,569,296] 44 5 1
(.leaf (support 2677281743402240043795486087950271 91 [-23003]))
(.split 1 3 ![1,2,2,7] 1 17 3
(.leaf (support 2677281743402240043795486087950271 91 [-23003]))
(.split 1 3 ![1,2,2,3] 4 5 17
(.leaf (support 2677281743402240043795486087950271 91 [-23003]))
(.split 0 1 ![3,2,2,4] 12 3 15
(.split 1 3 ![1,2,2,2] 1 2 5
(.leaf (support 2677281743402240043795486087360447 18196 [16629,-7675]))
(.split 1 2 ![121,138,248,132] 17 2 5
(.split 0 1 ![251,282,502,276] 6 4 2
(.leaf (support 2839542258171345118619147366870463 0 []))
(.leaf (support 81133314134826229530237922750399 12331 [509,11844])))
(.leaf (support 81133314134678655577648246336959 10 [62126]))))
(.leaf (support 2677281743402240043795486087950271 91 [-23003]))))))))
(.split 0 2 ![4,1,6,0] 4 4 4
(.split 3 1 ![3,6,6,4] 1 5 1
(.split 3 2 ![17,24,49,16] 4 5 1
(.split 1 2 ![1,4,9,0] 4 1 1
(.split 0 3 ![237,158,473,80] 38 5 1
(.leaf (support 2839547209629266193515318150794750 13332 [13269,-35561]))
(.split 0 1 ![3,2,7,0] 10 5 15
(.leaf (support 2839547054886761282842775198473470 13332 [-27747,17997]))
(.split 0 2 ![29,6,61,0] 6 5 1
(.leaf (support 2839547054735647861225159672831102 0 []))
(.leaf (support 81133081567569495487682607422590 0 [])))))
(.split 0 3 ![237,158,473,80] 38 5 1
(.leaf (support 2839542257869109051994218554232318 37 [-12758]))
(.leaf (support 243392435768035314215527798316158 91 [-10781]))))
(.split 3 1 ![3,12,12,4] 1 6 1
(.split 0 2 ![237,158,473,80] 38 5 1
(.leaf (support 243393673859190327056504746708222 9802 [49251,29582]))
(.leaf (support 81133159089937678284583117786238 2056 [63943,2610])))
(.split 0 2 ![237,158,473,80] 38 5 1
(.leaf (support 243392590963887407287605875740094 2896 [25061,-18165]))
(.leaf (support 81133159089937678284651837263294 2311 [16096,-58060])))))
(.split 1 2 ![17,24,49,16] 4 5 1
(.split 3 2 ![29,6,61,24] 6 11 1
(.split 0 2 ![29,6,61,0] 6 5 1
(.leaf (support 2839547209629413767467907827215870 13332 [54600,7155]))
(.split 0 1 ![237,158,473,80] 38 5 1
(.leaf (support 2839542103126604141321675602509310 0 []))
(.leaf (support 81133158938821950832745881648638 20746 [-8584,23833]))))
(.split 3 1 ![26,27,52,28] 15 5 5
(.split 0 1 ![237,158,473,80] 38 5 1
(.split 0 3 ![2291,2291,4581,2292] 1 79 1
(.leaf (support 2839542258171492692571737043283454 1802 [-35100,21464]))
(.leaf (support 2839542103126751715274273868852734 0 [])))
(.split 1 3 ![2291,2291,4581,2292] 1 79 1
(.leaf (support 81133159089937678280185071906814 1 [-45063]))
(.leaf (support 81133159089937678280185071906814 1 [-4490]))))
(.leaf (support 81133159089937678280185071906814 1 [-45063]))))
(.split 3 2 ![26,27,52,28] 15 5 5
(.split 0 2 ![237,158,473,80] 38 5 1
(.split 0 3 ![2291,2291,4581,2292] 1 79 1
(.leaf (support 2839541020231305833238872467746239 20746 [60902,-36996]))
(.leaf (support 243392590963887407287605875748286 5506561 [32984,60337,-19122])))
(.split 0 3 ![123,82,217,70] 29 5 2
(.split 2 3 ![2291,2291,4581,2292] 1 79 1
(.leaf (support 81133159089937678280253790793151 9226 [27452,2870]))
(.leaf (support 81133159089937678280185071316415 775 [61380,53340])))
(.leaf (support 81133159089937678284651837296062 7 [21649]))))
(.split 3 1 ![3,2,2,4] 12 3 15
(.split 0 1 ![23,32,42,20] 2 5 1
(.leaf (support 243392590963892018973624303136191 20746 [-11179,64582]))
(.split 3 1 ![16,19,24,16] 15 5 10
(.split 0 2 ![123,82,217,70] 29 5 2
(.leaf (support 81133159089937678280253790793151 9226 [8873,53840]))
(.leaf (support 81133081718685222943917890121150 7 [35571])))
(.split 0 1 ![30,15,45,8] 22 2 4
(.split 0 2 ![56,42,97,36] 29 29 29
(.leaf (support 81133159089937678280185071316415 775 [49868,-56702]))
(.leaf (support 967423999970487579086728639 6357767 [-5161,38388,50273])))
(.split 1 2 ![56,42,97,36] 29 29 29
(.leaf (support 81133159089937678280185071906814 1 [-45063]))
(.leaf (support 81133081567569495492089243872766 17418 [-31148,-27778]))))))
(.leaf (support 81133159089937678280185071906814 1 [-45063]))))))
(.split 3 1 ![3,2,2,4] 3 3 3
(.split 0 3 ![27,14,14,20] 4 5 1
(.split 0 1 ![27,54,54,20] 1 40 1
(.split 3 1 ![3,6,6,4] 1 4 1
(.leaf (support 81133159089937678284651837263294 2311 [-8218,-25329]))
(.split 2 1 ![7,7,12,4] 3 3 3
(.leaf (support 81130605838606652218621183438271 10 [55464]))
(.split 2 0 ![63,63,108,20] 27 3 3
(.leaf (support 967423999970487647806205374 10753 [-61455,52000]))
(.split 3 1 ![44,41,66,32] 3 5 1
(.leaf (support 81133081567569495496487289785598 0 []))
(.split 2 0 ![378,189,594,40] 63 2 1
(.leaf (support 967272884243033551416634815 775 [57138,61103]))
(.leaf (support 967272884243033551416634815 775 [25124,46343])))))))
(.split 0 1 ![27,18,18,20] 108 12 120
(.split 2 1 ![63,63,108,20] 27 3 3
(.leaf (support 348453980327797439489682879 1312 [48847,26854]))
(.split 2 1 ![378,189,594,40] 63 2 1
(.leaf (support 348302864600343413967072703 0 []))
(.split 2 0 ![18,9,18,8] 9 2 5
(.leaf (support 309617238372675280376475071 4981511 [56635,64098,-2252]))
(.leaf (support 309617238372675278228991423 1442567 [9895,39196,-54004])))))
(.split 0 2 ![183,82,142,100] 5 12 1
(.split 2 1 ![18,9,18,8] 9 2 5
(.leaf (support 309541679356027859298725311 10 [49307]))
(.leaf (support 309617237219753773622145022 15361 [49525,61552])))
(.leaf (support 309541679356063042597793727 0 [])))))
(.split 0 1 ![3,2,2,0] 3 3 3
(.split 3 1 ![27,54,54,20] 1 40 1
(.leaf (support 967272884207002546784443518 23312 [40352,24243]))
(.split 3 1 ![27,27,27,20] 27 13 40
(.leaf (support 348302863447424106235989438 1582081 [51981,-37848,-31609]))
(.split 3 2 ![183,82,142,100] 5 12 1
(.leaf (support 309541679319999053689826750 6919 [41850,-3035]))
(.leaf (support 56669498689245572804031 20234 [40767,31207])))))
(.split 0 2 ![42,13,28,0] 10 3 1
(.split 3 2 ![183,82,142,100] 5 12 1
(.leaf (support 56669498653984965045694 20999 [45335,-63027]))
(.leaf (support 18890547650729387011519 10 [21575])))
(.split 0 3 ![24,9,9,4] 62 2 10
(.leaf (support 18889682396658360430015 10 [31545]))
(.leaf (support 282492934294654 0 []))))))
(.split 0 2 ![42,13,28,0] 10 3 1
(.split 0 1 ![291,134,194,164] 4 41 1
(.leaf (support 309541679319999053690417150 1 [-22381]))
(.split 0 3 ![249,80,125,164] 3 41 1
(.leaf (support 309541679319999053690417150 1 [-22381]))
(.leaf (support 18890565656331803536894 3672586 [-2306,31988,58556]))))
(.split 0 1 ![27,14,14,20] 4 5 1
(.split 2 1 ![291,134,194,164] 4 41 1
(.leaf (support 18890548776636810571711 0 []))
(.leaf (support 18889970618229829184959 10 [-21953])))
(.split 0 3 ![9,3,3,2] 10 2 4
(.leaf (support 18889682387849382505919 5898 [-5475,3058]))
(.split 0 1 ![24,9,9,4] 62 2 10
(.leaf (support 216465179779575231 16650 [13676,-24291]))
(.leaf (support 282492934294590 0 [])))))))))
(.split 0 2 ![1,0,1,0] 4 1 5
(.split 1 2 ![4,1,6,0] 4 4 4
(.split 0 2 ![1,0,2,0] 6 2 8
(.split 1 2 ![29,6,61,0] 6 5 1
(.leaf (support 2839547054736383425145098841210878 11282 [-3282,-44554]))
(.leaf (support 81133081567717069433675214209022 21 [-6898])))
(.leaf (support 81133081567569495481085538844670 68 [44826])))
(.split 1 3 ![3,1,1,16] 1 16 1
(.leaf (support 81133081567717069433675214209022 21 [-6898]))
(.split 1 3 ![6,2,2,5] 27 5 16
(.leaf (support 309541679319990259745009662 15361 [5270,45151]))
(.split 1 2 ![42,13,28,0] 10 3 1
(.split 3 2 ![42,13,28,25] 10 6 2
(.leaf (support 18890547078983341157886 10250 [64679,-55879]))
(.leaf (support 18889970618229829184959 775 [-22714,-33990])))
(.split 1 3 ![9,3,3,2] 11 2 5
(.leaf (support 216456370801651135 4260615 [-60129,-13421,29577]))
(.leaf (support 72340083214159358 58 [42849])))))))
(.split 1 3 ![3,1,1,16] 1 16 1
(.split 0 3 ![3,0,0,2] 3 2 1
(.leaf (support 309503901539922902857269246 2116 [49531,61469]))
(.split 0 1 ![26,1,1,16] 46 2 2
(.leaf (support 18890547641931016159230 89 [-41646]))
(.split 0 2 ![3,0,2,0] 1 2 1
(.leaf (support 18890547077879403626494 0 []))
(.leaf (support 3915774 0 [])))))
(.split 0 3 ![26,1,1,16] 46 2 2
(.split 1 3 ![3,1,1,4] 12 4 16
(.leaf (support 56669496956336733929470 50 [16990]))
(.split 1 3 ![9,3,3,2] 10 2 4
(.leaf (support 216456370801651198 4262145 [-61589,-57745,63794]))
(.split 1 2 ![5,1,3,0] 1 2 1
(.leaf (support 216455271290023423 2570 [-53581,59066]))
(.leaf (support 154635644351 4106 [-8173,16036])))))
(.split 0 2 ![3,0,1,0] 2 1 1
(.split 1 2 ![5,1,3,0] 1 2 1
(.leaf (support 72339533458943486 10 [-19188]))
(.leaf (support 154635644351 1049351 [62042,-7443,24940])))
(.leaf (support 44479 775 [51493,4631]))))))))
(.split 1 3 ![0,1,0,1] 1 1 1
(.split 0 2 ![3,1,1,0] 3 1 1
(.split 0 3 ![3,1,1,16] 1 16 1
(.split 2 0 ![3,13,13,16] 12 1 1
(.leaf (support 191750004347228830446517729676535743 12 [14531]))
(.split 1 3 ![0,1,0,2] 1 1 1
(.split 2 3 ![0,1,1,1] 1 1 1
(.leaf (support 191750009298988987588038830011232191 0 []))
(.leaf (support 30788727456256113998268999942581695 68 [-64204])))
(.leaf (support 25596425645961276802169992619533759 21772 [1355,1905]))))
(.split 0 3 ![6,2,2,11] 21 11 16
(.split 0 2 ![6,12,12,11] 1 10 1
(.split 2 3 ![3,13,13,16] 12 1 1
(.split 1 0 ![6,24,12,23] 12 1 1
(.leaf (support 81133314739289139341950556614079 20746 [-44254,13608]))
(.leaf (support 770756291079826287046984885905343 4529932 [12359,-54962,52452])))
(.split 1 0 ![6,24,12,23] 12 1 1
(.leaf (support 243392591568354928780938890489279 91 [-45235]))
(.leaf (support 25596425645951832069204253329106367 4063754 [63635,-634,8928]))))
(.split 1 2 ![6,24,12,23] 12 1 1
(.leaf (support 81133314739141565384962833690047 10 [-62707]))
(.leaf (support 770755053139787001666709986781119 780 [5051,34913]))))
(.split 0 3 ![6,2,2,5] 12 5 11
(.split 0 2 ![6,12,12,5] 1 10 1
(.split 3 2 ![6,12,12,11] 1 10 1
(.split 1 3 ![6,24,12,23] 12 1 1
(.leaf (support 243392591568354928780938890489279 4426 [-62391,1690]))
(.leaf (support 81133319574854067219913427133887 1036 [45287,29842])))
(.split 1 0 ![6,24,12,17] 12 1 1
(.split 0 3 ![48,31,31,79] 3 13 2
(.leaf (support 81130838859072217996448883584447 10 [-28213]))
(.leaf (support 81133314739141565384962833690047 0 [])))
(.split 1 2 ![6,24,12,23] 12 1 1
(.leaf (support 81130838859072217996448883584447 10 [-28213]))
(.split 0 3 ![84,61,43,163] 3 25 2
(.leaf (support 770755053139787001666709986781119 780 [5051,34913]))
(.leaf (support 81130838859072217996448883582399 18698 [-65405,37412]))))))
(.split 1 2 ![6,24,12,17] 12 1 1
(.split 0 2 ![6,4,4,5] 24 6 30
(.split 2 3 ![48,31,31,79] 3 13 2
(.split 0 1 ![6,14,8,11] 10 10 20
(.leaf (support 81130838859072217996448883584447 10 [-28213]))
(.leaf (support 967726234884191000071286207 17930 [-33644,-50193])))
(.leaf (support 967726234884191000071286207 1258250 [63452,-17841,34992])))
(.split 0 1 ![42,36,24,47] 36 6 6
(.split 2 1 ![6,14,8,11] 10 10 20
(.leaf (support 1123073203857592355775360447 24842 [-10043,-34495]))
(.leaf (support 967726234884191000071286207 17930 [-33644,-50193])))
(.leaf (support 309503900424200154154839999 18 [-22580]))))
(.split 0 2 ![42,36,24,47] 36 6 6
(.split 3 1 ![6,14,2,23] 1 12 1
(.split 0 1 ![42,108,24,119] 1 72 1
(.leaf (support 770752577259560857023939524732863 0 []))
(.leaf (support 1123073202704670849021027775 522 [16204,-3426])))
(.leaf (support 1123073203857592355775360447 24842 [-10043,-34495])))
(.split 0 1 ![6,14,2,17] 1 12 1
(.split 2 1 ![42,108,24,119] 1 72 1
(.leaf (support 689622861473848140950400573564863 0 []))
(.leaf (support 310675051347177092291798975 780 [-34954,57040])))
(.leaf (support 309957251641780906219466687 1100 [-56276,-24050]))))))
(.split 3 2 ![6,4,4,5] 3 6 3
(.split 1 0 ![3,2,1,1] 1 1 1
(.split 0 2 ![1,2,2,0] 1 5 3
(.split 3 2 ![6,12,12,5] 1 8 1
(.leaf (support 132227362421757033055294 20744 [26928,-23960]))
(.split 1 2 ![27,34,29,15] 10 4 2
(.leaf (support 348453979174911187974401471 4651 [62792,-44611]))
(.leaf (support 18889972351137598156223 15376 [-37796,-39179]))))
(.split 0 3 ![69,27,27,10] 19 2 1
(.split 0 2 ![333,222,222,40] 4 57 1
(.leaf (support 18889972351137598156223 15376 [-37796,-39179]))
(.leaf (support 18889682396658494647743 50 [5777])))
(.leaf (support 18889466215079750927422 0 []))))
(.split 1 3 ![6,8,4,9] 4 1 1
(.split 3 2 ![6,12,12,5] 1 8 1
(.split 1 2 ![6,16,12,9] 1 8 1
(.leaf (support 132227362421757033055294 20744 [-19579,-56683]))
(.split 0 1 ![21,22,11,21] 6 4 2
(.leaf (support 967726234884191000071253439 2431760 [-8560,48517,42458]))
(.leaf (support 283342549437232281814463 4915724 [-7451,34812,17158]))))
(.split 0 2 ![27,34,29,15] 10 4 2
(.leaf (support 348453979174911187974401471 61 [-50422]))
(.leaf (support 18890008379934617150911 147468 [-42671,31739,56816]))))
(.split 0 1 ![3,6,1,5] 1 4 1
(.split 3 2 ![6,16,12,9] 1 8 1
(.leaf (support 81130843704211006123432661222847 0 []))
(.leaf (support 81130838859071065074942129251775 5693 [54991,57592])))
(.split 3 2 ![6,16,12,9] 1 8 1
(.leaf (support 132227362421757033055294 20744 [-19579,-56683]))
(.leaf (support 207784685709118935147967 18704 [17525,-36944]))))))
(.split 0 1 ![3,4,1,3] 1 3 1
(.split 1 2 ![6,8,4,9] 4 1 1
(.split 0 3 ![9,6,3,8] 2 2 2
(.leaf (support 309655020168862850416308159 0 []))
(.leaf (support 170005735831763263989183 522 [9173,-35271])))
(.split 3 1 ![6,8,2,11] 1 6 1
(.leaf (support 1089223288402372517016151487 19466 [38034,3804]))
(.split 0 3 ![9,6,3,8] 2 2 2
(.leaf (support 309957251623766507709984703 0 []))
(.leaf (support 309957251641780906219317183 0 [])))))
(.split 1 0 ![3,2,1,1] 1 2 3
(.split 0 2 ![69,27,27,10] 19 2 1
(.split 0 2 ![12,6,6,5] 4 30 38
(.split 3 2 ![6,3,3,5] 4 4 8
(.leaf (support 18889684085508354911679 10 [47950]))
(.leaf (support 18889539407370191416767 12298 [17726,52286])))
(.leaf (support 18889538281470284574143 10 [14985])))
(.split 0 3 ![9,3,3,2] 11 2 5
(.leaf (support 72349991703719359 16650 [14506,-60805]))
(.leaf (support 283592445922494 0 []))))
(.split 1 3 ![9,6,3,8] 2 2 2
(.split 0 2 ![18,12,8,9] 4 1 1
(.leaf (support 18889684085508354911679 10 [-12294]))
(.leaf (support 18889539407370191416767 9226 [17979,10963])))
(.leaf (support 18889684120761446475199 522 [43612,-49434])))))))))
(.split 0 1 ![2,1,0,1] 2 1 1
(.split 2 3 ![3,1,1,16] 1 16 1
(.split 0 3 ![4,2,0,9] 2 7 1
(.leaf (support 22838093454195275280674622653130687 18 [57792]))
(.split 0 2 ![21,10,1,25] 27 3 3
(.leaf (support 20277294044899717168605882303 110 [17287]))
(.split 0 1 ![1,2,0,2] 1 3 2
(.leaf (support 20277294044899717168605882303 110 [17287]))
(.split 0 1 ![1,1,0,1] 1 1 3
(.leaf (support 472241370075875093047231 0 []))
(.leaf (support 1453550664214463 57 [8172]))))))
(.split 2 3 ![6,2,2,5] 27 5 16
(.split 0 3 ![21,10,1,25] 27 3 3
(.split 2 1 ![6,14,2,17] 1 12 1
(.leaf (support 20277294044899717168605882303 110 [17287]))
(.leaf (support 310561723774960257661595583 76 [11811])))
(.split 0 1 ![1,2,0,2] 1 3 2
(.split 2 1 ![6,14,2,17] 1 12 1
(.leaf (support 20277294044899717168605882303 110 [17287]))
(.leaf (support 309957251623766507709982655 0 [])))
(.split 0 1 ![1,1,0,1] 1 1 3
(.leaf (support 170009914609267376187327 28 [4589]))
(.leaf (support 1453550664214463 57 [8172])))))
(.split 2 1 ![3,4,1,3] 1 3 1
(.split 0 1 ![1,2,0,2] 1 3 2
(.split 3 1 ![6,8,2,11] 1 6 1
(.leaf (support 470253268759682379566589887 0 []))
(.split 2 3 ![9,6,3,8] 2 2 2
(.leaf (support 472241802421438985201599 0 []))
(.leaf (support 472241802421438985054143 0 []))))
(.split 0 3 ![10,4,2,7] 2 1 1
(.split 2 3 ![9,6,3,8] 2 2 2
(.leaf (support 18894187720388682770367 18 [-37678]))
(.split 0 2 ![28,28,8,25] 1 6 1
(.leaf (support 18889720149558465439679 12 [36596]))
(.leaf (support 18889539442623282980799 8975 [23214,29133]))))
(.split 0 1 ![1,1,0,1] 1 1 3
(.split 3 2 ![28,28,8,25] 1 6 1
(.leaf (support 472241370075874824562111 0 []))
(.leaf (support 18889539442623282980799 8975 [23214,29133])))
(.split 3 2 ![28,28,8,25] 1 6 1
(.leaf (support 1453550664164799 57 [8172]))
(.split 0 2 ![114,71,8,68] 43 1 1
(.leaf (support 73511144702126015 15375 [49560,-22347]))
(.leaf (support 1453550127343551 30 [-13979])))))))
(.split 1 3 ![9,6,3,8] 2 2 2
(.split 2 1 ![24,11,8,8] 15 3 3
(.split 0 2 ![34,16,8,13] 5 1 1
(.leaf (support 72349991703717311 522 [-63322,-50496]))
(.split 0 1 ![39,21,3,23] 15 1 1
(.split 0 3 ![168,72,36,121] 2 15 1
(.leaf (support 72349991703717823 12 [-46916]))
(.leaf (support 73511144702126015 16140 [35768,42818])))
(.leaf (support 291843078137791 983820 [8500,48575,17614]))))
(.split 0 2 ![5,2,1,1] 1 1 1
(.split 2 3 ![9,3,3,2] 11 2 5
(.leaf (support 283046985117119 10 [-7580]))
(.leaf (support 463906802879 0 [])))
(.leaf (support 292392833951167 522 [-49572,-15455]))))
(.split 2 3 ![24,11,8,8] 15 3 3
(.split 0 2 ![34,16,8,13] 5 1 1
(.split 1 2 ![63,42,21,31] 5 2 1
(.leaf (support 72350060423194047 4129290 [-27884,-16483,-20609]))
(.split 0 3 ![111,54,27,47] 15 5 5
(.leaf (support 73511144702125503 16650 [-44950,-47688]))
(.leaf (support 72385244258379199 0 []))))
(.split 0 3 ![39,21,3,23] 15 1 1
(.split 2 3 ![111,54,27,47] 15 5 5
(.split 0 1 ![93,93,21,77] 1 18 1
(.leaf (support 73511144702125503 16650 [-44950,-47688]))
(.leaf (support 73511144702126015 16140 [62487,-7968])))
(.leaf (support 1453550127293887 16 [-65495])))
(.leaf (support 1453550127293887 16 [-65495]))))
(.leaf (support 292397128877503 0 [])))))))
(.split 2 3 ![3,1,1,16] 1 16 1
(.split 0 3 ![3,0,0,2] 3 2 1
(.split 1 3 ![2,1,0,12] 1 11 1
(.leaf (support 1332849326953167056831 35 [-39920]))
(.split 1 2 ![11,5,1,20] 12 3 3
(.leaf (support 656745606277649643734831286185919 0 []))
(.split 1 3 ![4,2,0,5] 19 3 11
(.leaf (support 20116999844767531803902734271 0 []))
(.leaf (support 45621193009087 0 [])))))
(.split 0 2 ![26,1,1,16] 46 2 2
(.split 1 2 ![11,5,1,20] 12 3 3
(.leaf (support 20859197746198024810431 0 []))
(.leaf (support 45621193009087 0 [])))
(.leaf (support 59327 0 []))))
(.split 0 3 ![26,1,1,16] 46 2 2
(.split 2 3 ![3,1,1,4] 12 4 16
(.split 1 3 ![11,5,1,20] 12 3 3
(.leaf (support 99345162359032432347400105919 0 []))
(.leaf (support 45621193140159 49 [18543])))
(.split 2 3 ![9,3,3,2] 10 2 4
(.split 1 2 ![15,6,3,5] 3 1 1
(.leaf (support 283588150996927 30 [30141]))
(.leaf (support 291843078137791 780 [4119,-4593])))
(.split 1 2 ![5,2,1,1] 1 1 1
(.leaf (support 154635644351 10 [-692]))
(.leaf (support 189028935103 1901066 [-62966,-3048,-38940])))))
(.split 1 2 ![5,2,1,1] 1 1 1
(.leaf (support 44479 132362 [15677,59078,63190]))
(.leaf (support 42431 522 [-63102,41983])))))))
(.split 0 2 ![3,1,1,0] 3 1 1
(.split 1 2 ![0,2,1,0] 1 1 1
(.split 0 1 ![12,10,7,0] 4 3 1
(.split 0 3 ![12,31,7,21] 1 21 1
(.leaf (support 243390120535780941088019521209535 0 []))
(.leaf (support 39280644964996752219308094 1121537 [-33183,19178,-37166])))
(.split 3 0 ![3,2,1,1] 1 1 1
(.split 0 2 ![3,2,2,0] 3 3 3
(.leaf (support 132227362421757033055294 89 [3206]))
(.leaf (support 283601170072638 0 [])))
(.split 0 3 ![3,6,1,5] 1 4 1
(.split 1 3 ![12,31,7,21] 1 21 1
(.leaf (support 81130843704209853201928322811327 0 []))
(.leaf (support 348756210629819242307912895 0 [])))
(.leaf (support 132227362421757033055294 19713 [37405,-57501])))))
(.split 0 3 ![3,7,1,6] 1 6 1
(.leaf (support 586319582952372841750724767 5309190 [36826,-57239,-57716]))
(.split 0 2 ![12,10,7,0] 4 3 1
(.split 0 1 ![12,31,7,0] 1 21 1
(.leaf (support 586319582952372841750724767 774 [35236,38855]))
(.leaf (support 585573716202871930748959 4325894 [-34532,33584,-22963])))
(.split 0 1 ![3,3,1,0] 1 2 1
(.split 3 2 ![24,26,13,8] 4 5 3
(.leaf (support 18889467954575932653599 6 [49664]))
(.leaf (support 56668471875127132291231 18438 [54147,3073])))
(.split 1 3 ![9,11,3,3] 15 3 6
(.leaf (support 18889466822078956045503 0 []))
(.leaf (support 292466049679391 6 [-19336])))))))
(.split 0 3 ![2,1,0,1] 2 1 1
(.split 2 3 ![3,7,1,6] 1 6 1
(.split 0 3 ![1,2,0,2] 1 3 2
(.leaf (support 508938894987420881901330847 16171 [32339,-14001]))
(.split 0 1 ![2,4,0,1] 1 3 1
(.leaf (support 470253259536380711455957407 43 [35054]))
(.split 0 2 ![11,11,1,10] 4 1 1
(.leaf (support 18889467947978862895519 13062 [15829,57735]))
(.split 0 3 ![1,1,0,1] 1 1 3
(.leaf (support 472241298018281055068575 6 [22510]))
(.leaf (support 1453550194401695 71174 [19701,27587,-9218]))))))
(.split 2 1 ![3,3,1,0] 1 2 1
(.split 0 1 ![2,4,0,1] 1 3 1
(.leaf (support 472236758392055151985055 8491 [60831,-58323]))
(.split 0 3 ![11,11,1,10] 4 1 1
(.leaf (support 18889467947978862887327 2054 [14882,-45488]))
(.leaf (support 1453550194401695 5638 [20140,17646]))))
(.split 1 3 ![9,11,3,3] 15 3 6
(.split 0 3 ![11,11,1,10] 4 1 1
(.leaf (support 18889467387227932721183 2753030 [-59825,-42862,8896]))
(.leaf (support 1453550127284639 854022 [-18203,53346,-64293])))
(.leaf (support 292465848352927 774 [-2966,45242])))))
(.split 0 1 ![2,1,0,0] 2 1 1
(.split 2 1 ![3,5,1,0] 1 4 1
(.split 3 1 ![2,4,0,1] 1 3 1
(.leaf (support 14564351541249 46 [20481]))
(.leaf (support 45621192958351 33 [-9401])))
(.split 3 2 ![5,2,1,1] 1 1 1
(.leaf (support 476791701535 8966 [17004,-15985]))
(.leaf (support 476791701535 2163206 [30459,-63898,-45346]))))
(.leaf (support 415 2054 [7649,18247])))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,2345,1,537,537,0,0,1721,1,0,0,0,0,0,0,0,1,1179,1115,2089,1,1641,1,0,0,0,0,121,1,1211,1083,1289,1,0,0,697,1,0,0,1,1,635,619,555,507,1673,1,0,0,1337,1,1753,1,1529,1,777,1,1641,1,729,1,667,603,1,0,1,553,1,2329,761,761,89,265,1,1705,137,137,0,651,0,1195,1,0,1419,0,1,2057,1,1689,683,683,0,0,1,0,1275,0,1,1065,0,0,1,473,0,0,1,1161,747,0,715,0,1,1737,0,571,1,1449,1,1657,1,1145,1,521,1,1689,1,489,587,0,139,1,219,1,1,457,249,249,233,73,1,377,105,105,57,0,25,0,203,201,347,155,1,441,1,425,41,41,0,0,331,313,395,9,171,409,0,0,299,361,0,0,1,1,1,1,1,795,0,0,0,0,1,939,0,0,0,0,0,0,1,0,1,1595,1,1771,1,1899,0,0,0,0,1,2155,1,2235,1,0,0,0,1,0,0,0,1451,1339,2107,1835,1,2681,2489,2489,2473,2409,1,2249,2073,2073,2041,1977,2025,1801,203,201,2587,2427,1,2665,1,2649,2393,2393,1049,1049,1579,955,2619,2363,1913,2297,1785,1785,985,1625,873,873,1,1339,1,1835,1,2265,1993,1993,889,1817,1,1561,1097,1097,0,905,0,841,1,0,1323,2715,1,1545,1,1497,825,825,0,0,1,2507,1,2779,1,0,0,0,1,0,0,0,139,1,219,1,923,2681,1019,1019,1035,1947,1131,2249,1227,1227,1243,0,1259,0,1515,1513,1611,1929,1851,2665,1883,2313,1963,1963,0,0,2203,2537,2283,2377,2443,2633,0,0,2523,2601,0,0,1,1,1,1,1,2265,0,0,0,0,1,1561,0,0,0,0,0,0,1,0,1,857,1,1545,1,185,0,0,0,0,1,1001,1,809,1,0,0,0,1,0,0,0,1451,1,2107,1,1,2873,2137,2137,2121,1401,1,2761,1433,1433,1385,0,1353,0,1515,1513,2731,1467,1,2857,1,2841,1369,1369,0,0,2571,2185,2811,9,1483,2825,0,0,2171,2745,0,0,1,1,1,1,1,2793,1305,1305,0,0,1,2553,0,0,0,0,0,0,1,0,2011,2219,1,2697,1,2457,0,0,0,0,1,283,1851,2235,1,1865,0,0,1,969,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 12) 0) PascalGrowth205Case_12_0.target PascalGrowth205Case_12_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 12) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_12_0.nonnegative x hx

end PascalGrowth205Case_12_0

namespace PascalGrowth205Case_12_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,7,8,202,300,14,16,209,23,220,221,42,222,43,44,223,224,46,499,500,225,48,226,311,50,52,228,231,61,691,692,693,694,695,696,584,585,697,586,698,628,629,587,699,700,392,233,65,236,67,70,237,74,76,240,316,317,701,79,244,81,321,82,448,702,703,248,249,89,251,252,253,704,325,96,100,103,104,705,106,111,331,522,262,119,263,264,121,265,122,706,707,595,527,599,641,708,642,643,709,530,710,711,712,603,537,127,713,267,335,128,135,136,275,141,341,277,714,148,457,425,279,715,716,348,283,160,717,718,719,720,551,721,650,722,723,613,653,724,614,167,174,355,725,726,356,459,727,728,729,730,731,732,733,734,735,736,737,738,739]).map vector).toArray
def target : Form := ⟨![9621662703000000000,-5805815044500000000,-6954844816500000000,6744157489500000000], terms basis (weight [115,0,236,111,146,229,112,0,250,25,33,39,34,41,35,36,37,37,40,38,31,30,32,25,39,33,40,41,34,124,115,129,121,128,125,139,116,124,135,126,117,127,118,133,134,132,45,59,145,67,135,75,76,67,55,59,136,137,138,59,45,144,128,143,121,129,116,139,67,145,143,128,119,146,233,75,272,273,126,142,142,127,88,87,89,88,85,85,89,87,162,152,138,139,160,153,148,154,154,161,142,134,155,137,159,158,138,137,91,136,91,160,139,159,126,149,118,126,158,247,275,274,157,161,154,105,105,157,157,155,134,142,161,163,134,133,118,127,126,164,118,142,127,157,161,154,276,277,165,128,128,149,147,115,166,115,119,146,123,151])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 160 1461501637203292811846423992962736810821167648049 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 2 ![0,1,1,0] 1 1 1
(.split 0 2 ![1,0,5,0] 1 5 1
(.leaf (support 17447190138953527964757202265104062 115 [46575]))
(.leaf (support 2708078802201390076460465846 2634753 [50201,63389,8006])))
(.leaf (support 21780140951106986187117558775 4406 [-46922,58585])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,2025,1,217,217,0,0,1401,1,0,0,0,0,0,0,0,1,859,795,1769,1,1321,1,0,0,0,0,41,1,891,763,969,1,0,0,377,1,0,0,1,1,315,299,235,187,1353,1,0,0,1017,1,1433,1,1209,1,457,1,1321,1,409,1,347,283,1,0,1,233,1,2009,441,441,25,121,1,1385,57,57,0,331,0,875,1,0,1099,0,1,1737,1,1369,363,363,0,0,1,0,955,0,1,745,0,0,1,153,0,0,1,841,427,0,395,0,1,1417,0,251,1,1129,1,1337,1,825,1,201,1,1369,1,169,267,0,1,1,1,1,1,475,0,0,0,0,1,619,0,0,0,0,0,0,1,0,1,1275,1,1451,1,1579,0,0,0,0,1,1835,1,1915,1,0,0,0,1,0,0,0,1131,1019,1787,1515,1,2361,2169,2169,2153,2089,1,1929,1753,1753,1721,1657,1705,1481,91,89,2267,2107,1,2345,1,2329,2073,2073,729,729,1259,635,2299,2043,1593,1977,1465,1465,665,1305,553,553,1,1019,1,1515,1,1945,1673,1673,569,1497,1,1241,777,777,0,585,0,521,1,0,1003,2395,1,1225,1,1177,505,505,0,0,1,2187,1,2459,1,0,0,0,1,0,0,0,59,1,107,1,603,2361,699,699,715,1627,811,1929,907,907,923,0,939,0,1195,1193,1291,1609,1531,2345,1563,1993,1643,1643,0,0,1883,2217,1963,2057,2123,2313,0,0,2203,2281,0,0,1,1,1,1,1,1945,0,0,0,0,1,1241,0,0,0,0,0,0,1,0,1,537,1,1225,1,73,0,0,0,0,1,681,1,489,1,0,0,0,1,0,0,0,1131,1,1787,1,1,2553,1817,1817,1801,1081,1,2441,1113,1113,1065,0,1033,0,1195,1193,2411,1147,1,2537,1,2521,1049,1049,0,0,2251,1865,2491,9,1163,2505,0,0,1851,2425,0,0,1,1,1,1,1,2473,985,985,0,0,1,2233,0,0,0,0,0,0,1,0,1691,1899,1,2377,1,2137,0,0,0,0,1,139,1531,1915,1,1545,0,0,1,649,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 12) 1) PascalGrowth205Case_12_1.target PascalGrowth205Case_12_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 12) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_12_1.nonnegative x hx

end PascalGrowth205Case_12_1

namespace PascalGrowth205Case_12_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [0,7,8,202,300,209,23,220,221,42,222,43,44,223,224,46,499,500,225,48,226,311,50,52,228,231,61,692,693,694,695,584,585,628,587,233,65,236,67,237,74,76,240,316,244,81,321,82,448,702,703,248,249,89,251,252,253,704,325,96,100,103,104,522,262,119,263,264,121,265,122,527,599,641,708,603,537,267,128,135,136,275,341,277,148,457,279,283,160,650,613,614,167,728,729,730,731,732,733,734,735,736,737,738,739]).map vector).toArray
def target : Form := ⟨![19063574490000000000,5268053424000000000,-2585995377000000000,11862204594000000000], terms basis (weight [170,0,236,167,189,0,252,25,33,39,34,41,35,36,37,37,40,38,31,30,32,25,39,33,40,41,34,170,180,176,179,183,171,172,173,45,59,188,67,75,76,67,55,59,59,45,187,179,186,176,180,171,183,67,188,186,179,174,189,240,75,278,279,88,87,89,88,85,85,89,87,183,198,195,191,197,196,91,91,198,183,197,192,173,196,195,280,105,105,199,173,200,173,201,179,179,192,190,170,202,170,174,189,178,194])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 105 40564353915530181304556492235601 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 2 ![0,1,1,0] 1 1 1
(.leaf (support 14975202609444702 57 [-34410]))
(.leaf (support 2406806122920443 287 [33186,37282])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1417,1,185,185,0,0,1097,1,0,0,0,0,0,0,0,1,667,619,1257,1,1017,1,0,0,0,0,41,1,699,587,729,1,0,0,345,1,0,0,1,1,283,267,203,155,1049,1,0,0,777,1,1129,1,969,1,425,1,1017,1,377,1,315,251,1,0,1,201,1,1401,409,409,25,89,1,1081,57,57,0,299,0,683,1,0,859,0,1,1241,1,1065,331,331,0,0,1,0,715,0,1,569,0,0,1,121,0,0,1,649,395,0,363,0,1,1113,0,219,1,889,1,1033,1,633,1,169,1,1065,1,137,235,0,1,779,1,1163,1,1385,1209,1209,505,1145,1,1001,601,601,0,521,0,473,1,0,763,1515,1,985,1,937,457,457,0,0,1,1451,1,1579,1,0,0,0,1,0,0,0,1,1,1,1,1,1385,0,0,0,0,1,1001,0,0,0,0,0,0,1,0,1,489,1,985,1,73,0,0,0,0,1,553,1,441,1,0,0,0,1,0,0,0,891,1,1275,1,1,1673,1305,1305,1289,841,1,1561,873,873,825,0,793,0,955,953,1531,907,1,1657,1,1641,809,809,0,0,1483,1337,1611,9,923,1625,0,0,1323,1545,0,0,1,1,1,1,1,1593,745,745,0,0,1,1465,0,0,0,0,0,0,1,0,1227,1355,1,1497,1,1433,0,0,0,0,1,107,1179,1371,1,1193,0,0,1,537,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 12) 2) PascalGrowth205Case_12_2.target PascalGrowth205Case_12_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 12) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_12_2.nonnegative x hx

end PascalGrowth205Case_12_2

namespace PascalGrowth205Case_12_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [7,8,202,209,23,220,221,42,222,43,44,223,224,46,499,500,225,48,226,311,50,52,228,231,61,628,233,65,67,237,74,76,240,316,244,81,321,448,89,252,100,522,262,119,263,264,121,265,122,641,708,537,267,128,148,457,283,160,650,614,728,734]).map vector).toArray
def target : Form := ⟨![21051964890000000000,18518906724000000000,4592091423000000000,15421817094000000000], terms basis (weight [0,236,167,0,253,25,33,39,34,41,35,36,37,37,40,38,31,30,32,25,39,33,40,41,34,205,45,59,67,75,76,67,55,59,59,45,209,208,67,208,75,88,87,89,88,85,85,89,87,211,210,212,91,91,212,211,105,105,213,214,215,216])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 62 4381589777014737104 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 2097111 0 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,921,1,153,153,0,0,745,1,0,0,0,0,0,0,0,1,507,459,857,1,665,1,0,0,0,0,25,1,539,443,569,1,0,0,313,1,0,0,1,1,251,235,171,123,697,1,0,0,601,1,777,1,649,1,393,1,665,1,345,1,283,219,1,0,1,169,1,905,377,377,9,57,1,729,41,41,0,267,0,523,1,0,619,0,1,841,1,713,299,299,0,0,1,0,555,0,1,425,0,0,1,89,0,0,1,489,363,0,331,0,1,761,0,187,1,633,1,681,1,473,1,137,1,713,1,105,203,0,1,1,1,1,1,985,585,585,0,0,1,953,0,0,0,0,0,0,1,0,827,875,1,969,1,937,0,0,0,0,1,75,795,891,1,809,0,0,1,409,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 12) 3) PascalGrowth205Case_12_3.target PascalGrowth205Case_12_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 12) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_12_3.nonnegative x hx

end PascalGrowth205Case_12_3

namespace PascalGrowth205Case_13_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,2089,345,345,0,0,1,1529,0,0,0,0,0,0,1,0,971,1003,1,1913,1,1481,0,0,0,0,1,153,955,1019,1,1161,0,0,1,569,0,0,1,1,475,491,331,363,1,1497,0,0,1,1177,1,1545,1,1401,1,633,1,1481,1,601,459,507,0,0,585,329,1,1,1,1,1,1,1,1,1,1,555,443,1211,939,1,0,0,0,1,1,1,1,427,427,1515,1515,201,0,0,0,1,1113,1851,1851,1,409,2075,2075,1369,985,0,0,0,0,1,1,539,315,1,1,1,1,1,1049,617,377,1,1,1,393,523,0,0,0,203,153,1,1,1,1,1,1,1,1,1,1,89,11,41,171,139,137,0,0,1,1,1,1,105,105,0,0,267,233,0,0,27,297,0,0,187,281,0,0,1,0,1,153,1,651,1147,1147,1995,1307,1,763,1323,1323,0,1387,0,1451,1,0,1785,0,1,1563,1,1627,2027,2027,0,0,1,0,2137,0,1,2155,0,0,1,2251,0,0,0,0,1947,1675,1,1,1,1,1,1,1,1,1,1,1881,1817,1865,1657,139,137,0,0,1,1,1,1,2169,2169,921,921,1419,859,0,0,1769,2057,1593,1593,889,1465,745,745,1,0,1,1675,1,1,1,1,841,1705,1,1,1065,1065,0,793,0,697,1,0,0,0,1,1,1,1,713,713,0,0,1,0,57,0,1,1259,0,0,1,1963,0,0,0,1177,203,2201,731,1,779,779,827,1691,907,1,1035,1035,1083,1835,1099,2219,1323,1321,0,1641,1579,1,1611,1,1723,1723,0,0,2011,2265,0,2105,2123,2345,0,0,2235,2329,0,0,1,1177,1,2201,1,1,1803,1803,2283,2187,1,1,1899,1899,0,2299,0,2379,1,0,1129,681,1,1,1,1,2363,2363,0,0,1,809,1241,665,1,75,0,0,1,219,0,0,0,0,1947,1337,1,1,1,1,1,1,1,1,1,1,1273,11,1225,1355,1323,1321,0,0,1,1,1,1,1289,1289,0,0,2315,1977,0,0,1195,2409,0,0,1931,2393,0,0,1,0,1,1337,1,1,1,1,251,123,1,1,139,139,0,1387,0,2043,1,0,0,0,1,1,1,1,1435,1435,0,0,1,0,1755,0,1,1737,0,0,1,873,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 13) 0) PascalGrowth205Case_10_0.target PascalGrowth205Case_10_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 13) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_10_0.nonnegative x hx

end PascalGrowth205Case_13_0

namespace PascalGrowth205Case_13_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,1929,185,185,0,0,1,1369,0,0,0,0,0,0,1,0,811,843,1,1753,1,1321,0,0,0,0,1,89,795,859,1,1001,0,0,1,409,0,0,1,1,315,331,171,203,1,1337,0,0,1,1017,1,1385,1,1241,1,473,1,1321,1,441,299,347,0,0,425,169,1,1,1,1,1,1,1,1,1,1,395,283,1051,779,1,0,0,0,1,1,1,1,267,267,1355,1355,105,0,0,0,1,953,1691,1691,1,249,1915,1915,1209,825,0,0,0,0,1,1,379,155,1,1,1,1,1,889,457,217,1,1,1,233,363,0,1,0,1,89,1,491,987,987,1835,1147,1,603,1163,1163,0,1227,0,1291,1,0,1625,0,1,1403,1,1467,1867,1867,0,0,1,0,1977,0,1,1995,0,0,1,2091,0,0,0,0,1787,1515,1,1,1,1,1,1,1,1,1,1,1721,1657,1705,1497,75,73,0,0,1,1,1,1,2009,2009,761,761,1259,699,0,0,1609,1897,1433,1433,729,1305,585,585,1,0,1,1515,1,1,1,1,681,1545,1,1,905,905,0,633,0,537,1,0,0,0,1,1,1,1,553,553,0,0,1,0,25,0,1,1099,0,0,1,1803,0,0,0,1017,107,2041,571,1,619,619,667,1531,747,1,875,875,923,1675,939,2059,1163,1161,0,1481,1419,1,1451,1,1563,1563,0,0,1851,2105,0,1945,1963,2185,0,0,2075,2169,0,0,1,1017,1,2041,1,1,1643,1643,2123,2027,1,1,1739,1739,0,2139,0,2219,1,0,969,521,1,1,1,1,2203,2203,0,0,1,649,1081,505,1,43,0,0,1,123,0,0,0,0,1787,1177,1,1,1,1,1,1,1,1,1,1,1113,11,1065,1195,1163,1161,0,0,1,1,1,1,1129,1129,0,0,2155,1817,0,0,1035,2249,0,0,1771,2233,0,0,1,0,1,1177,1,1,1,1,139,59,1,1,75,75,0,1227,0,1883,1,0,0,0,1,1,1,1,1275,1275,0,0,1,0,1595,0,1,1577,0,0,1,713,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 13) 1) PascalGrowth205Case_10_1.target PascalGrowth205Case_10_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 13) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_10_1.nonnegative x hx

end PascalGrowth205Case_13_1

namespace PascalGrowth205Case_13_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,1337,185,185,0,0,1,1081,0,0,0,0,0,0,1,0,651,683,1,1225,1,1033,0,0,0,0,1,89,635,699,1,777,0,0,1,409,0,0,1,1,315,331,171,203,1,1049,0,0,1,793,1,1097,1,1001,1,473,1,1033,1,441,299,347,0,0,425,169,1,1,1,1,1,1,1,1,1,1,395,283,827,619,1,0,0,0,1,1,1,1,267,267,1067,1067,105,0,0,0,1,745,1195,1195,1,249,1323,1323,969,665,0,0,0,0,1,1,379,155,1,1,1,1,1,713,457,217,1,1,1,233,363,0,1,0,1,1115,1,1,1,1,585,1129,1,1,729,729,0,553,0,521,1,0,0,0,1,1,1,1,537,537,0,0,1,0,25,0,1,875,0,0,1,1275,0,0,1,793,1,1369,1,1,1179,1179,1387,1355,1,1,1211,1211,0,1403,0,1451,1,0,761,505,1,1,1,1,1435,1435,0,0,1,569,857,489,1,43,0,0,1,123,0,0,0,0,1259,937,1,1,1,1,1,1,1,1,1,1,889,11,841,955,923,921,0,0,1,1,1,1,905,905,0,0,1419,1289,0,0,811,1481,0,0,1243,1465,0,0,1,0,1,937,1,1,1,1,139,59,1,1,75,75,0,987,0,1307,1,0,0,0,1,1,1,1,1019,1019,0,0,1,0,1163,0,1,1145,0,0,1,601,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 13) 2) PascalGrowth205Case_10_2.target PascalGrowth205Case_10_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 13) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_10_2.nonnegative x hx

end PascalGrowth205Case_13_2

namespace PascalGrowth205Case_13_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,873,121,121,0,0,1,745,0,0,0,0,0,0,1,0,475,507,1,825,1,697,0,0,0,0,1,41,459,523,1,569,0,0,1,345,0,0,1,1,251,267,107,139,1,713,0,0,1,585,1,761,1,665,1,409,1,697,1,377,235,283,0,0,361,105,1,1,1,1,1,1,1,1,1,1,331,219,603,443,1,0,0,0,1,1,1,1,203,203,731,731,57,0,0,0,1,553,811,811,1,185,859,859,633,489,0,0,0,0,1,1,315,91,1,1,1,1,1,537,393,153,1,1,1,169,299,0,1,0,1,617,1,1,1,1,75,11,1,1,27,27,0,651,0,843,1,0,0,0,1,1,1,1,683,683,0,0,1,0,795,0,1,777,0,0,1,425,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 13) 3) PascalGrowth205Case_10_3.target PascalGrowth205Case_10_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 13) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_10_3.nonnegative x hx

end PascalGrowth205Case_13_3

namespace PascalGrowth205Case_14_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [681,740,198,199,7,201,8,12,13,682,300,14,370,371,18,207,208,465,22,303,26,217,218,741,684,742,687,688,41,221,42,222,43,44,45,224,46,577,500,47,48,226,441,50,52,55,231,61,743,744,745,693,746,696,584,585,747,748,511,628,629,516,699,749,392,233,65,235,236,71,72,74,76,240,317,444,750,242,244,81,321,322,245,246,703,751,248,249,251,90,94,95,704,325,96,403,404,99,105,752,592,112,331,753,754,593,262,119,120,264,121,265,122,755,707,524,525,526,675,708,642,643,709,531,756,711,757,603,538,539,266,758,267,335,128,132,137,274,275,480,341,144,147,759,606,347,760,716,348,280,761,283,160,762,719,763,550,721,650,677,764,723,554,653,765,289,290,175,355,766,726,356,293,767,768,769,770,731,771,772,773,774,736,737,775,776,777]).map vector).toArray
def target : Form := ⟨![-8773513867095000000,-5711256757800000000,-9096572925660000000,5132650255950000000], terms basis (weight [15,9,5,8,236,7,0,12,1,46,14,265,13,6,5,2,4,248,0,92,3,17,248,12,92,19,46,81,25,39,33,41,34,35,36,37,37,40,38,31,32,30,25,33,39,40,34,41,52,42,48,60,58,54,79,71,52,56,66,57,43,44,64,65,63,59,45,67,80,75,66,76,55,67,68,59,69,70,45,59,78,77,58,58,60,48,71,79,80,67,58,77,46,81,222,285,82,75,74,56,44,74,43,82,50,88,89,87,88,85,85,87,89,106,95,70,103,71,96,104,97,97,90,74,65,98,69,102,101,74,70,69,91,68,91,66,71,103,102,56,92,94,101,56,44,246,100,90,97,66,94,105,105,100,98,65,74,104,97,286,65,64,44,57,52,44,56,74,57,100,104,107,108,106,52,58,58,92,82,109,42,42,46,81,110,50,94])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 187 196159429222270086266383295479627464380560498417404182191 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 2 ![0,1,1,0] 1 1 1
(.split 0 2 ![1,0,5,0] 1 5 1
(.split 1 2 ![0,1,2,0] 1 1 1
(.leaf (support 539035036336771533477590132260805339854911 106 [-16910]))
(.leaf (support 507547292437382078962882492758046783 19 [-32626])))
(.split 0 2 ![1,0,1,0] 4 1 5
(.split 0 2 ![1,0,2,0] 6 2 8
(.leaf (support 173942218038541585612541677405550655 25109 [38647,62818]))
(.split 0 1 ![1,1,2,0] 1 1 1
(.leaf (support 173942059580913181628751459024713791 14867 [14130,40353]))
(.leaf (support 94393985807845627947697649727 23317 [61985,35099]))))
(.split 0 1 ![3,1,1,0] 3 1 1
(.split 2 1 ![1,1,2,0] 1 1 1
(.split 0 1 ![3,2,2,0] 3 3 3
(.leaf (support 5262378536027660737079941183 90 [-54766]))
(.leaf (support 151115944047882295842879 30 [-38250])))
(.leaf (support 151116808457536311146623 2099464 [53592,10785,-31253])))
(.split 0 3 ![3,0,0,2] 3 2 1
(.leaf (support 151116808456986488240383 2577 [-30352,53756]))
(.split 0 2 ![3,0,2,0] 1 2 1
(.leaf (support 216314027238832191 78 [-32548]))
(.leaf (support 342079 21 [9016])))))))
(.split 0 1 ![2,1,0,0] 2 1 1
(.split 0 3 ![6,3,0,4] 3 4 1
(.split 1 3 ![0,2,0,1] 2 1 1
(.split 0 1 ![6,19,0,12] 1 8 1
(.leaf (support 3894228532522120757459154475417711 19461 [-33706,24200]))
(.leaf (support 310618378868098850158020735 2898 [29576,-11523])))
(.split 1 2 ![0,2,1,0] 1 1 1
(.split 0 3 ![6,19,0,12] 1 8 1
(.leaf (support 3894228532522120757459154475417711 19461 [-33706,24200]))
(.leaf (support 313036229498565772173115423 13318 [1677,59775])))
(.split 0 2 ![30,33,9,20] 5 9 1
(.leaf (support 317871933209457814029729807 19461 [21907,33237]))
(.leaf (support 75557864156920859852901 17928 [-49333,37632])))))
(.split 0 2 ![6,7,4,0] 3 4 1
(.split 1 2 ![0,2,1,0] 1 1 1
(.leaf (support 313036229498565772173115423 13318 [1677,59775]))
(.split 3 2 ![30,33,9,20] 5 9 1
(.leaf (support 2342294001738854535528463 21509 [23632,49157]))
(.leaf (support 431006536433735 516 [-60704,33904]))))
(.leaf (support 4396024856579 11523 [11160,-56913]))))
(.split 0 2 ![3,1,1,0] 3 1 1
(.split 1 2 ![2,2,1,0] 3 3 3
(.split 0 2 ![3,2,2,0] 3 3 3
(.leaf (support 310618378868107646251042847 12333 [47569,4821]))
(.leaf (support 151115727600771796052095 2344 [39520,35043])))
(.split 1 3 ![6,3,0,4] 3 4 1
(.leaf (support 151115727600771796052095 8200 [47016,7446]))
(.leaf (support 96661929999 5 [17830]))))
(.split 1 3 ![6,3,0,4] 3 4 1
(.leaf (support 4750335 16 [19015]))
(.leaf (support 2095 773 [19742,-41967]))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,537,1,2441,1,761,761,297,105,1769,1,137,137,635,0,1163,0,0,1,0,1435,2153,1,1737,1,651,651,0,0,0,1,0,1275,1065,1,0,0,457,1,0,0,1145,1,0,731,0,715,1801,1,555,0,1465,1,1721,1,1113,1,521,1,1737,1,489,1,0,587,1,1,1,1,1,2425,505,505,0,0,1,1753,0,0,0,0,0,0,1,0,1083,1179,1,2121,1,1689,0,0,0,0,1,73,1051,1211,1,1257,0,0,1,681,0,0,1,1,603,619,475,539,1,1705,0,0,1,1305,1,1785,1,1561,1,745,1,1689,1,697,571,667,1,139,1,251,1,329,265,265,41,233,1,217,89,89,0,57,0,25,1,0,123,379,1,201,1,169,9,9,0,0,1,347,1,411,1,0,0,0,1,0,0,0,1,139,1,251,1,907,1003,1003,1995,1019,1,1131,1195,1195,0,1227,0,1243,1,0,1977,1627,1,1899,1,1947,2011,2011,0,0,1,2299,1,2347,1,0,0,0,1,0,0,0,1307,1467,1867,2203,1,2633,2585,2585,2489,2569,1,2169,2137,2137,2025,2105,1849,2089,1,0,2507,2683,1,2553,1,2537,2473,2473,1033,1033,923,1595,2459,2715,1,1913,1833,1833,1,953,857,857,1,1467,1,2203,1,2265,2217,2217,1385,2185,1,1545,1417,1417,0,1401,0,1369,1,0,1451,2827,1,1529,1,1497,1353,1353,0,0,1,2651,1,2907,1,0,0,0,1,0,0,0,1,1,1,1,779,2793,0,0,0,0,939,2393,0,0,0,0,0,0,1515,1513,1579,2073,1819,2777,1931,2377,0,0,0,0,2235,2665,2331,2553,2523,2729,0,0,2619,2697,0,0,1,1,1,1,1,2409,0,0,0,0,1,1657,0,0,0,0,0,0,187,185,841,1337,1,1673,1,441,0,0,0,0,985,1609,793,1529,155,425,0,0,315,393,0,0,1307,1,1867,1,1,2985,2041,2041,1881,889,1,2857,1097,1097,873,0,809,0,1515,1513,2811,1323,1,2969,1,2937,825,825,0,0,2603,2313,2891,201,1483,2921,0,0,2251,2841,0,0,1,1,1,1,1,2953,1289,1289,0,0,1,2761,0,0,0,0,0,0,187,185,2283,2059,1,2873,1,2745,0,0,0,0,283,361,2331,1899,1961,2361,0,0,969,1641,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 14) 0) PascalGrowth205Case_14_0.target PascalGrowth205Case_14_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 14) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_14_0.nonnegative x hx

end PascalGrowth205Case_14_0

namespace PascalGrowth205Case_14_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [7,8,13,682,14,370,207,465,22,303,218,684,687,688,41,221,42,222,43,44,45,224,46,577,500,47,48,226,441,50,52,55,231,61,743,744,745,693,746,696,584,585,747,748,511,628,629,516,699,749,392,233,65,235,236,71,72,74,76,240,317,444,750,242,244,81,321,322,245,246,703,751,248,249,251,90,94,95,704,325,96,403,404,99,105,752,592,112,331,753,754,593,262,119,120,264,121,265,122,755,707,524,525,526,675,708,642,643,709,531,756,711,757,603,538,539,266,758,267,335,128,132,137,274,275,480,341,144,147,759,606,347,760,716,348,280,761,283,160,762,719,763,550,721,650,677,764,723,554,653,765,289,290,175,355,766,726,356,293,767,768,769,770,731,771,772,773,774,736,737,775,776,777]).map vector).toArray
def target : Form := ⟨![9141452223000000000,-6568003342500000000,-7315430719500000000,3041332947000000000], terms basis (weight [236,0,111,119,259,115,112,250,0,149,250,149,119,146,25,39,33,41,34,35,36,37,37,40,38,31,32,30,25,33,39,40,34,41,124,115,121,129,128,125,116,139,124,126,135,127,117,118,133,134,132,59,45,67,145,75,135,76,55,67,136,59,137,138,45,59,144,143,128,128,129,121,139,116,145,67,128,143,119,146,233,287,147,75,142,126,118,142,117,147,123,88,89,87,88,85,85,87,89,162,152,138,160,139,153,161,154,154,148,142,134,155,137,159,158,142,138,137,91,136,91,135,139,160,159,126,149,151,158,126,118,247,157,148,154,135,151,105,105,157,155,134,142,161,154,288,134,133,118,127,124,118,126,142,127,157,161,163,164,162,124,128,128,149,147,165,115,115,119,146,166,123,151])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 173 11972621412492070694969683561988980980258819483483832 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 2 ![0,1,1,0] 1 1 1
(.split 0 2 ![1,0,5,0] 1 5 1
(.leaf (support 34234592894787509863059456439946565339 94 [-56323]))
(.leaf (support 10618002481737630513328515962843 12345 [18974,25328])))
(.leaf (support 131756492497958113612195973455389 2761474 [22467,-477,28810])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,313,1,2217,1,537,537,137,25,1545,1,41,41,411,0,939,0,0,1,0,1211,1929,1,1513,1,427,427,0,0,0,1,0,1051,841,1,0,0,233,1,0,0,921,1,0,507,0,491,1577,1,331,0,1241,1,1497,1,889,1,297,1,1513,1,265,1,0,363,1,1,1,1,1,2201,281,281,0,0,1,1529,0,0,0,0,0,0,1,0,859,955,1,1897,1,1465,0,0,0,0,1,9,827,987,1,1033,0,0,1,457,0,0,1,1,379,395,251,315,1,1481,0,0,1,1081,1,1561,1,1337,1,521,1,1465,1,473,347,443,1,43,1,107,1,683,779,779,1771,795,1,907,971,971,0,1003,0,1019,1,0,1753,1403,1,1675,1,1723,1787,1787,0,0,1,2075,1,2123,1,0,0,0,1,0,0,0,1083,1243,1643,1979,1,2409,2361,2361,2265,2345,1,1945,1913,1913,1801,1881,1625,1865,1,0,2283,2459,1,2329,1,2313,2249,2249,809,809,699,1371,2235,2491,1,1689,1609,1609,1,729,633,633,1,1243,1,1979,1,2041,1993,1993,1161,1961,1,1321,1193,1193,0,1177,0,1145,1,0,1227,2603,1,1305,1,1273,1129,1129,0,0,1,2427,1,2683,1,0,0,0,1,0,0,0,1,1,1,1,555,2569,0,0,0,0,715,2169,0,0,0,0,0,0,1291,1289,1355,1849,1595,2553,1707,2153,0,0,0,0,2011,2441,2107,2329,2299,2505,0,0,2395,2473,0,0,1,1,1,1,1,2185,0,0,0,0,1,1433,0,0,0,0,0,0,75,73,617,1113,1,1449,1,217,0,0,0,0,761,1385,569,1305,59,201,0,0,155,185,0,0,1083,1,1643,1,1,2761,1817,1817,1657,665,1,2633,873,873,649,0,585,0,1291,1289,2587,1099,1,2745,1,2713,601,601,0,0,2379,2089,2667,89,1259,2697,0,0,2027,2617,0,0,1,1,1,1,1,2729,1065,1065,0,0,1,2537,0,0,0,0,0,0,75,73,2059,1835,1,2649,1,2521,0,0,0,0,123,169,2107,1675,1737,2137,0,0,745,1417,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 14) 1) PascalGrowth205Case_14_1.target PascalGrowth205Case_14_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 14) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_14_1.nonnegative x hx

end PascalGrowth205Case_14_1

namespace PascalGrowth205Case_14_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [7,8,13,682,14,370,465,22,303,218,684,687,688,41,221,42,222,43,44,45,224,46,577,500,47,48,226,441,50,52,55,231,61,744,745,693,746,584,585,629,516,233,65,235,236,71,74,76,240,444,244,81,321,322,245,246,703,751,248,249,251,90,94,95,704,325,96,403,404,99,592,331,753,754,593,262,119,120,264,121,265,122,525,526,675,709,603,538,267,128,137,274,275,341,144,147,606,347,716,761,283,160,554,289,356,293,769,770,731,771,772,773,774,736,737,775,776,777]).map vector).toArray
def target : Form := ⟨![17606646090000000000,-4393679376000000000,-3283340577000000000,5122769829000000000], terms basis (weight [236,0,167,174,263,170,252,0,192,252,192,174,189,25,39,33,41,34,35,36,37,37,40,38,31,32,30,25,33,39,40,34,41,170,176,180,179,171,183,172,173,59,45,67,188,75,76,55,67,59,45,59,187,186,179,179,180,176,183,171,188,67,179,186,174,189,240,289,190,75,173,172,190,178,88,89,87,88,85,85,87,89,198,183,195,191,197,196,91,91,183,198,197,192,194,196,173,195,191,194,105,105,173,173,199,200,179,179,192,190,201,170,170,174,189,202,178,194])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 118 332303192582895687144541760596270968 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 2 ![0,1,1,0] 1 1 1
(.leaf (support 58987848886200948699 70 [-34410]))
(.leaf (support 1162580576658415135 38 [-58246])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,297,1,1625,1,521,521,121,25,1273,1,41,41,395,0,763,0,0,1,0,987,1433,1,1241,1,411,411,0,0,0,1,0,827,681,1,0,0,217,1,0,0,745,1,0,491,0,475,1305,1,315,0,1017,1,1225,1,729,1,281,1,1241,1,249,1,0,347,1,1,1,1,1,1609,265,265,0,0,1,1257,0,0,0,0,0,0,1,0,699,779,1,1417,1,1193,0,0,0,0,1,9,667,795,1,809,0,0,1,441,0,0,1,1,363,379,235,299,1,1209,0,0,1,857,1,1289,1,1113,1,505,1,1193,1,457,331,427,1,1019,1,1467,1,1513,1481,1481,937,1449,1,1097,969,969,0,953,0,921,1,0,1003,1723,1,1081,1,1049,905,905,0,0,1,1659,1,1803,1,0,0,0,1,0,0,0,1,1,1,1,1,1593,0,0,0,0,1,1161,0,0,0,0,0,0,75,73,585,889,1,1177,1,201,0,0,0,0,649,1129,537,1081,59,185,0,0,139,169,0,0,859,1,1323,1,1,1881,1385,1385,1337,617,1,1753,713,713,601,0,553,0,1067,1065,1707,875,1,1865,1,1833,569,569,0,0,1643,1545,1787,89,1035,1817,0,0,1499,1737,0,0,1,1,1,1,1,1849,841,841,0,0,1,1689,0,0,0,0,0,0,75,73,1531,1403,1,1769,1,1673,0,0,0,0,107,153,1563,1355,1369,1577,0,0,633,1145,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 14) 2) PascalGrowth205Case_14_2.target PascalGrowth205Case_14_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 14) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_14_2.nonnegative x hx

end PascalGrowth205Case_14_2

namespace PascalGrowth205Case_14_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
def basis : Array IVec := ((coordinate [7,8,13,14,465,22,218,41,221,42,222,43,44,45,224,46,577,500,47,48,226,441,50,52,55,231,61,629,233,65,235,71,74,76,240,444,244,81,321,322,90,95,99,331,593,262,119,120,264,121,265,122,675,709,538,267,128,147,347,716,283,160,356,293,772,775]).map vector).toArray
def target : Form := ⟨![18737644890000000000,-660693276000000000,3586731423000000000,6187354329000000000], terms basis (weight [236,0,167,264,253,0,253,25,39,33,41,34,35,36,37,37,40,38,31,32,30,25,33,39,40,34,41,205,59,45,67,75,76,55,67,59,45,59,209,208,67,208,75,205,88,89,87,88,85,85,87,89,211,210,212,91,91,212,211,210,105,105,213,214,215,216])⟩
def support (signs gaps : ℕ) (values : List ℤ) :=
  signedSlopes 66 70217920594433876824 signs gaps values
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (support 8388443 24 [-35537]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,201,1,985,1,425,425,89,25,793,1,41,41,299,0,539,0,0,1,0,651,905,1,761,1,315,315,0,0,0,1,0,603,473,1,0,0,121,1,0,0,521,1,0,395,0,379,825,1,219,0,665,1,745,1,505,1,185,1,761,1,153,1,0,251,1,1,1,1,1,969,169,169,0,0,1,777,0,0,0,0,0,0,1,0,491,555,1,889,1,713,0,0,0,0,1,9,459,571,1,585,0,0,1,345,0,0,1,1,267,283,139,203,1,729,0,0,1,633,1,809,1,681,1,409,1,713,1,361,235,331,1,1,1,1,1,1049,617,617,0,0,1,1017,0,0,0,0,0,0,59,57,923,875,1,1033,1,1001,0,0,0,0,75,105,939,843,857,953,0,0,441,697,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 14) 3) PascalGrowth205Case_14_3.target PascalGrowth205Case_14_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 14) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_14_3.nonnegative x hx

end PascalGrowth205Case_14_3

namespace PascalGrowth205Case_15_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,2137,585,585,0,0,1,1625,0,0,0,0,0,0,1,0,1275,1307,1,2041,1,1593,0,0,0,0,1,9,1259,1323,1,1337,0,0,1,681,0,0,1,1,635,651,571,603,1,1609,0,0,1,1353,1,1641,1,1385,1,713,1,1593,1,697,619,667,0,0,425,569,1,1,1,1,1,1,1,1,1,1,507,555,795,1163,0,1,0,0,1,1,1,1,491,491,1579,1579,0,201,0,0,985,1,1691,1691,473,1,2123,2123,857,1289,0,0,0,0,1,1,411,539,1,1,1,1,889,1,441,729,1,1,457,1,0,523,1,0,1,9,1,27,59,59,251,75,1,43,91,91,0,107,0,123,1,0,185,0,1,139,1,171,267,267,0,0,1,0,297,0,1,315,0,0,1,347,0,0,1,0,1,9,1,1131,1179,1179,1899,1195,1,1147,1211,1211,0,1227,0,1243,1,0,1849,0,1,1803,1,1835,1915,1915,0,0,1,0,2169,0,1,2187,0,0,1,2219,0,0,0,0,1739,2027,1,1,1,1,1,1,1,1,1,1,1865,1977,1705,1945,1,0,0,0,1,1,1,1,2297,2297,1049,1049,875,0,0,0,1,1785,1673,1673,1,921,761,761,0,0,937,2027,1,1,1,1,1,1,1,1,1,1,217,1449,971,1417,1,0,0,0,1,1,1,1,1513,1513,0,0,1,0,0,0,1,843,1003,1003,1,1755,0,0,1,1353,1,2377,747,1,1435,1435,1547,2059,1035,1,1467,1467,0,2075,0,2395,1211,1209,0,1929,1659,1,1819,1,2091,2091,0,0,1771,2313,0,2281,2155,2265,0,0,2203,2249,0,0,1,1353,1,2377,1,1,1963,1963,2331,2347,1,1,1995,1995,0,2363,0,2443,91,89,1065,1401,1017,1,155,1,2427,2427,0,0,905,1529,825,1497,283,393,0,0,331,377,0,0,0,0,1739,1369,1,1,1,1,1,1,1,1,1,1,1081,107,809,1483,1211,1209,0,0,1,1,1,1,1097,1097,0,0,2235,1881,0,0,779,2457,0,0,1723,2409,0,0,0,0,937,1369,1,1,1,1,1,1,1,1,1,1,0,1227,0,2011,91,89,0,0,1,1,1,1,1115,1115,0,0,363,233,0,0,1,2105,0,0,953,1561,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 15) 0) PascalGrowth205Case_4_0.target PascalGrowth205Case_4_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 15) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_4_0.nonnegative x hx

end PascalGrowth205Case_15_0

namespace PascalGrowth205Case_15_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,1929,377,377,0,0,1,1417,0,0,0,0,0,0,1,0,1067,1099,1,1833,1,1385,0,0,0,0,1,9,1051,1115,1,1129,0,0,1,473,0,0,1,1,427,443,363,395,1,1401,0,0,1,1145,1,1433,1,1177,1,505,1,1385,1,489,411,459,0,0,217,361,1,1,1,1,1,1,1,1,1,1,299,347,587,955,0,1,0,0,1,1,1,1,283,283,1371,1371,0,73,0,0,777,1,1483,1483,265,1,1915,1915,649,1081,0,0,0,0,1,1,203,331,1,1,1,1,681,1,233,521,1,1,249,1,0,315,1,0,1,9,1,923,971,971,1691,987,1,939,1003,1003,0,1019,0,1035,1,0,1641,0,1,1595,1,1627,1707,1707,0,0,1,0,1961,0,1,1979,0,0,1,2011,0,0,0,0,1531,1819,1,1,1,1,1,1,1,1,1,1,1657,1769,1497,1737,1,0,0,0,1,1,1,1,2089,2089,841,841,667,0,0,0,1,1577,1465,1465,1,713,553,553,0,0,729,1819,1,1,1,1,1,1,1,1,1,1,89,1241,763,1209,1,0,0,0,1,1,1,1,1305,1305,0,0,1,0,0,0,1,635,795,795,1,1547,0,0,1,1145,1,2169,539,1,1227,1227,1339,1851,827,1,1259,1259,0,1867,0,2187,1003,1001,0,1721,1451,1,1611,1,1883,1883,0,0,1563,2105,0,2073,1947,2057,0,0,1995,2041,0,0,1,1145,1,2169,1,1,1755,1755,2123,2139,1,1,1787,1787,0,2155,0,2235,27,25,857,1193,809,1,59,1,2219,2219,0,0,697,1321,617,1289,123,185,0,0,139,169,0,0,0,0,1531,1161,1,1,1,1,1,1,1,1,1,1,873,43,601,1275,1003,1001,0,0,1,1,1,1,889,889,0,0,2027,1673,0,0,571,2249,0,0,1515,2201,0,0,0,0,729,1161,1,1,1,1,1,1,1,1,1,1,0,1019,0,1803,27,25,0,0,1,1,1,1,907,907,0,0,155,105,0,0,1,1897,0,0,745,1353,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 15) 1) PascalGrowth205Case_4_1.target PascalGrowth205Case_4_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 15) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_4_1.nonnegative x hx

end PascalGrowth205Case_15_1

namespace PascalGrowth205Case_15_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,1417,377,377,0,0,1,1193,0,0,0,0,0,0,1,0,891,923,1,1369,1,1161,0,0,0,0,1,9,875,939,1,953,0,0,1,473,0,0,1,1,427,443,363,395,1,1177,0,0,1,969,1,1209,1,1001,1,505,1,1161,1,489,411,459,0,0,217,361,1,1,1,1,1,1,1,1,1,1,299,347,555,827,0,1,0,0,1,1,1,1,283,283,1147,1147,0,73,0,0,713,1,1227,1227,265,1,1403,1403,617,905,0,0,0,0,1,1,203,331,1,1,1,1,633,1,233,521,1,1,249,1,0,315,0,0,665,1355,1,1,1,1,1,1,1,1,1,1,89,1049,699,1033,1,0,0,0,1,1,1,1,1097,1097,0,0,1,0,0,0,1,603,731,731,1,1275,0,0,1,969,1,1497,1,1,1307,1307,1451,1467,1,1,1323,1323,0,1483,0,1547,27,25,761,1017,745,1,59,1,1531,1531,0,0,649,1113,585,1081,123,185,0,0,139,169,0,0,0,0,1259,985,1,1,1,1,1,1,1,1,1,1,777,43,569,1067,843,841,0,0,1,1,1,1,793,793,0,0,1435,1289,0,0,539,1561,0,0,1243,1513,0,0,0,0,665,985,1,1,1,1,1,1,1,1,1,1,0,859,0,1339,27,25,0,0,1,1,1,1,811,811,0,0,155,105,0,0,1,1385,0,0,681,1129,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 15) 2) PascalGrowth205Case_4_2.target PascalGrowth205Case_4_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 15) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_4_2.nonnegative x hx

end PascalGrowth205Case_15_2

namespace PascalGrowth205Case_15_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1,889,265,265,0,0,1,777,0,0,0,0,0,0,1,0,587,619,1,841,1,745,0,0,0,0,1,9,571,635,1,649,0,0,1,361,0,0,1,1,315,331,251,283,1,761,0,0,1,665,1,793,1,697,1,393,1,745,1,377,299,347,0,0,105,249,1,1,1,1,1,1,1,1,1,1,187,235,427,539,0,1,0,0,1,1,1,1,171,171,731,731,0,41,0,0,505,1,811,811,153,1,875,875,441,601,0,0,0,0,1,1,91,219,1,1,1,1,457,1,121,409,1,1,137,1,0,203,0,0,473,681,1,1,1,1,1,1,1,1,1,1,0,555,0,827,27,25,0,0,1,1,1,1,523,523,0,0,75,57,0,0,1,857,0,0,489,713,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 15) 3) PascalGrowth205Case_4_3.target PascalGrowth205Case_4_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 15) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_4_3.nonnegative x hx

end PascalGrowth205Case_15_3

namespace PascalGrowth205Case_16_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,281,553,1,1,1,1,1,1,1,1,1,1,411,523,955,1275,0,1,0,0,1,1,1,1,395,395,1483,1483,0,201,0,0,1001,1,1851,1851,329,1,2043,2043,969,1353,0,0,0,0,1,1,267,507,1,1,1,1,985,1,297,585,1,1,313,1,0,443,1,1,1,1,2025,1,345,345,0,0,1465,1,0,0,0,0,0,0,0,1,1051,891,1801,1,1433,1,0,0,0,0,25,1,1067,859,1081,1,0,0,489,1,0,0,1,1,459,427,363,283,1449,1,0,0,1113,1,1497,1,1305,1,569,1,1433,1,537,1,475,379,0,0,25,203,1,1,1,1,1,1,1,1,1,1,1,1,43,121,105,107,0,0,1,1,1,1,1,1,91,91,153,219,0,0,249,11,59,59,233,139,171,171,1113,0,2089,203,1,715,731,731,1595,747,1,875,907,907,1739,923,2107,939,1257,1259,1577,0,1,1547,1,1563,1611,1611,1819,1819,2185,1979,2057,0,2281,2075,2123,2123,2265,2171,2203,2203,0,0,1707,1947,1,1,1,1,1,1,1,1,1,1,1,1,1689,1865,105,107,0,0,1,1,1,1,1,1,1033,1033,827,1387,0,0,2009,1721,1673,1673,1417,841,809,809,0,0,1177,1947,1,1,1,1,1,1,1,1,1,1,1,1,1195,1289,1257,1259,0,0,1,1,1,1,1,1,1243,1243,1897,2251,0,0,2361,1163,1211,1211,2345,1883,1915,1915,0,1,25,1,619,1,1099,1099,1227,1931,779,1,1259,1259,1339,0,1371,0,0,1,0,1785,1515,1,1643,1,1995,1995,0,0,0,1,0,1,0,1,0,0,0,1,0,0,1113,1,2089,1,1,1,1755,1755,2139,2235,1,1,1835,1835,2219,0,2315,0,0,1,633,1145,1321,1,89,1,2331,2331,0,0,681,1,601,1,0,1,0,0,0,1,0,0,0,1,1707,1,1,1,1,1,1657,761,1,1,1017,1017,793,0,665,0,0,1,0,1131,1321,1,1241,1,649,649,0,0,0,1,0,1,0,1,0,0,0,1,0,0,0,1,1177,1,1,1,1,1,75,187,1,1,107,107,1339,0,1963,0,0,1,0,1771,2297,1,2153,1,1403,1403,0,0,0,1,0,1627,1529,1,0,0,697,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 16) 0) PascalGrowth205Case_7_0.target PascalGrowth205Case_7_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 16) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_7_0.nonnegative x hx

end PascalGrowth205Case_16_0

namespace PascalGrowth205Case_16_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,121,393,1,1,1,1,1,1,1,1,1,1,251,363,795,1115,0,1,0,0,1,1,1,1,235,235,1323,1323,0,89,0,0,841,1,1691,1691,169,1,1883,1883,809,1193,0,0,0,0,1,1,107,347,1,1,1,1,825,1,137,425,1,1,153,1,0,283,1,1,1,1,1865,1,185,185,0,0,1305,1,0,0,0,0,0,0,0,1,891,731,1641,1,1273,1,0,0,0,0,9,1,907,699,921,1,0,0,329,1,0,0,1,1,299,267,203,123,1289,1,0,0,953,1,1337,1,1145,1,409,1,1273,1,377,1,315,219,953,0,1929,91,1,555,571,571,1435,587,1,715,747,747,1579,763,1947,779,1097,1099,1417,0,1,1387,1,1403,1451,1451,1659,1659,2025,1819,1897,0,2121,1915,1963,1963,2105,2011,2043,2043,0,0,1547,1787,1,1,1,1,1,1,1,1,1,1,1,1,1529,1705,57,59,0,0,1,1,1,1,1,1,873,873,667,1227,0,0,1849,1561,1513,1513,1257,681,649,649,0,0,1017,1787,1,1,1,1,1,1,1,1,1,1,1,1,1035,1129,1097,1099,0,0,1,1,1,1,1,1,1083,1083,1737,2091,0,0,2201,1003,1051,1051,2185,1723,1755,1755,0,1,9,1,459,1,939,939,1067,1771,619,1,1099,1099,1179,0,1211,0,0,1,0,1625,1355,1,1483,1,1835,1835,0,0,0,1,0,1,0,1,0,0,0,1,0,0,953,1,1929,1,1,1,1595,1595,1979,2075,1,1,1675,1675,2059,0,2155,0,0,1,473,985,1161,1,41,1,2171,2171,0,0,521,1,441,1,0,1,0,0,0,1,0,0,0,1,1547,1,1,1,1,1,1497,601,1,1,857,857,633,0,505,0,0,1,0,971,1161,1,1081,1,489,489,0,0,0,1,0,1,0,1,0,0,0,1,0,0,0,1,1017,1,1,1,1,1,27,75,1,1,59,59,1179,0,1803,0,0,1,0,1611,2137,1,1993,1,1243,1243,0,0,0,1,0,1467,1369,1,0,0,537,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 16) 1) PascalGrowth205Case_7_1.target PascalGrowth205Case_7_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 16) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_7_1.nonnegative x hx

end PascalGrowth205Case_16_1

namespace PascalGrowth205Case_16_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,121,393,1,1,1,1,1,1,1,1,1,1,251,363,603,875,0,1,0,0,1,1,1,1,235,235,1035,1035,0,89,0,0,649,1,1195,1195,169,1,1307,1307,617,953,0,0,0,0,1,1,107,347,1,1,1,1,633,1,137,425,1,1,153,1,0,283,1,1,1,1,1289,1,185,185,0,0,1017,1,0,0,0,0,0,0,0,1,683,587,1161,1,985,1,0,0,0,0,9,1,699,571,713,1,0,0,329,1,0,0,1,1,299,267,203,123,1001,1,0,0,729,1,1049,1,905,1,409,1,985,1,377,1,315,219,0,0,793,1259,1,1,1,1,1,1,1,1,1,1,1,1,811,889,857,859,0,0,1,1,1,1,1,1,843,843,1225,1403,0,0,1481,779,827,827,1465,1211,1243,1243,729,1,1321,1,1,1,1131,1131,1339,1387,1,1,1179,1179,1371,0,1435,0,0,1,457,761,921,1,41,1,1451,1451,0,0,505,1,441,1,0,1,0,0,0,1,0,0,0,1,1115,1,1,1,1,1,1097,537,1,1,665,665,553,0,489,0,0,1,0,747,921,1,841,1,473,473,0,0,0,1,0,1,0,1,0,0,0,1,0,0,0,1,793,1,1,1,1,1,27,75,1,1,59,59,939,0,1275,0,0,1,0,1147,1417,1,1353,1,971,971,0,0,0,1,0,1083,1065,1,0,0,521,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 16) 2) PascalGrowth205Case_7_2.target PascalGrowth205Case_7_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 16) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_7_2.nonnegative x hx

end PascalGrowth205Case_16_2

namespace PascalGrowth205Case_16_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,105,377,1,1,1,1,1,1,1,1,1,1,235,347,475,619,0,1,0,0,1,1,1,1,219,219,747,747,0,73,0,0,521,1,843,843,153,1,891,891,489,665,0,0,0,0,1,1,91,331,1,1,1,1,505,1,121,409,1,1,137,1,0,267,1,1,1,1,873,1,169,169,0,0,729,1,0,0,0,0,0,0,0,1,539,459,825,1,697,1,0,0,0,0,9,1,555,443,569,1,0,0,313,1,0,0,1,1,283,251,187,107,713,1,0,0,585,1,761,1,633,1,393,1,697,1,361,1,299,203,0,1,601,1,1,1,1,1,27,59,1,1,43,43,651,0,859,0,0,1,0,811,921,1,905,1,683,683,0,0,0,1,0,795,777,1,0,0,425,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 16) 3) PascalGrowth205Case_7_3.target PascalGrowth205Case_7_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 16) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_7_3.nonnegative x hx

end PascalGrowth205Case_16_3

namespace PascalGrowth205Case_17_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,681,841,1,1,1,1,1,1,1,1,1,1,763,827,1435,1499,0,1,0,0,1,1,1,1,747,747,1787,1787,0,9,0,0,1481,1,2171,2171,729,1,2267,2267,1449,1513,0,0,0,0,1,1,667,811,1,1,1,1,1465,1,697,857,1,1,713,1,0,795,0,1,585,1,2249,1,873,873,313,89,1753,1,153,153,635,0,1115,0,0,1,0,1323,1817,1,1737,1,651,651,0,0,0,1,0,1195,937,1,0,0,537,1,0,0,1065,1,0,779,0,683,1769,1,603,0,1385,1,1721,1,1033,1,569,1,1737,1,553,1,0,619,153,0,409,11,1,27,43,43,251,59,1,75,107,107,299,123,427,139,185,187,233,0,1,203,1,219,267,267,331,331,473,347,377,0,521,395,443,443,505,459,491,491,1385,0,2313,11,1,1259,1275,1275,1979,1291,1,1307,1339,1339,2027,1355,2331,1371,1417,1419,1961,0,1,1931,1,1947,1995,1995,2043,2043,2377,2059,2281,0,2425,2299,2347,2347,2409,2363,2395,2395,0,0,0,2187,1,1,1,1,1,1,1,1,1,1,1,1,1,2153,185,187,0,0,1,1,1,1,1,1,1241,1241,1131,1659,0,0,2233,1,1913,1913,1705,1145,1097,1097,0,0,969,2187,1,1,1,1,1,1,1,1,1,1,1,1,987,1593,1417,1419,0,0,1,1,1,1,1,1,1211,1211,1849,2491,0,0,2585,955,1003,1003,2553,1835,1867,1867,153,1,409,1,1019,1,1531,1531,1611,2203,1227,1,1563,1563,1643,0,1691,0,0,1,0,2137,1899,1,2075,1,2219,2219,0,0,0,1,0,1,0,1,0,0,0,1,0,0,1385,1,2313,1,1,1,2091,2091,2443,2507,1,1,2123,2123,2475,0,2539,0,0,1,1177,1577,1049,1,363,1,2571,2571,0,0,905,1,889,1,0,1,0,0,0,1,0,0,0,1,0,1,1,1,1,1,1,1401,1,1,1,1,1,0,1081,0,0,1,0,1547,1673,1,1625,1,1209,1209,0,0,0,1,0,283,1163,1,0,0,0,1,0,0,0,1,969,1,1,1,1,1,1,169,1,1,1,1,1227,0,1883,0,0,1,0,2107,2521,1,2457,1,1243,1243,0,0,0,1,0,2011,1801,1,0,0,921,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 17) 0) PascalGrowth205Case_1_0.target PascalGrowth205Case_1_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 17) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_1_0.nonnegative x hx

end PascalGrowth205Case_17_0

namespace PascalGrowth205Case_17_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,297,457,1,1,1,1,1,1,1,1,1,1,379,443,1051,1115,0,1,0,0,1,1,1,1,363,363,1403,1403,0,9,0,0,1097,1,1787,1787,345,1,1883,1883,1065,1129,0,0,0,0,1,1,283,427,1,1,1,1,1081,1,313,473,1,1,329,1,0,411,0,1,201,1,1865,1,489,489,105,25,1369,1,41,41,251,0,731,0,0,1,0,939,1433,1,1353,1,267,267,0,0,0,1,0,811,553,1,0,0,153,1,0,0,681,1,0,395,0,299,1385,1,219,0,1001,1,1337,1,649,1,185,1,1353,1,169,1,0,235,1001,0,1929,11,1,875,891,891,1595,907,1,923,955,955,1643,971,1947,987,1033,1035,1577,0,1,1547,1,1563,1611,1611,1659,1659,1993,1675,1897,0,2041,1915,1963,1963,2025,1979,2011,2011,0,0,0,1803,1,1,1,1,1,1,1,1,1,1,1,1,1,1769,73,75,0,0,1,1,1,1,1,1,857,857,747,1275,0,0,1849,1,1529,1529,1321,761,713,713,0,0,585,1803,1,1,1,1,1,1,1,1,1,1,1,1,603,1209,1033,1035,0,0,1,1,1,1,1,1,827,827,1465,2107,0,0,2201,571,619,619,2169,1451,1483,1483,41,1,137,1,635,1,1147,1147,1227,1819,843,1,1179,1179,1259,0,1307,0,0,1,0,1753,1515,1,1691,1,1835,1835,0,0,0,1,0,1,0,1,0,0,0,1,0,0,1001,1,1929,1,1,1,1707,1707,2059,2123,1,1,1739,1739,2091,0,2155,0,0,1,793,1193,665,1,123,1,2187,2187,0,0,521,1,505,1,0,1,0,0,0,1,0,0,0,1,0,1,1,1,1,1,1,1017,1,1,1,1,1,0,697,0,0,1,0,1163,1289,1,1241,1,825,825,0,0,0,1,0,91,779,1,0,0,0,1,0,0,0,1,585,1,1,1,1,1,1,57,1,1,1,1,843,0,1499,0,0,1,0,1723,2137,1,2073,1,859,859,0,0,0,1,0,1627,1417,1,0,0,537,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 17) 1) PascalGrowth205Case_1_1.target PascalGrowth205Case_1_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 17) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_1_1.nonnegative x hx

end PascalGrowth205Case_17_1

namespace PascalGrowth205Case_17_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,265,425,1,1,1,1,1,1,1,1,1,1,347,411,843,907,0,1,0,0,1,1,1,1,331,331,1083,1083,0,9,0,0,889,1,1259,1259,313,1,1307,1307,857,921,0,0,0,0,1,1,251,395,1,1,1,1,873,1,281,441,1,1,297,1,0,379,0,1,169,1,1289,1,457,457,89,25,1049,1,41,41,219,0,667,0,0,1,0,779,1113,1,1033,1,235,235,0,0,0,1,0,715,521,1,0,0,121,1,0,0,633,1,0,363,0,267,1065,1,187,0,793,1,1017,1,601,1,153,1,1033,1,137,1,0,203,0,0,553,1275,1,1,1,1,1,1,1,1,1,1,1,1,571,969,825,827,0,0,1,1,1,1,1,1,731,731,1145,1387,0,0,1481,539,587,587,1449,1131,1163,1163,793,1,1321,1,1,1,1211,1211,1339,1403,1,1,1243,1243,1371,0,1435,0,0,1,697,953,617,1,107,1,1467,1467,0,0,489,1,473,1,0,1,0,0,0,1,0,0,0,1,0,1,1,1,1,1,1,809,1,1,1,1,1,0,649,0,0,1,0,939,1001,1,985,1,729,729,0,0,0,1,0,75,683,1,0,0,0,1,0,0,0,1,553,1,1,1,1,1,1,57,1,1,1,1,747,0,1179,0,0,1,0,1227,1417,1,1353,1,763,763,0,0,0,1,0,1195,1097,1,0,0,505,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 17) 2) PascalGrowth205Case_1_2.target PascalGrowth205Case_1_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 17) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_1_2.nonnegative x hx

end PascalGrowth205Case_17_2

namespace PascalGrowth205Case_17_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,233,393,1,1,1,1,1,1,1,1,1,1,315,379,619,683,0,1,0,0,1,1,1,1,299,299,779,779,0,9,0,0,665,1,875,875,281,1,907,907,633,697,0,0,0,0,1,1,219,363,1,1,1,1,649,1,249,409,1,1,265,1,0,347,0,1,137,1,889,1,425,425,73,25,745,1,41,41,187,0,523,0,0,1,0,587,809,1,729,1,203,203,0,0,0,1,0,539,457,1,0,0,89,1,0,0,505,1,0,331,0,235,761,1,155,0,601,1,713,1,489,1,121,1,729,1,105,1,0,171,0,1,473,1,1,1,1,1,1,57,1,1,1,1,555,0,827,0,0,1,0,859,937,1,921,1,571,571,0,0,0,1,0,843,793,1,0,0,441,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 17) 3) PascalGrowth205Case_1_3.target PascalGrowth205Case_1_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 17) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_1_3.nonnegative x hx

end PascalGrowth205Case_17_3

namespace PascalGrowth205Case_18_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,2425,1,505,505,0,0,1753,1,0,0,0,0,0,0,0,1,1179,1083,2121,1,1689,1,0,0,0,0,73,1,1211,1051,1257,1,0,0,681,1,0,0,1,1,619,603,539,475,1705,1,0,0,1305,1,1785,1,1561,1,745,1,1689,1,697,1,667,571,1,0,1,537,1,2441,761,761,105,297,1,1769,137,137,0,635,0,1163,1,0,1435,0,1,2153,1,1737,651,651,0,0,1,0,1275,0,1,1065,0,0,1,457,0,0,1,1145,731,0,715,0,1,1801,0,555,1,1465,1,1721,1,1113,1,521,1,1737,1,489,587,0,139,1,251,1,329,1,265,265,233,41,217,1,89,89,57,0,25,0,0,1,379,123,201,1,169,1,9,9,0,0,347,1,411,1,0,1,0,0,0,1,0,0,1,1,1,1,2793,779,0,0,0,0,2393,939,0,0,0,0,0,0,1513,1515,2073,1579,2777,1819,2377,1931,0,0,0,0,2665,2235,2553,2331,2729,2523,0,0,2697,2619,0,0,1467,1307,2203,1867,2633,1,2585,2585,2569,2489,2169,1,2137,2137,2105,2025,2089,1849,0,1,2683,2507,2553,1,2537,1,2473,2473,1033,1033,1595,923,2715,2459,1913,1,1833,1833,953,1,857,857,1,1307,1,1867,2985,1,2041,2041,889,1881,2857,1,1097,1097,0,873,0,809,1513,1515,1323,2811,2969,1,2937,1,825,825,0,0,2313,2603,201,2891,2921,1483,0,0,2841,2251,0,0,139,1,251,1,907,1,1003,1003,1019,1995,1131,1,1195,1195,1227,0,1243,0,0,1,1627,1977,1899,1,1947,1,2011,2011,0,0,2299,1,2347,1,0,1,0,0,0,1,0,0,1,1,1,1,2409,1,0,0,0,0,1657,1,0,0,0,0,0,0,185,187,1337,841,1673,1,441,1,0,0,0,0,1609,985,1529,793,425,155,0,0,393,315,0,0,1467,1,2203,1,2265,1,2217,2217,2185,1385,1545,1,1417,1417,1401,0,1369,0,0,1,2827,1451,1529,1,1497,1,1353,1353,0,0,2651,1,2907,1,0,1,0,0,0,1,0,0,1,1,1,1,2953,1,1289,1289,0,0,2761,1,0,0,0,0,0,0,185,187,2059,2283,2873,1,2745,1,0,0,0,0,361,283,1899,2331,2361,1961,0,0,1641,969,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 18) 0) PascalGrowth205Case_14_0.target PascalGrowth205Case_14_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 18) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_14_0.nonnegative x hx

end PascalGrowth205Case_18_0

namespace PascalGrowth205Case_18_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,2201,1,281,281,0,0,1529,1,0,0,0,0,0,0,0,1,955,859,1897,1,1465,1,0,0,0,0,9,1,987,827,1033,1,0,0,457,1,0,0,1,1,395,379,315,251,1481,1,0,0,1081,1,1561,1,1337,1,521,1,1465,1,473,1,443,347,1,0,1,313,1,2217,537,537,25,137,1,1545,41,41,0,411,0,939,1,0,1211,0,1,1929,1,1513,427,427,0,0,1,0,1051,0,1,841,0,0,1,233,0,0,1,921,507,0,491,0,1,1577,0,331,1,1241,1,1497,1,889,1,297,1,1513,1,265,363,0,1,1,1,1,2569,555,0,0,0,0,2169,715,0,0,0,0,0,0,1289,1291,1849,1355,2553,1595,2153,1707,0,0,0,0,2441,2011,2329,2107,2505,2299,0,0,2473,2395,0,0,1243,1083,1979,1643,2409,1,2361,2361,2345,2265,1945,1,1913,1913,1881,1801,1865,1625,0,1,2459,2283,2329,1,2313,1,2249,2249,809,809,1371,699,2491,2235,1689,1,1609,1609,729,1,633,633,1,1083,1,1643,2761,1,1817,1817,665,1657,2633,1,873,873,0,649,0,585,1289,1291,1099,2587,2745,1,2713,1,601,601,0,0,2089,2379,89,2667,2697,1259,0,0,2617,2027,0,0,43,1,107,1,683,1,779,779,795,1771,907,1,971,971,1003,0,1019,0,0,1,1403,1753,1675,1,1723,1,1787,1787,0,0,2075,1,2123,1,0,1,0,0,0,1,0,0,1,1,1,1,2185,1,0,0,0,0,1433,1,0,0,0,0,0,0,73,75,1113,617,1449,1,217,1,0,0,0,0,1385,761,1305,569,201,59,0,0,185,155,0,0,1243,1,1979,1,2041,1,1993,1993,1961,1161,1321,1,1193,1193,1177,0,1145,0,0,1,2603,1227,1305,1,1273,1,1129,1129,0,0,2427,1,2683,1,0,1,0,0,0,1,0,0,1,1,1,1,2729,1,1065,1065,0,0,2537,1,0,0,0,0,0,0,73,75,1835,2059,2649,1,2521,1,0,0,0,0,169,123,1675,2107,2137,1737,0,0,1417,745,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 18) 1) PascalGrowth205Case_14_1.target PascalGrowth205Case_14_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 18) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_14_1.nonnegative x hx

end PascalGrowth205Case_18_1

namespace PascalGrowth205Case_18_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1609,1,265,265,0,0,1257,1,0,0,0,0,0,0,0,1,779,699,1417,1,1193,1,0,0,0,0,9,1,795,667,809,1,0,0,441,1,0,0,1,1,379,363,299,235,1209,1,0,0,857,1,1289,1,1113,1,505,1,1193,1,457,1,427,331,1,0,1,297,1,1625,521,521,25,121,1,1273,41,41,0,395,0,763,1,0,987,0,1,1433,1,1241,411,411,0,0,1,0,827,0,1,681,0,0,1,217,0,0,1,745,491,0,475,0,1,1305,0,315,1,1017,1,1225,1,729,1,281,1,1241,1,249,347,0,1,859,1,1323,1881,1,1385,1385,617,1337,1753,1,713,713,0,601,0,553,1065,1067,875,1707,1865,1,1833,1,569,569,0,0,1545,1643,89,1787,1817,1035,0,0,1737,1499,0,0,1,1,1,1,1593,1,0,0,0,0,1161,1,0,0,0,0,0,0,73,75,889,585,1177,1,201,1,0,0,0,0,1129,649,1081,537,185,59,0,0,169,139,0,0,1019,1,1467,1,1513,1,1481,1481,1449,937,1097,1,969,969,953,0,921,0,0,1,1723,1003,1081,1,1049,1,905,905,0,0,1659,1,1803,1,0,1,0,0,0,1,0,0,1,1,1,1,1849,1,841,841,0,0,1689,1,0,0,0,0,0,0,73,75,1403,1531,1769,1,1673,1,0,0,0,0,153,107,1355,1563,1577,1369,0,0,1145,633,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 18) 2) PascalGrowth205Case_14_2.target PascalGrowth205Case_14_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 18) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_14_2.nonnegative x hx

end PascalGrowth205Case_18_2

namespace PascalGrowth205Case_18_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,969,1,169,169,0,0,777,1,0,0,0,0,0,0,0,1,555,491,889,1,713,1,0,0,0,0,9,1,571,459,585,1,0,0,345,1,0,0,1,1,283,267,203,139,729,1,0,0,633,1,809,1,681,1,409,1,713,1,361,1,331,235,1,0,1,201,1,985,425,425,25,89,1,793,41,41,0,299,0,539,1,0,651,0,1,905,1,761,315,315,0,0,1,0,603,0,1,473,0,0,1,121,0,0,1,521,395,0,379,0,1,825,0,219,1,665,1,745,1,505,1,185,1,761,1,153,251,0,1,1,1,1,1049,1,617,617,0,0,1017,1,0,0,0,0,0,0,57,59,875,923,1033,1,1001,1,0,0,0,0,105,75,843,939,953,857,0,0,697,441,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 18) 3) PascalGrowth205Case_14_3.target PascalGrowth205Case_14_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 18) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_14_3.nonnegative x hx

end PascalGrowth205Case_18_3

namespace PascalGrowth205Case_19_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,2329,1,441,441,0,0,1673,1,0,0,0,0,0,0,0,1,1099,1067,2057,1,1625,1,0,0,0,0,153,1,1115,1051,1257,1,0,0,665,1,0,0,1,1,587,571,459,427,1641,1,0,0,1273,1,1689,1,1529,1,729,1,1625,1,697,1,603,555,0,0,681,457,1,1,1,1,1,1,1,1,1,1,651,539,1355,1035,1,0,0,0,1,1,1,1,523,523,1659,1659,249,0,0,0,1,1193,2011,2011,1,505,2315,2315,1513,1081,0,0,0,0,1,1,635,411,1,1,1,1,1,1145,713,473,1,1,1,489,619,0,0,1,251,1,329,1,313,313,297,121,201,1,137,137,105,0,57,0,0,1,0,171,217,1,185,1,89,89,0,0,0,1,0,11,75,1,0,0,267,1,0,0,1,1,1,1,2697,747,1243,1243,0,0,2281,859,0,0,0,0,0,0,1433,1435,1929,1563,2681,1707,2265,1755,0,0,0,0,2601,2139,2393,2235,2633,2379,0,0,2617,2507,0,0,0,1275,2107,1819,2585,1,2569,2569,2553,2441,2073,1,2041,2041,2025,1945,1993,1785,0,1,0,2459,2489,1,2473,1,2425,2425,1001,1001,0,907,0,2363,1881,1,1721,1721,969,1,825,825,1,1275,1,1819,2857,1,1977,1977,921,1833,2745,1,1129,1129,0,873,0,777,1433,1435,0,2715,2841,1,2809,1,809,809,0,0,2201,2539,41,2779,2793,1307,0,0,2729,2091,0,0,0,1,251,1,843,1,891,891,939,1851,1019,1,1163,1163,1179,0,1211,0,0,1,0,1801,1739,1,1771,1,1867,1867,0,0,0,1,0,2345,2411,1,0,0,2523,1,0,0,1,1,1,1,2297,1,1963,1963,0,0,1593,1,0,0,0,0,0,0,137,139,1225,793,1609,1,393,1,0,0,0,0,1545,953,1321,761,377,27,0,0,361,235,0,0,0,1,2107,1,2185,1,2169,2169,2153,1417,1481,1,1433,1433,1401,0,1337,0,0,1,0,1451,1497,1,1465,1,1385,1385,0,0,0,1,0,11,1371,1,0,0,2123,1,0,0,1,1,1,1,2825,1,1289,1289,0,0,2665,1,0,0,0,0,0,0,137,139,0,2219,2761,1,2649,1,0,0,0,0,345,283,1899,2235,2249,1913,0,0,1577,985,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 19) 0) PascalGrowth205Case_8_0.target PascalGrowth205Case_8_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 19) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_8_0.nonnegative x hx

end PascalGrowth205Case_19_0

namespace PascalGrowth205Case_19_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,2121,1,233,233,0,0,1465,1,0,0,0,0,0,0,0,1,891,859,1849,1,1417,1,0,0,0,0,73,1,907,843,1049,1,0,0,457,1,0,0,1,1,379,363,251,219,1433,1,0,0,1065,1,1481,1,1321,1,521,1,1417,1,489,1,395,347,0,0,473,249,1,1,1,1,1,1,1,1,1,1,443,331,1147,827,1,0,0,0,1,1,1,1,315,315,1451,1451,105,0,0,0,1,985,1803,1803,1,297,2107,2107,1305,873,0,0,0,0,1,1,427,203,1,1,1,1,1,937,505,265,1,1,1,281,411,0,1,1,1,1,2489,539,1035,1035,0,0,2073,651,0,0,0,0,0,0,1225,1227,1721,1355,2473,1499,2057,1547,0,0,0,0,2393,1931,2185,2027,2425,2171,0,0,2409,2299,0,0,0,1067,1899,1611,2377,1,2361,2361,2345,2233,1865,1,1833,1833,1817,1737,1785,1577,0,1,0,2251,2281,1,2265,1,2217,2217,793,793,0,699,0,2155,1673,1,1513,1513,761,1,617,617,1,1067,1,1611,2649,1,1769,1769,713,1625,2537,1,921,921,0,665,0,569,1225,1227,0,2507,2633,1,2601,1,601,601,0,0,1993,2331,41,2571,2585,1099,0,0,2521,1883,0,0,0,1,107,1,635,1,683,683,731,1643,811,1,955,955,971,0,1003,0,0,1,0,1593,1531,1,1563,1,1659,1659,0,0,0,1,0,2137,2203,1,0,0,2315,1,0,0,1,1,1,1,2089,1,1755,1755,0,0,1385,1,0,0,0,0,0,0,57,59,1017,585,1401,1,185,1,0,0,0,0,1337,745,1113,553,169,27,0,0,153,91,0,0,0,1,1899,1,1977,1,1961,1961,1945,1209,1273,1,1225,1225,1193,0,1129,0,0,1,0,1243,1289,1,1257,1,1177,1177,0,0,0,1,0,11,1163,1,0,0,1915,1,0,0,1,1,1,1,2617,1,1081,1081,0,0,2457,1,0,0,0,0,0,0,57,59,0,2011,2553,1,2441,1,0,0,0,0,137,123,1691,2027,2041,1705,0,0,1369,777,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 19) 1) PascalGrowth205Case_8_1.target PascalGrowth205Case_8_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 19) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_8_1.nonnegative x hx

end PascalGrowth205Case_19_1

namespace PascalGrowth205Case_19_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1577,1,233,233,0,0,1225,1,0,0,0,0,0,0,0,1,731,699,1369,1,1177,1,0,0,0,0,73,1,747,683,825,1,0,0,457,1,0,0,1,1,379,363,251,219,1193,1,0,0,841,1,1241,1,1097,1,521,1,1177,1,489,1,395,347,0,0,473,249,1,1,1,1,1,1,1,1,1,1,443,331,923,667,1,0,0,0,1,1,1,1,315,315,1211,1211,105,0,0,0,1,793,1355,1355,1,297,1563,1563,1081,713,0,0,0,0,1,1,427,203,1,1,1,1,1,777,505,265,1,1,1,281,411,0,1,843,1,1259,1785,1,1337,1337,617,1273,1673,1,761,761,0,601,0,553,1001,1003,0,1643,1769,1,1737,1,585,585,0,0,1481,1595,41,1707,1721,875,0,0,1657,1387,0,0,1,1,1,1,1545,1,1323,1323,0,0,1145,1,0,0,0,0,0,0,57,59,809,569,1161,1,185,1,0,0,0,0,1113,633,889,537,169,27,0,0,153,91,0,0,0,1,1403,1,1465,1,1449,1449,1433,985,1049,1,1001,1001,969,0,905,0,0,1,0,1019,1065,1,1033,1,953,953,0,0,0,1,0,11,939,1,0,0,1419,1,0,0,1,1,1,1,1753,1,857,857,0,0,1625,1,0,0,0,0,0,0,57,59,0,1499,1689,1,1609,1,0,0,0,0,137,123,1291,1515,1529,1305,0,0,1129,649,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 19) 2) PascalGrowth205Case_8_2.target PascalGrowth205Case_8_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 19) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_8_2.nonnegative x hx

end PascalGrowth205Case_19_2

namespace PascalGrowth205Case_19_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,889,1,121,121,0,0,729,1,0,0,0,0,0,0,0,1,507,475,809,1,681,1,0,0,0,0,25,1,523,459,569,1,0,0,345,1,0,0,1,1,267,251,139,107,697,1,0,0,585,1,745,1,649,1,409,1,681,1,377,1,283,235,0,0,361,137,1,1,1,1,1,1,1,1,1,1,331,219,619,443,1,0,0,0,1,1,1,1,203,203,715,715,41,0,0,0,1,553,795,795,1,185,875,875,633,489,0,0,0,0,1,1,315,91,1,1,1,1,1,537,393,153,1,1,1,169,299,0,1,1,1,1,953,1,601,601,0,0,921,1,0,0,0,0,0,0,9,11,0,827,937,1,905,1,0,0,0,0,73,59,763,843,857,777,0,0,665,425,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 19) 3) PascalGrowth205Case_8_3.target PascalGrowth205Case_8_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 19) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_8_3.nonnegative x hx

end PascalGrowth205Case_19_3

namespace PascalGrowth205Case_20_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,553,1,2329,1,761,761,265,89,1705,1,137,137,651,0,1195,0,0,1,0,1419,2057,1,1689,1,683,683,0,0,0,1,0,1275,1065,1,0,0,473,1,0,0,1161,1,0,747,0,715,1737,1,571,0,1449,1,1657,1,1145,1,521,1,1689,1,489,1,0,587,1,1,1,1,1,2345,537,537,0,0,1,1721,0,0,0,0,0,0,1,0,1115,1179,1,2089,1,1641,0,0,0,0,1,121,1083,1211,1,1289,0,0,1,697,0,0,1,1,619,635,507,555,1,1673,0,0,1,1337,1,1753,1,1529,1,777,1,1641,1,729,603,667,1,139,1,219,457,1,249,249,73,233,377,1,105,105,0,57,0,25,201,203,155,347,441,1,425,1,41,41,0,0,313,331,9,395,409,171,0,0,361,299,0,0,1,139,1,219,2681,923,1019,1019,1947,1035,2249,1131,1227,1227,0,1243,0,1259,1513,1515,1929,1611,2665,1851,2313,1883,1963,1963,0,0,2537,2203,2377,2283,2633,2443,0,0,2601,2523,0,0,1339,1451,1835,2107,2681,1,2489,2489,2409,2473,2249,1,2073,2073,1977,2041,1801,2025,201,203,2427,2587,2665,1,2649,1,2393,2393,1049,1049,955,1579,2363,2619,2297,1913,1785,1785,1625,985,873,873,1,1451,1,2107,2873,1,2137,2137,1401,2121,2761,1,1433,1433,0,1385,0,1353,1513,1515,1467,2731,2857,1,2841,1,1369,1369,0,0,2185,2571,9,2811,2825,1483,0,0,2745,2171,0,0,1,1,1,1,795,1,0,0,0,0,939,1,0,0,0,0,0,0,0,1,1595,1,1771,1,1899,1,0,0,0,0,2155,1,2235,1,0,1,0,0,0,1,0,0,1,1,1,1,2265,1,0,0,0,0,1561,1,0,0,0,0,0,0,0,1,857,1,1545,1,185,1,0,0,0,0,1001,1,809,1,0,1,0,0,0,1,0,0,1339,1,1835,1,2265,1,1993,1993,1817,889,1561,1,1097,1097,905,0,841,0,0,1,2715,1323,1545,1,1497,1,825,825,0,0,2507,1,2779,1,0,1,0,0,0,1,0,0,1,1,1,1,2793,1,1305,1305,0,0,2553,1,0,0,0,0,0,0,0,1,2219,2011,2697,1,2457,1,0,0,0,0,283,1,2235,1851,1865,1,0,0,969,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 20) 0) PascalGrowth205Case_12_0.target PascalGrowth205Case_12_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 20) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_12_0.nonnegative x hx

end PascalGrowth205Case_20_0

namespace PascalGrowth205Case_20_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,233,1,2009,1,441,441,121,25,1385,1,57,57,331,0,875,0,0,1,0,1099,1737,1,1369,1,363,363,0,0,0,1,0,955,745,1,0,0,153,1,0,0,841,1,0,427,0,395,1417,1,251,0,1129,1,1337,1,825,1,201,1,1369,1,169,1,0,267,1,1,1,1,1,2025,217,217,0,0,1,1401,0,0,0,0,0,0,1,0,795,859,1,1769,1,1321,0,0,0,0,1,41,763,891,1,969,0,0,1,377,0,0,1,1,299,315,187,235,1,1353,0,0,1,1017,1,1433,1,1209,1,457,1,1321,1,409,283,347,1,59,1,107,2361,603,699,699,1627,715,1929,811,907,907,0,923,0,939,1193,1195,1609,1291,2345,1531,1993,1563,1643,1643,0,0,2217,1883,2057,1963,2313,2123,0,0,2281,2203,0,0,1019,1131,1515,1787,2361,1,2169,2169,2089,2153,1929,1,1753,1753,1657,1721,1481,1705,89,91,2107,2267,2345,1,2329,1,2073,2073,729,729,635,1259,2043,2299,1977,1593,1465,1465,1305,665,553,553,1,1131,1,1787,2553,1,1817,1817,1081,1801,2441,1,1113,1113,0,1065,0,1033,1193,1195,1147,2411,2537,1,2521,1,1049,1049,0,0,1865,2251,9,2491,2505,1163,0,0,2425,1851,0,0,1,1,1,1,475,1,0,0,0,0,619,1,0,0,0,0,0,0,0,1,1275,1,1451,1,1579,1,0,0,0,0,1835,1,1915,1,0,1,0,0,0,1,0,0,1,1,1,1,1945,1,0,0,0,0,1241,1,0,0,0,0,0,0,0,1,537,1,1225,1,73,1,0,0,0,0,681,1,489,1,0,1,0,0,0,1,0,0,1019,1,1515,1,1945,1,1673,1673,1497,569,1241,1,777,777,585,0,521,0,0,1,2395,1003,1225,1,1177,1,505,505,0,0,2187,1,2459,1,0,1,0,0,0,1,0,0,1,1,1,1,2473,1,985,985,0,0,2233,1,0,0,0,0,0,0,0,1,1899,1691,2377,1,2137,1,0,0,0,0,139,1,1915,1531,1545,1,0,0,649,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 20) 1) PascalGrowth205Case_12_1.target PascalGrowth205Case_12_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 20) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_12_1.nonnegative x hx

end PascalGrowth205Case_20_1

namespace PascalGrowth205Case_20_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,201,1,1401,1,409,409,89,25,1081,1,57,57,299,0,683,0,0,1,0,859,1241,1,1065,1,331,331,0,0,0,1,0,715,569,1,0,0,121,1,0,0,649,1,0,395,0,363,1113,1,219,0,889,1,1033,1,633,1,169,1,1065,1,137,1,0,235,1,1,1,1,1,1417,185,185,0,0,1,1097,0,0,0,0,0,0,1,0,619,667,1,1257,1,1017,0,0,0,0,1,41,587,699,1,729,0,0,1,345,0,0,1,1,267,283,155,203,1,1049,0,0,1,777,1,1129,1,969,1,425,1,1017,1,377,251,315,1,891,1,1275,1673,1,1305,1305,841,1289,1561,1,873,873,0,825,0,793,953,955,907,1531,1657,1,1641,1,809,809,0,0,1337,1483,9,1611,1625,923,0,0,1545,1323,0,0,1,1,1,1,1385,1,0,0,0,0,1001,1,0,0,0,0,0,0,0,1,489,1,985,1,73,1,0,0,0,0,553,1,441,1,0,1,0,0,0,1,0,0,779,1,1163,1,1385,1,1209,1209,1145,505,1001,1,601,601,521,0,473,0,0,1,1515,763,985,1,937,1,457,457,0,0,1451,1,1579,1,0,1,0,0,0,1,0,0,1,1,1,1,1593,1,745,745,0,0,1465,1,0,0,0,0,0,0,0,1,1355,1227,1497,1,1433,1,0,0,0,0,107,1,1371,1179,1193,1,0,0,537,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 20) 2) PascalGrowth205Case_12_2.target PascalGrowth205Case_12_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 20) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_12_2.nonnegative x hx

end PascalGrowth205Case_20_2

namespace PascalGrowth205Case_20_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,169,1,905,1,377,377,57,9,729,1,41,41,267,0,523,0,0,1,0,619,841,1,713,1,299,299,0,0,0,1,0,555,425,1,0,0,89,1,0,0,489,1,0,363,0,331,761,1,187,0,633,1,681,1,473,1,137,1,713,1,105,1,0,203,1,1,1,1,1,921,153,153,0,0,1,745,0,0,0,0,0,0,1,0,459,507,1,857,1,665,0,0,0,0,1,25,443,539,1,569,0,0,1,313,0,0,1,1,235,251,123,171,1,697,0,0,1,601,1,777,1,649,1,393,1,665,1,345,219,283,1,1,1,1,985,1,585,585,0,0,953,1,0,0,0,0,0,0,0,1,875,827,969,1,937,1,0,0,0,0,75,1,891,795,809,1,0,0,409,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 20) 3) PascalGrowth205Case_12_3.target PascalGrowth205Case_12_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 20) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_12_3.nonnegative x hx

end PascalGrowth205Case_20_3

namespace PascalGrowth205Case_21_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,2297,1,633,633,0,0,1705,1,0,0,0,0,0,0,0,1,1339,1307,2185,1,1673,1,0,0,0,0,9,1,1355,1291,1369,1,0,0,729,1,0,0,1,1,699,683,651,619,1689,1,0,0,1385,1,1721,1,1401,1,761,1,1673,1,745,1,715,667,0,0,473,649,1,1,1,1,1,1,1,1,1,1,555,603,875,1211,0,1,0,0,1,1,1,1,539,539,1659,1659,0,201,0,0,1017,1,1787,1787,521,1,2283,2283,905,1321,0,0,0,0,1,1,459,587,1,1,1,1,937,1,489,777,1,1,505,1,0,571,1,1,1,1,441,27,59,59,0,0,281,43,0,0,0,0,0,0,89,91,169,107,425,123,265,139,0,0,0,0,377,219,313,251,409,299,0,0,393,347,0,0,1,1,1,1,2457,1179,1227,1227,0,0,2041,1195,0,0,0,0,0,0,1257,1259,1945,1275,2441,1899,2025,1915,0,0,0,0,2393,1979,2329,2011,2425,2315,0,0,2409,2363,0,0,0,1387,1819,2171,2665,1,2585,2585,2521,2569,2233,1,2121,2121,1961,2089,1769,2057,89,91,0,2603,2649,1,2633,1,2489,2489,1081,1081,955,1563,0,2619,2249,1,1737,1737,1625,1001,793,793,0,1387,985,2171,2825,1,2217,2217,1577,2201,2713,1,1481,1481,185,1449,1035,1417,1257,1259,0,2731,2809,1,2793,1,1545,1545,0,0,1849,2507,0,2779,2745,827,1067,1067,2681,1803,0,0,1,1,1,1,811,1,1467,1467,0,0,1099,1,0,0,0,0,0,0,0,1,0,2073,1755,1,1931,1,0,0,0,0,0,1,0,2473,2347,1,0,0,2379,1,0,0,1,1,1,1,1881,1,2107,2107,0,0,1161,1,0,0,0,0,0,0,0,1,1113,1433,1049,1,155,1,0,0,0,0,921,1,841,1529,331,1,0,0,363,1,0,0,0,1,1819,1,2265,1,2137,2137,1993,1241,1609,1,1257,1257,1145,0,857,0,0,1,0,1515,1641,1,1593,1,1129,1129,0,0,0,1,0,251,891,1,0,0,1835,1,0,0,0,1,985,1,2761,1,1497,1497,233,73,2553,1,89,89,0,0,0,0,0,1,0,2155,2697,1,2537,1,0,0,0,0,0,1,0,2011,1865,1,0,0,969,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 21) 0) PascalGrowth205Case_2_0.target PascalGrowth205Case_2_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 21) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_2_0.nonnegative x hx

end PascalGrowth205Case_21_0

namespace PascalGrowth205Case_21_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,2009,1,345,345,0,0,1417,1,0,0,0,0,0,0,0,1,1051,1019,1897,1,1385,1,0,0,0,0,9,1,1067,1003,1081,1,0,0,441,1,0,0,1,1,411,395,363,331,1401,1,0,0,1097,1,1433,1,1113,1,473,1,1385,1,457,1,427,379,0,0,185,361,1,1,1,1,1,1,1,1,1,1,267,315,587,923,0,1,0,0,1,1,1,1,251,251,1371,1371,0,89,0,0,729,1,1499,1499,233,1,1995,1995,617,1033,0,0,0,0,1,1,171,299,1,1,1,1,649,1,201,489,1,1,217,1,0,283,1,1,1,1,2169,891,939,939,0,0,1753,907,0,0,0,0,0,0,969,971,1657,987,2153,1611,1737,1627,0,0,0,0,2105,1691,2041,1723,2137,2027,0,0,2121,2075,0,0,0,1099,1531,1883,2377,1,2297,2297,2233,2281,1945,1,1833,1833,1673,1801,1481,1769,41,43,0,2315,2361,1,2345,1,2201,2201,793,793,667,1275,0,2331,1961,1,1449,1449,1337,713,505,505,0,1099,697,1883,2537,1,1929,1929,1289,1913,2425,1,1193,1193,73,1161,747,1129,969,971,0,2443,2521,1,2505,1,1257,1257,0,0,1561,2219,0,2491,2457,539,779,779,2393,1515,0,0,1,1,1,1,523,1,1179,1179,0,0,811,1,0,0,0,0,0,0,0,1,0,1785,1467,1,1643,1,0,0,0,0,0,1,0,2185,2059,1,0,0,2091,1,0,0,1,1,1,1,1593,1,1819,1819,0,0,873,1,0,0,0,0,0,0,0,1,825,1145,761,1,59,1,0,0,0,0,633,1,553,1241,139,1,0,0,155,1,0,0,0,1,1531,1,1977,1,1849,1849,1705,953,1321,1,969,969,857,0,569,0,0,1,0,1227,1353,1,1305,1,841,841,0,0,0,1,0,123,603,1,0,0,1547,1,0,0,0,1,697,1,2473,1,1209,1209,105,25,2265,1,41,41,0,0,0,0,0,1,0,1867,2409,1,2249,1,0,0,0,0,0,1,0,1723,1577,1,0,0,681,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 21) 1) PascalGrowth205Case_2_1.target PascalGrowth205Case_2_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 21) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_2_1.nonnegative x hx

end PascalGrowth205Case_21_1

namespace PascalGrowth205Case_21_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,1529,1,345,345,0,0,1209,1,0,0,0,0,0,0,0,1,891,859,1449,1,1177,1,0,0,0,0,9,1,907,843,921,1,0,0,441,1,0,0,1,1,411,395,363,331,1193,1,0,0,937,1,1225,1,953,1,473,1,1177,1,457,1,427,379,0,0,185,361,1,1,1,1,1,1,1,1,1,1,267,315,555,795,0,1,0,0,1,1,1,1,251,251,1163,1163,0,89,0,0,665,1,1243,1243,233,1,1515,1515,585,873,0,0,0,0,1,1,171,299,1,1,1,1,617,1,201,489,1,1,217,1,0,283,0,939,649,1435,1737,1,1481,1481,1097,1465,1625,1,1017,1017,73,1001,683,969,825,827,0,1643,1721,1,1705,1,1081,1081,0,0,1305,1547,0,1691,1657,507,715,715,1593,1259,0,0,1,1,1,1,1337,1,1387,1387,0,0,777,1,0,0,0,0,0,0,0,1,729,985,697,1,59,1,0,0,0,0,601,1,521,1065,139,1,0,0,155,1,0,0,0,1,1275,1,1497,1,1401,1401,1353,809,1129,1,825,825,761,0,537,0,0,1,0,1051,1145,1,1113,1,745,745,0,0,0,1,0,123,571,1,0,0,1291,1,0,0,0,1,649,1,1673,1,1033,1033,105,25,1577,1,41,41,0,0,0,0,0,1,0,1419,1609,1,1561,1,0,0,0,0,0,1,0,1371,1321,1,0,0,633,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 21) 2) PascalGrowth205Case_2_2.target PascalGrowth205Case_2_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 21) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_2_2.nonnegative x hx

end PascalGrowth205Case_21_2

namespace PascalGrowth205Case_21_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,1,1,857,1,265,265,0,0,729,1,0,0,0,0,0,0,0,1,587,555,825,1,697,1,0,0,0,0,9,1,603,539,617,1,0,0,361,1,0,0,1,1,331,315,283,251,713,1,0,0,633,1,745,1,649,1,393,1,697,1,377,1,347,299,0,0,105,281,1,1,1,1,1,1,1,1,1,1,187,235,427,523,0,1,0,0,1,1,1,1,171,171,683,683,0,57,0,0,505,1,763,763,153,1,843,843,441,569,0,0,0,0,1,1,91,219,1,1,1,1,457,1,121,409,1,1,137,1,0,203,0,1,489,1,921,1,665,665,73,25,889,1,41,41,0,0,0,0,0,1,0,811,905,1,873,1,0,0,0,0,0,1,0,795,777,1,0,0,473,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 21) 3) PascalGrowth205Case_2_3.target PascalGrowth205Case_2_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 21) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_2_3.nonnegative x hx

end PascalGrowth205Case_21_3

namespace PascalGrowth205Case_22_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,569,1,2473,1,825,825,329,153,1833,1,169,169,683,0,1243,0,0,1,0,1547,2201,1,1817,1,699,699,0,0,0,1,0,1387,1193,1,0,0,521,1,0,0,1225,1,0,795,0,779,1865,1,587,0,1561,1,1785,1,1209,1,553,1,1817,1,537,1,0,651,1,1,1,1,2457,1,601,601,0,0,1801,1,0,0,0,0,0,0,0,1,1291,1131,2169,1,1753,1,0,0,0,0,41,1,1307,1099,1321,1,0,0,745,1,0,0,1,1,715,667,619,571,1769,1,0,0,1353,1,1849,1,1673,1,809,1,1753,1,761,1,731,635,0,171,41,315,505,1,361,361,249,345,409,1,217,217,9,201,59,185,137,139,0,427,489,1,473,1,233,233,123,123,281,379,0,459,441,27,75,75,393,267,299,299,1353,171,2521,315,2841,955,971,971,1963,987,2393,1115,1147,1147,2091,1163,2539,1179,1529,1531,1945,1739,2825,1915,2441,1931,1979,1979,2187,2187,2649,2363,2489,2427,2777,2507,2555,2555,2745,2635,2667,2667,0,1563,2059,2315,2841,1,2713,2713,2617,2697,2393,1,2249,2249,2153,2233,2041,2217,137,139,0,2763,2825,1,2809,1,2601,2601,1273,1273,1067,1707,0,2795,2409,2073,2025,2025,1721,1081,1049,1049,0,1563,1433,2315,3001,1,2345,2345,1641,2329,2889,1,1609,1609,9,1593,1451,1577,1529,1531,0,2907,2985,1,2969,1,1625,1625,1515,1515,2281,2731,0,2955,2937,1419,1467,1467,2873,2267,2299,2299,0,1,41,1,859,1,1371,1371,1499,0,1035,1,0,0,0,0,0,0,0,1,0,1,1883,1,2011,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,0,0,1353,1,2521,1,2377,1,2123,2123,2587,0,1689,1,0,0,0,0,0,0,0,1,873,1,1657,1,89,1,0,0,0,0,937,1,841,1,0,1,0,0,0,1,0,0,0,1,2059,1,2377,1,2137,2137,1993,1001,1689,1,1257,1257,1017,0,905,0,0,1,0,1339,1657,1,1481,1,889,889,0,0,0,1,0,1,0,1,0,0,0,1,0,0,0,1,1433,1,2921,1,1401,1401,107,0,2681,1,0,0,0,0,0,0,0,1,0,2107,2857,1,2569,1,0,0,0,0,0,1,0,1915,1897,1,0,0,921,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 22) 0) PascalGrowth205Case_6_0.target PascalGrowth205Case_6_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 22) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_6_0.nonnegative x hx

end PascalGrowth205Case_22_0

namespace PascalGrowth205Case_22_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,201,1,2105,1,457,457,137,89,1465,1,105,105,315,0,875,0,0,1,0,1179,1833,1,1449,1,331,331,0,0,0,1,0,1019,825,1,0,0,153,1,0,0,857,1,0,427,0,411,1497,1,219,0,1193,1,1417,1,841,1,185,1,1449,1,169,1,0,283,1,1,1,1,2089,1,233,233,0,0,1433,1,0,0,0,0,0,0,0,1,923,763,1801,1,1385,1,0,0,0,0,25,1,939,731,953,1,0,0,377,1,0,0,1,1,347,299,251,203,1401,1,0,0,985,1,1481,1,1305,1,441,1,1385,1,393,1,363,267,985,107,2153,123,2473,587,603,603,1595,619,2025,747,779,779,1723,795,2171,811,1161,1163,1577,1371,2457,1547,2073,1563,1611,1611,1819,1819,2281,1995,2121,2059,2409,2139,2187,2187,2377,2267,2299,2299,0,1195,1691,1947,2473,1,2345,2345,2249,2329,2025,1,1881,1881,1785,1865,1673,1849,73,75,0,2395,2457,1,2441,1,2233,2233,905,905,699,1339,0,2427,2041,1705,1657,1657,1353,713,681,681,0,1195,1065,1947,2633,1,1977,1977,1273,1961,2521,1,1241,1241,9,1225,1083,1209,1161,1163,0,2539,2617,1,2601,1,1257,1257,1147,1147,1913,2363,0,2587,2569,1051,1099,1099,2505,1899,1931,1931,0,1,25,1,491,1,1003,1003,1131,0,667,1,0,0,0,0,0,0,0,1,0,1,1515,1,1643,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,0,0,985,1,2153,1,2009,1,1755,1755,2219,0,1321,1,0,0,0,0,0,0,0,1,505,1,1289,1,41,1,0,0,0,0,569,1,473,1,0,1,0,0,0,1,0,0,0,1,1691,1,2009,1,1769,1769,1625,633,1321,1,889,889,649,0,537,0,0,1,0,971,1289,1,1113,1,521,521,0,0,0,1,0,1,0,1,0,0,0,1,0,0,0,1,1065,1,2553,1,1033,1033,59,0,2313,1,0,0,0,0,0,0,0,1,0,1739,2489,1,2201,1,0,0,0,0,0,1,0,1547,1529,1,0,0,553,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 22) 1) PascalGrowth205Case_6_1.target PascalGrowth205Case_6_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 22) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_6_1.nonnegative x hx

end PascalGrowth205Case_22_1

namespace PascalGrowth205Case_22_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,169,1,1465,1,425,425,105,73,1145,1,89,89,283,0,651,0,0,1,0,907,1321,1,1129,1,299,299,0,0,0,1,0,763,601,1,0,0,121,1,0,0,633,1,0,395,0,379,1177,1,187,0,921,1,1097,1,617,1,153,1,1129,1,137,1,0,251,1,1,1,1,1449,1,201,201,0,0,1113,1,0,0,0,0,0,0,0,1,683,587,1305,1,1065,1,0,0,0,0,25,1,699,571,713,1,0,0,345,1,0,0,1,1,315,267,219,171,1081,1,0,0,745,1,1161,1,1033,1,409,1,1065,1,361,1,331,235,0,923,809,1387,1705,1,1417,1417,1001,1401,1593,1,969,969,9,953,827,937,889,891,0,1611,1689,1,1673,1,985,985,875,875,1353,1547,0,1659,1641,795,843,843,1577,1339,1371,1371,745,1,1481,1,1433,1,1275,1275,1515,0,1049,1,0,0,0,0,0,0,0,1,457,1,1017,1,41,1,0,0,0,0,521,1,441,1,0,1,0,0,0,1,0,0,0,1,1243,1,1433,1,1289,1289,1225,537,1049,1,665,665,553,0,489,0,0,1,0,731,1017,1,857,1,473,473,0,0,0,1,0,1,0,1,0,0,0,1,0,0,0,1,809,1,1625,1,777,777,59,0,1529,1,0,0,0,0,0,0,0,1,0,1259,1561,1,1497,1,0,0,0,0,0,1,0,1211,1193,1,0,0,505,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 22) 2) PascalGrowth205Case_6_2.target PascalGrowth205Case_6_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 22) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_6_2.nonnegative x hx

end PascalGrowth205Case_22_2

namespace PascalGrowth205Case_22_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,137,1,905,1,393,393,73,41,761,1,57,57,251,0,507,0,0,1,0,635,873,1,745,1,267,267,0,0,0,1,0,587,457,1,0,0,89,1,0,0,489,1,0,363,0,347,793,1,155,0,649,1,713,1,473,1,121,1,745,1,105,1,0,219,1,1,1,1,889,1,169,169,0,0,729,1,0,0,0,0,0,0,0,1,523,443,857,1,681,1,0,0,0,0,9,1,539,427,553,1,0,0,313,1,0,0,1,1,283,235,187,139,697,1,0,0,569,1,777,1,665,1,377,1,681,1,329,1,299,203,0,1,617,1,969,1,601,601,27,0,937,1,0,0,0,0,0,0,0,1,0,843,953,1,921,1,0,0,0,0,0,1,0,827,809,1,0,0,409,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 22) 3) PascalGrowth205Case_6_3.target PascalGrowth205Case_6_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 22) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_6_3.nonnegative x hx

end PascalGrowth205Case_22_3

namespace PascalGrowth205Case_23_0
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,841,1,2585,1,969,969,57,9,2009,1,25,25,907,0,1627,0,0,1,0,1659,2457,1,1993,1,923,923,0,0,0,1,0,1643,1577,1,0,0,793,1,0,0,1609,1,0,955,0,939,2025,1,859,0,1673,1,1977,1,1593,1,825,1,1993,1,809,1,0,875,0,1,713,1,2569,1,985,985,361,137,1945,1,217,217,763,0,1227,0,0,1,0,1451,2057,1,1929,1,779,779,0,0,0,1,0,1307,1049,1,0,0,665,1,0,0,1193,1,0,891,0,843,1961,1,731,0,1529,1,1913,1,1145,1,697,1,1929,1,681,1,0,747,217,27,505,43,649,75,91,91,315,107,425,123,155,155,347,171,523,187,233,235,297,251,633,267,457,283,331,331,379,379,569,395,473,443,617,491,539,539,601,555,587,587,1529,27,2633,43,2777,1387,1403,1403,2219,1419,2313,1435,1467,1467,2251,1483,2651,1499,1545,1547,2201,1563,2761,2171,2345,2187,2235,2235,2267,2267,2697,2283,2601,2331,2745,2619,2667,2667,2729,2683,2715,2715,0,1675,0,2475,2985,1,2905,2905,2873,2889,2521,1,2441,2441,2313,2425,2153,2409,233,235,0,2923,2969,1,2953,1,2857,2857,1369,1369,1243,1835,0,2939,2553,1,2137,2137,1897,1257,1209,1209,0,1675,1081,2475,3145,1,2505,2505,1865,2489,3033,1,1769,1769,425,1753,1099,1737,1545,1547,0,3051,3129,1,3113,1,1849,1849,1339,1339,2089,2843,0,3099,3081,1067,1115,1115,3017,2075,2107,2107,217,1,505,1,1163,1,1707,1707,1803,0,0,1,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,0,0,1529,1,2633,1,2121,1,2379,2379,2811,0,1353,1,0,0,0,0,0,0,0,1,1289,1,1129,1,0,1,0,0,0,0,1033,1,1001,1,0,1,0,0,0,1,0,0,0,1,0,1,2537,1,2393,2393,2297,1513,1817,1,1545,1545,1353,0,1177,0,0,1,0,1691,1881,1,1785,1,1321,1321,0,0,0,1,0,267,1275,1,0,0,0,1,0,0,0,1,1081,1,3065,1,1721,1721,409,201,2825,1,233,233,0,0,0,0,0,1,0,2363,3001,1,2793,1,0,0,0,0,0,1,0,2171,2041,1,0,0,1017,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 23) 0) PascalGrowth205Case_0_0.target PascalGrowth205Case_0_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 23) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_0_0.nonnegative x hx

end PascalGrowth205Case_23_0

namespace PascalGrowth205Case_23_1
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,393,1,2137,1,521,521,57,9,1561,1,25,25,459,0,1179,0,0,1,0,1211,2009,1,1545,1,475,475,0,0,0,1,0,1195,1129,1,0,0,345,1,0,0,1161,1,0,507,0,491,1577,1,411,0,1225,1,1529,1,1145,1,377,1,1545,1,361,1,0,427,0,1,265,1,2121,1,537,537,153,73,1497,1,105,105,315,0,779,0,0,1,0,1003,1609,1,1481,1,331,331,0,0,0,1,0,859,601,1,0,0,217,1,0,0,745,1,0,443,0,395,1513,1,283,0,1081,1,1465,1,697,1,249,1,1481,1,233,1,0,299,1081,27,2185,43,2329,939,955,955,1771,971,1865,987,1019,1019,1803,1035,2203,1051,1097,1099,1753,1115,2313,1723,1897,1739,1787,1787,1819,1819,2249,1835,2153,1883,2297,2171,2219,2219,2281,2235,2267,2267,0,1227,0,2027,2537,1,2457,2457,2425,2441,2073,1,1993,1993,1865,1977,1705,1961,121,123,0,2475,2521,1,2505,1,2409,2409,921,921,795,1387,0,2491,2105,1,1689,1689,1449,809,761,761,0,1227,633,2027,2697,1,2057,2057,1417,2041,2585,1,1321,1321,185,1305,651,1289,1097,1099,0,2603,2681,1,2665,1,1401,1401,891,891,1641,2395,0,2651,2633,619,667,667,2569,1627,1659,1659,105,1,201,1,715,1,1259,1259,1355,0,0,1,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,0,0,1081,1,2185,1,1673,1,1931,1931,2363,0,905,1,0,0,0,0,0,0,0,1,841,1,681,1,0,1,0,0,0,0,585,1,553,1,0,1,0,0,0,1,0,0,0,1,0,1,2089,1,1945,1945,1849,1065,1369,1,1097,1097,905,0,729,0,0,1,0,1243,1433,1,1337,1,873,873,0,0,0,1,0,139,827,1,0,0,0,1,0,0,0,1,633,1,2617,1,1273,1273,169,89,2377,1,121,121,0,0,0,0,0,1,0,1915,2553,1,2345,1,0,0,0,0,0,1,0,1723,1593,1,0,0,569,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 23) 1) PascalGrowth205Case_0_1.target PascalGrowth205Case_0_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 23) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_0_1.nonnegative x hx

end PascalGrowth205Case_23_1

namespace PascalGrowth205Case_23_2
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,361,1,1561,1,489,489,41,9,1257,1,25,25,427,0,939,0,0,1,0,971,1465,1,1241,1,443,443,0,0,0,1,0,955,889,1,0,0,313,1,0,0,921,1,0,475,0,459,1273,1,379,0,985,1,1225,1,905,1,345,1,1241,1,329,1,0,395,0,1,233,1,1545,1,505,505,137,57,1193,1,89,89,283,0,715,0,0,1,0,827,1305,1,1177,1,299,299,0,0,0,1,0,763,569,1,0,0,185,1,0,0,697,1,0,411,0,363,1209,1,251,0,857,1,1161,1,665,1,217,1,1177,1,201,1,0,267,0,987,601,1483,1801,1,1513,1513,1129,1497,1689,1,1065,1065,169,1049,619,1033,873,875,0,1707,1785,1,1769,1,1113,1113,795,795,1337,1643,0,1755,1737,587,635,635,1673,1323,1355,1355,857,1,1577,1,1369,1,1435,1435,1611,0,809,1,0,0,0,0,0,0,0,1,745,1,649,1,0,1,0,0,0,0,553,1,521,1,0,1,0,0,0,1,0,0,0,1,0,1,1529,1,1449,1449,1401,841,1097,1,873,873,809,0,681,0,0,1,0,1003,1145,1,1081,1,777,777,0,0,0,1,0,123,731,1,0,0,0,1,0,0,0,1,601,1,1721,1,1017,1017,153,73,1625,1,105,105,0,0,0,0,0,1,0,1419,1657,1,1593,1,0,0,0,0,0,1,0,1387,1289,1,0,0,537,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 23) 2) PascalGrowth205Case_0_2.target PascalGrowth205Case_0_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 23) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_0_2.nonnegative x hx

end PascalGrowth205Case_23_2

namespace PascalGrowth205Case_23_3
open PascalCone PascalForms PascalGrowth205Observable PascalGrowth205Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,329,1,985,1,457,457,41,9,857,1,25,25,395,0,683,0,0,1,0,715,953,1,841,1,411,411,0,0,0,1,0,699,633,1,0,0,281,1,0,0,665,1,0,443,0,427,873,1,347,0,729,1,825,1,649,1,313,1,841,1,297,1,0,363,0,1,201,1,969,1,473,473,121,57,793,1,89,89,251,0,571,0,0,1,0,603,905,1,777,1,267,267,0,0,0,1,0,587,505,1,0,0,153,1,0,0,553,1,0,379,0,331,809,1,219,0,617,1,761,1,537,1,185,1,777,1,169,1,0,235,0,1,521,1,1049,1,745,745,137,73,1017,1,105,105,0,0,0,0,0,1,0,939,1033,1,1001,1,0,0,0,0,0,1,0,923,889,1,0,0,489,1,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 23) 3) PascalGrowth205Case_0_3.target PascalGrowth205Case_0_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 23) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth205Case_0_3.nonnegative x hx

end PascalGrowth205Case_23_3

namespace RandomizedPascal205
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_479618

set_option maxHeartbeats 3000000 in
theorem controls : PascalGrowth205Bias.Controls := by
  intro i k
  fin_cases i
  · fin_cases k
    · exact PascalGrowth205Case_0_0.control
    · exact PascalGrowth205Case_0_1.control
    · exact PascalGrowth205Case_0_2.control
    · exact PascalGrowth205Case_0_3.control
  · fin_cases k
    · exact PascalGrowth205Case_1_0.control
    · exact PascalGrowth205Case_1_1.control
    · exact PascalGrowth205Case_1_2.control
    · exact PascalGrowth205Case_1_3.control
  · fin_cases k
    · exact PascalGrowth205Case_2_0.control
    · exact PascalGrowth205Case_2_1.control
    · exact PascalGrowth205Case_2_2.control
    · exact PascalGrowth205Case_2_3.control
  · fin_cases k
    · exact PascalGrowth205Case_3_0.control
    · exact PascalGrowth205Case_3_1.control
    · exact PascalGrowth205Case_3_2.control
    · exact PascalGrowth205Case_3_3.control
  · fin_cases k
    · exact PascalGrowth205Case_4_0.control
    · exact PascalGrowth205Case_4_1.control
    · exact PascalGrowth205Case_4_2.control
    · exact PascalGrowth205Case_4_3.control
  · fin_cases k
    · exact PascalGrowth205Case_5_0.control
    · exact PascalGrowth205Case_5_1.control
    · exact PascalGrowth205Case_5_2.control
    · exact PascalGrowth205Case_5_3.control
  · fin_cases k
    · exact PascalGrowth205Case_6_0.control
    · exact PascalGrowth205Case_6_1.control
    · exact PascalGrowth205Case_6_2.control
    · exact PascalGrowth205Case_6_3.control
  · fin_cases k
    · exact PascalGrowth205Case_7_0.control
    · exact PascalGrowth205Case_7_1.control
    · exact PascalGrowth205Case_7_2.control
    · exact PascalGrowth205Case_7_3.control
  · fin_cases k
    · exact PascalGrowth205Case_8_0.control
    · exact PascalGrowth205Case_8_1.control
    · exact PascalGrowth205Case_8_2.control
    · exact PascalGrowth205Case_8_3.control
  · fin_cases k
    · exact PascalGrowth205Case_9_0.control
    · exact PascalGrowth205Case_9_1.control
    · exact PascalGrowth205Case_9_2.control
    · exact PascalGrowth205Case_9_3.control
  · fin_cases k
    · exact PascalGrowth205Case_10_0.control
    · exact PascalGrowth205Case_10_1.control
    · exact PascalGrowth205Case_10_2.control
    · exact PascalGrowth205Case_10_3.control
  · fin_cases k
    · exact PascalGrowth205Case_11_0.control
    · exact PascalGrowth205Case_11_1.control
    · exact PascalGrowth205Case_11_2.control
    · exact PascalGrowth205Case_11_3.control
  · fin_cases k
    · exact PascalGrowth205Case_12_0.control
    · exact PascalGrowth205Case_12_1.control
    · exact PascalGrowth205Case_12_2.control
    · exact PascalGrowth205Case_12_3.control
  · fin_cases k
    · exact PascalGrowth205Case_13_0.control
    · exact PascalGrowth205Case_13_1.control
    · exact PascalGrowth205Case_13_2.control
    · exact PascalGrowth205Case_13_3.control
  · fin_cases k
    · exact PascalGrowth205Case_14_0.control
    · exact PascalGrowth205Case_14_1.control
    · exact PascalGrowth205Case_14_2.control
    · exact PascalGrowth205Case_14_3.control
  · fin_cases k
    · exact PascalGrowth205Case_15_0.control
    · exact PascalGrowth205Case_15_1.control
    · exact PascalGrowth205Case_15_2.control
    · exact PascalGrowth205Case_15_3.control
  · fin_cases k
    · exact PascalGrowth205Case_16_0.control
    · exact PascalGrowth205Case_16_1.control
    · exact PascalGrowth205Case_16_2.control
    · exact PascalGrowth205Case_16_3.control
  · fin_cases k
    · exact PascalGrowth205Case_17_0.control
    · exact PascalGrowth205Case_17_1.control
    · exact PascalGrowth205Case_17_2.control
    · exact PascalGrowth205Case_17_3.control
  · fin_cases k
    · exact PascalGrowth205Case_18_0.control
    · exact PascalGrowth205Case_18_1.control
    · exact PascalGrowth205Case_18_2.control
    · exact PascalGrowth205Case_18_3.control
  · fin_cases k
    · exact PascalGrowth205Case_19_0.control
    · exact PascalGrowth205Case_19_1.control
    · exact PascalGrowth205Case_19_2.control
    · exact PascalGrowth205Case_19_3.control
  · fin_cases k
    · exact PascalGrowth205Case_20_0.control
    · exact PascalGrowth205Case_20_1.control
    · exact PascalGrowth205Case_20_2.control
    · exact PascalGrowth205Case_20_3.control
  · fin_cases k
    · exact PascalGrowth205Case_21_0.control
    · exact PascalGrowth205Case_21_1.control
    · exact PascalGrowth205Case_21_2.control
    · exact PascalGrowth205Case_21_3.control
  · fin_cases k
    · exact PascalGrowth205Case_22_0.control
    · exact PascalGrowth205Case_22_1.control
    · exact PascalGrowth205Case_22_2.control
    · exact PascalGrowth205Case_22_3.control
  · fin_cases k
    · exact PascalGrowth205Case_23_0.control
    · exact PascalGrowth205Case_23_1.control
    · exact PascalGrowth205Case_23_2.control
    · exact PascalGrowth205Case_23_3.control

end RandomizedPascal205

theorem OMA.solution : OMA.R_mo_479618_R2.H3 := by
  intro Ω _ μ _ p C hp hp' hm hi h n
  have bound := PascalGrowth205Growth.mass_growth μ p C RandomizedPascal205.controls hp hp' hm hi h n
  unfold PascalGrowth205Growth.mass at bound
  have hn : 0 ≤ (10001/10000:ℝ)^n := by positivity
  linarith only [bound,hn]

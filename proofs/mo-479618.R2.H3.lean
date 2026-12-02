import OMAReductions.R_mo_479618_R2

/-!
# Expected mass of the randomized Pascal triangle

For every bias from 21/100 through 1, a three-cell potential grows by a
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


namespace PascalGrowth21Observable
open PascalCone PascalForms
abbrev Feature := ℤ × ℤ × ℤ × ℤ × ℤ

def features : List Feature := [
  (0,1,-2,0,-376),
  (0,1,-1,-38640,0),
  (0,2,-1,10266,6949),
  (1,-2,-2,21321,0),
  (1,-2,-1,44673,-4796),
  (1,-2,1,53931,0),
  (1,-2,2,7191,-1520),
  (1,-1,-2,0,207),
  (1,-1,-1,24103,0),
  (1,-1,1,9323,0),
  (1,-1,2,22263,0),
  (1,0,-2,0,2014),
  (1,0,-1,30459,0),
  (1,1,-2,22348,-702),
  (1,2,-2,17666,0),
  (2,-1,2,3592,0)]

def linear3 (a b c : ℤ) (x y z : IVec) := plus (plus (times a x) (times b y)) (times c z)

def pairTerms (flow : Bool) (x y z : IVec) (feature : Feature) : List Term :=
  let (a,b,c,w,f) := feature
  if (if flow then f else w) = 0 then [] else
  [(if flow then f else w,linear3 a b c x y z),
   (if flow then -f else w,linear3 c b a x y z)]

def observe (flow : Bool) (x y z : IVec) : Form :=
  ⟨if flow then linear3 0 0 0 x y z else linear3 63580 0 63580 x y z,
    features.flatMap (pairTerms flow x y z)⟩

/-- The three-site potential and transfer, in the integer units of the certificate. -/
noncomputable def observable (flow : Bool) (x y z : ℝ) : ℝ :=
  (if flow then 0 else 63580*(x+z)) +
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
  if i ≤ k then ((3*1000^i)/(Nat.choose 3 i) * k.choose i * 210^(k-i)*790^(3-k) : ℕ) else 0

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

end PascalGrowth21Observable


namespace PascalGrowth21Bias
open PascalGrowth21Observable PascalForms PascalCone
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
    outcome (t+(1-t)*(21/100)) m = ∑ i : Fin 4, PascalBias.mix t i*((weights i m:ℝ)/3000000000) := by
  fin_cases m <;> norm_num [Fin.sum_univ_four,PascalBias.mix,weights,Nat.choose,outcome,headBit] <;> ring

theorem local_gate (hc : Controls) (p : ℝ) (hp : 21/100 ≤ p) (hp' : p ≤ 1) (x : IVec) (hx : ∀ j, 0 ≤ x j) :
    (10001/20000:ℝ)*parentValue (x 0) (x 1) (x 2) (x 3) ≤
      ∑ m : Fin 8, outcome p m * outcomeValue x m := by
  let t := (1000*p-210)/790
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht' : t ≤ 1 := by dsimp [t]; linarith
  have hm (i : Fin 4) : 0 ≤ PascalBias.mix t i := by unfold PascalBias.mix; positivity
  have idp : p = t+(1-t)*(21/100) := by dsimp [t]; ring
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

theorem cube (hc : Controls) (p : ℝ) (hp : 21/100 ≤ p) (hp' : p ≤ 1) (a b c d : ℕ) :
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

end PascalGrowth21Bias


namespace PascalGrowth21Rows
open PascalGrowth21Observable PascalGrowth21Bias PascalFlux OMA.S_mo_479618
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

theorem local_expected (hc : Controls) (hp : 21/100 ≤ p) (hp' : p ≤ 1)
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

theorem energy_rec (hc : Controls) (hp : 21/100 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n : ℕ) :
    (10001/10000:ℝ)*expectedEnergy μ C n ≤ expectedEnergy μ C (n+1) := by
  have hv := Finset.sum_le_sum (s:=Finset.range (n+4)) (fun (j : ℕ) _ =>
    local_expected μ p C hc hp hp' hm hi h n (j:ℤ))
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun (j : ℕ) _ => (test μ C hm n (j:ℤ)).2),
    ← integral_finsetSum _ (fun (j : ℕ) _ => (test μ C hm (n+1) (j:ℤ)).1)] at hv
  simp_rw [PascalGrowth21Rows.sum_parent,integral_const_mul] at hv
  change (10001/20000:ℝ)*(2*expectedEnergy μ C n) ≤ expectedEnergy μ C (n+1) at hv
  linarith

end PascalGrowth21Rows


namespace PascalGrowth21Growth
open PascalGrowth21Observable PascalGrowth21Bias PascalGrowth21Rows PascalFlux OMA.S_mo_479618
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
    observable false x y z ≤ 724199*(x+z)+860730*y := by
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
  have he : ends features = 660619 := by decide +kernel
  have hm : middle features = 860730 := by decide +kernel
  have h := bound features
  rw [he,hm] at h
  simp only [observable,Bool.false_eq_true,if_false]
  push_cast at h
  linarith

theorem mass_upper (c : ℕ × ℕ → Bool) (n : ℕ) :
    energy c n ≤ 2309128*((row c n).sum : ℝ) := by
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

theorem seed (c : ℕ × ℕ → Bool) : energy c 0 = 2000008 := by
  norm_num [energy,E,triple,Finset.sum_range_succ,cell,row,observable,features]

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool)

noncomputable def mass (n : ℕ) := ∫ ω, ((row (fun i => C i ω) n).sum:ℝ) ∂μ

theorem mass_growth (hc : Controls) (hp : 21/100 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n : ℕ) :
    (2000008/2309128:ℝ)*(10001/10000:ℝ)^n ≤ mass μ C n := by
  have he (k : ℕ) : 2000008*(10001/10000:ℝ)^k ≤ expectedEnergy μ C k := by
    induction k with
    | zero => simp [expectedEnergy,seed]
    | succ k ih =>
      rw [pow_succ]
      have h' := energy_rec μ p C hc hp hp' hm hi h k
      linarith only [h',mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 10001/10000)]
  have hint : Integrable (fun ω => energy (fun i => C i ω) n) μ :=
    integrable_finsetSum _ (fun (j : ℕ) _ => (test μ C hm n j).1)
  have hb := integral_mono hint ((PascalFinish.mass_test μ C hm n).const_mul 2309128)
    (fun ω => mass_upper (fun i => C i ω) n)
  rw [integral_const_mul] at hb
  change expectedEnergy μ C n ≤ 2309128*mass μ C n at hb
  linarith only [hb,he n]

end PascalGrowth21Growth

namespace PascalGrowth21Certificate
open PascalCone PascalForms PascalGrowth21Observable

/-- Four signed five-bit coordinates, least significant coordinate first. -/
def vector (n : ℕ) : IVec := fun i => ((n / 32^i.val % 32 : ℕ) : ℤ) - 16

/-- Route sign-definite forms directly. Other codes select an indexed
primitive form and its signed integer scale. -/
def route (n : ℕ) : Source :=
  if n=0 then .positive else if n=1 then .negative
  else .multiple ((n-2)/16) (((n-2)%16 : ℕ) - (8 : ℤ))

def terms (basis : Array IVec) (weights : List ℤ) : List Term :=
  ((weights.zip basis.toList).filter (fun term => term.1 ≠ 0))

end PascalGrowth21Certificate

namespace PascalGrowth21Case_0_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,510480,473648,506416,539184,571952,604720,507440,540208,572976,605744,508464,476720,509488,477744,510512,506448,571984,507472,573008,605776,510544,540145,541169,542193,539153,540177,507441,540209,572977,475697,508465,509489,504338,505362,507410,540178,572946,605714,508434,476690,509458,473650,506418,539186,571954,604722,507442,540210,572978,605746,508466,476722,509490,477746,510514,508498,509522,508530,476786,509554,477810,510578,508562,540211,509555,506452,571988,507476,573012,605780,510548,508532,476788,509556,477812,510580,510612,477876,510644,510676,508566,477878,510646,510680].map vector).toArray
def target : Form := ⟨![-7999974323640000000,-9224710845000000000,-14726054990040000000,-339411452160000000], terms basis [-4683097026000000000,384420636000000000,667653017580000000,1321531874820000000,384420636000000000,3190810357080000000,212726606940000000,763406606040000000,-4683097026000000000,551592311640000000,658591635420000000,2341070026920000000,707643373740000000,751999620660000000,522601618440000000,1321531874820000000,522601618440000000,212726606940000000,661106134320000000,658591635420000000,212519530560000000,645756706080000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-120852084000000000,-702430236000000000,-124542453000000000,-530032998000000000,-723162309000000000,108970896000000000,36927946440000000,46714918320000000,46714918320000000,12421242000000000,46537239420000000,15017002560000000,59599774080000000,56492533440000000,175068662580000000,177477384420000000,351293283180000000,102187764000000000,848190094920000000,56547579060000000,202930869960000000,-2012735355000000000,146625804360000000,175068662580000000,831846025080000000,350805736260000000,336163601340000000,138919417560000000,351293283180000000,14742594000000000,-1437157803000000000,93381758820000000,175737073680000000,189537796980000000,15031634940000000,225468253080000000,44568139140000000,-639693963000000000,-639693963000000000,138919417560000000,56547579060000000,175737073680000000,175068662580000000,56492533440000000,224208673920000000,24822999180000000,46714918320000000,50383465020000000,56547579060000000,848190094920000000,102187764000000000,138919417560000000,351293283180000000,167661094860000000,11847226860000000,36927946440000000,93381758820000000,44568139140000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 2 ![0,1,1,0] 1 1 1
(.split 2 3 ![0,0,1,1] 1 1 1
(.split 1 3 ![0,1,1,1] 1 1 1
(.split 0 2 ![1,0,2,2] 1 2 1
(.leaf (unpack 85 498859404039098826706323528528829687364817559789220 [-23119,-55248,-5837]))
(.split 0 3 ![1,0,0,2] 1 2 1
(.leaf (unpack 85 498859225720249186569281803751702975195974391340708 [-19809,22761,34480]))
(.split 0 1 ![2,1,1,1] 2 1 1
(.split 0 3 ![4,1,1,5] 1 2 1
(.leaf (unpack 85 498859225540580096829955692637405898383144317656740 [-18432,13073]))
(.split 0 1 ![1,1,1,1] 1 1 2
(.leaf (unpack 85 498859225540580096809692780287141517794869433900708 [-23864,45987,-36416]))
(.leaf (unpack 85 498859225540580096809653087624525519072051080765092 [-56826,-16801,51979]))))
(.split 0 2 ![2,0,1,1] 3 1 2
(.split 1 3 ![4,1,1,5] 1 2 1
(.leaf (unpack 85 498859225540580096809672974455438771307507969466020 [-33881,39097]))
(.leaf (unpack 85 498859225540580096809653087624525519054458894720676 [-54600,-16801])))
(.leaf (unpack 85 498859225540580096809653068281343470321325722345124 [-32771,-37196]))))))
(.split 0 2 ![1,0,2,2] 1 2 1
(.split 1 2 ![0,1,2,1] 1 1 1
(.leaf (unpack 85 498859225654914972100185398882169272977997480372900 []))
(.leaf (unpack 85 498859225654914972095114795347888399483295820458660 [-36758])))
(.split 0 1 ![1,1,1,0] 1 1 1
(.split 0 2 ![5,3,7,4] 3 2 1
(.leaf (unpack 85 498859225540580096809694326507987171388470292949668 [-35729,62599]))
(.leaf (unpack 85 498859225540580096809653474491413120322268267063972 [45177,15267])))
(.split 0 3 ![2,1,1,1] 2 1 1
(.split 1 2 ![5,3,7,4] 3 2 1
(.leaf (unpack 85 498859225540580096809653242367030429727027230972580 [44959,34385,-27991]))
(.leaf (unpack 85 498859225540580096809653242367030429727027201616548 [23539,61516,-35858])))
(.split 1 2 ![5,3,7,4] 3 2 1
(.split 0 1 ![14,3,7,4] 9 1 1
(.leaf (unpack 85 498859225540580096809653242367030429727010051107492 [-2862,60685]))
(.split 0 2 ![2,0,1,1] 3 1 2
(.leaf (unpack 85 498859225540580096809653087624525519036883485891236 []))
(.leaf (unpack 85 498859225540580096809653068281343470321342499560100 []))))
(.split 0 2 ![14,3,7,4] 9 1 1
(.leaf (unpack 85 498859225540580096809653242367030429727010021747364 [8627,55599]))
(.leaf (unpack 85 498859225540580096809653068281343470321342486981284 [4893]))))))))
(.split 0 2 ![1,0,2,0] 1 2 1
(.split 1 3 ![0,1,2,1] 1 1 1
(.leaf (unpack 85 498859225654914972105572912799771292045643620068004 [65533,-61037]))
(.leaf (unpack 85 498859225654914972095431707997945456833669990230692 [65533])))
(.split 0 3 ![1,0,2,2] 1 2 1
(.split 1 3 ![0,1,2,1] 1 1 1
(.leaf (unpack 85 498859225654914972105256000074156370969355118750372 [-61033]))
(.leaf (unpack 85 498859225654914972095114795347888399483295820720804 [-36758])))
(.split 0 1 ![1,1,1,0] 1 1 1
(.split 0 3 ![5,3,7,4] 3 2 1
(.leaf (unpack 85 498859225540580096809694326507987171388470293211812 [-35729,62599]))
(.leaf (unpack 85 498859225540580096809653474480787795735811567692452 [63381,42109])))
(.split 0 2 ![2,0,1,0] 3 1 2
(.split 1 3 ![5,3,7,4] 3 2 1
(.leaf (unpack 85 498859225540580096809653242367030429727559773629092 [-17632,-23132]))
(.leaf (unpack 85 498859225540580096809653242367030429727010024106660 [30695,18661,-10725])))
(.split 1 3 ![5,3,7,4] 3 2 1
(.split 0 1 ![14,3,7,4] 9 1 1
(.leaf (unpack 85 498859225540580096809653242367030429727559807183524 [7591,35050,57677]))
(.split 0 3 ![2,0,1,1] 3 1 2
(.leaf (unpack 85 498859225540580096809653087624525519037158364064420 []))
(.leaf (unpack 85 498859225540580096809653068281343470321617360956068 []))))
(.split 0 3 ![14,3,7,4] 9 1 1
(.leaf (unpack 85 498859225540580096809653242367030429727010022009508 [8627,55599]))
(.leaf (unpack 85 498859225540580096809653068281343470321342479903396 [])))))))))
(.split 2 3 ![0,1,1,1] 1 1 1
(.split 1 3 ![0,1,0,2] 1 2 1
(.split 0 3 ![1,0,0,2] 1 2 1
(.leaf (unpack 85 498859225546024614705761315294158454649425363244708 []))
(.split 0 2 ![2,1,1,1] 2 1 1
(.leaf (unpack 85 498859225540580096809653242368211021347710802630308 [27339,-15306]))
(.leaf (unpack 85 498859225540580096809653068281343470321327735609000 [55371]))))
(.split 0 3 ![3,1,0,2] 3 1 1
(.split 0 2 ![3,4,3,5] 1 3 1
(.leaf (unpack 85 498859225540580096850217990555844826318946507724456 [885,-58885,27273]))
(.leaf (unpack 85 498859225540580096809653089439094840097051218581416 [326,49821,60633])))
(.split 0 2 ![2,1,1,1] 2 1 1
(.split 3 2 ![6,5,3,7] 2 3 1
(.leaf (unpack 85 498859225540580096809653243577136840962270725183140 [37926,20629]))
(.leaf (unpack 85 498859225540580096809653068281491044291434171897516 [39646,-34883,-1369])))
(.leaf (unpack 85 498859225540580096809653068281343470321258751891112 [44809,29454])))))
(.split 0 3 ![2,1,1,1] 2 1 1
(.leaf (unpack 85 498859225540580096809653242368211021347645820280484 [-13743,33505,-26620]))
(.leaf (unpack 85 498859225540580096809653068281343470321252284292788 [-56297,-56963,11419])))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,459,0,1,1033,1,777,137,137,0,395,1,425,0,0,0,0,1,0,1,0,411,0,0,0,1,377,459,0,1,777,0,395,1,585,1,361,1,0,1,0,523,0,1,1049,1,921,9,9,0,475,1,505,0,0,0,0,1,0,1,0,491,0,0,0,1,457,523,0,1,921,0,475,1,905,1,441,1,0,11,137,27,73,43,345,59,249,91,91,107,283,123,217,155,155,171,315,187,185,203,297,235,265,331,331,1,137,1,73,1,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,923,0,1243,0,1,1289,1,1273,1225,1225,1209,1145,1,969,857,857,841,665,187,185,955,0,1259,0,649,649,1,0,907,0,1,1017,1,937,825,825,0,633,1,121,0,0,0,0,1,0,1,0,43,0,0,0,11,777,27,713,683,1145,699,889,731,731,747,1083,763,857,795,795,811,1115,827,825,843,1097,875,1065,1131,1131,1,777,1,713,1,633,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,553,1,537,0,0,923,0,1243,0,1,1353,1,1337,1001,1001,985,345,1,1193,217,217,201,603,827,825,1179,569,1323,0,619,619,1,0,907,0,1,1305,1,1161,185,185,0,0,1,761,0,0,0,0,1,0,1,0,683,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 0) 0) PascalGrowth21Case_0_0.target PascalGrowth21Case_0_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 0) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_0_0.nonnegative x hx

end PascalGrowth21Case_0_0

namespace PascalGrowth21Case_0_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,510480,473648,539184,507440,540208,508464,476720,509488,510544,540145,541169,542193,539153,540177,507441,540209,572977,475697,508465,509489,504338,505362,507410,540178,572946,605714,508434,476690,509458,473650,506418,539186,571954,604722,507442,540210,572978,605746,508466,476722,509490,477746,510514,508498,509522,508530,476786,509554,477810,510578,508562,540211,509555,506452,571988,507476,573012,605780,510548,508532,476788,509556,477812,510580,510612,477876,510644,510676,508566,477878,510646,510680].map vector).toArray
def target : Form := ⟨![14014007610000000000,9678066927000000000,1579076837000000000,8235741037000000000], terms basis [-3718488066000000000,128140212000000000,117231576000000000,128140212000000000,159947508000000000,-3718488066000000000,1045781328000000000,147737268000000000,123734856000000000,47719476000000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-120852084000000000,-702430236000000000,-124542453000000000,-530032998000000000,-723162309000000000,108970896000000000,117231576000000000,148301328000000000,148301328000000000,12421242000000000,147737268000000000,47673024000000000,189205632000000000,89670688000000000,277886766000000000,312872958000000000,557608386000000000,196265388000000000,1346333484000000000,89758062000000000,364630184000000000,-2366832315000000000,232739372000000000,277886766000000000,1880402556000000000,556834502000000000,533593018000000000,220507012000000000,557608386000000000,82867770000000000,-1791254763000000000,296450028000000000,278947736000000000,300853646000000000,47719476000000000,715772232000000000,141486156000000000,-639693963000000000,-639693963000000000,220507012000000000,89758062000000000,278947736000000000,277886766000000000,89670688000000000,355886784000000000,118204758000000000,148301328000000000,159947508000000000,89758062000000000,1346333484000000000,196265388000000000,220507012000000000,557608386000000000,266128722000000000,56415366000000000,117231576000000000,296450028000000000,141486156000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 73 30093671763701226163154952565802224106971812 [50058,42949,-3130]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,267,0,1,841,1,585,89,89,0,203,1,233,0,0,0,0,1,0,1,0,219,0,0,0,1,185,267,0,1,585,0,203,1,393,1,169,1,0,1,0,331,0,1,857,1,729,9,9,0,283,1,313,0,0,0,0,1,0,1,0,299,0,0,0,1,265,331,0,1,729,0,283,1,713,1,249,1,0,1,89,1,57,1,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,731,0,1051,0,1,1097,1,1081,1033,1033,1017,953,1,777,665,665,649,473,107,105,763,0,1067,0,457,457,1,0,715,0,1,825,1,745,633,633,0,441,1,73,0,0,0,0,1,0,1,0,43,0,0,0,11,585,27,521,491,953,507,697,539,539,555,891,571,665,603,603,619,923,635,633,651,905,683,873,939,939,1,585,1,521,1,441,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,361,1,345,0,0,731,0,1051,0,1,1161,1,1145,809,809,793,153,1,1001,137,137,121,411,635,633,987,377,1131,0,427,427,1,0,715,0,1,1113,1,969,105,105,0,0,1,569,0,0,0,0,1,0,1,0,491,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 0) 1) PascalGrowth21Case_0_1.target PascalGrowth21Case_0_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 0) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_0_1.nonnegative x hx

end PascalGrowth21Case_0_1

namespace PascalGrowth21Case_0_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,473648,507440,540208,508464,476720,509488,510544,540145,541169,542193,539153,540177,507441,540209,572977,475697,508465,509489,504338,505362,507410,540178,572946,605714,508434,473650,539186,507442,540210,508466,508498,509522,508530,477810,510578,508562,540211,509555,508532,476788,509556,510612,508566,477878,510646,510680].map vector).toArray
def target : Form := ⟨![24364783530000000000,22821362813000000000,13734858345000000000,11460953799000000000], terms basis [-3236183586000000000,279122800000000000,380827400000000000,-3236183586000000000,1359061200000000000,351755400000000000,294606800000000000,113617800000000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-120852084000000000,-702430236000000000,-124542453000000000,-530032998000000000,-723162309000000000,108970896000000000,279122800000000000,353098400000000000,353098400000000000,12421242000000000,351755400000000000,113507200000000000,450489600000000000,222591600000000000,162202800000000000,303697800000000000,-2238624795000000000,2666724000000000000,279133158000000000,-1663047243000000000,705833400000000000,113617800000000000,1704219600000000000,336871800000000000,-639693963000000000,-639693963000000000,562879800000000000,353098400000000000,380827400000000000,162202800000000000,268644600000000000,279122800000000000,705833400000000000,336871800000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 47 6604977295231987393654585896 [43035,-59722]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,235,0,1,601,1,473,57,57,0,171,1,201,0,0,0,0,1,0,1,0,187,0,0,0,1,153,235,0,1,473,0,171,1,361,1,137,1,0,1,0,299,0,1,617,1,521,9,9,0,251,1,281,0,0,0,0,1,0,1,0,267,0,0,0,1,233,299,0,1,521,0,251,1,505,1,217,1,0,1,0,507,0,1,585,1,537,489,489,0,409,1,41,0,0,0,0,1,0,1,0,27,0,0,0,1,473,1,441,1,409,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,329,1,313,0,0,523,0,683,0,1,745,1,729,569,569,553,121,1,665,105,105,89,379,491,489,651,345,715,0,395,395,1,0,507,0,1,697,1,633,73,73,0,0,1,457,0,0,0,0,1,0,1,0,427,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 0) 2) PascalGrowth21Case_0_2.target PascalGrowth21Case_0_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 0) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_0_2.nonnegative x hx

end PascalGrowth21Case_0_2

namespace PascalGrowth21Case_0_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,540208,508464,540145,541169,542193,539153,540177,507441,540209,572977,475697,508465,509489,540178,473650,507442,540210,508498,509522,540211,509555,508532,508566].map vector).toArray
def target : Form := ⟨![28996806330000000000,30205176813000000000,26476120545000000000,12024492399000000000], terms basis [-3236183586000000000,-3236183586000000000,6471720000000000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-120852084000000000,-702430236000000000,-124542453000000000,-530032998000000000,-723162309000000000,108970896000000000,12421242000000000,1059960000000000000,1446180000000000000,-1628112795000000000,603538758000000000,-1052535243000000000,-639693963000000000,-639693963000000000,2680380000000000000,1279260000000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 24 88036427694208 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,155,0,1,329,1,281,25,25,0,91,1,121,0,0,0,0,1,0,1,0,107,0,0,0,1,73,155,0,1,281,0,91,1,233,1,57,1,0,1,0,219,0,1,345,1,313,9,9,0,171,1,201,0,0,0,0,1,0,1,0,187,0,0,0,1,153,219,0,1,313,0,171,1,297,1,137,1,0,1,0,299,0,1,377,1,361,41,41,0,0,1,265,0,0,0,0,1,0,1,0,251,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 0) 3) PascalGrowth21Case_0_3.target PascalGrowth21Case_0_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 0) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_0_3.nonnegative x hx

end PascalGrowth21Case_0_3

namespace PascalGrowth21Case_1_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,408112,440880,473648,506416,539184,474672,507440,540208,572976,508464,509488,440912,506448,474704,540240,573008,507377,541169,574961,473617,507409,474673,507441,540209,475697,508465,509489,438802,472594,474642,507410,540178,572946,508434,509458,408114,440882,473650,506418,539186,474674,507442,540210,572978,508466,509490,508498,509522,508530,509554,508562,507443,509555,440916,506452,474708,540244,573012,508532,509556,508566].map vector).toArray
def target : Form := ⟨![-977168956560000000,-113445606000000000,-6917369534460000000,-10843383221520000000], terms basis [-712631256000000000,630725071140000000,1321531874820000000,384420636000000000,3190810357080000000,249654553380000000,713023141020000000,-4683097026000000000,601975776660000000,658591635420000000,2374517186820000000,707643373740000000,522601618440000000,212726606940000000,661106134320000000,658591635420000000,212519530560000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-124542453000000000,-702430236000000000,-120852084000000000,-306960693000000000,-559435938000000000,-22562256000000000,36927946440000000,46714918320000000,46714918320000000,12421242000000000,46537239420000000,15017002560000000,171656845920000000,56492533440000000,167661094860000000,351293283180000000,102187764000000000,848190094920000000,66363868620000000,189537796980000000,-2012735355000000000,160018877340000000,175068662580000000,957671055180000000,350805736260000000,-565769025000000000,-667956789000000000,848190094920000000,175737073680000000,56547579060000000,-639693963000000000,-215541552000000000,138919417560000000,56547579060000000,175737073680000000,175068662580000000,56492533440000000,225468253080000000,46714918320000000,15031634940000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 3 ![0,1,0,1] 1 1 1
(.split 0 3 ![1,0,0,2] 1 2 1
(.split 2 3 ![0,0,1,1] 1 1 1
(.split 1 3 ![0,1,0,2] 1 1 1
(.leaf (unpack 62 7428236995011490878423525396041902760 [-8978,25485]))
(.split 1 2 ![0,1,1,2] 1 1 1
(.leaf (unpack 62 7095929362317333048538209149801343656 []))
(.leaf (unpack 62 7095929362239961796082872882620082856 []))))
(.split 2 1 ![0,1,1,1] 1 1 1
(.split 1 3 ![0,1,1,2] 1 1 1
(.leaf (unpack 62 7095929357365572891396688050209041064 [65210]))
(.leaf (unpack 62 7095929357288201638941351783019391656 [])))
(.leaf (unpack 62 7095929357365571784592043627628079784 [65529]))))
(.split 0 2 ![1,0,2,0] 1 2 1
(.split 2 1 ![0,1,1,1] 1 1 1
(.leaf (unpack 62 7097227430264896487154724849613875880 [-41523,-51233]))
(.leaf (unpack 62 7095929356746601764949353490177993384 [65511])))
(.split 0 1 ![1,1,0,1] 1 1 1
(.split 2 0 ![3,2,2,2] 1 2 1
(.split 2 1 ![3,3,2,3] 1 1 1
(.leaf (unpack 62 7089114466426757685599509473093035688 [58864,21471,33526]))
(.leaf (unpack 62 7089114466417010721178866525371967144 [56780,-65391])))
(.split 2 1 ![1,2,2,2] 1 2 1
(.split 0 1 ![3,3,2,3] 1 1 1
(.leaf (unpack 62 7089114466421922577228547333451755176 [50995,51337]))
(.leaf (unpack 62 7089114466421921982321050956318714536 [])))
(.leaf (unpack 62 7089114466427362148509316787604957864 [47924,62469]))))
(.split 0 3 ![2,0,0,1] 3 1 2
(.split 2 1 ![3,2,2,2] 1 2 1
(.leaf (unpack 62 7089114466417010721178866525371967144 [56780,-65391]))
(.leaf (unpack 62 7089114466417086280195513946382674600 [56707,64955,-7670])))
(.split 2 1 ![3,2,2,2] 1 2 1
(.split 0 2 ![4,1,1,1] 5 1 2
(.split 0 2 ![2,1,1,1] 1 2 5
(.leaf (unpack 62 7089114466417010720025945020756731560 [-53741]))
(.leaf (unpack 62 7089114466416991830848243918193372840 [-39897,61638])))
(.split 0 1 ![2,1,0,1] 1 1 1
(.leaf (unpack 62 7089114466416996552638266035535161000 [31975]))
(.leaf (unpack 62 7089114466416987107833242685098239656 []))))
(.split 0 1 ![4,1,1,1] 5 1 2
(.split 0 2 ![6,1,5,1] 1 2 1
(.leaf (unpack 62 7089114466417161835753396849336527528 [-46806]))
(.leaf (unpack 62 7089114466417029609491876499270544040 [49617])))
(.leaf (unpack 62 7089114466416987107833242687250246312 [52735,29840]))))))))
(.split 1 2 ![0,1,1,0] 1 1 1
(.split 0 2 ![1,0,2,0] 1 2 1
(.split 2 3 ![0,1,1,1] 1 1 1
(.leaf (unpack 62 7097227430264896487154724849612827304 [-41523,-51233]))
(.leaf (unpack 62 7095929356127631745306663352727906984 [65529])))
(.split 0 3 ![1,1,0,1] 1 1 1
(.split 2 0 ![3,2,2,2] 1 2 1
(.split 2 3 ![3,3,2,3] 1 1 1
(.leaf (unpack 62 7089114466426757690211195491376770728 [35262,44032]))
(.leaf (unpack 62 7089114466417010721178866525228314280 [-36098])))
(.split 2 3 ![1,2,2,2] 1 2 1
(.split 0 3 ![3,3,2,3] 1 1 1
(.leaf (unpack 62 7089114466421922577228547333383597736 [-60689,51337]))
(.leaf (unpack 62 7089114466426757690211195491443878568 [4544])))
(.leaf (unpack 62 7089114466417690746564085772633647784 [49159]))))
(.split 2 3 ![3,2,2,2] 1 2 1
(.split 0 2 ![4,1,1,1] 5 1 2
(.split 0 2 ![2,1,1,1] 1 2 5
(.leaf (unpack 62 7089114466417010720025945020621467304 [-36098]))
(.leaf (unpack 62 7089114466416991830848243918326539944 [-58200,61638])))
(.split 0 3 ![2,1,0,1] 1 1 1
(.leaf (unpack 62 7089114466416996552638266035534114472 [50105,17614]))
(.leaf (unpack 62 7089114466416987107833242684757453480 []))))
(.split 0 3 ![4,1,1,1] 5 1 2
(.split 0 2 ![6,1,5,1] 1 2 1
(.leaf (unpack 62 7089114466417086279042592439618906792 []))
(.leaf (unpack 62 7089114466417029609491876499269495464 [49617])))
(.split 0 1 ![2,1,1,0] 2 1 1
(.leaf (unpack 62 7089114466416987108193530672462834344 []))
(.leaf (unpack 62 7089114466416987107833242693683260072 [-11086])))))))
(.split 0 3 ![2,1,0,1] 2 1 1
(.split 0 2 ![2,2,1,1] 1 1 1
(.split 0 3 ![2,4,1,3] 1 2 1
(.split 2 3 ![0,2,1,1] 1 1 1
(.leaf (unpack 62 7089114466417086873950088816416335784 [24799,23840]))
(.leaf (unpack 62 7089114466417010725790552543404042152 [-12339,32364])))
(.leaf (unpack 62 7089114466417010725790552543404042152 [-12339,32364])))
(.split 0 3 ![1,1,0,1] 1 1 2
(.split 2 3 ![2,4,1,3] 1 2 1
(.leaf (unpack 62 7089114466417012496677983619504220072 [19882,15707]))
(.leaf (unpack 62 7089114466417029610644798003557509032 [10183,-41455,-44342])))
(.leaf (unpack 62 7089114466416996552638266035265677224 [5782,-44039]))))
(.split 0 2 ![2,1,1,0] 2 1 1
(.split 3 2 ![2,2,1,1] 1 1 1
(.leaf (unpack 62 7089114466416987108193530672110188456 [-51871,2666]))
(.leaf (unpack 62 7089114466416987107833242701954099112 [1481,-64552])))
(.leaf (unpack 62 7089114466416987107833242684774229928 [-29893,34056]))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,379,0,1,841,1,681,121,121,0,315,1,345,0,0,0,0,1,0,1,0,331,0,0,0,1,297,379,0,1,681,0,315,1,505,1,281,1,0,0,0,0,0,1,1,1,1,1,1,411,363,1,1,427,427,779,763,1,0,9,0,0,0,859,859,441,377,0,0,1,1,411,363,1,1,1,393,9,0,0,121,0,57,27,1,43,1,75,75,91,219,107,1,139,139,155,251,171,169,187,233,0,201,267,267,1,121,761,57,1,555,1,731,795,795,0,827,1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,745,1,171,169,811,0,0,0,569,569,1,0,0,0,1,1,1,1,1,1,0,1,1,137,0,0,0,0,1,0,1,0,91,0,0,0,0,681,0,617,587,1,603,1,635,635,651,891,667,1,699,699,715,923,731,729,747,905,0,873,939,939,1,681,761,617,1,1,1,171,955,955,0,987,1,0,0,0,0,0,1,0,1,473,1,457,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,185,523,731,729,971,489,0,0,539,539,1,0,0,0,1,1,1,1,1,1,0,555,1,697,0,0,0,0,1,0,1,0,651,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 1) 0) PascalGrowth21Case_1_0.target PascalGrowth21Case_1_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 1) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_1_0.nonnegative x hx

end PascalGrowth21Case_1_0

namespace PascalGrowth21Case_1_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,473648,539184,507440,540208,508464,509488,507377,541169,574961,473617,507409,474673,507441,540209,475697,508465,509489,438802,472594,474642,507410,540178,572946,508434,509458,408114,440882,473650,506418,539186,474674,507442,540210,572978,508466,509490,508498,509522,508530,509554,508562,507443,509555,440916,506452,474708,540244,573012,508532,509556,508566].map vector).toArray
def target : Form := ⟨![28830430035000000000,21872871226000000000,9163563372000000000,321924085000000000], terms basis [-712631256000000000,128140212000000000,117231576000000000,-3718488066000000000,159947508000000000,1056828504000000000,147737268000000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-124542453000000000,-702430236000000000,-120852084000000000,-306960693000000000,-559435938000000000,-22562256000000000,117231576000000000,148301328000000000,148301328000000000,12421242000000000,147737268000000000,47673024000000000,285156108000000000,89670688000000000,266128722000000000,557608386000000000,196265388000000000,1346333484000000000,136502298000000000,300853646000000000,-2366832315000000000,296515910000000000,277886766000000000,1722238710000000000,556834502000000000,-471691401000000000,-667956789000000000,1346333484000000000,278947736000000000,89758062000000000,-639693963000000000,-215541552000000000,220507012000000000,89758062000000000,278947736000000000,277886766000000000,89670688000000000,715772232000000000,148301328000000000,47719476000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 52 7084118838320047333339606067480 [-57061]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,219,0,1,681,1,521,57,57,0,155,1,185,0,0,0,0,1,0,1,0,171,0,0,0,1,137,219,0,1,521,0,155,1,345,1,121,1,0,0,0,0,0,1,1,1,1,1,1,251,203,1,1,267,267,619,603,1,0,9,0,0,0,699,699,281,217,0,0,1,1,251,203,1,1,1,233,9,0,1,57,601,25,1,395,1,571,635,635,0,667,1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,585,1,91,89,651,0,0,0,409,409,1,0,0,0,1,1,1,1,1,1,0,1,1,73,0,0,0,0,1,0,1,0,43,0,0,0,0,521,0,457,427,1,443,1,475,475,491,731,507,1,539,539,555,763,571,569,587,745,0,713,779,779,1,521,601,457,1,1,1,91,795,795,0,827,1,0,0,0,0,0,1,0,1,313,1,297,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,105,363,571,569,811,329,0,0,379,379,1,0,0,0,1,1,1,1,1,1,0,395,1,537,0,0,0,0,1,0,1,0,491,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 1) 1) PascalGrowth21Case_1_1.target PascalGrowth21Case_1_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 1) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_1_1.nonnegative x hx

end PascalGrowth21Case_1_1

namespace PascalGrowth21Case_1_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,539184,507440,540208,508464,509488,507377,541169,574961,473617,507409,474673,507441,540209,475697,508465,509489,438802,472594,474642,507410,540178,572946,508434,473650,539186,507442,540210,508466,508498,509522,507443,509555,508532,509556,508566].map vector).toArray
def target : Form := ⟨![39407578559000000000,38604415842000000000,17430002502000000000,7264959481000000000], terms basis [-712631256000000000,279122800000000000,-3236183586000000000,380827400000000000,705833400000000000,351755400000000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-124542453000000000,-702430236000000000,-120852084000000000,-306960693000000000,-559435938000000000,-22562256000000000,279122800000000000,353098400000000000,353098400000000000,12421242000000000,351755400000000000,113507200000000000,90606600000000000,162202800000000000,222591600000000000,-2238624795000000000,303697800000000000,962504400000000000,-505753989000000000,-667956789000000000,-639693963000000000,-215541552000000000,1704219600000000000,353098400000000000,113617800000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 36 3099236133164411792008 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,203,0,1,505,1,425,41,41,0,139,1,169,0,0,0,0,1,0,1,0,155,0,0,0,1,121,203,0,1,425,0,139,1,329,1,105,1,0,0,0,0,0,1,1,1,1,1,1,235,187,1,1,251,251,491,475,1,0,9,0,0,0,523,523,265,201,0,0,1,1,235,187,1,1,1,217,9,0,1,0,0,0,1,1,1,1,1,1,0,1,1,57,0,0,0,0,1,0,1,0,27,0,0,0,1,425,473,393,1,1,1,75,539,539,0,571,1,0,0,0,0,0,1,0,1,297,1,281,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,89,347,459,457,555,313,0,0,363,363,1,0,0,0,1,1,1,1,1,1,0,379,1,441,0,0,0,0,1,0,1,0,411,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 1) 2) PascalGrowth21Case_1_2.target PascalGrowth21Case_1_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 1) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_1_2.nonnegative x hx

end PascalGrowth21Case_1_2

namespace PascalGrowth21Case_1_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,507440,507377,541169,574961,473617,507409,474673,507441,540209,475697,508465,509489,507410,508434,539186,507442,540210,508498,509522,507443,509555].map vector).toArray
def target : Form := ⟨![46777077759000000000,50081188242000000000,23275370502000000000,13354500681000000000], terms basis [-712631256000000000,-3236183586000000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-124542453000000000,-702430236000000000,-120852084000000000,-306960693000000000,-559435938000000000,-22562256000000000,12421242000000000,431460000000000000,1059960000000000000,-1628112795000000000,1446180000000000000,-667956789000000000,-667956789000000000,-639693963000000000,-215541552000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 22 18522046496 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,139,0,1,329,1,265,25,25,0,75,1,105,0,0,0,0,1,0,1,0,91,0,0,0,1,57,139,0,1,265,0,75,1,217,1,41,1,0,0,0,0,0,1,1,1,1,1,1,171,123,1,1,187,187,315,299,1,0,9,0,0,0,347,347,201,137,0,0,1,1,171,123,1,1,1,153,9,0,1,0,0,0,1,1,1,1,1,1,0,235,1,281,0,0,0,0,1,0,1,0,251,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 1) 3) PascalGrowth21Case_1_3.target PascalGrowth21Case_1_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 1) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_1_3.nonnegative x hx

end PascalGrowth21Case_1_3

namespace PascalGrowth21Case_2_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,472624,473648,506416,571952,507440,540208,572976,475696,508464,476720,509488,510512,507472,508496,511568,539121,540145,541169,539153,540177,474673,507441,540209,572977,508465,509489,472594,570898,506386,507410,540178,508434,511506,472626,473650,506418,571954,507442,540210,572978,475698,508466,476722,509490,510514,573010,508498,509522,474738,605810,475762,508530,509554,510578,511634,540211,509555,507476,508500,511572,474740,605812,475764,508532,509556,510580,509588,476852,510644,511700,511638,476854,510646,511704].map vector).toArray
def target : Form := ⟨![-9287444572680000000,-7475333247000000000,-14623081489860000000,3365842400520000000], terms basis [-243962196000000000,630725071140000000,46537239420000000,1321531874820000000,93381758820000000,751999620660000000,-243962196000000000,50383465020000000,661106134320000000,2341070026920000000,559529564880000000,763406606040000000,1321531874820000000,537633253380000000,661106134320000000,630725071140000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,-530032998000000000,108970896000000000,-702430236000000000,-530032998000000000,-723162309000000000,-120852084000000000,56492533440000000,167661094860000000,175068662580000000,51959581380000000,-667956789000000000,93429836640000000,44568139140000000,167661094860000000,175068662580000000,351293283180000000,351293283180000000,336163601340000000,-565769025000000000,189537796980000000,175737073680000000,831846025080000000,148735707120000000,202930869960000000,351293283180000000,102187764000000000,-1437157803000000000,14742594000000000,15031634940000000,36927946440000000,175737073680000000,225468253080000000,189537796980000000,93381758820000000,44568139140000000,-215541552000000000,-639693963000000000,195466996620000000,175737073680000000,167661094860000000,56547579060000000,138919417560000000,46714918320000000,848190094920000000,50383465020000000,24822999180000000,102187764000000000,138919417560000000,351293283180000000,167661094860000000,11847226860000000,36927946440000000,93381758820000000,44568139140000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 0 2 ![1,0,1,0] 1 1 1
(.split 1 3 ![0,1,0,2] 1 2 1
(.split 0 3 ![1,0,1,2] 1 2 1
(.leaf (unpack 75 475749363881908111290455649110483259371457192 [-51840]))
(.split 0 2 ![1,0,2,0] 1 1 1
(.split 1 2 ![0,1,3,2] 1 3 1
(.split 0 2 ![1,0,3,0] 1 1 1
(.leaf (unpack 75 475749278811311310429260335510188688693430952 [-27372]))
(.leaf (unpack 75 475749225559113456692498866110881110737717928 [])))
(.leaf (unpack 75 475749230876025439841833764283026385256745640 [28734])))
(.leaf (unpack 75 475749230876025122919455631118043037333883560 [-16524]))))
(.split 3 2 ![0,1,3,2] 1 3 1
(.split 0 2 ![1,0,2,0] 1 1 1
(.split 1 2 ![0,1,1,0] 1 1 1
(.split 0 2 ![1,0,3,0] 1 1 1
(.leaf (unpack 75 475749278811311310429260335510188688425257640 [17499,-27372]))
(.leaf (unpack 75 475749230876026712435731668916646577065331368 [-992])))
(.split 1 3 ![0,3,3,2] 2 1 1
(.leaf (unpack 75 475749230876025122919512300668759046134074024 []))
(.leaf (unpack 75 475749230876025122919587858532484891737950888 [-55904]))))
(.split 1 3 ![0,3,3,2] 2 1 1
(.leaf (unpack 75 475749230876025122919436741652111558484593320 []))
(.leaf (unpack 75 475749230876025122919455631118025444879207080 [-57863,-28453]))))
(.split 0 3 ![1,1,1,2] 1 1 1
(.split 1 2 ![0,3,3,2] 2 1 1
(.leaf (unpack 75 475749230876025122924366911859893115123813032 [-42420,-2768]))
(.leaf (unpack 75 475749230876025122924253575136361837610551720 [38877,-39476])))
(.split 0 2 ![3,1,6,2] 3 1 1
(.split 1 2 ![0,3,3,2] 2 1 1
(.leaf (unpack 75 475749230876025439836998079451312010718497448 []))
(.leaf (unpack 75 475749230876025122919417853339101653297416872 [37228,-33185])))
(.leaf (unpack 75 475749230876025122919417852186180079904017064 [40735,56270]))))))
(.split 1 3 ![0,1,0,2] 1 2 1
(.split 0 3 ![1,0,0,2] 1 2 1
(.split 2 3 ![1,0,1,2] 1 2 1
(.leaf (unpack 75 498137178831499368412377432324560250315884968 []))
(.leaf (unpack 75 475749230876025122919417852186180080172173992 [])))
(.split 0 1 ![3,1,0,2] 3 1 1
(.leaf (unpack 75 475749230876025122919414310195127553638435496 [-1056,-31077]))
(.split 0 2 ![2,0,1,0] 1 1 1
(.leaf (unpack 75 475749230876025122919411653863980939463002792 [-59698]))
(.leaf (unpack 75 475749230876025122919411653701851352877664936 [])))))
(.split 0 3 ![3,1,0,2] 3 1 1
(.split 1 3 ![0,2,0,1] 3 1 2
(.split 2 0 ![5,1,2,2] 2 1 1
(.leaf (unpack 75 475749230876025122919413129459391716540434856 []))
(.leaf (unpack 75 475749230876025122919413129891737212112751272 [-13426,42340,-52385])))
(.split 0 2 ![5,1,2,2] 1 2 1
(.leaf (unpack 75 475749230876025122919411949011886118547655336 [22847,-29727]))
(.leaf (unpack 75 475749230876025122919411653719865751121054376 [30315,8068]))))
(.split 0 2 ![2,0,1,0] 1 1 1
(.split 3 2 ![5,1,2,2] 1 2 1
(.leaf (unpack 75 475749230876025122919411653809937743666383528 [9840,-48208]))
(.leaf (unpack 75 475749230876025122919411653701851352609491624 [13884])))
(.leaf (unpack 75 475749230876025122919411653701851352611588776 [21762,16089]))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,315,267,1,1,331,331,635,507,1,0,105,0,0,0,907,907,377,281,0,0,1,1,315,267,1,1,1,297,105,0,1,1,363,379,1,921,1,761,0,0,0,0,1,409,0,0,0,0,1,0,1,9,347,395,0,0,1,1,363,379,1,761,0,0,1,777,1,425,1,9,1,1,11,105,27,249,59,201,0,0,0,0,91,185,0,0,0,0,155,153,139,233,171,217,0,0,1,1,745,105,1,459,1,603,0,0,0,0,1,651,0,0,0,0,1,0,1,0,1001,0,0,0,763,0,1083,0,1,1129,1,1113,1033,1033,985,937,1,857,617,617,569,473,155,153,827,0,1099,0,441,441,1,0,779,0,1,889,1,873,681,681,0,489,1,185,0,0,0,0,1,0,1,0,171,0,0,0,1,1,11,633,555,969,587,729,0,0,0,0,619,713,0,0,0,0,683,681,667,953,699,937,0,0,1,1,745,633,1,537,1,75,0,0,0,0,1,123,0,0,0,0,1,0,1,521,809,489,0,0,763,0,1083,0,1,1193,1,1177,841,841,793,217,1,1049,89,89,41,0,683,681,1019,521,1163,0,0,0,1,0,779,0,1,1145,1,1065,153,153,0,0,1,713,0,0,0,0,1,0,1,0,699,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 2) 0) PascalGrowth21Case_2_0.target PascalGrowth21Case_2_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 2) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_2_0.nonnegative x hx

end PascalGrowth21Case_2_0

namespace PascalGrowth21Case_2_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,473648,571952,507440,540208,572976,508464,476720,509488,507472,539121,540145,541169,539153,540177,474673,507441,540209,572977,508465,509489,472594,570898,506386,507410,540178,508434,511506,472626,473650,506418,571954,507442,540210,572978,475698,508466,476722,509490,510514,573010,508498,509522,474738,605810,475762,508530,509554,510578,511634,540211,509555,507476,508500,511572,474740,605812,475764,508532,509556,510580,509588,476852,510644,511700,511638,476854,510646,511704].map vector).toArray
def target : Form := ⟨![12896143548000000000,5011166909000000000,-10719818495000000000,6202827526000000000], terms basis [-500242620000000000,147737268000000000,296450028000000000,123734856000000000,-500242620000000000,159947508000000000,1045781328000000000,117231576000000000,159947508000000000,47719476000000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,-530032998000000000,108970896000000000,-702430236000000000,-530032998000000000,-723162309000000000,-120852084000000000,89670688000000000,266128722000000000,277886766000000000,164951052000000000,-667956789000000000,296602656000000000,141486156000000000,266128722000000000,277886766000000000,557608386000000000,557608386000000000,533593018000000000,-471691401000000000,300853646000000000,278947736000000000,1880402556000000000,267251248000000000,364630184000000000,557608386000000000,196265388000000000,-1791254763000000000,82867770000000000,47719476000000000,117231576000000000,278947736000000000,715772232000000000,300853646000000000,296450028000000000,141486156000000000,-215541552000000000,-639693963000000000,310265074000000000,278947736000000000,266128722000000000,89758062000000000,220507012000000000,148301328000000000,1346333484000000000,159947508000000000,118204758000000000,196265388000000000,220507012000000000,557608386000000000,266128722000000000,56415366000000000,117231576000000000,296450028000000000,141486156000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 69 116149887233500366748207591655709308709032 [-52013,-18448]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,219,171,1,1,235,235,539,411,1,0,73,0,0,0,811,811,281,185,0,0,1,1,219,171,1,1,1,201,73,0,1,1,267,283,1,825,1,665,0,0,0,0,1,313,0,0,0,0,1,0,1,9,251,299,0,0,1,1,267,283,1,665,0,0,1,681,1,329,1,9,1,1,649,73,1,363,1,507,0,0,0,0,1,555,0,0,0,0,1,0,1,0,905,0,0,0,667,0,987,0,1,1033,1,1017,937,937,889,841,1,761,521,521,473,377,107,105,731,0,1003,0,345,345,1,0,683,0,1,793,1,777,585,585,0,393,1,137,0,0,0,0,1,0,1,0,123,0,0,0,1,1,11,537,459,873,491,633,0,0,0,0,523,617,0,0,0,0,587,585,571,857,603,841,0,0,1,1,649,537,1,441,1,43,0,0,0,0,1,91,0,0,0,0,1,0,1,425,713,393,0,0,667,0,987,0,1,1097,1,1081,745,745,697,153,1,953,57,57,25,0,587,585,923,425,1067,0,0,0,1,0,683,0,1,1049,1,969,105,105,0,0,1,617,0,0,0,0,1,0,1,0,603,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 2) 1) PascalGrowth21Case_2_1.target PascalGrowth21Case_2_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 2) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_2_1.nonnegative x hx

end PascalGrowth21Case_2_1

namespace PascalGrowth21Case_2_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,473648,571952,507440,540208,572976,508464,476720,509488,507472,539121,540145,541169,539153,540177,474673,507441,540209,572977,508465,509489,507410,540178,508434,511506,540210,508466,476722,509490,573010,508498,509522,474738,605810,508530,510578,511634,540211,509555,475764,509556,510580,509588,511638,476854,510646,511704].map vector).toArray
def target : Form := ⟨![21195893976000000000,16375797387000000000,-7268331879000000000,8030304190000000000], terms basis [-628382832000000000,351755400000000000,705833400000000000,294606800000000000,-628382832000000000,380827400000000000,1359061200000000000,279122800000000000,380827400000000000,113617800000000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,-530032998000000000,108970896000000000,-702430236000000000,-530032998000000000,-723162309000000000,-120852084000000000,392740600000000000,-667956789000000000,706196800000000000,336871800000000000,-505753989000000000,2666724000000000000,222591600000000000,303697800000000000,162202800000000000,-1663047243000000000,279133158000000000,113617800000000000,279122800000000000,1704219600000000000,705833400000000000,336871800000000000,-215541552000000000,-639693963000000000,353098400000000000,380827400000000000,562879800000000000,162202800000000000,268644600000000000,279122800000000000,705833400000000000,336871800000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 47 6602555046834308900230621352 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,219,171,1,1,235,235,411,363,1,0,73,0,0,0,603,603,281,185,0,0,1,1,219,171,1,1,1,201,73,0,1,1,267,283,1,617,1,489,0,0,0,0,1,313,0,0,0,0,1,0,1,9,251,299,0,0,1,1,267,283,1,489,0,0,1,505,1,329,1,9,1,0,507,0,1,585,1,569,425,425,0,345,1,137,0,0,0,0,1,0,1,0,123,0,0,0,1,1,473,409,1,393,1,43,0,0,0,0,1,91,0,0,0,0,1,0,1,377,537,345,0,0,491,0,683,0,1,745,1,729,553,553,521,153,1,649,57,57,25,0,427,425,635,377,715,0,0,0,1,0,507,0,1,697,1,665,105,105,0,0,1,457,0,0,0,0,1,0,1,0,443,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 2) 2) PascalGrowth21Case_2_2.target PascalGrowth21Case_2_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 2) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_2_2.nonnegative x hx

end PascalGrowth21Case_2_2

namespace PascalGrowth21Case_2_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,540208,508464,539121,540145,541169,539153,540177,474673,507441,540209,572977,508465,509489,540178,540210,476722,509490,508498,509522,540211,509555,510580,511638].map vector).toArray
def target : Form := ⟨![27001066776000000000,26618558187000000000,-5488035279000000000,9822182190000000000], terms basis [-628382832000000000,-628382832000000000,6471720000000000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,-530032998000000000,108970896000000000,-702430236000000000,-530032998000000000,-723162309000000000,-120852084000000000,-667956789000000000,-667956789000000000,1059960000000000000,1446180000000000000,-1052535243000000000,603538758000000000,-215541552000000000,-639693963000000000,2680380000000000000,1279260000000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 24 88257283491872 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,107,59,1,1,123,123,251,235,1,0,25,0,0,0,331,331,169,73,0,0,1,1,107,59,1,1,1,89,25,0,1,1,155,171,1,345,1,297,0,0,0,0,1,201,0,0,0,0,1,0,1,9,139,187,0,0,1,1,155,171,1,297,0,0,1,313,1,217,1,9,1,0,315,0,1,377,1,361,41,41,0,0,1,281,0,0,0,0,1,0,1,0,267,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 2) 3) PascalGrowth21Case_2_3.target PascalGrowth21Case_2_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 2) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_2_3.nonnegative x hx

end PascalGrowth21Case_2_3

namespace PascalGrowth21Case_3_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,409136,507440,540208,572976,442928,475696,508464,476720,509488,510512,443984,476752,511568,507377,540145,572913,475665,508433,474673,507441,540209,475697,508465,509489,506386,474642,507410,540178,605714,638482,508434,443922,476690,409138,507442,540210,572978,442930,475698,508466,476722,509490,510514,508498,509522,509554,510578,511634,509491,509555,443988,476756,511572,509556,510580,511638].map vector).toArray
def target : Form := ⟨![-725327520960000000,3022187094000000000,-2727259106700000000,-11021728125000000000], terms basis [-243962196000000000,630725071140000000,707643373740000000,537633253380000000,12417889680000000,1321531874820000000,713023141020000000,2374517186820000000,384420636000000000,-4683097026000000000,3190810357080000000,522601618440000000,661106134320000000,212726606940000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,-702430236000000000,56492533440000000,46714918320000000,171656845920000000,175068662580000000,175737073680000000,138919417560000000,12421242000000000,36927946440000000,46714918320000000,167661094860000000,350805736260000000,142915168620000000,46714918320000000,351293283180000000,189537796980000000,957671055180000000,102187764000000000,-2012735355000000000,848190094920000000,-667956789000000000,-565769025000000000,175737073680000000,848190094920000000,56547579060000000,-639693963000000000,-215541552000000000,138919417560000000,175737073680000000,56547579060000000,46714918320000000,225468253080000000,15031634940000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 3 ![0,1,0,1] 1 1 1
(.split 2 3 ![0,0,1,1] 1 1 1
(.split 0 3 ![1,0,0,2] 1 2 1
(.split 1 3 ![0,1,0,2] 1 1 1
(.split 1 3 ![0,1,0,3] 1 1 1
(.leaf (unpack 57 8569466777966367745154118053964200 [61061,26698]))
(.leaf (unpack 57 6946829443832819837548441448393192 [14908])))
(.leaf (unpack 57 6946829366456844943667312537545064 [])))
(.split 0 2 ![2,0,1,1] 2 1 1
(.split 0 3 ![3,0,1,3] 1 1 1
(.split 0 2 ![3,0,4,6] 1 3 1
(.leaf (unpack 57 6946829366456844943667312537545128 []))
(.leaf (unpack 57 6931617558045180371234722924374504 [-25665,46232])))
(.split 0 1 ![2,1,1,2] 1 1 1
(.split 3 2 ![3,0,4,6] 1 3 1
(.leaf (unpack 57 6931617558043999779614005512022376 [27859]))
(.leaf (unpack 57 6921476348406466072271895271746024 [21446,-14682,33302])))
(.leaf (unpack 57 6921476348406392285295600433539496 [-1494,10902]))))
(.split 0 1 ![2,1,0,1] 2 1 1
(.split 2 3 ![3,0,1,3] 1 1 1
(.split 0 1 ![1,1,0,1] 1 1 2
(.leaf (unpack 57 6921476348104239227928356497566056 [-27429]))
(.split 0 3 ![3,1,0,3] 1 1 1
(.leaf (unpack 57 6921476348104234580213541051214184 []))
(.leaf (unpack 57 6921476348179718652459560909056360 [56908]))))
(.split 0 1 ![1,1,0,1] 1 1 2
(.split 2 1 ![2,1,1,2] 1 1 1
(.leaf (unpack 57 6921476348708697491146755546458600 [60807,-19464,9135]))
(.leaf (unpack 57 6921476348104160788733646586685928 [26864,-11312])))
(.split 0 3 ![11,4,1,7] 4 1 1
(.leaf (unpack 57 6921476348179718652459560910105064 [14355,-22202,-11293]))
(.leaf (unpack 57 6921476348028621371751805972818280 [-14304,32065])))))
(.split 0 3 ![2,0,0,1] 3 1 2
(.split 2 3 ![3,0,1,3] 1 1 1
(.split 1 3 ![3,1,0,3] 1 1 1
(.leaf (unpack 57 6921476348104160793237246280116520 []))
(.leaf (unpack 57 6921476348028602925007732060891496 [])))
(.split 1 3 ![11,4,1,7] 4 1 1
(.leaf (unpack 57 6921476348179700205715487200553384 [-42672,61092]))
(.leaf (unpack 57 6921476348028879626168838174976360 [-14585,25081,-64524]))))
(.leaf (unpack 57 6921476348028289330358478932453864 [-31271,-33539]))))))
(.split 0 1 ![1,1,0,1] 1 1 1
(.split 2 0 ![1,1,1,1] 1 1 1
(.leaf (unpack 57 6921476348104234617368237992749416 [39133,6222]))
(.leaf (unpack 57 6921476348406475277629533598165480 [-14748,-58356])))
(.split 0 3 ![2,0,1,1] 2 1 1
(.split 1 2 ![1,1,1,1] 1 1 1
(.leaf (unpack 57 6921476348104160812377544611506600 []))
(.leaf (unpack 57 6921476348104234617368237992749416 [54077,49386])))
(.split 0 1 ![2,1,0,1] 1 1 1
(.split 0 2 ![2,1,2,1] 1 2 1
(.split 1 2 ![1,1,1,1] 1 1 1
(.leaf (unpack 57 6921476348028584501911954620787368 []))
(.leaf (unpack 57 6921476348028621378507205394999656 [55409,55101])))
(.leaf (unpack 57 6921476348028584478263658534840680 [])))
(.split 1 2 ![2,1,2,1] 1 2 1
(.leaf (unpack 57 6921476348028289330358478942874280 [-52222]))
(.leaf (unpack 57 6921476348028289330358478947133928 [-31271,35752])))))))
(.split 0 3 ![2,1,0,1] 2 1 1
(.split 0 3 ![1,1,0,1] 1 1 2
(.split 2 0 ![1,1,1,1] 1 1 1
(.leaf (unpack 57 6921476357775645784845389877373288 [-2897,24326]))
(.leaf (unpack 57 6921476348708702264962360540293608 [-2878,29084,-31396])))
(.split 0 2 ![2,1,2,1] 1 2 1
(.split 3 2 ![1,1,1,1] 1 1 1
(.leaf (unpack 57 6921476348028584483893158064777640 []))
(.leaf (unpack 57 6921476348028621378507205394983272 [55409,55101])))
(.leaf (unpack 57 6921476348028621371751805953927528 [64397]))))
(.split 3 2 ![2,1,2,1] 1 2 1
(.leaf (unpack 57 6921476348028289330358478909303464 []))
(.leaf (unpack 57 6921476348028289330358478913563112 [-31271])))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,395,0,1,793,1,681,153,153,0,267,1,297,0,0,0,0,1,0,1,0,283,0,0,0,1,249,395,0,1,681,0,267,1,505,1,233,1,0,0,0,0,0,1,1,1,1,1,1,315,363,1,1,379,379,715,731,0,1,0,9,0,0,811,811,329,393,0,0,1,1,315,363,1,1,345,1,0,9,1,153,9,137,27,1,91,1,171,171,0,219,107,1,0,0,0,0,123,121,43,201,59,185,0,0,1,153,729,137,1,443,1,651,763,763,0,779,1,0,0,0,0,0,1,0,1,475,1,491,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,569,457,123,121,747,0,0,0,409,409,0,0,0,0,1,1,1,1,1,1,59,1,1,1,0,0,0,0,1,0,601,0,0,0,0,0,1,681,9,665,555,1,619,1,699,699,0,859,635,1,0,0,0,0,651,649,571,841,587,825,0,0,1,681,729,665,1,1,1,123,891,891,0,907,1,0,0,0,0,0,1,0,1,537,1,521,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,41,0,651,649,875,425,0,0,0,0,0,0,0,0,1,1,1,1,1,1,587,443,1,1,0,0,0,0,1,0,73,0,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 3) 0) PascalGrowth21Case_3_0.target PascalGrowth21Case_3_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 3) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_3_0.nonnegative x hx

end PascalGrowth21Case_3_0

namespace PascalGrowth21Case_3_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,507440,540208,572976,508464,476720,509488,507377,540145,572913,475665,508433,474673,507441,540209,475697,508465,509489,506386,474642,507410,540178,605714,638482,508434,443922,476690,409138,507442,540210,572978,442930,475698,508466,476722,509490,510514,508498,509522,509554,510578,511634,509491,509555,443988,476756,511572,509556,510580,511638].map vector).toArray
def target : Form := ⟨![29541231735000000000,22859678014000000000,10862751941000000000,-902084717000000000], terms basis [-500242620000000000,147737268000000000,47719476000000000,59132808000000000,1056828504000000000,128140212000000000,-3718488066000000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,-702430236000000000,89670688000000000,148301328000000000,285156108000000000,277886766000000000,278947736000000000,220507012000000000,12421242000000000,117231576000000000,148301328000000000,266128722000000000,556834502000000000,239534398000000000,148301328000000000,557608386000000000,300853646000000000,1722238710000000000,196265388000000000,-2366832315000000000,1346333484000000000,-667956789000000000,-471691401000000000,278947736000000000,1346333484000000000,89758062000000000,-639693963000000000,-215541552000000000,220507012000000000,278947736000000000,89758062000000000,148301328000000000,715772232000000000,47719476000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,1] 1 1 1
(.leaf (unpack 50 607217457517659326257987357272 [28644]))
(.leaf (unpack 50 422453390382604032341232878888 [])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,283,0,1,681,1,569,105,105,0,155,1,185,0,0,0,0,1,0,1,0,171,0,0,0,1,137,283,0,1,569,0,155,1,393,1,121,1,0,0,0,0,0,1,1,1,1,1,1,203,251,1,1,267,267,603,619,0,1,0,9,0,0,699,699,217,281,0,0,1,1,203,251,1,1,233,1,0,9,1,105,617,89,1,331,1,539,651,651,0,667,1,0,0,0,0,0,1,0,1,363,1,379,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,457,345,75,73,635,0,0,0,297,297,0,0,0,0,1,1,1,1,1,1,43,1,1,1,0,0,0,0,1,0,489,0,0,0,0,0,1,569,9,553,443,1,507,1,587,587,0,747,523,1,0,0,0,0,539,537,459,729,475,713,0,0,1,569,617,553,1,1,1,75,779,779,0,795,1,0,0,0,0,0,1,0,1,425,1,409,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,25,0,539,537,763,313,0,0,0,0,0,0,0,0,1,1,1,1,1,1,475,331,1,1,0,0,0,0,1,0,57,0,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 3) 1) PascalGrowth21Case_3_1.target PascalGrowth21Case_3_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 3) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_3_1.nonnegative x hx

end PascalGrowth21Case_3_1

namespace PascalGrowth21Case_3_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,507440,540208,572976,508464,509488,507377,540145,572913,475665,508433,474673,507441,540209,475697,508465,509489,474642,507410,508434,443922,476690,540210,572978,508466,476722,509490,508498,509522,509491,509555,509556,510580,511638].map vector).toArray
def target : Form := ⟨![40261568391000000000,38710043674000000000,24706548885000000000,6659535057000000000], terms basis [-628382832000000000,351755400000000000,113617800000000000,281584800000000000,705833400000000000,-3236183586000000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,-702430236000000000,353098400000000000,90606600000000000,12421242000000000,279122800000000000,353098400000000000,90606600000000000,353098400000000000,962504400000000000,162202800000000000,-2238624795000000000,-667956789000000000,-505753989000000000,-639693963000000000,-215541552000000000,353098400000000000,1704219600000000000,113617800000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 34 193693744793638675048 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,267,0,1,473,1,425,89,89,0,139,1,169,0,0,0,0,1,0,1,0,155,0,0,0,1,121,267,0,1,425,0,139,1,313,1,105,1,0,0,0,0,0,1,1,1,1,1,1,187,235,1,1,251,251,443,459,0,1,0,9,0,0,491,491,201,265,0,0,1,1,187,235,1,1,217,1,0,9,0,0,0,0,1,1,1,1,1,1,43,1,1,1,0,0,0,0,1,0,377,0,0,0,0,0,1,425,457,409,1,1,1,75,523,523,0,539,1,0,0,0,0,0,1,0,1,345,1,329,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,25,0,395,393,507,281,0,0,0,0,0,0,0,0,1,1,1,1,1,1,363,299,1,1,0,0,0,0,1,0,57,0,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 3) 2) PascalGrowth21Case_3_2.target PascalGrowth21Case_3_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 3) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_3_2.nonnegative x hx

end PascalGrowth21Case_3_2

namespace PascalGrowth21Case_3_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,572976,509488,507377,540145,572913,475665,508433,474673,507441,540209,475697,508465,509489,507410,508434,540210,509490,508498,509522,509491,509555].map vector).toArray
def target : Form := ⟨![50684733591000000000,50573284074000000000,37538155485000000000,11929372257000000000], terms basis [-628382832000000000,1340880000000000000,-3236183586000000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,-702430236000000000,431460000000000000,12421242000000000,431460000000000000,-1628112795000000000,-667956789000000000,-667956789000000000,-639693963000000000,-215541552000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 22 5369757828 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,219,0,1,329,1,281,41,41,0,91,1,121,0,0,0,0,1,0,1,0,107,0,0,0,1,73,219,0,1,281,0,91,1,249,1,57,1,0,0,0,0,0,1,1,1,1,1,1,139,187,1,1,203,203,299,315,0,1,0,9,0,0,347,347,153,217,0,0,1,1,139,187,1,1,169,1,0,9,0,0,0,0,1,1,1,1,1,1,267,235,1,1,0,0,0,0,1,0,25,0,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 3) 3) PascalGrowth21Case_3_3.target PascalGrowth21Case_3_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 3) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_3_3.nonnegative x hx

end PascalGrowth21Case_3_3

namespace PascalGrowth21Case_4_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,505392,440880,506416,539184,474672,507440,540208,475696,508464,509488,540240,508496,473585,507377,541169,473617,507409,474673,507441,540209,572977,508465,509489,407058,505362,506386,507410,540178,508434,505394,440882,506418,539186,474674,507442,540210,475698,508466,509490,474706,508498,509522,441970,573042,475762,508530,507443,509555,540244,508500,441972,573044,475764,508532,509620,509622].map vector).toArray
def target : Form := ⟨![-1439583149640000000,4521021003000000000,-4754910262440000000,-1905417932820000000], terms basis [-712631256000000000,630725071140000000,93381758820000000,1321531874820000000,46537239420000000,50383465020000000,-243962196000000000,751999620660000000,12417889680000000,3351999385080000000,227758241880000000,537633253380000000,12417889680000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,-530032998000000000,-702430236000000000,108970896000000000,-530032998000000000,-723162309000000000,120852084000000000,167661094860000000,56492533440000000,175068662580000000,-667956789000000000,51959581380000000,351474147360000000,167661094860000000,351293283180000000,351293283180000000,175068662580000000,189537796980000000,-565769025000000000,336163601340000000,46714918320000000,1454567866920000000,60543330120000000,102187764000000000,-2012735355000000000,12421242000000000,36927946440000000,15031634940000000,46714918320000000,848190094920000000,-215541552000000000,-639693963000000000,195466996620000000,46714918320000000,138919417560000000,56547579060000000,175737073680000000,225468253080000000,56547579060000000,15031634940000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 0 3 ![1,0,0,2] 1 2 1
(.split 1 3 ![0,1,0,2] 1 2 1
(.split 2 0 ![1,0,2,2] 2 1 1
(.leaf (unpack 57 7009169966842115972520340766755496 []))
(.split 2 1 ![0,1,2,2] 2 1 1
(.leaf (unpack 57 7334956171100844787739982952041128 []))
(.leaf (unpack 57 7335273064110579642765131795565224 []))))
(.split 0 2 ![1,0,3,2] 1 3 1
(.split 3 2 ![0,1,3,2] 1 3 1
(.split 1 0 ![1,4,3,2] 4 1 1
(.split 1 2 ![1,4,7,2] 1 4 1
(.split 1 0 ![1,1,4,2] 1 3 4
(.leaf (unpack 57 6928352579162170684708659194923688 []))
(.leaf (unpack 57 6928351650631583356947540828129960 [-1100,62914])))
(.split 1 0 ![1,1,3,2] 1 3 4
(.leaf (unpack 57 6928034119011506656907029202766504 [-14066]))
(.leaf (unpack 57 6928034119011506656907029198572200 [-27116]))))
(.split 1 2 ![0,1,1,0] 1 1 1
(.split 0 2 ![1,4,7,2] 1 4 1
(.leaf (unpack 57 6928351650631583356947540828129960 [500,31888]))
(.leaf (unpack 57 6928034119011506656907029198572200 [-27116])))
(.split 1 3 ![0,2,3,2] 1 1 1
(.leaf (unpack 57 6928034119011506656907029198572200 [-27116]))
(.leaf (unpack 57 6928034119011506656907029198047912 [])))))
(.split 1 0 ![1,4,3,2] 4 1 1
(.split 1 2 ![1,7,12,8] 1 3 1
(.leaf (unpack 57 7009164995441710487709007442774696 []))
(.leaf (unpack 57 6922963516605871372818172740537000 [-64155])))
(.split 1 2 ![0,2,3,2] 1 1 1
(.split 0 2 ![1,7,12,8] 1 3 1
(.leaf (unpack 57 6928034119087064520632943521729192 []))
(.leaf (unpack 57 6928034119006784290423060041747112 [-43887,-42999])))
(.split 1 3 ![0,1,0,1] 1 1 2
(.leaf (unpack 57 6928034119006784290423060041747112 [-40237,-42641]))
(.leaf (unpack 57 6928034119016229023389898843261608 [-6730]))))))
(.split 1 2 ![1,4,3,2] 4 1 1
(.leaf (unpack 57 6922963516605871372819272251902632 [-23067]))
(.leaf (unpack 57 6922963438630062548974024267811304 [-63799,-52510,-25553])))))
(.split 0 2 ![1,0,1,0] 1 1 1
(.split 3 2 ![1,0,3,2] 1 3 1
(.split 1 3 ![1,4,3,2] 4 1 1
(.split 0 2 ![1,0,2,0] 1 1 1
(.split 1 2 ![1,4,7,2] 1 4 1
(.split 1 3 ![1,1,4,2] 1 3 4
(.split 0 2 ![1,0,3,0] 1 1 1
(.leaf (unpack 57 6928351341127683781440616313555624 []))
(.leaf (unpack 57 6928034118992616902745173412973224 [])))
(.split 0 2 ![1,0,3,0] 1 1 1
(.leaf (unpack 57 6928351650650472534648643257273000 [-2852,60160,62914]))
(.leaf (unpack 57 6933104721393529820351161283021480 [-8218,-41164]))))
(.split 1 3 ![1,1,3,2] 1 3 4
(.leaf (unpack 57 6928034119011506368676653051054760 [-14066]))
(.leaf (unpack 57 6922963516596426351622057306786472 [-24552,-16752,22389]))))
(.split 0 3 ![2,0,3,1] 3 1 2
(.split 1 3 ![1,1,3,2] 1 3 4
(.leaf (unpack 57 6928034118983172169779434122545832 []))
(.leaf (unpack 57 6922963516586981618656318016359080 [-27057,-21012])))
(.leaf (unpack 57 6922963438006508123741547680139944 [366]))))
(.split 0 2 ![1,0,2,0] 1 1 1
(.split 1 2 ![0,1,1,0] 1 1 1
(.split 0 2 ![1,0,3,0] 1 1 1
(.leaf (unpack 57 6928668253777740838790992619735720 [-33753,-64053]))
(.leaf (unpack 57 6922963826076713806484255307827880 [])))
(.leaf (unpack 57 6922963438006803343705420581931688 [])))
(.leaf (unpack 57 6922963438006508123742647191177896 []))))
(.split 1 2 ![1,4,3,2] 4 1 1
(.split 0 1 ![2,2,3,1] 3 1 2
(.split 0 2 ![8,6,15,7] 3 2 1
(.leaf (unpack 57 6922963516605871084587796588825256 [-64155]))
(.leaf (unpack 57 6922963438006729484670432190565032 [-55441])))
(.leaf (unpack 57 6922963438007098419551906389985960 [-60536,-57064,-22472])))
(.split 0 3 ![3,0,2,2] 2 1 1
(.split 1 0 ![3,3,2,2] 3 1 1
(.leaf (unpack 57 6922963438007043079319686326438568 [6393,-45626,62162]))
(.leaf (unpack 57 6922963438025599350936333530843560 [-50456,30848])))
(.split 1 3 ![3,3,2,2] 3 1 1
(.leaf (unpack 57 6922963438006452783509326555679400 [-17872,-36097,-14285]))
(.leaf (unpack 57 6922963438006415890021179131857576 []))))))
(.split 1 3 ![1,3,0,2] 3 1 1
(.split 0 3 ![2,0,0,1] 3 1 2
(.split 2 1 ![3,3,2,2] 2 1 1
(.leaf (unpack 57 6922963438006414731470174987897256 []))
(.leaf (unpack 57 6922963438006415885517579509205672 [-58576,-25285])))
(.split 2 1 ![3,3,2,2] 2 1 1
(.leaf (unpack 57 6922963438006410119502681582750120 []))
(.split 0 2 ![2,0,1,0] 1 1 1
(.leaf (unpack 57 6922963438006410122035956377619112 [-26947,-48208]))
(.leaf (unpack 57 6922963438006410120065631544838824 [-9113,-10073,62969])))))
(.split 0 2 ![2,0,1,0] 1 1 1
(.leaf (unpack 57 6922963438006412425627165777103528 [27210]))
(.leaf (unpack 57 6922963438006410119502681590893224 [-52483]))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,267,219,1,1,283,283,571,443,1,0,105,0,0,0,763,763,313,233,0,0,1,1,267,219,1,1,1,249,105,0,1,1,331,315,777,1,665,1,0,0,0,0,361,1,0,0,0,0,0,1,9,1,347,299,0,0,1,1,331,315,665,1,0,0,681,1,377,1,9,1,0,1,0,105,27,1,59,1,155,155,171,0,123,1,0,0,0,0,0,1,0,1,0,185,0,0,665,1,649,105,1,395,1,507,747,747,891,0,1,555,0,0,0,0,617,619,857,475,825,0,0,0,0,0,0,0,1,1,1,1,1,1,841,793,1,1,585,585,537,425,0,1,0,475,0,0,409,409,0,0,0,0,1,1,1,1,1,1,171,457,1,1,0,0,0,0,617,619,601,811,0,0,0,0,0,1,0,569,491,1,523,1,619,619,635,0,587,1,0,0,0,0,0,1,0,1,0,793,0,0,665,1,649,569,1,1,1,43,875,875,907,0,1,91,0,0,0,0,153,155,729,1,697,457,0,0,0,0,0,0,1,1,1,1,1,1,713,185,1,1,121,121,73,0,0,1,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,635,0,1,1,0,0,0,0,153,155,137,203,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 4) 0) PascalGrowth21Case_4_0.target PascalGrowth21Case_4_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 4) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_4_0.nonnegative x hx

end PascalGrowth21Case_4_0

namespace PascalGrowth21Case_4_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,440880,539184,474672,507440,540208,475696,508464,509488,540240,508496,473585,507377,541169,473617,507409,474673,507441,540209,572977,508465,509489,407058,505362,506386,507410,540178,508434,505394,440882,506418,539186,474674,507442,540210,475698,508466,509490,474706,508498,509522,441970,573042,475762,508530,507443,509555,540244,508500,441972,573044,475764,508532,509620,509622].map vector).toArray
def target : Form := ⟨![28314732200000000000,19888574371000000000,-2376767309000000000,-2934453796000000000], terms basis [-712631256000000000,296450028000000000,147737268000000000,159947508000000000,-500242620000000000,123734856000000000,59132808000000000,565440876000000000,47719476000000000,47719476000000000,59132808000000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,-530032998000000000,-702430236000000000,108970896000000000,-530032998000000000,-723162309000000000,120852084000000000,266128722000000000,89670688000000000,277886766000000000,-667956789000000000,164951052000000000,557895472000000000,266128722000000000,557608386000000000,557608386000000000,277886766000000000,300853646000000000,-471691401000000000,533593018000000000,148301328000000000,2510963808000000000,108785448000000000,196265388000000000,-2366832315000000000,12421242000000000,117231576000000000,47719476000000000,148301328000000000,1346333484000000000,-215541552000000000,-639693963000000000,310265074000000000,148301328000000000,220507012000000000,89758062000000000,278947736000000000,715772232000000000,89758062000000000,47719476000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 3 ![0,1,0,2] 1 2 1
(.split 0 3 ![1,0,0,2] 1 2 1
(.leaf (unpack 55 459722236449952570908384369944744 []))
(.leaf (unpack 55 439360289198776814801774849927336 [])))
(.leaf (unpack 55 439360289198776814801774848878760 [])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,235,187,1,1,251,251,539,411,1,0,73,0,0,0,731,731,281,201,0,0,1,1,235,187,1,1,1,217,73,0,1,1,299,283,745,1,633,1,0,0,0,0,329,1,0,0,0,0,0,1,9,1,315,267,0,0,1,1,299,283,633,1,0,0,649,1,345,1,9,1,633,1,617,73,1,363,1,475,715,715,859,0,1,523,0,0,0,0,585,587,825,443,793,0,0,0,0,0,0,0,1,1,1,1,1,1,809,761,1,1,553,553,505,393,0,1,0,443,0,0,377,377,0,0,0,0,1,1,1,1,1,1,139,425,1,1,0,0,0,0,585,587,569,779,0,0,0,0,0,1,0,537,459,1,491,1,587,587,603,0,555,1,0,0,0,0,0,1,0,1,0,761,0,0,633,1,617,537,1,1,1,27,843,843,875,0,1,59,0,0,0,0,121,123,697,1,665,425,0,0,0,0,0,0,1,1,1,1,1,1,681,153,1,1,89,89,41,0,0,1,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,603,0,1,1,0,0,0,0,121,123,105,171,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 4) 1) PascalGrowth21Case_4_1.target PascalGrowth21Case_4_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 4) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_4_1.nonnegative x hx

end PascalGrowth21Case_4_1

namespace PascalGrowth21Case_4_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,440880,539184,474672,507440,540208,475696,508464,509488,540240,508496,473585,507377,541169,473617,507409,474673,507441,540209,572977,508465,509489,507410,540178,507442,475698,508466,509490,474706,508498,509522,441970,573042,475762,507443,509555,508500,508532,509622].map vector).toArray
def target : Form := ⟨![40227800744000000000,32627268755000000000,2318347893000000000,370110832000000000], terms basis [-712631256000000000,705833400000000000,351755400000000000,380827400000000000,-628382832000000000,294606800000000000,281584800000000000,1730071200000000000,113617800000000000,113617800000000000,281584800000000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,-530032998000000000,-702430236000000000,108970896000000000,-530032998000000000,-723162309000000000,120852084000000000,-667956789000000000,392740600000000000,-505753989000000000,353098400000000000,962504400000000000,90606600000000000,162202800000000000,-2238624795000000000,12421242000000000,279122800000000000,113617800000000000,353098400000000000,-215541552000000000,-639693963000000000,353098400000000000,1704219600000000000,113617800000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 39 122976545822748097226920 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,235,187,1,1,251,251,395,363,1,0,73,0,0,0,555,555,281,201,0,0,1,1,235,187,1,1,1,217,73,0,1,1,299,283,569,1,473,1,0,0,0,0,329,1,0,0,0,0,0,1,9,1,315,267,0,0,1,1,299,283,473,1,0,0,489,1,345,1,9,1,0,0,0,0,1,1,1,1,1,1,139,377,1,1,0,0,0,0,425,427,409,587,0,0,0,0,473,1,457,393,1,1,1,27,603,603,619,0,1,59,0,0,0,0,121,123,537,1,505,377,0,0,0,0,0,0,1,1,1,1,1,1,521,153,1,1,89,89,41,0,0,1,0,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,443,0,1,1,0,0,0,0,121,123,105,171,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 4) 2) PascalGrowth21Case_4_2.target PascalGrowth21Case_4_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 4) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_4_2.nonnegative x hx

end PascalGrowth21Case_4_2

namespace PascalGrowth21Case_4_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,507440,475696,508464,508496,473585,507377,541169,473617,507409,474673,507441,540209,572977,508465,509489,507410,507442,509490,508498,509522,507443,509555].map vector).toArray
def target : Form := ⟨![51639192744000000000,42737104155000000000,6218846493000000000,3292052232000000000], terms basis [-712631256000000000,-628382832000000000,1340880000000000000,3655080000000000000,1340880000000000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,-530032998000000000,-702430236000000000,108970896000000000,-530032998000000000,-723162309000000000,120852084000000000,-667956789000000000,-667956789000000000,431460000000000000,-1628112795000000000,12421242000000000,-215541552000000000,-639693963000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 23 1169338434208 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,139,91,1,1,155,155,283,267,1,0,25,0,0,0,347,347,185,105,0,0,1,1,139,91,1,1,1,121,25,0,1,1,203,187,361,1,313,1,0,0,0,0,233,1,0,0,0,0,0,1,9,1,219,171,0,0,1,1,203,187,313,1,0,0,329,1,249,1,9,1,0,0,0,0,1,1,1,1,1,1,299,0,1,1,0,0,0,0,57,59,41,75,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 4) 3) PascalGrowth21Case_4_3.target PascalGrowth21Case_4_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 4) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_4_3.nonnegative x hx

end PascalGrowth21Case_4_3

namespace PascalGrowth21Case_5_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([476688,509456,474672,507440,540208,605744,638512,442928,475696,508464,509488,510512,511536,509520,474609,507377,540145,475665,508433,507441,540209,572977,475697,508465,509489,506386,409106,507410,540178,572946,508434,509458,474674,507442,540210,605746,638514,442930,475698,508466,509490,510514,511538,508498,476754,509522,444018,476786,510578,509491,509555,509524,444020,476788,510580,511668,511670].map vector).toArray
def target : Form := ⟨![-725327520960000000,5700218970000000000,-1555969243620000000,-2560250968140000000], terms basis [384420636000000000,-4683097026000000000,12417889680000000,645756706080000000,46537239420000000,661106134320000000,522601618440000000,93381758820000000,50383465020000000,1482720902820000000,-243962196000000000,3190810357080000000,212726606940000000,12417889680000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-702430236000000000,56492533440000000,167661094860000000,350805736260000000,142915168620000000,46714918320000000,-667956789000000000,175737073680000000,46714918320000000,171656845920000000,175068662580000000,175737073680000000,138919417560000000,351293283180000000,189537796980000000,957671055180000000,-565769025000000000,848190094920000000,56547579060000000,12421242000000000,102187764000000000,-2012735355000000000,36927946440000000,46714918320000000,848190094920000000,-215541552000000000,-639693963000000000,46714918320000000,138919417560000000,175737073680000000,225468253080000000,56547579060000000,15031634940000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,1] 1 1 1
(.split 0 3 ![1,0,0,2] 1 2 1
(.split 1 3 ![0,1,0,2] 1 2 1
(.leaf (unpack 57 7028063709954396241838933256345250 [-9640]))
(.split 1 0 ![1,1,0,2] 1 1 1
(.leaf (unpack 57 7022913714976762372343011765556642 []))
(.leaf (unpack 57 6921477014240959055859081565345250 [-41138,-9467,-28440]))))
(.split 0 2 ![2,0,1,1] 2 1 1
(.split 0 3 ![3,0,1,3] 1 1 1
(.split 1 3 ![1,1,0,2] 1 1 1
(.leaf (unpack 57 6921501744027520408969862661707426 [-44655]))
(.leaf (unpack 57 6921481627501955808516690389145250 [-31253,2183])))
(.leaf (unpack 57 6921481627501955790502291879663266 [-1494,10902])))
(.split 0 3 ![2,0,0,1] 3 1 2
(.split 2 3 ![3,0,1,3] 1 1 1
(.leaf (unpack 57 6921476675741669520646505759413730 [-9932,-63270,-33775]))
(.leaf (unpack 57 6921476675684964229364193247794850 [-27369,-19380])))
(.leaf (unpack 57 6921476675647185292997361580807842 [-39313])))))
(.split 0 3 ![2,0,1,1] 2 1 1
(.leaf (unpack 57 6921476675684982713262968102623906 [36862,-65238]))
(.leaf (unpack 57 6921476675647185292997361505316514 [-23994]))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,283,235,1,1,299,299,651,491,1,0,169,0,0,0,795,795,393,249,0,0,1,1,283,235,1,1,1,265,169,0,0,1,0,395,809,1,729,1,25,25,347,0,377,1,0,0,0,0,0,1,0,1,0,363,0,0,329,1,0,395,729,1,347,0,697,1,313,1,0,1,25,1,9,169,59,1,155,1,187,187,203,0,0,1,0,0,0,0,0,1,91,1,107,1,0,0,729,1,713,169,1,427,1,603,779,779,891,0,1,619,0,0,0,0,633,635,857,443,841,459,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,553,441,0,1,0,507,0,0,409,409,0,0,0,0,1,1,1,1,1,1,59,1,1,1,0,0,0,0,633,635,521,827,0,0,0,0,25,1,9,649,539,1,635,1,667,667,683,0,0,1,0,0,0,0,0,1,571,1,587,1,0,0,729,1,713,649,1,1,1,123,875,875,907,0,1,139,0,0,0,0,153,155,761,1,745,1,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,73,0,0,1,0,473,0,0,0,0,0,0,0,0,1,1,1,1,1,1,539,459,1,1,0,0,0,0,153,155,41,219,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 5) 0) PascalGrowth21Case_5_0.target PascalGrowth21Case_5_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 5) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_5_0.nonnegative x hx

end PascalGrowth21Case_5_0

namespace PascalGrowth21Case_5_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([476688,509456,474672,507440,540208,442928,475696,508464,509488,509520,474609,507377,540145,475665,508433,507441,540209,572977,475697,508465,509489,506386,409106,507410,540178,572946,508434,509458,474674,507442,540210,605746,638514,442930,475698,508466,509490,510514,511538,508498,476754,509522,444018,476786,510578,509491,509555,509524,444020,476788,510580,511668,511670].map vector).toArray
def target : Form := ⟨![29541231735000000000,21083310058000000000,10803619133000000000,-1638190013000000000], terms basis [128140212000000000,-3718488066000000000,59132808000000000,47719476000000000,147737268000000000,296450028000000000,159947508000000000,565440876000000000,-500242620000000000,59132808000000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-702430236000000000,89670688000000000,266128722000000000,556834502000000000,239534398000000000,148301328000000000,-667956789000000000,278947736000000000,148301328000000000,285156108000000000,277886766000000000,278947736000000000,220507012000000000,557608386000000000,300853646000000000,1722238710000000000,-471691401000000000,1346333484000000000,89758062000000000,12421242000000000,196265388000000000,-2366832315000000000,117231576000000000,148301328000000000,1346333484000000000,-215541552000000000,-639693963000000000,148301328000000000,220507012000000000,278947736000000000,715772232000000000,89758062000000000,47719476000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,1] 1 1 1
(.leaf (unpack 53 29988675124133063995607875103138 [32666]))
(.leaf (unpack 53 27037018264246817502391374727841 [])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,219,171,1,1,235,235,587,427,1,0,137,0,0,0,731,731,329,185,0,0,1,1,219,171,1,1,1,201,137,0,0,1,0,331,745,1,665,1,25,25,283,0,313,1,0,0,0,0,0,1,0,1,0,299,0,0,265,1,0,331,665,1,283,0,633,1,249,1,0,1,665,1,649,137,1,363,1,539,715,715,827,0,1,555,0,0,0,0,569,571,793,379,777,395,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,489,377,0,1,0,443,0,0,345,345,0,0,0,0,1,1,1,1,1,1,59,1,1,1,0,0,0,0,569,571,457,763,0,0,0,0,25,1,9,585,475,1,571,1,603,603,619,0,0,1,0,0,0,0,0,1,507,1,523,1,0,0,665,1,649,585,1,1,1,91,811,811,843,0,1,107,0,0,0,0,121,123,697,1,681,1,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,73,0,0,1,0,409,0,0,0,0,0,0,0,0,1,1,1,1,1,1,475,395,1,1,0,0,0,0,121,123,41,155,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 5) 1) PascalGrowth21Case_5_1.target PascalGrowth21Case_5_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 5) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_5_1.nonnegative x hx

end PascalGrowth21Case_5_1

namespace PascalGrowth21Case_5_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,474672,507440,540208,442928,475696,508464,509488,509520,474609,507377,540145,475665,508433,507441,540209,572977,475697,508465,509489,540178,572946,508434,474674,507442,508466,509490,508498,476754,509522,444018,476786,509491,509555,509524,510580,511670].map vector).toArray
def target : Form := ⟨![40261568391000000000,33398425402000000000,24424964085000000000,2431110257000000000], terms basis [-3236183586000000000,281584800000000000,113617800000000000,351755400000000000,705833400000000000,380827400000000000,1730071200000000000,-628382832000000000,281584800000000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-702430236000000000,90606600000000000,353098400000000000,-667956789000000000,353098400000000000,90606600000000000,962504400000000000,-505753989000000000,12421242000000000,162202800000000000,-2238624795000000000,279122800000000000,353098400000000000,-215541552000000000,-639693963000000000,353098400000000000,1704219600000000000,113617800000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 37 12407924338648852605608 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,203,155,1,1,219,219,427,363,1,0,121,0,0,0,523,523,313,169,0,0,1,1,203,155,1,1,1,185,121,0,0,1,0,315,537,1,473,1,9,9,267,0,297,1,0,0,0,0,0,1,0,1,0,283,0,0,249,1,0,315,473,1,267,0,441,1,233,1,0,1,0,0,0,0,1,1,1,1,1,1,43,1,1,1,0,0,0,0,409,411,377,555,0,0,0,0,473,1,457,425,1,1,1,75,571,571,587,0,1,91,0,0,0,0,105,107,505,1,489,1,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,57,0,0,1,0,345,0,0,0,0,0,0,0,0,1,1,1,1,1,1,395,331,1,1,0,0,0,0,105,107,25,139,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 5) 2) PascalGrowth21Case_5_2.target PascalGrowth21Case_5_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 5) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_5_2.nonnegative x hx

end PascalGrowth21Case_5_2

namespace PascalGrowth21Case_5_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,474672,508464,509488,509520,474609,507377,540145,475665,508433,507441,540209,572977,475697,508465,509489,540178,508434,507442,509490,508498,509522,509491,509555].map vector).toArray
def target : Form := ⟨![50684733591000000000,42645565002000000000,36197275485000000000,5592532257000000000], terms basis [-3236183586000000000,1340880000000000000,3655080000000000000,-628382832000000000,1340880000000000000,-306960693000000000,-22562256000000000,120852084000000000,-124542453000000000,-559435938000000000,120852084000000000,-22562256000000000,-306960693000000000,-530032998000000000,-723162309000000000,-702430236000000000,431460000000000000,-667956789000000000,431460000000000000,-667956789000000000,12421242000000000,-1628112795000000000,-215541552000000000,-639693963000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 24 2345054274088 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,139,91,1,1,155,155,315,283,1,0,57,0,0,0,363,363,249,105,0,0,1,1,139,91,1,1,1,121,57,0,0,1,0,251,377,1,345,1,9,9,203,0,233,1,0,0,0,0,0,1,0,1,0,219,0,0,185,1,0,251,345,1,203,0,329,1,169,1,0,1,0,0,0,0,1,1,1,1,1,1,299,267,1,1,0,0,0,0,41,43,25,75,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 5) 3) PascalGrowth21Case_5_3.target PascalGrowth21Case_5_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 5) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_5_3.nonnegative x hx

end PascalGrowth21Case_5_3

namespace PascalGrowth21Case_6_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([476688,509456,510480,507440,540208,572976,605744,508464,509488,477744,510512,476752,509520,510544,477808,510576,510608,539121,507377,540145,572913,541169,542193,540177,475665,508433,540209,509489,504274,508370,573906,505330,473586,506354,539122,571890,604658,508402,573938,476658,509426,574962,507410,540178,572946,605714,508434,476690,509458,507442,540210,572978,605746,508466,509490,477746,510514,508498,476754,509522,477810,510578,540211,509491,506388,571924,510484,507444,572980,605748,508468,477748,510516,476756,509524,510548,477812,510580,510612,508502,477814,510582,510616].map vector).toArray
def target : Form := ⟨![-9297818074080000000,-15470882384760000000,-12093364629000000000,2875296070680000000], terms basis [705128874840000000,590568791280000000,227758241880000000,661106134320000000,-712631256000000000,658591635420000000,212519530560000000,2374517186820000000,-4683097026000000000,212726606940000000,3190810357080000000,661106134320000000,713023141020000000,384420636000000000,522601618440000000,1321531874820000000,630725071140000000,-530032998000000000,-120852084000000000,-702430236000000000,-124542453000000000,108970896000000000,-530032998000000000,-723162309000000000,-530032998000000000,-723162309000000000,120852084000000000,108970896000000000,36927946440000000,15031634940000000,167661094860000000,46714918320000000,177477384420000000,351293283180000000,102187764000000000,848190094920000000,56547579060000000,225468253080000000,351293283180000000,56492533440000000,175068662580000000,175737073680000000,202930869960000000,-2012735355000000000,146625804360000000,175068662580000000,14742594000000000,175068662580000000,146625804360000000,46714918320000000,12421242000000000,46537239420000000,15017002560000000,699759530820000000,-1437157803000000000,15031634940000000,225468253080000000,89136278280000000,351474147360000000,379075593960000000,138919417560000000,351293283180000000,-639693963000000000,-639693963000000000,138919417560000000,56547579060000000,56547579060000000,175737073680000000,175068662580000000,56492533440000000,24822999180000000,56547579060000000,848190094920000000,46714918320000000,50383465020000000,102187764000000000,138919417560000000,351293283180000000,335322189720000000,11847226860000000,36927946440000000,93381758820000000,44568139140000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 2 3 ![0,0,1,1] 1 1 1
(.split 1 3 ![0,1,0,1] 1 1 1
(.split 0 2 ![1,0,2,2] 1 2 1
(.leaf (unpack 83 31178797795812892249040392709271256893738991522986 [41118,42191,-18196]))
(.split 0 1 ![1,1,0,1] 1 1 1
(.split 0 3 ![1,1,0,3] 1 2 1
(.leaf (unpack 83 31178707215369066445995209394639009271058823419050 [44341,-28322,-26462]))
(.leaf (unpack 83 31178701596286257024183680045945138111231473259690 [25086,38047,-63640])))
(.split 0 3 ![1,0,0,2] 1 2 1
(.split 1 3 ![1,1,0,3] 1 2 1
(.leaf (unpack 83 31178701596626623847380073733809046630339448444074 [45649,17917]))
(.split 1 2 ![3,2,2,4] 2 1 1
(.leaf (unpack 83 31178701596286257024183678836429022686243358020778 [45758,-53348]))
(.leaf (unpack 83 31178701596286257024183659493615908852176797602986 [-5827,20008]))))
(.split 0 3 ![2,0,0,1] 3 1 2
(.split 0 2 ![8,0,4,7] 3 2 1
(.split 1 2 ![3,2,2,4] 2 1 1
(.leaf (unpack 83 31178701596286257024183678817539556754764777165994 [34968,-5059]))
(.leaf (unpack 83 31178701596286257024203466515355009005096602735786 [-6837,12604,8132])))
(.leaf (unpack 83 31178701596286257024163852434023801629628840842410 [-16412,29050])))
(.split 0 2 ![2,0,1,1] 3 1 2
(.split 3 2 ![8,0,4,7] 3 2 1
(.leaf (unpack 83 31178701596286257024163852131866133702265846404250 []))
(.leaf (unpack 83 31178701596286257024163852131796958411989974553770 [-10583,45224,-25036])))
(.leaf (unpack 83 31178701596286257024163852131769216238285372298410 [-25018,25948])))))))
(.split 0 2 ![1,0,2,2] 1 2 1
(.split 1 2 ![0,1,1,1] 1 1 1
(.leaf (unpack 83 31178701621126869890942918866993226000047051412634 [65373,46397,-37880]))
(.split 1 0 ![1,2,2,2] 2 1 1
(.leaf (unpack 83 31178701618404610874366544582165283107210347713690 []))
(.leaf (unpack 83 31178701619765740342129526603255412357400609707194 [3753]))))
(.split 0 3 ![1,1,0,1] 1 1 1
(.split 1 2 ![1,2,2,2] 2 1 1
(.split 0 1 ![2,3,2,3] 1 1 1
(.leaf (unpack 83 31178701596626539391426482920508155310072575595674 []))
(.leaf (unpack 83 31178701596286257024183680045649990210449624044714 [-12007])))
(.split 0 2 ![2,3,2,3] 1 1 1
(.leaf (unpack 83 31178701596966821758030508733915625488634774574234 [-2424]))
(.leaf (unpack 83 31178701596286257024183680045649990210449624028330 [-12007]))))
(.split 0 1 ![1,1,0,0] 1 1 1
(.split 1 2 ![1,2,2,2] 2 1 1
(.split 0 2 ![3,2,2,2] 2 1 1
(.split 3 1 ![2,3,2,3] 1 1 1
(.leaf (unpack 83 31178701596286257024163852172301684946611377312922 [15263,-61196]))
(.leaf (unpack 83 31178701596286257024163891138908718345488858125498 [-48660,34691])))
(.split 3 1 ![2,3,2,3] 1 1 1
(.leaf (unpack 83 31178701596286257024163852455643673918790090118362 [-57963,24408]))
(.leaf (unpack 83 31178701596286257024163891138908718345488858633402 [12679,-137,34691]))))
(.split 3 2 ![2,3,2,3] 1 1 1
(.leaf (unpack 83 31178701596286257024163852455644826840294696965338 [-54409,21639]))
(.leaf (unpack 83 31178701596286257024163893556760357574747207521450 [29647,15750]))))
(.split 0 2 ![2,0,1,1] 3 1 2
(.split 1 2 ![3,2,2,2] 2 1 1
(.leaf (unpack 83 31178701596286257024163852434097876836299287598266 [50099]))
(.leaf (unpack 83 31178701596286257024163852131939920678560680170682 [-32640,16481,59891])))
(.leaf (unpack 83 31178701596286257024163852131769216238284829152426 [11246])))))))
(.split 0 3 ![1,0,2,2] 1 2 1
(.split 1 3 ![0,1,1,1] 1 1 1
(.leaf (unpack 83 31178703013562315332614319166646847766833518648470 [-20807,4962]))
(.split 1 0 ![1,2,2,2] 2 1 1
(.leaf (unpack 83 31178701619765740353459463327805038481945746775190 [-31471,-11422]))
(.leaf (unpack 83 31178701619765740343318258677094930721800767954070 [-36909,55341]))))
(.split 0 2 ![1,0,2,0] 1 2 1
(.split 1 2 ![0,1,1,0] 1 1 1
(.leaf (unpack 83 31178701619765740343293498214037374067692277110934 [439]))
(.split 1 3 ![1,2,2,2] 2 1 1
(.leaf (unpack 83 31178701597987668859085476769374803349150977268886 [38833,-56874]))
(.leaf (unpack 83 31178701596626539391084810265464243065450101232790 [-10867]))))
(.split 0 1 ![1,1,0,0] 1 1 1
(.split 0 3 ![3,2,2,2] 2 1 1
(.split 1 3 ![1,2,2,2] 2 1 1
(.leaf (unpack 83 31178701596286257024163852474533139845870624478358 [13739,-54297]))
(.leaf (unpack 83 31178701596286257024163871477335866913322964374678 [4514])))
(.leaf (unpack 83 31178701596286257024163852134523041309632320787606 [-3915,41398])))
(.split 1 3 ![4,3,2,2] 3 1 1
(.split 0 3 ![2,0,1,1] 3 1 2
(.leaf (unpack 83 31178701596286257024163852134522464848880017396886 [-39788,60810]))
(.split 0 2 ![2,0,1,0] 3 1 2
(.leaf (unpack 83 31178701596286257024163852131939920678560680172694 [14581,8561,-30059]))
(.leaf (unpack 83 31178701596286257024163852131769216238284828890262 [1940]))))
(.split 0 2 ![2,0,1,0] 3 1 2
(.leaf (unpack 83 31178701596286257024163852131939920678560680137879 [12953,-14554]))
(.leaf (unpack 83 31178701596286257024163852131769216238284828859542 [-10894]))))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,315,347,1,1001,1,697,0,0,0,0,1,377,0,0,0,0,1,0,1,73,283,363,0,0,1,1,315,347,1,697,0,0,1,809,1,425,1,73,1,0,443,0,1,1017,1,873,137,137,0,331,1,409,0,0,0,0,1,0,1,0,395,0,0,0,1,313,443,0,1,873,0,331,1,745,1,297,1,0,139,0,219,0,1,265,1,249,169,169,153,41,1,201,25,25,9,91,123,121,187,57,235,0,107,107,1,0,1,0,1,491,1,619,0,0,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,875,0,1211,0,1,1257,1,1241,1161,1161,1145,1065,1,953,777,777,761,649,123,121,939,667,1227,0,633,633,1,0,747,0,1,921,1,857,601,601,0,473,1,0,0,0,0,0,1,0,1,0,1,0,0,0,139,697,219,553,523,1257,539,985,571,571,587,1051,683,953,715,715,731,1099,859,857,939,1081,971,1033,1115,1115,1,697,1,553,1,921,1,121,0,0,0,0,1,0,0,0,0,0,1,0,1,505,1,457,0,0,875,0,1211,0,1,1321,1,1305,905,905,889,41,1,1193,25,25,9,827,859,857,1179,793,1291,0,843,843,1,0,747,0,1,1273,1,1129,0,0,0,0,1,681,0,0,0,0,1,0,1,0,523,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 6) 0) PascalGrowth21Case_6_0.target PascalGrowth21Case_6_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 6) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_6_0.nonnegative x hx

end PascalGrowth21Case_6_0

namespace PascalGrowth21Case_6_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([476688,509456,510480,540208,508464,509488,510544,539121,507377,540145,572913,541169,542193,540177,475665,508433,540209,509489,504274,508370,573906,505330,473586,506354,539122,571890,604658,508402,573938,476658,509426,574962,507410,540178,572946,605714,508434,476690,509458,507442,540210,572978,605746,508466,509490,477746,510514,508498,476754,509522,477810,510578,540211,509491,506388,571924,510484,507444,572980,605748,508468,477748,510516,476756,509524,510548,477812,510580,510612,508502,477814,510582,510616].map vector).toArray
def target : Form := ⟨![11900177075000000000,-3054605215000000000,-831964320000000000,7516419677000000000], terms basis [147737268000000000,123734856000000000,47719476000000000,-712631256000000000,1056828504000000000,-3718488066000000000,128140212000000000,-530032998000000000,-120852084000000000,-702430236000000000,-124542453000000000,108970896000000000,-530032998000000000,-723162309000000000,-530032998000000000,-723162309000000000,120852084000000000,108970896000000000,117231576000000000,47719476000000000,266128722000000000,148301328000000000,312872958000000000,557608386000000000,196265388000000000,1346333484000000000,89758062000000000,715772232000000000,557608386000000000,89670688000000000,277886766000000000,278947736000000000,364630184000000000,-2366832315000000000,232739372000000000,277886766000000000,82867770000000000,277886766000000000,232739372000000000,148301328000000000,12421242000000000,147737268000000000,47673024000000000,1461080352000000000,-1791254763000000000,47719476000000000,715772232000000000,282972312000000000,557895472000000000,601707292000000000,220507012000000000,557608386000000000,-639693963000000000,-639693963000000000,220507012000000000,89758062000000000,89758062000000000,278947736000000000,277886766000000000,89670688000000000,118204758000000000,89758062000000000,1346333484000000000,148301328000000000,159947508000000000,196265388000000000,220507012000000000,557608386000000000,532257444000000000,56415366000000000,117231576000000000,296450028000000000,141486156000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 73 29734333599804670730259499073684159133127194 [26698,-56132]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,155,187,1,841,1,537,0,0,0,0,1,217,0,0,0,0,1,0,1,57,123,203,0,0,1,1,155,187,1,537,0,0,1,649,1,265,1,57,1,0,283,0,1,857,1,713,89,89,0,171,1,249,0,0,0,0,1,0,1,0,235,0,0,0,1,153,283,0,1,713,0,171,1,585,1,137,1,0,1,0,1,0,1,331,1,459,0,0,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,715,0,1051,0,1,1097,1,1081,1001,1001,985,905,1,793,617,617,601,489,75,73,779,507,1067,0,473,473,1,0,587,0,1,761,1,697,441,441,0,313,1,0,0,0,0,0,1,0,1,0,1,0,0,0,91,537,107,393,363,1097,379,825,411,411,427,891,523,793,555,555,571,939,699,697,779,921,811,873,955,955,1,537,1,393,1,761,1,73,0,0,0,0,1,0,0,0,0,0,1,0,1,345,1,297,0,0,715,0,1051,0,1,1161,1,1145,745,745,729,41,1,1033,25,25,9,667,699,697,1019,633,1131,0,683,683,1,0,587,0,1,1113,1,969,0,0,0,0,1,521,0,0,0,0,1,0,1,0,363,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 6) 1) PascalGrowth21Case_6_1.target PascalGrowth21Case_6_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 6) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_6_1.nonnegative x hx

end PascalGrowth21Case_6_1

namespace PascalGrowth21Case_6_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([476688,509456,510480,540208,508464,509488,539121,507377,540145,572913,541169,542193,540177,475665,508433,540209,509489,504274,508370,505330,473586,539122,508402,507410,540178,508434,507442,540210,572978,605746,508466,509490,477746,510514,508498,540211,509491,508468,476756,509524,510548,508502,477814,510582,510616].map vector).toArray
def target : Form := ⟨![24456322683000000000,9648462381000000000,12373451320000000000,13053254599000000000], terms basis [351755400000000000,294606800000000000,113617800000000000,-712631256000000000,705833400000000000,-3236183586000000000,-530032998000000000,-120852084000000000,-702430236000000000,-124542453000000000,108970896000000000,-530032998000000000,-723162309000000000,-530032998000000000,-723162309000000000,120852084000000000,108970896000000000,279122800000000000,113617800000000000,353098400000000000,222591600000000000,162202800000000000,1704219600000000000,303697800000000000,-2238624795000000000,279133158000000000,353098400000000000,12421242000000000,351755400000000000,113507200000000000,1668337800000000000,-1663047243000000000,113617800000000000,1704219600000000000,673743600000000000,-639693963000000000,-639693963000000000,562879800000000000,353098400000000000,380827400000000000,162202800000000000,268644600000000000,279122800000000000,705833400000000000,336871800000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 45 422406664148444140860867098 [33028,52862]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,139,171,1,569,1,393,0,0,0,0,1,201,0,0,0,0,1,0,1,57,107,187,0,0,1,1,139,171,1,393,0,0,1,441,1,249,1,57,1,0,267,0,1,585,1,505,89,89,0,155,1,233,0,0,0,0,1,0,1,0,219,0,0,0,1,137,267,0,1,505,0,155,1,409,1,121,1,0,1,0,411,0,1,553,1,489,361,361,0,297,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,393,1,345,1,553,1,73,0,0,0,0,1,0,0,0,0,0,1,0,1,313,1,281,0,0,507,0,651,0,1,713,1,697,537,537,521,41,1,633,25,25,9,459,491,489,619,425,683,0,475,475,1,0,411,0,1,665,1,601,0,0,0,0,1,377,0,0,0,0,1,0,1,0,331,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 6) 2) PascalGrowth21Case_6_2.target PascalGrowth21Case_6_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 6) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_6_2.nonnegative x hx

end PascalGrowth21Case_6_2

namespace PascalGrowth21Case_6_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([540208,509488,539121,507377,540145,572913,541169,542193,540177,475665,508433,540209,509489,473586,507410,540178,508434,540210,509490,540211,509491,508468,508502].map vector).toArray
def target : Form := ⟨![29088345483000000000,25486034781000000000,24175640520000000000,18496212399000000000], terms basis [-712631256000000000,-3236183586000000000,-530032998000000000,-120852084000000000,-702430236000000000,-124542453000000000,108970896000000000,-530032998000000000,-723162309000000000,-530032998000000000,-723162309000000000,120852084000000000,108970896000000000,1059960000000000000,1446180000000000000,-1628112795000000000,603538758000000000,12421242000000000,-1052535243000000000,-639693963000000000,-639693963000000000,2680380000000000000,1279260000000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 23 22011862581248 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,75,107,1,313,1,249,0,0,0,0,1,137,0,0,0,0,1,0,1,9,43,123,0,0,1,1,75,107,1,249,0,0,1,281,1,185,1,9,1,0,203,0,1,329,1,297,25,25,0,91,1,169,0,0,0,0,1,0,1,0,155,0,0,0,1,73,203,0,1,297,0,91,1,265,1,57,1,0,1,0,267,0,1,361,1,345,0,0,0,0,1,233,0,0,0,0,1,0,1,0,219,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 6) 3) PascalGrowth21Case_6_3.target PascalGrowth21Case_6_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 6) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_6_3.nonnegative x hx

end PascalGrowth21Case_6_3

namespace PascalGrowth21Case_7_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,474672,507440,540208,572976,508464,509488,509520,473585,474609,507377,540145,541169,574961,507409,475665,508433,507441,509489,438738,508370,573906,472562,408050,440818,473586,506354,539122,508402,573938,509426,542194,607730,474642,507410,540178,572946,508434,509458,474674,507442,540210,572978,508466,509490,508498,509522,507443,509491,440852,506388,474676,540212,572980,508468,509524,508502].map vector).toArray
def target : Form := ⟨![-2068241052120000000,-660334651680000000,3324371617560000000,-1495578279600000000], terms basis [705128874840000000,661106134320000000,-712631256000000000,658591635420000000,212519530560000000,2341070026920000000,-712631256000000000,661106134320000000,-530032998000000000,-124542453000000000,-702430236000000000,-120852084000000000,108970896000000000,-530032998000000000,-723162309000000000,-306960693000000000,-559435938000000000,120852084000000000,-22562256000000000,36927946440000000,167661094860000000,15031634940000000,46714918320000000,167661094860000000,351293283180000000,102187764000000000,848190094920000000,66363868620000000,351293283180000000,225468253080000000,56492533440000000,175068662580000000,175737073680000000,189537796980000000,-2012735355000000000,160018877340000000,175068662580000000,-565769025000000000,175068662580000000,46714918320000000,12421242000000000,46537239420000000,15017002560000000,1454567866920000000,-667956789000000000,60543330120000000,351474147360000000,-639693963000000000,-215541552000000000,138919417560000000,56547579060000000,175737073680000000,175068662580000000,56492533440000000,225468253080000000,46714918320000000,15031634940000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 0 3 ![1,0,0,2] 1 2 1
(.split 1 3 ![0,1,0,1] 1 1 1
(.leaf (unpack 57 7254139407488026295509736669366730 [-27664,39479,-39809]))
(.split 1 0 ![1,2,0,2] 2 1 1
(.leaf (unpack 57 6929618300579449134250481080617418 [-27632,-31837]))
(.leaf (unpack 57 6929618305413977009239449145460170 [-48750,-44368]))))
(.split 0 2 ![1,0,2,0] 1 2 1
(.split 1 2 ![0,1,1,0] 1 1 1
(.leaf (unpack 57 6930885951101757163763124014172554 [-32422]))
(.split 1 3 ![1,2,0,2] 2 1 1
(.leaf (unpack 57 6925815347491919579464012633491850 [-32422]))
(.leaf (unpack 57 6924547696590640775014333083043145 []))))
(.split 0 1 ![1,1,0,0] 1 1 1
(.split 1 3 ![1,2,0,2] 2 1 1
(.split 0 3 ![3,2,0,2] 2 1 1
(.leaf (unpack 57 6922963133339247156894467400681802 [-28491,33124,-13919]))
(.leaf (unpack 57 6922963133339099582941877724267850 [-62174,23137])))
(.leaf (unpack 57 6922963133339099582940778229417291 [-56413,16140])))
(.split 1 3 ![3,2,0,2] 2 1 1
(.split 0 3 ![2,0,0,1] 3 1 2
(.leaf (unpack 57 6922963133339247147885069122718154 [33488,54245,15357]))
(.split 0 2 ![2,0,1,0] 3 1 2
(.leaf (unpack 57 6922963133339099573070462330096074 [3155,-50154]))
(.split 0 1 ![3,1,0,1] 3 1 2
(.leaf (unpack 57 6922963133339099573070462330095946 [25863]))
(.leaf (unpack 57 6922963133339099572436868754590090 [])))))
(.split 0 2 ![2,0,1,0] 3 1 2
(.leaf (unpack 57 6922963133339099573070462330095050 [3155,-50154]))
(.split 0 3 ![3,1,0,1] 3 1 2
(.leaf (unpack 57 6922963133339099573070462330094922 [25863]))
(.leaf (unpack 57 6922963133339099572436868754589001 []))))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,171,203,1,761,1,553,0,0,0,0,1,233,0,0,0,0,1,0,1,41,139,219,0,0,1,1,171,203,1,553,0,0,1,649,1,281,1,41,0,0,0,0,1,1,1,1,1,1,251,155,1,1,267,267,715,603,1,0,105,0,0,0,779,779,297,169,0,0,1,1,251,155,1,1,1,185,105,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,9,59,91,89,123,25,0,0,75,75,1,0,601,0,1,331,1,459,699,699,0,731,1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,617,505,91,89,747,523,0,0,489,489,1,0,0,0,1,1,1,1,473,473,0,345,1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,553,0,409,379,1,395,1,427,427,443,811,539,1,571,571,587,843,699,697,747,825,0,793,859,859,1,553,601,409,1,1,1,1,875,875,0,907,1,0,0,0,0,0,1,0,1,361,1,313,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,9,667,699,697,891,633,0,0,683,683,1,0,0,0,1,1,1,1,91,91,0,731,1,569,0,0,0,0,1,0,1,0,443,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 7) 0) PascalGrowth21Case_7_0.target PascalGrowth21Case_7_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 7) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_7_0.nonnegative x hx

end PascalGrowth21Case_7_0

namespace PascalGrowth21Case_7_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,507440,508464,509488,473585,474609,507377,540145,541169,574961,507409,475665,508433,507441,509489,438738,508370,573906,472562,408050,440818,473586,506354,539122,508402,573938,509426,542194,607730,474642,507410,540178,572946,508434,509458,474674,507442,540210,572978,508466,509490,508498,509522,507443,509491,440852,506388,474676,540212,572980,508468,509524,508502].map vector).toArray
def target : Form := ⟨![26281316768000000000,4229398150000000000,6474635449000000000,-3514920000000000000], terms basis [147737268000000000,-712631256000000000,1045781328000000000,-712631256000000000,-530032998000000000,-124542453000000000,-702430236000000000,-120852084000000000,108970896000000000,-530032998000000000,-723162309000000000,-306960693000000000,-559435938000000000,120852084000000000,-22562256000000000,117231576000000000,266128722000000000,47719476000000000,148301328000000000,266128722000000000,557608386000000000,196265388000000000,1346333484000000000,136502298000000000,557608386000000000,715772232000000000,89670688000000000,277886766000000000,278947736000000000,300853646000000000,-2366832315000000000,296515910000000000,277886766000000000,-471691401000000000,277886766000000000,148301328000000000,12421242000000000,147737268000000000,47673024000000000,2510963808000000000,-667956789000000000,108785448000000000,557895472000000000,-639693963000000000,-215541552000000000,220507012000000000,89758062000000000,278947736000000000,277886766000000000,89670688000000000,715772232000000000,148301328000000000,47719476000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 53 28336511074724403168369218551842 [57702,59042]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,107,139,1,697,1,489,0,0,0,0,1,169,0,0,0,0,1,0,1,25,75,155,0,0,1,1,107,139,1,489,0,0,1,585,1,217,1,25,0,0,0,0,1,1,1,1,1,1,187,91,1,1,203,203,651,539,1,0,57,0,0,0,715,715,233,105,0,0,1,1,187,91,1,1,1,121,57,0,1,0,537,0,1,267,1,395,635,635,0,667,1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,553,441,43,41,683,459,0,0,425,425,1,0,0,0,1,1,1,1,409,409,0,281,1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,489,0,345,315,1,331,1,363,363,379,747,475,1,507,507,523,779,635,633,683,761,0,729,795,795,1,489,537,345,1,1,1,1,811,811,0,843,1,0,0,0,0,0,1,0,1,297,1,249,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,9,603,635,633,827,569,0,0,619,619,1,0,0,0,1,1,1,1,43,43,0,667,1,505,0,0,0,0,1,0,1,0,379,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 7) 1) PascalGrowth21Case_7_1.target PascalGrowth21Case_7_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 7) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_7_1.nonnegative x hx

end PascalGrowth21Case_7_1

namespace PascalGrowth21Case_7_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,507440,508464,509488,473585,474609,507377,540145,541169,574961,507409,475665,508433,507441,509489,438738,573906,472562,473586,539122,573938,507410,540178,508434,474674,507442,540210,572978,508466,509490,508498,507443,509491,508468,509524,508502].map vector).toArray
def target : Form := ⟨![35863442912000000000,13431047338000000000,16068595477000000000,2493414256000000000], terms basis [351755400000000000,-712631256000000000,1359061200000000000,-712631256000000000,-530032998000000000,-124542453000000000,-702430236000000000,-120852084000000000,108970896000000000,-530032998000000000,-723162309000000000,-306960693000000000,-559435938000000000,120852084000000000,-22562256000000000,279122800000000000,113617800000000000,353098400000000000,162202800000000000,222591600000000000,1704219600000000000,-2238624795000000000,303697800000000000,-505753989000000000,353098400000000000,12421242000000000,351755400000000000,113507200000000000,962504400000000000,-667956789000000000,90606600000000000,-639693963000000000,-215541552000000000,1704219600000000000,353098400000000000,113617800000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 36 3101528332340413202466 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,107,139,1,505,1,345,0,0,0,0,1,169,0,0,0,0,1,0,1,25,75,155,0,0,1,1,107,139,1,345,0,0,1,409,1,217,1,25,0,0,0,0,1,1,1,1,1,1,187,91,1,1,203,203,475,379,1,0,57,0,0,0,523,523,233,105,0,0,1,1,187,91,1,1,1,121,57,0,1,0,0,0,1,1,1,1,329,329,0,265,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,345,377,297,1,1,1,1,539,539,0,571,1,0,0,0,0,0,1,0,1,281,1,249,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,9,427,459,457,555,393,0,0,443,443,1,0,0,0,1,1,1,1,43,43,0,491,1,361,0,0,0,0,1,0,1,0,315,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 7) 2) PascalGrowth21Case_7_2.target PascalGrowth21Case_7_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 7) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_7_2.nonnegative x hx

end PascalGrowth21Case_7_2

namespace PascalGrowth21Case_7_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([507440,508464,509488,473585,474609,507377,540145,541169,574961,507409,475665,508433,507441,509489,539122,507410,540178,508434,507442,509490,508498,507443,509491].map vector).toArray
def target : Form := ⟨![46868616912000000000,20189544738000000000,20974890477000000000,4582300656000000000], terms basis [-712631256000000000,6471720000000000000,-712631256000000000,-530032998000000000,-124542453000000000,-702430236000000000,-120852084000000000,108970896000000000,-530032998000000000,-723162309000000000,-306960693000000000,-559435938000000000,120852084000000000,-22562256000000000,1059960000000000000,-1628112795000000000,1446180000000000000,-667956789000000000,12421242000000000,-667956789000000000,431460000000000000,-639693963000000000,-215541552000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 23 2345622601736 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,91,123,1,345,1,249,0,0,0,0,1,153,0,0,0,0,1,0,1,9,59,139,0,0,1,1,91,123,1,249,0,0,1,297,1,201,1,9,0,0,0,0,1,1,1,1,1,1,171,75,1,1,187,187,315,283,1,0,41,0,0,0,363,363,217,89,0,0,1,1,171,75,1,1,1,105,41,0,1,0,0,0,1,1,1,1,27,27,0,331,1,265,0,0,0,0,1,0,1,0,235,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 7) 3) PascalGrowth21Case_7_3.target PascalGrowth21Case_7_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 7) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_7_3.nonnegative x hx

end PascalGrowth21Case_7_3

namespace PascalGrowth21Case_8_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([476688,509456,507440,540208,475696,508464,509488,510512,511536,508496,509520,510576,539121,474609,507377,540145,572913,541169,539153,540177,508433,540209,509489,472530,474578,605650,472562,570866,473586,506354,571890,572914,475634,508402,573938,606706,574962,506386,507410,540178,572946,508434,509458,507442,540210,475698,508466,509490,510514,511538,508498,476754,509522,510578,511666,540211,509491,474644,605716,476692,507444,475700,508468,509492,510516,511540,508500,509524,510580,511668,476758,510582,511670,511672].map vector).toArray
def target : Form := ⟨![-10968278168400000000,-5600080099560000000,-8552484535920000000,7009028792700000000], terms basis [559529564880000000,763406606040000000,249654553380000000,-712631256000000000,12417889680000000,3351999385080000000,-243962196000000000,1321531874820000000,630725071140000000,12417889680000000,50383465020000000,93381758820000000,-124542453000000000,-530032998000000000,108970896000000000,-702430236000000000,-530032998000000000,-120852084000000000,-306960693000000000,-559435938000000000,-723162309000000000,-22562256000000000,-120852084000000000,167661094860000000,15031634940000000,36927946440000000,56492533440000000,167661094860000000,175068662580000000,351293283180000000,351293283180000000,102187764000000000,175737073680000000,225468253080000000,848190094920000000,46714918320000000,66363868620000000,175068662580000000,336163601340000000,-565769025000000000,189537796980000000,-1437157803000000000,189537796980000000,51959581380000000,-667956789000000000,175737073680000000,831846025080000000,14742594000000000,93381758820000000,44568139140000000,93429836640000000,148735707120000000,202930869960000000,351293283180000000,44568139140000000,-215541552000000000,-639693963000000000,56547579060000000,138919417560000000,138919417560000000,195466996620000000,46714918320000000,848190094920000000,102187764000000000,351293283180000000,167661094860000000,175737073680000000,50383465020000000,24822999180000000,167661094860000000,36927946440000000,93381758820000000,11847226860000000,44568139140000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 0 2 ![1,0,1,0] 1 1 1
(.split 0 3 ![1,0,1,2] 1 2 1
(.split 1 2 ![0,1,1,0] 1 1 1
(.split 1 3 ![0,1,1,2] 1 2 1
(.leaf (unpack 74 118937335736641407939970717224478398997940773 []))
(.leaf (unpack 74 118937309152080229542813778356267154989992485 [-26841,51297])))
(.leaf (unpack 74 118937314718222451987419756038302391545974318 [-12384,8656,5488])))
(.split 0 2 ![1,0,2,0] 1 1 1
(.split 1 2 ![0,1,1,0] 1 1 1
(.split 0 2 ![1,0,3,0] 1 1 1
(.leaf (unpack 74 118937310481308214186268615162121013924548133 [-41013,-38412]))
(.leaf (unpack 74 118937307719006285443322465144667708430041637 [])))
(.leaf (unpack 74 118937307719006285367160152342878225798876711 [63849,15759])))
(.split 1 0 ![1,1,1,0] 1 1 1
(.leaf (unpack 74 118937307719006285367084576032126762789195045 [-8513]))
(.leaf (unpack 74 118937307719006285367160152342878225798876711 [63849,15759])))))
(.split 0 3 ![1,0,0,2] 1 2 1
(.split 2 3 ![1,0,1,2] 1 2 1
(.leaf (unpack 74 118937318705906439284138339328663191844900410 [-7431,45598,-8861]))
(.split 1 2 ![1,1,1,0] 1 1 1
(.split 0 1 ![4,3,3,2] 1 3 1
(.leaf (unpack 74 118937307719006285367084576032126762789195045 [-8513]))
(.leaf (unpack 74 118937307719006285367084574879205258182609445 [])))
(.leaf (unpack 74 118937307719006285367084593326230806868610606 [56551,27421]))))
(.split 0 3 ![2,0,0,1] 3 1 2
(.split 1 2 ![1,1,1,0] 1 1 1
(.split 0 1 ![4,2,2,1] 1 2 1
(.split 3 1 ![4,3,3,2] 1 3 1
(.leaf (unpack 74 118937307719006285367065685413555254578201893 []))
(.leaf (unpack 74 118937307719006285367065685701504155753205285 [-30092,-32424])))
(.leaf (unpack 74 118937307719006285367065685071000207921335845 [-43278,-54923])))
(.split 0 2 ![4,2,2,1] 1 2 1
(.leaf (unpack 74 118937307719006285367065703860299328287755822 [56551,27421]))
(.leaf (unpack 74 118937307719006285367065685174864474327598618 [21465,-51747]))))
(.split 1 2 ![1,1,1,0] 1 1 1
(.split 3 1 ![4,2,2,1] 1 2 1
(.split 0 2 ![2,0,1,0] 1 1 1
(.leaf (unpack 74 118937307719006285367065685039475010261304613 [-48208]))
(.leaf (unpack 74 118937307719006285367065685030397442262385957 [])))
(.split 0 2 ![2,0,1,0] 1 1 1
(.leaf (unpack 74 118937307719006285367065685066566976769968677 [-64969,26643]))
(.leaf (unpack 74 118937307719006285367065685030397442262388263 [16089,-42170]))))
(.split 3 1 ![2,2,0,1] 1 2 1
(.split 0 1 ![1,1,0,0] 1 1 1
(.leaf (unpack 74 118937307719006285367065705014346732801443094 []))
(.leaf (unpack 74 118937307719006285367065685030397442262385949 [28987])))
(.split 0 2 ![2,1,1,0] 1 1 1
(.split 3 2 ![4,2,2,1] 1 2 1
(.leaf (unpack 74 118937307719006285367065685107310479917008149 []))
(.leaf (unpack 74 118937307719006285367065685030467811006563882 [])))
(.leaf (unpack 74 118937307719006285367065685030397442262386218 []))))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,203,299,1,1,315,315,635,715,0,1,0,57,0,0,891,891,249,345,0,0,1,1,203,299,1,1,281,1,0,57,1,1,235,251,1,905,1,665,0,0,0,0,1,329,0,0,0,0,1,0,1,105,219,267,0,0,1,1,235,251,1,665,0,0,1,761,1,361,1,105,1,0,107,0,1,137,1,121,89,89,0,41,1,25,0,0,0,0,1,0,1,0,11,0,0,0,1,0,505,0,1,443,1,491,555,555,0,587,1,651,0,0,0,0,1,0,1,0,937,0,0,0,667,0,1019,0,1,1049,1,1033,1001,1001,921,969,1,681,617,617,457,601,1,0,523,0,955,0,425,425,1,0,763,0,1,793,1,777,745,745,0,697,1,25,0,0,0,0,1,0,1,0,11,0,0,0,1,1,107,633,379,1113,475,857,0,0,0,0,619,841,0,0,0,0,747,745,731,1065,827,969,0,0,1,1,505,633,1,873,1,185,0,0,0,0,1,169,0,0,0,0,91,89,569,809,409,697,0,0,667,1,1019,0,1,1177,1,1145,537,537,393,0,1,1081,0,0,0,0,747,745,987,809,1131,41,0,0,1,1,763,0,1,1161,1,1097,0,0,0,0,1,841,0,0,0,0,91,89,75,153,827,587,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 8) 0) PascalGrowth21Case_8_0.target PascalGrowth21Case_8_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 8) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_8_0.nonnegative x hx

end PascalGrowth21Case_8_0

namespace PascalGrowth21Case_8_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([476688,509456,507440,540208,475696,508464,509488,508496,509520,510576,539121,474609,507377,540145,572913,541169,539153,540177,508433,540209,509489,472530,474578,605650,472562,570866,473586,506354,571890,572914,475634,508402,573938,606706,574962,506386,507410,540178,572946,508434,509458,507442,540210,475698,508466,509490,510514,511538,508498,476754,509522,510578,511666,540211,509491,474644,605716,476692,507444,475700,508468,509492,510516,511540,508500,509524,510580,511668,476758,510582,511670,511672].map vector).toArray
def target : Form := ⟨![9875573496000000000,-5393644438000000000,-10294234865000000000,5076028408000000000], terms basis [117231576000000000,159947508000000000,117231576000000000,-712631256000000000,59132808000000000,565440876000000000,-500242620000000000,59132808000000000,159947508000000000,296450028000000000,-124542453000000000,-530032998000000000,108970896000000000,-702430236000000000,-530032998000000000,-120852084000000000,-306960693000000000,-559435938000000000,-723162309000000000,-22562256000000000,-120852084000000000,266128722000000000,47719476000000000,117231576000000000,89670688000000000,266128722000000000,277886766000000000,557608386000000000,557608386000000000,196265388000000000,278947736000000000,715772232000000000,1346333484000000000,148301328000000000,136502298000000000,277886766000000000,533593018000000000,-471691401000000000,300853646000000000,-1791254763000000000,300853646000000000,164951052000000000,-667956789000000000,278947736000000000,1880402556000000000,82867770000000000,296450028000000000,141486156000000000,296602656000000000,267251248000000000,364630184000000000,557608386000000000,141486156000000000,-215541552000000000,-639693963000000000,89758062000000000,220507012000000000,220507012000000000,310265074000000000,148301328000000000,1346333484000000000,196265388000000000,557608386000000000,266128722000000000,278947736000000000,159947508000000000,118204758000000000,266128722000000000,117231576000000000,296450028000000000,56415366000000000,141486156000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 72 7433925095135083947790057262770132948978213 [12887,-30274,50369]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,171,267,1,1,283,283,603,683,0,1,0,57,0,0,859,859,217,313,0,0,1,1,171,267,1,1,249,1,0,57,1,1,203,219,1,873,1,633,0,0,0,0,1,297,0,0,0,0,1,0,1,105,187,235,0,0,1,1,203,219,1,633,0,0,1,729,1,329,1,105,1,0,473,0,1,411,1,459,523,523,0,555,1,619,0,0,0,0,1,0,1,0,905,0,0,0,635,0,987,0,1,1017,1,1001,969,969,889,937,1,649,585,585,425,569,1,0,491,0,923,0,393,393,1,0,731,0,1,761,1,745,713,713,0,665,1,25,0,0,0,0,1,0,1,0,11,0,0,0,1,1,107,601,347,1081,443,825,0,0,0,0,587,809,0,0,0,0,715,713,699,1033,795,937,0,0,1,1,473,601,1,841,1,153,0,0,0,0,1,137,0,0,0,0,91,89,537,777,377,665,0,0,635,1,987,0,1,1145,1,1113,505,505,361,0,1,1049,0,0,0,0,715,713,955,777,1099,41,0,0,1,1,731,0,1,1129,1,1065,0,0,0,0,1,809,0,0,0,0,91,89,75,121,795,555,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 8) 1) PascalGrowth21Case_8_1.target PascalGrowth21Case_8_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 8) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_8_1.nonnegative x hx

end PascalGrowth21Case_8_1

namespace PascalGrowth21Case_8_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([476688,509456,507440,540208,475696,508464,509488,508496,509520,510576,539121,474609,507377,540145,572913,541169,539153,540177,508433,540209,509489,474578,605650,572914,508402,606706,574962,540178,508434,507442,540210,508466,509490,510514,511538,508498,476754,509522,511666,540211,509491,475700,509492,509524,510580,476758,510582,511670,511672].map vector).toArray
def target : Form := ⟨![20286218144000000000,-3372944834000000000,-6574062455000000000,6718363990000000000], terms basis [279122800000000000,380827400000000000,279122800000000000,-712631256000000000,281584800000000000,1730071200000000000,-628382832000000000,281584800000000000,380827400000000000,705833400000000000,-124542453000000000,-530032998000000000,108970896000000000,-702430236000000000,-530032998000000000,-120852084000000000,-306960693000000000,-559435938000000000,-723162309000000000,-22562256000000000,-120852084000000000,113617800000000000,279122800000000000,162202800000000000,1704219600000000000,353098400000000000,222591600000000000,-505753989000000000,-1663047243000000000,392740600000000000,-667956789000000000,2666724000000000000,279133158000000000,705833400000000000,336871800000000000,706196800000000000,222591600000000000,303697800000000000,336871800000000000,-215541552000000000,-639693963000000000,353098400000000000,162202800000000000,380827400000000000,562879800000000000,279122800000000000,705833400000000000,268644600000000000,336871800000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 49 105640875749273098904337222181 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,171,267,1,1,283,283,443,491,0,1,0,57,0,0,635,635,217,313,0,0,1,1,171,267,1,1,249,1,0,57,1,1,203,219,1,649,1,457,0,0,0,0,1,297,0,0,0,0,1,0,1,105,187,235,0,0,1,1,203,219,1,457,0,0,1,521,1,329,1,105,1,0,523,0,1,553,1,537,505,505,0,473,1,25,0,0,0,0,1,0,1,0,11,0,0,0,1,1,377,441,1,617,1,153,0,0,0,0,1,137,0,0,0,0,91,89,409,569,361,473,0,0,459,1,683,0,1,777,1,745,393,393,345,0,1,697,0,0,0,0,507,505,667,569,731,41,0,0,1,1,523,0,1,761,1,713,0,0,0,0,1,601,0,0,0,0,91,89,75,121,587,427,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 8) 2) PascalGrowth21Case_8_2.target PascalGrowth21Case_8_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 8) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_8_2.nonnegative x hx

end PascalGrowth21Case_8_2

namespace PascalGrowth21Case_8_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([540208,475696,508464,509488,508496,539121,474609,507377,540145,572913,541169,539153,540177,508433,540209,509489,574962,540178,508434,540210,509490,476754,509522,540211,509491,510580,511670].map vector).toArray
def target : Form := ⟨![25122850944000000000,-36917034000000000,-6463746855000000000,7556222190000000000], terms basis [-712631256000000000,1340880000000000000,3655080000000000000,-628382832000000000,1340880000000000000,-124542453000000000,-530032998000000000,108970896000000000,-702430236000000000,-530032998000000000,-120852084000000000,-306960693000000000,-559435938000000000,-723162309000000000,-22562256000000000,-120852084000000000,1059960000000000000,-667956789000000000,-1052535243000000000,-667956789000000000,603538758000000000,1059960000000000000,1446180000000000000,-215541552000000000,-639693963000000000,2680380000000000000,1279260000000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 27 5652593573397032 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,91,187,1,1,203,203,283,315,0,1,0,9,0,0,379,379,137,233,0,0,1,1,91,187,1,1,169,1,0,9,1,1,123,139,1,393,1,297,0,0,0,0,1,217,0,0,0,0,1,0,1,57,107,155,0,0,1,1,123,139,1,297,0,0,1,329,1,249,1,57,1,1,331,0,1,425,1,409,0,0,0,0,1,361,0,0,0,0,43,41,27,73,347,267,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 8) 3) PascalGrowth21Case_8_3.target PascalGrowth21Case_8_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 8) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_8_3.nonnegative x hx

end PascalGrowth21Case_8_3

namespace PascalGrowth21Case_9_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,395,0,1,809,1,729,25,25,0,347,1,377,0,0,0,0,1,0,1,0,363,0,0,0,1,329,395,0,1,729,0,347,1,697,1,313,1,0,0,0,0,0,1,1,1,1,1,1,235,283,1,1,299,299,491,651,0,1,0,169,0,0,795,795,249,393,0,0,1,1,235,283,1,1,265,1,0,169,1,25,169,9,1,59,1,155,187,187,0,203,1,0,0,0,0,0,1,0,1,91,1,107,0,0,1,25,649,9,1,539,1,635,667,667,0,683,1,0,0,0,0,0,1,0,1,571,1,587,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,441,553,1,0,507,0,0,0,409,409,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,73,1,0,473,0,0,0,0,0,1,729,169,713,427,1,603,1,779,779,0,891,619,1,0,0,0,0,635,633,443,857,459,841,0,0,1,729,649,713,1,1,123,1,875,875,0,907,139,1,0,0,0,0,155,153,1,761,1,745,0,0,0,0,0,0,1,1,1,1,1,1,1,59,1,1,0,0,0,0,635,633,827,521,0,0,0,0,0,0,0,0,1,1,1,1,1,1,459,539,1,1,0,0,0,0,155,153,219,41,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 9) 0) PascalGrowth21Case_5_0.target PascalGrowth21Case_5_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 9) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_5_0.nonnegative x hx

end PascalGrowth21Case_9_0

namespace PascalGrowth21Case_9_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,331,0,1,745,1,665,25,25,0,283,1,313,0,0,0,0,1,0,1,0,299,0,0,0,1,265,331,0,1,665,0,283,1,633,1,249,1,0,0,0,0,0,1,1,1,1,1,1,171,219,1,1,235,235,427,587,0,1,0,137,0,0,731,731,185,329,0,0,1,1,171,219,1,1,201,1,0,137,1,25,585,9,1,475,1,571,603,603,0,619,1,0,0,0,0,0,1,0,1,507,1,523,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,377,489,1,0,443,0,0,0,345,345,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,73,1,0,409,0,0,0,0,0,1,665,137,649,363,1,539,1,715,715,0,827,555,1,0,0,0,0,571,569,379,793,395,777,0,0,1,665,585,649,1,1,91,1,811,811,0,843,107,1,0,0,0,0,123,121,1,697,1,681,0,0,0,0,0,0,1,1,1,1,1,1,1,59,1,1,0,0,0,0,571,569,763,457,0,0,0,0,0,0,0,0,1,1,1,1,1,1,395,475,1,1,0,0,0,0,123,121,155,41,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 9) 1) PascalGrowth21Case_5_1.target PascalGrowth21Case_5_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 9) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_5_1.nonnegative x hx

end PascalGrowth21Case_9_1

namespace PascalGrowth21Case_9_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,315,0,1,537,1,473,9,9,0,267,1,297,0,0,0,0,1,0,1,0,283,0,0,0,1,249,315,0,1,473,0,267,1,441,1,233,1,0,0,0,0,0,1,1,1,1,1,1,155,203,1,1,219,219,363,427,0,1,0,121,0,0,523,523,169,313,0,0,1,1,155,203,1,1,185,1,0,121,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,57,1,0,345,0,0,0,0,0,1,473,425,457,1,1,75,1,571,571,0,587,91,1,0,0,0,0,107,105,1,505,1,489,0,0,0,0,0,0,1,1,1,1,1,1,1,43,1,1,0,0,0,0,411,409,555,377,0,0,0,0,0,0,0,0,1,1,1,1,1,1,331,395,1,1,0,0,0,0,107,105,139,25,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 9) 2) PascalGrowth21Case_5_2.target PascalGrowth21Case_5_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 9) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_5_2.nonnegative x hx

end PascalGrowth21Case_9_2

namespace PascalGrowth21Case_9_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,0,251,0,1,377,1,345,9,9,0,203,1,233,0,0,0,0,1,0,1,0,219,0,0,0,1,185,251,0,1,345,0,203,1,329,1,169,1,0,0,0,0,0,1,1,1,1,1,1,91,139,1,1,155,155,283,315,0,1,0,57,0,0,363,363,105,249,0,0,1,1,91,139,1,1,121,1,0,57,0,0,0,0,1,1,1,1,1,1,267,299,1,1,0,0,0,0,43,41,75,25,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 9) 3) PascalGrowth21Case_5_3.target PascalGrowth21Case_5_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 9) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_5_3.nonnegative x hx

end PascalGrowth21Case_9_3

namespace PascalGrowth21Case_10_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,507440,540208,475696,508464,509488,508496,473585,474609,507377,540145,572913,541169,473617,507409,508433,507441,509489,505298,441810,572882,407026,505330,440818,506354,539122,474610,475634,508402,573938,606706,542194,506386,474642,507410,540178,508434,507442,540210,475698,508466,509490,508498,509522,507443,509491,441876,572948,509460,540212,475700,508468,508500,509526].map vector).toArray
def target : Form := ⟨![-2133017372400000000,6810820920000000,1552833674160000000,-615657496560000000], terms basis [227758241880000000,-712631256000000000,249654553380000000,661106134320000000,2341070026920000000,-712631256000000000,661106134320000000,-124542453000000000,-530032998000000000,-702430236000000000,108970896000000000,-530032998000000000,-120852084000000000,-306960693000000000,-559435938000000000,-723162309000000000,-22562256000000000,120852084000000000,167661094860000000,36927946440000000,15031634940000000,167661094860000000,56492533440000000,351293283180000000,351293283180000000,175068662580000000,102187764000000000,46714918320000000,848190094920000000,225468253080000000,175737073680000000,66363868620000000,175068662580000000,189537796980000000,-565769025000000000,336163601340000000,-2012735355000000000,-667956789000000000,51959581380000000,46714918320000000,1454567866920000000,12421242000000000,351474147360000000,60543330120000000,-215541552000000000,-639693963000000000,138919417560000000,56547579060000000,56547579060000000,195466996620000000,175737073680000000,225468253080000000,46714918320000000,15031634940000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 0 3 ![1,0,0,2] 1 2 1
(.split 1 3 ![0,1,0,1] 1 1 1
(.split 2 3 ![0,0,1,1] 1 1 1
(.leaf (unpack 54 119664345442202453480548836848274 [-17177,-45784]))
(.split 0 2 ![1,0,3,2] 1 3 1
(.leaf (unpack 54 109939083734611682930138684592801 [53445]))
(.leaf (unpack 54 109443907644515647028963695407762 [-478,4155]))))
(.split 0 1 ![1,3,0,2] 1 3 1
(.leaf (unpack 54 109780626200652722954303994597795 [24343]))
(.split 0 2 ![1,0,3,2] 1 3 1
(.leaf (unpack 54 111365189450938009706174873605025 [-26748,-16859,-63273]))
(.leaf (unpack 54 106908605232772185368806780048018 [])))))
(.split 0 2 ![1,0,1,0] 1 1 1
(.split 3 1 ![1,3,0,2] 1 3 1
(.split 0 2 ![1,0,2,0] 1 1 1
(.split 3 2 ![1,3,3,2] 1 3 1
(.split 0 2 ![1,0,3,0] 1 1 1
(.leaf (unpack 54 108829887948250005927531626107297 [-38412]))
(.leaf (unpack 54 108171303847350183621285292020129 [])))
(.leaf (unpack 54 108171303770611728274653557297569 [])))
(.leaf (unpack 54 108171303770537945800858834833825 [54498])))
(.split 0 2 ![1,0,2,0] 1 1 1
(.split 3 2 ![1,0,3,2] 1 3 1
(.split 1 2 ![1,3,3,2] 1 3 1
(.split 0 2 ![1,0,3,0] 1 1 1
(.leaf (unpack 54 108493168257564400507157573800609 []))
(.leaf (unpack 54 108176255607507325142384888517281 [])))
(.leaf (unpack 54 108176255530769031925339739132833 [-36683,55672])))
(.split 0 1 ![2,3,2,2] 1 1 1
(.leaf (unpack 54 108176255833000414770303483253394 []))
(.leaf (unpack 54 108176255530768887809052151657123 [50023,28426]))))
(.split 0 1 ![2,3,1,2] 1 1 1
(.split 2 1 ![2,3,2,2] 1 1 1
(.leaf (unpack 54 108176255530768958740746282734226 []))
(.leaf (unpack 54 108171303770611746287952555160227 [-51293,43149])))
(.split 0 3 ![3,0,2,2] 2 1 1
(.leaf (unpack 54 108171303770611746287952555160227 [-51293,43149]))
(.leaf (unpack 54 108171303770537945800858834834337 [-40805,-449]))))))
(.split 0 1 ![1,1,0,0] 1 1 1
(.split 0 3 ![3,2,0,2] 2 1 1
(.split 1 3 ![1,2,0,2] 2 1 1
(.split 2 3 ![3,0,2,2] 2 1 1
(.leaf (unpack 54 108171303770667229227986875060882 [54059,-30304]))
(.split 2 1 ![2,2,1,2] 1 1 1
(.leaf (unpack 54 108171303770519655838347153117842 [32798,54621]))
(.leaf (unpack 54 108171303770519489205160940409507 [-19806,13010]))))
(.split 2 3 ![2,2,1,2] 1 1 1
(.leaf (unpack 54 108171303770519655838347153117586 [32798,54621]))
(.leaf (unpack 54 108171303770519489205160939360675 [-19806,-7319]))))
(.leaf (unpack 54 108171303770519488642210988036529 [-22860,39104])))
(.split 1 3 ![3,2,0,2] 2 1 1
(.split 0 3 ![2,0,0,1] 3 1 2
(.split 2 3 ![3,0,2,2] 2 1 1
(.leaf (unpack 54 108171303770519511142685656232594 [30281,21398]))
(.leaf (unpack 54 108171303770519488624412641464995 [33927,-45600])))
(.split 0 1 ![3,1,0,1] 3 1 2
(.split 0 1 ![2,1,0,1] 1 1 3
(.leaf (unpack 54 108171303770519488624412641464995 [33927,-45600]))
(.leaf (unpack 54 108171303770519488554043897287329 [-43853])))
(.split 0 2 ![2,0,1,0] 1 1 1
(.leaf (unpack 54 108171303770519488554043897295521 [-33585,27210]))
(.leaf (unpack 54 108171303770519488549508411826850 [])))))
(.split 0 3 ![3,1,0,1] 3 1 2
(.split 0 3 ![2,1,0,1] 1 1 3
(.leaf (unpack 54 108171303770519488642210985939363 [21057]))
(.leaf (unpack 54 108171303770519488554043897287073 [-43853])))
(.split 0 2 ![2,0,1,0] 1 1 1
(.leaf (unpack 54 108171303770519488584761503388065 [-48208]))
(.leaf (unpack 54 108171303770519488549508411822497 []))))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,123,219,1,1,235,235,555,603,0,1,0,25,0,0,715,715,153,265,0,0,1,1,123,219,1,1,201,1,0,25,1,1,171,155,729,1,585,1,0,0,0,0,249,1,0,0,0,0,0,1,89,1,187,139,0,0,1,1,171,155,585,1,0,0,665,1,281,1,89,1,0,0,0,0,1,1,1,1,1,1,11,41,1,1,0,0,0,0,73,75,57,107,0,0,0,0,585,0,425,0,1,347,1,379,459,459,779,507,1,539,0,0,0,0,649,651,809,683,745,0,0,0,0,0,0,0,1,1,1,1,1,1,761,793,1,1,569,569,409,521,73,75,491,683,0,0,361,361,0,0,0,0,1,1,1,1,1,1,11,617,1,1,0,0,0,0,649,651,633,843,0,0,0,0,0,1,0,553,299,1,395,1,651,651,699,0,571,1,0,0,0,0,0,1,0,1,0,793,0,0,585,1,425,553,1,1,1,1,827,827,859,0,1,1,0,0,0,0,0,1,441,1,313,617,0,0,0,1,0,0,1,1,1,1,473,473,329,0,1,1,0,0,0,0,0,1,0,1,0,41,0,0,0,1,0,0,1,1,1,1,75,75,699,0,1,1,0,0,0,0,0,1,0,1,0,507,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 10) 0) PascalGrowth21Case_10_0.target PascalGrowth21Case_10_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 10) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_10_0.nonnegative x hx

end PascalGrowth21Case_10_0

namespace PascalGrowth21Case_10_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,507440,540208,508464,509488,473585,474609,507377,540145,572913,541169,473617,507409,508433,507441,509489,505298,441810,572882,407026,505330,440818,506354,539122,474610,475634,508402,573938,606706,542194,506386,474642,507410,540178,508434,507442,540210,475698,508466,509490,508498,509522,507443,509491,441876,572948,509460,540212,475700,508468,508500,509526].map vector).toArray
def target : Form := ⟨![26293991836000000000,4199918194000000000,-1198336115000000000,-3089429792000000000], terms basis [47719476000000000,-712631256000000000,117231576000000000,1045781328000000000,-712631256000000000,-124542453000000000,-530032998000000000,-702430236000000000,108970896000000000,-530032998000000000,-120852084000000000,-306960693000000000,-559435938000000000,-723162309000000000,-22562256000000000,120852084000000000,266128722000000000,117231576000000000,47719476000000000,266128722000000000,89670688000000000,557608386000000000,557608386000000000,277886766000000000,196265388000000000,148301328000000000,1346333484000000000,715772232000000000,278947736000000000,136502298000000000,277886766000000000,300853646000000000,-471691401000000000,533593018000000000,-2366832315000000000,-667956789000000000,164951052000000000,148301328000000000,2510963808000000000,12421242000000000,557895472000000000,108785448000000000,-215541552000000000,-639693963000000000,220507012000000000,89758062000000000,89758062000000000,310265074000000000,278947736000000000,715772232000000000,148301328000000000,47719476000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 0 3 ![1,0,0,2] 1 2 1
(.split 1 3 ![0,1,0,1] 1 1 1
(.leaf (unpack 52 8445853672309765277058376794273 []))
(.leaf (unpack 52 6782060975026620919043003121825 [])))
(.leaf (unpack 52 6782060975026620919043003121825 [])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,91,187,1,1,203,203,523,571,0,1,0,25,0,0,683,683,121,233,0,0,1,1,91,187,1,1,169,1,0,25,1,1,139,123,697,1,553,1,0,0,0,0,217,1,0,0,0,0,0,1,73,1,155,107,0,0,1,1,139,123,553,1,0,0,633,1,249,1,73,1,553,0,393,0,1,315,1,347,427,427,747,475,1,507,0,0,0,0,617,619,777,651,713,0,0,0,0,0,0,0,1,1,1,1,1,1,729,761,1,1,537,537,377,489,57,59,459,651,0,0,329,329,0,0,0,0,1,1,1,1,1,1,11,585,1,1,0,0,0,0,617,619,601,811,0,0,0,0,0,1,0,521,267,1,363,1,619,619,667,0,539,1,0,0,0,0,0,1,0,1,0,761,0,0,553,1,393,521,1,1,1,1,795,795,827,0,1,1,0,0,0,0,0,1,409,1,281,585,0,0,0,1,0,0,1,1,1,1,441,441,297,0,1,1,0,0,0,0,0,1,0,1,0,41,0,0,0,1,0,0,1,1,1,1,59,59,667,0,1,1,0,0,0,0,0,1,0,1,0,475,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 10) 1) PascalGrowth21Case_10_1.target PascalGrowth21Case_10_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 10) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_10_1.nonnegative x hx

end PascalGrowth21Case_10_1

namespace PascalGrowth21Case_10_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,507440,540208,508464,509488,473585,474609,507377,540145,572913,541169,473617,507409,508433,507441,509489,441810,572882,474610,475634,573938,542194,507410,508434,507442,540210,475698,508466,509490,509522,507443,509491,508468,508500,509526].map vector).toArray
def target : Form := ⟨![36615882512000000000,13224446538000000000,4805111517000000000,2845059056000000000], terms basis [113617800000000000,-712631256000000000,279122800000000000,1359061200000000000,-712631256000000000,-124542453000000000,-530032998000000000,-702430236000000000,108970896000000000,-530032998000000000,-120852084000000000,-306960693000000000,-559435938000000000,-723162309000000000,-22562256000000000,120852084000000000,279122800000000000,113617800000000000,162202800000000000,353098400000000000,1704219600000000000,222591600000000000,-505753989000000000,-2238624795000000000,-667956789000000000,392740600000000000,353098400000000000,962504400000000000,12421242000000000,90606600000000000,-215541552000000000,-639693963000000000,1704219600000000000,353098400000000000,113617800000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 35 480022927911501824161 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,91,187,1,1,203,203,363,395,0,1,0,25,0,0,491,491,121,233,0,0,1,1,91,187,1,1,169,1,0,25,1,1,139,123,505,1,377,1,0,0,0,0,217,1,0,0,0,0,0,1,73,1,155,107,0,0,1,1,139,123,377,1,0,0,457,1,249,1,73,1,0,0,0,0,1,1,1,1,1,1,11,409,1,1,0,0,0,0,441,443,425,539,0,0,0,0,377,1,297,361,1,1,1,1,523,523,555,0,1,1,0,0,0,0,0,1,313,1,265,409,0,0,0,1,0,0,1,1,1,1,329,329,281,0,1,1,0,0,0,0,0,1,0,1,0,41,0,0,0,1,0,0,1,1,1,1,59,59,475,0,1,1,0,0,0,0,0,1,0,1,0,347,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 10) 2) PascalGrowth21Case_10_2.target PascalGrowth21Case_10_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 10) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_10_2.nonnegative x hx

end PascalGrowth21Case_10_2

namespace PascalGrowth21Case_10_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([507440,508464,509488,473585,474609,507377,540145,572913,541169,473617,507409,508433,507441,509489,542194,507410,508434,507442,509490,509522,507443,509491].map vector).toArray
def target : Form := ⟨![49760976912000000000,20189544738000000000,5243134917000000000,4582300656000000000], terms basis [-712631256000000000,6471720000000000000,-712631256000000000,-124542453000000000,-530032998000000000,-702430236000000000,108970896000000000,-530032998000000000,-120852084000000000,-306960693000000000,-559435938000000000,-723162309000000000,-22562256000000000,120852084000000000,1059960000000000000,-667956789000000000,-1628112795000000000,-667956789000000000,12421242000000000,431460000000000000,-215541552000000000,-639693963000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 22 343932936200 []))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,59,155,1,1,171,171,251,283,0,1,0,9,0,0,331,331,89,201,0,0,1,1,59,155,1,1,137,1,0,9,1,1,107,91,345,1,265,1,0,0,0,0,185,1,0,0,0,0,0,1,41,1,123,75,0,0,1,1,107,91,265,1,0,0,297,1,217,1,41,1,0,1,0,0,1,1,1,1,27,27,315,0,1,1,0,0,0,0,0,1,0,1,0,235,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 10) 3) PascalGrowth21Case_10_3.target PascalGrowth21Case_10_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 10) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_10_3.nonnegative x hx

end PascalGrowth21Case_10_3

namespace PascalGrowth21Case_11_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,363,315,1,1,379,379,731,715,1,0,9,0,0,0,811,811,393,329,0,0,1,1,363,315,1,1,1,345,9,0,0,1,0,395,793,1,681,1,153,153,267,0,297,1,0,0,0,0,0,1,0,1,0,283,0,0,249,1,0,395,681,1,267,0,505,1,233,1,0,1,153,1,137,9,1,27,1,91,171,171,219,0,1,107,0,0,0,0,121,123,201,43,185,59,0,0,681,1,665,9,1,555,1,619,699,699,859,0,1,635,0,0,0,0,649,651,841,571,825,587,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,457,569,121,123,0,747,0,0,409,409,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,41,649,651,425,875,0,0,0,0,153,1,137,729,443,1,651,1,763,763,779,0,0,1,0,0,0,0,0,1,475,1,491,1,0,0,681,1,665,729,1,1,123,1,891,891,907,0,0,1,0,0,0,0,0,1,537,1,521,1,0,0,0,0,0,0,1,1,1,1,1,1,1,59,1,1,0,0,0,0,0,1,0,601,0,0,0,0,0,0,0,0,1,1,1,1,1,1,443,587,1,1,0,0,0,0,0,1,0,73,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 11) 0) PascalGrowth21Case_3_0.target PascalGrowth21Case_3_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 11) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_3_0.nonnegative x hx

end PascalGrowth21Case_11_0

namespace PascalGrowth21Case_11_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,251,203,1,1,267,267,619,603,1,0,9,0,0,0,699,699,281,217,0,0,1,1,251,203,1,1,1,233,9,0,0,1,0,283,681,1,569,1,105,105,155,0,185,1,0,0,0,0,0,1,0,1,0,171,0,0,137,1,0,283,569,1,155,0,393,1,121,1,0,1,569,1,553,9,1,443,1,507,587,587,747,0,1,523,0,0,0,0,537,539,729,459,713,475,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,345,457,73,75,0,635,0,0,297,297,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,25,537,539,313,763,0,0,0,0,105,1,89,617,331,1,539,1,651,651,667,0,0,1,0,0,0,0,0,1,363,1,379,1,0,0,569,1,553,617,1,1,75,1,779,779,795,0,0,1,0,0,0,0,0,1,425,1,409,1,0,0,0,0,0,0,1,1,1,1,1,1,1,43,1,1,0,0,0,0,0,1,0,489,0,0,0,0,0,0,0,0,1,1,1,1,1,1,331,475,1,1,0,0,0,0,0,1,0,57,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 11) 1) PascalGrowth21Case_3_1.target PascalGrowth21Case_3_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 11) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_3_1.nonnegative x hx

end PascalGrowth21Case_11_1

namespace PascalGrowth21Case_11_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,235,187,1,1,251,251,459,443,1,0,9,0,0,0,491,491,265,201,0,0,1,1,235,187,1,1,1,217,9,0,0,1,0,267,473,1,425,1,89,89,139,0,169,1,0,0,0,0,0,1,0,1,0,155,0,0,121,1,0,267,425,1,139,0,313,1,105,1,0,1,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,25,393,395,281,507,0,0,0,0,425,1,409,457,1,1,75,1,523,523,539,0,0,1,0,0,0,0,0,1,345,1,329,1,0,0,0,0,0,0,1,1,1,1,1,1,1,43,1,1,0,0,0,0,0,1,0,377,0,0,0,0,0,0,0,0,1,1,1,1,1,1,299,363,1,1,0,0,0,0,0,1,0,57,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 11) 2) PascalGrowth21Case_3_2.target PascalGrowth21Case_3_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 11) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_3_2.nonnegative x hx

end PascalGrowth21Case_11_2

namespace PascalGrowth21Case_11_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,187,139,1,1,203,203,315,299,1,0,9,0,0,0,347,347,217,153,0,0,1,1,187,139,1,1,1,169,9,0,0,1,0,219,329,1,281,1,41,41,91,0,121,1,0,0,0,0,0,1,0,1,0,107,0,0,73,1,0,219,281,1,91,0,249,1,57,1,0,1,0,0,0,0,1,1,1,1,1,1,235,267,1,1,0,0,0,0,0,1,0,25,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 11) 3) PascalGrowth21Case_3_3.target PascalGrowth21Case_3_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 11) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_3_3.nonnegative x hx

end PascalGrowth21Case_11_3

namespace PascalGrowth21Case_12_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,472624,506416,507440,540208,572976,508464,509488,474704,507472,508496,474736,508528,509584,539121,507377,540145,541169,542193,574961,473617,507409,540177,507441,540209,505298,572882,509394,471538,505330,506354,474610,572914,508402,573938,509426,542194,575986,609778,472594,506386,507410,540178,508434,472626,506418,507442,540210,572978,508466,509490,474706,573010,508498,509522,474738,508530,507443,540211,505364,572948,509460,472628,506420,540212,572980,508468,509492,474708,507476,508500,474740,508532,509588,573014,509526,474742,508534,509592].map vector).toArray
def target : Form := ⟨![-10314780835680000000,-15244326977580000000,-5614285737540000000,5986464714960000000], terms basis [559529564880000000,212726606940000000,3190810357080000000,-4683097026000000000,-243962196000000000,12417889680000000,2374517186820000000,661106134320000000,661106134320000000,384420636000000000,713023141020000000,522601618440000000,1321531874820000000,630725071140000000,-530032998000000000,-120852084000000000,108970896000000000,-702430236000000000,-530032998000000000,-124542453000000000,-530032998000000000,-723162309000000000,-723162309000000000,108970896000000000,-120852084000000000,15031634940000000,167661094860000000,36927946440000000,56492533440000000,175068662580000000,225468253080000000,177477384420000000,175737073680000000,351293283180000000,351293283180000000,46714918320000000,102187764000000000,848190094920000000,56547579060000000,175068662580000000,146625804360000000,14742594000000000,-1437157803000000000,202930869960000000,15031634940000000,225468253080000000,-1437157803000000000,14742594000000000,175737073680000000,699759530820000000,46714918320000000,351474147360000000,148735707120000000,379075593960000000,89136278280000000,138919417560000000,351293283180000000,-639693963000000000,-639693963000000000,56547579060000000,138919417560000000,138919417560000000,56547579060000000,848190094920000000,102187764000000000,46714918320000000,24822999180000000,175737073680000000,46714918320000000,102187764000000000,50383465020000000,138919417560000000,351293283180000000,335322189720000000,36927946440000000,11847226860000000,36927946440000000,93381758820000000,44568139140000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 2 ![0,1,1,0] 1 1 1
(.split 0 2 ![1,0,2,0] 1 2 1
(.split 0 1 ![1,1,3,0] 1 1 1
(.split 0 3 ![1,1,3,1] 1 1 1
(.leaf (unpack 79 133215795848465145825034940938701791892113871913 [-55745,-45524,-31669]))
(.leaf (unpack 79 121792588930791028924674498503241854061427447849 [-23304,-30728])))
(.leaf (unpack 79 121791891011656494362295538183296625093371394089 [19752,-12220])))
(.split 0 3 ![1,0,0,1] 1 1 1
(.split 0 1 ![1,2,2,1] 1 2 1
(.split 0 3 ![1,2,2,2] 1 1 1
(.leaf (unpack 79 121791890331090442064836543778500213408379073577 [42515,52766]))
(.leaf (unpack 79 121791803302545868968359823211280182343267931177 [31022,-11702])))
(.split 0 1 ![1,1,1,1] 1 1 2
(.split 1 3 ![1,2,2,2] 1 1 1
(.leaf (unpack 79 121791803132404685507890591534915096450002740266 [-63865]))
(.leaf (unpack 79 121791803132404685507890591387341143860326323241 [])))
(.leaf (unpack 79 121791803132404685507890591534910592850375369770 [-63865]))))
(.split 0 1 ![1,2,2,0] 1 2 1
(.split 3 1 ![1,2,2,1] 1 2 1
(.leaf (unpack 79 121791803302545868968359823285049144239592200233 [62714,49098]))
(.split 3 0 ![6,2,2,5] 5 1 1
(.split 3 1 ![10,10,10,9] 1 4 1
(.leaf (unpack 79 121791803132404685507890591405787887934031681577 []))
(.split 3 0 ![2,2,2,1] 1 4 5
(.leaf (unpack 79 121791803132404685507885755702509359048588679209 []))
(.leaf (unpack 79 121791803110804730575142932710085866370797040681 [-36360]))))
(.split 3 1 ![1,1,1,1] 1 1 2
(.split 0 1 ![10,10,10,9] 1 4 1
(.leaf (unpack 79 121791803132404685507890591387341143860326324265 []))
(.leaf (unpack 79 121791803110804730575142932710085866370805429289 [-40690,65437])))
(.leaf (unpack 79 121791803132404685507885755684058181744000132137 [])))))
(.split 0 1 ![3,1,1,0] 5 1 2
(.split 3 1 ![6,2,2,5] 5 1 1
(.split 0 1 ![1,1,1,0] 1 2 5
(.split 3 1 ![2,2,2,1] 1 4 5
(.leaf (unpack 79 121791803153672333440444409650523527939364640809 [-16554]))
(.leaf (unpack 79 121791803110804730575144141635905480999975941163 [-41948,51472,12360])))
(.split 0 3 ![3,1,1,2] 1 2 5
(.leaf (unpack 79 121791803110804730575141723784266251741626528811 [-25400,48804]))
(.leaf (unpack 79 121791803110804730574832238768680299154162742313 [42348,-40584,61451]))))
(.split 0 2 ![5,1,5,0] 1 2 1
(.leaf (unpack 79 121791803110804730575141723779654565723199141929 [-50754]))
(.leaf (unpack 79 121791803110804730574831936536937165112127157291 [-422,20040]))))
(.split 0 2 ![2,0,1,0] 3 1 2
(.split 1 2 ![5,1,5,0] 1 2 1
(.leaf (unpack 79 121791803110804730575142932706627101857014249513 [-17178,48131,37561]))
(.leaf (unpack 79 121791803110804730574831936537008096806258242601 [18198,55767])))
(.leaf (unpack 79 121791803110804730574831936536863981618178208809 [7576])))))))
(.split 1 3 ![0,1,0,1] 1 1 1
(.split 0 2 ![1,1,1,0] 1 1 1
(.split 0 3 ![1,1,1,2] 1 2 1
(.split 0 2 ![1,2,2,2] 1 1 1
(.leaf (unpack 79 121791890332419670060621459356256115289302135850 [-19370,-3208]))
(.leaf (unpack 79 121791803132404690578570364807110697525074879530 [])))
(.split 3 2 ![1,2,2,2] 1 1 1
(.leaf (unpack 79 121791803302545868968359824391871803060674516010 [50621]))
(.leaf (unpack 79 121791803111137037575331937494685151220439872554 [10279]))))
(.split 0 3 ![1,0,0,1] 1 1 1
(.split 2 3 ![1,1,1,2] 1 2 1
(.leaf (unpack 79 121791803132072383578386200521961344755131917354 [14122]))
(.split 0 1 ![1,1,0,2] 1 1 1
(.leaf (unpack 79 121791803110804730577618812862466121213570085930 [-4487,48526]))
(.split 0 2 ![3,1,1,2] 2 1 1
(.leaf (unpack 79 121791803110804730575144141635905480999979873322 [15844,-20177,12360]))
(.leaf (unpack 79 121791803110804730575141723784266322106076800042 [])))))
(.split 0 1 ![1,1,0,1] 1 1 1
(.split 3 1 ![1,1,0,2] 1 1 1
(.leaf (unpack 79 121791803110804730575142935145074098498967073834 [12238,-55251]))
(.split 3 2 ![3,1,1,2] 2 1 1
(.leaf (unpack 79 121791803110804730575141723784266251741630460970 [8620,711]))
(.leaf (unpack 79 121791803110804730574832238773309999562504971306 []))))
(.split 3 2 ![3,1,1,2] 2 1 1
(.split 0 3 ![6,1,1,2] 3 1 1
(.split 0 2 ![15,5,5,4] 2 3 1
(.leaf (unpack 79 121791803110804730574832238777903671182423389226 [18277,-56338,-48454]))
(.leaf (unpack 79 121791803110804730574831936546160537148977476650 [-45411,18891])))
(.leaf (unpack 79 121791803110804730574831936536863981618178454570 [46645,11718])))
(.leaf (unpack 79 121791803110804730574831936536863981618177942570 []))))))
(.split 0 1 ![1,1,0,0] 1 1 1
(.split 0 2 ![1,3,2,0] 1 2 1
(.leaf (unpack 79 121791803132404685506730066669800635974487987259 [30088,-27750,-33444]))
(.leaf (unpack 79 121791803110804730574834657898931995015342543899 [-24921,18852])))
(.split 0 3 ![2,1,0,1] 2 1 1
(.split 1 2 ![1,3,2,0] 1 2 1
(.split 0 2 ![2,5,4,1] 1 4 1
(.leaf (unpack 79 121791803143038509473009355874099229499569034282 [-18371]))
(.split 0 3 ![1,1,0,1] 1 1 2
(.leaf (unpack 79 121791803110804730574991818237035152734344795178 [43619]))
(.split 0 1 ![5,5,2,2] 2 1 1
(.leaf (unpack 79 121791803110804730574832238848249897366244906026 []))
(.leaf (unpack 79 121791803110804730574831936542125311887148405802 [-26232])))))
(.split 0 3 ![1,1,0,1] 1 1 2
(.split 1 3 ![1,2,0,1] 1 1 1
(.leaf (unpack 79 121791803110804730574834657880485250941632992314 [13130,-3631]))
(.leaf (unpack 79 121791803110804730574832238774467424671034070075 [5439,37689])))
(.split 0 2 ![5,5,2,2] 2 1 1
(.leaf (unpack 79 121791803110804730574832238922041377260710483003 [5439,46893,-18061]))
(.leaf (unpack 79 121791803110804730574831936537261424289588270138 [13154,57230])))))
(.split 0 2 ![1,2,2,0] 1 2 1
(.split 1 2 ![1,3,2,0] 1 2 1
(.split 3 2 ![2,5,4,1] 1 4 1
(.leaf (unpack 79 121791803132404685507890591774740713437987689513 []))
(.split 3 1 ![5,5,2,2] 2 1 1
(.leaf (unpack 79 121791803111137037574089161770568056502551401513 []))
(.leaf (unpack 79 121791803110804730574831936542125311887148405802 [-26232]))))
(.split 3 2 ![5,5,2,2] 2 1 1
(.split 1 0 ![4,5,2,0] 3 1 1
(.leaf (unpack 79 121791803110804730574831936547624207032167781433 [-21276,5972]))
(.leaf (unpack 79 121791803110804730574832541005922328328327746617 [40734,-49318])))
(.split 1 0 ![4,5,2,0] 3 1 1
(.leaf (unpack 79 121791803110804730574831936537225395492569306171 [1416,-34245]))
(.leaf (unpack 79 121791803110804730574831936537225395492569306171 [-59519,16510])))))
(.split 0 2 ![3,1,1,0] 5 1 2
(.split 1 2 ![4,5,2,0] 3 1 1
(.leaf (unpack 79 121791803110804730574831936537225395492569306171 [1416,-34245]))
(.leaf (unpack 79 121791803110804730574831936536865107518084699161 [])))
(.leaf (unpack 79 121791803110804730574831936536863981618177856541 [8667]))))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,283,267,937,1,681,1,0,0,0,0,361,1,0,0,0,0,0,1,73,1,299,235,0,0,1,1,283,267,681,1,0,0,761,1,393,1,73,1,1,0,379,0,1,921,1,745,57,57,0,315,1,345,0,0,0,0,1,0,1,0,331,0,0,0,1,281,379,0,1,745,0,315,1,665,1,249,1,0,59,1,155,75,1,217,1,201,41,41,25,0,1,169,0,0,0,0,107,105,139,121,187,9,0,0,1,1,1,75,1,427,1,555,0,0,0,0,1,0,0,0,0,0,1,0,1,779,1,843,0,0,747,683,1115,1035,1,1177,1,1161,1017,1017,1001,953,1,857,649,649,633,473,107,105,827,523,1147,971,457,457,1,683,667,1035,1,873,1,793,489,489,0,409,1,0,0,0,0,0,1,0,1,1051,1,1195,0,0,59,1,155,585,507,1177,539,905,603,603,619,0,699,857,0,0,0,0,795,793,827,1081,891,985,0,0,1,1,1,585,1,873,1,105,0,0,0,0,1,0,0,0,0,0,1,0,1,569,1,441,0,0,747,1,1115,763,1,1257,1,1241,729,729,713,0,1,1129,0,0,0,0,795,793,1099,809,1227,9,0,0,1,1,667,763,1,1209,1,1065,0,0,0,0,1,697,0,0,0,0,1,0,1,91,507,843,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 12) 0) PascalGrowth21Case_12_0.target PascalGrowth21Case_12_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 12) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_12_0.nonnegative x hx

end PascalGrowth21Case_12_0

namespace PascalGrowth21Case_12_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,507440,540208,572976,508464,507472,539121,507377,540145,541169,542193,574961,473617,507409,540177,507441,540209,505298,572882,509394,471538,505330,506354,474610,572914,508402,573938,509426,542194,575986,609778,472594,506386,507410,540178,508434,472626,506418,507442,540210,572978,508466,509490,474706,573010,508498,509522,474738,508530,507443,540211,505364,572948,509460,472628,506420,540212,572980,508468,509492,474708,507476,508500,474740,508532,509588,573014,509526,474742,508534,509592].map vector).toArray
def target : Form := ⟨![10035085671000000000,-3984381373000000000,-3630656231000000000,8353327685000000000], terms basis [117231576000000000,-3718488066000000000,-500242620000000000,59132808000000000,1056828504000000000,128140212000000000,-530032998000000000,-120852084000000000,108970896000000000,-702430236000000000,-530032998000000000,-124542453000000000,-530032998000000000,-723162309000000000,-723162309000000000,108970896000000000,-120852084000000000,47719476000000000,266128722000000000,117231576000000000,89670688000000000,277886766000000000,715772232000000000,312872958000000000,278947736000000000,557608386000000000,557608386000000000,148301328000000000,196265388000000000,1346333484000000000,89758062000000000,277886766000000000,232739372000000000,82867770000000000,-1791254763000000000,364630184000000000,47719476000000000,715772232000000000,-1791254763000000000,82867770000000000,278947736000000000,1461080352000000000,148301328000000000,557895472000000000,267251248000000000,601707292000000000,282972312000000000,220507012000000000,557608386000000000,-639693963000000000,-639693963000000000,89758062000000000,220507012000000000,220507012000000000,89758062000000000,1346333484000000000,196265388000000000,148301328000000000,118204758000000000,278947736000000000,148301328000000000,196265388000000000,159947508000000000,220507012000000000,557608386000000000,532257444000000000,117231576000000000,56415366000000000,117231576000000000,296450028000000000,141486156000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 2 ![0,1,1,0] 1 1 1
(.leaf (unpack 71 1858488506778455910982201317576586087762561 [21662]))
(.leaf (unpack 71 1858395436216168081812963162464617628829250 [-35327,-41043,43932])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,155,139,809,1,553,1,0,0,0,0,233,1,0,0,0,0,0,1,41,1,171,107,0,0,1,1,155,139,553,1,0,0,633,1,265,1,41,1,1,0,251,0,1,793,1,617,25,25,0,187,1,217,0,0,0,0,1,0,1,0,203,0,0,0,1,153,251,0,1,617,0,187,1,537,1,121,1,0,1,1,1,43,1,299,1,427,0,0,0,0,1,0,0,0,0,0,1,0,1,651,1,715,0,0,619,555,987,907,1,1049,1,1033,889,889,873,825,1,729,521,521,505,345,75,73,699,395,1019,843,329,329,1,555,539,907,1,745,1,665,361,361,0,281,1,0,0,0,0,0,1,0,1,923,1,1067,0,0,27,1,91,457,379,1049,411,777,475,475,491,0,571,729,0,0,0,0,667,665,699,953,763,857,0,0,1,1,1,457,1,745,1,73,0,0,0,0,1,0,0,0,0,0,1,0,1,441,1,313,0,0,619,1,987,635,1,1129,1,1113,601,601,585,0,1,1001,0,0,0,0,667,665,971,681,1099,9,0,0,1,1,539,635,1,1081,1,937,0,0,0,0,1,569,0,0,0,0,1,0,1,59,379,715,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 12) 1) PascalGrowth21Case_12_1.target PascalGrowth21Case_12_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 12) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_12_1.nonnegative x hx

end PascalGrowth21Case_12_1

namespace PascalGrowth21Case_12_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([509456,507440,540208,572976,508464,539121,507377,540145,541169,542193,574961,473617,507409,540177,507441,540209,505298,509394,506354,474610,509426,542194,507410,540178,508434,472626,506418,507442,540210,508466,509490,573010,509522,507443,540211,540212,572980,508468,474708,507476,508500,573014,509526,474742,508534,509592].map vector).toArray
def target : Form := ⟨![19762848315000000000,8204154009000000000,654523389000000000,13328239399000000000], terms basis [279122800000000000,-3236183586000000000,-628382832000000000,281584800000000000,705833400000000000,-530032998000000000,-120852084000000000,108970896000000000,-702430236000000000,-530032998000000000,-124542453000000000,-530032998000000000,-723162309000000000,-723162309000000000,108970896000000000,-120852084000000000,113617800000000000,279122800000000000,1704219600000000000,222591600000000000,353098400000000000,162202800000000000,279133158000000000,-1663047243000000000,303697800000000000,113617800000000000,1704219600000000000,-1663047243000000000,279133158000000000,1668337800000000000,353098400000000000,222591600000000000,673743600000000000,-639693963000000000,-639693963000000000,162202800000000000,353098400000000000,562879800000000000,353098400000000000,162202800000000000,380827400000000000,279122800000000000,268644600000000000,279122800000000000,705833400000000000,336871800000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 46 1735613743899568664064590721 [-41988,6737]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,139,123,553,1,377,1,0,0,0,0,217,1,0,0,0,0,0,1,41,1,155,91,0,0,1,1,139,123,377,1,0,0,457,1,249,1,41,1,1,0,235,0,1,537,1,441,25,25,0,171,1,201,0,0,0,0,1,0,1,0,187,0,0,0,1,137,235,0,1,441,0,171,1,361,1,105,1,0,1,379,363,571,1,521,1,473,297,297,0,265,1,0,0,0,0,0,1,0,1,587,1,667,0,0,1,1,1,345,1,521,1,73,0,0,0,0,1,0,0,0,0,0,1,0,1,329,1,281,0,0,443,1,635,459,1,729,1,713,425,425,409,0,1,649,0,0,0,0,475,473,619,489,699,9,0,0,1,1,363,459,1,681,1,601,0,0,0,0,1,393,0,0,0,0,1,0,1,59,315,507,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 12) 2) PascalGrowth21Case_12_2.target PascalGrowth21Case_12_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 12) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_12_2.nonnegative x hx

end PascalGrowth21Case_12_2

namespace PascalGrowth21Case_12_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([507440,540208,572976,539121,507377,540145,541169,542193,574961,473617,507409,540177,507441,540209,474610,507410,540178,508434,507442,540210,573010,507443,540211,508468,509526].map vector).toArray
def target : Form := ⟨![24876739515000000000,21591573009000000000,6564734589000000000,16095372399000000000], terms basis [-3236183586000000000,-628382832000000000,1340880000000000000,-530032998000000000,-120852084000000000,108970896000000000,-702430236000000000,-530032998000000000,-124542453000000000,-530032998000000000,-723162309000000000,-723162309000000000,108970896000000000,-120852084000000000,1059960000000000000,603538758000000000,-1052535243000000000,1446180000000000000,-1052535243000000000,603538758000000000,1059960000000000000,-639693963000000000,-639693963000000000,2680380000000000000,1279260000000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 25 425015501654048 [-40499]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,107,91,361,1,265,1,0,0,0,0,185,1,0,0,0,0,0,1,25,1,123,59,0,0,1,1,107,91,265,1,0,0,313,1,217,1,25,1,1,0,203,0,1,345,1,297,9,9,0,139,1,169,0,0,0,0,1,0,1,0,155,0,0,0,1,105,203,0,1,297,0,139,1,249,1,73,1,0,1,1,251,315,1,393,1,377,0,0,0,0,1,281,0,0,0,0,1,0,1,43,235,331,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 12) 3) PascalGrowth21Case_12_3.target PascalGrowth21Case_12_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 12) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_12_3.nonnegative x hx

end PascalGrowth21Case_12_3

namespace PascalGrowth21Case_13_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,155,171,1,729,1,585,0,0,0,0,1,249,0,0,0,0,1,0,1,89,139,187,0,0,1,1,155,171,1,585,0,0,1,665,1,281,1,89,0,0,0,0,1,1,1,1,1,1,219,123,1,1,235,235,603,555,1,0,25,0,0,0,715,715,265,153,0,0,1,1,219,123,1,1,1,201,25,0,0,0,0,0,1,1,1,1,1,1,41,11,1,1,0,0,0,0,75,73,107,57,0,0,0,0,1,0,553,0,1,299,1,395,651,651,0,699,1,571,0,0,0,0,1,0,1,0,793,0,0,0,0,0,0,0,1,1,1,1,1,1,793,761,1,1,569,569,521,409,75,73,683,491,0,0,361,361,1,0,0,0,1,1,1,1,473,473,0,329,1,1,0,0,0,0,1,0,1,0,41,0,0,0,0,585,0,425,347,1,379,1,459,459,507,779,539,1,0,0,0,0,651,649,683,809,0,745,0,0,1,585,553,425,1,1,1,1,827,827,0,859,1,1,0,0,0,0,1,0,1,441,617,313,0,0,0,0,0,0,1,1,1,1,1,1,617,11,1,1,0,0,0,0,651,649,843,633,0,0,0,0,1,0,0,0,1,1,1,1,75,75,0,699,1,1,0,0,0,0,1,0,1,0,507,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 13) 0) PascalGrowth21Case_10_0.target PascalGrowth21Case_10_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 13) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_10_0.nonnegative x hx

end PascalGrowth21Case_13_0

namespace PascalGrowth21Case_13_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,123,139,1,697,1,553,0,0,0,0,1,217,0,0,0,0,1,0,1,73,107,155,0,0,1,1,123,139,1,553,0,0,1,633,1,249,1,73,0,0,0,0,1,1,1,1,1,1,187,91,1,1,203,203,571,523,1,0,25,0,0,0,683,683,233,121,0,0,1,1,187,91,1,1,1,169,25,0,1,0,521,0,1,267,1,363,619,619,0,667,1,539,0,0,0,0,1,0,1,0,761,0,0,0,0,0,0,0,1,1,1,1,1,1,761,729,1,1,537,537,489,377,59,57,651,459,0,0,329,329,1,0,0,0,1,1,1,1,441,441,0,297,1,1,0,0,0,0,1,0,1,0,41,0,0,0,0,553,0,393,315,1,347,1,427,427,475,747,507,1,0,0,0,0,619,617,651,777,0,713,0,0,1,553,521,393,1,1,1,1,795,795,0,827,1,1,0,0,0,0,1,0,1,409,585,281,0,0,0,0,0,0,1,1,1,1,1,1,585,11,1,1,0,0,0,0,619,617,811,601,0,0,0,0,1,0,0,0,1,1,1,1,59,59,0,667,1,1,0,0,0,0,1,0,1,0,475,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 13) 1) PascalGrowth21Case_10_1.target PascalGrowth21Case_10_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 13) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_10_1.nonnegative x hx

end PascalGrowth21Case_13_1

namespace PascalGrowth21Case_13_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,123,139,1,505,1,377,0,0,0,0,1,217,0,0,0,0,1,0,1,73,107,155,0,0,1,1,123,139,1,377,0,0,1,457,1,249,1,73,0,0,0,0,1,1,1,1,1,1,187,91,1,1,203,203,395,363,1,0,25,0,0,0,491,491,233,121,0,0,1,1,187,91,1,1,1,169,25,0,1,0,0,0,1,1,1,1,329,329,0,281,1,1,0,0,0,0,1,0,1,0,41,0,0,0,1,377,361,297,1,1,1,1,523,523,0,555,1,1,0,0,0,0,1,0,1,313,409,265,0,0,0,0,0,0,1,1,1,1,1,1,409,11,1,1,0,0,0,0,443,441,539,425,0,0,0,0,1,0,0,0,1,1,1,1,59,59,0,475,1,1,0,0,0,0,1,0,1,0,347,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 13) 2) PascalGrowth21Case_10_2.target PascalGrowth21Case_10_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 13) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_10_2.nonnegative x hx

end PascalGrowth21Case_13_2

namespace PascalGrowth21Case_13_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,91,107,1,345,1,265,0,0,0,0,1,185,0,0,0,0,1,0,1,41,75,123,0,0,1,1,91,107,1,265,0,0,1,297,1,217,1,41,0,0,0,0,1,1,1,1,1,1,155,59,1,1,171,171,283,251,1,0,9,0,0,0,331,331,201,89,0,0,1,1,155,59,1,1,1,137,9,0,1,0,0,0,1,1,1,1,27,27,0,315,1,1,0,0,0,0,1,0,1,0,235,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 13) 3) PascalGrowth21Case_10_3.target PascalGrowth21Case_10_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 13) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_10_3.nonnegative x hx

end PascalGrowth21Case_13_3

namespace PascalGrowth21Case_14_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([505392,506416,474672,507440,540208,508464,509488,540240,573008,508496,509520,573040,508528,473585,507377,540145,541169,542193,574961,539153,507409,540177,507441,540209,472530,474578,607698,471538,472562,506354,474610,572914,508402,573938,574962,607730,575986,577010,505362,506386,507410,540178,508434,505394,506418,474674,507442,540210,508466,509490,474706,573010,508498,509522,573042,508530,509618,507443,540211,472596,474644,505396,506420,474676,507444,508468,509492,540244,573012,508500,509524,573044,508532,509620,474710,573046,508534,509622,509624].map vector).toArray
def target : Form := ⟨![-10482066565200000000,-6171706456560000000,-4526638739220000000,7462207560600000000], terms basis [212726606940000000,3190810357080000000,12417889680000000,-243962196000000000,-4683097026000000000,1482720902820000000,667653017580000000,384420636000000000,661106134320000000,50383465020000000,12417889680000000,522601618440000000,93381758820000000,-530032998000000000,108970896000000000,-120852084000000000,-702430236000000000,-124542453000000000,-530032998000000000,-530032998000000000,-723162309000000000,-723162309000000000,-120852084000000000,108970896000000000,15031634940000000,167661094860000000,36927946440000000,56492533440000000,175068662580000000,225468253080000000,175737073680000000,177477384420000000,351293283180000000,351293283180000000,102187764000000000,46714918320000000,848190094920000000,56547579060000000,175068662580000000,146625804360000000,-1437157803000000000,14742594000000000,379075593960000000,15031634940000000,225468253080000000,175737073680000000,14742594000000000,-1437157803000000000,699759530820000000,81496085580000000,148735707120000000,351474147360000000,202930869960000000,93429836640000000,138919417560000000,351293283180000000,44568139140000000,-639693963000000000,-639693963000000000,56547579060000000,138919417560000000,56547579060000000,848190094920000000,46714918320000000,102187764000000000,351293283180000000,306580512420000000,102187764000000000,46714918320000000,50383465020000000,175737073680000000,138919417560000000,24822999180000000,167661094860000000,36927946440000000,36927946440000000,93381758820000000,11847226860000000,44568139140000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 2 ![0,1,1,0] 1 1 1
(.split 0 2 ![1,0,2,0] 1 2 1
(.leaf (unpack 79 121791803564404439503539419699224407441854075946 [5700,-28115]))
(.split 0 1 ![1,2,2,0] 1 2 1
(.leaf (unpack 79 121791803158989245407590060106515082222914409514 [36602,-13053]))
(.split 0 2 ![2,0,1,0] 3 1 2
(.leaf (unpack 79 121791803110804730560072841226341372567936736298 [56132,6718,28616]))
(.split 0 1 ![3,1,1,0] 5 1 2
(.leaf (unpack 79 121791803110804730560072236763143334877189348394 [59519,-40221]))
(.leaf (unpack 79 121791803110804730559994789952733919227896323114 [-53507,-63590]))))))
(.split 0 2 ![1,2,2,0] 1 2 1
(.leaf (unpack 79 121791803123100089521126533722496294156397532190 [1671,-11961,-28965]))
(.split 0 3 ![1,0,0,2] 1 2 1
(.leaf (unpack 79 121791803112466265554764998381579493288348832814 [8012,-50521,2545]))
(.split 0 2 ![3,1,1,0] 5 1 2
(.split 0 1 ![3,3,1,0] 1 2 1
(.leaf (unpack 79 121791803110804730559994865517899387513335010334 [29337,-28604]))
(.leaf (unpack 79 121791803110804730559994789953401859347894850590 [-8411,-22227])))
(.split 0 3 ![2,0,0,1] 3 1 2
(.split 2 1 ![3,3,1,0] 1 2 1
(.leaf (unpack 79 121791803110804730559994789952879441791119881253 [-21696,-51747]))
(.leaf (unpack 79 121791803110804730559994789952752215101646656542 [23170])))
(.split 0 1 ![1,1,0,0] 1 1 1
(.split 2 1 ![3,3,1,0] 1 2 1
(.leaf (unpack 79 121791803110804730559994789952735326603044019237 [43566]))
(.leaf (unpack 79 121791803110804730559994789952733919227892028438 [])))
(.leaf (unpack 79 121791803110804730559994789952733919227892028439 [8667]))))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,379,937,1,761,1,73,73,283,0,345,1,0,0,0,0,0,1,0,1,0,315,0,0,265,1,0,379,761,1,283,0,665,1,249,1,0,1,1,1,235,267,1,921,1,649,0,0,0,0,1,329,0,0,0,0,1,0,1,57,219,299,0,0,1,1,235,267,1,649,0,0,1,745,1,361,1,57,1,75,59,123,1,105,1,89,25,25,0,9,1,0,0,0,0,0,1,0,1,139,1,187,0,0,1,75,553,123,1,507,1,539,587,587,0,603,1,0,0,0,0,0,1,0,1,827,1,875,0,0,651,763,1035,1083,1,1065,1,1049,1001,1001,953,985,1,681,633,633,457,617,1,0,491,827,971,1147,441,441,1,763,747,1083,1,793,1,777,713,713,0,697,1,0,0,0,0,0,1,0,1,1099,1,1211,0,0,1,1,59,1,411,1177,523,889,0,0,0,0,683,841,0,0,0,0,779,777,731,1129,811,1065,0,0,1,1,553,1,1,905,1,201,0,0,0,0,1,153,0,0,0,0,91,89,569,857,425,793,0,0,651,1,1035,667,1,1257,1,1225,473,473,393,0,1,1113,0,0,0,0,779,777,1019,857,1195,105,0,0,1,1,747,667,1,1241,1,1161,0,0,0,0,1,841,0,0,0,0,91,89,43,169,811,507,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 14) 0) PascalGrowth21Case_14_0.target PascalGrowth21Case_14_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 14) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_14_0.nonnegative x hx

end PascalGrowth21Case_14_0

namespace PascalGrowth21Case_14_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([474672,507440,540208,508464,509488,540240,508496,509520,508528,473585,507377,540145,541169,542193,574961,539153,507409,540177,507441,540209,472530,474578,607698,471538,472562,506354,474610,572914,508402,573938,574962,607730,575986,577010,505362,506386,507410,540178,508434,505394,506418,474674,507442,540210,508466,509490,474706,573010,508498,509522,573042,508530,509618,507443,540211,472596,474644,505396,506420,474676,507444,508468,509492,540244,573012,508500,509524,573044,508532,509620,474710,573046,508534,509622,509624].map vector).toArray
def target : Form := ⟨![9504019863000000000,-4707811995000000000,-3955321943000000000,4947864338000000000], terms basis [59132808000000000,-500242620000000000,-3718488066000000000,565440876000000000,117231576000000000,128140212000000000,159947508000000000,59132808000000000,296450028000000000,-530032998000000000,108970896000000000,-120852084000000000,-702430236000000000,-124542453000000000,-530032998000000000,-530032998000000000,-723162309000000000,-723162309000000000,-120852084000000000,108970896000000000,47719476000000000,266128722000000000,117231576000000000,89670688000000000,277886766000000000,715772232000000000,278947736000000000,312872958000000000,557608386000000000,557608386000000000,196265388000000000,148301328000000000,1346333484000000000,89758062000000000,277886766000000000,232739372000000000,-1791254763000000000,82867770000000000,601707292000000000,47719476000000000,715772232000000000,278947736000000000,82867770000000000,-1791254763000000000,1461080352000000000,258717732000000000,267251248000000000,557895472000000000,364630184000000000,296602656000000000,220507012000000000,557608386000000000,141486156000000000,-639693963000000000,-639693963000000000,89758062000000000,220507012000000000,89758062000000000,1346333484000000000,148301328000000000,196265388000000000,557608386000000000,486635734000000000,196265388000000000,148301328000000000,159947508000000000,278947736000000000,220507012000000000,118204758000000000,266128722000000000,117231576000000000,117231576000000000,296450028000000000,56415366000000000,141486156000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.split 1 2 ![0,1,1,0] 1 1 1
(.leaf (unpack 75 475771521168486895629457480358962279343090050 [352]))
(.leaf (unpack 75 475749231281916729234171582840726073894852226 [-43817,-59963,-18834])))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,315,873,1,697,1,41,41,219,0,281,1,0,0,0,0,0,1,0,1,0,251,0,0,201,1,0,315,697,1,219,0,601,1,185,1,0,1,1,1,171,203,1,857,1,585,0,0,0,0,1,265,0,0,0,0,1,0,1,25,155,235,0,0,1,1,171,203,1,585,0,0,1,681,1,297,1,25,1,43,489,91,1,443,1,475,523,523,0,539,1,0,0,0,0,0,1,0,1,763,1,811,0,0,587,699,971,1019,1,1001,1,985,937,937,889,921,1,617,569,569,393,553,1,0,427,763,907,1083,377,377,1,699,683,1019,1,729,1,713,649,649,0,633,1,0,0,0,0,0,1,0,1,1035,1,1147,0,0,1,1,27,1,347,1113,459,825,0,0,0,0,619,777,0,0,0,0,715,713,667,1065,747,1001,0,0,1,1,489,1,1,841,1,137,0,0,0,0,1,105,0,0,0,0,59,57,505,793,361,729,0,0,587,1,971,603,1,1193,1,1161,409,409,329,0,1,1049,0,0,0,0,715,713,955,793,1131,73,0,0,1,1,683,603,1,1177,1,1097,0,0,0,0,1,777,0,0,0,0,59,57,11,121,747,443,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 14) 1) PascalGrowth21Case_14_1.target PascalGrowth21Case_14_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 14) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_14_1.nonnegative x hx

end PascalGrowth21Case_14_1

namespace PascalGrowth21Case_14_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([474672,507440,540208,508464,509488,508496,509520,508528,473585,507377,540145,541169,542193,574961,539153,507409,540177,507441,540209,472530,607698,506354,572914,574962,607730,507410,540178,505394,506418,507442,540210,508466,509490,474706,508498,509522,509618,507443,540211,474676,507444,540244,573012,508500,508532,474710,573046,508534,509622,509624].map vector).toArray
def target : Form := ⟨![18498405915000000000,-1429653591000000000,-259282611000000000,7025215790000000000], terms basis [281584800000000000,-628382832000000000,-3236183586000000000,1730071200000000000,279122800000000000,380827400000000000,281584800000000000,705833400000000000,-530032998000000000,108970896000000000,-120852084000000000,-702430236000000000,-124542453000000000,-530032998000000000,-530032998000000000,-723162309000000000,-723162309000000000,-120852084000000000,108970896000000000,113617800000000000,279122800000000000,1704219600000000000,222591600000000000,162202800000000000,353098400000000000,-1663047243000000000,279133158000000000,113617800000000000,1704219600000000000,279133158000000000,-1663047243000000000,1668337800000000000,615994600000000000,222591600000000000,303697800000000000,706196800000000000,336871800000000000,-639693963000000000,-639693963000000000,353098400000000000,162202800000000000,162202800000000000,353098400000000000,380827400000000000,562879800000000000,279122800000000000,279122800000000000,705833400000000000,268644600000000000,336871800000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 50 428765495581079651223551366466 [-51021]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,299,617,1,489,1,41,41,203,0,265,1,0,0,0,0,0,1,0,1,0,235,0,0,185,1,0,299,489,1,203,0,425,1,169,1,0,1,1,1,155,187,1,601,1,409,0,0,0,0,1,249,0,0,0,0,1,0,1,25,139,219,0,0,1,1,155,187,1,409,0,0,1,473,1,281,1,25,1,491,475,667,1,521,1,505,457,457,0,441,1,0,0,0,0,0,1,0,1,683,1,747,0,0,1,1,377,1,1,585,1,121,0,0,0,0,1,89,0,0,0,0,59,57,393,569,329,521,0,0,411,1,651,427,1,793,1,761,345,345,313,0,1,697,0,0,0,0,507,505,635,569,731,73,0,0,1,1,475,427,1,777,1,713,0,0,0,0,1,553,0,0,0,0,59,57,11,105,539,363,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 14) 2) PascalGrowth21Case_14_2.target PascalGrowth21Case_14_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 14) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_14_2.nonnegative x hx

end PascalGrowth21Case_14_2

namespace PascalGrowth21Case_14_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
def basis : Array IVec := ([474672,507440,540208,508464,509520,473585,507377,540145,541169,542193,574961,539153,507409,540177,507441,540209,572914,507410,540178,507442,540210,474706,508498,507443,540211,508532,509622].map vector).toArray
def target : Form := ⟨![24876739515000000000,3163833009000000000,5223854589000000000,7556222190000000000], terms basis [1340880000000000000,-628382832000000000,-3236183586000000000,3655080000000000000,1340880000000000000,-530032998000000000,108970896000000000,-120852084000000000,-702430236000000000,-124542453000000000,-530032998000000000,-530032998000000000,-723162309000000000,-723162309000000000,-120852084000000000,108970896000000000,1059960000000000000,-1052535243000000000,603538758000000000,603538758000000000,-1052535243000000000,1059960000000000000,1446180000000000000,-639693963000000000,-639693963000000000,2680380000000000000,1279260000000000000]⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def certificate : Tree := (.leaf (unpack 27 7908385559159170 [7078]))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem nonnegative (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval target x :=
  orthant target.linear target.terms certificate (by decide +kernel) x hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,251,393,1,329,1,41,41,155,0,217,1,0,0,0,0,0,1,0,1,0,187,0,0,137,1,0,251,329,1,155,0,297,1,121,1,0,1,1,1,107,139,1,377,1,281,0,0,0,0,1,201,0,0,0,0,1,0,1,25,91,171,0,0,1,1,107,139,1,281,0,0,1,313,1,233,1,25,1,1,315,299,1,425,1,409,0,0,0,0,1,361,0,0,0,0,59,57,11,73,347,267,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 14) 3) PascalGrowth21Case_14_3.target PascalGrowth21Case_14_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 14) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_14_3.nonnegative x hx

end PascalGrowth21Case_14_3

namespace PascalGrowth21Case_15_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,315,331,1,777,1,665,0,0,0,0,1,361,0,0,0,0,1,0,1,9,299,347,0,0,1,1,315,331,1,665,0,0,1,681,1,377,1,9,0,0,0,0,1,1,1,1,1,1,219,267,1,1,283,283,443,571,0,1,0,105,0,0,763,763,233,313,0,0,1,1,219,267,1,1,249,1,0,105,1,0,105,0,1,27,1,59,155,155,0,171,1,123,0,0,0,0,1,0,1,0,185,0,0,0,1,0,569,0,1,491,1,523,619,619,0,635,1,587,0,0,0,0,1,0,1,0,793,0,0,0,0,0,0,0,1,1,1,1,1,1,793,841,1,1,585,585,425,537,1,0,475,0,0,0,409,409,0,0,0,0,1,1,1,1,1,1,185,713,1,1,121,121,0,73,1,0,1,0,0,0,0,0,1,665,105,649,395,1,507,1,747,747,0,891,555,1,0,0,0,0,619,617,475,857,0,825,0,0,1,665,569,649,1,1,43,1,875,875,0,907,91,1,0,0,0,0,155,153,1,729,457,697,0,0,0,0,0,0,1,1,1,1,1,1,457,171,1,1,0,0,0,0,619,617,811,601,0,0,0,0,0,0,0,0,1,1,1,1,1,1,0,635,1,1,0,0,0,0,155,153,203,137,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 15) 0) PascalGrowth21Case_4_0.target PascalGrowth21Case_4_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 15) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_4_0.nonnegative x hx

end PascalGrowth21Case_15_0

namespace PascalGrowth21Case_15_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,283,299,1,745,1,633,0,0,0,0,1,329,0,0,0,0,1,0,1,9,267,315,0,0,1,1,283,299,1,633,0,0,1,649,1,345,1,9,0,0,0,0,1,1,1,1,1,1,187,235,1,1,251,251,411,539,0,1,0,73,0,0,731,731,201,281,0,0,1,1,187,235,1,1,217,1,0,73,1,0,537,0,1,459,1,491,587,587,0,603,1,555,0,0,0,0,1,0,1,0,761,0,0,0,0,0,0,0,1,1,1,1,1,1,761,809,1,1,553,553,393,505,1,0,443,0,0,0,377,377,0,0,0,0,1,1,1,1,1,1,153,681,1,1,89,89,0,41,1,0,1,0,0,0,0,0,1,633,73,617,363,1,475,1,715,715,0,859,523,1,0,0,0,0,587,585,443,825,0,793,0,0,1,633,537,617,1,1,27,1,843,843,0,875,59,1,0,0,0,0,123,121,1,697,425,665,0,0,0,0,0,0,1,1,1,1,1,1,425,139,1,1,0,0,0,0,587,585,779,569,0,0,0,0,0,0,0,0,1,1,1,1,1,1,0,603,1,1,0,0,0,0,123,121,171,105,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 15) 1) PascalGrowth21Case_4_1.target PascalGrowth21Case_4_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 15) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_4_1.nonnegative x hx

end PascalGrowth21Case_15_1

namespace PascalGrowth21Case_15_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,283,299,1,569,1,473,0,0,0,0,1,329,0,0,0,0,1,0,1,9,267,315,0,0,1,1,283,299,1,473,0,0,1,489,1,345,1,9,0,0,0,0,1,1,1,1,1,1,187,235,1,1,251,251,363,395,0,1,0,73,0,0,555,555,201,281,0,0,1,1,187,235,1,1,217,1,0,73,0,0,0,0,1,1,1,1,1,1,153,521,1,1,89,89,0,41,1,0,1,0,0,0,0,0,1,473,393,457,1,1,27,1,603,603,0,619,59,1,0,0,0,0,123,121,1,537,377,505,0,0,0,0,0,0,1,1,1,1,1,1,377,139,1,1,0,0,0,0,427,425,587,409,0,0,0,0,0,0,0,0,1,1,1,1,1,1,0,443,1,1,0,0,0,0,123,121,171,105,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 15) 2) PascalGrowth21Case_4_2.target PascalGrowth21Case_4_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 15) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_4_2.nonnegative x hx

end PascalGrowth21Case_15_2

namespace PascalGrowth21Case_15_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,187,203,1,361,1,313,0,0,0,0,1,233,0,0,0,0,1,0,1,9,171,219,0,0,1,1,187,203,1,313,0,0,1,329,1,249,1,9,0,0,0,0,1,1,1,1,1,1,91,139,1,1,155,155,267,283,0,1,0,25,0,0,347,347,105,185,0,0,1,1,91,139,1,1,121,1,0,25,0,0,0,0,1,1,1,1,1,1,0,299,1,1,0,0,0,0,59,57,75,41,0,0,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 15) 3) PascalGrowth21Case_4_3.target PascalGrowth21Case_4_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 15) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_4_3.nonnegative x hx

end PascalGrowth21Case_15_3

namespace PascalGrowth21Case_16_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,155,251,1,1,267,267,603,715,0,1,0,105,0,0,779,779,169,297,0,0,1,1,155,251,1,1,185,1,0,105,1,1,203,171,761,1,553,1,0,0,0,0,233,1,0,0,0,0,0,1,41,1,219,139,0,0,1,1,203,171,553,1,0,0,649,1,281,1,41,1,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,59,9,89,91,25,123,0,0,75,75,553,0,409,0,1,379,1,395,427,427,811,443,1,539,571,571,843,587,697,699,825,747,793,0,859,859,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,505,617,89,91,523,747,0,0,489,489,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,667,9,697,699,633,891,0,0,683,683,0,1,0,601,331,1,459,1,699,699,731,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,553,1,409,601,1,1,1,1,875,875,907,0,0,1,0,0,0,0,0,1,361,1,313,1,0,0,0,1,0,0,1,1,1,1,473,473,345,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,0,0,1,1,1,1,91,91,731,0,569,1,0,0,0,0,0,1,0,1,0,443,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 16) 0) PascalGrowth21Case_7_0.target PascalGrowth21Case_7_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 16) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_7_0.nonnegative x hx

end PascalGrowth21Case_16_0

namespace PascalGrowth21Case_16_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,91,187,1,1,203,203,539,651,0,1,0,57,0,0,715,715,105,233,0,0,1,1,91,187,1,1,121,1,0,57,1,1,139,107,697,1,489,1,0,0,0,0,169,1,0,0,0,0,0,1,25,1,155,75,0,0,1,1,139,107,489,1,0,0,585,1,217,1,25,1,489,0,345,0,1,315,1,331,363,363,747,379,1,475,507,507,779,523,633,635,761,683,729,0,795,795,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,441,553,41,43,459,683,0,0,425,425,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,603,9,633,635,569,827,0,0,619,619,0,1,0,537,267,1,395,1,635,635,667,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,489,1,345,537,1,1,1,1,811,811,843,0,0,1,0,0,0,0,0,1,297,1,249,1,0,0,0,1,0,0,1,1,1,1,409,409,281,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,0,0,1,1,1,1,43,43,667,0,505,1,0,0,0,0,0,1,0,1,0,379,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 16) 1) PascalGrowth21Case_7_1.target PascalGrowth21Case_7_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 16) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_7_1.nonnegative x hx

end PascalGrowth21Case_16_1

namespace PascalGrowth21Case_16_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,91,187,1,1,203,203,379,475,0,1,0,57,0,0,523,523,105,233,0,0,1,1,91,187,1,1,121,1,0,57,1,1,139,107,505,1,345,1,0,0,0,0,169,1,0,0,0,0,0,1,25,1,155,75,0,0,1,1,139,107,345,1,0,0,409,1,217,1,25,1,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,427,9,457,459,393,555,0,0,443,443,345,1,297,377,1,1,1,1,539,539,571,0,0,1,0,0,0,0,0,1,281,1,249,1,0,0,0,1,0,0,1,1,1,1,329,329,265,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,0,0,1,1,1,1,43,43,491,0,361,1,0,0,0,0,0,1,0,1,0,315,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 16) 2) PascalGrowth21Case_7_2.target PascalGrowth21Case_7_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 16) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_7_2.nonnegative x hx

end PascalGrowth21Case_16_2

namespace PascalGrowth21Case_16_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,75,171,1,1,187,187,283,315,0,1,0,41,0,0,363,363,89,217,0,0,1,1,75,171,1,1,105,1,0,41,1,1,123,91,345,1,249,1,0,0,0,0,153,1,0,0,0,0,0,1,9,1,139,59,0,0,1,1,123,91,249,1,0,0,297,1,201,1,9,1,0,1,0,0,1,1,1,1,27,27,331,0,265,1,0,0,0,0,0,1,0,1,0,235,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 16) 3) PascalGrowth21Case_7_3.target PascalGrowth21Case_7_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 16) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_7_3.nonnegative x hx

end PascalGrowth21Case_16_3

namespace PascalGrowth21Case_17_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,363,411,1,1,427,427,763,779,0,1,0,9,0,0,859,859,377,441,0,0,1,1,363,411,1,1,393,1,0,9,0,1,0,379,841,1,681,1,121,121,315,0,345,1,0,0,0,0,0,1,0,1,0,331,0,0,297,1,0,379,681,1,315,0,505,1,281,1,0,1,121,0,57,0,1,27,1,43,75,75,219,91,1,107,139,139,251,155,169,171,233,187,201,0,267,267,681,0,617,0,1,587,1,603,635,635,891,651,1,667,699,699,923,715,729,731,905,747,873,0,939,939,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,745,169,171,0,811,0,0,569,569,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,523,185,729,731,489,971,0,0,539,539,121,1,57,761,555,1,731,1,795,795,827,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,681,1,617,761,1,1,171,1,955,955,987,0,0,1,0,0,0,0,0,1,473,1,457,1,0,0,0,1,0,0,1,1,1,1,1,1,1,0,137,1,0,0,0,0,0,1,0,1,0,91,0,0,0,1,0,0,1,1,1,1,1,1,555,0,697,1,0,0,0,0,0,1,0,1,0,651,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 17) 0) PascalGrowth21Case_1_0.target PascalGrowth21Case_1_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 17) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_1_0.nonnegative x hx

end PascalGrowth21Case_17_0

namespace PascalGrowth21Case_17_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,203,251,1,1,267,267,603,619,0,1,0,9,0,0,699,699,217,281,0,0,1,1,203,251,1,1,233,1,0,9,0,1,0,219,681,1,521,1,57,57,155,0,185,1,0,0,0,0,0,1,0,1,0,171,0,0,137,1,0,219,521,1,155,0,345,1,121,1,0,1,521,0,457,0,1,427,1,443,475,475,731,491,1,507,539,539,763,555,569,571,745,587,713,0,779,779,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,585,89,91,0,651,0,0,409,409,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,363,105,569,571,329,811,0,0,379,379,57,1,25,601,395,1,571,1,635,635,667,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,521,1,457,601,1,1,91,1,795,795,827,0,0,1,0,0,0,0,0,1,313,1,297,1,0,0,0,1,0,0,1,1,1,1,1,1,1,0,73,1,0,0,0,0,0,1,0,1,0,43,0,0,0,1,0,0,1,1,1,1,1,1,395,0,537,1,0,0,0,0,0,1,0,1,0,491,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 17) 1) PascalGrowth21Case_1_1.target PascalGrowth21Case_1_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 17) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_1_1.nonnegative x hx

end PascalGrowth21Case_17_1

namespace PascalGrowth21Case_17_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,187,235,1,1,251,251,475,491,0,1,0,9,0,0,523,523,201,265,0,0,1,1,187,235,1,1,217,1,0,9,0,1,0,203,505,1,425,1,41,41,139,0,169,1,0,0,0,0,0,1,0,1,0,155,0,0,121,1,0,203,425,1,139,0,329,1,105,1,0,1,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,347,89,457,459,313,555,0,0,363,363,425,1,393,473,1,1,75,1,539,539,571,0,0,1,0,0,0,0,0,1,297,1,281,1,0,0,0,1,0,0,1,1,1,1,1,1,1,0,57,1,0,0,0,0,0,1,0,1,0,27,0,0,0,1,0,0,1,1,1,1,1,1,379,0,441,1,0,0,0,0,0,1,0,1,0,411,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 17) 2) PascalGrowth21Case_1_2.target PascalGrowth21Case_1_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 17) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_1_2.nonnegative x hx

end PascalGrowth21Case_17_2

namespace PascalGrowth21Case_17_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,0,0,0,1,1,1,1,1,1,123,171,1,1,187,187,299,315,0,1,0,9,0,0,347,347,137,201,0,0,1,1,123,171,1,1,153,1,0,9,0,1,0,139,329,1,265,1,25,25,75,0,105,1,0,0,0,0,0,1,0,1,0,91,0,0,57,1,0,139,265,1,75,0,217,1,41,1,0,1,0,1,0,0,1,1,1,1,1,1,235,0,281,1,0,0,0,0,0,1,0,1,0,251,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 17) 3) PascalGrowth21Case_1_3.target PascalGrowth21Case_1_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 17) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_1_3.nonnegative x hx

end PascalGrowth21Case_17_3

namespace PascalGrowth21Case_18_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,267,235,921,1,649,1,0,0,0,0,329,1,0,0,0,0,0,1,57,1,299,219,0,0,1,1,267,235,649,1,0,0,745,1,361,1,57,1,1,0,379,0,1,937,1,761,73,73,0,283,1,345,0,0,0,0,1,0,1,0,315,0,0,0,1,265,379,0,1,761,0,283,1,665,1,249,1,0,75,1,123,59,105,1,89,1,25,25,9,0,0,1,0,0,0,0,0,1,139,1,187,1,0,0,1,1,1,59,1177,411,889,523,0,0,0,0,841,683,0,0,0,0,777,779,1129,731,1065,811,0,0,763,651,1083,1035,1065,1,1049,1,1001,1001,985,953,681,1,633,633,617,457,0,1,827,491,1147,971,441,441,1,651,667,1035,1257,1,1225,1,473,473,0,393,1113,1,0,0,0,0,777,779,857,1019,105,1195,0,0,75,1,123,553,507,1,539,1,587,587,603,0,0,1,0,0,0,0,0,1,827,1,875,1,0,0,1,1,1,553,905,1,201,1,0,0,0,0,153,1,0,0,0,0,89,91,857,569,793,425,0,0,763,1,1083,747,793,1,777,1,713,713,697,0,0,1,0,0,0,0,0,1,1099,1,1211,1,0,0,1,1,667,747,1241,1,1161,1,0,0,0,0,841,1,0,0,0,0,89,91,169,43,507,811,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 18) 0) PascalGrowth21Case_14_0.target PascalGrowth21Case_14_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 18) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_14_0.nonnegative x hx

end PascalGrowth21Case_18_0

namespace PascalGrowth21Case_18_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,203,171,857,1,585,1,0,0,0,0,265,1,0,0,0,0,0,1,25,1,235,155,0,0,1,1,203,171,585,1,0,0,681,1,297,1,25,1,1,0,315,0,1,873,1,697,41,41,0,219,1,281,0,0,0,0,1,0,1,0,251,0,0,0,1,201,315,0,1,697,0,219,1,601,1,185,1,0,1,1,1,27,1113,347,825,459,0,0,0,0,777,619,0,0,0,0,713,715,1065,667,1001,747,0,0,699,587,1019,971,1001,1,985,1,937,937,921,889,617,1,569,569,553,393,0,1,763,427,1083,907,377,377,1,587,603,971,1193,1,1161,1,409,409,0,329,1049,1,0,0,0,0,713,715,793,955,73,1131,0,0,43,1,91,489,443,1,475,1,523,523,539,0,0,1,0,0,0,0,0,1,763,1,811,1,0,0,1,1,1,489,841,1,137,1,0,0,0,0,105,1,0,0,0,0,57,59,793,505,729,361,0,0,699,1,1019,683,729,1,713,1,649,649,633,0,0,1,0,0,0,0,0,1,1035,1,1147,1,0,0,1,1,603,683,1177,1,1097,1,0,0,0,0,777,1,0,0,0,0,57,59,121,11,443,747,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 18) 1) PascalGrowth21Case_14_1.target PascalGrowth21Case_14_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 18) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_14_1.nonnegative x hx

end PascalGrowth21Case_18_1

namespace PascalGrowth21Case_18_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,187,155,601,1,409,1,0,0,0,0,249,1,0,0,0,0,0,1,25,1,219,139,0,0,1,1,187,155,409,1,0,0,473,1,281,1,25,1,1,0,299,0,1,617,1,489,41,41,0,203,1,265,0,0,0,0,1,0,1,0,235,0,0,0,1,185,299,0,1,489,0,203,1,425,1,169,1,0,1,411,427,651,793,1,761,1,345,345,0,313,697,1,0,0,0,0,505,507,569,635,73,731,0,0,1,1,1,377,585,1,121,1,0,0,0,0,89,1,0,0,0,0,57,59,569,393,521,329,0,0,491,1,667,475,521,1,505,1,457,457,441,0,0,1,0,0,0,0,0,1,683,1,747,1,0,0,1,1,427,475,777,1,713,1,0,0,0,0,553,1,0,0,0,0,57,59,105,11,363,539,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 18) 2) PascalGrowth21Case_14_2.target PascalGrowth21Case_14_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 18) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_14_2.nonnegative x hx

end PascalGrowth21Case_18_2

namespace PascalGrowth21Case_18_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,139,107,377,1,281,1,0,0,0,0,201,1,0,0,0,0,0,1,25,1,171,91,0,0,1,1,139,107,281,1,0,0,313,1,233,1,25,1,1,0,251,0,1,393,1,329,41,41,0,155,1,217,0,0,0,0,1,0,1,0,187,0,0,0,1,137,251,0,1,329,0,155,1,297,1,121,1,0,1,1,299,315,425,1,409,1,0,0,0,0,361,1,0,0,0,0,57,59,73,11,267,347,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 18) 3) PascalGrowth21Case_14_3.target PascalGrowth21Case_14_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 18) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_14_3.nonnegative x hx

end PascalGrowth21Case_18_3

namespace PascalGrowth21Case_19_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,251,235,905,1,665,1,0,0,0,0,329,1,0,0,0,0,0,1,105,1,267,219,0,0,1,1,251,235,665,1,0,0,761,1,361,1,105,1,0,0,0,0,1,1,1,1,1,1,299,203,1,1,315,315,715,635,1,0,57,0,0,0,891,891,345,249,0,0,1,1,299,203,1,1,1,281,57,0,0,1,0,107,137,1,121,1,89,89,41,0,25,1,0,0,0,0,0,1,0,1,0,11,0,0,1,1,633,107,1113,379,857,475,0,0,0,0,841,619,0,0,0,0,745,747,1065,731,969,827,0,0,0,667,0,1019,1049,1,1033,1,1001,1001,969,921,681,1,617,617,601,457,0,1,0,523,0,955,425,425,1,667,0,1019,1177,1,1145,1,537,537,0,393,1081,1,0,0,0,0,745,747,809,987,41,1131,0,0,0,1,0,505,443,1,491,1,555,555,587,0,651,1,0,0,0,0,0,1,0,1,0,937,0,0,1,1,633,505,873,1,185,1,0,0,0,0,169,1,0,0,0,0,89,91,809,569,697,409,0,0,0,1,0,763,793,1,777,1,745,745,697,0,25,1,0,0,0,0,0,1,0,1,0,11,0,0,1,1,0,763,1161,1,1097,1,0,0,0,0,841,1,0,0,0,0,89,91,153,75,587,827,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 19) 0) PascalGrowth21Case_8_0.target PascalGrowth21Case_8_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 19) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_8_0.nonnegative x hx

end PascalGrowth21Case_19_0

namespace PascalGrowth21Case_19_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,219,203,873,1,633,1,0,0,0,0,297,1,0,0,0,0,0,1,105,1,235,187,0,0,1,1,219,203,633,1,0,0,729,1,329,1,105,1,0,0,0,0,1,1,1,1,1,1,267,171,1,1,283,283,683,603,1,0,57,0,0,0,859,859,313,217,0,0,1,1,267,171,1,1,1,249,57,0,1,1,601,107,1081,347,825,443,0,0,0,0,809,587,0,0,0,0,713,715,1033,699,937,795,0,0,0,635,0,987,1017,1,1001,1,969,969,937,889,649,1,585,585,569,425,0,1,0,491,0,923,393,393,1,635,0,987,1145,1,1113,1,505,505,0,361,1049,1,0,0,0,0,713,715,777,955,41,1099,0,0,0,1,0,473,411,1,459,1,523,523,555,0,619,1,0,0,0,0,0,1,0,1,0,905,0,0,1,1,601,473,841,1,153,1,0,0,0,0,137,1,0,0,0,0,89,91,777,537,665,377,0,0,0,1,0,731,761,1,745,1,713,713,665,0,25,1,0,0,0,0,0,1,0,1,0,11,0,0,1,1,0,731,1129,1,1065,1,0,0,0,0,809,1,0,0,0,0,89,91,121,75,555,795,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 19) 1) PascalGrowth21Case_8_1.target PascalGrowth21Case_8_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 19) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_8_1.nonnegative x hx

end PascalGrowth21Case_19_1

namespace PascalGrowth21Case_19_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,219,203,649,1,457,1,0,0,0,0,297,1,0,0,0,0,0,1,105,1,235,187,0,0,1,1,219,203,457,1,0,0,521,1,329,1,105,1,0,0,0,0,1,1,1,1,1,1,267,171,1,1,283,283,491,443,1,0,57,0,0,0,635,635,313,217,0,0,1,1,267,171,1,1,1,249,57,0,1,459,0,683,777,1,745,1,393,393,0,345,697,1,0,0,0,0,505,507,569,667,41,731,0,0,1,1,441,377,617,1,153,1,0,0,0,0,137,1,0,0,0,0,89,91,569,409,473,361,0,0,0,1,0,523,553,1,537,1,505,505,473,0,25,1,0,0,0,0,0,1,0,1,0,11,0,0,1,1,0,523,761,1,713,1,0,0,0,0,601,1,0,0,0,0,89,91,121,75,427,587,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 19) 2) PascalGrowth21Case_8_2.target PascalGrowth21Case_8_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 19) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_8_2.nonnegative x hx

end PascalGrowth21Case_19_2

namespace PascalGrowth21Case_19_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,139,123,393,1,297,1,0,0,0,0,217,1,0,0,0,0,0,1,57,1,155,107,0,0,1,1,139,123,297,1,0,0,329,1,249,1,57,1,0,0,0,0,1,1,1,1,1,1,187,91,1,1,203,203,315,283,1,0,9,0,0,0,379,379,233,137,0,0,1,1,187,91,1,1,1,169,9,0,1,1,0,331,425,1,409,1,0,0,0,0,361,1,0,0,0,0,41,43,73,27,267,347,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 19) 3) PascalGrowth21Case_8_3.target PascalGrowth21Case_8_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 19) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_8_3.nonnegative x hx

end PascalGrowth21Case_19_3

namespace PascalGrowth21Case_20_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,379,921,1,745,1,57,57,315,0,345,1,0,0,0,0,0,1,0,1,0,331,0,0,281,1,0,379,745,1,315,0,665,1,249,1,0,1,1,1,267,283,1,937,1,681,0,0,0,0,1,361,0,0,0,0,1,0,1,73,235,299,0,0,1,1,267,283,1,681,0,0,1,761,1,393,1,73,1,59,75,155,217,1,201,1,41,41,0,25,169,1,0,0,0,0,105,107,121,139,9,187,0,0,1,59,585,155,1177,507,905,539,603,603,0,619,857,699,0,0,0,0,793,795,1081,827,985,891,0,0,683,747,1035,1115,1177,1,1161,1,1017,1017,953,1001,857,1,649,649,473,633,105,107,523,827,971,1147,457,457,1,747,763,1115,1257,1,1241,1,729,729,0,713,1129,1,0,0,0,0,793,795,809,1099,9,1227,0,0,1,1,75,1,427,1,555,1,0,0,0,0,0,1,0,0,0,0,0,1,779,1,843,1,0,0,1,1,585,1,873,1,105,1,0,0,0,0,0,1,0,0,0,0,0,1,569,1,441,1,0,0,683,1,1035,667,873,1,793,1,489,489,409,0,0,1,0,0,0,0,0,1,1051,1,1195,1,0,0,1,1,763,667,1209,1,1065,1,0,0,0,0,697,1,0,0,0,0,0,1,91,1,843,507,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 20) 0) PascalGrowth21Case_12_0.target PascalGrowth21Case_12_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 20) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_12_0.nonnegative x hx

end PascalGrowth21Case_20_0

namespace PascalGrowth21Case_20_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,251,793,1,617,1,25,25,187,0,217,1,0,0,0,0,0,1,0,1,0,203,0,0,153,1,0,251,617,1,187,0,537,1,121,1,0,1,1,1,139,155,1,809,1,553,0,0,0,0,1,233,0,0,0,0,1,0,1,41,107,171,0,0,1,1,139,155,1,553,0,0,1,633,1,265,1,41,1,27,457,91,1049,379,777,411,475,475,0,491,729,571,0,0,0,0,665,667,953,699,857,763,0,0,555,619,907,987,1049,1,1033,1,889,889,825,873,729,1,521,521,345,505,73,75,395,699,843,1019,329,329,1,619,635,987,1129,1,1113,1,601,601,0,585,1001,1,0,0,0,0,665,667,681,971,9,1099,0,0,1,1,43,1,299,1,427,1,0,0,0,0,0,1,0,0,0,0,0,1,651,1,715,1,0,0,1,1,457,1,745,1,73,1,0,0,0,0,0,1,0,0,0,0,0,1,441,1,313,1,0,0,555,1,907,539,745,1,665,1,361,361,281,0,0,1,0,0,0,0,0,1,923,1,1067,1,0,0,1,1,635,539,1081,1,937,1,0,0,0,0,569,1,0,0,0,0,0,1,59,1,715,379,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 20) 1) PascalGrowth21Case_12_1.target PascalGrowth21Case_12_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 20) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_12_1.nonnegative x hx

end PascalGrowth21Case_20_1

namespace PascalGrowth21Case_20_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,235,537,1,441,1,25,25,171,0,201,1,0,0,0,0,0,1,0,1,0,187,0,0,137,1,0,235,441,1,171,0,361,1,105,1,0,1,1,1,123,139,1,553,1,377,0,0,0,0,1,217,0,0,0,0,1,0,1,41,91,155,0,0,1,1,123,139,1,377,0,0,1,457,1,249,1,41,1,443,459,635,729,1,713,1,425,425,0,409,649,1,0,0,0,0,473,475,489,619,9,699,0,0,1,1,345,1,521,1,73,1,0,0,0,0,0,1,0,0,0,0,0,1,329,1,281,1,0,0,379,1,571,363,521,1,473,1,297,297,265,0,0,1,0,0,0,0,0,1,587,1,667,1,0,0,1,1,459,363,681,1,601,1,0,0,0,0,393,1,0,0,0,0,0,1,59,1,507,315,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 20) 2) PascalGrowth21Case_12_2.target PascalGrowth21Case_12_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 20) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_12_2.nonnegative x hx

end PascalGrowth21Case_20_2

namespace PascalGrowth21Case_20_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,203,345,1,297,1,9,9,139,0,169,1,0,0,0,0,0,1,0,1,0,155,0,0,105,1,0,203,297,1,139,0,249,1,73,1,0,1,1,1,91,107,1,361,1,265,0,0,0,0,1,185,0,0,0,0,1,0,1,25,59,123,0,0,1,1,91,107,1,265,0,0,1,313,1,217,1,25,1,1,315,251,393,1,377,1,0,0,0,0,281,1,0,0,0,0,0,1,43,1,331,235,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 20) 3) PascalGrowth21Case_12_3.target PascalGrowth21Case_12_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 20) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_12_3.nonnegative x hx

end PascalGrowth21Case_20_3

namespace PascalGrowth21Case_21_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,379,363,921,1,761,1,0,0,0,0,409,1,0,0,0,0,0,1,9,1,395,347,0,0,1,1,379,363,761,1,0,0,777,1,425,1,9,1,0,0,0,0,1,1,1,1,1,1,267,315,1,1,331,331,507,635,0,1,0,105,0,0,907,907,281,377,0,0,1,1,267,315,1,1,297,1,0,105,1,1,105,11,249,27,201,59,0,0,0,0,185,91,0,0,0,0,153,155,233,139,217,171,0,0,1,1,633,11,969,555,729,587,0,0,0,0,713,619,0,0,0,0,681,683,953,667,937,699,0,0,0,763,0,1083,1129,1,1113,1,1033,1033,937,985,857,1,617,617,473,569,153,155,0,827,0,1099,441,441,0,763,0,1083,1193,1,1177,1,841,841,217,793,1049,1,89,89,0,41,681,683,521,1019,0,1163,0,0,1,1,105,745,459,1,603,1,0,0,0,0,651,1,0,0,0,0,0,1,0,1,0,1001,0,0,1,1,633,745,537,1,75,1,0,0,0,0,123,1,0,0,0,0,0,1,521,1,489,809,0,0,0,1,0,779,889,1,873,1,681,681,489,0,185,1,0,0,0,0,0,1,0,1,0,171,0,0,0,1,0,779,1145,1,1065,1,153,153,0,0,713,1,0,0,0,0,0,1,0,1,0,699,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 21) 0) PascalGrowth21Case_2_0.target PascalGrowth21Case_2_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 21) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_2_0.nonnegative x hx

end PascalGrowth21Case_21_0

namespace PascalGrowth21Case_21_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,283,267,825,1,665,1,0,0,0,0,313,1,0,0,0,0,0,1,9,1,299,251,0,0,1,1,283,267,665,1,0,0,681,1,329,1,9,1,0,0,0,0,1,1,1,1,1,1,171,219,1,1,235,235,411,539,0,1,0,73,0,0,811,811,185,281,0,0,1,1,171,219,1,1,201,1,0,73,1,1,537,11,873,459,633,491,0,0,0,0,617,523,0,0,0,0,585,587,857,571,841,603,0,0,0,667,0,987,1033,1,1017,1,937,937,841,889,761,1,521,521,377,473,105,107,0,731,0,1003,345,345,0,667,0,987,1097,1,1081,1,745,745,153,697,953,1,57,57,0,25,585,587,425,923,0,1067,0,0,1,1,73,649,363,1,507,1,0,0,0,0,555,1,0,0,0,0,0,1,0,1,0,905,0,0,1,1,537,649,441,1,43,1,0,0,0,0,91,1,0,0,0,0,0,1,425,1,393,713,0,0,0,1,0,683,793,1,777,1,585,585,393,0,137,1,0,0,0,0,0,1,0,1,0,123,0,0,0,1,0,683,1049,1,969,1,105,105,0,0,617,1,0,0,0,0,0,1,0,1,0,603,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 21) 1) PascalGrowth21Case_2_1.target PascalGrowth21Case_2_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 21) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_2_1.nonnegative x hx

end PascalGrowth21Case_21_1

namespace PascalGrowth21Case_21_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,283,267,617,1,489,1,0,0,0,0,313,1,0,0,0,0,0,1,9,1,299,251,0,0,1,1,283,267,489,1,0,0,505,1,329,1,9,1,0,0,0,0,1,1,1,1,1,1,171,219,1,1,235,235,363,411,0,1,0,73,0,0,603,603,185,281,0,0,1,1,171,219,1,1,201,1,0,73,0,491,0,683,745,1,729,1,553,553,153,521,649,1,57,57,0,25,425,427,377,635,0,715,0,0,1,1,409,473,393,1,43,1,0,0,0,0,91,1,0,0,0,0,0,1,377,1,345,537,0,0,0,1,0,507,585,1,569,1,425,425,345,0,137,1,0,0,0,0,0,1,0,1,0,123,0,0,0,1,0,507,697,1,665,1,105,105,0,0,457,1,0,0,0,0,0,1,0,1,0,443,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 21) 2) PascalGrowth21Case_2_2.target PascalGrowth21Case_2_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 21) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_2_2.nonnegative x hx

end PascalGrowth21Case_21_2

namespace PascalGrowth21Case_21_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [1,1,171,155,345,1,297,1,0,0,0,0,201,1,0,0,0,0,0,1,9,1,187,139,0,0,1,1,171,155,297,1,0,0,313,1,217,1,9,1,0,0,0,0,1,1,1,1,1,1,59,107,1,1,123,123,235,251,0,1,0,25,0,0,331,331,73,169,0,0,1,1,59,107,1,1,89,1,0,25,0,1,0,315,377,1,361,1,41,41,0,0,281,1,0,0,0,0,0,1,0,1,0,267,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 21) 3) PascalGrowth21Case_2_3.target PascalGrowth21Case_2_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 21) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_2_3.nonnegative x hx

end PascalGrowth21Case_21_3

namespace PascalGrowth21Case_22_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,443,1017,1,873,1,137,137,331,0,409,1,0,0,0,0,0,1,0,1,0,395,0,0,313,1,0,443,873,1,331,0,745,1,297,1,0,1,1,1,347,315,1001,1,697,1,0,0,0,0,377,1,0,0,0,0,0,1,73,1,363,283,0,0,1,1,347,315,697,1,0,0,809,1,425,1,73,1,0,139,0,219,265,1,249,1,169,169,41,153,201,1,25,25,91,9,121,123,57,187,0,235,107,107,697,139,553,219,1257,523,985,539,571,571,1051,587,953,683,715,715,1099,731,857,859,1081,939,1033,971,1115,1115,0,875,0,1211,1257,1,1241,1,1161,1161,1065,1145,953,1,777,777,649,761,121,123,667,939,0,1227,633,633,0,875,0,1211,1321,1,1305,1,905,905,41,889,1193,1,25,25,827,9,857,859,793,1179,0,1291,843,843,0,1,0,1,491,1,619,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,697,1,553,1,921,1,121,1,0,0,0,0,0,1,0,0,0,0,0,1,505,1,457,1,0,0,0,1,0,747,921,1,857,1,601,601,473,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,0,747,1273,1,1129,1,0,0,0,0,681,1,0,0,0,0,0,1,0,1,0,523,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 22) 0) PascalGrowth21Case_6_0.target PascalGrowth21Case_6_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 22) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_6_0.nonnegative x hx

end PascalGrowth21Case_22_0

namespace PascalGrowth21Case_22_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,283,857,1,713,1,89,89,171,0,249,1,0,0,0,0,0,1,0,1,0,235,0,0,153,1,0,283,713,1,171,0,585,1,137,1,0,1,1,1,187,155,841,1,537,1,0,0,0,0,217,1,0,0,0,0,0,1,57,1,203,123,0,0,1,1,187,155,537,1,0,0,649,1,265,1,57,1,537,91,393,107,1097,363,825,379,411,411,891,427,793,523,555,555,939,571,697,699,921,779,873,811,955,955,0,715,0,1051,1097,1,1081,1,1001,1001,905,985,793,1,617,617,489,601,73,75,507,779,0,1067,473,473,0,715,0,1051,1161,1,1145,1,745,745,41,729,1033,1,25,25,667,9,697,699,633,1019,0,1131,683,683,0,1,0,1,331,1,459,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,537,1,393,1,761,1,73,1,0,0,0,0,0,1,0,0,0,0,0,1,345,1,297,1,0,0,0,1,0,587,761,1,697,1,441,441,313,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,0,587,1113,1,969,1,0,0,0,0,521,1,0,0,0,0,0,1,0,1,0,363,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 22) 1) PascalGrowth21Case_6_1.target PascalGrowth21Case_6_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 22) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_6_1.nonnegative x hx

end PascalGrowth21Case_22_1

namespace PascalGrowth21Case_22_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,267,585,1,505,1,89,89,155,0,233,1,0,0,0,0,0,1,0,1,0,219,0,0,137,1,0,267,505,1,155,0,409,1,121,1,0,1,1,1,171,139,569,1,393,1,0,0,0,0,201,1,0,0,0,0,0,1,57,1,187,107,0,0,1,1,171,139,393,1,0,0,441,1,249,1,57,1,0,507,0,651,713,1,697,1,537,537,41,521,633,1,25,25,459,9,489,491,425,619,0,683,475,475,393,1,345,1,553,1,73,1,0,0,0,0,0,1,0,0,0,0,0,1,313,1,281,1,0,0,0,1,0,411,553,1,489,1,361,361,297,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,0,411,665,1,601,1,0,0,0,0,377,1,0,0,0,0,0,1,0,1,0,331,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 22) 2) PascalGrowth21Case_6_2.target PascalGrowth21Case_6_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 22) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_6_2.nonnegative x hx

end PascalGrowth21Case_22_2

namespace PascalGrowth21Case_22_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,203,329,1,297,1,25,25,91,0,169,1,0,0,0,0,0,1,0,1,0,155,0,0,73,1,0,203,297,1,91,0,265,1,57,1,0,1,1,1,107,75,313,1,249,1,0,0,0,0,137,1,0,0,0,0,0,1,9,1,123,43,0,0,1,1,107,75,249,1,0,0,281,1,185,1,9,1,0,1,0,267,361,1,345,1,0,0,0,0,233,1,0,0,0,0,0,1,0,1,0,219,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 22) 3) PascalGrowth21Case_6_3.target PascalGrowth21Case_6_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 22) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_6_3.nonnegative x hx

end PascalGrowth21Case_22_3

namespace PascalGrowth21Case_23_0
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,523,1049,1,921,1,9,9,475,0,505,1,0,0,0,0,0,1,0,1,0,491,0,0,457,1,0,523,921,1,475,0,905,1,441,1,0,1,0,1,0,459,1033,1,777,1,137,137,395,0,425,1,0,0,0,0,0,1,0,1,0,411,0,0,377,1,0,459,777,1,395,0,585,1,361,1,0,1,137,11,73,27,345,43,249,59,91,91,283,107,217,123,155,155,315,171,185,187,297,203,265,235,331,331,777,11,713,27,1145,683,889,699,731,731,1083,747,857,763,795,795,1115,811,825,827,1097,843,1065,875,1131,1131,0,923,0,1243,1289,1,1273,1,1225,1225,1145,1209,969,1,857,857,665,841,185,187,0,955,0,1259,649,649,0,923,0,1243,1353,1,1337,1,1001,1001,345,985,1193,1,217,217,603,201,825,827,569,1179,0,1323,619,619,137,1,73,1,0,1,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,777,1,713,1,633,1,0,1,0,0,0,0,0,1,0,0,0,0,0,1,553,1,537,1,0,0,0,1,0,907,1017,1,937,1,825,825,633,0,121,1,0,0,0,0,0,1,0,1,0,43,0,0,0,1,0,907,1305,1,1161,1,185,185,0,0,761,1,0,0,0,0,0,1,0,1,0,683,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 23) 0) PascalGrowth21Case_0_0.target PascalGrowth21Case_0_0.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 23) 0) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_0_0.nonnegative x hx

end PascalGrowth21Case_23_0

namespace PascalGrowth21Case_23_1
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,331,857,1,729,1,9,9,283,0,313,1,0,0,0,0,0,1,0,1,0,299,0,0,265,1,0,331,729,1,283,0,713,1,249,1,0,1,0,1,0,267,841,1,585,1,89,89,203,0,233,1,0,0,0,0,0,1,0,1,0,219,0,0,185,1,0,267,585,1,203,0,393,1,169,1,0,1,585,11,521,27,953,491,697,507,539,539,891,555,665,571,603,603,923,619,633,635,905,651,873,683,939,939,0,731,0,1051,1097,1,1081,1,1033,1033,953,1017,777,1,665,665,473,649,105,107,0,763,0,1067,457,457,0,731,0,1051,1161,1,1145,1,809,809,153,793,1001,1,137,137,411,121,633,635,377,987,0,1131,427,427,89,1,57,1,0,1,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,585,1,521,1,441,1,0,1,0,0,0,0,0,1,0,0,0,0,0,1,361,1,345,1,0,0,0,1,0,715,825,1,745,1,633,633,441,0,73,1,0,0,0,0,0,1,0,1,0,43,0,0,0,1,0,715,1113,1,969,1,105,105,0,0,569,1,0,0,0,0,0,1,0,1,0,491,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 23) 1) PascalGrowth21Case_0_1.target PascalGrowth21Case_0_1.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 23) 1) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_0_1.nonnegative x hx

end PascalGrowth21Case_23_1

namespace PascalGrowth21Case_23_2
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,299,617,1,521,1,9,9,251,0,281,1,0,0,0,0,0,1,0,1,0,267,0,0,233,1,0,299,521,1,251,0,505,1,217,1,0,1,0,1,0,235,601,1,473,1,57,57,171,0,201,1,0,0,0,0,0,1,0,1,0,187,0,0,153,1,0,235,473,1,171,0,361,1,137,1,0,1,0,523,0,683,745,1,729,1,569,569,121,553,665,1,105,105,379,89,489,491,345,651,0,715,395,395,473,1,441,1,409,1,0,1,0,0,0,0,0,1,0,0,0,0,0,1,329,1,313,1,0,0,0,1,0,507,585,1,537,1,489,489,409,0,41,1,0,0,0,0,0,1,0,1,0,27,0,0,0,1,0,507,697,1,633,1,73,73,0,0,457,1,0,0,0,0,0,1,0,1,0,427,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 23) 2) PascalGrowth21Case_0_2.target PascalGrowth21Case_0_2.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 23) 2) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_0_2.nonnegative x hx

end PascalGrowth21Case_23_2

namespace PascalGrowth21Case_23_3
open PascalCone PascalForms PascalGrowth21Observable PascalGrowth21Certificate
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def wires : List Source := [0,1,0,219,345,1,313,1,9,9,171,0,201,1,0,0,0,0,0,1,0,1,0,187,0,0,153,1,0,219,313,1,171,0,297,1,137,1,0,1,0,1,0,155,329,1,281,1,25,25,91,0,121,1,0,0,0,0,0,1,0,1,0,107,0,0,73,1,0,155,281,1,91,0,233,1,57,1,0,1,0,1,0,299,377,1,361,1,41,41,0,0,265,1,0,0,0,0,0,1,0,1,0,251,0,0].map route
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem correct : compresses (raw (PascalData.ranks 23) 3) PascalGrowth21Case_0_3.target PascalGrowth21Case_0_3.basis wires = true := by decide +kernel
theorem control (x : RVec) (hx : ∀ j, 0 ≤ x j) : 0 ≤ eval (raw (PascalData.ranks 23) 3) x := by
  rw [compresses_sound _ _ _ _ correct x hx]
  exact PascalGrowth21Case_0_3.nonnegative x hx

end PascalGrowth21Case_23_3

namespace RandomizedPascal21
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_479618

set_option maxHeartbeats 3000000 in
theorem controls : PascalGrowth21Bias.Controls := by
  intro i k
  fin_cases i
  · fin_cases k
    · exact PascalGrowth21Case_0_0.control
    · exact PascalGrowth21Case_0_1.control
    · exact PascalGrowth21Case_0_2.control
    · exact PascalGrowth21Case_0_3.control
  · fin_cases k
    · exact PascalGrowth21Case_1_0.control
    · exact PascalGrowth21Case_1_1.control
    · exact PascalGrowth21Case_1_2.control
    · exact PascalGrowth21Case_1_3.control
  · fin_cases k
    · exact PascalGrowth21Case_2_0.control
    · exact PascalGrowth21Case_2_1.control
    · exact PascalGrowth21Case_2_2.control
    · exact PascalGrowth21Case_2_3.control
  · fin_cases k
    · exact PascalGrowth21Case_3_0.control
    · exact PascalGrowth21Case_3_1.control
    · exact PascalGrowth21Case_3_2.control
    · exact PascalGrowth21Case_3_3.control
  · fin_cases k
    · exact PascalGrowth21Case_4_0.control
    · exact PascalGrowth21Case_4_1.control
    · exact PascalGrowth21Case_4_2.control
    · exact PascalGrowth21Case_4_3.control
  · fin_cases k
    · exact PascalGrowth21Case_5_0.control
    · exact PascalGrowth21Case_5_1.control
    · exact PascalGrowth21Case_5_2.control
    · exact PascalGrowth21Case_5_3.control
  · fin_cases k
    · exact PascalGrowth21Case_6_0.control
    · exact PascalGrowth21Case_6_1.control
    · exact PascalGrowth21Case_6_2.control
    · exact PascalGrowth21Case_6_3.control
  · fin_cases k
    · exact PascalGrowth21Case_7_0.control
    · exact PascalGrowth21Case_7_1.control
    · exact PascalGrowth21Case_7_2.control
    · exact PascalGrowth21Case_7_3.control
  · fin_cases k
    · exact PascalGrowth21Case_8_0.control
    · exact PascalGrowth21Case_8_1.control
    · exact PascalGrowth21Case_8_2.control
    · exact PascalGrowth21Case_8_3.control
  · fin_cases k
    · exact PascalGrowth21Case_9_0.control
    · exact PascalGrowth21Case_9_1.control
    · exact PascalGrowth21Case_9_2.control
    · exact PascalGrowth21Case_9_3.control
  · fin_cases k
    · exact PascalGrowth21Case_10_0.control
    · exact PascalGrowth21Case_10_1.control
    · exact PascalGrowth21Case_10_2.control
    · exact PascalGrowth21Case_10_3.control
  · fin_cases k
    · exact PascalGrowth21Case_11_0.control
    · exact PascalGrowth21Case_11_1.control
    · exact PascalGrowth21Case_11_2.control
    · exact PascalGrowth21Case_11_3.control
  · fin_cases k
    · exact PascalGrowth21Case_12_0.control
    · exact PascalGrowth21Case_12_1.control
    · exact PascalGrowth21Case_12_2.control
    · exact PascalGrowth21Case_12_3.control
  · fin_cases k
    · exact PascalGrowth21Case_13_0.control
    · exact PascalGrowth21Case_13_1.control
    · exact PascalGrowth21Case_13_2.control
    · exact PascalGrowth21Case_13_3.control
  · fin_cases k
    · exact PascalGrowth21Case_14_0.control
    · exact PascalGrowth21Case_14_1.control
    · exact PascalGrowth21Case_14_2.control
    · exact PascalGrowth21Case_14_3.control
  · fin_cases k
    · exact PascalGrowth21Case_15_0.control
    · exact PascalGrowth21Case_15_1.control
    · exact PascalGrowth21Case_15_2.control
    · exact PascalGrowth21Case_15_3.control
  · fin_cases k
    · exact PascalGrowth21Case_16_0.control
    · exact PascalGrowth21Case_16_1.control
    · exact PascalGrowth21Case_16_2.control
    · exact PascalGrowth21Case_16_3.control
  · fin_cases k
    · exact PascalGrowth21Case_17_0.control
    · exact PascalGrowth21Case_17_1.control
    · exact PascalGrowth21Case_17_2.control
    · exact PascalGrowth21Case_17_3.control
  · fin_cases k
    · exact PascalGrowth21Case_18_0.control
    · exact PascalGrowth21Case_18_1.control
    · exact PascalGrowth21Case_18_2.control
    · exact PascalGrowth21Case_18_3.control
  · fin_cases k
    · exact PascalGrowth21Case_19_0.control
    · exact PascalGrowth21Case_19_1.control
    · exact PascalGrowth21Case_19_2.control
    · exact PascalGrowth21Case_19_3.control
  · fin_cases k
    · exact PascalGrowth21Case_20_0.control
    · exact PascalGrowth21Case_20_1.control
    · exact PascalGrowth21Case_20_2.control
    · exact PascalGrowth21Case_20_3.control
  · fin_cases k
    · exact PascalGrowth21Case_21_0.control
    · exact PascalGrowth21Case_21_1.control
    · exact PascalGrowth21Case_21_2.control
    · exact PascalGrowth21Case_21_3.control
  · fin_cases k
    · exact PascalGrowth21Case_22_0.control
    · exact PascalGrowth21Case_22_1.control
    · exact PascalGrowth21Case_22_2.control
    · exact PascalGrowth21Case_22_3.control
  · fin_cases k
    · exact PascalGrowth21Case_23_0.control
    · exact PascalGrowth21Case_23_1.control
    · exact PascalGrowth21Case_23_2.control
    · exact PascalGrowth21Case_23_3.control

end RandomizedPascal21

theorem OMA.solution : OMA.R_mo_479618_R2.H3 := by
  intro Ω _ μ _ p C hp hp' hm hi h n
  have bound := PascalGrowth21Growth.mass_growth μ p C RandomizedPascal21.controls hp hp' hm hi h n
  unfold PascalGrowth21Growth.mass at bound
  have hn : 0 ≤ (10001/10000:ℝ)^n := by positivity
  linarith only [bound,hn]

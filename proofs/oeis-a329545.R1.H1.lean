import OMAReductions.R_oeis_a329545_R1

-- Proof of oeis-a329545.R1.H1
-- Credit: @walterreade

namespace OMA.P_oeis_a329545_R1_H1

open OMA.S_oeis_a329545 OMA.R_oeis_a329545_R1

private def digits10Go : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 10) :: digits10Go fuel (n / 10)

private lemma digits10Go_eq (fuel n : ℕ) (h : n < 10 ^ fuel) :
    digits10Go fuel n = Nat.digits 10 n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    subst hn; rfl
  | succ fuel ih =>
    unfold digits10Go
    by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg hn, Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn)]
      congr 1
      apply ih
      rw [pow_succ'] at h
      omega

private def isPalB (n : ℕ) : Bool :=
  let ds := digits10Go 4 n
  ds.reverse == ds

private lemma isPalB_iff (n : ℕ) (h : n < 10 ^ 4) :
    isPalB n = true ↔ Pal n := by
  unfold isPalB Pal
  rw [digits10Go_eq 4 n h, beq_iff_eq]

private def checkSmaller (l : List ℕ) (T : ℤ) : ℕ → Bool
  | 0 => true
  | w + 1 =>
    (if w = 0 then true
     else if l.contains w then true
     else
       let nt := T + signed w
       if nt < 0 then true
       else decide (nt.toNat < 10 ^ 4) && !(isPalB nt.toNat))
    && checkSmaller l T w

private lemma checkSmaller_sound (l : List ℕ) (T : ℤ) (v : ℕ)
    (hchk : checkSmaller l T v = true) :
    ∀ w < v, ¬ (0 < w ∧ w ∉ l ∧ 0 ≤ T + signed w ∧ Pal (T + signed w).toNat) := by
  induction v with
  | zero => intro w hw; omega
  | succ w ih =>
    simp only [checkSmaller, Bool.and_eq_true] at hchk
    intro u hu hadm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
    · exact ih hchk.2 u hlt hadm
    · rw [heq] at hadm
      have h1 := hchk.1
      have hw0 : w ≠ 0 := by omega
      rw [if_neg hw0] at h1
      have hnotc : l.contains w = false := by
        cases hc : l.contains w
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) hadm.2.1
      rw [hnotc] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have hnotneg : ¬ (T + signed w < 0) := by omega
      rw [if_neg hnotneg] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      have hpal := (isPalB_iff (T + signed w).toNat h1.1).mpr hadm.2.2.2
      rw [h1.2] at hpal
      exact Bool.false_ne_true hpal

private def checkStep (l : List ℕ) (T : ℤ) (v : ℕ) : Bool :=
  decide (0 < v) && !(l.contains v) &&
  decide (0 ≤ T + signed v) &&
  decide ((T + signed v).toNat < 10 ^ 4) &&
  isPalB (T + signed v).toNat &&
  checkSmaller l T v

private lemma checkStep_sound (l : List ℕ) (T : ℤ) (v : ℕ)
    (hT : total l = T) (hchk : checkStep l T v = true) :
    next l = v := by
  unfold checkStep at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hvpos, hnotc⟩, hnt0⟩, hntlt⟩, hpalb⟩, hsm⟩
  have hv_notmem : v ∉ l := fun hm => by
    have := List.contains_iff_mem.mpr hm
    rw [hnotc] at this
    exact Bool.false_ne_true this
  have hv_pal : Pal (T + signed v).toNat := (isPalB_iff _ hntlt).mp hpalb
  have hv_mem : v ∈ {u | 0 < u ∧ u ∉ l ∧ 0 ≤ total l + signed u ∧ Pal (total l + signed u).toNat} := by
    rw [hT]
    exact ⟨hvpos, hv_notmem, hnt0, hv_pal⟩
  apply le_antisymm
  · exact Nat.sInf_le hv_mem
  · apply le_csInf ⟨v, hv_mem⟩
    intro u hu
    by_contra hlt
    have hult : u < v := Nat.lt_of_not_ge hlt
    rw [hT] at hu
    exact checkSmaller_sound l T v hsm u hult hu

private def checkPrefix : List ℕ → ℤ → List ℕ → Bool
  | _, _, [] => true
  | l, T, v :: vs => checkStep l T v && checkPrefix (v :: l) (T + signed v) vs

private def applySteps : List ℕ → List ℕ → List ℕ
  | l, [] => l
  | l, v :: vs => applySteps (v :: l) vs

private lemma checkPrefix_sound (vs : List ℕ) :
    ∀ (k : ℕ) (T : ℤ), total (terms k) = T →
      checkPrefix (terms k) T vs = true →
      terms (k + vs.length) = applySteps (terms k) vs := by
  induction vs with
  | nil =>
    intro k T _ _
    simp [applySteps]
  | cons v vs ih =>
    intro k T hT hchk
    simp only [checkPrefix, Bool.and_eq_true] at hchk
    have hnext : next (terms k) = v := checkStep_sound (terms k) T v hT hchk.1
    have hsucc : terms (k + 1) = v :: terms k := by
      rw [terms_succ, hnext]
    have hT' : total (terms (k + 1)) = T + signed v := by
      rw [hsucc, total_cons v (inv k).2.2.1, hT]
    have hlen : k + (v :: vs).length = (k + 1) + vs.length := by simp; omega
    rw [hlen, applySteps, ← hsucc]
    exact ih (k + 1) (T + signed v) hT' (hsucc ▸ hchk.2)

private def seqTail : List ℕ := [2, 3, 4, 18, 11, 5, 16, 13, 7, 6, 14, 15, 26, 22, 33, 17, 28, 25, 36, 35, 9, 8, 58, 55, 44, 46, 10, 20, 30, 73, 77, 66, 24, 40, 50, 103, 79, 68, 34, 23, 81, 48, 47, 80, 83, 72, 54, 43, 85, 52, 49, 38, 37, 70, 64, 53, 87, 32, 27, 60, 57, 90, 12, 45, 59, 92, 42, 75, 61, 94, 62, 95, 63, 74, 69, 194, 21, 93, 114, 31, 105, 65, 76, 71, 82, 124, 41, 127, 39, 96, 97, 84, 134, 51, 132, 91, 101, 67, 158, 125, 104, 115, 136, 147, 56, 89, 19, 98, 99, 86, 144, 111, 113, 204, 135, 226, 202, 212, 192, 213, 112, 223, 121, 131, 172, 222, 182, 233, 141, 232, 142, 243, 151, 242, 152, 253, 162, 263, 273, 122, 252, 283, 161, 157, 106, 117, 168, 179, 29, 198, 169, 78, 107, 208, 201, 88, 214, 225, 154, 143, 224, 235, 164, 153, 234, 245, 174, 163, 244, 255, 184, 171, 262, 275, 316, 272, 293, 181, 191, 100]

private lemma seqTail_ok : checkPrefix [1] 1 seqTail = true := by decide +kernel

private lemma all_le_100_mem :
    ∀ m : Fin 101, 1 ≤ m.val → m.val ∈ applySteps [1] seqTail := by decide +kernel

private lemma mem_terms_exists_a :
    ∀ (k m : ℕ), m ∈ terms k → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  intro k
  induction k with
  | zero =>
    intro m hm
    simp only [terms, List.mem_singleton] at hm
    exact ⟨1, le_rfl, hm.symm ▸ a_one⟩
  | succ k ih =>
    intro m hm
    rw [terms_succ, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact ⟨k + 2, by omega, a_succ_succ k⟩
    · exact ih m hm'

end OMA.P_oeis_a329545_R1_H1

theorem OMA.solution : OMA.R_oeis_a329545_R1.H1 := by
  intro m hm1 hm100
  have hterms : OMA.S_oeis_a329545.terms OMA.P_oeis_a329545_R1_H1.seqTail.length =
      OMA.P_oeis_a329545_R1_H1.applySteps [1] OMA.P_oeis_a329545_R1_H1.seqTail := by
    have h := OMA.P_oeis_a329545_R1_H1.checkPrefix_sound OMA.P_oeis_a329545_R1_H1.seqTail 0 1
      (by simp [OMA.S_oeis_a329545.terms, OMA.S_oeis_a329545.total])
      OMA.P_oeis_a329545_R1_H1.seqTail_ok
    simpa [OMA.S_oeis_a329545.terms] using h
  have hmem : m ∈ OMA.S_oeis_a329545.terms OMA.P_oeis_a329545_R1_H1.seqTail.length := by
    rw [hterms]
    exact OMA.P_oeis_a329545_R1_H1.all_le_100_mem ⟨m, by omega⟩ hm1
  exact OMA.P_oeis_a329545_R1_H1.mem_terms_exists_a _ m hmem

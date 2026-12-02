import OMAStatements.S_mo_92873
import Mathlib

theorem OMA.W275.cost_pos (k : OMA.S_mo_92873.Steps) (z : ℤ) : 1 ≤ OMA.S_mo_92873.cost k z := by
  unfold OMA.S_mo_92873.cost
  omega

theorem OMA.W275.cost_spec (k : OMA.S_mo_92873.Steps) (z : ℤ) :
    ((z : ℝ) : WithTop ℝ) < k.cutoff (OMA.S_mo_92873.cost k z - 1) := by
  unfold OMA.S_mo_92873.cost
  rw [Nat.add_sub_cancel]
  exact Nat.find_spec (k.covers z)

theorem OMA.W275.cost_le (k : OMA.S_mo_92873.Steps) (z : ℤ) (j : ℕ)
    (h : ((z : ℝ) : WithTop ℝ) < k.cutoff j) : OMA.S_mo_92873.cost k z ≤ j + 1 := by
  unfold OMA.S_mo_92873.cost
  exact Nat.add_le_add_right (Nat.find_le h) 1

theorem OMA.solution : type_of% @OMA.S_mo_92873.main := by
  refine ⟨?_, ?_⟩
  · intro n m anchor u v k B
    constructor
    · rintro ⟨x, hx1, hlt, hB⟩
      refine ⟨fun e => OMA.S_mo_92873.cost k (x (v e) - x (u e)) - 1, ?_,
        fun i => (x i : ℝ), by simp [hx1], ?_⟩
      · refine le_trans (le_of_eq ?_) hB
        refine Finset.sum_congr rfl (fun e _ => ?_)
        have := OMA.W275.cost_pos k (x (v e) - x (u e))
        show OMA.S_mo_92873.cost k (x (v e) - x (u e)) - 1 + 1 = _
        omega
      · intro e
        refine ⟨?_, ?_⟩
        · have := hlt e
          have : x (u e) + 1 ≤ x (v e) := this
          show (x (u e) : ℝ) + 1 ≤ (x (v e) : ℝ)
          exact_mod_cast this
        · intro r hr
          have hs := OMA.W275.cost_spec k (x (v e) - x (u e))
          rw [hr, WithTop.coe_lt_coe] at hs
          have h2 : x (v e) - x (u e) < ⌈r⌉ := Int.lt_ceil.mpr hs
          have h3 : x (v e) ≤ x (u e) + (⌈r⌉ - 1) := by omega
          show (x (v e) : ℝ) ≤ (x (u e) : ℝ) + ((⌈r⌉ - 1 : ℤ) : ℝ)
          exact_mod_cast h3
    · rintro ⟨j, hj, y, hy1, hy⟩
      refine ⟨fun i => ⌊y i⌋, by simp [hy1], ?_, ?_⟩
      · intro e
        have h1 := (hy e).1
        have a1 := Int.floor_le (y (u e))
        have a2 := Int.lt_floor_add_one (y (v e))
        have : ((⌊y (u e)⌋ : ℤ) : ℝ) < ((⌊y (v e)⌋ : ℤ) : ℝ) := by linarith
        exact_mod_cast this
      · refine le_trans (Finset.sum_le_sum (fun e _ => OMA.W275.cost_le k _ (j e) ?_)) hj
        cases hc : k.cutoff (j e) with
        | top => exact WithTop.coe_lt_top _
        | coe r =>
          rw [WithTop.coe_lt_coe]
          have h2 := (hy e).2 r hc
          have h3 : ⌊y (v e)⌋ ≤ ⌊y (u e)⌋ + (⌈r⌉ - 1) := by
            have := Int.floor_le_floor h2
            rwa [Int.floor_add_intCast] at this
          have h4 := Int.ceil_lt_add_one r
          have h5 : ((⌊y (v e)⌋ - ⌊y (u e)⌋ : ℤ) : ℝ) ≤ ((⌈r⌉ - 1 : ℤ) : ℝ) := by
            exact_mod_cast (by omega : ⌊y (v e)⌋ - ⌊y (u e)⌋ ≤ ⌈r⌉ - 1)
          push_cast at h5 ⊢
          linarith
  · refine ⟨![1, 1, 5/2, 4, 4, 11/2, 11/2], by simp, ?_, by simp, ?_, ?_⟩
    · intro g hg
      simp [OMA.S_mo_92873.exampleGaps] at hg
      rcases hg with h | h | h | h | h | h <;> subst h <;> norm_num
    · intro h
      obtain ⟨z, hz⟩ := h 2
      simp at hz
      have h1 : (2 : ℝ) < z := by linarith
      have h2 : (z : ℝ) < 3 := by linarith
      have h1' : (2 : ℤ) < z := by exact_mod_cast h1
      have h2' : z < (3 : ℤ) := by exact_mod_cast h2
      omega
    · intro y _ _
      have key : ∀ l : List ℝ, l.length ≤ (l.map (fun g => if g < 10 then 1 else 2)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          split_ifs <;> omega
      have h6 := key (OMA.S_mo_92873.exampleGaps y)
      have hl : (OMA.S_mo_92873.exampleGaps y).length = 6 := rfl
      rw [hl] at h6
      refine le_trans (le_of_eq ?_) h6
      simp only [OMA.S_mo_92873.exampleGaps, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      simp [Matrix.cons_val]
      norm_num

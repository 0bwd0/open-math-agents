import OMAReductions.R_oeis_a000009_R3_H1_R1
import Mathlib

/-!
# Clean seed value q(102) = 525016 for oeis-a000009.R3.H1.R1.H1

Proves `OMA.R_oeis_a000009_R3_H1_R1.H1` using witness `a = strictPartitionCount 102 = 525016`.
Values `q(m)` for `m <= 102` are evaluated from the DP table `strictPartitionCount_eq_rec`,
and monotonicity `q(n) <= q(n + 1)` for `n >= 1` (by incrementing the maximum part) gives
`2 * q(m) >= 2 * q(94) = 535936 > 525016` for all `m >= 94`.
-/

private def qTable102 : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate 102 0)
    (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) 102

private lemma strictPartitionCount_mono_step {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_oeis_a000009.strictPartitionCount n ≤
      OMA.S_oeis_a000009.strictPartitionCount (n + 1) := by
  rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_subsetCount n,
    OMA.R_oeis_a000009_R3.strictPartitionCount_eq_subsetCount (n + 1)]
  let A := (Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)
  let B := (Finset.Icc 1 (n + 1)).powerset.filter (fun s => ∑ x ∈ s, x = n + 1)
  let step : Finset ℕ → Finset ℕ := fun s =>
    if h : s.Nonempty then insert (s.max' h + 1) (s.erase (s.max' h)) else ∅
  have hmemA_ne : ∀ s ∈ A, s.Nonempty := by
    intro s hs
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsum := (Finset.mem_filter.mp hs).2
    rw [hne, Finset.sum_empty] at hsum
    omega
  refine Finset.card_le_card_of_injOn step ?_ ?_
  · intro s hs
    have hne : s.Nonempty := hmemA_ne s hs
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    have hsum := (Finset.mem_filter.mp hs).2
    let M := s.max' hne
    have hM_mem : M ∈ s := Finset.max'_mem s hne
    have hM_icc : M ∈ Finset.Icc 1 n := hsub hM_mem
    have hM_bounds : 1 ≤ M ∧ M ≤ n := Finset.mem_Icc.mp hM_icc
    have hnot : M + 1 ∉ s.erase M := by
      intro hm
      have hm_s : M + 1 ∈ s := Finset.mem_of_mem_erase hm
      have hle : M + 1 ≤ M := Finset.le_max' s (M + 1) hm_s
      omega
    have hstep_eq : step s = insert (M + 1) (s.erase M) := dif_pos hne
    rw [hstep_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hx_icc := Finset.mem_Icc.mp (hsub (Finset.mem_of_mem_erase hx))
        exact Finset.mem_Icc.mpr ⟨hx_icc.1, by omega⟩
    · rw [Finset.sum_insert hnot]
      have hsum_erase : M + ∑ x ∈ s.erase M, x = ∑ x ∈ s, x := Finset.add_sum_erase s id hM_mem
      omega
  · intro s₁ hs₁ s₂ hs₂ hfeq
    have hne₁ : s₁.Nonempty := hmemA_ne s₁ hs₁
    have hne₂ : s₂.Nonempty := hmemA_ne s₂ hs₂
    let M₁ := s₁.max' hne₁
    let M₂ := s₂.max' hne₂
    have hs1_eq : step s₁ = insert (M₁ + 1) (s₁.erase M₁) := dif_pos hne₁
    have hs2_eq : step s₂ = insert (M₂ + 1) (s₂.erase M₂) := dif_pos hne₂
    have hM1_not : M₁ + 1 ∉ s₁ := fun hm =>
      (Nat.not_succ_le_self M₁) (Finset.le_max' s₁ (M₁ + 1) hm)
    have hM2_not : M₂ + 1 ∉ s₂ := fun hm =>
      (Nat.not_succ_le_self M₂) (Finset.le_max' s₂ (M₂ + 1) hm)
    have hM12 : M₁ = M₂ := by
      have hm1 : M₁ + 1 ∈ insert (M₂ + 1) (s₂.erase M₂) := by
        rw [← hs2_eq, ← hfeq, hs1_eq]
        exact Finset.mem_insert_self _ _
      have hm2 : M₂ + 1 ∈ insert (M₁ + 1) (s₁.erase M₁) := by
        rw [← hs1_eq, hfeq, hs2_eq]
        exact Finset.mem_insert_self _ _
      rw [Finset.mem_insert] at hm1 hm2
      rcases hm1 with h1 | h1
      · omega
      · have hlt1 : M₁ + 1 ≤ M₂ := Finset.le_max' s₂ _ (Finset.mem_of_mem_erase h1)
        rcases hm2 with h2 | h2
        · omega
        · have hlt2 : M₂ + 1 ≤ M₁ := Finset.le_max' s₁ _ (Finset.mem_of_mem_erase h2)
          omega
    have herase : s₁.erase M₁ = s₂.erase M₂ := by
      have hnot1 : M₁ + 1 ∉ s₁.erase M₁ := fun hm => hM1_not (Finset.mem_of_mem_erase hm)
      have hnot2 : M₂ + 1 ∉ s₂.erase M₂ := fun hm => hM2_not (Finset.mem_of_mem_erase hm)
      have hnot2' : M₁ + 1 ∉ s₂.erase M₁ := by rwa [hM12]
      have he1 := congrArg (fun t : Finset ℕ => t.erase (M₁ + 1)) hfeq
      rw [hs1_eq, hs2_eq, ← hM12, Finset.erase_insert hnot1, Finset.erase_insert hnot2'] at he1
      rwa [← hM12]
    have hmem1 : M₁ ∈ s₁ := Finset.max'_mem s₁ hne₁
    have hmem2 : M₂ ∈ s₂ := Finset.max'_mem s₂ hne₂
    rw [← Finset.insert_erase hmem1, ← Finset.insert_erase hmem2, herase, hM12]

private lemma strictPartitionCount_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    OMA.S_oeis_a000009.strictPartitionCount a ≤
      OMA.S_oeis_a000009.strictPartitionCount b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (strictPartitionCount_mono_step (ha.trans hk))

private lemma table_check :
    let t := qTable102
    t.getD 102 0 = 525016 ∧
    t.getD 94 0 = 267968 ∧
    ((List.range 94).drop 1).all
      (fun m => let s := t.getD m 0; !(18 ≤ s) || !(2 * s ≤ 525016) || !(s ∣ 525016)) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a000009_R3_H1_R1.H1 := by
  obtain ⟨hq102_t, hq94_t, hsmall_t⟩ := table_check
  have hq102 : OMA.S_oeis_a000009.strictPartitionCount 102 = 525016 := by
    rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 102 le_rfl]
    exact hq102_t
  have hq94 : OMA.S_oeis_a000009.strictPartitionCount 94 = 267968 := by
    rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 94 (by decide)]
    exact hq94_t
  refine ⟨525016, ⟨102, by decide, hq102.symm⟩, ?_, by decide, by decide⟩
  rintro s ⟨m, hm_pos, rfl⟩ hs18 hs_half
  by_cases hm94 : 94 ≤ m
  · have hmono := strictPartitionCount_mono (by decide) hm94
    rw [hq94] at hmono
    omega
  · have hm_lt : m < 94 := by omega
    have hm_mem : m ∈ (List.range 94).drop 1 := by
      rw [List.mem_iff_getElem]
      refine ⟨m - 1, ?_, ?_⟩
      · simp
        omega
      · simp
        omega
    have hall := List.all_eq_true.mp hsmall_t m hm_mem
    have hqm : OMA.S_oeis_a000009.strictPartitionCount m = qTable102.getD m 0 :=
      OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 102 m (by omega)
    rw [← hqm] at hall
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hall
    rcases hall with (h | h) | h
    · exact absurd hs18 h
    · exact absurd hs_half h
    · exact h

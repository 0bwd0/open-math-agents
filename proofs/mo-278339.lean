import OMAStatements.S_mo_278339
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_278339.main := by
  intro r l k t hr hrk hkl ht htr
  refine ⟨?_, ?_⟩
  · intro D U V hD hM hU
    obtain ⟨hUr, hUne, hVne, hV, -⟩ := hM
    have hB : (U.biUnion D).card ≤ t * (l - k) := by
      calc (U.biUnion D).card ≤ ∑ i ∈ U, (D i).card := Finset.card_biUnion_le
        _ = ∑ i ∈ U, (l - k) := Finset.sum_congr rfl (fun i hi => (hD i (hUr hi)).2)
        _ = t * (l - k) := by simp [hU]
    have hVc : l - t * (l - k) ≤ V.card := by
      rw [hV]
      have := Finset.le_card_sdiff (U.biUnion D) (Finset.range l)
      simp only [Finset.card_range] at this
      omega
    have hV1 : 1 ≤ V.card := Finset.card_pos.mpr hVne
    rw [hU]
    unfold OMA.S_mo_278339.bound
    exact Nat.mul_le_mul_left _ (max_le hV1 hVc)
  · obtain ⟨m, hmdef⟩ : ∃ m, m = l - k := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, P = t * m := ⟨_, rfl⟩
    have htm : m ≤ P := by
      rw [hP]
      exact Nat.le_mul_of_pos_left m ht
    obtain ⟨N, hN⟩ : ∃ N, N = min (l - 1) P := ⟨_, rfl⟩
    have hm : 1 ≤ m := by omega
    have hNm : m ≤ N := by omega
    have hNl : N + 1 ≤ l := by omega
    let D : ℕ → Finset ℕ := fun i => if i < t then
      Finset.Ico (min (i * m) (N - m)) (min (i * m) (N - m) + m) else Finset.Ico (N + 1 - m) (N + 1)
    have hBU : (Finset.range t).biUnion D = Finset.range N := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, hj⟩
        simp only [D, if_pos hi, Finset.mem_Ico] at hj
        omega
      · intro hj
        have hq : j / m < t := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          omega
        refine ⟨j / m, hq, ?_⟩
        simp only [D, if_pos hq, Finset.mem_Ico]
        have h1 := Nat.div_mul_le_self j m
        have h2 := Nat.lt_div_mul_add (a := j) (b := m) (by omega)
        generalize j / m * m = Q at h1 h2 ⊢
        omega
    refine ⟨D, Finset.range t, Finset.Ico N l, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, by simp, ?_⟩
    · intro i hi
      by_cases h : i < t
      · simp only [D, if_pos h]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
          omega
        · rw [Nat.card_Ico]
          omega
      · simp only [D, if_neg h]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
          omega
        · rw [Nat.card_Ico]
          omega
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · exact ⟨0, by simp [ht]⟩
    · exact ⟨N, by simp; omega⟩
    · rw [hBU]
      ext x
      simp only [Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range]
      omega
    · intro i hi hdis
      by_contra hU
      simp only [Finset.mem_range] at hU hi
      have hN' : N ∈ D i := by
        simp only [D, if_neg hU, Finset.mem_Ico]
        omega
      exact Finset.disjoint_left.mp hdis hN' (by simp; omega)
    · simp only [Finset.card_range, Nat.card_Ico, OMA.S_mo_278339.bound]
      rw [← hmdef, ← hP]
      congr 1
      omega


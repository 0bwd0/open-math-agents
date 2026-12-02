import OMAStatements.S_arxiv_1803_03469
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := by
  intro N q hmono hbd
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hdiff : ∀ k ∈ Finset.Icc 1 (N - 1), 0 ≤ q (k + 1) - q k := by
    intro k hk
    have hk' := Finset.mem_Icc.1 hk
    exact sub_nonneg.2 (hmono k (k + 1) hk'.1 (Nat.le_succ k) (by omega))
  have htel : ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) = q N - q 1 := by
    have h := Finset.sum_Ico_sub (fun k => q k) (show 1 ≤ N by omega)
    have e : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [e]
    exact h
  have htot : ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) ≤ 1 := by
    rw [htel]
    have h1 := hbd N hN le_rfl
    have h2 := hbd 1 le_rfl hN
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.Icc 1 (N - 1)).filter
      (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|) := ⟨_, rfl⟩
  rw [← hS]
  have hsub : S ⊆ Finset.Icc 1 (N - 1) := by
    rw [hS]
    exact Finset.filter_subset _ _
  have hbig : ∀ k ∈ S, 1 / Real.sqrt N ≤ q (k + 1) - q k := by
    intro k hk
    have hk2 : 1 / Real.sqrt N < |q (k + 1) - q k| := by
      rw [hS] at hk
      exact (Finset.mem_filter.1 hk).2
    rw [abs_of_nonneg (hdiff k (hsub hk))] at hk2
    exact hk2.le
  have h1 : (S.card : ℝ) * (1 / Real.sqrt N) ≤ ∑ k ∈ S, (q (k + 1) - q k) := by
    have h := Finset.card_nsmul_le_sum S (fun k => q (k + 1) - q k) (1 / Real.sqrt N) hbig
    rwa [nsmul_eq_mul] at h
  have h2 : ∑ k ∈ S, (q (k + 1) - q k) ≤ ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hdiff k hk)
  have h3 : (S.card : ℝ) * (1 / Real.sqrt N) ≤ 1 := h1.trans (h2.trans htot)
  have h4 : (S.card : ℝ) ≤ Real.sqrt N := by
    rw [mul_one_div, div_le_one hsq] at h3
    exact h3
  exact Nat.le_floor h4

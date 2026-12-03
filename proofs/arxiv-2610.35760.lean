import OMAStatements.S_arxiv_2610_35760
import Mathlib

namespace OMA.S_arxiv_2610_35760

open MeasureTheory

private lemma lintegral_biUnion_finset_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ENNReal) (s : Finset ℕ) (A : ℕ → Set α) :
    ∫⁻ a in ⋃ k ∈ s, A k, f a ∂μ ≤ ∑ k ∈ s, ∫⁻ a in A k, f a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hk]
    exact le_trans (lintegral_union_le _ _ _) (add_le_add le_rfl ih)

theorem solution_aux : type_of% @OMA.S_arxiv_2610_35760.main := by
  intro ℓ L hℓ hℓL σ _ hsupp h hh0 hh12
  set δ : ℝ := ℓ * h
  have hδ : 0 < δ := mul_pos hℓ hh0
  set M : ℕ := Nat.ceil ((L - ℓ) / δ)
  have hM_pos : 1 ≤ M := by
    have hpos : 0 < (L - ℓ) / δ := div_pos (sub_pos.mpr hℓL) hδ
    have : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hpos (Nat.le_ceil _)
    have hM0 : 0 < M := Nat.cast_pos.mp this
    omega
  have hM_le_real : (M : ℝ) ≤ 2 * L / ℓ / h := by
    have hlt : (M : ℝ) < (L - ℓ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (L - ℓ) / δ + 1 = (L - ℓ + ℓ * h) / (ℓ * h) := by
      dsimp only [δ]
      field_simp [ne_of_gt hℓ, ne_of_gt hh0]
    have h2 : (L - ℓ + ℓ * h) / (ℓ * h) ≤ L / (ℓ * h) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hδ)
      nlinarith
    have h3 : L / (ℓ * h) ≤ 2 * L / ℓ / h := by
      rw [div_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hδ)
      linarith
    linarith
  let J : ℕ → Set ℝ := fun k =>
    Set.Icc (L - ((k + 1 : ℕ) : ℝ) * δ) (L - (k : ℝ) * δ) ∩ Set.Icc ℓ L
  have hJ_cov : Set.Icc ℓ L ⊆ ⋃ k ∈ Finset.range M, J k := by
    intro a ha
    have ha_nn : 0 ≤ (L - a) / δ := div_nonneg (sub_nonneg.mpr ha.2) (le_of_lt hδ)
    set k : ℕ := min (Nat.floor ((L - a) / δ)) (M - 1)
    have hkM : k < M := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM_pos zero_lt_one)
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkM, ⟨?_, ?_⟩, ha⟩
    · by_cases hcase : Nat.floor ((L - a) / δ) ≤ M - 1
      · have hkeq : k = Nat.floor ((L - a) / δ) := min_eq_left hcase
        rw [hkeq]
        have hlt : (L - a) / δ < (Nat.floor ((L - a) / δ) : ℝ) + 1 := Nat.lt_floor_add_one _
        have hmul : L - a < ((Nat.floor ((L - a) / δ) + 1 : ℕ) : ℝ) * δ := by
          push_cast
          exact (div_lt_iff₀ hδ).mp hlt
        linarith
      · have hkeq : k = M - 1 := min_eq_right (le_of_not_ge hcase)
        have hk1 : k + 1 = M := by omega
        rw [hk1]
        have hle : (L - ℓ) / δ ≤ (M : ℝ) := Nat.le_ceil _
        have hmul : L - ℓ ≤ (M : ℝ) * δ := (div_le_iff₀ hδ).mp hle
        linarith [ha.1]
    · have hk_le : (k : ℝ) ≤ (Nat.floor ((L - a) / δ) : ℝ) := by
        exact_mod_cast min_le_left _ _
      have hfl : (Nat.floor ((L - a) / δ) : ℝ) ≤ (L - a) / δ := Nat.floor_le ha_nn
      have hmul : (k : ℝ) * δ ≤ L - a := (le_div_iff₀ hδ).mp (le_trans hk_le hfl)
      linarith
  have hJ_sub : ∀ k : ℕ, ∀ a ∈ J k, J k ⊆ Set.Icc (a * (1 - h)) L := by
    intro k a ha b hb
    refine ⟨?_, hb.2.2⟩
    have ha1 : a ≤ L - (k : ℝ) * δ := ha.1.2
    have haℓ : ℓ ≤ a := ha.2.1
    have hb1 : L - ((k + 1 : ℕ) : ℝ) * δ ≤ b := hb.1.1
    have hstep : a * (1 - h) ≤ L - ((k + 1 : ℕ) : ℝ) * δ := by
      push_cast
      dsimp only [δ] at ha1 ⊢
      nlinarith
    linarith
  refine ⟨?_, ?_⟩
  · rw [ae_iff]
    let Z : Set ℝ := {a | ¬ 0 < σ (Set.Icc (a * (1 - h)) L)}
    let bad : Finset ℕ := (Finset.range M).filter (fun k => σ (J k) = 0)
    have hZ_sub : Z ⊆ (Set.Icc ℓ L)ᶜ ∪ ⋃ k ∈ bad, J k := by
      intro a ha
      by_cases haI : a ∈ Set.Icc ℓ L
      · right
        have hcov := hJ_cov haI
        rw [Set.mem_iUnion₂] at hcov
        obtain ⟨k, hkM, hak⟩ := hcov
        refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨hkM, ?_⟩, hak⟩
        by_contra hne
        have hpos : 0 < σ (J k) := pos_iff_ne_zero.mpr hne
        have hle : σ (J k) ≤ σ (Set.Icc (a * (1 - h)) L) := measure_mono (hJ_sub k a hak)
        exact ha (lt_of_lt_of_le hpos hle)
      · exact Or.inl haI
    have hbad_zero : σ (⋃ k ∈ bad, J k) = 0 := by
      have heq : (⋃ k ∈ bad, J k) = ⋃ k ∈ (bad : Set ℕ), J k := rfl
      rw [heq, measure_biUnion_null_iff bad.countable_toSet]
      intro k hk
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
    exact measure_mono_null hZ_sub (measure_union_null hsupp hbad_zero)
  · have hcompl_zero : ∫⁻ a in (Set.Icc ℓ L)ᶜ, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ = 0 :=
      setLIntegral_measure_zero _ _ hsupp
    have hfull : ∫⁻ a, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ =
        ∫⁻ a in Set.Icc ℓ L, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ := by
      have hadd := lintegral_add_compl (fun a => 1 / σ (Set.Icc (a * (1 - h)) L))
        (μ := σ) (s := Set.Icc ℓ L) measurableSet_Icc
      rw [hcompl_zero, add_zero] at hadd
      exact hadd.symm
    rw [hfull]
    have hpiece : ∀ k ∈ Finset.range M,
        ∫⁻ a in J k, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ ≤ 1 := by
      intro k _
      by_cases h0 : σ (J k) = 0
      · rw [setLIntegral_measure_zero _ _ h0]
        exact zero_le_one
      · have htop : σ (J k) ≠ ⊤ := measure_ne_top σ (J k)
        have hle : ∫⁻ a in J k, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ ≤
            ∫⁻ _ in J k, (1 / σ (J k)) ∂σ := by
          refine setLIntegral_mono' (measurableSet_Icc.inter measurableSet_Icc) fun a ha => ?_
          rw [one_div, one_div]
          exact ENNReal.inv_le_inv.mpr (measure_mono (hJ_sub k a ha))
        rw [setLIntegral_const, one_div, ENNReal.inv_mul_cancel h0 htop] at hle
        exact hle
    calc ∫⁻ a in Set.Icc ℓ L, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ
        ≤ ∫⁻ a in ⋃ k ∈ Finset.range M, J k, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ :=
          lintegral_mono_set hJ_cov
      _ ≤ ∑ k ∈ Finset.range M, ∫⁻ a in J k, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ :=
          lintegral_biUnion_finset_le σ _ (Finset.range M) J
      _ ≤ ∑ _k ∈ Finset.range M, (1 : ENNReal) := Finset.sum_le_sum hpiece
      _ = (M : ENNReal) := by simp
      _ = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_natCast M).symm
      _ ≤ ENNReal.ofReal (2 * L / ℓ / h) := ENNReal.ofReal_le_ofReal hM_le_real

end OMA.S_arxiv_2610_35760

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35760.main := OMA.S_arxiv_2610_35760.solution_aux

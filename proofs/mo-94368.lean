import OMAStatements.S_mo_94368
import Mathlib

open OMA.S_mo_94368
open MeasureTheory Filter Topology

open Classical in
private noncomputable def intervalAvg (n : ℕ → ℤ) (B : Set ℤ) (k : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨(((Finset.Ico (n k) (n k + (k + 1 : ℤ))).filter (· ∈ B)).card : ℝ) / (k + 1 : ℝ), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      have hcard : ((Finset.Ico (n k) (n k + (k + 1 : ℤ))).filter (· ∈ B)).card ≤ k + 1 := by
        calc ((Finset.Ico (n k) (n k + (k + 1 : ℤ))).filter (· ∈ B)).card
            ≤ (Finset.Ico (n k) (n k + (k + 1 : ℤ))).card := Finset.card_filter_le _ _
          _ = (n k + (k + 1 : ℤ) - n k).toNat := Int.card_Ico _ _
          _ = k + 1 := by omega
      exact_mod_cast hcard⟩

private noncomputable def ultrafilterMeanFun (n : ℕ → ℤ) (B : Set ℤ) : ℝ :=
  ((Ultrafilter.map (fun k => intervalAvg n B k) (hyperfilter ℕ)).lim : ℝ)

private lemma tendsto_intervalAvg (n : ℕ → ℤ) (B : Set ℤ) :
    Tendsto (fun k => (intervalAvg n B k : ℝ)) (hyperfilter ℕ) (𝓝 (ultrafilterMeanFun n B)) := by
  let F := Ultrafilter.map (fun k => intervalAvg n B k) (hyperfilter ℕ)
  have hle : (F : Filter (Set.Icc (0 : ℝ) 1)) ≤ 𝓝 F.lim :=
    Ultrafilter.lim_eq_iff_le_nhds.mp rfl
  have ht : Tendsto (fun k => intervalAvg n B k) (hyperfilter ℕ) (𝓝 F.lim) :=
    hle
  exact continuous_subtype_val.continuousAt.tendsto.comp ht

private lemma intervalAvg_translate_diff (n : ℕ → ℤ) (B : Set ℤ) (m : ℤ) (k : ℕ) :
    |(intervalAvg n ((· + m) '' B) k : ℝ) - (intervalAvg n B k : ℝ)| ≤
      (m.natAbs : ℝ) / (k + 1 : ℝ) := by
  classical
  let I₁ := (Finset.Ico (n k) (n k + (k + 1 : ℤ))).filter (· ∈ (· + m) '' B)
  let I₂ := (Finset.Ico (n k) (n k + (k + 1 : ℤ))).filter (· ∈ B)
  let I₁' := (Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m)).filter (· ∈ B)
  have hcard1 : I₁.card = I₁'.card := by
    refine Finset.card_bij (fun x _ => x - m) ?_ ?_ ?_
    · intro x hx
      simp only [I₁, I₁', Finset.mem_filter, Finset.mem_Ico, Set.mem_image] at hx ⊢
      rcases hx with ⟨⟨hx1, hx2⟩, y, hy, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simpa using hy
    · intro x₁ _ x₂ _ h
      omega
    · intro y hy
      simp only [I₁, I₁', Finset.mem_filter, Finset.mem_Ico, Set.mem_image] at hy ⊢
      refine ⟨y + m, ⟨⟨by omega, by omega⟩, ⟨y, hy.2, rfl⟩⟩, by omega⟩
  have hle1 : I₁'.card ≤ I₂.card + m.natAbs := by
    have hsub : I₁' ⊆ I₂ ∪ (Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m) \
        Finset.Ico (n k) (n k + (k + 1 : ℤ))) := by
      intro x hx
      simp only [I₁', I₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_Ico] at hx ⊢
      by_cases h : n k ≤ x ∧ x < n k + (k + 1 : ℤ)
      · exact Or.inl ⟨h, hx.2⟩
      · exact Or.inr ⟨hx.1, h⟩
    have hsdiff : (Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m) \
        Finset.Ico (n k) (n k + (k + 1 : ℤ))).card ≤ m.natAbs := by
      by_cases hm : 0 ≤ m
      · have hsub2 : Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m) \
            Finset.Ico (n k) (n k + (k + 1 : ℤ)) ⊆ Finset.Ico (n k - m) (n k) := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_Ico] at hx ⊢
          omega
        calc (Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m) \
              Finset.Ico (n k) (n k + (k + 1 : ℤ))).card
            ≤ (Finset.Ico (n k - m) (n k)).card := Finset.card_le_card hsub2
          _ = (n k - (n k - m)).toNat := Int.card_Ico _ _
          _ = m.natAbs := by omega
      · have hsub2 : Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m) \
            Finset.Ico (n k) (n k + (k + 1 : ℤ)) ⊆
            Finset.Ico (n k + (k + 1 : ℤ)) (n k + (k + 1 : ℤ) - m) := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_Ico] at hx ⊢
          omega
        calc (Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m) \
              Finset.Ico (n k) (n k + (k + 1 : ℤ))).card
            ≤ (Finset.Ico (n k + (k + 1 : ℤ)) (n k + (k + 1 : ℤ) - m)).card :=
              Finset.card_le_card hsub2
          _ = (n k + (k + 1 : ℤ) - m - (n k + (k + 1 : ℤ))).toNat := Int.card_Ico _ _
          _ = m.natAbs := by omega
    calc I₁'.card ≤ (I₂ ∪ (Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m) \
          Finset.Ico (n k) (n k + (k + 1 : ℤ)))).card := Finset.card_le_card hsub
      _ ≤ I₂.card + (Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m) \
          Finset.Ico (n k) (n k + (k + 1 : ℤ))).card := Finset.card_union_le _ _
      _ ≤ I₂.card + m.natAbs := Nat.add_le_add_left hsdiff _
  have hle2 : I₂.card ≤ I₁'.card + m.natAbs := by
    have hsub : I₂ ⊆ I₁' ∪ (Finset.Ico (n k) (n k + (k + 1 : ℤ)) \
        Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m)) := by
      intro x hx
      simp only [I₁', I₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_Ico] at hx ⊢
      by_cases h : n k - m ≤ x ∧ x < n k + (k + 1 : ℤ) - m
      · exact Or.inl ⟨h, hx.2⟩
      · exact Or.inr ⟨hx.1, h⟩
    have hsdiff : (Finset.Ico (n k) (n k + (k + 1 : ℤ)) \
        Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m)).card ≤ m.natAbs := by
      by_cases hm : 0 ≤ m
      · have hsub2 : Finset.Ico (n k) (n k + (k + 1 : ℤ)) \
            Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m) ⊆
            Finset.Ico (n k + (k + 1 : ℤ) - m) (n k + (k + 1 : ℤ)) := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_Ico] at hx ⊢
          omega
        calc (Finset.Ico (n k) (n k + (k + 1 : ℤ)) \
              Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m)).card
            ≤ (Finset.Ico (n k + (k + 1 : ℤ) - m) (n k + (k + 1 : ℤ))).card :=
              Finset.card_le_card hsub2
          _ = (n k + (k + 1 : ℤ) - (n k + (k + 1 : ℤ) - m)).toNat := Int.card_Ico _ _
          _ = m.natAbs := by omega
      · have hsub2 : Finset.Ico (n k) (n k + (k + 1 : ℤ)) \
            Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m) ⊆
            Finset.Ico (n k) (n k - m) := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_Ico] at hx ⊢
          omega
        calc (Finset.Ico (n k) (n k + (k + 1 : ℤ)) \
              Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m)).card
            ≤ (Finset.Ico (n k) (n k - m)).card := Finset.card_le_card hsub2
          _ = (n k - m - n k).toNat := Int.card_Ico _ _
          _ = m.natAbs := by omega
    calc I₂.card ≤ (I₁' ∪ (Finset.Ico (n k) (n k + (k + 1 : ℤ)) \
          Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m))).card := Finset.card_le_card hsub
      _ ≤ I₁'.card + (Finset.Ico (n k) (n k + (k + 1 : ℤ)) \
          Finset.Ico (n k - m) (n k + (k + 1 : ℤ) - m)).card := Finset.card_union_le _ _
      _ ≤ I₁'.card + m.natAbs := Nat.add_le_add_left hsdiff _
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  simp only [intervalAvg]
  change |((I₁.card : ℝ) / (k + 1 : ℝ)) - ((I₂.card : ℝ) / (k + 1 : ℝ))| ≤
    (m.natAbs : ℝ) / (k + 1 : ℝ)
  rw [← sub_div, abs_div, abs_of_pos hkpos]
  gcongr
  rw [hcard1, abs_le]
  constructor <;> linarith [show (I₁'.card : ℝ) ≤ (I₂.card : ℝ) + m.natAbs by exact_mod_cast hle1,
    show (I₂.card : ℝ) ≤ (I₁'.card : ℝ) + m.natAbs by exact_mod_cast hle2]

private noncomputable def ultrafilterMean (n : ℕ → ℤ) : InvariantMean where
  toFun := ultrafilterMeanFun n
  nonneg B := (Ultrafilter.map (fun k => intervalAvg n B k) (hyperfilter ℕ)).lim.2.1
  univ := by
    have hconst : ∀ k, (intervalAvg n Set.univ k : ℝ) = 1 := by
      intro k
      simp only [intervalAvg, Set.mem_univ, Finset.filter_true]
      have hcard : (Finset.Ico (n k) (n k + (k + 1 : ℤ))).card = k + 1 := by
        rw [Int.card_Ico]
        omega
      rw [hcard]
      push_cast
      field_simp
    have ht1 : Tendsto (fun k => (intervalAvg n Set.univ k : ℝ)) (hyperfilter ℕ) (𝓝 1) := by
      simp_rw [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (tendsto_intervalAvg n Set.univ) ht1
  add A B hAB := by
    have hadd : ∀ k, (intervalAvg n (A ∪ B) k : ℝ) =
        (intervalAvg n A k : ℝ) + (intervalAvg n B k : ℝ) := by
      intro k
      classical
      simp only [intervalAvg]
      rw [← add_div]
      congr 1
      have hfilt : (Finset.Ico (n k) (n k + (k + 1 : ℤ))).filter (· ∈ A ∪ B) =
          (Finset.Ico (n k) (n k + (k + 1 : ℤ))).filter (· ∈ A) ∪
          (Finset.Ico (n k) (n k + (k + 1 : ℤ))).filter (· ∈ B) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union]
        tauto
      have hdisj : Disjoint ((Finset.Ico (n k) (n k + (k + 1 : ℤ))).filter (· ∈ A))
          ((Finset.Ico (n k) (n k + (k + 1 : ℤ))).filter (· ∈ B)) := by
        rw [Finset.disjoint_filter]
        intro x _ hxA hxB
        exact Set.disjoint_left.mp hAB hxA hxB
      have hcard : ((Finset.Ico (n k) (n k + (k + 1 : ℤ))).filter (· ∈ A ∪ B)).card =
          ((Finset.Ico (n k) (n k + (k + 1 : ℤ))).filter (· ∈ A)).card +
          ((Finset.Ico (n k) (n k + (k + 1 : ℤ))).filter (· ∈ B)).card := by
        rw [hfilt, Finset.card_union_of_disjoint hdisj]
      convert congrArg (Nat.cast : ℕ → ℝ) hcard using 1
      · norm_num
      · simp only [Nat.cast_add]
    have ht : Tendsto (fun k => (intervalAvg n (A ∪ B) k : ℝ)) (hyperfilter ℕ)
        (𝓝 (ultrafilterMeanFun n A + ultrafilterMeanFun n B)) := by
      simp_rw [hadd]
      exact (tendsto_intervalAvg n A).add (tendsto_intervalAvg n B)
    exact tendsto_nhds_unique (tendsto_intervalAvg n (A ∪ B)) ht
  translate_invariant B m := by
    have hzero : Tendsto (fun k : ℕ => (m.natAbs : ℝ) / (k + 1 : ℝ)) (hyperfilter ℕ) (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (m.natAbs : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact h1.mono_left Nat.hyperfilter_le_atTop
    have hdiff : Tendsto (fun k => (intervalAvg n ((· + m) '' B) k : ℝ) -
        (intervalAvg n B k : ℝ)) (hyperfilter ℕ) (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
        (fun k => abs_nonneg _) (fun k => intervalAvg_translate_diff n B m k)
    have hsub : Tendsto (fun k => (intervalAvg n ((· + m) '' B) k : ℝ) -
        (intervalAvg n B k : ℝ)) (hyperfilter ℕ)
        (𝓝 (ultrafilterMeanFun n ((· + m) '' B) - ultrafilterMeanFun n B)) :=
      (tendsto_intervalAvg n ((· + m) '' B)).sub (tendsto_intervalAvg n B)
    have heq : ultrafilterMeanFun n ((· + m) '' B) - ultrafilterMeanFun n B = 0 :=
      tendsto_nhds_unique hsub hdiff
    linarith

private lemma not_hasUniqueMeanValue_of_runs {A : Set ℤ}
    (h1 : ∀ k : ℕ, ∃ n : ℤ, ∀ j : ℕ, j < k + 1 → n + j ∈ A)
    (h0 : ∀ k : ℕ, ∃ n : ℤ, ∀ j : ℕ, j < k + 1 → n + j ∉ A) :
    ¬ HasUniqueMeanValue A := by
  choose n₁ hn₁ using h1
  choose n₀ hn₀ using h0
  have hm1 : (ultrafilterMean n₁).toFun A = 1 := by
    have hconst : ∀ k, (intervalAvg n₁ A k : ℝ) = 1 := by
      intro k
      classical
      simp only [intervalAvg]
      have hfilt : (Finset.Ico (n₁ k) (n₁ k + (k + 1 : ℤ))).filter (· ∈ A) =
          Finset.Ico (n₁ k) (n₁ k + (k + 1 : ℤ)) := by
        rw [Finset.filter_eq_self]
        intro x hx
        rw [Finset.mem_Ico] at hx
        have hlt : (x - n₁ k).toNat < k + 1 := by omega
        have hmem := hn₁ k (x - n₁ k).toNat hlt
        have heq : n₁ k + ((x - n₁ k).toNat : ℤ) = x := by omega
        rwa [heq] at hmem
      have hcard : (Finset.Ico (n₁ k) (n₁ k + (k + 1 : ℤ))).card = k + 1 := by
        rw [Int.card_Ico]; omega
      rw [hfilt, hcard]
      push_cast
      field_simp
    have ht : Tendsto (fun k => (intervalAvg n₁ A k : ℝ)) (hyperfilter ℕ) (𝓝 1) := by
      simp_rw [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (tendsto_intervalAvg n₁ A) ht
  have hm0 : (ultrafilterMean n₀).toFun A = 0 := by
    have hconst : ∀ k, (intervalAvg n₀ A k : ℝ) = 0 := by
      intro k
      classical
      simp only [intervalAvg]
      have hfilt : (Finset.Ico (n₀ k) (n₀ k + (k + 1 : ℤ))).filter (· ∈ A) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        rw [Finset.mem_Ico] at hx
        have hlt : (x - n₀ k).toNat < k + 1 := by omega
        have hmem := hn₀ k (x - n₀ k).toNat hlt
        have heq : n₀ k + ((x - n₀ k).toNat : ℤ) = x := by omega
        rwa [heq] at hmem
      rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
    have ht : Tendsto (fun k => (intervalAvg n₀ A k : ℝ)) (hyperfilter ℕ) (𝓝 0) := by
      simp_rw [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (tendsto_intervalAvg n₀ A) ht
  intro huniq
  have heq := huniq (ultrafilterMean n₁) (ultrafilterMean n₀)
  linarith

private lemma ae_exists_run (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    ∀ᵐ ω ∂(bernoulliProductMeasure ⟨p, hp0.le, hp1.le⟩),
      ∀ k : ℕ, ∃ n : ℤ, ∀ j : ℕ, j < k + 1 → ω (n + j) = b := by
  rw [ae_all_iff]
  intro k
  let ν := ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩
  let f : ℕ × Fin (k + 1) → ℤ := fun q => (q.1 : ℤ) * (k + 1 : ℤ) + (q.2 : ℤ)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    have h1 : (q₁.1 : ℤ) * (k + 1 : ℤ) + (q₁.2 : ℤ) = (q₂.1 : ℤ) * (k + 1 : ℤ) + (q₂.2 : ℤ) := hq
    have hq1 : q₁.2.val < k + 1 := q₁.2.isLt
    have hq2 : q₂.2.val < k + 1 := q₂.2.isLt
    have hfst : q₁.1 = q₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nlinarith
      · nlinarith
    have hsnd : q₁.2 = q₂.2 := Fin.ext (by
      have : (q₁.2 : ℤ) = (q₂.2 : ℤ) := by rw [hfst] at h1; linarith
      omega)
    exact Prod.ext hfst hsnd
  let Φ : (ℤ → Bool) → (ℕ → Fin (k + 1) → Bool) :=
    fun ω m j => ω (f (m, j))
  have hΦ_meas : Measurable Φ := by
    refine measurable_pi_lambda _ fun m => measurable_pi_lambda _ fun j => ?_
    exact measurable_pi_apply (f (m, j))
  have hmap : (bernoulliProductMeasure ⟨p, hp0.le, hp1.le⟩).map Φ =
      Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Fin (k + 1) => ν)) := by
    have h1 : (bernoulliProductMeasure ⟨p, hp0.le, hp1.le⟩).map (fun ω q => ω (f q)) =
        Measure.infinitePi (fun _ : ℕ × Fin (k + 1) => ν) :=
      Measure.map_infinitePi_infinitePi_of_inj hf_inj
    have h2 : Φ = (MeasurableEquiv.curry ℕ (Fin (k + 1)) Bool) ∘ (fun ω q => ω (f q)) := rfl
    rw [h2, ← Measure.map_map (MeasurableEquiv.curry ℕ (Fin (k + 1)) Bool).measurable
      (measurable_pi_lambda _ fun q => measurable_pi_apply (f q)), h1]
    exact Measure.infinitePi_map_curry (μ := fun _ _ => ν)
  let S : Set (Fin (k + 1) → Bool) := {g | ∀ j : Fin (k + 1), g j = b}ᶜ
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.compl ?_
    have : {g : Fin (k + 1) → Bool | ∀ j : Fin (k + 1), g j = b} = {fun _ => b} := by
      ext g; simp [funext_iff]
    rw [this]
    exact measurableSet_singleton _
  have hν_pos : 0 < ν {b} := by
    cases b
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
        (by decide) rfl]
      rw [ENNReal.coe_pos, ← NNReal.coe_pos]
      simp [unitInterval.coe_symm_eq]
      linarith
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
        rfl (by decide)]
      rw [ENNReal.coe_pos, ← NNReal.coe_pos]
      simpa using hp0
  have hS_lt_one : Measure.infinitePi (fun _ : Fin (k + 1) => ν) S < 1 := by
    have hcompl : Measure.infinitePi (fun _ : Fin (k + 1) => ν) {fun _ : Fin (k + 1) => b} =
        ∏ _ : Fin (k + 1), ν {b} := by
      rw [Measure.infinitePi_singleton_of_fintype]
    have hpos : 0 < Measure.infinitePi (fun _ : Fin (k + 1) => ν) {fun _ : Fin (k + 1) => b} := by
      rw [hcompl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.pow_pos hν_pos _
    have hle1 : Measure.infinitePi (fun _ : Fin (k + 1) => ν) S =
        1 - Measure.infinitePi (fun _ : Fin (k + 1) => ν) {fun _ : Fin (k + 1) => b} := by
      have heq : S = {fun _ : Fin (k + 1) => b}ᶜ := by
        ext g; simp [S, funext_iff]
      rw [heq, measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ]
    rw [hle1]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  rw [ae_iff]
  have hle_zero : bernoulliProductMeasure ⟨p, hp0.le, hp1.le⟩
      {ω | ¬ ∃ n : ℤ, ∀ j : ℕ, j < k + 1 → ω (n + j) = b} ≤ 0 := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hS_lt_one) ?_
    intro M
    let T : Set (ℕ → Fin (k + 1) → Bool) := Set.pi (Finset.range M) (fun _ => S)
    have hT_meas : MeasurableSet T :=
      MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => hS_meas
    have hsub : {ω | ¬ ∃ n : ℤ, ∀ j : ℕ, j < k + 1 → ω (n + j) = b} ⊆ Φ ⁻¹' T := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_pi, T, S, Set.mem_compl_iff,
        Set.mem_ofPred_eq, not_forall]
      intro m _
      by_contra hcon
      push Not at hcon
      apply hω
      refine ⟨(m : ℤ) * (k + 1 : ℤ), fun j hj => ?_⟩
      exact hcon ⟨j, hj⟩
    calc bernoulliProductMeasure ⟨p, hp0.le, hp1.le⟩
          {ω | ¬ ∃ n : ℤ, ∀ j : ℕ, j < k + 1 → ω (n + j) = b}
        ≤ bernoulliProductMeasure ⟨p, hp0.le, hp1.le⟩ (Φ ⁻¹' T) := measure_mono hsub
      _ = ((bernoulliProductMeasure ⟨p, hp0.le, hp1.le⟩).map Φ) T :=
          (Measure.map_apply hΦ_meas hT_meas).symm
      _ = (Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Fin (k + 1) => ν))) T := by
          rw [hmap]
      _ = ∏ _ ∈ Finset.range M, Measure.infinitePi (fun _ : Fin (k + 1) => ν) S := by
          rw [Measure.infinitePi_pi (μ := fun _ : ℕ => Measure.infinitePi (fun _ : Fin (k + 1) => ν))
            (fun _ _ => hS_meas)]
      _ = (Measure.infinitePi (fun _ : Fin (k + 1) => ν) S) ^ M := by
          rw [Finset.prod_const, Finset.card_range]
  exact le_antisymm hle_zero bot_le

theorem OMA.solution : type_of% @OMA.S_mo_94368.main := by
  intro p hp0 hp1
  filter_upwards [ae_exists_run p hp0 hp1 true, ae_exists_run p hp0 hp1 false] with ω h1 h0
  refine not_hasUniqueMeanValue_of_runs ?_ ?_
  · intro k
    obtain ⟨n, hn⟩ := h1 k
    exact ⟨n, fun j hj => hn j hj⟩
  · intro k
    obtain ⟨n, hn⟩ := h0 k
    refine ⟨n, fun j hj => ?_⟩
    simp [hn j hj]

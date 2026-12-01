import OMAStatements.S_mo_138279
import Mathlib

open OMA.S_mo_138279 Topology Filter Set

private noncomputable def ψ {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) (R₀ : ℝ) (x : X) : ℝ :=
  min 1 (max 0 (f x - R₀))

private lemma ψ_nonneg {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) (R₀ : ℝ) (x : X) :
    0 ≤ ψ f R₀ x :=
  le_min zero_le_one (le_max_left 0 _)

private lemma ψ_le_one {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) (R₀ : ℝ) (x : X) :
    ψ f R₀ x ≤ 1 :=
  min_le_left 1 _

private lemma ψ_continuous {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) (R₀ : ℝ) :
    Continuous (ψ f R₀) :=
  continuous_const.min (continuous_const.max (f.continuous.sub continuous_const))

private lemma ψ_eq_one_of_gt {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) (R₀ : ℝ)
    {x : X} (hx : R₀ + 1 < f x) : ψ f R₀ x = 1 := by
  unfold ψ
  have h1 : 1 ≤ max 0 (f x - R₀) := le_max_of_le_right (by linarith)
  exact min_eq_left h1

private noncomputable def uFun {X : Type*} [TopologicalSpace X]
    (f : C(X, ℝ)) (R₀ : ℝ) : OnePoint X → unitInterval
  | OnePoint.infty => 0
  | OnePoint.some x =>
    ⟨1 / (1 + max 0 (f x - (R₀ + 1))), by
      have hpos : 0 ≤ max 0 (f x - (R₀ + 1)) := le_max_left 0 _
      constructor
      · positivity
      · exact div_le_one_of_le₀ (by linarith) (by linarith)⟩

private lemma uFun_continuous {X : Type*} [TopologicalSpace X]
    (f : C(X, ℝ)) (hf : ∀ R : ℝ, IsCompact {x : X | f x ≤ R}) (R₀ : ℝ) :
    Continuous (uFun f R₀) := by
  rw [OnePoint.continuous_iff]
  constructor
  · change Tendsto (fun x : X => uFun f R₀ x) (coclosedCompact X) (𝓝 (0 : unitInterval))
    rw [tendsto_subtype_rng]
    rw [Metric.tendsto_nhds]
    intro ε hε
    let R : ℝ := R₀ + 1 + 1 / ε
    have hK_closed : IsClosed {x : X | f x ≤ R} := isClosed_le f.continuous continuous_const
    have hK_compact : IsCompact {x : X | f x ≤ R} := hf R
    have hmem : {x : X | f x ≤ R}ᶜ ∈ coclosedCompact X :=
      hK_compact.compl_mem_coclosedCompact_of_isClosed hK_closed
    filter_upwards [hmem] with x hx
    have hfx : R < f x := lt_of_not_ge hx
    have hden : 1 / ε < 1 + max 0 (f x - (R₀ + 1)) := by
      have h1 : 1 / ε < f x - (R₀ + 1) := by linarith
      have h2 : f x - (R₀ + 1) ≤ max 0 (f x - (R₀ + 1)) := le_max_right _ _
      linarith
    have hpos : 0 < 1 + max 0 (f x - (R₀ + 1)) := by
      have : 0 ≤ max 0 (f x - (R₀ + 1)) := le_max_left 0 _
      linarith
    have hval : (uFun f R₀ x : ℝ) = 1 / (1 + max 0 (f x - (R₀ + 1))) := rfl
    have hzero : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [Real.dist_eq, hzero, sub_zero, abs_of_pos (by rw [hval]; positivity), hval]
    exact (div_lt_iff₀ hpos).mpr (by
      have hmul := (div_lt_iff₀ hε).mp hden
      linarith)
  · refine Continuous.subtype_mk ?_ _
    exact continuous_const.div
      (continuous_const.add (continuous_const.max (f.continuous.sub continuous_const)))
      (fun x => by
        have : 0 ≤ max 0 (f x - (R₀ + 1)) := le_max_left 0 _
        linarith)

private lemma compact_bddAbove {X : Type*} [TopologicalSpace X]
    (f : C(X, ℝ)) {K : Set X} (hK : IsCompact K) :
    ∃ M : ℝ, ∀ z ∈ K, f z < M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ h => False.elim h⟩
  · obtain ⟨M, hM⟩ := (hK.image f.continuous).bddAbove
    refine ⟨M + 1, fun z hz => ?_⟩
    have := hM ⟨z, hz, rfl⟩
    linarith

private noncomputable def HFun {X : Type*} [TopologicalSpace X]
    (f : C(X, ℝ)) (g : ℝ → X → X) (R₀ : ℝ) : unitInterval × OnePoint X → OnePoint X
  | (_, OnePoint.infty) => OnePoint.infty
  | (t, OnePoint.some x) =>
    if (t : ℝ) * ψ f R₀ x = 1 then OnePoint.infty
    else ((g ((t : ℝ) * ψ f R₀ x) x : X) : OnePoint X)

private lemma mul_ψ_mem_Icc {X : Type*} [TopologicalSpace X]
    (f : C(X, ℝ)) (R₀ : ℝ) (t : unitInterval) (x : X) :
    (t : ℝ) * ψ f R₀ x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact mul_nonneg t.2.1 (ψ_nonneg f R₀ x)
  · exact mul_le_one₀ t.2.2 (ψ_nonneg f R₀ x) (ψ_le_one f R₀ x)

private lemma HFun_continuousAt_infty {X : Type*} [TopologicalSpace X]
    (f : C(X, ℝ)) (g : ℝ → X → X) (R₀ : ℝ)
    (hf : ∀ R : ℝ, IsCompact {x : X | f x ≤ R})
    (hg_mono : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : X, f x ≤ f (g t x))
    (t₀ : unitInterval) :
    ContinuousAt (HFun f g R₀) (t₀, OnePoint.infty) := by
  rw [ContinuousAt]
  change Tendsto (HFun f g R₀) (𝓝 (t₀, OnePoint.infty)) (𝓝 OnePoint.infty)
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  rintro K ⟨_, hK_compact⟩
  obtain ⟨M, hM⟩ := compact_bddAbove f hK_compact
  let K' : Set X := {x : X | f x ≤ M}
  have hK'_closed : IsClosed K' := isClosed_le f.continuous continuous_const
  have hK'_compact : IsCompact K' := hf M
  have hnhds : (univ : Set unitInterval) ×ˢ (((↑) '' K'ᶜ ∪ {OnePoint.infty}) : Set (OnePoint X)) ∈
      𝓝 (t₀, OnePoint.infty) :=
    prod_mem_nhds univ_mem
      ((OnePoint.hasBasis_nhds_infty (X := X)).mem_of_mem ⟨hK'_closed, hK'_compact⟩)
  filter_upwards [hnhds] with ⟨t, y⟩ hy
  rcases hy.2 with ⟨x, hx, rfl⟩ | rfl
  · dsimp [HFun]
    split_ifs with h1
    · exact Or.inr rfl
    · refine Or.inl ⟨g ((t : ℝ) * ψ f R₀ x) x, ?_, rfl⟩
      have hmem : (t : ℝ) * ψ f R₀ x ∈ Ico (0 : ℝ) 1 :=
        ⟨(mul_ψ_mem_Icc f R₀ t x).1, lt_of_le_of_ne (mul_ψ_mem_Icc f R₀ t x).2 h1⟩
      have hfx : M < f x := lt_of_not_ge hx
      have hfg : M < f (g ((t : ℝ) * ψ f R₀ x) x) := lt_of_lt_of_le hfx (hg_mono _ hmem x)
      intro hk
      exact absurd (hM _ hk) (not_lt_of_ge hfg.le)
  · exact Or.inr rfl

private lemma HFun_continuousAt_coe {X : Type*} [TopologicalSpace X]
    (f : C(X, ℝ)) (g : ℝ → X → X) (R₀ : ℝ)
    (hg_cont : ContinuousOn (Function.uncurry g) (Ico (0 : ℝ) 1 ×ˢ univ))
    (hg_esc : ∀ M : ℝ, ∃ δ < (1 : ℝ), ∀ t ∈ Ico δ 1, ∀ x : X, R₀ ≤ f x → M ≤ f (g t x))
    (t₀ : unitInterval) (x₀ : X) :
    ContinuousAt (HFun f g R₀) (t₀, (x₀ : OnePoint X)) := by
  have h_nhds : 𝓝 (t₀, (x₀ : OnePoint X)) =
      Filter.map (fun p : unitInterval × X => (p.1, (p.2 : OnePoint X))) (𝓝 (t₀, x₀)) := by
    rw [nhds_prod_eq, OnePoint.nhds_coe_eq, nhds_prod_eq]
    simpa using Filter.prod_map_map_eq (m₁ := id) (m₂ := ((↑) : X → OnePoint X))
      (f₁ := 𝓝 t₀) (f₂ := 𝓝 x₀)
  rw [ContinuousAt, h_nhds, Filter.tendsto_map'_iff]
  by_cases h1 : (t₀ : ℝ) * ψ f R₀ x₀ = 1
  · have hH : HFun f g R₀ (t₀, (x₀ : OnePoint X)) = OnePoint.infty := by
      simp [HFun, h1]
    rw [hH, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨_, hK_compact⟩
    obtain ⟨M, hM⟩ := compact_bddAbove f hK_compact
    obtain ⟨δ, hδ1, hδ⟩ := hg_esc M
    have ht₀ : (t₀ : ℝ) = 1 := by
      have hle : (t₀ : ℝ) * ψ f R₀ x₀ ≤ (t₀ : ℝ) :=
        mul_le_of_le_one_right t₀.2.1 (ψ_le_one f R₀ x₀)
      linarith [t₀.2.2]
    have hψ₀ : ψ f R₀ x₀ = 1 := by
      rw [ht₀, one_mul] at h1
      exact h1
    have hfx₀ : R₀ < f x₀ := by
      by_contra hle
      have hle' : f x₀ - R₀ ≤ 0 := by linarith
      have h0 : ψ f R₀ x₀ = 0 := by
        unfold ψ
        rw [max_eq_left hle']
        norm_num
      linarith
    have hcont_mul : Continuous (fun p : unitInterval × X => (p.1 : ℝ) * ψ f R₀ p.2) :=
      (continuous_subtype_val.comp continuous_fst).mul ((ψ_continuous f R₀).comp continuous_snd)
    have hopen1 : IsOpen {p : unitInterval × X | δ < (p.1 : ℝ) * ψ f R₀ p.2} :=
      isOpen_lt continuous_const hcont_mul
    have hopen2 : IsOpen {p : unitInterval × X | R₀ < f p.2} :=
      isOpen_lt continuous_const (f.continuous.comp continuous_snd)
    have hnhds : {p : unitInterval × X | δ < (p.1 : ℝ) * ψ f R₀ p.2} ∩
        {p : unitInterval × X | R₀ < f p.2} ∈ 𝓝 (t₀, x₀) :=
      (hopen1.inter hopen2).mem_nhds ⟨by simpa [h1] using hδ1, hfx₀⟩
    filter_upwards [hnhds] with ⟨t, x⟩ ⟨htx, hx⟩
    change HFun f g R₀ (t, OnePoint.some x) ∈ (↑) '' Kᶜ ∪ {OnePoint.infty}
    dsimp [HFun]
    split_ifs with htx1
    · exact Or.inr rfl
    · refine Or.inl ⟨g ((t : ℝ) * ψ f R₀ x) x, ?_, rfl⟩
      have hmem : (t : ℝ) * ψ f R₀ x ∈ Ico δ 1 :=
        ⟨htx.le, lt_of_le_of_ne (mul_ψ_mem_Icc f R₀ t x).2 htx1⟩
      have hfg : M ≤ f (g ((t : ℝ) * ψ f R₀ x) x) := hδ _ hmem x hx.le
      intro hk
      exact absurd (hM _ hk) (not_lt_of_ge hfg)
  · have hlt : (t₀ : ℝ) * ψ f R₀ x₀ < 1 :=
      lt_of_le_of_ne (mul_ψ_mem_Icc f R₀ t₀ x₀).2 h1
    have hH : HFun f g R₀ (t₀, (x₀ : OnePoint X)) =
        ((g ((t₀ : ℝ) * ψ f R₀ x₀) x₀ : X) : OnePoint X) := by
      simp [HFun, h1]
    rw [hH]
    let φ : unitInterval × X → ℝ × X := fun p => ((p.1 : ℝ) * ψ f R₀ p.2, p.2)
    have hφ_cont : Continuous φ :=
      ((continuous_subtype_val.comp continuous_fst).mul
        ((ψ_continuous f R₀).comp continuous_snd)).prodMk continuous_snd
    have hcont_mul : Continuous (fun p : unitInterval × X => (p.1 : ℝ) * ψ f R₀ p.2) :=
      (continuous_subtype_val.comp continuous_fst).mul ((ψ_continuous f R₀).comp continuous_snd)
    have hnhds_lt : {p : unitInterval × X | (p.1 : ℝ) * ψ f R₀ p.2 < 1} ∈ 𝓝 (t₀, x₀) :=
      (isOpen_lt hcont_mul continuous_const).mem_nhds hlt
    have h_within : Tendsto φ (𝓝 (t₀, x₀)) (𝓝[Ico (0 : ℝ) 1 ×ˢ univ] φ (t₀, x₀)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hφ_cont.continuousAt, ?_⟩
      filter_upwards [hnhds_lt] with p hp
      exact ⟨⟨(mul_ψ_mem_Icc f R₀ p.1 p.2).1, hp⟩, trivial⟩
    have hg_at : ContinuousWithinAt (Function.uncurry g) (Ico (0 : ℝ) 1 ×ˢ univ) (φ (t₀, x₀)) :=
      hg_cont _ ⟨⟨(mul_ψ_mem_Icc f R₀ t₀ x₀).1, hlt⟩, trivial⟩
    have h_comp : Tendsto (fun p : unitInterval × X => (g ((p.1 : ℝ) * ψ f R₀ p.2) p.2 : OnePoint X))
        (𝓝 (t₀, x₀)) (𝓝 ((g ((t₀ : ℝ) * ψ f R₀ x₀) x₀ : X) : OnePoint X)) :=
      (OnePoint.continuous_coe.continuousAt.tendsto).comp (hg_at.tendsto.comp h_within)
    refine h_comp.congr' ?_
    filter_upwards [hnhds_lt] with ⟨t, x⟩ htx
    change _ = HFun f g R₀ (t, OnePoint.some x)
    dsimp [HFun]
    rw [if_neg (ne_of_lt htx)]

theorem OMA.solution : type_of% @OMA.S_mo_138279.main := by
  intro X _ _ _ f g hf hg_cont hg0 hg_mono ⟨R₀, hg_esc⟩
  let u : C(OnePoint X, unitInterval) := ⟨uFun f R₀, uFun_continuous f hf R₀⟩
  let H : C(unitInterval × OnePoint X, OnePoint X) :=
    ⟨HFun f g R₀, continuous_iff_continuousAt.mpr fun ⟨t₀, y₀⟩ => by
      cases y₀ with
      | infty => exact HFun_continuousAt_infty f g R₀ hf hg_mono t₀
      | coe x₀ => exact HFun_continuousAt_coe f g R₀ hg_cont hg_esc t₀ x₀⟩
  refine ⟨u, H, ?_, ?_, ?_, ?_⟩
  · intro y
    cases y with
    | infty => simp [u, uFun]
    | coe x =>
      constructor
      · intro hx
        exfalso
        have hval : (uFun f R₀ x : ℝ) = 0 := congrArg Subtype.val hx
        have hpos : 0 < (uFun f R₀ x : ℝ) := by
          change 0 < 1 / (1 + max 0 (f x - (R₀ + 1)))
          have : 0 ≤ max 0 (f x - (R₀ + 1)) := le_max_left 0 _
          positivity
        linarith
      · intro hx
        exact absurd hx (OnePoint.coe_ne_infty x)
  · intro y
    cases y with
    | infty => rfl
    | coe x =>
      change HFun f g R₀ (0, OnePoint.some x) = OnePoint.some x
      simp [HFun, hg0 x]
  · intro t
    rfl
  · intro y hy
    cases y with
    | infty => rfl
    | coe x =>
      have hlt : (uFun f R₀ x : ℝ) < 1 := hy
      change 1 / (1 + max 0 (f x - (R₀ + 1))) < 1 at hlt
      have hpos : 0 < 1 + max 0 (f x - (R₀ + 1)) := by
        have : 0 ≤ max 0 (f x - (R₀ + 1)) := le_max_left 0 _
        linarith
      have hgt : 1 < 1 + max 0 (f x - (R₀ + 1)) := (div_lt_one hpos).mp hlt
      have hmax : 0 < max 0 (f x - (R₀ + 1)) := by linarith
      have hfx : R₀ + 1 < f x := by
        rcases lt_max_iff.mp hmax with h0 | hfx
        · exact absurd h0 (lt_irrefl 0)
        · linarith
      change HFun f g R₀ (1, OnePoint.some x) = OnePoint.infty
      simp [HFun, ψ_eq_one_of_gt f R₀ hfx]

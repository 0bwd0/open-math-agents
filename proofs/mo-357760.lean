import OMAStatements.S_mo_357760
import Mathlib

open OMA.S_mo_357760 Topology Pointwise

private lemma continuous_seminorm_bounded_on_vonNBounded
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (p : Seminorm ℝ E) (hp : Continuous p) {S : Set E} (hS : Bornology.IsVonNBounded ℝ S) :
    ∃ r > 0, ∀ x ∈ S, p x ≤ r := by
  have hmem : {x : E | p x < 1} ∈ 𝓝 (0 : E) := by
    have h0 : p 0 = 0 := map_zero p
    exact (hp.continuousAt (x := 0)).preimage_mem_nhds (by simpa [h0] using Iio_mem_nhds (one_pos : (0 : ℝ) < 1))
  have habs : Absorbs ℝ {x : E | p x < 1} S := (Bornology.isVonNBounded_iff S).mp hS _ hmem
  obtain ⟨r, hr_pos, hr⟩ := habs.exists_pos
  refine ⟨r, hr_pos, fun x hx => ?_⟩
  have hx_smul : x ∈ r • {y : E | p y < 1} := hr r (by simp [abs_of_pos hr_pos]) hx
  rcases hx_smul with ⟨y, hy, rfl⟩
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hy1 : p y < 1 := hy
  nlinarith

private lemma robust_implies_mapsVonNBounded
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [PolynormableSpace ℝ F]
    {U : Set E} {f : E → F} (hf : IsRobust U f) :
    MapsVonNBounded U f := by
  intro S hSU hS
  rw [(PolynormableSpace.withSeminorms (𝕜 := ℝ) (E := F)).image_isVonNBounded_iff_seminorm_bounded]
  intro q
  obtain ⟨p, ω, hp, hω_mono, hω_nonneg, hle⟩ := hf q.1 q.2
  obtain ⟨r, hr_pos, hr⟩ := continuous_seminorm_bounded_on_vonNBounded p hp hS
  refine ⟨ω r + 1, by linarith [hω_nonneg r hr_pos.le], fun x hxS => ?_⟩
  have hxU : x ∈ U := hSU hxS
  have hpx_nonneg : 0 ≤ p x := apply_nonneg p x
  have hω_le : ω (p x) ≤ ω r := hω_mono hpx_nonneg hr_pos.le (hr x hxS)
  have hqf : q.1 (f x) ≤ ω (p x) := hle x hxU
  linarith

private lemma normed_mapsVonNBounded_implies_robust
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [PolynormableSpace ℝ F]
    {U : Set E} {f : E → F} (hf : MapsVonNBounded U f) :
    IsRobust U f := by
  intro q _hq
  refine ⟨normSeminorm ℝ E, fun r => max 0 (sSup (q '' (f '' {x ∈ U | ‖x‖ ≤ r}))),
    continuous_norm, ?_, ?_, ?_⟩
  · intro r₁ _hr₁ r₂ _hr₂ hr12
    apply max_le_max_left 0
    by_cases hne : (q '' (f '' {x ∈ U | ‖x‖ ≤ r₁})).Nonempty
    · have hbdd : BddAbove (q '' (f '' {x ∈ U | ‖x‖ ≤ r₂})) := by
        have hS : Bornology.IsVonNBounded ℝ {x ∈ U | ‖x‖ ≤ r₂} :=
          (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨r₂, fun x hx => hx.2⟩
        have hfS : Bornology.IsVonNBounded ℝ (f '' {x ∈ U | ‖x‖ ≤ r₂}) :=
          hf _ (fun _ hx => hx.1) hS
        exact (PolynormableSpace.withSeminorms (𝕜 := ℝ) (E := F)).isVonNBounded_iff_seminorm_bddAbove.mp
          hfS ⟨q, _hq⟩
      refine csSup_le_csSup hbdd hne (Set.image_mono (Set.image_mono fun x hx => ?_))
      exact ⟨hx.1, le_trans hx.2 hr12⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      by_cases hne2 : (q '' (f '' {x ∈ U | ‖x‖ ≤ r₂})).Nonempty
      · have hbdd : BddAbove (q '' (f '' {x ∈ U | ‖x‖ ≤ r₂})) := by
          have hS : Bornology.IsVonNBounded ℝ {x ∈ U | ‖x‖ ≤ r₂} :=
            (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨r₂, fun x hx => hx.2⟩
          have hfS : Bornology.IsVonNBounded ℝ (f '' {x ∈ U | ‖x‖ ≤ r₂}) :=
            hf _ (fun _ hx => hx.1) hS
          exact (PolynormableSpace.withSeminorms (𝕜 := ℝ) (E := F)).isVonNBounded_iff_seminorm_bddAbove.mp
            hfS ⟨q, _hq⟩
        obtain ⟨y, hy⟩ := hne2
        rcases hy with ⟨z, _, rfl⟩
        exact le_trans (apply_nonneg q z) (le_csSup hbdd ⟨z, ‹_›, rfl⟩)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne2, Real.sSup_empty]
  · intro r _hr
    exact le_max_left 0 _
  · intro x hxU
    have hS : Bornology.IsVonNBounded ℝ {y ∈ U | ‖y‖ ≤ ‖x‖} :=
      (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨‖x‖, fun _ hy => hy.2⟩
    have hfS : Bornology.IsVonNBounded ℝ (f '' {y ∈ U | ‖y‖ ≤ ‖x‖}) :=
      hf _ (fun _ hy => hy.1) hS
    have hbdd : BddAbove (q '' (f '' {y ∈ U | ‖y‖ ≤ ‖x‖})) :=
      (PolynormableSpace.withSeminorms (𝕜 := ℝ) (E := F)).isVonNBounded_iff_seminorm_bddAbove.mp
        hfS ⟨q, _hq⟩
    have hmem : q (f x) ∈ q '' (f '' {y ∈ U | ‖y‖ ≤ ‖x‖}) :=
      ⟨f x, ⟨x, ⟨hxU, le_rfl⟩, rfl⟩, rfl⟩
    exact le_trans (le_csSup hbdd hmem) (le_max_right 0 _)

private noncomputable def tent (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - |t - (n : ℝ)|)

private noncomputable def counterex (x : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (Nat.ceil |x 0| + 2), tent n (x 0) * |x n|

private lemma tent_eq_zero_of_le {t : ℝ} {n : ℕ} (hn : |t| + 1 ≤ (n : ℝ)) :
    tent n t = 0 := by
  dsimp [tent]
  rw [max_eq_left_iff]
  have h1 : |t| ≤ t ∨ |t| ≤ -t := by
    rcases le_total 0 t with ht | ht <;> [left; right] <;> simp [abs_of_nonneg, abs_of_nonpos, ht]
  have htn : 1 ≤ (n : ℝ) - t := by
    have : t ≤ |t| := le_abs_self t
    linarith
  have htn_abs : 1 ≤ |t - (n : ℝ)| := by
    have : (n : ℝ) - t ≤ |t - (n : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  linarith

private lemma counterex_eq_sum_range (x : ℕ → ℝ) {N : ℕ} (hN : Nat.ceil |x 0| + 2 ≤ N) :
    counterex x = ∑ n ∈ Finset.range N, tent n (x 0) * |x n| := by
  dsimp [counterex]
  apply Finset.sum_subset (Finset.range_mono hN)
  intro n _hnN hn_not
  rw [Finset.mem_range, not_lt] at hn_not
  have hle : |x 0| + 1 ≤ (n : ℝ) := by
    have hceil : |x 0| ≤ (Nat.ceil |x 0| : ℝ) := Nat.le_ceil _
    have hnat : (Nat.ceil |x 0| : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn_not
    linarith
  rw [tent_eq_zero_of_le hle, zero_mul]

private lemma counterex_continuous : Continuous counterex := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let M : ℕ := Nat.ceil |x₀ 0| + 4
  have hopen : IsOpen {x : ℕ → ℝ | |x 0| < (M : ℝ) - 2} :=
    isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const
  have hx₀_mem : x₀ ∈ {x : ℕ → ℝ | |x 0| < (M : ℝ) - 2} := by
    have hceil : |x₀ 0| ≤ (Nat.ceil |x₀ 0| : ℝ) := Nat.le_ceil _
    have : (Nat.ceil |x₀ 0| : ℝ) < (M : ℝ) - 2 := by
      dsimp [M]
      push_cast
      linarith
    exact lt_of_le_of_lt hceil this
  have heq : ∀ᶠ x in 𝓝 x₀, counterex x = ∑ n ∈ Finset.range M, tent n (x 0) * |x n| := by
    filter_upwards [hopen.mem_nhds hx₀_mem] with x hx
    apply counterex_eq_sum_range
    have hx_lt : |x 0| ≤ (Nat.ceil |x₀ 0| + 2 : ℝ) := by
      have : (M : ℝ) - 2 = (Nat.ceil |x₀ 0| : ℝ) + 2 := by
        dsimp [M]
        push_cast
        ring
      linarith [hx]
    have hceil_le : Nat.ceil |x 0| ≤ Nat.ceil |x₀ 0| + 2 := by
      rw [Nat.ceil_le]
      exact_mod_cast hx_lt
    dsimp [M]
    omega
  refine ContinuousAt.congr ?_ (heq.mono fun x hx => hx.symm)
  refine Continuous.continuousAt (continuous_finsetSum _ fun n _ => Continuous.mul ?_ ?_)
  · dsimp [tent]
    fun_prop
  · exact continuous_abs.comp (continuous_apply n)

private lemma counterex_mapsVonNBounded : MapsVonNBounded Set.univ counterex := by
  intro S _hSU hS
  rw [Bornology.isVonNBounded_pi_iff] at hS
  have hbound : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, |x n| ≤ M := by
    intro n
    obtain ⟨r, hr⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp (hS n)
    refine ⟨max 0 r, le_max_left 0 r, fun x hx => ?_⟩
    exact le_trans (by simpa [Real.norm_eq_abs] using hr (x n) ⟨x, hx, rfl⟩) (le_max_right 0 r)
  choose M hM_nonneg hM using hbound
  let N : ℕ := Nat.ceil (M 0) + 2
  rw [NormedSpace.isVonNBounded_iff']
  refine ⟨∑ n ∈ Finset.range N, M n, ?_⟩
  rintro _ ⟨x, hxS, rfl⟩
  have hN_x : Nat.ceil |x 0| + 2 ≤ N := by
    have : Nat.ceil |x 0| ≤ Nat.ceil (M 0) := Nat.ceil_mono (hM 0 x hxS)
    omega
  rw [counterex_eq_sum_range x hN_x, Real.norm_eq_abs]
  have hnonneg : 0 ≤ ∑ n ∈ Finset.range N, tent n (x 0) * |x n| := by
    refine Finset.sum_nonneg fun n _ => mul_nonneg (le_max_left 0 _) (abs_nonneg _)
  rw [abs_of_nonneg hnonneg]
  refine Finset.sum_le_sum fun n _ => ?_
  have htent_le : tent n (x 0) ≤ 1 := by
    dsimp [tent]
    exact max_le (by norm_num) (by linarith [abs_nonneg (x 0 - (n : ℝ))])
  have htent_nonneg : 0 ≤ tent n (x 0) := le_max_left 0 _
  calc tent n (x 0) * |x n|
      ≤ 1 * |x n| := mul_le_mul_of_nonneg_right htent_le (abs_nonneg _)
    _ = |x n| := one_mul _
    _ ≤ M n := hM n x hxS

private lemma counterex_not_robust : ¬ IsRobust Set.univ counterex := by
  intro hrob
  obtain ⟨p, ω, hp, hω_mono, hω_nonneg, hle⟩ :=
    hrob (normSeminorm ℝ ℝ) continuous_norm
  have hmem : {x : ℕ → ℝ | p x < 1} ∈ 𝓝 (0 : ℕ → ℝ) := by
    have h0 : p 0 = 0 := map_zero p
    exact (hp.continuousAt (x := 0)).preimage_mem_nhds (by simpa [h0] using Iio_mem_nhds (one_pos : (0 : ℝ) < 1))
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, hI, t, ht, hsub⟩ := hmem
  have ht0 : ∀ i ∈ I, (0 : ℝ) ∈ t i := fun i _ => mem_of_mem_nhds (ht i)
  let N : ℕ := hI.toFinset.sup id + 1
  have hN_not_mem : N ∉ I := by
    intro hmemI
    have hleI : N ≤ hI.toFinset.sup id := Finset.le_sup (f := id) (hI.mem_toFinset.mpr hmemI)
    omega
  let eN : ℕ → ℝ := Pi.single N 1
  have hp_eN : p eN = 0 := by
    by_contra hne
    have hpos : 0 < p eN := lt_of_le_of_ne (apply_nonneg p eN) (Ne.symm hne)
    let c : ℝ := 1 / p eN
    have hc_mem : c • eN ∈ I.pi t := by
      intro i hi
      have hiN : i ≠ N := fun h => hN_not_mem (h ▸ hi)
      simp [eN, hiN, ht0 i hi]
    have hlt1 : p (c • eN) < 1 := hsub hc_mem
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hpos)] at hlt1
    have : c * p eN = 1 := div_mul_cancel₀ 1 hne
    linarith
  let x₀ : ℕ → ℝ := Pi.single 0 (N : ℝ)
  have hN_pos : N ≠ 0 := by omega
  let T : ℝ := ω (p x₀) + 1
  let x : ℕ → ℝ := x₀ + T • eN
  have hpx_le : p x ≤ p x₀ := by
    calc p (x₀ + T • eN)
        ≤ p x₀ + p (T • eN) := map_add_le_add p x₀ (T • eN)
      _ = p x₀ + |T| * p eN := by rw [map_smul_eq_mul, Real.norm_eq_abs]
      _ = p x₀ := by rw [hp_eN, mul_zero, add_zero]
  have hx0 : x 0 = (N : ℝ) := by
    simp [x, x₀, eN, hN_pos.symm]
  have hxN : x N = T := by
    simp [x, x₀, eN, hN_pos]
  have hfx_ge : T ≤ counterex x := by
    have hN_mem : N ∈ Finset.range (Nat.ceil |x 0| + 2) := by
      rw [Finset.mem_range, hx0, abs_of_nonneg (Nat.cast_nonneg N)]
      rw [Nat.ceil_natCast]
      omega
    have hterm : T ≤ tent N (x 0) * |x N| := by
      rw [hx0, hxN]
      have htent : tent N (N : ℝ) = 1 := by simp [tent]
      rw [htent, one_mul]
      exact le_abs_self T
    calc T ≤ tent N (x 0) * |x N| := hterm
      _ ≤ ∑ n ∈ Finset.range (Nat.ceil |x 0| + 2), tent n (x 0) * |x n| :=
          Finset.single_le_sum (f := fun n => tent n (x 0) * |x n|)
            (fun n _ => mul_nonneg (le_max_left 0 _) (abs_nonneg _)) hN_mem
  have hbound := hle x (Set.mem_univ x)
  rw [coe_normSeminorm, Real.norm_eq_abs] at hbound
  have hω_le : ω (p x) ≤ ω (p x₀) :=
    hω_mono (apply_nonneg p x) (apply_nonneg p x₀) hpx_le
  have hT_nonneg : 0 ≤ T := by linarith [hω_nonneg (p x₀) (apply_nonneg p x₀)]
  have hfx_nonneg : 0 ≤ counterex x := le_trans hT_nonneg hfx_ge
  rw [abs_of_nonneg hfx_nonneg] at hbound
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_357760.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E F _ _ _ _ _ _ _ _ _ U _hU f hf
    exact robust_implies_mapsVonNBounded hf
  · intro E F _ _ _ _ _ _ _ U _hU f
    exact ⟨robust_implies_mapsVonNBounded, normed_mapsVonNBounded_implies_robust⟩
  · exact ⟨counterex, counterex_continuous, counterex_mapsVonNBounded, counterex_not_robust⟩

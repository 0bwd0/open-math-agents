import OMAStatements.S_mo_377561
import Mathlib

open MeasureTheory

namespace OMA.P_mo_377561

private lemma integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (h_bdd : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  have h01 := h_bdd ω
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h01.1, h01.2]

private lemma integrable_min_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Ω → ℝ} (hS : Measurable S)
    (hS_bdd : ∀ ω, S ω ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun ω => min (S ω) c) μ := by
  refine Integrable.of_bound (hS.min measurable_const).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => ?_)
  have h01 := hS_bdd ω
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have : 0 ≤ min (S ω) c := le_min h01.1 hc
    linarith
  · have : min (S ω) c ≤ 1 := (min_le_left _ _).trans h01.2
    linarith

private lemma necessity_dir {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {h α : Fin n → ℝ}
    (hh_nonneg : ∀ i, 0 ≤ h i)
    {S : Ω → ℝ} (hS_meas : Measurable S) (hS_range : ∀ ω, S ω ∈ Set.Icc 0 1)
    (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_range : ∀ i ω, X i ω ∈ Set.Icc 0 1)
    (hX_sum : ∀ ω, ∑ i, h i * X i ω = S ω)
    (hX_int : ∀ i, ∫ ω, X i ω ∂μ = α i) :
    (∫ ω, S ω ∂μ = ∑ i, h i * α i) ∧
    (∀ I : Finset (Fin n), ∑ i ∈ I, h i * α i ≤ ∫ ω, min (S ω) (∑ i ∈ I, h i) ∂μ) := by
  have hX_intble : ∀ i, Integrable (fun ω => h i * X i ω) μ := fun i =>
    (integrable_of_mem_Icc μ (hX_meas i) (hX_range i)).const_mul (h i)
  constructor
  · have hS_eq : S = fun ω => ∑ i, h i * X i ω := funext fun ω => (hX_sum ω).symm
    conv_lhs => rw [hS_eq]
    rw [integral_finsetSum Finset.univ (fun i _ => hX_intble i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, hX_int i]
  · intro I
    have h_lhs : ∑ i ∈ I, h i * α i = ∫ ω, ∑ i ∈ I, h i * X i ω ∂μ := by
      rw [integral_finsetSum I (fun i _ => hX_intble i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, hX_int i]
    rw [h_lhs]
    refine integral_mono (integrable_finsetSum I (fun i _ => hX_intble i))
      (integrable_min_of_mem_Icc μ hS_meas hS_range _ (Finset.sum_nonneg fun i _ => hh_nonneg i))
      fun ω => ?_
    refine le_min ?_ ?_
    · rw [← hX_sum ω]
      exact Finset.sum_le_univ_sum_of_nonneg fun i =>
        mul_nonneg (hh_nonneg i) (hX_range i ω).1
    · refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (hX_range i ω).2 (hh_nonneg i)
      simpa using this

private noncomputable def fPerm {n : ℕ} (h α : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (s : ℝ) : ℝ :=
  if h i = 0 then α i
  else max 0 (min 1 ((s - ∑ j ∈ Finset.Iio (σ.symm i), h (σ j)) / h i))

private lemma fPerm_mem_Icc {n : ℕ} (h α : Fin n → ℝ) (hα : ∀ i, α i ∈ Set.Ioo 0 1)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (s : ℝ) : fPerm h α σ i s ∈ Set.Icc 0 1 := by
  unfold fPerm
  split_ifs with hz
  · exact Set.Ioo_subset_Icc_self (hα i)
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma fPerm_continuous {n : ℕ} (h α : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : Continuous (fPerm h α σ i) := by
  unfold fPerm
  split_ifs
  · exact continuous_const
  · fun_prop

private lemma fPerm_prefix_sum {n : ℕ} (h α : Fin n → ℝ) (hh : ∀ i, 0 ≤ h i)
    (σ : Equiv.Perm (Fin n)) (s : ℝ) (hs : 0 ≤ s) (m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < m), h (σ j) * fPerm h α σ (σ j) s =
      min s (∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < m), h (σ j)) := by
  induction m with
  | zero =>
    simp [hs]
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_le hm
    let k : Fin n := ⟨m, hm'⟩
    have hsplit : ∀ g : Fin n → ℝ,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < m + 1), g j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < m), g j) + g k := by
      intro g
      have hset : (Finset.univ.filter fun j : Fin n => (j : ℕ) < m + 1) =
          insert k (Finset.univ.filter fun j : Fin n => (j : ℕ) < m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k]
        omega
      rw [hset, Finset.sum_insert]
      · ring
      · simp [k]
    rw [hsplit (fun j => h (σ j) * fPerm h α σ (σ j) s), hsplit (fun j => h (σ j)),
      ih (Nat.le_of_lt hm')]
    set P := ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < m), h (σ j)
    have hP_eq : ∑ j ∈ Finset.Iio (σ.symm (σ k)), h (σ j) = P := by
      rw [σ.symm_apply_apply]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp [Fin.lt_def, k]
    by_cases hzk : h (σ k) = 0
    · simp [hzk]
    · have hk_pos : 0 < h (σ k) := lt_of_le_of_ne (hh (σ k)) (Ne.symm hzk)
      have hf_eq : fPerm h α σ (σ k) s =
          max 0 (min 1 ((s - P) / h (σ k))) := by
        unfold fPerm
        rw [if_neg hzk, hP_eq]
      rw [hf_eq]
      have hmul : h (σ k) * max 0 (min 1 ((s - P) / h (σ k))) =
          max 0 (min (h (σ k)) (s - P)) := by
        rw [mul_max_of_nonneg _ _ hk_pos.le, mul_zero,
          mul_min_of_nonneg _ _ hk_pos.le, mul_one, mul_div_cancel₀ _ hzk]
      rw [hmul]
      rcases le_or_gt s P with hsP | hsP
      · have : s - P ≤ 0 := by linarith
        have : min (h (σ k)) (s - P) ≤ 0 := (min_le_right _ _).trans this
        rw [min_eq_left hsP, max_eq_left this, min_eq_left (by linarith [hk_pos])]
        ring
      · rcases le_or_gt s (P + h (σ k)) with hsPh | hsPh
        · have : s - P ≤ h (σ k) := by linarith
          rw [min_eq_right hsP.le, min_eq_right this, max_eq_right (by linarith),
            min_eq_left hsPh]
          ring
        · have : h (σ k) ≤ s - P := by linarith
          rw [min_eq_right hsP.le, min_eq_left this, max_eq_right hk_pos.le,
            min_eq_right hsPh.le]

private lemma fPerm_sum_eq {n : ℕ} (h α : Fin n → ℝ) (hh : ∀ i, 0 ≤ h i)
    (hh_sum : ∑ i, h i = 1) (σ : Equiv.Perm (Fin n)) (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
    ∑ i, h i * fPerm h α σ i s = s := by
  have h1 : ∑ i, h i * fPerm h α σ i s =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < n), h (σ j) * fPerm h α σ (σ j) s := by
    have hfilt : (Finset.univ.filter fun j : Fin n => (j : ℕ) < n) = Finset.univ := by
      ext j; simp
    rw [hfilt]
    exact (Equiv.sum_comp σ fun i => h i * fPerm h α σ i s).symm
  rw [h1, fPerm_prefix_sum h α hh σ s hs.1 n le_rfl]
  have hfilt : (Finset.univ.filter fun j : Fin n => (j : ℕ) < n) = Finset.univ := by
    ext j; simp
  rw [hfilt, Equiv.sum_comp σ h, hh_sum]
  exact min_eq_left hs.2

private lemma fPerm_Iic_sum {n : ℕ} (h α : Fin n → ℝ) (hh : ∀ i, 0 ≤ h i)
    (σ : Equiv.Perm (Fin n)) (s : ℝ) (hs : 0 ≤ s) (k : Fin n) :
    ∑ j ∈ Finset.Iic k, h (σ j) * fPerm h α σ (σ j) s =
      min s (∑ j ∈ Finset.Iic k, h (σ j)) := by
  have hfilt : Finset.Iic k = Finset.univ.filter (fun j : Fin n => (j : ℕ) < (k : ℕ) + 1) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  rw [hfilt]
  exact fPerm_prefix_sum h α hh σ s hs ((k : ℕ) + 1) (Nat.succ_le_of_lt k.isLt)

private noncomputable def vPerm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (h α : Fin n → ℝ) (S : Ω → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  ∫ ω, fPerm h α σ i (S ω) ∂μ

private lemma alpha_mem_convexHull_vPerm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (h α : Fin n → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hh_sum : ∑ i, h i = 1) (hα : ∀ i, α i ∈ Set.Ioo 0 1)
    (S : Ω → ℝ) (hS_meas : Measurable S) (hS_range : ∀ ω, S ω ∈ Set.Icc 0 1)
    (hS_mean : ∫ ω, S ω ∂μ = ∑ i, h i * α i)
    (h_cond : ∀ I : Finset (Fin n), ∑ i ∈ I, h i * α i ≤ ∫ ω, min (S ω) (∑ i ∈ I, h i) ∂μ) :
    α ∈ convexHull ℝ (Set.range (vPerm μ h α S)) := by
  by_contra h_not_mem
  have h_finite : (Set.range (vPerm μ h α S)).Finite := Set.finite_range _
  have h_compact : IsCompact (convexHull ℝ (Set.range (vPerm μ h α S))) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) h_finite
  have h_closed : IsClosed (convexHull ℝ (Set.range (vPerm μ h α S))) :=
    h_compact.isClosed
  have h_convex : Convex ℝ (convexHull ℝ (Set.range (vPerm μ h α S))) :=
    convex_convexHull ℝ (Set.range (vPerm μ h α S))
  obtain ⟨L, u, hu1, hu2⟩ := geometric_hahn_banach_point_closed h_convex h_closed h_not_mem
  let c : Fin n → ℝ := fun i => - L (Pi.single i 1)
  have hL_eq : ∀ x : Fin n → ℝ, - L x = ∑ i, c i * x i := by
    intro x
    have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    simp [c, mul_comm]
  have h_sep : ∀ σ : Equiv.Perm (Fin n),
      ∑ i, c i * vPerm μ h α S σ i < ∑ i, c i * α i := by
    intro σ
    rw [← hL_eq (vPerm μ h α S σ), ← hL_eq α]
    have hv_mem : vPerm μ h α S σ ∈ convexHull ℝ (Set.range (vPerm μ h α S)) :=
      subset_convexHull ℝ _ (Set.mem_range_self σ)
    linarith [hu1, hu2 _ hv_mem]
  have h_pos_ne : (Finset.univ.filter fun i : Fin n => 0 < h i).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hzero : ∀ i, h i = 0 := by
      intro i
      by_contra hne
      have hpos : 0 < h i := lt_of_le_of_ne (hh i) (Ne.symm hne)
      have : i ∈ Finset.univ.filter fun i : Fin n => 0 < h i := by simp [hpos]
      rw [h_empty] at this
      exact Finset.notMem_empty i this
    have : ∑ i, h i = 0 := Finset.sum_eq_zero fun i _ => hzero i
    linarith
  let Ipos := Finset.univ.filter fun i : Fin n => 0 < h i
  let t : ℝ := Ipos.inf' h_pos_ne fun i => c i / h i
  let c' : Fin n → ℝ := fun i => c i - t * h i
  have hc'_nonneg : ∀ i, 0 < h i → 0 ≤ c' i / h i := by
    intro i hi
    have hi_mem : i ∈ Ipos := by simp [Ipos, hi]
    have ht : t ≤ c i / h i := Finset.inf'_le (fun i => c i / h i) hi_mem
    have : c' i / h i = c i / h i - t := by
      dsimp [c']
      rw [sub_div, mul_div_cancel_right₀ _ hi.ne']
    linarith
  let r' : Fin n → ℝ := fun i => if h i = 0 then -1 else c' i / h i
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => - r' i)
  have hr'_anti : Antitone (fun j => r' (σ j)) := by
    have hm : Monotone (fun j => - r' (σ j)) := Tuple.monotone_sort (fun i => - r' i)
    intro j₁ j₂ hj
    linarith [hm hj]
  have hf_intble : ∀ σ i, Integrable (fun ω => fPerm h α σ i (S ω)) μ := fun σ i =>
    integrable_of_mem_Icc μ ((fPerm_continuous h α σ i).measurable.comp hS_meas)
      fun ω => fPerm_mem_Icc h α hα σ i (S ω)
  have hv_sum : ∑ i, h i * vPerm μ h α S σ i = ∑ i, h i * α i := by
    have h_int_sum : ∑ i, h i * vPerm μ h α S σ i =
        ∫ ω, ∑ i, h i * fPerm h α σ i (S ω) ∂μ := by
      rw [integral_finsetSum Finset.univ fun i _ => (hf_intble σ i).const_mul (h i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]
      rfl
    rw [h_int_sum]
    have h_eq : (fun ω => ∑ i, h i * fPerm h α σ i (S ω)) = S :=
      funext fun ω => fPerm_sum_eq h α hh hh_sum σ (S ω) (hS_range ω)
    rw [h_eq, hS_mean]
  have h_sep' : ∑ i, c' i * vPerm μ h α S σ i < ∑ i, c' i * α i := by
    have h1 : ∑ i, c' i * vPerm μ h α S σ i =
        ∑ i, c i * vPerm μ h α S σ i - t * ∑ i, h i * vPerm μ h α S σ i := by
      simp only [c', sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
    have h2 : ∑ i, c' i * α i =
        ∑ i, c i * α i - t * ∑ i, h i * α i := by
      simp only [c', sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
    rw [h1, h2, hv_sum]
    linarith [h_sep σ]
  have hv_zero : ∀ i, h i = 0 → vPerm μ h α S σ i = α i := by
    intro i hi
    unfold vPerm fPerm
    simp [hi]
  have h_c'_le : ∑ i, c' i * α i ≤ ∑ i, c' i * vPerm μ h α S σ i := by
    rw [← Equiv.sum_comp σ (fun i => c' i * α i),
        ← Equiv.sum_comp σ (fun i => c' i * vPerm μ h α S σ i)]
    let Jpos := Finset.univ.filter fun j : Fin n => 0 < h (σ j)
    let Jzero := Finset.univ.filter fun j : Fin n => h (σ j) = 0
    have h_part : ∀ g : Fin n → ℝ,
        ∑ j, g j = (∑ j ∈ Jpos, g j) + ∑ j ∈ Jzero, g j := by
      intro g
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < h (σ j))]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Jzero, not_lt]
      exact ⟨fun hj => le_antisymm hj (hh (σ j)), fun hj => hj.le⟩
    rw [h_part (fun j => c' (σ j) * α (σ j)),
        h_part (fun j => c' (σ j) * vPerm μ h α S σ (σ j))]
    have h_zero_eq : ∑ j ∈ Jzero, c' (σ j) * α (σ j) =
        ∑ j ∈ Jzero, c' (σ j) * vPerm μ h α S σ (σ j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_filter] at hj
      rw [hv_zero (σ j) hj.2]
    rw [h_zero_eq]
    refine add_le_add ?_ le_rfl
    -- Abel summation on Jpos
    let δ : Fin n → ℝ := fun k =>
      if hk : ∃ k' : Fin n, k < k' ∧ k' ∈ Jpos then
        r' (σ k) - r' (σ (Finset.min' (Jpos.filter (k < ·)) (by
          obtain ⟨k', hk1, hk2⟩ := hk
          exact ⟨k', Finset.mem_filter.mpr ⟨hk2, hk1⟩⟩)))
      else r' (σ k)
    have hδ_nonneg : ∀ k ∈ Jpos, 0 ≤ δ k := by
      intro k hk
      dsimp [δ]
      split_ifs with hnext
      · have hmin_mem := Finset.min'_mem (Jpos.filter (k < ·))
          (by obtain ⟨k', hk1, hk2⟩ := hnext; exact ⟨k', Finset.mem_filter.mpr ⟨hk2, hk1⟩⟩)
        rw [Finset.mem_filter] at hmin_mem
        linarith [hr'_anti hmin_mem.2.le]
      · rw [Finset.mem_filter] at hk
        dsimp [r']
        rw [if_neg hk.2.ne']
        exact hc'_nonneg (σ k) hk.2
    have h_abel : ∀ (u : Fin n → ℝ),
        ∑ j ∈ Jpos, c' (σ j) * u j =
          ∑ k ∈ Jpos, δ k * ∑ j ∈ Finset.Iic k, h (σ j) * u j := by
      intro u
      have h_inner : ∀ j ∈ Jpos,
          c' (σ j) * u j = ∑ k ∈ Jpos with j ≤ k, δ k * (h (σ j) * u j) := by
        intro j hj
        have hj_pos : 0 < h (σ j) := (Finset.mem_filter.mp hj).2
        have hc'_eq : c' (σ j) = r' (σ j) * h (σ j) := by
          dsimp [r']
          rw [if_neg hj_pos.ne', div_mul_cancel₀ _ hj_pos.ne']
        rw [hc'_eq]
        have hr_tele : r' (σ j) = ∑ k ∈ Jpos with j ≤ k, δ k := by
          have h_card : ∀ (m : ℕ) (S : Finset (Fin n)) (j0 : Fin n),
              S.card = m → S ⊆ Jpos → (∀ k ∈ S, j0 ≤ k) →
              j0 ∈ S → (∀ x ∈ Jpos, j0 ≤ x → x ∈ S) →
              r' (σ j0) = ∑ k ∈ S, δ k := by
            intro m
            induction m with
            | zero =>
              intro S j0 hm _ _ hj0 _
              rw [Finset.card_eq_zero.mp hm] at hj0
              exact absurd hj0 (Finset.notMem_empty _)
            | succ m ih =>
              intro S j0 hm hSJ hSge hj0S hSall
              by_cases h_other : ∃ k' : Fin n, j0 < k' ∧ k' ∈ Jpos
              · let S' := S.erase j0
                have hmin_ne : (Jpos.filter (j0 < ·)).Nonempty := by
                  obtain ⟨k', hk1, hk2⟩ := h_other
                  exact ⟨k', Finset.mem_filter.mpr ⟨hk2, hk1⟩⟩
                let j' := (Jpos.filter (j0 < ·)).min' hmin_ne
                have hj'_mem : j' ∈ Jpos ∧ j0 < j' := by
                  have := Finset.min'_mem (Jpos.filter (j0 < ·)) hmin_ne
                  rwa [Finset.mem_filter] at this
                have hj'_S' : j' ∈ S' :=
                  Finset.mem_erase.mpr ⟨hj'_mem.2.ne', hSall j' hj'_mem.1 hj'_mem.2.le⟩
                have hS'_card : S'.card = m := by
                  dsimp [S']
                  rw [Finset.card_erase_of_mem hj0S, hm]
                  rfl
                have hS'_ih := ih S' j' hS'_card ((Finset.erase_subset _ _).trans hSJ)
                  (fun k hk => by
                    have hkS := Finset.erase_subset _ _ hk
                    have hjk := hSge k hkS
                    have hne : k ≠ j0 := (Finset.mem_erase.mp hk).1
                    have hjlt : j0 < k := lt_of_le_of_ne hjk hne.symm
                    exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨hSJ hkS, hjlt⟩))
                  hj'_S'
                  (fun x hx hj'x => Finset.mem_erase.mpr
                    ⟨(lt_of_lt_of_le hj'_mem.2 hj'x).ne',
                     hSall x hx (le_trans hj'_mem.2.le hj'x)⟩)
                have hδj : δ j0 = r' (σ j0) - r' (σ j') := by
                  dsimp [δ]
                  rw [dif_pos h_other]
                rw [← Finset.add_sum_erase S δ hj0S, hδj, ← hS'_ih]
                ring
              · have hS_sing : S = {j0} := by
                  ext x
                  simp only [Finset.mem_singleton]
                  constructor
                  · intro hx
                    have := hSge x hx
                    by_contra hne
                    exact h_other ⟨x, lt_of_le_of_ne this (Ne.symm hne), hSJ hx⟩
                  · rintro rfl; exact hj0S
                rw [hS_sing, Finset.sum_singleton]
                dsimp [δ]
                rw [dif_neg h_other]
          exact h_card (Jpos.filter (j ≤ ·)).card (Jpos.filter (j ≤ ·)) j rfl
            (Finset.filter_subset _ _)
            (fun k hk => (Finset.mem_filter.mp hk).2) (Finset.mem_filter.mpr ⟨hj, le_rfl⟩)
            (fun x hx hjx => Finset.mem_filter.mpr ⟨hx, hjx⟩)
        rw [hr_tele, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      calc ∑ j ∈ Jpos, c' (σ j) * u j
          = ∑ j ∈ Jpos, ∑ k ∈ Jpos with j ≤ k, δ k * (h (σ j) * u j) :=
            Finset.sum_congr rfl h_inner
        _ = ∑ j ∈ Jpos, ∑ k ∈ Jpos, if j ≤ k then δ k * (h (σ j) * u j) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_filter]
        _ = ∑ k ∈ Jpos, ∑ j ∈ Jpos, if j ≤ k then δ k * (h (σ j) * u j) else 0 :=
            Finset.sum_comm
        _ = ∑ k ∈ Jpos, δ k * ∑ j ∈ Finset.Iic k, h (σ j) * u j := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mul_sum]
            have h_sub : Finset.Iic k ⊆ Jpos := by
              intro j hj
              rw [Finset.mem_Iic] at hj
              rw [Finset.mem_filter] at hk ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              have hle := hr'_anti hj
              by_contra hnot
              have h0 : h (σ j) = 0 := le_antisymm (not_lt.mp hnot) (hh (σ j))
              have hrj : r' (σ j) = -1 := by dsimp [r']; rw [if_pos h0]
              have hrk : 0 ≤ r' (σ k) := by
                dsimp [r']
                rw [if_neg hk.2.ne']
                exact hc'_nonneg (σ k) hk.2
              linarith
            rw [← Finset.sum_filter]
            have h_filt_eq : Jpos.filter (· ≤ k) = Finset.Iic k := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_Iic]
              exact ⟨fun h => h.2, fun h => ⟨h_sub (Finset.mem_Iic.mpr h), h⟩⟩
            rw [h_filt_eq]
    rw [h_abel (fun j => α (σ j)), h_abel (fun j => vPerm μ h α S σ (σ j))]
    refine Finset.sum_le_sum fun k hk => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hδ_nonneg k hk)
    let I := (Finset.Iic k).image σ
    have hI_sum : ∑ j ∈ Finset.Iic k, h (σ j) * α (σ j) = ∑ i ∈ I, h i * α i := by
      symm
      exact Finset.sum_image (f := fun i => h i * α i) (fun a _ b _ hab => σ.injective hab)
    have hI_h : ∑ j ∈ Finset.Iic k, h (σ j) = ∑ i ∈ I, h i := by
      symm
      exact Finset.sum_image (f := h) (fun a _ b _ hab => σ.injective hab)
    rw [hI_sum]
    refine (h_cond I).trans_eq ?_
    rw [← hI_h]
    have h_eq_int : (fun ω => min (S ω) (∑ j ∈ Finset.Iic k, h (σ j))) =
        fun ω => ∑ j ∈ Finset.Iic k, h (σ j) * fPerm h α σ (σ j) (S ω) := by
      ext ω
      exact (fPerm_Iic_sum h α hh σ (S ω) (hS_range ω).1 k).symm
    rw [h_eq_int, integral_finsetSum (Finset.Iic k) fun j _ => (hf_intble σ (σ j)).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    rfl
  linarith [h_sep', h_c'_le]

end OMA.P_mo_377561

open OMA.P_mo_377561 in
theorem OMA.solution : type_of% @OMA.S_mo_377561.main := by
  intro Ω _ μ _ n h α hh_nonneg hh_sum hα S hS_meas hS_range
  constructor
  · rintro ⟨X, hX_meas, hX_range, hX_sum, hX_int⟩
    exact necessity_dir μ hh_nonneg hS_meas hS_range X hX_meas hX_range hX_sum hX_int
  · rintro ⟨hS_mean, h_cond⟩
    have h_mem := alpha_mem_convexHull_vPerm μ h α hh_nonneg hh_sum hα S hS_meas hS_range
      hS_mean h_cond
    rw [convexHull_range_eq_exists_affineCombination] at h_mem
    obtain ⟨s, w, hw_nonneg, hw_sum, hw_eq⟩ := h_mem
    refine ⟨fun i ω => ∑ σ ∈ s, w σ * fPerm h α σ i (S ω), ?_, ?_, ?_, ?_⟩
    · intro i
      exact Finset.measurable_sum s fun σ _ =>
        measurable_const.mul ((fPerm_continuous h α σ i).measurable.comp hS_meas)
    · intro i ω
      constructor
      · refine Finset.sum_nonneg fun σ hσ =>
          mul_nonneg (hw_nonneg σ hσ) (fPerm_mem_Icc h α hα σ i (S ω)).1
      · calc ∑ σ ∈ s, w σ * fPerm h α σ i (S ω)
            ≤ ∑ σ ∈ s, w σ * 1 := Finset.sum_le_sum fun σ hσ =>
              mul_le_mul_of_nonneg_left (fPerm_mem_Icc h α hα σ i (S ω)).2 (hw_nonneg σ hσ)
          _ = 1 := by simp [hw_sum]
    · intro ω
      calc ∑ i, h i * ∑ σ ∈ s, w σ * fPerm h α σ i (S ω)
          = ∑ i, ∑ σ ∈ s, w σ * (h i * fPerm h α σ i (S ω)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => by ring
        _ = ∑ σ ∈ s, w σ * ∑ i, h i * fPerm h α σ i (S ω) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ σ ∈ s, w σ * S ω := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [fPerm_sum_eq h α hh_nonneg hh_sum σ (S ω) (hS_range ω)]
        _ = S ω := by rw [← Finset.sum_mul, hw_sum, one_mul]
    · intro i
      have hf_intble : ∀ σ : Equiv.Perm (Fin n),
          Integrable (fun ω => w σ * fPerm h α σ i (S ω)) μ := fun σ =>
        (integrable_of_mem_Icc μ ((fPerm_continuous h α σ i).measurable.comp hS_meas)
          fun ω => fPerm_mem_Icc h α hα σ i (S ω)).const_mul (w σ)
      rw [integral_finsetSum s fun σ _ => hf_intble σ]
      have h_eq_int : ∑ σ ∈ s, ∫ ω, w σ * fPerm h α σ i (S ω) ∂μ =
          ∑ σ ∈ s, w σ * vPerm μ h α S σ i := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [integral_const_mul]
        rfl
      rw [h_eq_int]
      have h_aff := congr_fun hw_eq i
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at h_aff
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h_aff

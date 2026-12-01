import OMAStatements.S_mo_209086
import Mathlib

open OMA.S_mo_209086 MeasureTheory

private noncomputable def integrand (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  Real.exp (- ∑ i : Fin N, (x i) ^ 2) *
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j|

private noncomputable def center (N : ℕ) (k : Fin N) : ℝ :=
  (2 * (k : ℝ) + 1 - (N : ℝ)) / 2

private noncomputable def reducedIntegrand (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  Real.exp (- ∑ k : Fin N, (x k - center N k) ^ 2) *
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (1 - Real.exp (- 2 * (x j - x i)))

private def weylChamber (N : ℕ) : Set (Fin N → ℝ) :=
  {x | StrictMono x}

private def permChamber (N : ℕ) (σ : Equiv.Perm (Fin N)) : Set (Fin N → ℝ) :=
  {x | StrictMono (x ∘ σ)}

private lemma integrand_nonneg (N : ℕ) (x : Fin N → ℝ) : 0 ≤ integrand N x := by
  unfold integrand
  refine mul_nonneg (Real.exp_pos _).le ?_
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
  exact Real.sinh_nonneg_iff.mpr (abs_nonneg _)

private lemma sinh_le_half_exp (t : ℝ) : Real.sinh t ≤ Real.exp t / 2 := by
  rw [Real.sinh_eq]
  linarith [Real.exp_pos (-t)]

private lemma sum_Ioi_add (N : ℕ) (g : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (g i + g j) =
      ∑ k : Fin N, ((N - 1 : ℕ) : ℝ) * g k := by
  have hswap :
      ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, g j =
        ∑ j : Fin N, ∑ i ∈ Finset.Iio j, g j := by
    calc ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, g j
        = ∑ i : Fin N, ∑ j : Fin N, if i < j then g j else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext j
          simp
      _ = ∑ j : Fin N, ∑ i : Fin N, if i < j then g j else 0 := Finset.sum_comm
      _ = ∑ j : Fin N, ∑ i ∈ Finset.Iio j, g j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp
  have hsplit :
      ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (g i + g j) =
        (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, g i) +
        (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, g j) := by
    simp_rw [Finset.sum_add_distrib]
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Fin.card_Ioi, Fin.card_Iio]
  have hk : k.1 < N := k.2
  have hcast : ((N - 1 - k.1 : ℕ) : ℝ) + (k.1 : ℝ) = ((N - 1 : ℕ) : ℝ) := by
    norm_cast
    omega
  rw [← add_mul, hcast]

private lemma integrable_integrand (N : ℕ) : Integrable (integrand N) volume := by
  have hcont : Continuous (integrand N) := by
    unfold integrand
    fun_prop
  let M : (Fin N → ℝ) → ℝ :=
    fun x => ∏ k : Fin N, (Real.exp (((N : ℝ) ^ 2) / 2) * Real.exp (-(1 / 2 : ℝ) * (x k) ^ 2))
  have hM : Integrable M volume := by
    change Integrable (fun x : Fin N → ℝ =>
      ∏ k : Fin N, (Real.exp (((N : ℝ) ^ 2) / 2) * Real.exp (-(1 / 2 : ℝ) * (x k) ^ 2)))
      (Measure.pi fun _ : Fin N => (volume : Measure ℝ))
    exact Integrable.fintype_prod (𝕜 := ℝ)
      (f := fun (_ : Fin N) (t : ℝ) => Real.exp (((N : ℝ) ^ 2) / 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
      (μ := fun _ : Fin N => (volume : Measure ℝ))
      fun _ => (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  refine hM.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (integrand_nonneg N x)]
  unfold integrand
  have hprod_le :
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j| ≤
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.exp (|x i| + |x j|) := by
    refine Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ =>
      Real.sinh_nonneg_iff.mpr (abs_nonneg _)) fun i _ => ?_
    refine Finset.prod_le_prod (fun j _ => Real.sinh_nonneg_iff.mpr (abs_nonneg _)) fun j _ => ?_
    calc Real.sinh |x i - x j|
        ≤ Real.exp |x i - x j| / 2 := sinh_le_half_exp _
      _ ≤ Real.exp |x i - x j| := by linarith [Real.exp_pos |x i - x j|]
      _ ≤ Real.exp (|x i| + |x j|) := Real.exp_le_exp.mpr (abs_sub (x i) (x j))
  have hprod_eq :
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.exp (|x i| + |x j|) =
        Real.exp (∑ k : Fin N, ((N - 1 : ℕ) : ℝ) * |x k|) := by
    simp_rw [← Real.exp_sum]
    rw [sum_Ioi_add]
  have hbound :
      Real.exp (- ∑ i : Fin N, (x i) ^ 2) * Real.exp (∑ k : Fin N, ((N - 1 : ℕ) : ℝ) * |x k|) ≤
        M x := by
    rw [← Real.exp_add]
    have hMeq :
        M x = Real.exp (∑ k : Fin N, ((N : ℝ) ^ 2 / 2 + -(1 / 2 : ℝ) * (x k) ^ 2)) := by
      simp only [M, ← Real.exp_add, ← Real.exp_sum]
    rw [hMeq]
    refine Real.exp_le_exp.mpr ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hN : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have h1 : ((N - 1 : ℕ) : ℝ) * |x k| ≤ (N : ℝ) * |x k| :=
      mul_le_mul_of_nonneg_right hN (abs_nonneg _)
    have hsq : 0 ≤ (|x k| - (N : ℝ)) ^ 2 := sq_nonneg _
    have habs_sq : |x k| ^ 2 = (x k) ^ 2 := sq_abs (x k)
    nlinarith
  calc Real.exp (- ∑ i : Fin N, (x i) ^ 2) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j|
      ≤ Real.exp (- ∑ i : Fin N, (x i) ^ 2) *
        Real.exp (∑ k : Fin N, ((N - 1 : ℕ) : ℝ) * |x k|) := by
        rw [← hprod_eq]
        exact mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ ≤ M x := hbound

private lemma prod_Ioi_eq_prod_filter {N : ℕ} (f : Fin N → Fin N → ℝ) :
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i j =
      ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2), f p.1 p.2 := by
  have h1 :
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i j =
        ∏ i : Fin N, ∏ j : Fin N, if i < j then f i j else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  rw [h1, ← Finset.prod_product', Finset.prod_filter]
  rfl

private lemma integrand_comp_perm (N : ℕ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    integrand N (x ∘ σ) = integrand N x := by
  unfold integrand
  congr 1
  · congr 1
    congr 1
    exact Equiv.sum_comp σ (fun i => (x i) ^ 2)
  · rw [prod_Ioi_eq_prod_filter, prod_Ioi_eq_prod_filter]
    refine Finset.prod_bij
      (fun p _ => (min (σ p.1) (σ p.2), max (σ p.1) (σ p.2))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hne : σ p.1 ≠ σ p.2 := fun h => ne_of_lt hp (σ.injective h)
      exact lt_of_le_of_ne (min_le_max) (by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact hne
        · rw [min_eq_right h.le, max_eq_left h.le]; exact hne.symm)
    · intro p hp q hq heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      simp only [Prod.mk.injEq] at heq
      rcases le_total (σ p.1) (σ p.2) with hp1 | hp1 <;>
        rcases le_total (σ q.1) (σ q.2) with hq1 | hq1
      · rw [min_eq_left hp1, max_eq_right hp1, min_eq_left hq1, max_eq_right hq1] at heq
        exact Prod.ext (σ.injective heq.1) (σ.injective heq.2)
      · rw [min_eq_left hp1, max_eq_right hp1, min_eq_right hq1, max_eq_left hq1] at heq
        have h1 : p.1 = q.2 := σ.injective heq.1
        have h2 : p.2 = q.1 := σ.injective heq.2
        omega
      · rw [min_eq_right hp1, max_eq_left hp1, min_eq_left hq1, max_eq_right hq1] at heq
        have h1 : p.2 = q.1 := σ.injective heq.1
        have h2 : p.1 = q.2 := σ.injective heq.2
        omega
      · rw [min_eq_right hp1, max_eq_left hp1, min_eq_right hq1, max_eq_left hq1] at heq
        exact Prod.ext (σ.injective heq.2) (σ.injective heq.1)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(min (σ.symm q.1) (σ.symm q.2), max (σ.symm q.1) (σ.symm q.2)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : σ.symm q.1 ≠ σ.symm q.2 := fun h => ne_of_lt hq (σ.symm.injective h)
        rcases lt_or_gt_of_ne hne with h | h
        · rwa [min_eq_left h.le, max_eq_right h.le]
        · rwa [min_eq_right h.le, max_eq_left h.le]
      · rcases le_total (σ.symm q.1) (σ.symm q.2) with h | h
        · rw [min_eq_left h, max_eq_right h, σ.apply_symm_apply, σ.apply_symm_apply,
            min_eq_left hq.le, max_eq_right hq.le]
        · rw [min_eq_right h, max_eq_left h, σ.apply_symm_apply, σ.apply_symm_apply,
            min_eq_right hq.le, max_eq_left hq.le]
    · intro p _
      simp only [Function.comp_apply]
      rcases le_total (σ p.1) (σ p.2) with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, abs_sub_comm]

private lemma measurableSet_permChamber (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    MeasurableSet (permChamber N σ) := by
  have heq :
      permChamber N σ =
        ⋂ (p : Fin N × Fin N), ⋂ (_ : p.1 < p.2), {x : Fin N → ℝ | x (σ p.1) < x (σ p.2)} := by
    ext x
    simp [permChamber, StrictMono]
  rw [heq]
  refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ => ?_
  exact isOpen_lt (continuous_apply (σ p.1)) (continuous_apply (σ p.2)) |>.measurableSet

private lemma pairwiseDisjoint_permChamber (N : ℕ) :
    Set.Pairwise (Set.univ : Set (Equiv.Perm (Fin N))) (Function.onFun Disjoint (permChamber N)) := by
  intro σ _ τ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hσ hτ
  apply hne
  have hmono : StrictMono (σ.symm ∘ τ) := by
    intro i j hij
    have h1 : x (τ i) < x (τ j) := hτ hij
    have h2 : (x ∘ σ) (σ.symm (τ i)) < (x ∘ σ) (σ.symm (τ j)) := by
      simpa using h1
    exact hσ.lt_iff_lt.mp h2
  have hid : σ.symm ∘ τ = id := le_antisymm hmono.le_id hmono.id_le
  refine Equiv.ext fun i => ?_
  have := congrFun hid i
  simp only [Function.comp_apply, id_eq] at this
  exact (σ.symm_apply_eq.mp this).symm

private lemma selbergIntegral_eq_factorial_mul (N : ℕ) :
    selbergIntegral N = (Nat.factorial N : ℝ) * ∫ x in weylChamber N, integrand N x := by
  have hint : Integrable (integrand N) volume := integrable_integrand N
  change ∫ x : Fin N → ℝ, integrand N x = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), permChamber N σ)]
  · rw [integral_biUnion_finset Finset.univ
      (fun σ _ => measurableSet_permChamber N σ)
      (by simpa using pairwiseDisjoint_permChamber N)
      (fun σ _ => hint.integrableOn)]
    have hperm : ∀ σ : Equiv.Perm (Fin N),
        ∫ x in permChamber N σ, integrand N x = ∫ x in weylChamber N, integrand N x := by
      intro σ
      let e : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm
      have hmp : MeasurePreserving e volume volume :=
        MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
      have hpre : e ⁻¹' weylChamber N = permChamber N σ := by
        ext x
        simp only [Set.mem_preimage, weylChamber, permChamber, Set.mem_ofPred_eq]
        have heq : (e x : Fin N → ℝ) = x ∘ σ := by
          ext i
          simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
        rw [heq]
      have hfun : ∀ x, integrand N (e x) = integrand N x := by
        intro x
        have heq : (e x : Fin N → ℝ) = x ∘ σ := by
          ext i
          simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
        rw [heq]
        exact integrand_comp_perm N σ x
      have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding (integrand N) (weylChamber N)
      rw [hpre] at h1
      simp_rw [hfun] at h1
      exact h1
    simp_rw [hperm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · intro x hx
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, not_exists] at hx
    have hnotinj : ¬ Function.Injective x := by
      intro hinj
      have hsm : StrictMono (x ∘ Tuple.sort x) :=
        (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp (Tuple.sort x).injective)
      exact hx (Tuple.sort x) hsm
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hxy, hne⟩ := hnotinj
    have hprod0 : ∏ a : Fin N, ∏ b ∈ Finset.Ioi a, Real.sinh |x a - x b| = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) ?_
        rw [hxy, sub_self, abs_zero, Real.sinh_zero]
      · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) ?_
        rw [hxy, sub_self, abs_zero, Real.sinh_zero]
    unfold integrand
    rw [hprod0, mul_zero]

private lemma sum_Ioi_sub (N : ℕ) (x : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x j - x i) =
      ∑ k : Fin N, 2 * center N k * x k := by
  have hswap :
      ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, x j =
        ∑ j : Fin N, ∑ i ∈ Finset.Iio j, x j := by
    calc ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, x j
        = ∑ i : Fin N, ∑ j : Fin N, if i < j then x j else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext j; simp
      _ = ∑ j : Fin N, ∑ i : Fin N, if i < j then x j else 0 := Finset.sum_comm
      _ = ∑ j : Fin N, ∑ i ∈ Finset.Iio j, x j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext i; simp
  simp_rw [Finset.sum_sub_distrib]
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Fin.card_Iio, Fin.card_Ioi, center]
  have hk : k.1 < N := k.2
  have hcast : ((N - 1 - k.1 : ℕ) : ℝ) = (N : ℝ) - 1 - (k.1 : ℝ) := by
    rw [Nat.cast_sub (by omega : k.1 ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N)]
    simp
  rw [hcast]
  ring

private lemma sum_range_linear (N : ℕ) :
    ∑ k ∈ Finset.range N, (2 * (k : ℝ) + 1 - (N : ℝ)) = 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep :
        ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1 - ((n + 1 : ℕ) : ℝ)) =
          (∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1 - (n : ℝ))) - (n : ℝ) := by
      have : ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1 - ((n + 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range n, ((2 * (k : ℝ) + 1 - (n : ℝ)) - 1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hstep, ih]
    push_cast
    ring

private lemma sum_center_sq (N : ℕ) :
    ∑ k : Fin N, (center N k) ^ 2 = (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 := by
  have hrange :
      ∑ k ∈ Finset.range N, (2 * (k : ℝ) + 1 - (N : ℝ)) ^ 2 =
        (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 3 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep :
          ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1 - ((n + 1 : ℕ) : ℝ)) ^ 2 =
            (∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1 - (n : ℝ)) ^ 2) -
              2 * (∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1 - (n : ℝ))) + (n : ℝ) := by
        have h1 :
            ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1 - ((n + 1 : ℕ) : ℝ)) ^ 2 =
              ∑ k ∈ Finset.range n,
                ((2 * (k : ℝ) + 1 - (n : ℝ)) ^ 2 - 2 * (2 * (k : ℝ) + 1 - (n : ℝ)) + 1) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          push_cast; ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hstep, ih, sum_range_linear n]
      push_cast
      ring
  have hfin :
      ∑ k : Fin N, (center N k) ^ 2 =
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range N, (2 * (k : ℝ) + 1 - (N : ℝ)) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => (2 * (k : ℝ) + 1 - (N : ℝ)) ^ 2) N,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold center
    ring
  rw [hfin, hrange]
  ring

private lemma card_Ioi_sum_cast (N : ℕ) :
    (∑ i : Fin N, (Finset.Ioi i).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have hnat : ∑ i : Fin N, (Finset.Ioi i).card = N * (N - 1) / 2 := by
    have h1 : ∑ i : Fin N, (Finset.Ioi i).card = ∑ k ∈ Finset.range N, (N - 1 - k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => N - 1 - k) N]
      refine Finset.sum_congr rfl fun k _ => Fin.card_Ioi k
    rw [h1]
    clear h1
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, add_zero]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel] at ih
        have hstep :
            ∑ k ∈ Finset.range (m + 1), (m + 1 - k) =
              (∑ k ∈ Finset.range (m + 1), (m - k)) + (m + 1) := by
          have : ∑ k ∈ Finset.range (m + 1), (m + 1 - k) =
              ∑ k ∈ Finset.range (m + 1), ((m - k) + 1) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range] at hk
            omega
          rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            mul_one]
        rw [hstep, ih]
        have h2 : (m + 1) * m / 2 + (m + 1) = ((m + 1) * m + 2 * (m + 1)) / 2 := by
          omega
        rw [h2]
        congr 1
        ring
  have hcast : (∑ i : Fin N, (Finset.Ioi i).card : ℝ) = ((N * (N - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hcast]
  cases N with
  | zero => simp
  | succ m =>
    have hdiv : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨(m + 1) * r, by rw [hr]; ring⟩
      · exact ⟨(r + 1) * m, by rw [hr]; ring⟩
    rw [Nat.add_sub_cancel, Nat.cast_div hdiv (by norm_num)]
    push_cast
    ring

private lemma integrand_eq_on_weylChamber (N : ℕ) {x : Fin N → ℝ} (hx : x ∈ weylChamber N) :
    integrand N x =
      (1 / 2 : ℝ) ^ (∑ i : Fin N, (Finset.Ioi i).card) *
        Real.exp ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12) *
        reducedIntegrand N x := by
  unfold integrand reducedIntegrand
  have hprod :
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j| =
        (1 / 2 : ℝ) ^ (∑ i : Fin N, (Finset.Ioi i).card) *
          Real.exp (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x j - x i)) *
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (1 - Real.exp (-2 * (x j - x i))) := by
    have hterm : ∀ i : Fin N, ∀ j ∈ Finset.Ioi i,
        Real.sinh |x i - x j| =
          (1 / 2 : ℝ) * Real.exp (x j - x i) * (1 - Real.exp (-2 * (x j - x i))) := by
      intro i j hj
      have hlt : x i < x j := hx (Finset.mem_Ioi.mp hj)
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, Real.sinh_eq]
      have hexp : Real.exp (x j - x i) * Real.exp (-2 * (x j - x i)) = Real.exp (-(x j - x i)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linarith
    have h1 :
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sinh |x i - x j| =
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
            ((1 / 2 : ℝ) * Real.exp (x j - x i) * (1 - Real.exp (-2 * (x j - x i)))) :=
      Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => hterm i j hj
    rw [h1]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  have hsq :
      - ∑ i : Fin N, (x i) ^ 2 + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x j - x i) =
        (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 + - ∑ k : Fin N, (x k - center N k) ^ 2 := by
    rw [sum_Ioi_sub, ← sum_center_sq]
    have hsum :
        ∑ k : Fin N, (x k - center N k) ^ 2 =
          (∑ k : Fin N, (x k) ^ 2) - (∑ k : Fin N, 2 * center N k * x k) +
            (∑ k : Fin N, (center N k) ^ 2) := by
      have : ∑ k : Fin N, (x k - center N k) ^ 2 =
          ∑ k : Fin N, ((x k) ^ 2 - 2 * center N k * x k + (center N k) ^ 2) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  calc Real.exp (- ∑ i : Fin N, (x i) ^ 2) *
        ((1 / 2 : ℝ) ^ (∑ i : Fin N, (Finset.Ioi i).card) *
          Real.exp (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x j - x i)) *
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (1 - Real.exp (-2 * (x j - x i))))
      = (1 / 2 : ℝ) ^ (∑ i : Fin N, (Finset.Ioi i).card) *
          (Real.exp (- ∑ i : Fin N, (x i) ^ 2) *
            Real.exp (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x j - x i))) *
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (1 - Real.exp (-2 * (x j - x i))) := by ring
    _ = (1 / 2 : ℝ) ^ (∑ i : Fin N, (Finset.Ioi i).card) *
          Real.exp ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12) *
          (Real.exp (- ∑ k : Fin N, (x k - center N k) ^ 2) *
            ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (1 - Real.exp (-2 * (x j - x i)))) := by
        rw [← Real.exp_add, hsq, Real.exp_add]
        ring

private lemma reducedIntegrand_nonneg_on_weyl (N : ℕ) {x : Fin N → ℝ} (hx : x ∈ weylChamber N) :
    0 ≤ reducedIntegrand N x := by
  unfold reducedIntegrand
  refine mul_nonneg (Real.exp_pos _).le ?_
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj => ?_
  have hlt : x i < x j := hx (Finset.mem_Ioi.mp hj)
  have hle : Real.exp (-2 * (x j - x i)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  linarith

private lemma reducedIntegrand_le_gauss (N : ℕ) {x : Fin N → ℝ} (hx : x ∈ weylChamber N) :
    reducedIntegrand N x ≤ ∏ k : Fin N, Real.exp (- (x k - center N k) ^ 2) := by
  unfold reducedIntegrand
  rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  have hprod_le : ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (1 - Real.exp (-2 * (x j - x i))) ≤ 1 := by
    refine Finset.prod_le_one (fun i _ => Finset.prod_nonneg fun j hj => ?_) fun i _ => ?_
    · have hlt : x i < x j := hx (Finset.mem_Ioi.mp hj)
      linarith [Real.exp_le_one_iff.mpr (show -2 * (x j - x i) ≤ 0 by linarith)]
    · refine Finset.prod_le_one (fun j hj => ?_) fun j _ => ?_
      · have hlt : x i < x j := hx (Finset.mem_Ioi.mp hj)
        linarith [Real.exp_le_one_iff.mpr (show -2 * (x j - x i) ≤ 0 by linarith)]
      · linarith [Real.exp_pos (-2 * (x j - x i))]
  calc Real.exp (∑ k : Fin N, - (x k - center N k) ^ 2) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (1 - Real.exp (-2 * (x j - x i)))
      ≤ Real.exp (∑ k : Fin N, - (x k - center N k) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ = Real.exp (∑ k : Fin N, - (x k - center N k) ^ 2) := mul_one _

private lemma integral_reduced_upper (N : ℕ) :
    ∫ x in weylChamber N, reducedIntegrand N x ≤ (√Real.pi) ^ N := by
  let G : (Fin N → ℝ) → ℝ := fun x => ∏ k : Fin N, Real.exp (- (x k - center N k) ^ 2)
  have hG_int : Integrable G volume := by
    change Integrable (fun x : Fin N → ℝ => ∏ k : Fin N, Real.exp (- (x k - center N k) ^ 2))
      (Measure.pi fun _ : Fin N => (volume : Measure ℝ))
    refine Integrable.fintype_prod (𝕜 := ℝ)
      (f := fun (k : Fin N) (t : ℝ) => Real.exp (- (t - center N k) ^ 2))
      (μ := fun _ : Fin N => (volume : Measure ℝ)) fun k => ?_
    have h1 : Integrable (fun t : ℝ => Real.exp (- 1 * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    simpa [neg_one_mul] using h1.comp_sub_right (center N k)
  have hR_int : IntegrableOn (reducedIntegrand N) (weylChamber N) volume := by
    have hcont : Continuous (reducedIntegrand N) := by
      unfold reducedIntegrand; fun_prop
    refine hG_int.integrableOn.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_permChamber N 1)] with x hx
    rw [Real.norm_of_nonneg (reducedIntegrand_nonneg_on_weyl N hx)]
    exact reducedIntegrand_le_gauss N hx
  have h1 : ∫ x in weylChamber N, reducedIntegrand N x ≤ ∫ x in weylChamber N, G x := by
    refine setIntegral_mono_on hR_int hG_int.integrableOn (measurableSet_permChamber N 1) ?_
    intro x hx
    exact reducedIntegrand_le_gauss N hx
  have h2 : ∫ x in weylChamber N, G x ≤ ∫ x : Fin N → ℝ, G x := by
    refine setIntegral_le_integral hG_int (Filter.Eventually.of_forall fun x => ?_)
    exact Finset.prod_nonneg fun k _ => (Real.exp_pos _).le
  have h3 : ∫ x : Fin N → ℝ, G x = (√Real.pi) ^ N := by
    simp only [G]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (E := fun _ : Fin N => ℝ)
      (f := fun (k : Fin N) (t : ℝ) => Real.exp (- (t - center N k) ^ 2))]
    have hk : ∀ k : Fin N, ∫ t : ℝ, Real.exp (- (t - center N k) ^ 2) = √Real.pi := by
      intro k
      rw [MeasureTheory.integral_sub_right_eq_self (fun t : ℝ => Real.exp (- t ^ 2)) (center N k)]
      simpa using integral_gaussian (1 : ℝ)
    simp_rw [hk]
    simp
  linarith

private lemma one_sub_ge_exp_neg_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by
    linarith [Real.add_one_le_exp (2 * u)]
  have h2 : 1 ≤ (1 + 2 * u) * (1 - u) := by nlinarith
  have h3 : 1 ≤ Real.exp (2 * u) * (1 - u) := by
    calc (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := h2
      _ ≤ Real.exp (2 * u) * (1 - u) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 : Real.exp (-2 * u) * Real.exp (2 * u) = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith [Real.exp_pos (-2 * u)]

private lemma sum_geom_exp_le_one (m : ℕ) :
    ∑ d ∈ Finset.range m, Real.exp (-(2 * ((d : ℝ) + 1) - 1)) ≤ 1 := by
  have hle : ∀ d ∈ Finset.range m,
      Real.exp (-(2 * ((d : ℝ) + 1) - 1)) ≤ (1 / 2 : ℝ) ^ (d + 1) := by
    intro d _
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp2
    have hpow : Real.exp (-((d + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ (d + 1) := by
      have : Real.exp (-((d + 1 : ℕ) : ℝ)) = (Real.exp (-1)) ^ (d + 1) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [this]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hinv (d + 1)
    have harg : -(2 * ((d : ℝ) + 1) - 1) ≤ -((d + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact le_trans (Real.exp_le_exp.mpr harg) hpow
  calc ∑ d ∈ Finset.range m, Real.exp (-(2 * ((d : ℝ) + 1) - 1))
      ≤ ∑ d ∈ Finset.range m, (1 / 2 : ℝ) ^ (d + 1) := Finset.sum_le_sum hle
    _ = (1 / 2 : ℝ) * ∑ d ∈ Finset.range m, (1 / 2 : ℝ) ^ d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
    _ = 1 - (1 / 2 : ℝ) ^ m := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        ring
    _ ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]

private lemma integral_reduced_lower (N : ℕ) :
    (1 / 2 : ℝ) ^ N * Real.exp (- (33 / 16 : ℝ) * (N : ℝ)) ≤
      ∫ x in weylChamber N, reducedIntegrand N x := by
  let a : Fin N → ℝ := fun k => center N k - 1 / 4
  let b : Fin N → ℝ := fun k => center N k + 1 / 4
  let B : Set (Fin N → ℝ) := Set.Icc a b
  have hab : a ≤ b := fun k => by simp only [a, b]; linarith
  have hB_sub : B ⊆ weylChamber N := by
    intro x hx i j hij
    have hxi : x i ≤ center N i + 1 / 4 := hx.2 i
    have hxj : center N j - 1 / 4 ≤ x j := hx.1 j
    have hij_r : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    simp only [center] at hxi hxj
    linarith
  have hB_meas : MeasurableSet B := measurableSet_Icc
  have hG_int : Integrable (fun x : Fin N → ℝ => ∏ k : Fin N, Real.exp (- (x k - center N k) ^ 2))
      volume := by
    change Integrable (fun x : Fin N → ℝ => ∏ k : Fin N, Real.exp (- (x k - center N k) ^ 2))
      (Measure.pi fun _ : Fin N => (volume : Measure ℝ))
    refine Integrable.fintype_prod (𝕜 := ℝ)
      (f := fun (k : Fin N) (t : ℝ) => Real.exp (- (t - center N k) ^ 2))
      (μ := fun _ : Fin N => (volume : Measure ℝ)) fun k => ?_
    have h1 : Integrable (fun t : ℝ => Real.exp (- 1 * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    simpa [neg_one_mul] using h1.comp_sub_right (center N k)
  have hR_int : IntegrableOn (reducedIntegrand N) (weylChamber N) volume := by
    have hcont : Continuous (reducedIntegrand N) := by
      unfold reducedIntegrand; fun_prop
    refine hG_int.integrableOn.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_permChamber N 1)] with x hx
    rw [Real.norm_of_nonneg (reducedIntegrand_nonneg_on_weyl N hx)]
    exact reducedIntegrand_le_gauss N hx
  have hB_vol : (volume B).toReal = (1 / 2 : ℝ) ^ N := by
    simp only [B]
    rw [Real.volume_Icc_pi_toReal hab]
    have hba : ∀ k : Fin N, b k - a k = 1 / 2 := fun k => by simp only [a, b]; ring
    simp_rw [hba]
    simp
  have hB_fin : volume B < ⊤ := by
    simp only [B]
    rw [Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  have hpt : ∀ x ∈ B, Real.exp (- (33 / 16 : ℝ) * (N : ℝ)) ≤ reducedIntegrand N x := by
    intro x hx
    unfold reducedIntegrand
    have hgauss : Real.exp (- (N : ℝ) / 16) ≤ Real.exp (- ∑ k : Fin N, (x k - center N k) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsum : ∑ k : Fin N, (x k - center N k) ^ 2 ≤ ∑ _k : Fin N, (1 / 16 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hlo : center N k - 1 / 4 ≤ x k := hx.1 k
        have hhi : x k ≤ center N k + 1 / 4 := hx.2 k
        nlinarith
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith
    have hprod :
        Real.exp (- 2 * (N : ℝ)) ≤
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (1 - Real.exp (-2 * (x j - x i))) := by
      have hterm : ∀ i : Fin N, ∀ j ∈ Finset.Ioi i,
          Real.exp (-2 * Real.exp (-(2 * ((j : ℝ) - (i : ℝ)) - 1))) ≤
            1 - Real.exp (-2 * (x j - x i)) := by
        intro i j hj
        have hij : i < j := Finset.mem_Ioi.mp hj
        have hij_r : (1 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
          have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
          linarith
        have hxi : x i ≤ center N i + 1 / 4 := hx.2 i
        have hxj : center N j - 1 / 4 ≤ x j := hx.1 j
        have hdiff : (j : ℝ) - (i : ℝ) - 1 / 2 ≤ x j - x i := by
          simp only [center] at hxi hxj; linarith
        have hu1 : Real.exp (-(2 * ((j : ℝ) - (i : ℝ)) - 1)) ≤ 1 / 2 := by
          have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hinv : Real.exp (-1) ≤ 1 / 2 := by
            rw [Real.exp_neg, inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num) hexp2
          exact le_trans (Real.exp_le_exp.mpr (by linarith)) hinv
        have hstep1 := one_sub_ge_exp_neg_two_mul (Real.exp_pos _).le hu1
        have hstep2 : Real.exp (-2 * (x j - x i)) ≤ Real.exp (-(2 * ((j : ℝ) - (i : ℝ)) - 1)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hprod1 :
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
            Real.exp (-2 * Real.exp (-(2 * ((j : ℝ) - (i : ℝ)) - 1))) ≤
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (1 - Real.exp (-2 * (x j - x i))) := by
        refine Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)
          fun i _ => Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le) fun j hj => hterm i j hj
      refine le_trans ?_ hprod1
      simp_rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hsum_le :
          ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, Real.exp (-(2 * ((j : ℝ) - (i : ℝ)) - 1)) ≤ (N : ℝ) := by
        have hi : ∀ i : Fin N,
            ∑ j ∈ Finset.Ioi i, Real.exp (-(2 * ((j : ℝ) - (i : ℝ)) - 1)) ≤ 1 := by
          intro i
          have hbij :
              ∑ j ∈ Finset.Ioi i, Real.exp (-(2 * ((j : ℝ) - (i : ℝ)) - 1)) =
                ∑ d ∈ Finset.range (N - 1 - i.1), Real.exp (-(2 * ((d : ℝ) + 1) - 1)) := by
            refine Finset.sum_bij (fun j _ => j.1 - i.1 - 1) ?_ ?_ ?_ ?_
            · intro j hj
              rw [Finset.mem_Ioi] at hj
              rw [Finset.mem_range]
              omega
            · intro j₁ hj₁ j₂ hj₂ heq
              rw [Finset.mem_Ioi] at hj₁ hj₂
              ext
              omega
            · intro d hd
              rw [Finset.mem_range] at hd
              refine ⟨⟨i.1 + d + 1, by omega⟩, ?_, by simp; omega⟩
              rw [Finset.mem_Ioi]
              exact Fin.mk_lt_mk.mpr (by omega)
            · intro j hj
              rw [Finset.mem_Ioi] at hj
              congr 2
              have h1 : (j.1 - i.1 - 1 : ℕ) + 1 = j.1 - i.1 := by omega
              have h2 : ((j.1 - i.1 - 1 : ℕ) : ℝ) + 1 = (j.1 : ℝ) - (i.1 : ℝ) := by
                have h3 : ((j.1 - i.1 : ℕ) : ℝ) = (j.1 : ℝ) - (i.1 : ℝ) :=
                  Nat.cast_sub (le_of_lt hj)
                rw [← h3]
                exact_mod_cast h1
              rw [h2]
          rw [hbij]
          exact sum_geom_exp_le_one (N - 1 - i.1)
        calc ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, Real.exp (-(2 * ((j : ℝ) - (i : ℝ)) - 1))
            ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hi i
          _ = (N : ℝ) := by simp
      have hmul :
          ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (-2 * Real.exp (-(2 * ((j : ℝ) - (i : ℝ)) - 1))) =
            -2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, Real.exp (-(2 * ((j : ℝ) - (i : ℝ)) - 1)) := by
        simp_rw [← Finset.mul_sum]
      rw [hmul]
      linarith
    calc Real.exp (- (33 / 16 : ℝ) * (N : ℝ))
        = Real.exp (- (N : ℝ) / 16) * Real.exp (- 2 * (N : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (- ∑ k : Fin N, (x k - center N k) ^ 2) *
            ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (1 - Real.exp (-2 * (x j - x i))) :=
          mul_le_mul hgauss hprod (Real.exp_pos _).le (Real.exp_pos _).le
  have hmono1 :
      ∫ _x in B, Real.exp (- (33 / 16 : ℝ) * (N : ℝ)) ≤
        ∫ x in B, reducedIntegrand N x := by
    refine setIntegral_mono_on (integrableOn_const hB_fin.ne)
      (hR_int.mono_set hB_sub) hB_meas hpt
  have hmono2 :
      ∫ x in B, reducedIntegrand N x ≤ ∫ x in weylChamber N, reducedIntegrand N x := by
    refine setIntegral_mono_set hR_int ?_ (Filter.Eventually.of_forall hB_sub)
    filter_upwards [ae_restrict_mem (measurableSet_permChamber N 1)] with x hx
    exact reducedIntegrand_nonneg_on_weyl N hx
  have hconst :
      ∫ _x in B, Real.exp (- (33 / 16 : ℝ) * (N : ℝ)) =
        (1 / 2 : ℝ) ^ N * Real.exp (- (33 / 16 : ℝ) * (N : ℝ)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hB_vol]
  linarith

private lemma log_factorial_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ Real.log (Nat.factorial N : ℝ) ∧
      Real.log (Nat.factorial N : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
  constructor
  · have hsum := Real.sum_le_exp_of_nonneg hNpos.le (N + 1)
    have hterm : (N : ℝ) ^ N / (Nat.factorial N : ℝ) ≤
        ∑ k ∈ Finset.range (N + 1), (N : ℝ) ^ k / (Nat.factorial k : ℝ) := by
      refine Finset.single_le_sum (f := fun k => (N : ℝ) ^ k / (Nat.factorial k : ℝ))
        (fun k _ => ?_) (Finset.mem_range.mpr (Nat.lt_succ_self N))
      exact div_nonneg (pow_nonneg hNpos.le _) (by exact_mod_cast (Nat.factorial_pos k).le)
    have hle : (N : ℝ) ^ N ≤ Real.exp (N : ℝ) * (Nat.factorial N : ℝ) := by
      have h1 : (N : ℝ) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp (N : ℝ) := le_trans hterm hsum
      exact (div_le_iff₀ hfac_pos).mp h1
    have hlog := Real.log_le_log (pow_pos hNpos N) hle
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp] at hlog
    linarith
  · have hle : (Nat.factorial N : ℝ) ≤ (N : ℝ) ^ N := by
      exact_mod_cast Nat.factorial_le_pow N
    have hlog := Real.log_le_log hfac_pos hle
    rwa [Real.log_pow] at hlog

theorem OMA.solution : type_of% @OMA.S_mo_209086.main := by
  refine ⟨10, by norm_num, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
  let K : ℝ := (Nat.factorial N : ℝ) *
    (1 / 2 : ℝ) ^ (∑ i : Fin N, (Finset.Ioi i).card) *
    Real.exp ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12)
  have hK_pos : 0 < K := by
    refine mul_pos (mul_pos hfac_pos (pow_pos (by norm_num) _)) (Real.exp_pos _)
  have hI_eq : selbergIntegral N = K * ∫ x in weylChamber N, reducedIntegrand N x := by
    rw [selbergIntegral_eq_factorial_mul N]
    have hcongr :
        ∫ x in weylChamber N, integrand N x =
          ∫ x in weylChamber N,
            ((1 / 2 : ℝ) ^ (∑ i : Fin N, (Finset.Ioi i).card) *
              Real.exp ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12)) *
              reducedIntegrand N x := by
      refine setIntegral_congr_fun (measurableSet_permChamber N 1) fun x hx => ?_
      exact integrand_eq_on_weylChamber N hx
    rw [hcongr, integral_const_mul]
    simp only [K]
    ring
  have hlow_pos : 0 < (1 / 2 : ℝ) ^ N * Real.exp (- (33 / 16 : ℝ) * (N : ℝ)) :=
    mul_pos (pow_pos (by norm_num) N) (Real.exp_pos _)
  have hJ_low := integral_reduced_lower N
  have hJ_up := integral_reduced_upper N
  have hI_pos : 0 < selbergIntegral N := by
    rw [hI_eq]
    exact mul_pos hK_pos (lt_of_lt_of_le hlow_pos hJ_low)
  refine ⟨hI_pos, ?_⟩
  have hI_low : K * ((1 / 2 : ℝ) ^ N * Real.exp (- (33 / 16 : ℝ) * (N : ℝ))) ≤ selbergIntegral N := by
    rw [hI_eq]
    exact mul_le_mul_of_nonneg_left hJ_low hK_pos.le
  have hI_up : selbergIntegral N ≤ K * (√Real.pi) ^ N := by
    rw [hI_eq]
    exact mul_le_mul_of_nonneg_left hJ_up hK_pos.le
  have hlogK :
      Real.log K =
        Real.log (Nat.factorial N : ℝ) -
          (N : ℝ) * ((N : ℝ) - 1) / 2 * Real.log 2 +
          (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 := by
    simp only [K]
    rw [Real.log_mul (mul_pos hfac_pos (pow_pos (by norm_num) _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hfac_pos.ne' (pow_pos (by norm_num) _).ne',
      Real.log_pow, Real.log_exp, one_div, Real.log_inv, Nat.cast_sum, card_Ioi_sum_cast N]
    ring
  have hlog_low :
      Real.log K + ((N : ℝ) * (- Real.log 2 - 33 / 16)) ≤ Real.log (selbergIntegral N) := by
    have h1 := Real.log_le_log (mul_pos hK_pos hlow_pos) hI_low
    rw [Real.log_mul hK_pos.ne' hlow_pos.ne',
      Real.log_mul (pow_pos (by norm_num) N).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp, one_div, Real.log_inv] at h1
    linarith
  have hlog_up :
      Real.log (selbergIntegral N) ≤ Real.log K + (N : ℝ) * (Real.log Real.pi / 2) := by
    have h1 := Real.log_le_log hI_pos hI_up
    rw [Real.log_mul hK_pos.ne' (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) N).ne',
      Real.log_pow, Real.log_sqrt Real.pi_pos.le] at h1
    linarith
  have hfac_b := log_factorial_bounds N hN
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hlogpi_pos : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have hlogpi_lt : Real.log Real.pi < 2 := by
    rw [Real.log_lt_iff_lt_exp Real.pi_pos]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hexp : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    linarith
  rw [abs_le]
  constructor
  · have hdiff :
        Real.log (selbergIntegral N) -
          ((N : ℝ) ^ 3 / 12 - Real.log 2 / 2 * (N : ℝ) ^ 2 + (N : ℝ) * Real.log (N : ℝ)) ≥
          (Real.log (Nat.factorial N : ℝ) - (N : ℝ) * Real.log (N : ℝ)) +
            (N : ℝ) * (Real.log 2 / 2 - 1 / 12 - Real.log 2 - 33 / 16) := by
      linarith [hlog_low, hlogK]
    nlinarith
  · have hdiff :
        Real.log (selbergIntegral N) -
          ((N : ℝ) ^ 3 / 12 - Real.log 2 / 2 * (N : ℝ) ^ 2 + (N : ℝ) * Real.log (N : ℝ)) ≤
          (Real.log (Nat.factorial N : ℝ) - (N : ℝ) * Real.log (N : ℝ)) +
            (N : ℝ) * (Real.log 2 / 2 - 1 / 12 + Real.log Real.pi / 2) := by
      linarith [hlog_up, hlogK]
    nlinarith

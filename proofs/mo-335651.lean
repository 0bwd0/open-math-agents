import OMAStatements.S_mo_335651
import Mathlib

open OMA.S_mo_335651

private lemma partial_ne_zero_of_fderiv_ne_zero {n : ℕ}
    (L : (Fin n → ℝ) →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ i : Fin n, L (Pi.single i 1) ≠ 0 := by
  by_contra h
  push Not at h
  apply hL
  ext v
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := pi_eq_sum_univ' v
  rw [hv, map_sum]
  simp [map_smul, h]

private lemma exists_open_box_around {n : ℕ}
    {F : (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ⊤ F) {x : Fin n → ℝ}
    (hx : fderiv ℝ F x ≠ 0) :
    ∃ (i : Fin n) (δ : ℝ), 0 < δ ∧
      ((∀ y ∈ Metric.ball x δ, 0 < fderiv ℝ F y (Pi.single i 1)) ∨
       (∀ y ∈ Metric.ball x δ, fderiv ℝ F y (Pi.single i 1) < 0)) := by
  obtain ⟨i, hi⟩ := partial_ne_zero_of_fderiv_ne_zero (fderiv ℝ F x) hx
  have hcont : Continuous (fun y : Fin n → ℝ => fderiv ℝ F y (Pi.single i 1)) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hmem : {y : Fin n → ℝ | fderiv ℝ F y (Pi.single i 1) < 0} ∈ nhds x :=
      (isOpen_lt hcont continuous_const).mem_nhds hlt
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hmem
    exact ⟨i, δ, hδ, Or.inr fun y hy => hsub hy⟩
  · have hmem : {y : Fin n → ℝ | 0 < fderiv ℝ F y (Pi.single i 1)} ∈ nhds x :=
      (isOpen_lt continuous_const hcont).mem_nhds hgt
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hmem
    exact ⟨i, δ, hδ, Or.inl fun y hy => hsub hy⟩

private lemma hasDerivAt_update_single {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : Differentiable ℝ F) (x₀ : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (Function.update x₀ i s))
      (fderiv ℝ F (Function.update x₀ i t) (Pi.single i 1)) t := by
  have h1 : HasFDerivAt F (fderiv ℝ F (Function.update x₀ i t)) (Function.update x₀ i t) :=
    (hF (Function.update x₀ i t)).hasFDerivAt
  have h_eq : (fun s : ℝ => Function.update x₀ i s) =
      (fun s : ℝ => Function.update x₀ i 0 + s • Pi.single i (1 : ℝ)) := by
    ext s j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  have h2 : HasDerivAt (fun s : ℝ => Function.update x₀ i s) (Pi.single i 1) t := by
    rw [h_eq]
    simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add
      (Function.update x₀ i 0)
  exact h1.comp_hasDerivAt t h2

private lemma injOn_update_of_ball {n : ℕ}
    {F : (Fin n → ℝ) → ℝ} (hF : Differentiable ℝ F)
    {x : Fin n → ℝ} {i : Fin n} {δ : ℝ} (hδ : 0 < δ)
    (hsign : (∀ y ∈ Metric.ball x δ, 0 < fderiv ℝ F y (Pi.single i 1)) ∨
             (∀ y ∈ Metric.ball x δ, fderiv ℝ F y (Pi.single i 1) < 0))
    {q : ℕ} (hq : 0 < q) :
    Set.InjOn (fun a : Fin n → ℤ => Function.update a i 0)
      { a : Fin n → ℤ | F (fun j => (a j : ℝ) / q) = 0 ∧
        (fun j => (a j : ℝ) / q) ∈ Metric.ball x δ } := by
  intro a ha b hb hab
  have hdiff_ne : ∀ j : Fin n, j ≠ i → a j = b j := by
    intro j hj
    have := congrFun hab j
    simpa [Function.update_of_ne hj] using this
  let x₀ : Fin n → ℝ := fun j => (a j : ℝ) / q
  have hx₀_eq_a : Function.update x₀ i ((a i : ℝ) / q) = fun j => (a j : ℝ) / q := by
    ext j
    by_cases hj : j = i <;> simp [x₀, hj]
  have hx₀_eq_b : Function.update x₀ i ((b i : ℝ) / q) = fun j => (b j : ℝ) / q := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [x₀, Function.update_of_ne hj, hdiff_ne j hj]
  have hmem : ∀ t ∈ Set.Ioo (x i - δ) (x i + δ), Function.update x₀ i t ∈ Metric.ball x δ := by
    intro t ht
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [ht.1, ht.2]
    · have ha_ball : (fun k => (a k : ℝ) / q) ∈ Metric.ball x δ := ha.2
      rw [Metric.mem_ball, dist_pi_lt_iff hδ] at ha_ball
      simpa [x₀, Function.update_of_ne hj] using ha_ball j
  have ha_i : (a i : ℝ) / q ∈ Set.Ioo (x i - δ) (x i + δ) := by
    have ha_ball := ha.2
    rw [Metric.mem_ball, dist_pi_lt_iff hδ] at ha_ball
    have h := ha_ball i
    simp only [Real.dist_eq, abs_sub_lt_iff] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hb_i : (b i : ℝ) / q ∈ Set.Ioo (x i - δ) (x i + δ) := by
    have hb_ball := hb.2
    rw [Metric.mem_ball, dist_pi_lt_iff hδ] at hb_ball
    have h := hb_ball i
    simp only [Real.dist_eq, abs_sub_lt_iff] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  let g : ℝ → ℝ := fun t => F (Function.update x₀ i t)
  have hg_cont : ContinuousOn g (Set.Ioo (x i - δ) (x i + δ)) := by
    intro t _
    exact ((hasDerivAt_update_single F hF x₀ i t).continuousAt).continuousWithinAt
  have hg_inj : Set.InjOn g (Set.Ioo (x i - δ) (x i + δ)) := by
    rcases hsign with hpos | hneg
    · exact (strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _) hg_cont
        (fun t _ => (hasDerivAt_update_single F hF x₀ i t).hasDerivWithinAt)
        (fun t ht => hpos _ (hmem t (by simpa [isOpen_Ioo.interior_eq] using ht)))).injOn
    · exact (strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo _ _) hg_cont
        (fun t _ => (hasDerivAt_update_single F hF x₀ i t).hasDerivWithinAt)
        (fun t ht => hneg _ (hmem t (by simpa [isOpen_Ioo.interior_eq] using ht)))).injOn
  have hgab : g ((a i : ℝ) / q) = g ((b i : ℝ) / q) := by
    dsimp [g]
    rw [hx₀_eq_a, hx₀_eq_b, ha.1, hb.1]
  have heq_real : (a i : ℝ) / q = (b i : ℝ) / q := hg_inj ha_i hb_i hgab
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have heq_ai : a i = b i := by
    have : (a i : ℝ) = (b i : ℝ) := by
      calc (a i : ℝ) = ((a i : ℝ) / q) * q := by field_simp
        _ = ((b i : ℝ) / q) * q := by rw [heq_real]
        _ = (b i : ℝ) := by field_simp
    exact Int.cast_injective this
  ext j
  by_cases hj : j = i
  · subst hj; exact heq_ai
  · exact hdiff_ne j hj

private lemma ncard_ball_inter_box_le {n : ℕ} (_hn : 0 < n)
    {F : (Fin n → ℝ) → ℝ} (hF : Differentiable ℝ F)
    {u v : Fin n → ℝ} (huv : ∀ j, u j ≤ v j)
    {x : Fin n → ℝ} {i : Fin n} {δ : ℝ} (hδ : 0 < δ)
    (hsign : (∀ y ∈ Metric.ball x δ, 0 < fderiv ℝ F y (Pi.single i 1)) ∨
             (∀ y ∈ Metric.ball x δ, fderiv ℝ F y (Pi.single i 1) < 0))
    {q : ℕ} (hq : 0 < q) :
    ({ a : Fin n → ℤ | F (fun j => (a j : ℝ) / q) = 0 ∧
        (fun j => (a j : ℝ) / q) ∈ Set.pi Set.univ (fun j => Set.Icc (u j) (v j)) ∧
        (fun j => (a j : ℝ) / q) ∈ Metric.ball x δ }.ncard : ℝ) ≤
      (∏ j ∈ Finset.univ.erase i, (v j - u j + 1)) * (q : ℝ) ^ (n - 1) := by
  let S : Set (Fin n → ℤ) :=
    { a : Fin n → ℤ | F (fun j => (a j : ℝ) / q) = 0 ∧
      (fun j => (a j : ℝ) / q) ∈ Set.pi Set.univ (fun j => Set.Icc (u j) (v j)) ∧
      (fun j => (a j : ℝ) / q) ∈ Metric.ball x δ }
  let S₀ : Set (Fin n → ℤ) :=
    { a : Fin n → ℤ | F (fun j => (a j : ℝ) / q) = 0 ∧
      (fun j => (a j : ℝ) / q) ∈ Metric.ball x δ }
  let boxFin : Fin n → Finset ℤ := fun j =>
    if j = i then {0} else Finset.Icc ⌈u j * q⌉ ⌊v j * q⌋
  let T : Finset (Fin n → ℤ) := Fintype.piFinset boxFin
  have hS_sub : S ⊆ S₀ := fun a ha => ⟨ha.1, ha.2.2⟩
  have hinj : Set.InjOn (fun a : Fin n → ℤ => Function.update a i 0) S :=
    (injOn_update_of_ball hF hδ hsign hq).mono hS_sub
  have hmap : ∀ a ∈ S, Function.update a i 0 ∈ (T : Set (Fin n → ℤ)) := by
    intro a ha
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    by_cases hj : j = i
    · subst hj; simp [boxFin]
    · simp only [boxFin, if_neg hj, Function.update_of_ne hj, Finset.mem_Icc]
      have hmem := ha.2.1 j (Set.mem_univ j)
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      constructor
      · exact Int.ceil_le.mpr ((le_div_iff₀ hq_pos).mp hmem.1)
      · exact Int.le_floor.mpr ((div_le_iff₀ hq_pos).mp hmem.2)
  have hle : S.ncard ≤ T.card := by
    calc S.ncard ≤ (T : Set (Fin n → ℤ)).ncard :=
          Set.ncard_le_ncard_of_injOn _ hmap hinj (Finset.finite_toSet T)
      _ = T.card := Set.ncard_coe_finset T
  have hT_card : T.card = ∏ j : Fin n, (boxFin j).card := Fintype.card_piFinset boxFin
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hcoord : ∀ j : Fin n, j ≠ i →
      ((boxFin j).card : ℝ) ≤ (v j - u j + 1) * (q : ℝ) := by
    intro j hj
    simp only [boxFin, if_neg hj, Int.card_Icc]
    have h1 : (((⌊v j * q⌋ + 1 - ⌈u j * q⌉).toNat : ℤ) : ℝ) ≤
        max 0 ((⌊v j * q⌋ + 1 - ⌈u j * q⌉ : ℤ) : ℝ) := by
      rcases le_total 0 (⌊v j * q⌋ + 1 - ⌈u j * q⌉ : ℤ) with hz | hz
      · rw [Int.toNat_of_nonneg hz]
        exact le_max_right _ _
      · rw [Int.toNat_of_nonpos hz]
        simp
    have h2 : ((⌊v j * q⌋ + 1 - ⌈u j * q⌉ : ℤ) : ℝ) ≤ (v j - u j + 1) * (q : ℝ) := by
      push_cast
      have hf : (⌊v j * q⌋ : ℝ) ≤ v j * q := Int.floor_le _
      have hc : u j * q ≤ (⌈u j * q⌉ : ℝ) := Int.le_ceil _
      nlinarith
    have h3 : 0 ≤ (v j - u j + 1) * (q : ℝ) := by
      have : 0 ≤ v j - u j + 1 := by linarith [huv j]
      positivity
    calc ((⌊v j * q⌋ + 1 - ⌈u j * q⌉).toNat : ℝ)
        = (((⌊v j * q⌋ + 1 - ⌈u j * q⌉).toNat : ℤ) : ℝ) := by norm_cast
      _ ≤ max 0 ((⌊v j * q⌋ + 1 - ⌈u j * q⌉ : ℤ) : ℝ) := h1
      _ ≤ (v j - u j + 1) * (q : ℝ) := max_le h3 h2
  calc (S.ncard : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hle
    _ = ∏ j : Fin n, ((boxFin j).card : ℝ) := by
        rw [hT_card]; push_cast; rfl
    _ = ((boxFin i).card : ℝ) * ∏ j ∈ Finset.univ.erase i, ((boxFin j).card : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => ((boxFin j).card : ℝ)) (Finset.mem_univ i)]
    _ = ∏ j ∈ Finset.univ.erase i, ((boxFin j).card : ℝ) := by
        simp [boxFin]
    _ ≤ ∏ j ∈ Finset.univ.erase i, ((v j - u j + 1) * (q : ℝ)) := by
        apply Finset.prod_le_prod
        · intro j _; positivity
        · intro j hj
          exact hcoord j (Finset.ne_of_mem_erase hj)
    _ = (∏ j ∈ Finset.univ.erase i, (v j - u j + 1)) *
          (∏ _j ∈ Finset.univ.erase i, (q : ℝ)) := Finset.prod_mul_distrib
    _ = (∏ j ∈ Finset.univ.erase i, (v j - u j + 1)) * (q : ℝ) ^ (n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_335651.main := by
  intro n hn F hF u v huv B hreg
  let Z : Set (Fin n → ℝ) := { x ∈ B | F x = 0 }
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hZ_closed : IsClosed { x : Fin n → ℝ | F x = 0 } :=
    isClosed_eq hF.continuous continuous_const
  have hZ_compact : IsCompact Z := hB_compact.inter_right hZ_closed
  have hcover : ∀ x : Z, ∃ (i : Fin n) (δ : ℝ), 0 < δ ∧
      ((∀ y ∈ Metric.ball x.1 δ, 0 < fderiv ℝ F y (Pi.single i 1)) ∨
       (∀ y ∈ Metric.ball x.1 δ, fderiv ℝ F y (Pi.single i 1) < 0)) := by
    intro ⟨x, hxB, hxF⟩
    exact exists_open_box_around hF (hreg x hxB hxF)
  choose idx δ hδ hsign using hcover
  have hZU : Z ⊆ ⋃ x : Z, Metric.ball x.1 (δ x) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hZ_compact.elim_finite_subcover (fun x : Z => Metric.ball x.1 (δ x))
    (fun _ => Metric.isOpen_ball) hZU
  let C_x : Z → ℝ := fun x => ∏ j ∈ Finset.univ.erase (idx x), (v j - u j + 1)
  refine ⟨1 + ∑ x ∈ t, C_x x, ?_⟩
  intro q hq
  let S : Set (Fin n → ℤ) :=
    { a : Fin n → ℤ | F (fun j => (a j : ℝ) / q) = 0 ∧ (fun j => (a j : ℝ) / q) ∈ B }
  let S_x : Z → Set (Fin n → ℤ) := fun x =>
    { a : Fin n → ℤ | F (fun j => (a j : ℝ) / q) = 0 ∧
      (fun j => (a j : ℝ) / q) ∈ B ∧
      (fun j => (a j : ℝ) / q) ∈ Metric.ball x.1 (δ x) }
  have hS_sub : S ⊆ ⋃ x ∈ t, S_x x := by
    intro a ha
    have haZ : (fun j => (a j : ℝ) / q) ∈ Z := ⟨ha.2, ha.1⟩
    obtain ⟨x, hxt, hxb⟩ := Set.mem_iUnion₂.mp (ht haZ)
    exact Set.mem_iUnion₂.mpr ⟨x, hxt, ha.1, ha.2, hxb⟩
  have hS_fin : (⋃ x ∈ t, S_x x).Finite := by
    refine Set.Finite.biUnion t.finite_toSet ?_
    intro x _
    let boxFin : Fin n → Finset ℤ := fun j => Finset.Icc ⌈u j * q⌉ ⌊v j * q⌋
    refine (Fintype.piFinset boxFin).finite_toSet.subset ?_
    intro a ha
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    have hmem := ha.2.1 j (Set.mem_univ j)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr ((le_div_iff₀ hq_pos).mp hmem.1),
           Int.le_floor.mpr ((div_le_iff₀ hq_pos).mp hmem.2)⟩
  have hncard_le : S.ncard ≤ ∑ x ∈ t, (S_x x).ncard := by
    have h_eq : (⋃ x ∈ t, S_x x) = ⋃ x : t, S_x x.1 := by
      ext a
      simp
    calc S.ncard ≤ (⋃ x ∈ t, S_x x).ncard := Set.ncard_le_ncard hS_sub hS_fin
      _ = (⋃ x : t, S_x x.1).ncard := by rw [h_eq]
      _ ≤ ∑ x : t, (S_x x.1).ncard := Set.ncard_iUnion_le_of_fintype _
      _ = ∑ x ∈ t, (S_x x).ncard := Finset.sum_coe_sort t (fun x => (S_x x).ncard)
  have hbound : (S.ncard : ℝ) ≤ (∑ x ∈ t, C_x x) * (q : ℝ) ^ (n - 1) := by
    calc (S.ncard : ℝ) ≤ ∑ x ∈ t, ((S_x x).ncard : ℝ) := by
          exact_mod_cast hncard_le
      _ ≤ ∑ x ∈ t, C_x x * (q : ℝ) ^ (n - 1) := by
          apply Finset.sum_le_sum
          intro x _
          exact ncard_ball_inter_box_le hn (hF.differentiable (by simp)) huv (hδ x) (hsign x) hq
      _ = (∑ x ∈ t, C_x x) * (q : ℝ) ^ (n - 1) := by rw [← Finset.sum_mul]
  have hq_pow_pos : 0 < (q : ℝ) ^ (n - 1) := by positivity
  linarith

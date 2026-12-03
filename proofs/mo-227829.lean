import OMAStatements.S_mo_227829

open OMA.S_mo_227829
open Filter Topology

private structure AffPos where
  fst : ℝ
  snd : ℝ

private lemma affPos_ext {x y : AffPos} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x
  cases y
  simp only at h1 h2
  subst h1
  subst h2
  rfl

private def affPosEquiv : AffPos ≃ ℝ × ℝ where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

private local instance : TopologicalSpace AffPos :=
  TopologicalSpace.induced affPosEquiv inferInstance

private def affPosHomeo : AffPos ≃ₜ ℝ × ℝ where
  toEquiv := affPosEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private lemma affPosHomeo_apply (x : AffPos) : affPosHomeo x = (x.fst, x.snd) := rfl

private local instance : LocallyCompactSpace AffPos :=
  affPosHomeo.isClosedEmbedding.locallyCompactSpace

private local instance : TopologicalSpace.MetrizableSpace AffPos :=
  affPosHomeo.isEmbedding.metrizableSpace

private noncomputable local instance : Group AffPos where
  one := ⟨0, 0⟩
  mul x y := ⟨x.fst + y.fst, Real.exp x.fst * y.snd + x.snd⟩
  inv x := ⟨-x.fst, -Real.exp (-x.fst) * x.snd⟩
  mul_assoc x y z := by
    apply affPos_ext
    · change (x.fst + y.fst) + z.fst = x.fst + (y.fst + z.fst)
      ring
    · change Real.exp (x.fst + y.fst) * z.snd + (Real.exp x.fst * y.snd + x.snd) =
        Real.exp x.fst * (Real.exp y.fst * z.snd + y.snd) + x.snd
      rw [Real.exp_add]
      ring
  one_mul x := by
    apply affPos_ext
    · change 0 + x.fst = x.fst
      ring
    · change Real.exp 0 * x.snd + 0 = x.snd
      simp
  mul_one x := by
    apply affPos_ext
    · change x.fst + 0 = x.fst
      ring
    · change Real.exp x.fst * 0 + x.snd = x.snd
      ring
  inv_mul_cancel x := by
    apply affPos_ext
    · change -x.fst + x.fst = 0
      ring
    · change Real.exp (-x.fst) * x.snd + -Real.exp (-x.fst) * x.snd = 0
      ring

private lemma affPos_one_fst : (1 : AffPos).fst = 0 := rfl
private lemma affPos_one_snd : (1 : AffPos).snd = 0 := rfl
private lemma affPos_mul_fst (x y : AffPos) : (x * y).fst = x.fst + y.fst := rfl
private lemma affPos_mul_snd (x y : AffPos) :
    (x * y).snd = Real.exp x.fst * y.snd + x.snd := rfl
private lemma affPos_inv_fst (x : AffPos) : x⁻¹.fst = -x.fst := rfl
private lemma affPos_inv_snd (x : AffPos) : x⁻¹.snd = -Real.exp (-x.fst) * x.snd := rfl

private local instance : IsTopologicalGroup AffPos where
  continuous_mul := by
    rw [← affPosHomeo.comp_continuous_iff]
    have h1 : Continuous fun p : AffPos × AffPos => p.1.fst :=
      continuous_fst.comp (affPosHomeo.continuous.comp continuous_fst)
    have h2 : Continuous fun p : AffPos × AffPos => p.2.fst :=
      continuous_fst.comp (affPosHomeo.continuous.comp continuous_snd)
    have h3 : Continuous fun p : AffPos × AffPos => p.1.snd :=
      continuous_snd.comp (affPosHomeo.continuous.comp continuous_fst)
    have h4 : Continuous fun p : AffPos × AffPos => p.2.snd :=
      continuous_snd.comp (affPosHomeo.continuous.comp continuous_snd)
    exact Continuous.prodMk (h1.add h2) (((Real.continuous_exp.comp h1).mul h4).add h3)
  continuous_inv := by
    rw [← affPosHomeo.comp_continuous_iff]
    have h1 : Continuous fun x : AffPos => x.fst :=
      continuous_fst.comp affPosHomeo.continuous
    have h2 : Continuous fun x : AffPos => x.snd :=
      continuous_snd.comp affPosHomeo.continuous
    exact Continuous.prodMk h1.neg (((Real.continuous_exp.comp h1.neg).neg).mul h2)

private lemma discrete_of_countable_locallyCompact {N : Subgroup AffPos}
    (hcnt : (N : Set AffPos).Countable) (hlc : LocallyCompactSpace N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ N, |x.fst| < δ → |x.snd| < δ → x = 1 := by
  let _ : Countable N := hcnt.to_subtype
  have h1_open : IsOpen ({(1 : N)} : Set N) := by
    by_contra hnot
    have hdense : ∀ h : N, Dense ({h}ᶜ : Set N) := fun h => by
      rw [dense_iff_closure_eq, closure_compl]
      suffices interior ({h} : Set N) = ∅ by simp [this]
      by_contra hne
      obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hyh : y = h := Set.mem_singleton_iff.mp (interior_subset hy)
      have hint : interior ({h} : Set N) = {h} :=
        Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr (hyh ▸ hy))
      have hopen_h : IsOpen ({h} : Set N) := hint ▸ isOpen_interior
      have hpre : ((Homeomorph.mulLeft h) ⁻¹' ({h} : Set N)) = {1} := by
        ext z
        simp
      have : IsOpen ({(1 : N)} : Set N) := hpre ▸ hopen_h.preimage (Homeomorph.mulLeft h).continuous
      exact hnot this
    have ho : ∀ h : N, IsOpen ({h}ᶜ : Set N) := fun h => isClosed_singleton.isOpen_compl
    have hinter : Dense (⋂ h : N, ({h}ᶜ : Set N)) := dense_iInter_of_isOpen ho hdense
    have hempty : (⋂ h : N, ({h}ᶜ : Set N)) = ∅ := by
      ext z
      simp
    rw [hempty, dense_iff_closure_eq, closure_empty] at hinter
    have hmem : (1 : N) ∈ (∅ : Set N) := hinter ▸ Set.mem_univ 1
    exact hmem
  rw [isOpen_induced_iff] at h1_open
  obtain ⟨U, hUopen, hUpre⟩ := h1_open
  have h1U : (1 : AffPos) ∈ U := by
    have : (1 : N) ∈ Subtype.val ⁻¹' U := hUpre.symm ▸ Set.mem_singleton 1
    exact this
  have hUprod : IsOpen (affPosHomeo '' U) := affPosHomeo.isOpenMap U hUopen
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ affPosHomeo '' U := ⟨1, h1U, rfl⟩
  rw [Metric.isOpen_iff] at hUprod
  obtain ⟨ε, hε, hball⟩ := hUprod (0, 0) h00
  refine ⟨ε / 2, half_pos hε, fun x hx h1 h2 => ?_⟩
  have hdist : dist (x.fst, x.snd) ((0 : ℝ), (0 : ℝ)) < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_zero]
    exact ⟨lt_trans h1 (half_lt_self hε), lt_trans h2 (half_lt_self hε)⟩
  have hx_img : (x.fst, x.snd) ∈ affPosHomeo '' U := hball hdist
  obtain ⟨y, hyU, hyx⟩ := hx_img
  have hy_eq : y = x := by
    apply affPos_ext
    · exact congrArg Prod.fst hyx
    · exact congrArg Prod.snd hyx
  have hxU : x ∈ U := hy_eq ▸ hyU
  have hx1 : (⟨x, hx⟩ : N) ∈ ({(1 : N)} : Set N) := by
    rw [← hUpre]
    exact hxU
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp hx1)

private lemma compact_quotient_bound {N : Subgroup AffPos}
    (hcomp : CompactSpace (AffPos ⧸ N)) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : AffPos, ∃ k : AffPos, ∃ h ∈ N,
      |k.fst| < M ∧ |k.snd| < M ∧ y = k * h := by
  let B : AffPos → Set AffPos := fun g => {x | |x.fst - g.fst| < 1 ∧ |x.snd - g.snd| < 1}
  have hBopen : ∀ g : AffPos, IsOpen (B g) := fun g => by
    have heq : B g = affPosHomeo ⁻¹' (Set.Ioo (g.fst - 1) (g.fst + 1) ×ˢ
        Set.Ioo (g.snd - 1) (g.snd + 1)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, affPosHomeo_apply, Set.mem_ofPred_eq,
        B, abs_sub_lt_iff]
      constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [heq]
    exact (isOpen_Ioo.prod isOpen_Ioo).preimage affPosHomeo.continuous
  have hcov : (Set.univ : Set (AffPos ⧸ N)) ⊆
      ⋃ g : AffPos, (QuotientGroup.mk '' B g) := by
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine Set.mem_iUnion.mpr ⟨g, g, ?_, rfl⟩
    simp [B]
  have hqopen : ∀ g : AffPos, IsOpen (QuotientGroup.mk '' B g : Set (AffPos ⧸ N)) := fun g =>
    QuotientGroup.isOpenMap_coe (B g) (hBopen g)
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover _ hqopen hcov
  refine ⟨1 + ∑ g ∈ S, (|g.fst| + |g.snd|), ?_, fun y => ?_⟩
  · have hsum_nonneg : 0 ≤ ∑ g ∈ S, (|g.fst| + |g.snd|) :=
      Finset.sum_nonneg fun g _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  · have hy_mem : (y : AffPos ⧸ N) ∈ ⋃ g ∈ S, (QuotientGroup.mk '' B g) := hScov (Set.mem_univ _)
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hy_mem
    obtain ⟨g, hgS, k, hkB, hkq⟩ := hy_mem
    have hkn : k⁻¹ * y ∈ N := QuotientGroup.eq.mp hkq
    refine ⟨k, k⁻¹ * y, hkn, ?_, ?_, by group⟩
    · have hg_le : |g.fst| ≤ ∑ g' ∈ S, (|g'.fst| + |g'.snd|) := by
        calc |g.fst| ≤ |g.fst| + |g.snd| := le_add_of_nonneg_right (abs_nonneg _)
          _ ≤ ∑ g' ∈ S, (|g'.fst| + |g'.snd|) :=
              Finset.single_le_sum (f := fun g' : AffPos => |g'.fst| + |g'.snd|)
                (fun g' _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hgS
      have h1 : |k.fst| ≤ |k.fst - g.fst| + |g.fst| := by
        simpa [sub_add_cancel] using abs_add_le (k.fst - g.fst) g.fst
      linarith [hkB.1]
    · have hg_le : |g.snd| ≤ ∑ g' ∈ S, (|g'.fst| + |g'.snd|) := by
        calc |g.snd| ≤ |g.fst| + |g.snd| := le_add_of_nonneg_left (abs_nonneg _)
          _ ≤ ∑ g' ∈ S, (|g'.fst| + |g'.snd|) :=
              Finset.single_le_sum (f := fun g' : AffPos => |g'.fst| + |g'.snd|)
                (fun g' _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hgS
      have h2 : |k.snd| ≤ |k.snd - g.snd| + |g.snd| := by
        simpa [sub_add_cancel] using abs_add_le (k.snd - g.snd) g.snd
      linarith [hkB.2]

private lemma conj_pow_fst_zero (h0 h1 : AffPos) (hh1 : h1.fst = 0) :
    ∀ m : ℕ, h0 ^ m * h1 * (h0 ^ m)⁻¹ = ⟨0, Real.exp ((m : ℝ) * h0.fst) * h1.snd⟩ := by
  intro m
  induction m with
  | zero =>
    apply affPos_ext
    · simp [hh1]
    · simp
  | succ m ih =>
    have hstep : h0 ^ (m + 1) * h1 * (h0 ^ (m + 1))⁻¹ =
        h0 * (h0 ^ m * h1 * (h0 ^ m)⁻¹) * h0⁻¹ := by group
    rw [hstep, ih]
    apply affPos_ext
    · simp only [affPos_mul_fst, affPos_inv_fst]
      ring
    · simp only [affPos_mul_snd, affPos_mul_fst, affPos_inv_snd, Nat.cast_add, Nat.cast_one]
      have hmul : Real.exp h0.fst * Real.exp (-h0.fst) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hadd : Real.exp (((m : ℝ) + 1) * h0.fst) = Real.exp h0.fst * Real.exp ((m : ℝ) * h0.fst) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hadd, add_zero]
      linear_combination -h0.snd * hmul

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227829.main) := by
  intro hmain
  obtain ⟨H, _, hcnt, hlc, hcomp, _⟩ := hmain AffPos
  let N : Subgroup AffPos := H 0
  obtain ⟨δ, hδ, hdisc⟩ := discrete_of_countable_locallyCompact (hcnt 0) (hlc 0)
  obtain ⟨M, hM, hcov⟩ := compact_quotient_bound (hcomp 0)
  obtain ⟨k0, h0, hh0N, hk0_1, _, hy0⟩ := hcov ⟨-(M + 1), 0⟩
  have hh0_neg : h0.fst < 0 := by
    have hfst : -(M + 1) = k0.fst + h0.fst := congrArg AffPos.fst hy0
    have := (abs_lt.mp hk0_1).1
    linarith
  by_cases hcase : ∀ h ∈ N, h.fst = 0 → h.snd = 0
  · have hcomm : ∀ h1 ∈ N, ∀ h2 ∈ N, h1 * h2 = h2 * h1 := by
      intro h1 hh1 h2 hh2
      have hcom_mem : h1 * h2 * h1⁻¹ * h2⁻¹ ∈ N :=
        N.mul_mem (N.mul_mem (N.mul_mem hh1 hh2) (N.inv_mem hh1)) (N.inv_mem hh2)
      have hcom_fst : (h1 * h2 * h1⁻¹ * h2⁻¹).fst = 0 := by
        simp only [affPos_mul_fst, affPos_inv_fst]
        ring
      have hcom_snd : (h1 * h2 * h1⁻¹ * h2⁻¹).snd = 0 := hcase _ hcom_mem hcom_fst
      have hcom_one : h1 * h2 * h1⁻¹ * h2⁻¹ = 1 := affPos_ext hcom_fst hcom_snd
      calc h1 * h2 = (h1 * h2 * h1⁻¹ * h2⁻¹) * (h2 * h1) := by group
        _ = 1 * (h2 * h1) := by rw [hcom_one]
        _ = h2 * h1 := one_mul _
    have hexp_lt : Real.exp h0.fst < 1 := Real.exp_lt_one_iff.mpr hh0_neg
    have hdenom_pos : 0 < 1 - Real.exp h0.fst := sub_pos.mpr hexp_lt
    let C : ℝ := |h0.snd| / (1 - Real.exp h0.fst)
    have hC_nonneg : 0 ≤ C := by positivity
    let B : ℝ := Real.exp M * (C * (1 + Real.exp M)) + M + 1
    obtain ⟨k, h, hhN, hk1, hk2, hyB⟩ := hcov ⟨0, B⟩
    have hfst_zero : 0 = k.fst + h.fst := congrArg AffPos.fst hyB
    have h_abs_fst : |h.fst| < M := by
      have : h.fst = -k.fst := by linarith
      rw [this, abs_neg]
      exact hk1
    have hcom_h : h * h0 = h0 * h := hcomm h hhN h0 hh0N
    have hsnd_eq : Real.exp h.fst * h0.snd + h.snd = Real.exp h0.fst * h.snd + h0.snd :=
      congrArg AffPos.snd hcom_h
    have hlin : h.snd * (1 - Real.exp h0.fst) = h0.snd * (1 - Real.exp h.fst) := by linarith
    have h_abs_snd : |h.snd| ≤ C * (1 + Real.exp M) := by
      have h1 : |h.snd| * (1 - Real.exp h0.fst) = |h0.snd| * |1 - Real.exp h.fst| := by
        have := congrArg abs hlin
        rw [abs_mul, abs_mul, abs_of_pos hdenom_pos] at this
        exact this
      have hexp_le : Real.exp h.fst ≤ Real.exp M :=
        Real.exp_le_exp.mpr (le_trans (le_abs_self h.fst) h_abs_fst.le)
      have h2 : |1 - Real.exp h.fst| ≤ 1 + Real.exp M := by
        have hp : 0 < Real.exp h.fst := Real.exp_pos _
        rw [abs_le]
        constructor <;> linarith
      calc |h.snd| = (|h.snd| * (1 - Real.exp h0.fst)) / (1 - Real.exp h0.fst) := by
            field_simp [hdenom_pos.ne']
        _ = (|h0.snd| * |1 - Real.exp h.fst|) / (1 - Real.exp h0.fst) := by rw [h1]
        _ = C * |1 - Real.exp h.fst| := by dsimp [C]; ring
        _ ≤ C * (1 + Real.exp M) := mul_le_mul_of_nonneg_left h2 hC_nonneg
    have hBsnd : B = Real.exp k.fst * h.snd + k.snd := congrArg AffPos.snd hyB
    have hkexp_le : Real.exp k.fst ≤ Real.exp M :=
      Real.exp_le_exp.mpr (le_trans (le_abs_self k.fst) hk1.le)
    have hterm1 : Real.exp k.fst * h.snd ≤ Real.exp M * (C * (1 + Real.exp M)) := by
      calc Real.exp k.fst * h.snd ≤ Real.exp k.fst * |h.snd| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
        _ ≤ Real.exp k.fst * (C * (1 + Real.exp M)) :=
            mul_le_mul_of_nonneg_left h_abs_snd (Real.exp_pos _).le
        _ ≤ Real.exp M * (C * (1 + Real.exp M)) :=
            mul_le_mul_of_nonneg_right hkexp_le (mul_nonneg hC_nonneg (by positivity))
    have hterm2 : k.snd < M := (abs_lt.mp hk2).2
    linarith
  · push Not at hcase
    obtain ⟨h1, hh1N, hh1_fst, hh1_snd⟩ := hcase
    have hexp_lt : Real.exp h0.fst < 1 := Real.exp_lt_one_iff.mpr hh0_neg
    have htend : Tendsto (fun m : ℕ => (Real.exp h0.fst) ^ m * |h1.snd|) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hexp_lt).mul_const |h1.snd|
    obtain ⟨m, hm⟩ := (htend.eventually (Metric.ball_mem_nhds 0 hδ)).exists
    rw [Real.dist_eq, sub_zero] at hm
    have hmem : h0 ^ m * h1 * (h0 ^ m)⁻¹ ∈ N :=
      N.mul_mem (N.mul_mem (N.pow_mem hh0N m) hh1N) (N.inv_mem (N.pow_mem hh0N m))
    have hconj := conj_pow_fst_zero h0 h1 hh1_fst m
    have hfst0 : |(h0 ^ m * h1 * (h0 ^ m)⁻¹).fst| < δ := by
      rw [hconj]
      simpa using hδ
    have hsnd_lt : |(h0 ^ m * h1 * (h0 ^ m)⁻¹).snd| < δ := by
      rw [hconj]
      have hexp_pow : Real.exp ((m : ℝ) * h0.fst) = (Real.exp h0.fst) ^ m := by
        rw [Real.exp_nat_mul]
      have hpos : 0 ≤ (Real.exp h0.fst) ^ m * |h1.snd| := by positivity
      simpa [abs_mul, hexp_pow, abs_of_pos (Real.exp_pos _), abs_of_nonneg hpos] using hm
    have heq1 : h0 ^ m * h1 * (h0 ^ m)⁻¹ = 1 := hdisc _ hmem hfst0 hsnd_lt
    have hsnd0 : Real.exp ((m : ℝ) * h0.fst) * h1.snd = 0 := by
      have := congrArg AffPos.snd heq1
      rw [hconj, affPos_one_snd] at this
      exact this
    have hexp_ne : Real.exp ((m : ℝ) * h0.fst) ≠ 0 := (Real.exp_pos _).ne'
    exact hh1_snd ((mul_eq_zero.mp hsnd0).resolve_left hexp_ne)

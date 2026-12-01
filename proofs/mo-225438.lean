import OMAStatements.S_mo_225438
import Mathlib

open OMA.S_mo_225438
open Matrix Topology Filter

private abbrev SL3 := Matrix.SpecialLinearGroup (Fin 3) ℝ

private lemma sl3_col0_sq_pos (g : SL3) :
    0 < (g.1 0 0) ^ 2 + (g.1 1 0) ^ 2 + (g.1 2 0) ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : g.1 0 0 = 0 := by nlinarith [sq_nonneg (g.1 0 0), sq_nonneg (g.1 1 0), sq_nonneg (g.1 2 0)]
  have h1 : g.1 1 0 = 0 := by nlinarith [sq_nonneg (g.1 0 0), sq_nonneg (g.1 1 0), sq_nonneg (g.1 2 0)]
  have h2 : g.1 2 0 = 0 := by nlinarith [sq_nonneg (g.1 0 0), sq_nonneg (g.1 1 0), sq_nonneg (g.1 2 0)]
  have hdet := g.2
  rw [Matrix.det_fin_three, h0, h1, h2] at hdet
  norm_num at hdet

private def kSub : Subgroup SL3 where
  carrier := { g | g.1 1 0 = 0 ∧ g.1 2 0 = 0 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨ha1, ha2⟩
    rcases hb with ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩ <;>
    · change (a.1 * b.1) _ 0 = 0
      simp only [Matrix.mul_apply, Fin.sum_univ_three, ha1, ha2, hb1, hb2, mul_zero, add_zero,
        zero_mul]
  inv_mem' {g} hg := by
    rcases hg with ⟨hg1, hg2⟩
    have hmul : g⁻¹.1 * g.1 = 1 :=
      (Matrix.SpecialLinearGroup.coe_mul g⁻¹ g).symm.trans (congrArg Subtype.val (inv_mul_cancel g))
    have h0 : (g⁻¹.1 * g.1) 0 0 = 1 := by rw [hmul]; simp
    have h1 : (g⁻¹.1 * g.1) 1 0 = 0 := by rw [hmul]; simp
    have h2 : (g⁻¹.1 * g.1) 2 0 = 0 := by rw [hmul]; simp
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hg1, hg2, mul_zero, add_zero] at h0 h1 h2
    have hg0 : g.1 0 0 ≠ 0 := fun h ↦ by simp [h] at h0
    exact ⟨(mul_eq_zero.mp h1).resolve_right hg0, (mul_eq_zero.mp h2).resolve_right hg0⟩

private def uMat (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, t; 0, 0, 1]

private lemma uMat_det (t : ℝ) : (uMat t).det = 1 := by
  simp [uMat, Matrix.det_fin_three]

private def uElem (t : ℝ) : SL3 := ⟨uMat t, uMat_det t⟩

private lemma uElem_mem_kSub (t : ℝ) : uElem t ∈ kSub :=
  show (uElem t).1 1 0 = 0 ∧ (uElem t).1 2 0 = 0 by simp [uElem, uMat]

private lemma uElem_add (s t : ℝ) : uElem (s + t) = uElem s * uElem t := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [uElem, uMat, Matrix.mul_apply, Fin.sum_univ_three]
    try ring

private lemma uElem_zero : uElem 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uElem, uMat]

private def uHom : Multiplicative ℝ →* SL3 where
  toFun t := uElem (Multiplicative.toAdd t)
  map_one' := uElem_zero
  map_mul' s t := uElem_add (Multiplicative.toAdd s) (Multiplicative.toAdd t)

private def hSub : Subgroup (MulAut SL3) :=
  (uHom.range).map MulAut.conj

private noncomputable def phi (g : SL3) : ℝ :=
  ((g.1 1 0) ^ 2 + (g.1 2 0) ^ 2) / ((g.1 0 0) ^ 2 + (g.1 1 0) ^ 2 + (g.1 2 0) ^ 2)

private lemma phi_mul_k (g : SL3) {k : SL3} (hk : k ∈ kSub) : phi (g * k) = phi g := by
  rcases hk with ⟨hk1, hk2⟩
  have hcol : ∀ i : Fin 3, (g * k).1 i 0 = g.1 i 0 * k.1 0 0 := fun i ↦ by
    change (g.1 * k.1) i 0 = g.1 i 0 * k.1 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, hk1, hk2]
  have hk_ne : k.1 0 0 ≠ 0 := by
    have hpos := sl3_col0_sq_pos k
    intro h0
    simp [h0, hk1, hk2] at hpos
  have hsq : (k.1 0 0) ^ 2 ≠ 0 := pow_ne_zero 2 hk_ne
  simp only [phi, hcol 0, hcol 1, hcol 2]
  field_simp [hsq]

private lemma phi_continuous : Continuous phi := by
  refine Continuous.div ?_ ?_ (fun g ↦ (sl3_col0_sq_pos g).ne')
  · fun_prop
  · fun_prop

private def xElem : SL3 := ⟨!![1, 0, 0; 0, 1, 0; 1, 0, 1], by simp [Matrix.det_fin_three]⟩

private noncomputable def yElem : SL3 := ⟨!![2, 0, 0; 0, (1 / 2 : ℝ), 0; 1, 0, 1], by
  simp [Matrix.det_fin_three]⟩

private def zZero : SL3 := ⟨!![0, 1, 0; 1, 0, 0; 0, 0, -1], by simp [Matrix.det_fin_three]⟩

private noncomputable def kPrime (n : ℕ) : SL3 :=
  ⟨!![1 / ((n : ℝ) + 1), 1, 0; 0, 0, (n : ℝ) + 1; 0, -1, -1], by
    simp [Matrix.det_fin_three]
    field_simp⟩

private lemma kPrime_mem (n : ℕ) : kPrime n ∈ kSub :=
  show (kPrime n).1 1 0 = 0 ∧ (kPrime n).1 2 0 = 0 by simp [kPrime]

private lemma mul_x_k_eq (n : ℕ) :
    (uElem ((n : ℝ) + 1) * xElem * kPrime n).1 =
      !![1 / ((n : ℝ) + 1), 1, 0; 1, 0, 0; 1 / ((n : ℝ) + 1), 0, -1] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [uElem, uMat, xElem, kPrime, Matrix.mul_apply, Fin.sum_univ_three]
    try field_simp
    try ring

private noncomputable def kDoublePrime (n : ℕ) : SL3 :=
  ⟨!![1 / ((n : ℝ) + 1), 1 / 2, 0; 0, 0, 2 * ((n : ℝ) + 1); 0, -(1 / 2), -1], by
    simp [Matrix.det_fin_three]
    field_simp⟩

private lemma kDoublePrime_mem (n : ℕ) : kDoublePrime n ∈ kSub :=
  show (kDoublePrime n).1 1 0 = 0 ∧ (kDoublePrime n).1 2 0 = 0 by simp [kDoublePrime]

private lemma mul_y_k_eq (n : ℕ) :
    (uElem ((n : ℝ) + 1) * yElem * kDoublePrime n).1 =
      !![2 / ((n : ℝ) + 1), 1, 0; 1, 0, 0; 1 / ((n : ℝ) + 1), 0, -1] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [uElem, uMat, yElem, kDoublePrime, Matrix.mul_apply, Fin.sum_univ_three]
    try field_simp
    try ring

theorem OMA.solution : type_of% @OMA.S_mo_225438.main := by
  intro hall
  have : T2Space SL3 :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.t2Space
  let : LocallyCompactSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 3 → Fin 3 → ℝ))
  have : LocallyCompactSpace SL3 :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  have hH_cont : ∀ h : hSub, Continuous (fun x : SL3 ↦ (h : MulAut SL3) x) := by
    rintro ⟨_, ⟨u, _, rfl⟩⟩
    change Continuous (fun x : SL3 ↦ u * x * u⁻¹)
    fun_prop
  have hK_closed : IsClosed (kSub : Set SL3) := by
    have h1 : IsClosed { g : SL3 | g.1 1 0 = 0 } :=
      isClosed_singleton.preimage (by fun_prop)
    have h2 : IsClosed { g : SL3 | g.1 2 0 = 0 } :=
      isClosed_singleton.preimage (by fun_prop)
    exact h1.inter h2
  have hH_stab : ∀ h : hSub, ∀ k : kSub, (h : MulAut SL3) (k : SL3) ∈ kSub := by
    rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩⟩ ⟨k, hk⟩
    change uElem (Multiplicative.toAdd t) * k * (uElem (Multiplicative.toAdd t))⁻¹ ∈ kSub
    have hu := uElem_mem_kSub (Multiplicative.toAdd t)
    exact kSub.mul_mem (kSub.mul_mem hu hk) (kSub.inv_mem hu)
  let q : SL3 → SL3 ⧸ kSub := Quotient.mk _
  let phiBar : SL3 ⧸ kSub → ℝ := Quotient.lift phi (fun a b hab ↦ by
    have hk : a⁻¹ * b ∈ kSub := QuotientGroup.leftRel_apply.mp hab
    have heq : a * (a⁻¹ * b) = b := mul_inv_cancel_left a b
    rw [← heq, phi_mul_k a hk])
  have hphiBar_cont : Continuous phiBar := phi_continuous.quotient_lift _
  have hno_acc : ∀ x : SL3, x ∉ kSub →
      q 1 ∉ closure (Set.range (fun h : hSub ↦ q ((h : MulAut SL3) x))) := by
    intro x hx hmem
    let c : ℝ :=
      if x.1 2 0 = 0 then (x.1 1 0) ^ 2 / ((x.1 0 0) ^ 2 + (x.1 1 0) ^ 2)
      else (x.1 2 0) ^ 2 / ((x.1 0 0) ^ 2 + (x.1 2 0) ^ 2)
    have hc_pos : 0 < c := by
      by_cases h2 : x.1 2 0 = 0
      · have h1 : x.1 1 0 ≠ 0 := fun h1 ↦ hx ⟨h1, h2⟩
        simp only [c, h2, ↓reduceIte]
        positivity
      · simp only [c, h2, ↓reduceIte]
        positivity
    have hge : ∀ h : hSub, c ≤ phiBar (q ((h : MulAut SL3) x)) := by
      rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩⟩
      let r : ℝ := Multiplicative.toAdd t
      change c ≤ phi (uElem r * x * (uElem r)⁻¹)
      have hu_inv : (uElem r)⁻¹ ∈ kSub := kSub.inv_mem (uElem_mem_kSub r)
      rw [phi_mul_k (uElem r * x) hu_inv]
      have hc0 : (uElem r * x).1 0 0 = x.1 0 0 := by
        change (uMat r * x.1) 0 0 = x.1 0 0
        simp [uMat, Matrix.mul_apply, Fin.sum_univ_three]
      have hc1 : (uElem r * x).1 1 0 = x.1 1 0 + r * x.1 2 0 := by
        change (uMat r * x.1) 1 0 = x.1 1 0 + r * x.1 2 0
        simp [uMat, Matrix.mul_apply, Fin.sum_univ_three]
      have hc2 : (uElem r * x).1 2 0 = x.1 2 0 := by
        change (uMat r * x.1) 2 0 = x.1 2 0
        simp [uMat, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [phi, hc0, hc1, hc2]
      by_cases h2 : x.1 2 0 = 0
      · dsimp only [c]
        rw [if_pos h2]
        simp [h2]
      · dsimp only [c]
        rw [if_neg h2]
        have hd1 : 0 < (x.1 0 0) ^ 2 + (x.1 2 0) ^ 2 := by positivity
        have hd2 : 0 < (x.1 0 0) ^ 2 + (x.1 1 0 + r * x.1 2 0) ^ 2 + (x.1 2 0) ^ 2 := by
          positivity
        rw [div_le_div_iff₀ hd1 hd2]
        nlinarith [sq_nonneg (x.1 0 0 * (x.1 1 0 + r * x.1 2 0))]
    have hclosed : IsClosed { w : SL3 ⧸ kSub | c ≤ phiBar w } :=
      isClosed_Ici.preimage hphiBar_cont
    have hsub : closure (Set.range (fun h : hSub ↦ q ((h : MulAut SL3) x))) ⊆
        { w : SL3 ⧸ kSub | c ≤ phiBar w } :=
      closure_minimal (by rintro _ ⟨h, rfl⟩; exact hge h) hclosed
    have hq1 : c ≤ phiBar (q 1) := hsub hmem
    have hphi1 : phiBar (q 1) = 0 := by
      change phi 1 = 0
      simp [phi]
    linarith
  have hdist := hall SL3 hSub kSub hH_cont hK_closed hH_stab hno_acc
  have hxy_ne : q xElem ≠ q yElem := by
    intro heq
    have hphi_eq : phiBar (q xElem) = phiBar (q yElem) := congrArg phiBar heq
    change phi xElem = phi yElem at hphi_eq
    simp [phi, xElem, yElem] at hphi_eq
    norm_num at hphi_eq
  let hAt : ℕ → hSub := fun n ↦
    ⟨MulAut.conj (uElem ((n : ℝ) + 1)),
      ⟨uElem ((n : ℝ) + 1), ⟨Multiplicative.ofAdd ((n : ℝ) + 1), rfl⟩, rfl⟩⟩
  have ht_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hx_tend : Tendsto (fun n : ℕ ↦ q ((hAt n : MulAut SL3) xElem)) atTop (𝓝 (q zZero)) := by
    have heq_q : ∀ n : ℕ,
        q ((hAt n : MulAut SL3) xElem) = q (uElem ((n : ℝ) + 1) * xElem * kPrime n) := fun n ↦ by
      apply Quotient.sound
      change (QuotientGroup.leftRel kSub) _ _
      rw [QuotientGroup.leftRel_apply]
      have hmul : (uElem ((n : ℝ) + 1) * xElem * (uElem ((n : ℝ) + 1))⁻¹)⁻¹ *
          (uElem ((n : ℝ) + 1) * xElem * kPrime n) = uElem ((n : ℝ) + 1) * kPrime n := by
        group
      change (uElem ((n : ℝ) + 1) * xElem * (uElem ((n : ℝ) + 1))⁻¹)⁻¹ *
          (uElem ((n : ℝ) + 1) * xElem * kPrime n) ∈ kSub
      rw [hmul]
      exact kSub.mul_mem (uElem_mem_kSub _) (kPrime_mem n)
    simp_rw [heq_q]
    refine (continuous_quotient_mk'.continuousAt.tendsto.comp ?_)
    refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
    simp_rw [mul_x_k_eq]
    fin_cases i <;> fin_cases j <;> simp [zZero]
    · exact ht_inv
    · exact ht_inv
  have hy_tend : Tendsto (fun n : ℕ ↦ q ((hAt n : MulAut SL3) yElem)) atTop (𝓝 (q zZero)) := by
    have heq_q : ∀ n : ℕ,
        q ((hAt n : MulAut SL3) yElem) = q (uElem ((n : ℝ) + 1) * yElem * kDoublePrime n) :=
      fun n ↦ by
      apply Quotient.sound
      change (QuotientGroup.leftRel kSub) _ _
      rw [QuotientGroup.leftRel_apply]
      have hmul : (uElem ((n : ℝ) + 1) * yElem * (uElem ((n : ℝ) + 1))⁻¹)⁻¹ *
          (uElem ((n : ℝ) + 1) * yElem * kDoublePrime n) =
          uElem ((n : ℝ) + 1) * kDoublePrime n := by
        group
      change (uElem ((n : ℝ) + 1) * yElem * (uElem ((n : ℝ) + 1))⁻¹)⁻¹ *
          (uElem ((n : ℝ) + 1) * yElem * kDoublePrime n) ∈ kSub
      rw [hmul]
      exact kSub.mul_mem (uElem_mem_kSub _) (kDoublePrime_mem n)
    simp_rw [heq_q]
    refine (continuous_quotient_mk'.continuousAt.tendsto.comp ?_)
    refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
    simp_rw [mul_y_k_eq]
    fin_cases i <;> fin_cases j <;> simp [zZero]
    · simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul ht_inv
    · exact ht_inv
  have hpair_mem : (q zZero, q zZero) ∈ closure (Set.range (fun h : hSub ↦
      (q ((h : MulAut SL3) xElem), q ((h : MulAut SL3) yElem)))) := by
    refine mem_closure_of_tendsto (hx_tend.prodMk_nhds hy_tend) ?_
    exact Eventually.of_forall fun n ↦ ⟨hAt n, rfl⟩
  exact hxy_ne (hdist xElem yElem (q zZero) hpair_mem)

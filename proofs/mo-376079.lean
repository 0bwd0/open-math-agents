import OMAStatements.S_mo_376079

open OMA.S_mo_376079

private noncomputable def centralP (p : ℕ) [Fact p.Prime] : G p :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((p : ℚ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p])) (by
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    simp [hp])

private lemma centralP_mul_comm {p : ℕ} [Fact p.Prime] (g : G p) :
    centralP p * g = g * centralP p := by
  ext i j
  simp [centralP, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, mul_comm]

private lemma translate_comp {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] (g h : G p) :
    (OMA.S_mo_376079.translate g : (Cosets p →₀ k) →ₗ[k] (Cosets p →₀ k)).comp
        (OMA.S_mo_376079.translate h) =
      OMA.S_mo_376079.translate (g * h) := by
  ext x y
  simp [OMA.S_mo_376079.translate, mul_smul]

private lemma translate_centralP_comm {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    (g : G p) (v : Cosets p →₀ k) :
    OMA.S_mo_376079.translate (centralP p) (OMA.S_mo_376079.translate g v) =
      OMA.S_mo_376079.translate g (OMA.S_mo_376079.translate (centralP p) v) := by
  have h1 := LinearMap.congr_fun (translate_comp (centralP p) g (k := k)) v
  have h2 := LinearMap.congr_fun (translate_comp g (centralP p) (k := k)) v
  simp only [LinearMap.comp_apply] at h1 h2
  rw [h1, h2, centralP_mul_comm]

private lemma map_GL_det {p : ℕ} [Fact p.Prime] (m : Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]) :
    Matrix.det
      ((Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℤ_[p] ℚ_[p]) m : G p) :
        Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      ((Matrix.det (m : Matrix (Fin 2) (Fin 2) ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
  exact ((algebraMap ℤ_[p] ℚ_[p]).map_det (m : Matrix (Fin 2) (Fin 2) ℤ_[p])).symm

private lemma valuation_det_mem_K {p : ℕ} [Fact p.Prime] {x : G p} (hx : x ∈ K p) :
    Padic.valuation (Matrix.det (x : Matrix (Fin 2) (Fin 2) ℚ_[p])) = 0 := by
  rcases hx with ⟨k0, rfl⟩
  have hk_det := map_GL_det k0
  have hmul : Matrix.det (k0 : Matrix (Fin 2) (Fin 2) ℤ_[p]) *
      Matrix.det (k0⁻¹ : Matrix (Fin 2) (Fin 2) ℤ_[p]) = 1 := by
    rw [← Matrix.det_mul]
    simp
  have h1z : Matrix.det (k0 : Matrix (Fin 2) (Fin 2) ℤ_[p]) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have h2z : Matrix.det (k0⁻¹ : Matrix (Fin 2) (Fin 2) ℤ_[p]) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  have h1 : ((Matrix.det (k0 : Matrix (Fin 2) (Fin 2) ℤ_[p]) : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    PadicInt.coe_ne_zero.2 h1z
  have h2 : ((Matrix.det (k0⁻¹ : Matrix (Fin 2) (Fin 2) ℤ_[p]) : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    PadicInt.coe_ne_zero.2 h2z
  have hsum : Padic.valuation ((Matrix.det (k0 : Matrix (Fin 2) (Fin 2) ℤ_[p]) : ℤ_[p]) : ℚ_[p]) +
      Padic.valuation ((Matrix.det (k0⁻¹ : Matrix (Fin 2) (Fin 2) ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = 0 := by
    rw [← Padic.valuation_mul h1 h2, ← PadicInt.coe_mul, hmul]
    simp
  have hn1 : 0 ≤ Padic.valuation ((Matrix.det (k0 : Matrix (Fin 2) (Fin 2) ℤ_[p]) : ℤ_[p]) : ℚ_[p]) :=
    PadicInt.valuation_coe_nonneg
  have hn2 : 0 ≤ Padic.valuation ((Matrix.det (k0⁻¹ : Matrix (Fin 2) (Fin 2) ℤ_[p]) : ℤ_[p]) : ℚ_[p]) :=
    PadicInt.valuation_coe_nonneg
  rw [hk_det]
  linarith

private noncomputable def detValG {p : ℕ} [Fact p.Prime] (g : G p) : ℤ :=
  Padic.valuation (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℚ_[p]))

private lemma detValG_mul {p : ℕ} [Fact p.Prime] (g h : G p) :
    detValG (g * h) = detValG g + detValG h := by
  dsimp [detValG]
  have hg : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero
  have hh : Matrix.det (h : Matrix (Fin 2) (Fin 2) ℚ_[p]) ≠ 0 := (Matrix.GeneralLinearGroup.det h).ne_zero
  simp only [Matrix.det_mul]
  exact Padic.valuation_mul hg hh

private noncomputable def detVal {p : ℕ} [Fact p.Prime] (c : Cosets p) : ℤ :=
  Quotient.liftOn' c (fun g : G p => detValG g) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    have h0 := valuation_det_mem_K hab
    have hmul := detValG_mul a (a⁻¹ * b)
    have hba : a * (a⁻¹ * b) = b := by group
    rw [hba] at hmul
    change detValG (a⁻¹ * b) = 0 at h0
    linarith)

private lemma detVal_centralP_smul {p : ℕ} [Fact p.Prime] (c : Cosets p) :
    detVal (centralP p • c) = detVal c + 2 := by
  induction c using Quotient.inductionOn' with
  | h g =>
    change detVal (Quotient.mk'' (centralP p * g)) = detVal (Quotient.mk'' g) + 2
    change detValG (centralP p * g) = detValG g + 2
    rw [detValG_mul]
    have hzp : detValG (centralP p) = 2 := by
      dsimp [detValG, centralP]
      have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      simp [Padic.valuation_pow]
    linarith

private noncomputable def valSpan {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    (v : Cosets p →₀ k) (hv : v ≠ 0) : ℕ :=
  let hne := Finsupp.support_nonempty_iff.2 hv
  Int.toNat (v.support.sup' hne detVal - v.support.inf' hne detVal)

private noncomputable def diffMap (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] :
    (Cosets p →₀ k) →ₗ[k] (Cosets p →₀ k) :=
  OMA.S_mo_376079.translate (centralP p) - LinearMap.id

private lemma diff_properties {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    (v : Cosets p →₀ k) (hv : v ≠ 0) :
    ∃ (hTv : diffMap p k v ≠ 0),
      valSpan v hv + 2 ≤ valSpan (diffMap p k v) hTv := by
  have hne : v.support.Nonempty := Finsupp.support_nonempty_iff.2 hv
  obtain ⟨xmax, hxmax_mem, hxmax_eq⟩ := v.support.exists_mem_eq_sup' hne detVal
  obtain ⟨xmin, hxmin_mem, hxmin_eq⟩ := v.support.exists_mem_eq_inf' hne detVal
  have hinj : Function.Injective (fun x : Cosets p => centralP p • x) :=
    MulAction.injective (centralP p)
  have h_trans_apply : ∀ y : Cosets p,
      OMA.S_mo_376079.translate (centralP p) v (centralP p • y) = v y := by
    intro y
    dsimp [OMA.S_mo_376079.translate]
    exact Finsupp.mapDomain_apply hinj v y
  have h_not_max : centralP p • xmax ∉ v.support := by
    intro hmem
    have hle := Finset.le_sup' detVal hmem
    rw [detVal_centralP_smul, ← hxmax_eq] at hle
    omega
  have hTv_max : diffMap p k v (centralP p • xmax) ≠ 0 := by
    dsimp [diffMap]
    rw [h_trans_apply xmax, Finsupp.notMem_support_iff.1 h_not_max, sub_zero]
    exact Finsupp.mem_support_iff.1 hxmax_mem
  have hTv : diffMap p k v ≠ 0 :=
    fun h0 => hTv_max (by simp [h0])
  have h_not_min : (centralP p)⁻¹ • xmin ∉ v.support := by
    intro hmem
    have hle := Finset.inf'_le detVal hmem
    have hstep := detVal_centralP_smul ((centralP p)⁻¹ • xmin)
    have hsm : centralP p • ((centralP p)⁻¹ • xmin) = xmin := smul_inv_smul _ _
    rw [hsm] at hstep
    omega
  have hTv_min : diffMap p k v xmin ≠ 0 := by
    have h1 : OMA.S_mo_376079.translate (centralP p) v xmin = v ((centralP p)⁻¹ • xmin) := by
      have h_eq := h_trans_apply ((centralP p)⁻¹ • xmin)
      have hsm : centralP p • ((centralP p)⁻¹ • xmin) = xmin := smul_inv_smul _ _
      rwa [hsm] at h_eq
    dsimp [diffMap]
    rw [h1, Finsupp.notMem_support_iff.1 h_not_min, zero_sub, neg_eq_zero]
    exact Finsupp.mem_support_iff.1 hxmin_mem
  refine ⟨hTv, ?_⟩
  have hneT : (diffMap p k v).support.Nonempty :=
    Finsupp.support_nonempty_iff.2 hTv
  have h_inf_le : (diffMap p k v).support.inf' hneT detVal ≤ detVal xmin :=
    Finset.inf'_le detVal (Finsupp.mem_support_iff.2 hTv_min)
  have h_le_sup : detVal (centralP p • xmax) ≤ (diffMap p k v).support.sup' hneT detVal :=
    Finset.le_sup' detVal (Finsupp.mem_support_iff.2 hTv_max)
  rw [detVal_centralP_smul] at h_le_sup
  have h_nonneg : v.support.inf' hne detVal ≤ v.support.sup' hne detVal :=
    (Finset.inf'_le detVal hne.choose_spec).trans (Finset.le_sup' detVal hne.choose_spec)
  dsimp [valSpan]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_376079.main := by
  intro p hp k _ _ ⟨W, hW_stab, hW_ne, hW_irr⟩
  let U : Submodule k (Cosets p →₀ k) := W.map (diffMap p k)
  have hU_le : U ≤ W := by
    rintro _ ⟨w, hw, rfl⟩
    exact W.sub_mem (hW_stab (centralP p) w hw) hw
  have hU_stab : stable U := by
    rintro g _ ⟨w, hw, rfl⟩
    refine ⟨OMA.S_mo_376079.translate g w, hW_stab g w hw, ?_⟩
    dsimp [diffMap]
    simp only [map_sub]
    rw [translate_centralP_comm]
  rcases hW_irr U hU_stab hU_le with hU_bot | hU_eq
  · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    obtain ⟨hTv, _⟩ := diff_properties v hv0
    have hmem : diffMap p k v ∈ U := ⟨v, hvW, rfl⟩
    rw [hU_bot, Submodule.mem_bot] at hmem
    exact hTv hmem
  · have h_ex : ∃ n : ℕ, ∃ v ∈ W, ∃ hv : v ≠ 0, valSpan v hv = n := by
      obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
      exact ⟨valSpan v hv0, v, hvW, hv0, rfl⟩
    classical
    let n₀ := Nat.find h_ex
    obtain ⟨v₀, hv₀W, hv₀0, hv₀_span⟩ := Nat.find_spec h_ex
    have hv₀U : v₀ ∈ U := hU_eq.symm ▸ hv₀W
    obtain ⟨v₁, hv₁W, hv₁_eq⟩ := hv₀U
    have hv₁0 : v₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv₁_eq
      exact hv₀0 hv₁_eq.symm
    obtain ⟨hTv₁, h_step⟩ := diff_properties v₁ hv₁0
    have h_eq_span : valSpan (diffMap p k v₁) hTv₁ = valSpan v₀ hv₀0 := by
      congr 1
    have h_lt : valSpan v₁ hv₁0 < n₀ := by
      dsimp [n₀]
      omega
    exact Nat.find_min h_ex h_lt ⟨v₁, hv₁W, hv₁0, rfl⟩

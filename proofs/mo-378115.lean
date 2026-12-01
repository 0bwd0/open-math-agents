import OMAStatements.S_mo_378115

open OMA.S_mo_378115

private abbrev V2 := Fin 2 → ℝ

private def B2 : V2 →ₗ[ℝ] V2 →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => u 0 * v 0 + u 1 * v 1
      map_add' := fun x y => by simp only [Pi.add_apply]; ring
      map_smul' := fun c x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' x y := LinearMap.ext fun v => by simp [Pi.add_apply]; ring
  map_smul' c x := LinearMap.ext fun v => by simp [Pi.smul_apply, smul_eq_mul]; ring

private def Q2 : QuadraticForm ℝ V2 where
  toFun v := v 0 * v 0 + v 1 * v 1
  toFun_smul a v := by simp only [Pi.smul_apply, smul_eq_mul]; ring
  exists_companion' := ⟨2 • B2, fun x y => by
    simp only [B2, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    ring⟩

private lemma Q2_apply (v : V2) : Q2 v = v 0 * v 0 + v 1 * v 1 := rfl

private lemma Q2_posDef : Q2.PosDef := by
  intro v hv
  rw [Q2_apply]
  by_contra hle
  have hle' : v 0 * v 0 + v 1 * v 1 ≤ 0 := not_lt.1 hle
  have h0 : v 0 * v 0 ≥ 0 := mul_self_nonneg (v 0)
  have h1 : v 1 * v 1 ≥ 0 := mul_self_nonneg (v 1)
  have h00 : v 0 * v 0 = 0 := le_antisymm (by linarith) h0
  have h11 : v 1 * v 1 = 0 := le_antisymm (by linarith) h1
  apply hv
  ext i
  fin_cases i
  · exact mul_self_eq_zero.1 h00
  · exact mul_self_eq_zero.1 h11

private def refl1 : V2 ≃ₗ[ℝ] V2 where
  toFun v := ![v 0, -v 1]
  invFun v := ![v 0, -v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [smul_eq_mul]

private def refl2 : V2 ≃ₗ[ℝ] V2 where
  toFun v := ![-v 0, v 1]
  invFun v := ![-v 0, v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [smul_eq_mul]

private lemma refl1_mem : refl1 ∈ orthogonal Q2 := by
  intro v
  rw [Q2_apply, Q2_apply]
  simp [refl1]

private lemma refl2_mem : refl2 ∈ orthogonal Q2 := by
  intro v
  rw [Q2_apply, Q2_apply]
  simp [refl2]

private def E1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
private def E2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def Zm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
private def Zinv : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

private lemma Zm_mul_Zinv : Zm * Zinv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Zm, Zinv]

private lemma Zinv_mul_Zm : Zinv * Zm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Zm, Zinv]

private def invM : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun M := Zm * M * Zinv
  map_one' := by simp [mul_one, Zm_mul_Zinv]
  map_mul' A B := by
    calc Zm * (A * B) * Zinv = Zm * (A * (1 * B)) * Zinv := by rw [one_mul]
      _ = Zm * (A * ((Zinv * Zm) * B)) * Zinv := by rw [Zinv_mul_Zm]
      _ = (Zm * A * Zinv) * (Zm * B * Zinv) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' A B := by simp [mul_add, add_mul]
  commutes' r := by
    rw [← Algebra.commutes r Zm, mul_assoc, Zm_mul_Zinv, mul_one]

private lemma invM_apply (M : Matrix (Fin 2) (Fin 2) ℂ) : invM M = Zm * M * Zinv := rfl

private noncomputable def liftMat (c : ℂ) (q : QuadraticForm ℝ V2)
    (hq : ∀ v : V2, (c * (v 0 : ℂ)) * (c * (v 0 : ℂ)) + (c * (v 1 : ℂ)) * (c * (v 1 : ℂ)) = (q v : ℂ)) :
    CliffordAlgebra q →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  CliffordAlgebra.lift q
    ⟨{ toFun := fun v => (c * (v 0 : ℂ)) • E1 + (c * (v 1 : ℂ)) • E2
       map_add' := fun x y => by
         ext i j
         fin_cases i <;> fin_cases j <;>
           simp [E1, E2, Pi.add_apply, Complex.ofReal_add] <;> ring
       map_smul' := fun r x => by
         ext i j
         fin_cases i <;> fin_cases j <;>
           simp [E1, E2, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul] <;> ring },
     fun v => by
       have hqv := hq v
       rw [Matrix.algebraMap_eq_diagonal]
       ext i j
       fin_cases i <;> fin_cases j <;>
         simp [E1, E2, Matrix.mul_apply, Fin.sum_univ_two, ← hqv] <;> ring⟩

private lemma liftMat_involute (c : ℂ) (q : QuadraticForm ℝ V2)
    (hq : ∀ v : V2, (c * (v 0 : ℂ)) * (c * (v 0 : ℂ)) + (c * (v 1 : ℂ)) * (c * (v 1 : ℂ)) = (q v : ℂ))
    (z : CliffordAlgebra q) :
    liftMat c q hq (CliffordAlgebra.involute z) = invM (liftMat c q hq z) := by
  have hcomp :
      (liftMat c q hq).comp (CliffordAlgebra.involute) = invM.comp (liftMat c q hq) := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    ext i j
    simp only [AlgHom.coe_comp, Function.comp_apply, LinearMap.coe_comp,
      AlgHom.toLinearMap_apply, CliffordAlgebra.involute_ι, map_neg, liftMat,
      CliffordAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk]
    change -((c * (v 0 : ℂ)) • E1 + (c * (v 1 : ℂ)) • E2) i j =
      (Zm * ((c * (v 0 : ℂ)) • E1 + (c * (v 1 : ℂ)) • E2) * Zinv) i j
    fin_cases i <;> fin_cases j <;>
      simp [E1, E2, Zm, Zinv, Matrix.mul_apply, Fin.sum_univ_two]
  exact congrArg (fun f : CliffordAlgebra q →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ => f z) hcomp

theorem OMA.solution : type_of% @OMA.S_mo_378115.main := by
  intro hmain
  let E := ℤˣ × orthogonal Q2
  let S : GroupExtension ℤˣ E (orthogonal Q2) :=
    { inl := { toFun := fun u => (u, 1), map_one' := rfl, map_mul' := fun _ _ => rfl }
      rightHom := { toFun := Prod.snd, map_one' := rfl, map_mul' := fun _ _ => rfl }
      inl_injective := fun a b h => (Prod.ext_iff.1 h).1
      range_inl_eq_ker_rightHom := by
        ext ⟨x, y⟩
        rw [MonoidHom.mem_range, MonoidHom.mem_ker]
        constructor
        · rintro ⟨u, hu⟩
          exact (Prod.ext_iff.1 hu).2.symm
        · intro hy
          exact ⟨x, Prod.ext rfl hy.symm⟩
      rightHom_surjective := fun y => ⟨(1, y), rfl⟩ }
  have hcent : S.inl.range ≤ Subgroup.center E := by
    rintro _ ⟨u, rfl⟩
    rw [Subgroup.mem_center_iff]
    rintro ⟨v, g⟩
    exact Prod.ext (mul_comm v u) ((mul_one g).trans (one_mul g).symm)
  obtain ⟨q, hq_or, j, _, _, _, hj_conj⟩ :=
    hmain V2 Q2 (Or.inl Q2_posDef) E S hcent
  have h_absurd : ∀ (c : ℂ) (hc_ne : c ≠ 0)
      (hq : ∀ v : V2, (c * (v 0 : ℂ)) * (c * (v 0 : ℂ)) + (c * (v 1 : ℂ)) * (c * (v 1 : ℂ)) = (q v : ℂ)),
      False := by
    intro c hc_ne hq
    let Φ := liftMat c q hq
    let a1 : E := (1, ⟨refl1, refl1_mem⟩)
    let a2 : E := (1, ⟨refl2, refl2_mem⟩)
    have ha12 : a1 * a2 = a2 * a1 := by
      refine Prod.ext rfl (Subtype.ext (LinearEquiv.ext fun v => ?_))
      change refl1 (refl2 v) = refl2 (refl1 v)
      ext k; fin_cases k <;> simp [refl1, refl2]
    have ha11 : a1 * a1 = 1 := by
      refine Prod.ext (mul_one (1 : ℤˣ)) (Subtype.ext (LinearEquiv.ext fun v => ?_))
      change refl1 (refl1 v) = v
      ext k; fin_cases k <;> simp [refl1]
    have ha22 : a2 * a2 = 1 := by
      refine Prod.ext (mul_one (1 : ℤˣ)) (Subtype.ext (LinearEquiv.ext fun v => ?_))
      change refl2 (refl2 v) = v
      ext k; fin_cases k <;> simp [refl2]
    let M1 := Φ (j a1)
    let M2 := Φ (j a2)
    have hM12 : M1 * M2 = M2 * M1 := by
      dsimp [M1, M2]
      rw [← map_mul Φ, ← map_mul j, ha12, map_mul j, map_mul Φ]
    have hM11 : M1 * M1 = 1 := by
      dsimp [M1]
      rw [← map_mul Φ, ← map_mul j, ha11, map_one j, map_one Φ]
    have hM22 : M2 * M2 = 1 := by
      dsimp [M2]
      rw [← map_mul Φ, ← map_mul j, ha22, map_one j, map_one Φ]
    let e1 : V2 := ![1, 0]
    let e2 : V2 := ![0, 1]
    have hΦ_conj : ∀ (a : E) (v : V2),
        Φ (CliffordAlgebra.ι q ((S.rightHom a).1 v)) * Φ (j a) =
        invM (Φ (j a)) * Φ (CliffordAlgebra.ι q v) := by
      intro a v
      have h := congrArg Φ (hj_conj a v)
      dsimp only [Φ] at h ⊢
      rwa [map_mul, map_mul, liftMat_involute] at h
    have h1_e1 := hΦ_conj a1 e1
    have h1_e2 := hΦ_conj a1 e2
    have h2_e1 := hΦ_conj a2 e1
    have h2_e2 := hΦ_conj a2 e2
    have hr1_e1 : (S.rightHom a1).1 e1 = e1 := by
      change refl1 e1 = e1
      ext i; fin_cases i <;> simp [refl1, e1]
    have hr1_e2 : (S.rightHom a1).1 e2 = -e2 := by
      change refl1 e2 = -e2
      ext i; fin_cases i <;> simp [refl1, e2]
    have hr2_e1 : (S.rightHom a2).1 e1 = -e1 := by
      change refl2 e1 = -e1
      ext i; fin_cases i <;> simp [refl2, e1]
    have hr2_e2 : (S.rightHom a2).1 e2 = e2 := by
      change refl2 e2 = e2
      ext i; fin_cases i <;> simp [refl2, e2]
    rw [hr1_e1] at h1_e1
    rw [hr1_e2] at h1_e2
    rw [hr2_e1] at h2_e1
    rw [hr2_e2] at h2_e2
    have hΦe1 : Φ (CliffordAlgebra.ι q e1) = c • E1 := by
      simp [Φ, liftMat, CliffordAlgebra.lift_ι_apply, e1]
    have hΦe2 : Φ (CliffordAlgebra.ι q e2) = c • E2 := by
      simp [Φ, liftMat, CliffordAlgebra.lift_ι_apply, e2]
    have hΦne1 : Φ (CliffordAlgebra.ι q (-e1)) = -(c • E1) := by
      rw [map_neg, map_neg, hΦe1]
    have hΦne2 : Φ (CliffordAlgebra.ι q (-e2)) = -(c • E2) := by
      rw [map_neg, map_neg, hΦe2]
    rw [hΦe1] at h1_e1
    rw [hΦne2, hΦe2] at h1_e2
    rw [hΦne1, hΦe1] at h2_e1
    rw [hΦe2] at h2_e2
    have h1e1_00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h1_e1
    have h1e1_01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h1_e1
    have h1e2_01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h1_e2
    have h2e1_00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h2_e1
    have h2e1_01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h2_e1
    have h2e2_00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h2_e2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.neg_apply, E1, E2, invM_apply, Zm, Zinv, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add,
      one_mul, zero_mul, neg_zero, neg_mul]
      at h1e1_00 h1e1_01 h1e2_01 h2e1_00 h2e1_01 h2e2_00
    have h2c_ne : (2 : ℂ) * c ≠ 0 := mul_ne_zero two_ne_zero hc_ne
    have hM1_00 : M1 0 0 = M1 1 1 := mul_left_cancel₀ hc_ne (by linear_combination h1e1_00)
    have hM1_01 : M1 0 1 = M1 1 0 := mul_left_cancel₀ hc_ne (by linear_combination h1e1_01)
    have hM1_11_zero : M1 1 1 = 0 :=
      (mul_eq_zero.1 (by linear_combination -h1e2_01 : 2 * c * M1 1 1 = 0)).resolve_left h2c_ne
    have hM1_00_zero : M1 0 0 = 0 := hM1_00.trans hM1_11_zero
    have hM2_10_zero : M2 1 0 = 0 :=
      (mul_eq_zero.1 (by linear_combination h2e2_00 : 2 * c * M2 1 0 = 0)).resolve_left h2c_ne
    have hM2_01_zero : M2 0 1 = 0 :=
      (mul_eq_zero.1 (by linear_combination -h2e1_01 - c * hM2_10_zero : c * M2 0 1 = 0)).resolve_left hc_ne
    have hM2_11_neg : M2 1 1 = -M2 0 0 := by
      have hsum : M2 0 0 + M2 1 1 = 0 :=
        (mul_eq_zero.1 (by linear_combination -h2e1_00 : c * (M2 0 0 + M2 1 1) = 0)).resolve_left hc_ne
      linear_combination hsum
    have hM11_00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hM11
    have hM22_00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hM22
    have hM12_01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hM12
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at hM11_00 hM22_00 hM12_01
    rw [hM1_00_zero, hM1_01] at hM11_00
    rw [hM2_01_zero, hM2_10_zero] at hM22_00
    rw [hM1_00_zero, hM1_01, hM2_01_zero, hM2_11_neg] at hM12_01
    have hb2 : M1 1 0 ^ 2 = 1 := by linear_combination hM11_00
    have hd2 : M2 0 0 ^ 2 = 1 := by linear_combination hM22_00
    have hbd : M1 1 0 * M2 0 0 = 0 := by
      have : 2 * (M1 1 0 * M2 0 0) = 0 := by linear_combination -hM12_01
      exact mul_left_cancel₀ (two_ne_zero (α := ℂ)) (by simpa using this)
    have h1eq0 : (1 : ℂ) = 0 := by
      have hsq : (M1 1 0 * M2 0 0) ^ 2 = M1 1 0 ^ 2 * M2 0 0 ^ 2 := by ring
      rw [hbd, zero_pow two_ne_zero, hb2, hd2, mul_one] at hsq
      exact hsq.symm
    exact one_ne_zero h1eq0
  rcases hq_or with rfl | rfl
  · refine h_absurd 1 one_ne_zero (fun v => ?_)
    rw [Q2_apply]
    push_cast
    ring
  · refine h_absurd Complex.I Complex.I_ne_zero (fun v => ?_)
    simp only [neg_apply, Q2_apply]
    push_cast
    linear_combination (v 0 : ℂ) ^ 2 * Complex.I_mul_I + (v 1 : ℂ) ^ 2 * Complex.I_mul_I

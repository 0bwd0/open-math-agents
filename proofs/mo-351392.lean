import OMAStatements.S_mo_351392
import Mathlib

open ValuativeRel

namespace OMA.S_mo_351392_proof

universe u

section Helpers

variable {F : Type u} [Field F] [ValuativeRel F]

private noncomputable abbrev O (F : Type u) [Field F] [ValuativeRel F] :=
  OMA.S_mo_351392.Integers F

private noncomputable abbrev res (F : Type u) [Field F] [ValuativeRel F] :
    O F →+* IsLocalRing.ResidueField (O F) :=
  IsLocalRing.residue (O F)

private lemma isUnit_iff_res_ne_zero (x : O F) : IsUnit x ↔ res F x ≠ 0 := by
  rw [ne_eq, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not]

private lemma valuation_eq_one_of_isUnit {x : O F} (hx : IsUnit x) :
    valuation F (x : F) = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have hx_le : valuation F ((u : O F) : F) ≤ 1 :=
    (Valuation.mem_valuationSubring_iff (valuation F) _).mp (u : O F).2
  have hy_le : valuation F (((u⁻¹ : (O F)ˣ) : O F) : F) ≤ 1 :=
    (Valuation.mem_valuationSubring_iff (valuation F) _).mp ((u⁻¹ : (O F)ˣ) : O F).2
  have hmul : valuation F ((u : O F) : F) * valuation F (((u⁻¹ : (O F)ˣ) : O F) : F) = 1 := by
    rw [← map_mul]
    have h1 : ((u : O F) : F) * (((u⁻¹ : (O F)ˣ) : O F) : F) = 1 := by
      exact_mod_cast (u.mul_inv : (u : O F) * ((u⁻¹ : (O F)ˣ) : O F) = 1)
    rw [h1, map_one]
  refine le_antisymm hx_le ?_
  by_contra hlt
  push Not at hlt
  have hlt1 : valuation F ((u : O F) : F) * valuation F (((u⁻¹ : (O F)ˣ) : O F) : F) < 1 := by
    calc valuation F ((u : O F) : F) * valuation F (((u⁻¹ : (O F)ˣ) : O F) : F)
        ≤ valuation F ((u : O F) : F) * 1 := mul_le_mul_of_nonneg_left hy_le zero_le
      _ = valuation F ((u : O F) : F) := mul_one _
      _ < 1 := hlt
  exact hlt1.ne hmul

private lemma isUnit_of_valuation_eq_one {x : O F} (hx : valuation F (x : F) = 1) :
    IsUnit x := by
  have hx0 : (x : F) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    exact zero_ne_one hx
  have hinv_mem : (x : F)⁻¹ ∈ O F := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hx, inv_one]
  let y : O F := ⟨(x : F)⁻¹, hinv_mem⟩
  refine isUnit_iff_exists_inv.mpr ⟨y, ?_⟩
  ext
  exact mul_inv_cancel₀ hx0

private lemma valuation_scale (γ : (ValueGroupWithZero F)ˣ) :
    valuation F (OMA.S_mo_351392.scale γ) = (γ : ValueGroupWithZero F) :=
  Classical.choose_spec (valuation_surjective (γ : ValueGroupWithZero F))

private lemma scale_ne_zero (γ : (ValueGroupWithZero F)ˣ) :
    OMA.S_mo_351392.scale γ ≠ 0 := by
  intro h0
  have hv := valuation_scale γ
  rw [h0, map_zero] at hv
  exact γ.ne_zero hv.symm

private lemma eq_of_valuation_scale_eq {γ₁ γ₂ : (ValueGroupWithZero F)ˣ}
    (h : valuation F (OMA.S_mo_351392.scale γ₁) =
      valuation F (OMA.S_mo_351392.scale γ₂)) : γ₁ = γ₂ := by
  rw [valuation_scale, valuation_scale] at h
  exact Units.ext h

private lemma integralConjugate_refl (A : Matrix (Fin 2) (Fin 2) F) :
    OMA.S_mo_351392.IntegralConjugate A A :=
  ⟨1, by simp⟩

private lemma integralConjugate_symm {A B : Matrix (Fin 2) (Fin 2) F}
    (h : OMA.S_mo_351392.IntegralConjugate A B) :
    OMA.S_mo_351392.IntegralConjugate B A := by
  obtain ⟨P, hP⟩ := h
  let f := (O F).toSubring.subtype
  let P_F := (P : Matrix (Fin 2) (Fin 2) (O F)).map f
  let P_inv_F := ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
    Matrix (Fin 2) (Fin 2) (O F)).map f
  have hL : P_inv_F * P_F = 1 := by
    rw [← Matrix.map_mul]
    have h1 : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
        Matrix (Fin 2) (Fin 2) (O F)) * (P : Matrix (Fin 2) (Fin 2) (O F)) = 1 := by
      exact_mod_cast P.inv_mul
    rw [h1]
    exact Matrix.map_one f (map_zero f) (map_one f)
  have hR : P_F * P_inv_F = 1 := by
    rw [← Matrix.map_mul]
    have h1 : (P : Matrix (Fin 2) (Fin 2) (O F)) *
        ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
          Matrix (Fin 2) (Fin 2) (O F)) = 1 := by
      exact_mod_cast P.mul_inv
    rw [h1]
    exact Matrix.map_one f (map_zero f) (map_one f)
  refine ⟨P⁻¹, ?_⟩
  dsimp only [P_inv_F, P_F, f] at hP hL hR ⊢
  calc B * P_inv_F = (P_inv_F * P_F) * (B * P_inv_F) := by rw [hL, one_mul]
    _ = P_inv_F * (P_F * B) * P_inv_F := by simp only [Matrix.mul_assoc]
    _ = P_inv_F * (A * P_F) * P_inv_F := by rw [hP]
    _ = P_inv_F * A * (P_F * P_inv_F) := by simp only [Matrix.mul_assoc]
    _ = P_inv_F * A := by rw [hR, Matrix.mul_one]

private lemma integralConjugate_trans {A B C : Matrix (Fin 2) (Fin 2) F}
    (h1 : OMA.S_mo_351392.IntegralConjugate A B)
    (h2 : OMA.S_mo_351392.IntegralConjugate B C) :
    OMA.S_mo_351392.IntegralConjugate A C := by
  obtain ⟨P, hP⟩ := h1
  obtain ⟨Q, hQ⟩ := h2
  let f := (O F).toSubring.subtype
  refine ⟨P * Q, ?_⟩
  let P_F := (P : Matrix (Fin 2) (Fin 2) (O F)).map f
  let Q_F := (Q : Matrix (Fin 2) (Fin 2) (O F)).map f
  have hPQ : ((P * Q : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
      Matrix (Fin 2) (Fin 2) (O F)).map f = P_F * Q_F := by
    rw [← Matrix.map_mul]
    rfl
  rw [hPQ]
  change A * (P_F * Q_F) = (P_F * Q_F) * C
  rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc, hQ, ← Matrix.mul_assoc]

private lemma gl_conj_mul_mem {P : Matrix.GeneralLinearGroup (Fin 2) (O F)}
    {M : Matrix (Fin 2) (Fin 2) F} (hM : ∀ i j, M i j ∈ O F) :
    let f := (O F).toSubring.subtype
    let P_F := (P : Matrix (Fin 2) (Fin 2) (O F)).map f
    let P_inv_F := ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
      Matrix (Fin 2) (Fin 2) (O F)).map f
    ∀ i j, (P_inv_F * M * P_F) i j ∈ O F := by
  intro f P_F P_inv_F i j
  let M₀ : Matrix (Fin 2) (Fin 2) (O F) := Matrix.of fun a b => ⟨M a b, hM a b⟩
  have hMeq : M = M₀.map f := by
    ext a b; rfl
  have heq : P_inv_F * M * P_F =
      (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) : Matrix (Fin 2) (Fin 2) (O F)) * M₀ *
        (P : Matrix (Fin 2) (Fin 2) (O F))).map f := by
    rw [hMeq, Matrix.map_mul, Matrix.map_mul]
  rw [heq]
  exact SetLike.coe_mem _

private lemma gl_conj_scalar_eq {P : Matrix.GeneralLinearGroup (Fin 2) (O F)}
    {a : F} :
    let f := (O F).toSubring.subtype
    let P_F := (P : Matrix (Fin 2) (Fin 2) (O F)).map f
    (a • (1 : Matrix (Fin 2) (Fin 2) F)) * P_F =
      P_F * (a • (1 : Matrix (Fin 2) (Fin 2) F)) := by
  simp

private lemma scalar_eq_of_conj {a b : F}
    (h : OMA.S_mo_351392.IntegralConjugate (a • (1 : Matrix (Fin 2) (Fin 2) F))
      (b • (1 : Matrix (Fin 2) (Fin 2) F))) : a = b := by
  obtain ⟨P, hP⟩ := h
  let f := (O F).toSubring.subtype
  let P_F := (P : Matrix (Fin 2) (Fin 2) (O F)).map f
  let P_inv_F := ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
    Matrix (Fin 2) (Fin 2) (O F)).map f
  have hR : P_F * P_inv_F = 1 := by
    rw [← Matrix.map_mul]
    have h1 : (P : Matrix (Fin 2) (Fin 2) (O F)) *
        ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
          Matrix (Fin 2) (Fin 2) (O F)) = 1 := by
      exact_mod_cast P.mul_inv
    rw [h1]
    exact Matrix.map_one f (map_zero f) (map_one f)
  have h1 : (a • (1 : Matrix (Fin 2) (Fin 2) F)) * (P_F * P_inv_F) =
      (b • (1 : Matrix (Fin 2) (Fin 2) F)) * (P_F * P_inv_F) := by
    calc (a • (1 : Matrix (Fin 2) (Fin 2) F)) * (P_F * P_inv_F)
        = ((a • (1 : Matrix (Fin 2) (Fin 2) F)) * P_F) * P_inv_F := by simp only [Matrix.mul_assoc]
      _ = (P_F * (b • (1 : Matrix (Fin 2) (Fin 2) F))) * P_inv_F := by rw [hP]
      _ = ((b • (1 : Matrix (Fin 2) (Fin 2) F)) * P_F) * P_inv_F := by rw [gl_conj_scalar_eq]
      _ = (b • (1 : Matrix (Fin 2) (Fin 2) F)) * (P_F * P_inv_F) := by simp only [Matrix.mul_assoc]
  rw [hR, Matrix.mul_one, Matrix.mul_one] at h1
  have h00 := congr_fun (congr_fun h1 0) 0
  simpa using h00

private lemma scalar_ne_conj_normalForm {a : F}
    {γ : (ValueGroupWithZero F)ˣ} {q : OMA.S_mo_351392.ScalarCoset F} {t d : O F}
    (h : OMA.S_mo_351392.IntegralConjugate (a • (1 : Matrix (Fin 2) (Fin 2) F))
      (OMA.S_mo_351392.normalForm γ q t d)) : False := by
  obtain ⟨P, hP⟩ := h
  let f := (O F).toSubring.subtype
  let P_F := (P : Matrix (Fin 2) (Fin 2) (O F)).map f
  let P_inv_F := ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
    Matrix (Fin 2) (Fin 2) (O F)).map f
  have hL : P_inv_F * P_F = 1 := by
    rw [← Matrix.map_mul]
    have h1 : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
        Matrix (Fin 2) (Fin 2) (O F)) * (P : Matrix (Fin 2) (Fin 2) (O F)) = 1 := by
      exact_mod_cast P.inv_mul
    rw [h1]
    exact Matrix.map_one f (map_zero f) (map_one f)
  have hB : a • (1 : Matrix (Fin 2) (Fin 2) F) = OMA.S_mo_351392.normalForm γ q t d := by
    calc a • (1 : Matrix (Fin 2) (Fin 2) F)
        = P_inv_F * P_F * (a • (1 : Matrix (Fin 2) (Fin 2) F)) := by rw [hL, Matrix.one_mul]
      _ = P_inv_F * ((a • (1 : Matrix (Fin 2) (Fin 2) F)) * P_F) := by
          rw [Matrix.mul_assoc, gl_conj_scalar_eq]
      _ = P_inv_F * (P_F * OMA.S_mo_351392.normalForm γ q t d) := by rw [hP]
      _ = OMA.S_mo_351392.normalForm γ q t d := by rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
  have h10 := congr_fun (congr_fun hB 1) 0
  simp only [OMA.S_mo_351392.normalForm, OMA.S_mo_351392.companion, Matrix.smul_apply,
    Matrix.add_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h10
  have hx := scale_ne_zero γ
  have h10' : 0 = OMA.S_mo_351392.scale γ * (0 + 1) := by simpa using h10
  simp only [zero_add, mul_one] at h10'
  exact hx h10'.symm

private lemma normalForm_valuation_not_lt
    {γ₁ γ₂ : (ValueGroupWithZero F)ˣ} {q₁ q₂ : OMA.S_mo_351392.ScalarCoset F}
    {t₁ d₁ t₂ d₂ : O F}
    (hlt : (γ₁ : ValueGroupWithZero F) < (γ₂ : ValueGroupWithZero F))
    (h : OMA.S_mo_351392.IntegralConjugate (OMA.S_mo_351392.normalForm γ₁ q₁ t₁ d₁)
      (OMA.S_mo_351392.normalForm γ₂ q₂ t₂ d₂)) : False := by
  obtain ⟨P, hP⟩ := h
  let f := (O F).toSubring.subtype
  let P_F := (P : Matrix (Fin 2) (Fin 2) (O F)).map f
  let P_inv_F := ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
    Matrix (Fin 2) (Fin 2) (O F)).map f
  have hL : P_inv_F * P_F = 1 := by
    rw [← Matrix.map_mul]
    have h1 : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
        Matrix (Fin 2) (Fin 2) (O F)) * (P : Matrix (Fin 2) (Fin 2) (O F)) = 1 := by
      exact_mod_cast P.inv_mul
    rw [h1]
    exact Matrix.map_one f (map_zero f) (map_one f)
  let x₁ := OMA.S_mo_351392.scale γ₁
  let x₂ := OMA.S_mo_351392.scale γ₂
  have hx₂ : x₂ ≠ 0 := scale_ne_zero γ₂
  let r_F : F := x₁ / x₂
  have hr_lt : valuation F r_F < 1 := by
    dsimp [r_F]
    rw [map_div₀, valuation_scale γ₁, valuation_scale γ₂, div_lt_one₀ (Units.zero_lt γ₂)]
    exact hlt
  have hr_mem : r_F ∈ O F := (Valuation.mem_valuationSubring_iff (valuation F) r_F).mpr hr_lt.le
  let r₀ : O F := ⟨r_F, hr_mem⟩
  have hr₀_res : res F r₀ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    have h1 := valuation_eq_one_of_isUnit hunit
    change valuation F r_F = 1 at h1
    exact hr_lt.ne h1
  let C₁ : Matrix (Fin 2) (Fin 2) F := OMA.S_mo_351392.companion (t₁ : F) (d₁ : F)
  let C₂ : Matrix (Fin 2) (Fin 2) F := OMA.S_mo_351392.companion (t₂ : F) (d₂ : F)
  have hC1_mem : ∀ i j, C₁ i j ∈ O F := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [C₁, OMA.S_mo_351392.companion]
  have hC2_mem : ∀ i j, C₂ i j ∈ O F := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [C₂, OMA.S_mo_351392.companion]
  have h_eq : (r_F • (q₁.out • (1 : Matrix (Fin 2) (Fin 2) F) + C₁)) * P_F =
      P_F * (q₂.out • (1 : Matrix (Fin 2) (Fin 2) F) + C₂) := by
    have h1 : x₂⁻¹ • (OMA.S_mo_351392.normalForm γ₁ q₁ t₁ d₁ * P_F) =
        x₂⁻¹ • (P_F * OMA.S_mo_351392.normalForm γ₂ q₂ t₂ d₂) := by rw [hP]
    simp only [OMA.S_mo_351392.normalForm, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
    change (x₂⁻¹ * x₁) • ((q₁.out • 1 + C₁) * P_F) =
      (x₂⁻¹ * x₂) • (P_F * (q₂.out • 1 + C₂)) at h1
    have hr' : x₂⁻¹ * x₁ = r_F := by dsimp [r_F]; ring
    rw [hr', inv_mul_cancel₀ hx₂, one_smul] at h1
    rw [← Matrix.smul_mul] at h1
    exact h1
  let lam : F := r_F * q₁.out - q₂.out
  have h_conj : P_inv_F * (r_F • C₁) * P_F + lam • (1 : Matrix (Fin 2) (Fin 2) F) = C₂ := by
    have h2 : P_inv_F * ((r_F • (q₁.out • 1 + C₁)) * P_F) =
        P_inv_F * (P_F * (q₂.out • 1 + C₂)) := by rw [h_eq]
    have h_lhs : P_inv_F * ((r_F • (q₁.out • (1 : Matrix (Fin 2) (Fin 2) F) + C₁)) * P_F) =
        P_inv_F * (r_F • C₁) * P_F + (r_F * q₁.out) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [smul_add, smul_smul, add_mul, Matrix.mul_add]
      have hs : P_inv_F * (((r_F * q₁.out) • (1 : Matrix (Fin 2) (Fin 2) F)) * P_F) =
          (r_F * q₁.out) • (1 : Matrix (Fin 2) (Fin 2) F) := by
        rw [gl_conj_scalar_eq, ← Matrix.mul_assoc, hL, Matrix.one_mul]
      rw [hs, Matrix.mul_assoc]
      abel
    have h_rhs : P_inv_F * (P_F * (q₂.out • (1 : Matrix (Fin 2) (Fin 2) F) + C₂)) =
        q₂.out • (1 : Matrix (Fin 2) (Fin 2) F) + C₂ := by
      rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
    rw [h_lhs, h_rhs] at h2
    dsimp [lam]
    rw [sub_smul]
    calc P_inv_F * (r_F • C₁) * P_F + ((r_F * q₁.out) • 1 - q₂.out • 1)
        = (P_inv_F * (r_F • C₁) * P_F + (r_F * q₁.out) • 1) - q₂.out • 1 := by abel
      _ = (q₂.out • 1 + C₂) - q₂.out • 1 := by rw [h2]
      _ = C₂ := by abel
  have hlam_mem : lam ∈ O F := by
    have hc : lam • (1 : Matrix (Fin 2) (Fin 2) F) = C₂ - P_inv_F * (r_F • C₁) * P_F := by
      rw [← h_conj]; abel
    have h_entry := congr_fun (congr_fun hc 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Matrix.sub_apply] at h_entry
    rw [h_entry]
    refine sub_mem (hC2_mem 0 0) ?_
    refine gl_conj_mul_mem ?_ 0 0
    intro i j
    exact mul_mem hr_mem (hC1_mem i j)
  let lam₀ : O F := ⟨lam, hlam_mem⟩
  let C₁₀ : Matrix (Fin 2) (Fin 2) (O F) := Matrix.of fun i j => ⟨C₁ i j, hC1_mem i j⟩
  let C₂₀ : Matrix (Fin 2) (Fin 2) (O F) := Matrix.of fun i j => ⟨C₂ i j, hC2_mem i j⟩
  have h_over_O : (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
        Matrix (Fin 2) (Fin 2) (O F)) * (r₀ • C₁₀) * (P : Matrix (Fin 2) (Fin 2) (O F)) +
      lam₀ • (1 : Matrix (Fin 2) (Fin 2) (O F))) = C₂₀ := by
    have h_map : ((((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
        Matrix (Fin 2) (Fin 2) (O F)) * (r₀ • C₁₀) * (P : Matrix (Fin 2) (Fin 2) (O F)) +
      lam₀ • (1 : Matrix (Fin 2) (Fin 2) (O F))).map f) =
        P_inv_F * (r_F • C₁) * P_F + lam • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext a b
      by_cases hab : a = b <;>
        simp [hab, P_inv_F, P_F, r₀, C₁₀, lam₀, f, Matrix.mul_apply, Matrix.one_apply,
          Fin.sum_univ_two] <;> ring
    ext i j
    exact congr_fun (congr_fun (h_map.trans h_conj) i) j
  have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) (O F) => (M.map (res F)) 1 0) h_over_O
  have hr₀_eq : (res F) r₀ = 0 := hr₀_res
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, Fin.sum_univ_two, map_add, map_mul, smul_eq_mul, Fin.isValue] at h10
  have h01_eq : (1 : O F) = 1 := rfl
  have hC20_10 : C₂₀ 1 0 = 1 := by ext; simp [C₂₀, C₂, OMA.S_mo_351392.companion]
  simp [hr₀_eq, hC20_10] at h10

private lemma normalForm_unique
    {γ₁ γ₂ : (ValueGroupWithZero F)ˣ} {q₁ q₂ : OMA.S_mo_351392.ScalarCoset F}
    {t₁ d₁ t₂ d₂ : O F}
    (h : OMA.S_mo_351392.IntegralConjugate (OMA.S_mo_351392.normalForm γ₁ q₁ t₁ d₁)
      (OMA.S_mo_351392.normalForm γ₂ q₂ t₂ d₂)) :
    OMA.S_mo_351392.normalForm γ₁ q₁ t₁ d₁ = OMA.S_mo_351392.normalForm γ₂ q₂ t₂ d₂ := by
  have hγ : γ₁ = γ₂ := by
    rcases lt_trichotomy (γ₁ : ValueGroupWithZero F) (γ₂ : ValueGroupWithZero F) with hlt | heq | hgt
    · exact absurd h (normalForm_valuation_not_lt hlt)
    · exact Units.ext heq
    · exact absurd (integralConjugate_symm h) (normalForm_valuation_not_lt hgt)
  subst hγ
  obtain ⟨P, hP⟩ := h
  let f := (O F).toSubring.subtype
  let P_F := (P : Matrix (Fin 2) (Fin 2) (O F)).map f
  let P_inv_F := ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
    Matrix (Fin 2) (Fin 2) (O F)).map f
  have hL : P_inv_F * P_F = 1 := by
    rw [← Matrix.map_mul]
    have h1 : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
        Matrix (Fin 2) (Fin 2) (O F)) * (P : Matrix (Fin 2) (Fin 2) (O F)) = 1 := by
      exact_mod_cast P.inv_mul
    rw [h1]
    exact Matrix.map_one f (map_zero f) (map_one f)
  have hR : P_F * P_inv_F = 1 := by
    rw [← Matrix.map_mul]
    have h1 : (P : Matrix (Fin 2) (Fin 2) (O F)) *
        ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
          Matrix (Fin 2) (Fin 2) (O F)) = 1 := by
      exact_mod_cast P.mul_inv
    rw [h1]
    exact Matrix.map_one f (map_zero f) (map_one f)
  let x := OMA.S_mo_351392.scale γ₁
  have hx : x ≠ 0 := scale_ne_zero γ₁
  let C₁ : Matrix (Fin 2) (Fin 2) F := OMA.S_mo_351392.companion (t₁ : F) (d₁ : F)
  let C₂ : Matrix (Fin 2) (Fin 2) F := OMA.S_mo_351392.companion (t₂ : F) (d₂ : F)
  have hC1_mem : ∀ i j, C₁ i j ∈ O F := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [C₁, OMA.S_mo_351392.companion]
  have hC2_mem : ∀ i j, C₂ i j ∈ O F := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [C₂, OMA.S_mo_351392.companion]
  have h_div : (q₁.out • (1 : Matrix (Fin 2) (Fin 2) F) + C₁) * P_F =
      P_F * (q₂.out • (1 : Matrix (Fin 2) (Fin 2) F) + C₂) := by
    have h1 : x⁻¹ • (OMA.S_mo_351392.normalForm γ₁ q₁ t₁ d₁ * P_F) =
        x⁻¹ • (P_F * OMA.S_mo_351392.normalForm γ₁ q₂ t₂ d₂) := by rw [hP]
    simp only [OMA.S_mo_351392.normalForm, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
    change (x⁻¹ * x) • ((q₁.out • 1 + C₁) * P_F) =
      (x⁻¹ * x) • (P_F * (q₂.out • 1 + C₂)) at h1
    rw [inv_mul_cancel₀ hx, one_smul, one_smul] at h1
    exact h1
  have h_conj : (q₁.out - q₂.out) • (1 : Matrix (Fin 2) (Fin 2) F) =
      C₂ - P_inv_F * C₁ * P_F := by
    have h2 : P_inv_F * ((q₁.out • (1 : Matrix (Fin 2) (Fin 2) F) + C₁) * P_F) =
        P_inv_F * (P_F * (q₂.out • (1 : Matrix (Fin 2) (Fin 2) F) + C₂)) := by rw [h_div]
    have h_lhs : P_inv_F * ((q₁.out • (1 : Matrix (Fin 2) (Fin 2) F) + C₁) * P_F) =
        q₁.out • (1 : Matrix (Fin 2) (Fin 2) F) + P_inv_F * C₁ * P_F := by
      rw [add_mul, Matrix.mul_add, gl_conj_scalar_eq, ← Matrix.mul_assoc, hL, Matrix.one_mul,
        Matrix.mul_assoc]
    have h_rhs : P_inv_F * (P_F * (q₂.out • (1 : Matrix (Fin 2) (Fin 2) F) + C₂)) =
        q₂.out • (1 : Matrix (Fin 2) (Fin 2) F) + C₂ := by
      rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
    rw [h_lhs, h_rhs] at h2
    rw [sub_smul]
    calc q₁.out • (1 : Matrix (Fin 2) (Fin 2) F) - q₂.out • 1
        = (q₁.out • 1 + P_inv_F * C₁ * P_F) - P_inv_F * C₁ * P_F - q₂.out • 1 := by abel
      _ = (q₂.out • 1 + C₂) - P_inv_F * C₁ * P_F - q₂.out • 1 := by rw [h2]
      _ = C₂ - P_inv_F * C₁ * P_F := by abel
  have hq_mem : q₁.out - q₂.out ∈ (O F).toSubring.toAddSubgroup := by
    have h00 := congr_fun (congr_fun h_conj 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Matrix.sub_apply] at h00
    rw [h00]
    exact sub_mem (hC2_mem 0 0) (gl_conj_mul_mem hC1_mem 0 0)
  have hq : q₁ = q₂ := by
    rw [← Quotient.out_eq' q₁, ← Quotient.out_eq' q₂]
    apply QuotientAddGroup.eq.mpr
    have hneg : -q₁.out + q₂.out ∈ (O F).toSubring.toAddSubgroup := by
      have : -q₁.out + q₂.out = -(q₁.out - q₂.out) := by ring
      rw [this]
      exact neg_mem hq_mem
    exact hneg
  subst hq
  have hC_eq : C₂ = P_inv_F * C₁ * P_F := by
    have h0 : (q₁.out - q₁.out) • (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by simp
    rw [h0] at h_conj
    exact sub_eq_zero.mp h_conj.symm
  have h_tr : C₂.trace = C₁.trace := by
    rw [hC_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  have h_det : C₂.det = C₁.det := by
    rw [hC_eq, Matrix.det_mul, Matrix.det_mul]
    have h_det_id : P_inv_F.det * P_F.det = 1 := by
      rw [← Matrix.det_mul, hL, Matrix.det_one]
    calc P_inv_F.det * C₁.det * P_F.det = (P_inv_F.det * P_F.det) * C₁.det := by ring
      _ = C₁.det := by rw [h_det_id, one_mul]
  have ht : t₁ = t₂ := by
    have ht' : (t₂ : F) = (t₁ : F) := by
      simpa [C₁, C₂, OMA.S_mo_351392.companion, Matrix.trace_fin_two] using h_tr
    exact Subtype.ext ht'.symm
  have hd : d₁ = d₂ := by
    have hd' : (d₂ : F) = (d₁ : F) := by
      simpa [C₁, C₂, OMA.S_mo_351392.companion, Matrix.det_fin_two] using h_det
    exact Subtype.ext hd'.symm
  rw [ht, hd]

private lemma non_scalar_exists_rep
    (A : Matrix (Fin 2) (Fin 2) F) (hA_det : A.det ≠ 0)
    (h_non : ¬ ∃ a : F, A = a • 1) :
    ∃ B : Matrix (Fin 2) (Fin 2) F,
      B.det ≠ 0 ∧ OMA.S_mo_351392.IsRepresentative B ∧ OMA.S_mo_351392.IntegralConjugate A B := by
  let D : Matrix (Fin 2) (Fin 2) F := A - (A 0 0) • 1
  have hD_00 : D 0 0 = 0 := by simp [D]
  have hD_ne : D ≠ 0 := by
    intro h0
    apply h_non
    refine ⟨A 0 0, ?_⟩
    exact sub_eq_zero.mp h0
  let v01 := valuation F (D 0 1)
  let v10 := valuation F (D 1 0)
  let v11 := valuation F (D 1 1)
  let vmax := max v01 (max v10 v11)
  have hvmax_ne : vmax ≠ 0 := by
    intro h0
    have h01 : v01 = 0 := le_antisymm (h0 ▸ le_max_left _ _) zero_le
    have h10 : v10 = 0 := le_antisymm (h0 ▸ le_trans (le_max_left _ _) (le_max_right _ _)) zero_le
    have h11 : v11 = 0 := le_antisymm (h0 ▸ le_trans (le_max_right _ _) (le_max_right _ _)) zero_le
    apply hD_ne
    ext i j
    fin_cases i <;> fin_cases j
    · exact hD_00
    · exact (Valuation.zero_iff (valuation F)).mp h01
    · exact (Valuation.zero_iff (valuation F)).mp h10
    · exact (Valuation.zero_iff (valuation F)).mp h11
  let γ : (ValueGroupWithZero F)ˣ := Units.mk0 vmax hvmax_ne
  let x : F := OMA.S_mo_351392.scale γ
  have hx0 : x ≠ 0 := scale_ne_zero γ
  have hvx : valuation F x = vmax := valuation_scale γ
  let C_F : Matrix (Fin 2) (Fin 2) F := x⁻¹ • D
  have hC_mem : ∀ i j, C_F i j ∈ O F := by
    intro i j
    rw [Valuation.mem_valuationSubring_iff]
    change valuation F (x⁻¹ * D i j) ≤ 1
    rw [map_mul, map_inv₀, hvx]
    have hle : valuation F (D i j) ≤ vmax := by
      fin_cases i <;> fin_cases j
      · change valuation F (D 0 0) ≤ vmax
        rw [hD_00, map_zero]; exact zero_le
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    calc (γ : ValueGroupWithZero F)⁻¹ * valuation F (D i j)
        ≤ (γ : ValueGroupWithZero F)⁻¹ * vmax := mul_le_mul_of_nonneg_left hle zero_le
      _ = 1 := inv_mul_cancel₀ hvmax_ne
  let C : Matrix (Fin 2) (Fin 2) (O F) := Matrix.of fun i j => ⟨C_F i j, hC_mem i j⟩
  have hC_00 : C 0 0 = 0 := by
    ext
    simp [C, C_F, hD_00]
  have hC_unit_exists : IsUnit (C 0 1) ∨ IsUnit (C 1 0) ∨ IsUnit (C 1 1) := by
    have hvmax_mem : vmax = v01 ∨ vmax = v10 ∨ vmax = v11 := by
      rcases max_choice v01 (max v10 v11) with h1 | h2
      · exact Or.inl h1
      · rcases max_choice v10 v11 with h3 | h4
        · exact Or.inr (Or.inl (h2.trans h3))
        · exact Or.inr (Or.inr (h2.trans h4))
    rcases hvmax_mem with h1 | h2 | h3
    · refine Or.inl (isUnit_of_valuation_eq_one ?_)
      change valuation F (x⁻¹ * D 0 1) = 1
      rw [map_mul, map_inv₀, hvx]
      change vmax⁻¹ * v01 = 1
      rw [← h1]
      exact inv_mul_cancel₀ hvmax_ne
    · refine Or.inr (Or.inl (isUnit_of_valuation_eq_one ?_))
      change valuation F (x⁻¹ * D 1 0) = 1
      rw [map_mul, map_inv₀, hvx]
      change vmax⁻¹ * v10 = 1
      rw [← h2]
      exact inv_mul_cancel₀ hvmax_ne
    · refine Or.inr (Or.inr (isUnit_of_valuation_eq_one ?_))
      change valuation F (x⁻¹ * D 1 1) = 1
      rw [map_mul, map_inv₀, hvx]
      change vmax⁻¹ * v11 = 1
      rw [← h3]
      exact inv_mul_cancel₀ hvmax_ne
  have hC_comp : ∃ P₀ : Matrix (Fin 2) (Fin 2) (O F), ∃ t₀ d₀ : O F,
      IsUnit P₀.det ∧ C * P₀ = P₀ * OMA.S_mo_351392.companion t₀ d₀ := by
    have hC_eq : C = !![0, C 0 1; C 1 0, C 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hC_00]
    by_cases h10 : IsUnit (C 1 0)
    · refine ⟨!![1, 0; 0, C 1 0], C 1 1, -(C 0 1 * C 1 0), ?_, ?_⟩
      · simpa [Matrix.det_fin_two] using h10
      · rw [hC_eq]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [OMA.S_mo_351392.companion, Matrix.mul_apply, Fin.sum_univ_two]
        try ring
    · by_cases h01 : IsUnit (C 0 1)
      · refine ⟨!![0, C 0 1; 1, C 1 1], C 1 1, -(C 1 0 * C 0 1), ?_, ?_⟩
        · simpa [Matrix.det_fin_two] using h01.neg
        · rw [hC_eq]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [OMA.S_mo_351392.companion, Matrix.mul_apply, Fin.sum_univ_two]
          try ring
      · have h11 : IsUnit (C 1 1) := by
          rcases hC_unit_exists with h | h | h
          · exact absurd h h01
          · exact absurd h h10
          · exact h
        refine ⟨!![1, C 0 1; 1, C 1 0 + C 1 1], C 1 1, -(C 0 1 * C 1 0), ?_, ?_⟩
        · rw [isUnit_iff_res_ne_zero]
          have hr10 : res F (C 1 0) = 0 := by
            by_contra hne; exact h10 ((isUnit_iff_res_ne_zero (C 1 0)).mpr hne)
          have hr01 : res F (C 0 1) = 0 := by
            by_contra hne; exact h01 ((isUnit_iff_res_ne_zero (C 0 1)).mpr hne)
          have hr11 : res F (C 1 1) ≠ 0 := (isUnit_iff_res_ne_zero (C 1 1)).mp h11
          rw [Matrix.det_fin_two]
          simp [hr10, hr01, hr11]
        · rw [hC_eq]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [OMA.S_mo_351392.companion, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  obtain ⟨P₀, t₀, d₀, hP₀_det, hP₀_eq⟩ := hC_comp
  let lam : F := A 0 0 / x
  let q : OMA.S_mo_351392.ScalarCoset F := QuotientAddGroup.mk lam
  have hu_mem : lam - q.out ∈ O F := by
    have hq_eq : QuotientAddGroup.mk q.out = q := Quotient.out_eq' q
    have hrel : -lam + q.out ∈ (O F).toSubring.toAddSubgroup :=
      QuotientAddGroup.eq.mp hq_eq.symm
    have hneg : -(-lam + q.out) ∈ (O F).toSubring.toAddSubgroup := neg_mem hrel
    have heq : -(-lam + q.out) = lam - q.out := by ring
    rwa [heq] at hneg
  let u : O F := ⟨lam - q.out, hu_mem⟩
  let E : Matrix (Fin 2) (Fin 2) (O F) := !![1, u; 0, 1]
  have hE_det : IsUnit E.det := by
    simp [E, Matrix.det_fin_two]
  let P_mat : Matrix (Fin 2) (Fin 2) (O F) := P₀ * E
  have hP_det : IsUnit P_mat.det := by
    rw [Matrix.det_mul]
    exact hP₀_det.mul hE_det
  let P : Matrix.GeneralLinearGroup (Fin 2) (O F) := Matrix.nonsingInvUnit P_mat hP_det
  let t : O F := t₀ + 2 * u
  let d : O F := d₀ + u * t₀ + u ^ 2
  have hE_eq : (u • (1 : Matrix (Fin 2) (Fin 2) (O F)) + OMA.S_mo_351392.companion t₀ d₀) * E =
      E * OMA.S_mo_351392.companion t d := by
    have h2 : ((2 : O F) : F) = 2 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, t, d, OMA.S_mo_351392.companion, Matrix.mul_apply, Fin.sum_univ_two, h2]
    all_goals ring
  have h_over_O : (u • (1 : Matrix (Fin 2) (Fin 2) (O F)) + C) * P_mat =
      P_mat * OMA.S_mo_351392.companion t d := by
    dsimp [P_mat]
    calc (u • (1 : Matrix (Fin 2) (Fin 2) (O F)) + C) * (P₀ * E)
        = u • (P₀ * E) + C * (P₀ * E) := by
            rw [add_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = (u • P₀ + C * P₀) * E := by
            rw [add_mul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (P₀ * (u • 1 + OMA.S_mo_351392.companion t₀ d₀)) * E := by
            rw [hP₀_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      _ = P₀ * ((u • 1 + OMA.S_mo_351392.companion t₀ d₀) * E) := by
            rw [Matrix.mul_assoc]
      _ = (P₀ * E) * OMA.S_mo_351392.companion t d := by
            rw [hE_eq, Matrix.mul_assoc]
  let f := (O F).toSubring.subtype
  let P_F := (P : Matrix (Fin 2) (Fin 2) (O F)).map f
  have hP_F_eq : (((u : F) • (1 : Matrix (Fin 2) (Fin 2) F) + C_F) * P_F) =
      P_F * OMA.S_mo_351392.companion (t : F) (d : F) := by
    have h1 := congrArg (Matrix.map · f) h_over_O
    have h_lhs_map : (u • (1 : Matrix (Fin 2) (Fin 2) (O F)) + C).map f =
        (u : F) • (1 : Matrix (Fin 2) (Fin 2) F) + C_F := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, f]
    have hcomp_map2 : (OMA.S_mo_351392.companion t d).map f =
        OMA.S_mo_351392.companion (t : F) (d : F) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_351392.companion, f]
    have h_map1 : ((u • (1 : Matrix (Fin 2) (Fin 2) (O F)) + C) * P_mat).map f =
        ((u • (1 : Matrix (Fin 2) (Fin 2) (O F)) + C).map f) * P_mat.map f := Matrix.map_mul
    have h_map2 : (P_mat * OMA.S_mo_351392.companion t d).map f =
        P_mat.map f * (OMA.S_mo_351392.companion t d).map f := Matrix.map_mul
    rw [h_map1, h_map2, h_lhs_map, hcomp_map2] at h1
    exact h1
  let B := OMA.S_mo_351392.normalForm γ q t d
  have h_conj : OMA.S_mo_351392.IntegralConjugate A B := by
    refine ⟨P, ?_⟩
    have hA_eq : A = x • (q.out • (1 : Matrix (Fin 2) (Fin 2) F) +
        ((u : F) • (1 : Matrix (Fin 2) (Fin 2) F) + C_F)) := by
      have hu_val : (u : F) = lam - q.out := rfl
      have hlam : x * lam = A 0 0 := mul_div_cancel₀ (A 0 0) hx0
      have hC_F : x • C_F = D := by
        dsimp [C_F]
        rw [smul_smul, mul_inv_cancel₀ hx0, one_smul]
      rw [smul_add, smul_add, hC_F, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      have h_scalar : x * q.out + x * (u : F) = A 0 0 := by
        rw [hu_val]
        calc x * q.out + x * (lam - q.out) = x * lam := by ring
          _ = A 0 0 := hlam
      rw [h_scalar]
      dsimp [D]
      abel
    calc A * P_F = (x • (q.out • (1 : Matrix (Fin 2) (Fin 2) F) +
          ((u : F) • 1 + C_F))) * P_F := by rw [hA_eq]
      _ = x • ((q.out • (1 : Matrix (Fin 2) (Fin 2) F)) * P_F +
          ((u : F) • 1 + C_F) * P_F) := by
          rw [Matrix.smul_mul, add_mul]
      _ = x • (P_F * (q.out • 1) + P_F * OMA.S_mo_351392.companion (t : F) (d : F)) := by
          rw [gl_conj_scalar_eq, hP_F_eq]
      _ = P_F * (x • (q.out • 1 + OMA.S_mo_351392.companion (t : F) (d : F))) := by
          rw [← Matrix.mul_add, Matrix.mul_smul]
      _ = P_F * B := rfl
  refine ⟨B, ?_, Or.inr ⟨γ, q, t, d, rfl⟩, h_conj⟩
  obtain ⟨P', hP'⟩ := h_conj
  have hP'_det : ((P' : Matrix (Fin 2) (Fin 2) (O F)).map f).det ≠ 0 := by
    let P'_inv_F := ((P'⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
      Matrix (Fin 2) (Fin 2) (O F)).map f
    have hR : ((P' : Matrix (Fin 2) (Fin 2) (O F)).map f) * P'_inv_F = 1 := by
      rw [← Matrix.map_mul]
      have h1 : (P' : Matrix (Fin 2) (Fin 2) (O F)) *
          ((P'⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (O F)) :
            Matrix (Fin 2) (Fin 2) (O F)) = 1 := by
        exact_mod_cast P'.mul_inv
      rw [h1]
      exact Matrix.map_one f (map_zero f) (map_one f)
    intro h0
    have h1 := congrArg Matrix.det hR
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  intro hB0
  have h_eq_det : A.det * ((P' : Matrix (Fin 2) (Fin 2) (O F)).map f).det =
      ((P' : Matrix (Fin 2) (Fin 2) (O F)).map f).det * B.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hP']
  rw [hB0, mul_zero] at h_eq_det
  exact (mul_eq_zero.mp h_eq_det).elim hA_det hP'_det

end Helpers

end OMA.S_mo_351392_proof

open OMA.S_mo_351392_proof in
theorem OMA.solution : type_of% @OMA.S_mo_351392.main := by
  intro F _ _ _ _ A hA_det
  have h_ex : ∃ B : Matrix (Fin 2) (Fin 2) F,
      B.det ≠ 0 ∧ OMA.S_mo_351392.IsRepresentative B ∧ OMA.S_mo_351392.IntegralConjugate A B := by
    by_cases h_sc : ∃ a : F, A = a • 1
    · obtain ⟨a, rfl⟩ := h_sc
      exact ⟨a • 1, hA_det, Or.inl ⟨a, rfl⟩, integralConjugate_refl _⟩
    · exact non_scalar_exists_rep A hA_det h_sc
  obtain ⟨B, hB_det, hB_rep, hB_conj⟩ := h_ex
  refine ⟨B, ⟨hB_det, hB_rep, hB_conj⟩, ?_⟩
  intro B' ⟨_, hB'_rep, hB'_conj⟩
  have h_conj : OMA.S_mo_351392.IntegralConjugate B' B :=
    integralConjugate_trans (integralConjugate_symm hB'_conj) hB_conj
  rcases hB'_rep with ⟨a', rfl⟩ | ⟨γ', q', t', d', rfl⟩ <;>
    rcases hB_rep with ⟨a, rfl⟩ | ⟨γ, q, t, d, rfl⟩
  · rw [scalar_eq_of_conj h_conj]
  · exact absurd h_conj scalar_ne_conj_normalForm
  · exact absurd (integralConjugate_symm h_conj) scalar_ne_conj_normalForm
  · exact normalForm_unique h_conj

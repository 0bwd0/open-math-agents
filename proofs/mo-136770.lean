import OMAStatements.S_mo_136770
import Mathlib

open scoped ComplexOrder ComplexConjugate Matrix
open MeasureTheory AddCircle Polynomial

namespace OMA.Mo136770

private lemma toCircle_one_surjective : Function.Surjective (@AddCircle.toCircle (1 : ℝ)) := by
  intro ζ
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
  refine ⟨((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [AddCircle.toCircle_apply_mk]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [div_one, mul_div_cancel₀ _ hpi]

private lemma circle_coe_zpow (ζ : Circle) (k : ℤ) :
    (((ζ ^ k : Circle) : ℂ)) = (ζ : ℂ) ^ k := by
  cases k with
  | ofNat m => simp
  | negSucc m => simp

private lemma fourier_one_eq_zpow (k : ℤ) (x : AddCircle (1 : ℝ)) :
    (fourier (T := (1 : ℝ)) k x : ℂ) = ((AddCircle.toCircle x : Circle) : ℂ) ^ k := by
  rw [fourier_apply, AddCircle.toCircle_zsmul, circle_coe_zpow]

private lemma star_circle_coe (ζ : Circle) :
    star (ζ : ℂ) = (ζ : ℂ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [RCLike.star_def, Complex.mul_conj', Circle.norm_coe]
  simp

private lemma star_circle_coe_zpow (ζ : Circle) (k : ℤ) :
    star ((ζ : ℂ) ^ k) = (ζ : ℂ) ^ (-k) := by
  rw [star_zpow₀, star_circle_coe, inv_zpow']

private lemma circle_coe_inv_zpow (ζ : Circle) (k : ℤ) :
    (((ζ⁻¹ : Circle) : ℂ)) ^ k = (ζ : ℂ) ^ (-k) := by
  rw [Circle.coe_inv, inv_zpow']

private lemma matrix_eq_sum_single {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    B = ∑ a : Fin n, ∑ b : Fin n, B a b • Matrix.single a b (1 : ℂ) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

private lemma map_matrix_entry {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    φ B i j = ∑ a : Fin n, ∑ b : Fin n, B a b * φ (Matrix.single a b (1 : ℂ)) i j := by
  conv_lhs => rw [matrix_eq_sum_single B]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private noncomputable def fourierProj {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    (k : ℤ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  haveI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  fun i j => fourierCoeff (fun x : AddCircle (1 : ℝ) => α (AddCircle.toCircle x) A i j) k

private lemma continuous_entry {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    (hα : ∀ A, Continuous fun ζ : Circle => α ζ A)
    (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    Continuous (fun x : AddCircle (1 : ℝ) => α (AddCircle.toCircle x) A i j) := by
  have h1 : Continuous (fun x : AddCircle (1 : ℝ) => α (AddCircle.toCircle x) A) :=
    (hα A).comp AddCircle.continuous_toCircle
  exact ((continuous_apply j).comp ((continuous_apply i).comp h1))

private lemma integrable_entry {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    (hα : ∀ A, Continuous fun ζ : Circle => α ζ A)
    (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
    Integrable (fun x : AddCircle (1 : ℝ) => α (AddCircle.toCircle x) A i j) haarAddCircle := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  exact (continuous_entry α hα A i j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma fourierProj_add {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    (hα : ∀ A, Continuous fun ζ : Circle => α ζ A)
    (k : ℤ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    fourierProj α k (A + B) = fourierProj α k A + fourierProj α k B := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  ext i j
  simp only [fourierProj, map_add, Matrix.add_apply]
  change fourierCoeff ((fun x : AddCircle (1 : ℝ) => α (AddCircle.toCircle x) A i j) +
    fun x : AddCircle (1 : ℝ) => α (AddCircle.toCircle x) B i j) k = _
  exact congr_fun (fourierCoeff.add (integrable_entry α hα A i j)
    (integrable_entry α hα B i j)) k

private lemma fourierProj_smul {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    (k : ℤ) (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    fourierProj α k (c • A) = c • fourierProj α k A := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  ext i j
  simp only [fourierProj, map_smul, Matrix.smul_apply, smul_eq_mul]
  exact fourierCoeff.const_mul (fun x : AddCircle (1 : ℝ) => α (AddCircle.toCircle x) A i j) c k

private noncomputable def fourierProjLin {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    (hα : ∀ A, Continuous fun ζ : Circle => α ζ A)
    (k : ℤ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := fourierProj α k
  map_add' := fourierProj_add α hα k
  map_smul' := fourierProj_smul α k

private lemma map_fourierProj {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    (hα : ∀ A, Continuous fun ζ : Circle => α ζ A)
    (k : ℤ) (ζ : Circle) (A : Matrix (Fin n) (Fin n) ℂ) :
    α ζ (fourierProj α k A) = (ζ : ℂ) ^ k • fourierProj α k A := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨y, rfl⟩ := toCircle_one_surjective ζ
  ext i j
  rw [map_matrix_entry]
  simp only [fourierProj, fourierCoeff, smul_eq_mul, Matrix.smul_apply]
  have hint : ∀ a b : Fin n,
      Integrable (fun t : AddCircle (1 : ℝ) =>
        fourier (-k) t * α (AddCircle.toCircle t) A a b *
          α (AddCircle.toCircle y) (Matrix.single a b (1 : ℂ)) i j) haarAddCircle := by
    intro a b
    exact ((integrable_entry α hα A a b).fourier_smul (-k)).mul_const _
  calc
    ∑ a : Fin n, ∑ b : Fin n,
        (∫ t : AddCircle (1 : ℝ), fourier (-k) t * α (AddCircle.toCircle t) A a b ∂haarAddCircle) *
          α (AddCircle.toCircle y) (Matrix.single a b (1 : ℂ)) i j
      = ∑ a : Fin n, ∑ b : Fin n,
          ∫ t : AddCircle (1 : ℝ),
            fourier (-k) t * α (AddCircle.toCircle t) A a b *
              α (AddCircle.toCircle y) (Matrix.single a b (1 : ℂ)) i j ∂haarAddCircle := by
        simp_rw [integral_mul_const]
    _ = ∫ t : AddCircle (1 : ℝ),
          ∑ a : Fin n, ∑ b : Fin n,
            fourier (-k) t * α (AddCircle.toCircle t) A a b *
              α (AddCircle.toCircle y) (Matrix.single a b (1 : ℂ)) i j ∂haarAddCircle := by
        rw [integral_finsetSum]
        · congr 1; ext t
          rw [integral_finsetSum]
          intro b _
          exact hint _ b
        · intro a _
          exact integrable_finsetSum _ fun b _ => hint a b
    _ = ∫ t : AddCircle (1 : ℝ),
          fourier (-k) t * α (AddCircle.toCircle (y + t)) A i j ∂haarAddCircle := by
        congr 1; ext t
        have hsum :
            ∑ a : Fin n, ∑ b : Fin n,
              fourier (-k) t * α (AddCircle.toCircle t) A a b *
                α (AddCircle.toCircle y) (Matrix.single a b (1 : ℂ)) i j =
            fourier (-k) t *
              ∑ a : Fin n, ∑ b : Fin n,
                α (AddCircle.toCircle t) A a b *
                  α (AddCircle.toCircle y) (Matrix.single a b (1 : ℂ)) i j := by
          simp_rw [Finset.mul_sum, mul_assoc]
        rw [hsum, ← map_matrix_entry (α (AddCircle.toCircle y)) (α (AddCircle.toCircle t) A) i j]
        have hmul : α (AddCircle.toCircle y) (α (AddCircle.toCircle t) A) =
            α (AddCircle.toCircle (y + t)) A := by
          rw [AddCircle.toCircle_add, map_mul]
          rfl
        rw [hmul]
    _ = ∫ t : AddCircle (1 : ℝ),
          fourier k y * (fourier (-k) (y + t) * α (AddCircle.toCircle (y + t)) A i j) ∂haarAddCircle := by
        congr 1; ext t
        have hf : fourier (T := (1 : ℝ)) (-k) t = fourier k y * fourier (-k) (y + t) := by
          rw [fourier_one_eq_zpow, fourier_one_eq_zpow, fourier_one_eq_zpow,
            AddCircle.toCircle_add, Circle.coe_mul, mul_zpow, ← mul_assoc,
            ← zpow_add₀ (Circle.coe_ne_zero _), add_neg_cancel, zpow_zero, one_mul]
        rw [hf, mul_assoc]
    _ = fourier k y *
          ∫ t : AddCircle (1 : ℝ),
            fourier (-k) (y + t) * α (AddCircle.toCircle (y + t)) A i j ∂haarAddCircle := by
        rw [integral_const_mul]
    _ = fourier k y *
          ∫ t : AddCircle (1 : ℝ),
            fourier (-k) t * α (AddCircle.toCircle t) A i j ∂haarAddCircle := by
        rw [integral_add_left_eq_self
          (fun t : AddCircle (1 : ℝ) => fourier (-k) t * α (AddCircle.toCircle t) A i j) y]
    _ = ((AddCircle.toCircle y : Circle) : ℂ) ^ k *
          ∫ t : AddCircle (1 : ℝ),
            fourier (-k) t * α (AddCircle.toCircle t) A i j ∂haarAddCircle := by
        rw [fourier_one_eq_zpow]

private def eigenspace {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    (k : ℤ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := { A | ∀ ζ : Circle, α ζ A = (ζ : ℂ) ^ k • A }
  zero_mem' := by intro ζ; simp
  add_mem' := by intro A B hA hB ζ; simp [hA ζ, hB ζ, smul_add]
  smul_mem' := by
    intro c A hA ζ
    rw [map_smul, hA ζ, smul_comm]

private lemma fourierProj_mem_eigenspace {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    (hα : ∀ A, Continuous fun ζ : Circle => α ζ A)
    (k : ℤ) (A : Matrix (Fin n) (Fin n) ℂ) :
    fourierProj α k A ∈ eigenspace α k :=
  fun ζ => map_fourierProj α hα k ζ A

private lemma fourierProj_of_mem_eigenspace {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    {j k : ℤ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ eigenspace α j) :
    fourierProj α k A = if k = j then A else 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  ext i m
  simp only [fourierProj]
  have hfun : (fun x : AddCircle (1 : ℝ) => α (AddCircle.toCircle x) A i m) =
      fun x : AddCircle (1 : ℝ) => A i m * fourier (T := (1 : ℝ)) j x := by
    ext x
    rw [hA (AddCircle.toCircle x), Matrix.smul_apply, smul_eq_mul, fourier_one_eq_zpow, mul_comm]
  rw [hfun, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  split_ifs <;> simp

private lemma one_mem_eigenspace_zero {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ eigenspace α 0 := by
  intro ζ; simp

private lemma mul_mem_eigenspace {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    {k j : ℤ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ eigenspace α k) (hB : B ∈ eigenspace α j) :
    A * B ∈ eigenspace α (k + j) := by
  intro ζ
  rw [map_mul, hA ζ, hB ζ, smul_mul_smul_comm, ← zpow_add₀ (Circle.coe_ne_zero ζ)]

private lemma star_mem_eigenspace {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    {k : ℤ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ eigenspace α k) :
    star A ∈ eigenspace α (-k) := by
  intro ζ
  rw [map_star, hA ζ, star_smul, star_circle_coe_zpow]

private lemma exists_finset_eigenspace_eq_bot {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    (hα : ∀ A, Continuous fun ζ : Circle => α ζ A) :
    ∃ K : Finset ℤ, ∀ k ∉ K, eigenspace α k = ⊥ := by
  let S : Set ℤ := { k | eigenspace α k ≠ ⊥ }
  have hSfin : S.Finite := by
    by_contra hinf
    set N := Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ)
    obtain ⟨t, htS, htcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have hchoose : ∀ k : t, ∃ A : Matrix (Fin n) (Fin n) ℂ, A ∈ eigenspace α k.1 ∧ A ≠ 0 := by
      intro k
      have hk : eigenspace α k.1 ≠ ⊥ := htS k.2
      exact Submodule.exists_mem_ne_zero_of_ne_bot hk
    choose f hfmem hfne using hchoose
    have hli : LinearIndependent ℂ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have h0 := congr_arg (fourierProjLin α hα k.1) hg
      simp only [map_zero, map_sum, map_smul, fourierProjLin, LinearMap.coe_mk, AddHom.coe_mk] at h0
      have h1 : ∀ x : t, fourierProj α k.1 (f x) = if k = x then f x else 0 := by
        intro x
        rw [fourierProj_of_mem_eigenspace α (hfmem x)]
        by_cases hkx : k = x
        · subst hkx; simp
        · have hval : k.1 ≠ x.1 := fun h => hkx (Subtype.ext h)
          simp [hkx, hval]
      simp_rw [h1] at h0
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
      exact (smul_eq_zero.mp h0).resolve_right (hfne k)
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, htcard] at hle
    omega
  refine ⟨hSfin.toFinset, ?_⟩
  intro k hk
  by_contra hne
  exact hk (hSfin.mem_toFinset.mpr hne)

private lemma sum_fourierProj_eq {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    (hα : ∀ A, Continuous fun ζ : Circle => α ζ A)
    {K : Finset ℤ} (hK : ∀ k ∉ K, eigenspace α k = ⊥)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ k ∈ K, fourierProj α k A = A := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  ext i j
  rw [Matrix.sum_apply]
  let f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun x => α (AddCircle.toCircle x) A i j, continuous_entry α hα A i j⟩
  have hzero : ∀ k ∉ K, fourierCoeff f k = 0 := by
    intro k hk
    have hmem : fourierProj α k A ∈ eigenspace α k := fourierProj_mem_eigenspace α hα k A
    rw [hK k hk, Submodule.mem_bot] at hmem
    exact congr_fun (congr_fun hmem i) j
  have hsum : Summable (fourierCoeff f) := summable_of_ne_finset_zero hzero
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum (0 : AddCircle (1 : ℝ))
  have hfin : HasSum (fun k : ℤ => fourierCoeff f k • fourier (T := (1 : ℝ)) k 0)
      (∑ k ∈ K, fourierCoeff f k • fourier (T := (1 : ℝ)) k 0) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by simp [hzero k hk]
  have heq := hfin.unique hpt
  simp only [fourier_eval_zero, smul_eq_mul, mul_one] at heq
  have hf0 : f 0 = A i j := by
    change α (AddCircle.toCircle (0 : AddCircle (1 : ℝ))) A i j = A i j
    have h0 : AddCircle.toCircle (0 : AddCircle (1 : ℝ)) = 1 := by
      rw [← AddCircle.coe_zero, AddCircle.toCircle_apply_mk]
      simp [Circle.exp_zero]
    rw [h0, map_one]
    rfl
  rw [hf0] at heq
  exact heq

private lemma aeval_mem_eigenspace_zero {n : ℕ}
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H ∈ eigenspace α 0) (q : ℝ[X]) :
    Polynomial.aeval H q ∈ eigenspace α 0 := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add]
    exact (eigenspace α 0).add_mem hp₁ hp₂
  | monomial m r =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow : H ^ m ∈ eigenspace α 0 := by
      induction m with
      | zero => simpa using one_mem_eigenspace_zero α
      | succ m ihm =>
        rw [pow_succ]
        simpa using mul_mem_eigenspace α ihm hH
    have hcast : (r : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) * H ^ m = (r : ℂ) • H ^ m := by
      ext i j
      simp [Complex.real_smul]
    rw [hcast]
    exact (eigenspace α 0).smul_mem (r : ℂ) hpow

private lemma aeval_isHermitian {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (q : ℝ[X]) :
    (Polynomial.aeval H q).IsHermitian := by
  change star (Polynomial.aeval H q) = Polynomial.aeval H q
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, star_add, hp₁, hp₂]
  | monomial m r =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow : star (H ^ m) = H ^ m := by
      rw [star_pow, show star H = H from hH]
    have hcast : (r : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) * H ^ m = (r : ℂ) • H ^ m := by
      ext i j; simp [Complex.real_smul]
    rw [hcast, star_smul, hpow]
    simp

private lemma aeval_commute {n : ℕ}
    {p H : Matrix (Fin n) (Fin n) ℂ} (hcomm : p * H = H * p) (q : ℝ[X]) :
    p * Polynomial.aeval H q = Polynomial.aeval H q * p := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, mul_add, add_mul, hp₁, hp₂]
  | monomial m r =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow : p * H ^ m = H ^ m * p := by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, ← mul_assoc, ihm, mul_assoc, hcomm, ← mul_assoc]
    have hcast : (r : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) * H ^ m = (r : ℂ) • H ^ m := by
      ext i j; simp [Complex.real_smul]
    rw [hcast, Matrix.mul_smul, Matrix.smul_mul, hpow]

private lemma aeval_mulVec_eigenvector {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℂ} {μ : ℝ}
    (hv : H *ᵥ v = (μ : ℂ) • v) (q : ℝ[X]) :
    (Polynomial.aeval H q) *ᵥ v = ((Polynomial.eval μ q : ℝ) : ℂ) • v := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, Matrix.add_mulVec, hp₁, hp₂, Polynomial.eval_add, Complex.ofReal_add, add_smul]
  | monomial m r =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Polynomial.eval_monomial]
    have hpow : H ^ m *ᵥ v = ((μ : ℂ) ^ m) • v := by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ihm, smul_smul, pow_succ']
    have hcast : (r : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) * H ^ m = (r : ℂ) • H ^ m := by
      ext i j; simp [Complex.real_smul]
    rw [hcast, Matrix.smul_mulVec, hpow, smul_smul]
    simp

private lemma star_mul_self_eq_zero_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    star X * X = 0 → X = 0 := by
  intro h
  ext i j
  have hdiag : (star X * X) j j = 0 := congr_fun (congr_fun h j) j
  rw [Matrix.mul_apply] at hdiag
  have hre := congr_arg Complex.re hdiag
  simp only [Complex.zero_re, Matrix.star_apply, RCLike.star_def, Complex.conj_mul',
    Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  have hterm : ‖X i j‖ ^ 2 = 0 := by
    have hge : ∀ a ∈ Finset.univ, (0 : ℝ) ≤ ‖X a j‖ ^ 2 :=
      fun a _ => sq_nonneg _
    exact (Finset.sum_eq_zero_iff_of_nonneg hge).mp hre i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm)

private lemma exists_rank_one_proj {n : ℕ} (hn : 0 < n)
    (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ))
    (hα : ∀ A, Continuous fun ζ : Circle => α ζ A)
    {K : Finset ℤ} (hK : ∀ k ∉ K, eigenspace α k = ⊥) :
    ∃ (p : Matrix (Fin n) (Fin n) ℂ) (v₀ : Fin n → ℂ),
      p ∈ eigenspace α 0 ∧
      p * p = p ∧
      p.IsHermitian ∧
      (∀ k ≠ 0, ∀ A ∈ eigenspace α k, p * A * p = 0) ∧
      (∑ i : Fin n, star (v₀ i) * v₀ i = 1) ∧
      (∀ i j : Fin n, p i j = v₀ i * star (v₀ j)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let IsGood (q : Matrix (Fin n) (Fin n) ℂ) : Prop :=
    q ∈ eigenspace α 0 ∧ q * q = q ∧ q.IsHermitian ∧ q ≠ 0
  have hex : ∃ r : ℕ, ∃ q : Matrix (Fin n) (Fin n) ℂ, IsGood q ∧ q.rank = r := by
    refine ⟨(1 : Matrix (Fin n) (Fin n) ℂ).rank, 1, ?_, rfl⟩
    exact ⟨one_mem_eigenspace_zero α, mul_one 1, Matrix.isHermitian_one, one_ne_zero⟩
  let rmin := Nat.find hex
  obtain ⟨p, hpGood, hprank⟩ := Nat.find_spec hex
  have hpMin : ∀ q : Matrix (Fin n) (Fin n) ℂ, IsGood q → p.rank ≤ q.rank := by
    intro q hq
    rw [hprank]
    exact Nat.find_min' hex ⟨q, hq, rfl⟩
  obtain ⟨hpE0, hpidem, hpherm, hpne⟩ := hpGood
  -- Step 2a: for Hermitian B ∈ E 0, p * B * p = c • p
  have h2a_herm : ∀ B ∈ eigenspace α 0, B.IsHermitian → ∃ μ : ℝ, p * B * p = (μ : ℂ) • p := by
    intro B hBE0 hBherm
    set H := p * B * p
    have hHE0 : H ∈ eigenspace α 0 := by
      have h1 := mul_mem_eigenspace α hpE0 hBE0
      have h2 := mul_mem_eigenspace α h1 hpE0
      simpa using h2
    have hHherm : H.IsHermitian := by
      change star (p * B * p) = p * B * p
      rw [star_mul, star_mul, show star p = p from hpherm, show star B = B from hBherm, mul_assoc]
    have hpH : p * H = H := by simp [H, ← mul_assoc, hpidem]
    have hHp : H * p = H := by simp [H, mul_assoc, hpidem]
    -- Find an eigenvector of H inside range p
    have hex_i0 : ∃ i₀ : Fin n, p *ᵥ ⇑(hHherm.eigenvectorBasis i₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hp0 : p = 0 := by
        apply Matrix.toEuclideanLin.injective
        apply hHherm.eigenvectorBasis.toBasis.ext
        intro i
        ext j
        simp [Matrix.toLpLin_apply, hall i]
      exact hpne hp0
    obtain ⟨i₀, hi₀⟩ := hex_i0
    set μ : ℝ := hHherm.eigenvalues i₀
    let e₀ : Fin n → ℂ := ⇑(hHherm.eigenvectorBasis i₀)
    have hHe₀ : H *ᵥ e₀ = (μ : ℂ) • e₀ := hHherm.mulVec_eigenvectorBasis i₀
    let v₀ : Fin n → ℂ := p *ᵥ e₀
    have hpv₀ : p *ᵥ v₀ = v₀ := by
      simp [v₀, Matrix.mulVec_mulVec, hpidem]
    have hHv₀ : H *ᵥ v₀ = (μ : ℂ) • v₀ := by
      calc
        H *ᵥ v₀ = (H * p) *ᵥ e₀ := by rw [Matrix.mulVec_mulVec]
        _ = H *ᵥ e₀ := by rw [hHp]
        _ = (p * H) *ᵥ e₀ := by rw [hpH]
        _ = p *ᵥ (H *ᵥ e₀) := by rw [← Matrix.mulVec_mulVec]
        _ = p *ᵥ ((μ : ℂ) • e₀) := by rw [hHe₀]
        _ = (μ : ℂ) • v₀ := by rw [Matrix.mulVec_smul]
    -- Lagrange interpolation polynomial for μ
    let S : Finset ℝ := (Finset.univ.image hHherm.eigenvalues).erase μ
    let L : ℝ[X] := ∏ lam ∈ S, (Polynomial.C ((μ - lam)⁻¹) * (Polynomial.X - Polynomial.C lam))
    have hLμ : Polynomial.eval μ L = 1 := by
      simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X]
      apply Finset.prod_eq_one
      intro lam hlam
      have hne : μ - lam ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hlam).symm
      exact inv_mul_cancel₀ hne
    have hLother : ∀ lam ∈ S, Polynomial.eval lam L = 0 := by
      intro lam hlam
      simp only [L, Polynomial.eval_prod]
      apply Finset.prod_eq_zero hlam
      simp
    set Q : Matrix (Fin n) (Fin n) ℂ := Polynomial.aeval H L
    have hQE0 : Q ∈ eigenspace α 0 := aeval_mem_eigenspace_zero α hHE0 L
    have hQherm : Q.IsHermitian := aeval_isHermitian hHherm L
    have hpQcomm : p * Q = Q * p := aeval_commute (by rw [hpH, hHp]) L
    have hQeig : ∀ i : Fin n, Q *ᵥ ⇑(hHherm.eigenvectorBasis i) =
        (if hHherm.eigenvalues i = μ then (1 : ℂ) else 0) • ⇑(hHherm.eigenvectorBasis i) := by
      intro i
      rw [aeval_mulVec_eigenvector (by simpa using hHherm.mulVec_eigenvectorBasis i)]
      split_ifs with h
      · rw [h, hLμ]; simp
      · have hmem : hHherm.eigenvalues i ∈ S :=
          Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        rw [hLother _ hmem]; simp
    have hQidem : Q * Q = Q := by
      apply Matrix.toEuclideanLin.injective
      apply hHherm.eigenvectorBasis.toBasis.ext
      intro i
      ext j
      change ((Q * Q) *ᵥ ⇑(hHherm.eigenvectorBasis i)) j = (Q *ᵥ ⇑(hHherm.eigenvectorBasis i)) j
      rw [← Matrix.mulVec_mulVec, hQeig i, Matrix.mulVec_smul, hQeig i, smul_smul]
      split_ifs <;> simp
    have hHQ : H * Q = (μ : ℂ) • Q := by
      apply Matrix.toEuclideanLin.injective
      apply hHherm.eigenvectorBasis.toBasis.ext
      intro i
      ext j
      change ((H * Q) *ᵥ ⇑(hHherm.eigenvectorBasis i)) j =
        (((μ : ℂ) • Q) *ᵥ ⇑(hHherm.eigenvectorBasis i)) j
      rw [← Matrix.mulVec_mulVec, hQeig i, Matrix.mulVec_smul, Matrix.smul_mulVec, hQeig i]
      split_ifs with h
      · rw [one_smul, one_smul,
          show H *ᵥ ⇑(hHherm.eigenvectorBasis i) =
            (hHherm.eigenvalues i : ℂ) • ⇑(hHherm.eigenvectorBasis i)
            from hHherm.mulVec_eigenvectorBasis i, h]
      · simp
    let q := p * Q
    have hqGood : IsGood q := by
      refine ⟨by simpa [q] using mul_mem_eigenspace α hpE0 hQE0, ?_, ?_, ?_⟩
      · calc
          q * q = p * (Q * p) * Q := by simp [q, mul_assoc]
          _ = p * (p * Q) * Q := by rw [hpQcomm]
          _ = (p * p) * (Q * Q) := by simp [mul_assoc]
          _ = q := by rw [hpidem, hQidem]
      · change star (p * Q) = p * Q
        rw [star_mul, show star Q = Q from hQherm, show star p = p from hpherm, ← hpQcomm]
      · intro hq0
        have hv : q *ᵥ v₀ = v₀ := by
          change (p * Q) *ᵥ v₀ = v₀
          rw [← Matrix.mulVec_mulVec, aeval_mulVec_eigenvector hHv₀ L, hLμ,
            Complex.ofReal_one, one_smul, hpv₀]
        rw [hq0, Matrix.zero_mulVec] at hv
        exact hi₀ hv.symm
    have hle_range : LinearMap.range q.mulVecLin ≤ LinearMap.range p.mulVecLin := by
      rintro _ ⟨w, rfl⟩
      exact ⟨Q *ᵥ w, by simp [q, Matrix.mulVec_mulVec]⟩
    have hrank_le : q.rank ≤ p.rank := Submodule.finrank_mono hle_range
    have hrank_eq : q.rank = p.rank := le_antisymm hrank_le (hpMin q hqGood)
    have hrange_eq : LinearMap.range q.mulVecLin = LinearMap.range p.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hle_range hrank_eq
    have hqp : p * Q = p := by
      apply Matrix.mulVec_injective
      ext w j
      have hw : p *ᵥ w ∈ LinearMap.range q.mulVecLin := by
        rw [hrange_eq]
        exact ⟨w, rfl⟩
      obtain ⟨u, hu⟩ := hw
      have hqu : q *ᵥ (p *ᵥ w) = p *ᵥ w := by
        rw [← hu, show q.mulVecLin u = q *ᵥ u from rfl, Matrix.mulVec_mulVec, hqGood.2.1]
      have hqp_mul : q * p = q := by
        calc
          q * p = p * (Q * p) := by simp [q, mul_assoc]
          _ = p * (p * Q) := by rw [hpQcomm]
          _ = (p * p) * Q := by rw [mul_assoc]
          _ = q := by rw [hpidem]
      rw [Matrix.mulVec_mulVec, hqp_mul] at hqu
      exact congr_fun hqu j
    refine ⟨μ, ?_⟩
    calc
      H = p * H := hpH.symm
      _ = p * (H * p) := by rw [hHp]
      _ = p * (H * (p * Q)) := by rw [hqp]
      _ = p * ((H * p) * Q) := by congr 1; rw [← Matrix.mul_assoc]
      _ = p * (H * Q) := by rw [hHp]
      _ = p * ((μ : ℂ) • Q) := by rw [hHQ]
      _ = (μ : ℂ) • (p * Q) := by rw [Matrix.mul_smul]
      _ = (μ : ℂ) • p := by rw [hqp]
  -- Step 2a (general A ∈ E 0)
  have h2a : ∀ A ∈ eigenspace α 0, ∃ c : ℂ, p * A * p = c • p := by
    intro A hAE0
    have hstarE0 : star A ∈ eigenspace α 0 := by simpa using star_mem_eigenspace α hAE0
    let A₁ : Matrix (Fin n) (Fin n) ℂ := (2 : ℂ)⁻¹ • (A + star A)
    let A₂ : Matrix (Fin n) (Fin n) ℂ := (2 : ℂ)⁻¹ • (Complex.I • (star A - A))
    have hA₁E0 : A₁ ∈ eigenspace α 0 :=
      (eigenspace α 0).smul_mem _ ((eigenspace α 0).add_mem hAE0 hstarE0)
    have hA₂E0 : A₂ ∈ eigenspace α 0 :=
      (eigenspace α 0).smul_mem _ ((eigenspace α 0).smul_mem _ ((eigenspace α 0).sub_mem hstarE0 hAE0))
    have hA₁herm : A₁.IsHermitian := by
      change star A₁ = A₁
      simp [A₁, star_add, add_comm]
    have hA₂herm : A₂.IsHermitian := by
      change star A₂ = A₂
      simp only [A₂, star_smul, star_sub, star_star, Complex.star_def, map_inv₀, map_ofNat,
        Complex.conj_I, neg_smul, smul_neg]
      rw [← smul_neg, ← smul_neg, neg_sub]
    obtain ⟨μ₁, hμ₁⟩ := h2a_herm A₁ hA₁E0 hA₁herm
    obtain ⟨μ₂, hμ₂⟩ := h2a_herm A₂ hA₂E0 hA₂herm
    have hdecomp : A = A₁ + Complex.I • A₂ := by
      ext i j
      simp only [A₁, A₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      simp [Complex.I_sq]
      ring
    refine ⟨(μ₁ : ℂ) + Complex.I * (μ₂ : ℂ), ?_⟩
    calc
      p * A * p = p * (A₁ + Complex.I • A₂) * p := by rw [hdecomp]
      _ = p * A₁ * p + p * (Complex.I • A₂) * p := by rw [mul_add, add_mul]
      _ = p * A₁ * p + Complex.I • (p * A₂ * p) := by
          congr 1
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (μ₁ : ℂ) • p + Complex.I • ((μ₂ : ℂ) • p) := by rw [hμ₁, hμ₂]
      _ = ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)) • p := by rw [smul_smul, add_smul]
  -- Step 2b: for k ≠ 0 and A ∈ E k, p * A * p = 0
  have h2b : ∀ k ≠ 0, ∀ A ∈ eigenspace α k, p * A * p = 0 := by
    intro k hk A hAEk
    set X := p * A * p
    have hXE : X ∈ eigenspace α k := by
      have h1 := mul_mem_eigenspace α hpE0 hAEk
      have h2 := mul_mem_eigenspace α h1 hpE0
      simpa using h2
    have hpX : p * X = X := by simp [X, ← mul_assoc, hpidem]
    have hXp : X * p = X := by simp [X, mul_assoc, hpidem]
    have hpowE : ∀ m : ℕ, 1 ≤ m → X ^ m ∈ eigenspace α ((m : ℤ) * k) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simpa using hXE
        | succ m =>
          have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
          rw [pow_succ]
          have hmul := mul_mem_eigenspace α (ih hm1) hXE
          convert hmul using 2
          push_cast
          ring
    let m : ℕ := K.sup Int.natAbs + 1
    have hm1 : 1 ≤ m := Nat.succ_pos _
    have hmk_not_mem : (m : ℤ) * k ∉ K := by
      intro hmem
      have hle : ((m : ℤ) * k).natAbs ≤ K.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hmem
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hle
      have hkpos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
      have hge : m ≤ m * k.natAbs := Nat.le_mul_of_pos_right m hkpos
      omega
    have hXm0 : X ^ m = 0 := by
      have hmem := hpowE m hm1
      rw [hK _ hmk_not_mem, Submodule.mem_bot] at hmem
      exact hmem
    have hstarXX_E0 : star X * X ∈ eigenspace α 0 := by
      simpa using mul_mem_eigenspace α (star_mem_eigenspace α hXE) hXE
    obtain ⟨c, hc⟩ := h2a (star X * X) hstarXX_E0
    have hstarXX : star X * X = c • p := by
      have hleft : p * (star X * X) * p = star X * X := by
        have hpstarX : p * star X = star X := by
          calc
            p * star X = star p * star X := by rw [show star p = p from hpherm]
            _ = star (X * p) := (star_mul X p).symm
            _ = star X := by rw [hXp]
        calc
          p * (star X * X) * p = (p * star X) * (X * p) := by simp [mul_assoc]
          _ = star X * X := by rw [hpstarX, hXp]
      rwa [hleft] at hc
    have hpow_star : ∀ t : ℕ, 1 ≤ t → star (X ^ t) * X ^ t = c ^ t • p := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        cases t with
        | zero => simpa using hstarXX
        | succ t =>
          have ht1 : 1 ≤ t + 1 := Nat.succ_pos t
          rw [pow_succ, star_mul]
          calc
            star X * star (X ^ (t + 1)) * (X ^ (t + 1) * X)
              = star X * (star (X ^ (t + 1)) * X ^ (t + 1)) * X := by simp [mul_assoc]
            _ = star X * (c ^ (t + 1) • p) * X := by rw [ih ht1]
            _ = c ^ (t + 1) • (star X * (p * X)) := by simp [mul_assoc]
            _ = c ^ (t + 1) • (star X * X) := by rw [hpX]
            _ = c ^ (t + 1) • (c • p) := by rw [hstarXX]
            _ = c ^ (t + 2) • p := by rw [smul_smul, ← pow_succ]
    have hcm : c ^ m • p = 0 := by
      rw [← hpow_star m hm1, hXm0, star_zero, zero_mul]
    have hc0 : c = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hcm).resolve_right hpne)
    rw [hc0, zero_smul] at hstarXX
    exact star_mul_self_eq_zero_iff X hstarXX
  -- Step 2c: p * M * p = c • p for all M, hence p = v₀ v₀*
  have h2c_all : ∀ M : Matrix (Fin n) (Fin n) ℂ, ∃ c : ℂ, p * M * p = c • p := by
    intro M
    have hsum := sum_fourierProj_eq α hα hK M
    have hpMp : p * M * p = ∑ k ∈ K, p * fourierProj α k M * p := by
      conv_lhs => rw [← hsum]
      rw [Matrix.mul_sum, Matrix.sum_mul]
    by_cases h0K : (0 : ℤ) ∈ K
    · have hsingle : p * M * p = p * fourierProj α 0 M * p := by
        rw [hpMp]
        rw [Finset.sum_eq_single (0 : ℤ)]
        · intro k _ hk
          exact h2b k hk (fourierProj α k M) (fourierProj_mem_eigenspace α hα k M)
        · intro h; exact False.elim (h h0K)
      rw [hsingle]
      exact h2a (fourierProj α 0 M) (fourierProj_mem_eigenspace α hα 0 M)
    · refine ⟨0, ?_⟩
      rw [hpMp, zero_smul]
      apply Finset.sum_eq_zero
      intro k hk
      have hkne : k ≠ 0 := fun h => h0K (h ▸ hk)
      exact h2b k hkne (fourierProj α k M) (fourierProj_mem_eigenspace α hα k M)
  have hex_nz : ∃ k₀ l₀ : Fin n, p k₀ l₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hpne (by ext i j; exact hall i j)
  obtain ⟨k₀, l₀, hkl₀⟩ := hex_nz
  have hdiag_eq : p k₀ k₀ = ∑ j : Fin n, ((‖p k₀ j‖ ^ 2 : ℝ) : ℂ) := by
    have hpp : (p * star p) k₀ k₀ = p k₀ k₀ := by
      rw [show star p = p from hpherm, hpidem]
    rw [← hpp, Matrix.mul_apply]
    congr 1; ext j
    rw [Matrix.star_apply, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  set r : ℝ := ∑ j : Fin n, ‖p k₀ j‖ ^ 2
  have hr_pos : 0 < r := by
    have hpos_term : 0 < ‖p k₀ l₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hkl₀)
    have hle : ‖p k₀ l₀‖ ^ 2 ≤ r :=
      Finset.single_le_sum (f := fun j => ‖p k₀ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ l₀)
    linarith
  have hp_k0k0 : p k₀ k₀ = (r : ℂ) := by
    rw [hdiag_eq, Complex.ofReal_sum]
  have hp_k0k0_ne : p k₀ k₀ ≠ 0 := by
    rw [hp_k0k0]
    exact Complex.ofReal_ne_zero.mpr hr_pos.ne'
  obtain ⟨c, hc⟩ := h2c_all (Matrix.single k₀ k₀ (1 : ℂ))
  have hentry : ∀ i j : Fin n, (p * Matrix.single k₀ k₀ (1 : ℂ) * p) i j = p i k₀ * p k₀ j := by
    intro i j
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  have hc_eq : c = p k₀ k₀ := by
    have h0 := congr_fun (congr_fun hc k₀) k₀
    rw [hentry k₀ k₀, Matrix.smul_apply, smul_eq_mul] at h0
    exact (mul_right_cancel₀ hp_k0k0_ne h0).symm
  have hprod : ∀ i j : Fin n, p i k₀ * p k₀ j = (r : ℂ) * p i j := by
    intro i j
    have h0 := congr_fun (congr_fun hc i) j
    rw [hentry i j, hc_eq, hp_k0k0, Matrix.smul_apply, smul_eq_mul] at h0
    exact h0
  let v₀ : Fin n → ℂ := fun i => ((Real.sqrt r : ℝ) : ℂ)⁻¹ * p i k₀
  have hsqrt_sq : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr_pos.le]
  have hp_star_entry : ∀ i j : Fin n, star (p i j) = p j i := by
    intro i j
    have h0 := congr_fun (congr_fun (show star p = p from hpherm) j) i
    simpa [Matrix.star_apply] using h0
  have hv₀_outer : ∀ i j : Fin n, p i j = v₀ i * star (v₀ j) := by
    intro i j
    simp only [v₀, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, hp_star_entry]
    calc
      p i j = (r : ℂ)⁻¹ * ((r : ℂ) * p i j) := by
        rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
      _ = (((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ))⁻¹ * (p i k₀ * p k₀ j) := by
        rw [hsqrt_sq, hprod i j]
      _ = ((Real.sqrt r : ℝ) : ℂ)⁻¹ * p i k₀ * (((Real.sqrt r : ℝ) : ℂ)⁻¹ * p k₀ j) := by
        rw [mul_inv]
        ring
  have hv₀_norm : ∑ i : Fin n, star (v₀ i) * v₀ i = 1 := by
    have hsum_eq : ∑ i : Fin n, star (v₀ i) * v₀ i =
        (r : ℂ)⁻¹ * ∑ i : Fin n, p k₀ i * p i k₀ := by
      rw [Finset.mul_sum]
      congr 1; ext i
      simp only [v₀, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, hp_star_entry]
      rw [← hsqrt_sq, mul_inv]
      ring
    rw [hsum_eq]
    have hpp : ∑ i : Fin n, p k₀ i * p i k₀ = (r : ℂ) := by
      have h0 : (p * p) k₀ k₀ = p k₀ k₀ := by rw [hpidem]
      rw [Matrix.mul_apply] at h0
      rw [h0, hp_k0k0]
    rw [hpp, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
  exact ⟨p, v₀, hpE0, hpidem, hpherm, h2b, hv₀_norm, hv₀_outer⟩

end OMA.Mo136770

theorem OMA.solution : type_of% @OMA.S_mo_136770.main := by
  classical
  intro n α hα
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, continuous_const, ?_⟩
    intro ζ A
    exact Subsingleton.elim _ _
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨K, hK⟩ := OMA.Mo136770.exists_finset_eigenspace_eq_bot α hα
    obtain ⟨p, v₀, hpE0, hpidem, hpherm, hp_kill, hv₀_norm, hp_outer⟩ :=
      OMA.Mo136770.exists_rank_one_proj hnpos α hα hK
    have hpv₀ : p *ᵥ v₀ = v₀ := by
      ext i
      simp only [Matrix.mulVec, dotProduct, hp_outer, mul_assoc]
      rw [← Finset.mul_sum, hv₀_norm, mul_one]
    -- Map A ↦ toLp 2 (A *ᵥ v₀)
    let evalV₀ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
      { toFun := fun A => WithLp.toLp 2 (A *ᵥ v₀)
        map_add' := fun A B => by ext i; simp [Matrix.add_mulVec]
        map_smul' := fun c A => by ext i; simp [Matrix.smul_mulVec] }
    let V : ℤ → Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
      fun k => Submodule.map evalV₀ (OMA.Mo136770.eigenspace α k)
    -- Pairwise orthogonality of V k and V j for k ≠ j
    have hV_ortho : ∀ k j : ℤ, k ≠ j → ∀ x ∈ V k, ∀ y ∈ V j, inner ℂ x y = 0 := by
      intro k j hkj x hx y hy
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨B, hB, rfl⟩ := hy
      have hAB : star A * B ∈ OMA.Mo136770.eigenspace α (-k + j) :=
        OMA.Mo136770.mul_mem_eigenspace α (OMA.Mo136770.star_mem_eigenspace α hA) hB
      have hkj' : -k + j ≠ 0 := by omega
      have hzero : p * (star A * B) * p = 0 := hp_kill (-k + j) hkj' (star A * B) hAB
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change (star (A *ᵥ v₀)) ⬝ᵥ (B *ᵥ v₀) = 0
      calc
        (star (A *ᵥ v₀)) ⬝ᵥ (B *ᵥ v₀)
          = (star v₀ ᵥ* star A) ⬝ᵥ (B *ᵥ v₀) := by
              rw [Matrix.star_mulVec]; rfl
        _ = star v₀ ⬝ᵥ ((star A * B) *ᵥ v₀) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
              simp [Matrix.dotProduct_mulVec]
        _ = star v₀ ⬝ᵥ ((star A * B) *ᵥ (p *ᵥ v₀)) := by
              rw [hpv₀]
        _ = (star v₀ ᵥ* p) ⬝ᵥ ((star A * B * p) *ᵥ v₀) := by
              have hstar_pv₀ : star v₀ ᵥ* p = star v₀ := by
                calc
                  star v₀ ᵥ* p = star v₀ ᵥ* pᴴ := by rw [hpherm]
                  _ = star (p *ᵥ v₀) := (Matrix.star_mulVec p v₀).symm
                  _ = star v₀ := by rw [hpv₀]
              rw [hstar_pv₀, Matrix.mulVec_mulVec]
        _ = star v₀ ⬝ᵥ ((p * (star A * B) * p) *ᵥ v₀) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
              simp [mul_assoc]
        _ = 0 := by
              rw [hzero, Matrix.zero_mulVec, dotProduct_zero]
    -- Every vector w decomposes as ∑ k ∈ K, f k with f k ∈ V k
    have hV_span : ∀ w : EuclideanSpace ℂ (Fin n),
        ∃ f : ℤ → EuclideanSpace ℂ (Fin n), (∀ k ∈ K, f k ∈ V k) ∧ ∑ k ∈ K, f k = w := by
      intro w
      let M : Matrix (Fin n) (Fin n) ℂ := fun i j => w.ofLp i * star (v₀ j)
      have hMv₀ : M *ᵥ v₀ = w.ofLp := by
        ext i
        simp only [M, Matrix.mulVec, dotProduct, mul_assoc]
        rw [← Finset.mul_sum, hv₀_norm, mul_one]
      refine ⟨fun k => evalV₀ (OMA.Mo136770.fourierProj α k M), ?_, ?_⟩
      · intro k _
        exact ⟨OMA.Mo136770.fourierProj α k M,
          OMA.Mo136770.fourierProj_mem_eigenspace α hα k M, rfl⟩
      · rw [← map_sum, OMA.Mo136770.sum_fourierProj_eq α hα hK M]
        ext i
        exact congr_fun hMv₀ i
    -- Orthogonal projections Q k
    let Q : ℤ → Matrix (Fin n) (Fin n) ℂ :=
      fun k => Matrix.toEuclideanLin.symm ((V k).starProjection.toLinearMap)
    have hQ_apply : ∀ k : ℤ, ∀ w : EuclideanSpace ℂ (Fin n),
        WithLp.toLp 2 (Q k *ᵥ w.ofLp) = (V k).starProjection w := by
      intro k w
      change Matrix.toEuclideanLin (Q k) w = (V k).starProjection w
      simp [Q]
    have hQ_mem : ∀ k : ℤ, ∀ w ∈ V k, Q k *ᵥ w.ofLp = w.ofLp := by
      intro k w hw
      have h1 := hQ_apply k w
      rw [(Submodule.starProjection_eq_self_iff (K := V k)).mpr hw] at h1
      exact congr_arg WithLp.ofLp h1
    have hQ_ne : ∀ k j : ℤ, k ≠ j → ∀ w ∈ V j, Q k *ᵥ w.ofLp = 0 := by
      intro k j hkj w hw
      have h1 := hQ_apply k w
      have hortho : w ∈ (V k)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro x hx
        exact hV_ortho k j hkj x hx w hw
      have h0 : (V k).starProjection w = 0 := by
        have hker : w ∈ (V k).starProjection.ker := by
          rw [Submodule.ker_starProjection]
          exact hortho
        exact hker
      rw [h0] at h1
      exact congr_arg WithLp.ofLp h1
    have hQ_sum : ∑ k ∈ K, Q k = 1 := by
      apply Matrix.mulVec_injective
      ext v i
      let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
      obtain ⟨f, hfmem, hfsum⟩ := hV_span w
      have hcalc : (∑ k ∈ K, Q k) *ᵥ w.ofLp = w.ofLp := by
        rw [Matrix.sum_mulVec]
        have hterm : ∀ k ∈ K, Q k *ᵥ w.ofLp = (f k).ofLp := by
          intro k hk
          rw [← hfsum]
          have hof : (∑ j ∈ K, f j).ofLp = ∑ j ∈ K, (f j).ofLp := by
            ext m; simp
          rw [hof, Matrix.mulVec_sum]
          rw [Finset.sum_eq_single k]
          · exact hQ_mem k (f k) (hfmem k hk)
          · intro j hj hjk
            exact hQ_ne k j (Ne.symm hjk) (f j) (hfmem j hj)
          · intro h; exact False.elim (h hk)
        rw [Finset.sum_congr rfl hterm]
        rw [← hfsum]
        ext m; simp
      simpa [w] using congr_fun hcalc i
    have hQ_mul : ∀ k j : ℤ, Q k * Q j = if k = j then Q k else 0 := by
      intro k j
      apply Matrix.toEuclideanLin.injective
      ext w i
      change (Matrix.toEuclideanLin (Q k * Q j) w).ofLp i =
        (Matrix.toEuclideanLin (if k = j then Q k else 0) w).ofLp i
      have hmem : (V j).starProjection w ∈ V j := Submodule.starProjection_apply_mem (V j) w
      have h1 : (Q k * Q j) *ᵥ w.ofLp = Q k *ᵥ ((V j).starProjection w).ofLp := by
        rw [← Matrix.mulVec_mulVec]
        congr 1
        exact congr_arg WithLp.ofLp (hQ_apply j w)
      change ((Q k * Q j) *ᵥ w.ofLp) i = ((if k = j then Q k else 0) *ᵥ w.ofLp) i
      rw [h1]
      split_ifs with hkj
      · subst hkj
        rw [hQ_mem k _ hmem]
        exact congr_fun (congr_arg WithLp.ofLp (hQ_apply k w)).symm i
      · rw [hQ_ne k j hkj _ hmem, Matrix.zero_mulVec]
    have hQ_herm : ∀ k : ℤ, star (Q k) = Q k := by
      intro k
      change (Q k).IsHermitian
      rw [← Matrix.isSymmetric_toEuclideanLin_iff]
      simp only [Q, LinearEquiv.apply_symm_apply]
      intro x y
      exact Submodule.inner_starProjection_left_eq_right (V k) x y
    -- Construct unitary homomorphism u
    let uMat : Circle → Matrix (Fin n) (Fin n) ℂ :=
      fun ζ => ∑ k ∈ K, (ζ : ℂ) ^ k • Q k
    have huMat_one : uMat 1 = 1 := by
      simp [uMat, hQ_sum]
    have huMat_mul : ∀ ζ₁ ζ₂ : Circle, uMat (ζ₁ * ζ₂) = uMat ζ₁ * uMat ζ₂ := by
      intro ζ₁ ζ₂
      calc
        uMat (ζ₁ * ζ₂) = ∑ k ∈ K, ((ζ₁ : ℂ) * (ζ₂ : ℂ)) ^ k • Q k := by
          simp only [uMat, Circle.coe_mul]
        _ = ∑ k ∈ K, ∑ j ∈ K, ((ζ₁ : ℂ) ^ k * (ζ₂ : ℂ) ^ j) • (Q k * Q j) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.sum_eq_single k]
          · rw [hQ_mul k k, if_pos rfl, mul_zpow]
          · intro j _ hjk
            rw [hQ_mul k j, if_neg (Ne.symm hjk), smul_zero]
          · intro h; exact False.elim (h hk)
        _ = uMat ζ₁ * uMat ζ₂ := by
          simp only [uMat, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
            Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm]
    have huMat_star : ∀ ζ : Circle, star (uMat ζ) = uMat ζ⁻¹ := by
      intro ζ
      simp only [uMat, star_sum, star_smul, OMA.Mo136770.star_circle_coe_zpow, hQ_herm,
        OMA.Mo136770.circle_coe_inv_zpow]
    have huMat_unitary : ∀ ζ : Circle, uMat ζ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      intro ζ
      rw [Matrix.mem_unitaryGroup_iff']
      rw [huMat_star, ← huMat_mul, inv_mul_cancel, huMat_one]
    let u : Circle →* Matrix.unitaryGroup (Fin n) ℂ :=
      { toFun := fun ζ => ⟨uMat ζ, huMat_unitary ζ⟩
        map_one' := Subtype.ext huMat_one
        map_mul' := fun ζ₁ ζ₂ => Subtype.ext (huMat_mul ζ₁ ζ₂) }
    have hu_cont : Continuous u := by
      apply Continuous.subtype_mk
      apply continuous_finsetSum
      intro k _
      exact (Continuous.zpow₀ continuous_subtype_val k (fun ζ => Or.inl (Circle.coe_ne_zero ζ))).smul
        continuous_const
    refine ⟨u, hu_cont, ?_⟩
    intro ζ A
    change α ζ A = uMat ζ * A * star (uMat ζ)
    -- Reduce to A ∈ E j
    have hE_eq : ∀ j : ℤ, ∀ B ∈ OMA.Mo136770.eigenspace α j,
        α ζ B = uMat ζ * B * star (uMat ζ) := by
      intro j B hB
      apply Matrix.mulVec_injective
      ext v i
      let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
      obtain ⟨f, hfmem, hfsum⟩ := hV_span w
      have hvec : ∀ k ∈ K, ∀ x ∈ V k,
          (α ζ B) *ᵥ x.ofLp = (uMat ζ * B * star (uMat ζ)) *ᵥ x.ofLp := by
        intro k hk x hx
        obtain ⟨C, hC, rfl⟩ := hx
        have hu_inv_x : star (uMat ζ) *ᵥ (evalV₀ C).ofLp = (ζ : ℂ) ^ (-k) • (evalV₀ C).ofLp := by
          rw [huMat_star]
          simp only [uMat, Matrix.sum_mulVec, Matrix.smul_mulVec]
          rw [Finset.sum_eq_single k]
          · rw [hQ_mem k (evalV₀ C) ⟨C, hC, rfl⟩, OMA.Mo136770.circle_coe_inv_zpow]
          · intro l _ hlk
            rw [hQ_ne l k hlk (evalV₀ C) ⟨C, hC, rfl⟩, smul_zero]
          · intro h; exact False.elim (h hk)
        have hBC : B * C ∈ OMA.Mo136770.eigenspace α (j + k) :=
          OMA.Mo136770.mul_mem_eigenspace α hB hC
        have hBx : B *ᵥ (evalV₀ C).ofLp = (evalV₀ (B * C)).ofLp := by
          change B *ᵥ (C *ᵥ v₀) = (B * C) *ᵥ v₀
          rw [Matrix.mulVec_mulVec]
        rw [hB ζ, Matrix.smul_mulVec, hBx, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hu_inv_x, Matrix.mulVec_smul, hBx, Matrix.mulVec_smul]
        by_cases hjk : j + k ∈ K
        · have hu_BC : uMat ζ *ᵥ (evalV₀ (B * C)).ofLp =
              (ζ : ℂ) ^ (j + k) • (evalV₀ (B * C)).ofLp := by
            simp only [uMat, Matrix.sum_mulVec, Matrix.smul_mulVec]
            rw [Finset.sum_eq_single (j + k)]
            · rw [hQ_mem (j + k) (evalV₀ (B * C)) ⟨B * C, hBC, rfl⟩]
            · intro l _ hljk
              rw [hQ_ne l (j + k) hljk (evalV₀ (B * C)) ⟨B * C, hBC, rfl⟩, smul_zero]
            · intro h; exact False.elim (h hjk)
          rw [hu_BC, smul_smul, ← zpow_add₀ (Circle.coe_ne_zero ζ)]
          have hexp : -k + (j + k) = j := by ring
          rw [hexp]
        · have hBC0 : B * C = 0 := by
            rw [hK (j + k) hjk, Submodule.mem_bot] at hBC
            exact hBC
          simp [hBC0, evalV₀]
      have hcalc : (α ζ B) *ᵥ w.ofLp = (uMat ζ * B * star (uMat ζ)) *ᵥ w.ofLp := by
        rw [← hfsum]
        have hof : (∑ k ∈ K, f k).ofLp = ∑ k ∈ K, (f k).ofLp := by ext m; simp
        rw [hof, Matrix.mulVec_sum, Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun k hk => hvec k hk (f k) (hfmem k hk)
      simpa [w] using congr_fun hcalc i
    conv_lhs => rw [← OMA.Mo136770.sum_fourierProj_eq α hα hK A]
    conv_rhs => rw [← OMA.Mo136770.sum_fourierProj_eq α hα hK A]
    rw [map_sum, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ =>
      hE_eq j (OMA.Mo136770.fourierProj α j A) (OMA.Mo136770.fourierProj_mem_eigenspace α hα j A)

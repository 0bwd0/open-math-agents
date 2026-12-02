import OMAStatements.S_mo_122345

/-!
Proof of MathOverflow 122345: every square matrix over an arbitrary field is similar
to its transpose (in fact via a symmetric invertible matrix).
Credit: @thechendev-tech
-/

namespace OMA.P_mo_122345

open scoped Matrix Polynomial
open Polynomial

section CompanionHankel

/-- The companion matrix of a polynomial `p` of size `p.natDegree x p.natDegree`.
Its columns represent multiplication by `X` on `F[X] / (p)` in the power basis
`1, X, ..., X^(d - 1)` when `p` is monic of degree `d`. -/
def compMat {F : Type*} [CommRing F] (p : F[X]) :
    Matrix (Fin p.natDegree) (Fin p.natDegree) F :=
  Matrix.of fun i j =>
    if j.val + 1 = p.natDegree then -(p.coeff i.val)
    else if i.val = j.val + 1 then 1
    else 0

/-- Linear recurrence sequence defining the symmetric invertible Hankel matrix
intertwining `compMat p` and its transpose. -/
def hankelSeq {F : Type*} [CommRing F] (p : F[X]) : ℕ → F
  | k =>
    if h1 : k + 1 < p.natDegree then 0
    else if h2 : k + 1 = p.natDegree then 1
    else if hd : 0 < p.natDegree then
      - ∑ r : Fin p.natDegree, p.coeff r.val * hankelSeq p (k - p.natDegree + r.val)
    else 0
termination_by k => k
decreasing_by
  simp_wf
  have := r.isLt
  omega

lemma hankelSeq_of_lt {F : Type*} [CommRing F] (p : F[X]) {k : ℕ}
    (hk : k + 1 < p.natDegree) : hankelSeq p k = 0 := by
  rw [hankelSeq]
  simp [hk]

lemma hankelSeq_of_eq {F : Type*} [CommRing F] (p : F[X]) {k : ℕ}
    (hk : k + 1 = p.natDegree) : hankelSeq p k = 1 := by
  rw [hankelSeq]
  have h1 : ¬ (k + 1 < p.natDegree) := by omega
  simp [h1, hk]

lemma hankelSeq_of_ge {F : Type*} [CommRing F] (p : F[X]) {k : ℕ}
    (hk : p.natDegree ≤ k) (hd : 0 < p.natDegree) :
    hankelSeq p k =
      - ∑ r : Fin p.natDegree, p.coeff r.val * hankelSeq p (k - p.natDegree + r.val) := by
  rw [hankelSeq]
  have h1 : ¬ (k + 1 < p.natDegree) := by omega
  have h2 : ¬ (k + 1 = p.natDegree) := by omega
  simp [h1, h2, hd]

/-- The symmetric Hankel matrix `S_{i,j} = hankelSeq p (i + j)`. -/
def hankelMat {F : Type*} [CommRing F] (p : F[X]) :
    Matrix (Fin p.natDegree) (Fin p.natDegree) F :=
  Matrix.of fun i j => hankelSeq p (i.val + j.val)

lemma hankelMat_transpose {F : Type*} [CommRing F] (p : F[X]) :
    (hankelMat p)ᵀ = hankelMat p := by
  ext i j
  simp [hankelMat, add_comm]

lemma hankelMat_mul_compMat_apply {F : Type*} [CommRing F] (p : F[X])
    (i j : Fin p.natDegree) :
    (hankelMat p * compMat p) i j = hankelSeq p (i.val + j.val + 1) := by
  rw [Matrix.mul_apply]
  by_cases hj : j.val + 1 = p.natDegree
  · have hcomp : ∀ k : Fin p.natDegree, compMat p k j = -(p.coeff k.val) := by
      intro k
      simp [compMat, hj]
    simp_rw [hcomp, hankelMat, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib]
    have hge : p.natDegree ≤ i.val + j.val + 1 := by omega
    have hd : 0 < p.natDegree := by have := i.isLt; omega
    rw [hankelSeq_of_ge p hge hd]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hidx : i.val + j.val + 1 - p.natDegree + r.val = i.val + r.val := by omega
    rw [hidx, mul_comm]
  · have hjlt : j.val + 1 < p.natDegree := by have := j.isLt; omega
    let k0 : Fin p.natDegree := ⟨j.val + 1, hjlt⟩
    rw [Finset.sum_eq_single k0]
    · simp [hankelMat, compMat, hj, k0, add_assoc]
    · intro k _ hk
      have hkne : k.val ≠ j.val + 1 := fun h => hk (Fin.ext h)
      simp [compMat, hj, hkne]
    · intro hmem
      exact absurd (Finset.mem_univ k0) hmem

lemma hankelMat_mul_compMat {F : Type*} [CommRing F] (p : F[X]) :
    hankelMat p * compMat p = (compMat p)ᵀ * hankelMat p := by
  have hsymm : (hankelMat p * compMat p)ᵀ = hankelMat p * compMat p := by
    ext i j
    rw [Matrix.transpose_apply, hankelMat_mul_compMat_apply, hankelMat_mul_compMat_apply]
    congr 1
    omega
  rw [Matrix.transpose_mul, hankelMat_transpose] at hsymm
  exact hsymm.symm

/-- The anti-diagonal reversal permutation matrix of size `d x d`. -/
def antiDiag {F : Type*} [Zero F] [One F] (d : ℕ) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j => if i.val + j.val + 1 = d then 1 else 0

lemma hankelMat_mul_antiDiag_apply {F : Type*} [CommRing F] (p : F[X])
    (i j : Fin p.natDegree) :
    (hankelMat p * (antiDiag p.natDegree : Matrix (Fin p.natDegree) (Fin p.natDegree) F)) i j =
      hankelSeq p (i.val + (p.natDegree - 1 - j.val)) := by
  rw [Matrix.mul_apply]
  have hj := j.isLt
  let k0 : Fin p.natDegree := ⟨p.natDegree - 1 - j.val, by omega⟩
  rw [Finset.sum_eq_single k0]
  · have hsum : k0.val + j.val + 1 = p.natDegree := by dsimp [k0]; omega
    simp [hankelMat, antiDiag, hsum, k0]
  · intro k _ hk
    have hne : k.val + j.val + 1 ≠ p.natDegree := by
      intro h
      apply hk
      apply Fin.ext
      dsimp [k0]
      omega
    simp [antiDiag, hne]
  · intro hmem
    exact absurd (Finset.mem_univ k0) hmem

lemma hankelMat_mul_antiDiag_isLowerTriangular {F : Type*} [CommRing F] (p : F[X]) :
    (hankelMat p * (antiDiag p.natDegree : Matrix (Fin p.natDegree) (Fin p.natDegree) F)).BlockTriangular OrderDual.toDual := by
  intro i j hij
  rw [hankelMat_mul_antiDiag_apply p i j]
  have hij' : i.val < j.val := Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij)
  have hj := j.isLt
  have hlt : i.val + (p.natDegree - 1 - j.val) + 1 < p.natDegree := by omega
  exact hankelSeq_of_lt p hlt

lemma hankelMat_det_isUnit {F : Type*} [CommRing F] (p : F[X]) :
    IsUnit (hankelMat p).det := by
  have hdet : (hankelMat p * (antiDiag p.natDegree : Matrix (Fin p.natDegree) (Fin p.natDegree) F)).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ (hankelMat_mul_antiDiag_isLowerTriangular p)]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hankelMat_mul_antiDiag_apply p i i]
    have hi := i.isLt
    have heq : i.val + (p.natDegree - 1 - i.val) + 1 = p.natDegree := by omega
    exact hankelSeq_of_eq p heq
  rw [Matrix.det_mul] at hdet
  exact ⟨⟨(hankelMat p).det, (antiDiag p.natDegree : Matrix (Fin p.natDegree) (Fin p.natDegree) F).det, hdet, by rw [mul_comm, hdet]⟩, rfl⟩

end CompanionHankel

section CyclicModule

lemma smul_modByMonic {F : Type*} [Field F] {p : F[X]} (hp : p.Monic) (c : F) (f : F[X]) :
    (c • f) %ₘ p = c • (f %ₘ p) := by
  refine (Polynomial.div_modByMonic_unique (c • (f /ₘ p)) (c • (f %ₘ p)) hp ⟨?_, ?_⟩).2
  · rw [mul_smul_comm, ← smul_add, Polynomial.modByMonic_add_div]
  · exact (Polynomial.degree_smul_le c _).trans_lt (Polynomial.degree_modByMonic_lt f hp)

lemma monic_eq_sum_add_X_pow {F : Type*} [CommRing F] {p : F[X]} (hp : p.Monic) :
    p = (∑ i : Fin p.natDegree, Polynomial.monomial i.val (p.coeff i.val)) + X ^ p.natDegree := by
  ext k
  rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  by_cases hk : k < p.natDegree
  · have hne : k ≠ p.natDegree := by omega
    rw [if_neg hne, add_zero]
    let i0 : Fin p.natDegree := ⟨k, hk⟩
    rw [Finset.sum_eq_single i0]
    · simp [i0]
    · intro i _ hi
      have : i.val ≠ k := fun h => hi (Fin.ext h)
      simp [Polynomial.coeff_monomial, this]
    · intro hmem
      exact absurd (Finset.mem_univ i0) hmem
  · have hsum0 : ∑ i : Fin p.natDegree, (Polynomial.monomial i.val (p.coeff i.val)).coeff k = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := i.isLt
      have : i.val ≠ k := by omega
      simp [Polynomial.coeff_monomial, this]
    rw [hsum0, zero_add]
    by_cases hkeq : k = p.natDegree
    · rw [hkeq, if_pos rfl, hp.coeff_natDegree]
    · rw [if_neg hkeq]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma monic_C_inv_leadingCoeff_mul {F : Type*} [Field F] {g : F[X]} (hg : g ≠ 0) :
    (Polynomial.C g.leadingCoeff⁻¹ * g).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg)]

lemma span_singleton_C_inv_leadingCoeff_mul {F : Type*} [Field F] {g : F[X]} (hg : g ≠ 0) :
    (F[X] ∙ g : Submodule F[X] F[X]) =
      (F[X] ∙ (Polynomial.C g.leadingCoeff⁻¹ * g) : Submodule F[X] F[X]) := by
  have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    refine ⟨Polynomial.C g.leadingCoeff, ?_⟩
    rw [smul_eq_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc, map_one, one_mul]
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨Polynomial.C g.leadingCoeff⁻¹, rfl⟩

/-- `F`-linear map sending a coordinate vector `v : Fin (natDegree p) -> F` to the class of
`sum_j v_j X^j` in `F[X] / (p)`. -/
noncomputable def toQuot {F : Type*} [Field F] (p : F[X]) :
    (Fin p.natDegree → F) →ₗ[F] (F[X] ⧸ (F[X] ∙ p)) where
  toFun v := Submodule.Quotient.mk (∑ j : Fin p.natDegree, Polynomial.monomial j.val (v j))
  map_add' v w := by
    rw [← Submodule.Quotient.mk_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, map_add]
  map_smul' c v := by
    simp only [RingHom.id_apply]
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.smul_apply, Polynomial.smul_monomial]

/-- Inverse `F`-linear map sending a class `[f]` in `F[X] / (p)` to the coefficients of `f %_m p`. -/
noncomputable def fromQuot {F : Type*} [Field F] {p : F[X]} (hp : p.Monic) :
    (F[X] ⧸ (F[X] ∙ p)) →ₗ[F] (Fin p.natDegree → F) where
  toFun q := Quotient.liftOn' q (fun f j => (f %ₘ p).coeff j.val) fun f₁ f₂ h => by
    have hsub : f₁ - f₂ ∈ (F[X] ∙ p) := (Submodule.quotientRel_def (F[X] ∙ p)).mp h
    have hdvd : p ∣ f₁ - f₂ := by
      rw [Submodule.mem_span_singleton] at hsub
      obtain ⟨a, ha⟩ := hsub
      exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
    funext j
    rw [Polynomial.modByMonic_eq_of_dvd_sub hp hdvd]
  map_add' x y := by
    refine Submodule.Quotient.induction_on _ x fun f₁ => ?_
    refine Submodule.Quotient.induction_on _ y fun f₂ => ?_
    funext j
    change ((f₁ + f₂) %ₘ p).coeff j.val = (f₁ %ₘ p).coeff j.val + (f₂ %ₘ p).coeff j.val
    rw [Polynomial.add_modByMonic, Polynomial.coeff_add]
  map_smul' c x := by
    refine Submodule.Quotient.induction_on _ x fun f => ?_
    funext j
    change ((c • f) %ₘ p).coeff j.val = c * (f %ₘ p).coeff j.val
    rw [smul_modByMonic hp, Polynomial.coeff_smul, smul_eq_mul]

/-- The `F`-linear equivalence `(Fin (natDegree p) -> F) ~= F[X] / (p)` for monic `p`. -/
noncomputable def vecEquivQuot {F : Type*} [Field F] {p : F[X]} (hp : p.Monic) :
    (Fin p.natDegree → F) ≃ₗ[F] (F[X] ⧸ (F[X] ∙ p)) where
  toFun := toQuot p
  invFun := fromQuot hp
  map_add' := (toQuot p).map_add
  map_smul' := (toQuot p).map_smul
  left_inv v := funext fun k => by
    change ((∑ j : Fin p.natDegree, Polynomial.monomial j.val (v j)) %ₘ p).coeff k.val = v k
    have hdeg : (∑ j : Fin p.natDegree, Polynomial.monomial j.val (v j)).degree < p.degree := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hp.ne_zero))]
      intro j _
      refine (Polynomial.degree_monomial_le j.val (v j)).trans_lt ?_
      rw [Polynomial.degree_eq_natDegree hp.ne_zero]
      exact WithBot.coe_lt_coe.mpr j.isLt
    rw [(Polynomial.modByMonic_eq_self_iff hp).mpr hdeg]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      simp [Polynomial.coeff_monomial, this]
    · intro hmem
      exact absurd (Finset.mem_univ k) hmem
  right_inv x := by
    refine Submodule.Quotient.induction_on _ x fun f => ?_
    change Submodule.Quotient.mk
      (∑ j : Fin p.natDegree, Polynomial.monomial j.val ((f %ₘ p).coeff j.val)) =
      Submodule.Quotient.mk f
    rw [Polynomial.sum_modByMonic_coeff hp Polynomial.degree_le_natDegree]
    rw [Submodule.Quotient.eq]
    obtain ⟨a, ha⟩ := Polynomial.dvd_modByMonic_sub f p
    rw [Submodule.mem_span_singleton]
    exact ⟨a, by rw [ha, smul_eq_mul, mul_comm]⟩

lemma vecEquivQuot_compMat_mulVec {F : Type*} [Field F] {p : F[X]} (hp : p.Monic)
    (v : Fin p.natDegree → F) :
    vecEquivQuot hp (compMat p *ᵥ v) = (X : F[X]) • vecEquivQuot hp v := by
  let mulX : (F[X] ⧸ (F[X] ∙ p)) →ₗ[F] (F[X] ⧸ (F[X] ∙ p)) :=
    { toFun := fun x => (X : F[X]) • x
      map_add' := fun x y => smul_add (X : F[X]) x y
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        refine Submodule.Quotient.induction_on _ x fun f => ?_
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_comm] }
  change ((toQuot p).comp (Matrix.toLin' (compMat p))) v = (mulX.comp (toQuot p)) v
  congr 1
  refine (Pi.basisFun F (Fin p.natDegree)).ext fun j => ?_
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, Matrix.toLin'_apply,
    Matrix.mulVec_single_one]
  change toQuot p (fun i => compMat p i j) = (X : F[X]) • toQuot p (Pi.single j 1)
  have hsingle : toQuot p (Pi.single j (1 : F)) = Submodule.Quotient.mk (X ^ j.val) := by
    change Submodule.Quotient.mk (∑ i : Fin p.natDegree, Polynomial.monomial i.val (Pi.single j 1 i)) = _
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [Polynomial.monomial_one_right_eq_X_pow]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  rw [hsingle, ← Submodule.Quotient.mk_smul, smul_eq_mul, ← pow_succ']
  change Submodule.Quotient.mk (∑ i : Fin p.natDegree, Polynomial.monomial i.val (compMat p i j)) =
    Submodule.Quotient.mk (X ^ (j.val + 1))
  by_cases hj : j.val + 1 = p.natDegree
  · have hsum : ∑ i : Fin p.natDegree, Polynomial.monomial i.val (compMat p i j) =
        - ∑ i : Fin p.natDegree, Polynomial.monomial i.val (p.coeff i.val) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [compMat, hj]
    rw [hsum, hj, Submodule.Quotient.eq]
    have hp_eq := monic_eq_sum_add_X_pow hp
    have hneg : (- ∑ i : Fin p.natDegree, Polynomial.monomial i.val (p.coeff i.val)) -
        X ^ p.natDegree = -p := by
      rw [sub_eq_add_neg, ← neg_add, ← hp_eq]
    rw [hneg, Submodule.mem_span_singleton]
    exact ⟨-1, by simp⟩
  · have hjlt : j.val + 1 < p.natDegree := by have := j.isLt; omega
    let i0 : Fin p.natDegree := ⟨j.val + 1, hjlt⟩
    congr 1
    rw [Finset.sum_eq_single i0]
    · simp [compMat, hj, i0, Polynomial.monomial_one_right_eq_X_pow]
    · intro i _ hi
      have hine : i.val ≠ j.val + 1 := fun h => hi (Fin.ext h)
      simp [compMat, hj, hine]
    · intro hmem
      exact absurd (Finset.mem_univ i0) hmem

end CyclicModule

section Assembly

lemma blockDiagonal'_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {F : Type*} [CommRing F]
    (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) F)
    (v : (Σ i, Fin (d i)) → F) (i : ι) (j : Fin (d i)) :
    (Matrix.blockDiagonal' M *ᵥ v) ⟨i, j⟩ = (M i *ᵥ fun k => v ⟨i, k⟩) j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.blockDiagonal'_apply]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.blockDiagonal'_apply_ne M j k (Ne.symm hi'), zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- Restrict an `F[X]`-linear equivalence to an `F`-linear equivalence. -/
noncomputable def restrictPolyEquiv {F M N : Type*} [Field F]
    [AddCommGroup M] [AddCommGroup N]
    [Module F M] [Module F N]
    [Module F[X] M] [Module F[X] N]
    [IsScalarTower F F[X] M] [IsScalarTower F F[X] N]
    (e : M ≃ₗ[F[X]] N) : M ≃ₗ[F] N where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [← IsScalarTower.algebraMap_smul F[X] c x, e.map_smul, IsScalarTower.algebraMap_smul]

theorem main_proof :
    ∀ (F : Type) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
      ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P ∧ A = P * A.transpose * P⁻¹ := by
  intro F _ n A
  let φ : Module.End F (Fin n → F) := Matrix.toLin' A
  have hTorsion : Module.IsTorsion F[X] (Module.AEval' φ) := by
    intro x
    refine ⟨⟨A.charpoly, mem_nonZeroDivisors_of_ne_zero A.charpoly_monic.ne_zero⟩, ?_⟩
    apply (Module.AEval'.of φ).symm.injective
    rw [map_zero]
    change (Module.AEval'.of φ).symm (A.charpoly • x) = 0
    rw [Module.AEval.of_symm_smul]
    have haeval : Polynomial.aeval φ A.charpoly = 0 := by
      have hφ : (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) F ≃ₐ[F] _) A = φ :=
        LinearMap.ext fun _ => rfl
      rw [← hφ, Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly A, map_zero]
    rw [haeval, zero_smul]
  obtain ⟨ι, hFin, q, hIrr, exp, ⟨e⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (R := F[X]) (M := Module.AEval' φ) hTorsion
  haveI : Fintype ι := hFin
  classical
  let g : ι → F[X] := fun i => q i ^ exp i
  have hg_ne : ∀ i, g i ≠ 0 := fun i => pow_ne_zero _ (hIrr i).ne_zero
  let p : ι → F[X] := fun i => Polynomial.C (g i).leadingCoeff⁻¹ * g i
  have hp_monic : ∀ i, (p i).Monic := fun i => monic_C_inv_leadingCoeff_mul (hg_ne i)
  have hspan : ∀ i, (F[X] ∙ g i : Submodule F[X] F[X]) = (F[X] ∙ p i : Submodule F[X] F[X]) :=
    fun i => span_singleton_C_inv_leadingCoeff_mul (hg_ne i)
  let κ := Σ i : ι, Fin (p i).natDegree
  let curryEquiv : (κ → F) ≃ₗ[F] (∀ i : ι, Fin (p i).natDegree → F) :=
    { toFun := fun v i j => v ⟨i, j⟩
      invFun := fun f x => f x.1 x.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let piQuotEquiv :
      (∀ i : ι, Fin (p i).natDegree → F) ≃ₗ[F] (∀ i : ι, F[X] ⧸ (F[X] ∙ p i)) :=
    { toFun := fun f i => vecEquivQuot (hp_monic i) (f i)
      invFun := fun f i => (vecEquivQuot (hp_monic i)).symm (f i)
      left_inv := fun f => funext fun i => (vecEquivQuot (hp_monic i)).symm_apply_apply (f i)
      right_inv := fun f => funext fun i => (vecEquivQuot (hp_monic i)).apply_symm_apply (f i)
      map_add' := fun f₁ f₂ => funext fun i => (vecEquivQuot (hp_monic i)).map_add (f₁ i) (f₂ i)
      map_smul' := fun c f => funext fun i => (vecEquivQuot (hp_monic i)).map_smul c (f i) }
  let piSpanEquivPoly :
      (∀ i : ι, F[X] ⧸ (F[X] ∙ p i)) ≃ₗ[F[X]] (∀ i : ι, F[X] ⧸ (F[X] ∙ g i)) :=
    { toFun := fun f i => (Submodule.quotEquivOfEq _ _ (hspan i)).symm (f i)
      invFun := fun f i => (Submodule.quotEquivOfEq _ _ (hspan i)) (f i)
      left_inv := fun f => funext fun i =>
        (Submodule.quotEquivOfEq _ _ (hspan i)).apply_symm_apply (f i)
      right_inv := fun f => funext fun i =>
        (Submodule.quotEquivOfEq _ _ (hspan i)).symm_apply_apply (f i)
      map_add' := fun f₁ f₂ => funext fun i =>
        (Submodule.quotEquivOfEq _ _ (hspan i)).symm.map_add (f₁ i) (f₂ i)
      map_smul' := fun c f => funext fun i =>
        (Submodule.quotEquivOfEq _ _ (hspan i)).symm.map_smul c (f i) }
  let dsEquivPoly :
      (∀ i : ι, F[X] ⧸ (F[X] ∙ g i)) ≃ₗ[F[X]] DirectSum ι (fun i => F[X] ⧸ (F[X] ∙ g i)) :=
    (DirectSum.linearEquivFunOnFintype F[X] ι (fun i => F[X] ⧸ (F[X] ∙ g i))).symm
  let polyEquiv : (∀ i : ι, F[X] ⧸ (F[X] ∙ p i)) ≃ₗ[F[X]] Module.AEval' φ :=
    piSpanEquivPoly.trans (dsEquivPoly.trans e.symm)
  let Ψ : (κ → F) ≃ₗ[F] (Fin n → F) :=
    curryEquiv.trans (piQuotEquiv.trans
      ((restrictPolyEquiv polyEquiv).trans (Module.AEval'.of φ).symm))
  let B : Matrix κ κ F := Matrix.blockDiagonal' fun i => compMat (p i)
  let S : Matrix κ κ F := Matrix.blockDiagonal' fun i => hankelMat (p i)
  let Sinv : Matrix κ κ F := Matrix.blockDiagonal' fun i => (hankelMat (p i))⁻¹
  have hΨ : ∀ v : κ → F, Ψ (B *ᵥ v) = A *ᵥ (Ψ v) := by
    intro v
    have hstep1 : piQuotEquiv (curryEquiv (B *ᵥ v)) =
        (X : F[X]) • piQuotEquiv (curryEquiv v) := by
      funext i
      change vecEquivQuot (hp_monic i) (fun j => (B *ᵥ v) ⟨i, j⟩) =
        (X : F[X]) • vecEquivQuot (hp_monic i) (fun j => v ⟨i, j⟩)
      have hblk : (fun j => (B *ᵥ v) ⟨i, j⟩) = compMat (p i) *ᵥ (fun k => v ⟨i, k⟩) := by
        funext j
        exact blockDiagonal'_mulVec_apply (fun i => compMat (p i)) v i j
      rw [hblk, vecEquivQuot_compMat_mulVec (hp_monic i)]
    change (Module.AEval'.of φ).symm (polyEquiv (piQuotEquiv (curryEquiv (B *ᵥ v)))) =
      φ ((Module.AEval'.of φ).symm (polyEquiv (piQuotEquiv (curryEquiv v))))
    rw [hstep1, polyEquiv.map_smul, Module.AEval'.of_symm_X_smul]
  let Q : Matrix (Fin n) κ F := LinearMap.toMatrix' Ψ.toLinearMap
  let Qinv : Matrix κ (Fin n) F := LinearMap.toMatrix' Ψ.symm.toLinearMap
  have hQQinv : Q * Qinv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : Ψ.toLinearMap.comp Ψ.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => Ψ.apply_symm_apply x
    rw [hcomp, LinearMap.toMatrix'_id]
  have hQinvQ : Qinv * Q = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : Ψ.symm.toLinearMap.comp Ψ.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => Ψ.symm_apply_apply x
    rw [hcomp, LinearMap.toMatrix'_id]
  have hQB : Q * B = A * Q := by
    have hlin : Ψ.toLinearMap.comp (Matrix.toLin' B) = (Matrix.toLin' A).comp Ψ.toLinearMap :=
      LinearMap.ext hΨ
    have hmat := congr_arg LinearMap.toMatrix' hlin
    simpa [Q, LinearMap.toMatrix'_comp] using hmat
  have hA_eq : A = Q * B * Qinv := by
    calc A = A * (Q * Qinv) := by rw [hQQinv, Matrix.mul_one]
      _ = (A * Q) * Qinv := by rw [← Matrix.mul_assoc]
      _ = Q * B * Qinv := by rw [← hQB]
  have hSSinv : S * Sinv = 1 := by
    change Matrix.blockDiagonal' (fun i => hankelMat (p i)) *
      Matrix.blockDiagonal' (fun i => (hankelMat (p i))⁻¹) = 1
    rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun i => hankelMat (p i) * (hankelMat (p i))⁻¹) = 1 := by
      funext i
      exact Matrix.mul_nonsing_inv _ (hankelMat_det_isUnit (p i))
    rw [h1, Matrix.blockDiagonal'_one]
  have hSinvS : Sinv * S = 1 := by
    change Matrix.blockDiagonal' (fun i => (hankelMat (p i))⁻¹) *
      Matrix.blockDiagonal' (fun i => hankelMat (p i)) = 1
    rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun i => (hankelMat (p i))⁻¹ * hankelMat (p i)) = 1 := by
      funext i
      exact Matrix.nonsing_inv_mul _ (hankelMat_det_isUnit (p i))
    rw [h1, Matrix.blockDiagonal'_one]
  have hSB : S * B = Bᵀ * S := by
    change Matrix.blockDiagonal' (fun i => hankelMat (p i)) *
      Matrix.blockDiagonal' (fun i => compMat (p i)) =
      (Matrix.blockDiagonal' (fun i => compMat (p i)))ᵀ *
      Matrix.blockDiagonal' (fun i => hankelMat (p i))
    rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1
    funext i
    exact hankelMat_mul_compMat (p i)
  have hBSinv : B * Sinv = Sinv * Bᵀ := by
    calc B * Sinv
        = (Sinv * S) * B * Sinv := by rw [hSinvS, Matrix.one_mul]
      _ = Sinv * (S * B) * Sinv := by simp only [Matrix.mul_assoc]
      _ = Sinv * (Bᵀ * S) * Sinv := by rw [hSB]
      _ = Sinv * Bᵀ * (S * Sinv) := by simp only [Matrix.mul_assoc]
      _ = Sinv * Bᵀ := by rw [hSSinv, Matrix.mul_one]
  let P : Matrix (Fin n) (Fin n) F := Q * Sinv * Qᵀ
  let Pinv : Matrix (Fin n) (Fin n) F := Qinvᵀ * S * Qinv
  have hPPinv : P * Pinv = 1 := by
    dsimp only [P, Pinv]
    calc (Q * Sinv * Qᵀ) * (Qinvᵀ * S * Qinv)
        = Q * Sinv * (Qᵀ * Qinvᵀ) * S * Qinv := by simp only [Matrix.mul_assoc]
      _ = Q * Sinv * (Qinv * Q)ᵀ * S * Qinv := by rw [Matrix.transpose_mul]
      _ = Q * (Sinv * S) * Qinv := by
            rw [hQinvQ, Matrix.transpose_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Q * Qinv := by rw [hSinvS, Matrix.mul_one]
      _ = 1 := hQQinv
  have hPinvP : Pinv * P = 1 := by
    dsimp only [P, Pinv]
    calc (Qinvᵀ * S * Qinv) * (Q * Sinv * Qᵀ)
        = Qinvᵀ * S * (Qinv * Q) * Sinv * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Qinvᵀ * (S * Sinv) * Qᵀ := by
            rw [hQinvQ, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Qinvᵀ * Qᵀ := by rw [hSSinv, Matrix.mul_one]
      _ = (Q * Qinv)ᵀ := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [hQQinv, Matrix.transpose_one]
  have hP_unit : IsUnit P := ⟨⟨P, Pinv, hPPinv, hPinvP⟩, rfl⟩
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hAP : A * P = P * Aᵀ := by
    have hAT : Aᵀ = Qinvᵀ * Bᵀ * Qᵀ := by
      rw [hA_eq, Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc]
    calc A * P
        = (Q * B * Qinv) * (Q * Sinv * Qᵀ) := by rw [← hA_eq]
      _ = Q * B * (Qinv * Q) * Sinv * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (B * Sinv) * Qᵀ := by
            rw [hQinvQ, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Q * (Sinv * Bᵀ) * Qᵀ := by rw [hBSinv]
      _ = Q * Sinv * (Qinv * Q)ᵀ * Bᵀ * Qᵀ := by
            rw [hQinvQ, Matrix.transpose_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Q * Sinv * (Qᵀ * Qinvᵀ) * Bᵀ * Qᵀ := by rw [Matrix.transpose_mul]
      _ = (Q * Sinv * Qᵀ) * (Qinvᵀ * Bᵀ * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = P * Aᵀ := by rw [← hAT]
  refine ⟨P, hP_unit, ?_⟩
  calc A = A * (P * P⁻¹) := by rw [Matrix.mul_nonsing_inv P hP_det, Matrix.mul_one]
    _ = (A * P) * P⁻¹ := by rw [← Matrix.mul_assoc]
    _ = P * Aᵀ * P⁻¹ := by rw [hAP]

end Assembly

end OMA.P_mo_122345

theorem OMA.solution : type_of% @OMA.S_mo_122345.main :=
  OMA.P_mo_122345.main_proof

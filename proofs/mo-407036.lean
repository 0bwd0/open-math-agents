import OMAStatements.S_mo_407036
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin

open OMA.S_mo_407036 CliffordAlgebra

namespace OMA.P_mo_407036

section Helpers

variable {F : Type*} [Field F]

private lemma ι_injective [Invertible (2 : F)] {k : ℕ} :
    Function.Injective (ι (stdForm F k)) := by
  intro v w h
  have h' := congr_arg (equivExterior (stdForm F k)) h
  simp only [equivExterior, changeFormEquiv_apply, changeForm_ι] at h'
  exact ExteriorAlgebra.ι_leftInverse.injective h'

private lemma map_involute {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] {Q₁ : QuadraticForm F M₁} {Q₂ : QuadraticForm F M₂}
    (f : Q₁ →qᵢ Q₂) (x : CliffordAlgebra Q₁) :
    CliffordAlgebra.map f (involute x) = involute (CliffordAlgebra.map f x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

private lemma map_reverse {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] {Q₁ : QuadraticForm F M₁} {Q₂ : QuadraticForm F M₂}
    (f : Q₁ →qᵢ Q₂) (x : CliffordAlgebra Q₁) :
    CliffordAlgebra.map f (reverse x) = reverse (CliffordAlgebra.map f x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul a b ha hb => simp [reverse.map_mul, ha, hb]
  | add a b ha hb => simp [ha, hb]

private lemma map_star {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] {Q₁ : QuadraticForm F M₁} {Q₂ : QuadraticForm F M₂}
    (f : Q₁ →qᵢ Q₂) (x : CliffordAlgebra Q₁) :
    CliffordAlgebra.map f (star x) = star (CliffordAlgebra.map f x) := by
  simp only [star_def, map_reverse, map_involute]

private lemma map_mem_even {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] {Q₁ : QuadraticForm F M₁} {Q₂ : QuadraticForm F M₂}
    (f : Q₁ →qᵢ Q₂) {x : CliffordAlgebra Q₁} (hx : x ∈ CliffordAlgebra.even Q₁) :
    CliffordAlgebra.map f x ∈ CliffordAlgebra.even Q₂ := by
  change x ∈ evenOdd Q₁ 0 at hx
  change CliffordAlgebra.map f x ∈ evenOdd Q₂ 0
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem (CliffordAlgebra.even Q₂) r
  | add a b _ _ ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | ι_mul_ι_mul m₁ m₂ a _ ha =>
    rw [map_mul, map_mul, map_apply_ι, map_apply_ι]
    have h12 : ι Q₂ (f m₁) * ι Q₂ (f m₂) ∈ evenOdd Q₂ 0 := by
      have h := SetLike.GradedMul.mul_mem (ι_mem_evenOdd_one Q₂ (f m₁)) (ι_mem_evenOdd_one Q₂ (f m₂))
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rwa [h11] at h
    have h0 := SetLike.GradedMul.mul_mem h12 ha
    rwa [zero_add] at h0

private lemma map_units_mem_lipschitz {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] {Q₁ : QuadraticForm F M₁} {Q₂ : QuadraticForm F M₂}
    (f : Q₁ →qᵢ Q₂) {u : (CliffordAlgebra Q₁)ˣ} (hu : u ∈ lipschitzGroup Q₁) :
    Units.map (CliffordAlgebra.map f).toMonoidHom u ∈ lipschitzGroup Q₂ := by
  unfold lipschitzGroup at hu ⊢
  induction hu using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨m, hm⟩ := hy
    apply Subgroup.subset_closure
    refine ⟨f m, ?_⟩
    change ι Q₂ (f m) = CliffordAlgebra.map f (y : CliffordAlgebra Q₁)
    rw [← hm, map_apply_ι]
  | one =>
    rw [map_one]
    exact one_mem _
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact mul_mem ha hb
  | inv a _ ha =>
    rw [map_inv]
    exact inv_mem ha

private lemma map_mem_spinGroup {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] {Q₁ : QuadraticForm F M₁} {Q₂ : QuadraticForm F M₂}
    (f : Q₁ →qᵢ Q₂) {x : CliffordAlgebra Q₁} (hx : x ∈ spinGroup Q₁) :
    CliffordAlgebra.map f x ∈ spinGroup Q₂ := by
  refine ⟨⟨?_, ?_⟩, map_mem_even f hx.2⟩
  · obtain ⟨u, hu, rfl⟩ := hx.1.1
    refine ⟨Units.map (CliffordAlgebra.map f).toMonoidHom u, map_units_mem_lipschitz f hu, rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [← map_star, ← map_mul, hx.1.2.1, map_one]
    · rw [← map_star, ← map_mul, hx.1.2.2, map_one]

private noncomputable def spinMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] {Q₁ : QuadraticForm F M₁} {Q₂ : QuadraticForm F M₂}
    (f : Q₁ →qᵢ Q₂) : spinGroup Q₁ →* spinGroup Q₂ where
  toFun x := ⟨CliffordAlgebra.map f x.1, map_mem_spinGroup f x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

private lemma inl_inr_isOrtho (n m : ℕ) (v : Fin n → F) (w : Fin m → F) :
    (stdForm F (n + m)).IsOrtho (inlIsometry F n m v) (inrIsometry F n m w) := by
  rw [QuadraticMap.isOrtho_def]
  change stdForm F (n + m) (inlLinear F n m v + inrLinear F n m w) =
    stdForm F (n + m) (inlLinear F n m v) + stdForm F (n + m) (inrLinear F n m w)
  simp only [stdForm, QuadraticMap.weightedSumSquares_apply,
    inlLinear, inrLinear, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
  have hsum : ∀ (g : Fin n ⊕ Fin m → F),
      (∑ k : Fin (n + m), g (finSumFinEquiv.symm k)) = ∑ s : Fin n ⊕ Fin m, g s :=
    fun g => Fintype.sum_equiv finSumFinEquiv.symm _ g (fun _ => rfl)
  rw [hsum (fun s => (-1 : F) • ((s.elim v (fun _ => 0) + s.elim (fun _ => 0) w) *
      (s.elim v (fun _ => 0) + s.elim (fun _ => 0) w))),
    hsum (fun s => (-1 : F) • (s.elim v (fun _ => 0) * s.elim v (fun _ => 0))),
    hsum (fun s => (-1 : F) • (s.elim (fun _ => 0) w * s.elim (fun _ => 0) w))]
  simp [Fintype.sum_sum_type]
  ring

private noncomputable def spinProdHom (n m : ℕ) :
    Spin F n × Spin F m →* Spin F (n + m) where
  toFun p := spinMap (inlIsometry F n m) p.1 * spinMap (inrIsometry F n m) p.2
  map_one' := by
    apply Subtype.ext
    change CliffordAlgebra.map (inlIsometry F n m) 1 *
      CliffordAlgebra.map (inrIsometry F n m) 1 = 1
    simp
  map_mul' p q := by
    apply Subtype.ext
    change CliffordAlgebra.map (inlIsometry F n m) (p.1.1 * q.1.1) *
        CliffordAlgebra.map (inrIsometry F n m) (p.2.1 * q.2.1) =
      (CliffordAlgebra.map (inlIsometry F n m) p.1.1 *
        CliffordAlgebra.map (inrIsometry F n m) p.2.1) *
      (CliffordAlgebra.map (inlIsometry F n m) q.1.1 *
        CliffordAlgebra.map (inrIsometry F n m) q.2.1)
    have hcomm : Commute (CliffordAlgebra.map (inlIsometry F n m) q.1.1)
        (CliffordAlgebra.map (inrIsometry F n m) p.2.1) :=
      commute_map_mul_map_of_isOrtho_of_mem_evenOdd_zero_left
        (inlIsometry F n m) (inrIsometry F n m) (inl_inr_isOrtho n m) _ _ q.1.2.2 p.2.2.2
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (CliffordAlgebra.map (inlIsometry F n m) q.1.1),
      hcomm.eq, mul_assoc, ← mul_assoc]

private lemma stdForm_eq_neg_dotProduct {k : ℕ} (v : Fin k → F) :
    stdForm F k v = -dotProduct v v := by
  simp [stdForm, QuadraticMap.weightedSumSquares_apply, dotProduct, Finset.sum_neg_distrib]

private lemma polar_stdForm {k : ℕ} (a b : Fin k → F) :
    QuadraticMap.polar (stdForm F k) a b = -(2 : F) * dotProduct a b := by
  rw [QuadraticMap.polar, stdForm_eq_neg_dotProduct, stdForm_eq_neg_dotProduct,
    stdForm_eq_neg_dotProduct, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_comm b a]
  ring

private noncomputable def twistFun [Invertible (2 : F)] {k : ℕ}
    (u : (CliffordAlgebra (stdForm F k))ˣ) (hu : u ∈ lipschitzGroup (stdForm F k))
    (v : Fin k → F) : Fin k → F :=
  Classical.choose (lipschitzGroup.involute_act_ι_mem_range_ι hu v)

private lemma ι_twistFun [Invertible (2 : F)] {k : ℕ}
    (u : (CliffordAlgebra (stdForm F k))ˣ) (hu : u ∈ lipschitzGroup (stdForm F k))
    (v : Fin k → F) :
    ι (stdForm F k) (twistFun u hu v) =
      involute (Q := stdForm F k) (u : CliffordAlgebra (stdForm F k)) *
        ι (stdForm F k) v * (↑u⁻¹ : CliffordAlgebra (stdForm F k)) :=
  Classical.choose_spec (lipschitzGroup.involute_act_ι_mem_range_ι hu v)

private noncomputable def twistLin [Invertible (2 : F)] {k : ℕ}
    (u : (CliffordAlgebra (stdForm F k))ˣ) (hu : u ∈ lipschitzGroup (stdForm F k)) :
    (Fin k → F) →ₗ[F] (Fin k → F) where
  toFun := twistFun u hu
  map_add' v w := ι_injective (by
    simp only [map_add, ι_twistFun, mul_add, add_mul])
  map_smul' c v := ι_injective (by
    simp only [map_smul, ι_twistFun, RingHom.id_apply, mul_smul_comm, smul_mul_assoc])

private lemma twistLin_one [Invertible (2 : F)] {k : ℕ} :
    twistLin (1 : (CliffordAlgebra (stdForm F k))ˣ) (one_mem _) = LinearMap.id := by
  ext v
  refine congr_fun (ι_injective ?_) _
  simp [twistLin, ι_twistFun]

private lemma twistLin_mul [Invertible (2 : F)] {k : ℕ}
    {u₁ u₂ : (CliffordAlgebra (stdForm F k))ˣ}
    (hu₁ : u₁ ∈ lipschitzGroup (stdForm F k)) (hu₂ : u₂ ∈ lipschitzGroup (stdForm F k)) :
    twistLin (u₁ * u₂) (mul_mem hu₁ hu₂) = (twistLin u₁ hu₁).comp (twistLin u₂ hu₂) := by
  ext v
  refine congr_fun (ι_injective ?_) _
  simp only [twistLin, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, ι_twistFun,
    Units.val_mul, map_mul, mul_inv_rev, mul_assoc]

private lemma det_twistLin_ι [Invertible (2 : F)] {k : ℕ}
    {u : (CliffordAlgebra (stdForm F k))ˣ} (hu : u ∈ lipschitzGroup (stdForm F k))
    {a : Fin k → F} (ha : (u : CliffordAlgebra (stdForm F k)) = ι (stdForm F k) a) :
    (LinearMap.toMatrix' (twistLin u hu)).det = -1 := by
  let := u.invertible
  let : Invertible (ι (stdForm F k) a) := ha ▸ u.invertible
  let : Invertible (stdForm F k a) := invertibleOfInvertibleι (stdForm F k) a
  have hqa_ne : stdForm F k a ≠ 0 := (isUnit_of_invertible (stdForm F k a)).ne_zero
  have hda_ne : dotProduct a a ≠ 0 := by
    intro h
    apply hqa_ne
    rw [stdForm_eq_neg_dotProduct, h, neg_zero]
  have hformula : ∀ v : Fin k → F,
      twistLin u hu v = v + (-(2 : F) * (dotProduct a a)⁻¹ * dotProduct a v) • a := by
    intro v
    apply ι_injective
    change ι (stdForm F k) (twistFun u hu v) = _
    simp_rw [ι_twistFun, ← invOf_units u, ha, involute_ι, neg_mul,
      ι_mul_ι_mul_invOf_ι (stdForm F k) a v, ← map_neg]
    congr 1
    have hinv : ⅟(stdForm F k a) = -(dotProduct a a)⁻¹ := by
      rw [invOf_eq_inv, stdForm_eq_neg_dotProduct, inv_neg]
    rw [hinv, polar_stdForm]
    ext i
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmat : LinearMap.toMatrix' (twistLin u hu) =
      1 + Matrix.replicateCol Unit ((-(2 : F) * (dotProduct a a)⁻¹) • a) *
        Matrix.replicateRow Unit a := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_toMatrix', hformula, Matrix.toLin'_apply, Matrix.add_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Fintype.sum_unique]
    ring
  rw [hmat, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul,
    mul_assoc, inv_mul_cancel₀ hda_ne, mul_one]
  ring

private lemma lipschitzGroup_parity_det [Invertible (2 : F)] {k : ℕ}
    {u : (CliffordAlgebra (stdForm F k))ˣ} (hu : u ∈ lipschitzGroup (stdForm F k)) :
    ∃ d : ℕ, (u : CliffordAlgebra (stdForm F k)) ∈ evenOdd (stdForm F k) d ∧
      (LinearMap.toMatrix' (twistLin u hu)).det = (-1 : F) ^ d := by
  induction hu using Subgroup.closure_induction'' with
  | one =>
    refine ⟨0, ?_, ?_⟩
    · exact (CliffordAlgebra.even (stdForm F k)).one_mem
    · rw [twistLin_one, LinearMap.toMatrix'_id, Matrix.det_one, pow_zero]
  | mem x hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨1, ?_, ?_⟩
    · rw [← ha, Nat.cast_one]
      exact ι_mem_evenOdd_one (stdForm F k) a
    · rw [pow_one]
      exact det_twistLin_ι (Subgroup.subset_closure ⟨a, ha⟩) ha.symm
  | inv_mem x hx =>
    obtain ⟨a, ha⟩ := hx
    have hxmem : x ∈ lipschitzGroup (stdForm F k) := Subgroup.subset_closure ⟨a, ha⟩
    have hxinv : x⁻¹ ∈ lipschitzGroup (stdForm F k) := inv_mem hxmem
    let := x.invertible
    let : Invertible (ι (stdForm F k) a) := ha.symm ▸ x.invertible
    let : Invertible (stdForm F k a) := invertibleOfInvertibleι (stdForm F k) a
    refine ⟨1, ?_, ?_⟩
    · simp_rw [← invOf_units x, ← ha, invOf_ι, Nat.cast_one]
      exact ι_mem_evenOdd_one (stdForm F k) _
    · have hprod : (LinearMap.toMatrix' (twistLin x hxmem)).det *
          (LinearMap.toMatrix' (twistLin x⁻¹ hxinv)).det = 1 := by
        rw [← Matrix.det_mul, ← LinearMap.toMatrix'_comp, ← twistLin_mul]
        have hlin : twistLin (x * x⁻¹) (mul_mem hxmem hxinv) = LinearMap.id := by
          ext v
          refine congr_fun (ι_injective ?_) _
          simp [twistLin, ι_twistFun]
        rw [hlin, LinearMap.toMatrix'_id, Matrix.det_one]
      rw [det_twistLin_ι hxmem ha.symm, neg_one_mul] at hprod
      rw [pow_one]
      have := congr_arg Neg.neg hprod
      simpa using this
  | mul x y hx hy ihx ihy =>
    obtain ⟨dx, hx_even, hx_det⟩ := ihx
    obtain ⟨dy, hy_even, hy_det⟩ := ihy
    refine ⟨dx + dy, ?_, ?_⟩
    · rw [Units.val_mul, Nat.cast_add]
      exact SetLike.GradedMul.mul_mem hx_even hy_even
    · rw [twistLin_mul hx hy, LinearMap.toMatrix'_comp, Matrix.det_mul, hx_det, hy_det, pow_add]

private lemma spin_toMatrix_mem_SO [Invertible (2 : F)] {k : ℕ} (x : Spin F k) :
    LinearMap.toMatrix' (twistLin (spinGroup.toUnits x) (spinGroup.units_mem_lipschitzGroup x.2)) ∈
      Matrix.specialOrthogonalGroup (Fin k) F := by
  set u := spinGroup.toUnits x
  have hu : u ∈ lipschitzGroup (stdForm F k) := spinGroup.units_mem_lipschitzGroup x.2
  set T := twistLin u hu
  set A := LinearMap.toMatrix' T
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    have hQ : ∀ v : Fin k → F, stdForm F k (T v) = stdForm F k v := by
      intro v
      have hsq : algebraMap F (CliffordAlgebra (stdForm F k)) (stdForm F k (T v)) =
          algebraMap F (CliffordAlgebra (stdForm F k)) (stdForm F k v) := by
        have hι : ι (stdForm F k) (T v) =
            (x : CliffordAlgebra (stdForm F k)) * ι (stdForm F k) v * (↑u⁻¹ : CliffordAlgebra _) := by
          have h := ι_twistFun u hu v
          have huval : (u : CliffordAlgebra (stdForm F k)) = x.1 := rfl
          rw [huval, spinGroup.involute_eq x.2] at h
          exact h
        rw [← ι_sq_scalar, hι]
        calc
          ((x : CliffordAlgebra (stdForm F k)) * ι (stdForm F k) v * ↑u⁻¹) *
              ((x : CliffordAlgebra (stdForm F k)) * ι (stdForm F k) v * ↑u⁻¹)
              = (x : CliffordAlgebra (stdForm F k)) * ι (stdForm F k) v *
                  ((↑u⁻¹ : CliffordAlgebra _) * (u : CliffordAlgebra _)) *
                  ι (stdForm F k) v * ↑u⁻¹ := by
                have huval : (u : CliffordAlgebra (stdForm F k)) = x.1 := rfl
                simp only [huval, mul_assoc]
          _ = (x : CliffordAlgebra (stdForm F k)) * (ι (stdForm F k) v * ι (stdForm F k) v) *
                ↑u⁻¹ := by
                rw [Units.inv_mul, mul_one]
                simp only [mul_assoc]
          _ = (x : CliffordAlgebra (stdForm F k)) *
                algebraMap F (CliffordAlgebra (stdForm F k)) (stdForm F k v) * ↑u⁻¹ := by
                rw [ι_sq_scalar]
          _ = algebraMap F (CliffordAlgebra (stdForm F k)) (stdForm F k v) *
                ((u : CliffordAlgebra _) * ↑u⁻¹) := by
                rw [← Algebra.commutes, mul_assoc]
                rfl
          _ = algebraMap F (CliffordAlgebra (stdForm F k)) (stdForm F k v) := by
                rw [Units.mul_inv, mul_one]
      exact (algebraMap F (CliffordAlgebra (stdForm F k))).injective hsq
    have hdot : ∀ v w : Fin k → F, dotProduct (T v) (T w) = dotProduct v w := by
      intro v w
      have hp : QuadraticMap.polar (stdForm F k) (T v) (T w) =
          QuadraticMap.polar (stdForm F k) v w := by
        simp only [QuadraticMap.polar, ← map_add, hQ]
      rw [polar_stdForm, polar_stdForm] at hp
      have h2 : -(2 : F) ≠ 0 := neg_ne_zero.mpr (isUnit_of_invertible (2 : F)).ne_zero
      exact mul_left_cancel₀ h2 hp
    ext i j
    have hij := hdot (Pi.single i 1) (Pi.single j 1)
    have hT : ∀ v, T v = A.mulVec v := fun v => by simp [A]
    rw [hT, hT] at hij
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct,
      Matrix.mulVec_single, Pi.single_apply, eq_comm] using hij
  · obtain ⟨d, hd_even, hd_det⟩ := lipschitzGroup_parity_det hu
    rw [hd_det]
    have hmod : d % 2 = 0 := by
      by_contra hne
      have hodd : d % 2 = 1 := by omega
      have hd1 : (d : ZMod 2) = 1 := by
        have h1 : ((d % 2 : ℕ) : ZMod 2) = (d : ZMod 2) := by simp
        rw [← h1, hodd, Nat.cast_one]
      rw [hd1] at hd_even
      have hx_inv_even : involute (x : CliffordAlgebra (stdForm F k)) = x :=
        involute_eq_of_mem_even x.2.2
      have hx_inv_odd : involute (x : CliffordAlgebra (stdForm F k)) = -x :=
        involute_eq_of_mem_odd hd_even
      have hx_neg : (x : CliffordAlgebra (stdForm F k)) = -x :=
        hx_inv_even.symm.trans hx_inv_odd
      have h2x : (2 : F) • (x : CliffordAlgebra (stdForm F k)) = 0 := by
        rw [two_smul]
        nth_rw 2 [hx_neg]
        exact add_neg_cancel _
      have hx_zero : (x : CliffordAlgebra (stdForm F k)) = 0 := by
        have := congr_arg (fun z => (⅟(2 : F)) • z) h2x
        simpa [smul_smul] using this
      have h10 : (1 : CliffordAlgebra (stdForm F k)) = 0 := by
        have hmul := spinGroup.coe_mul_star_self x
        rw [hx_zero, zero_mul] at hmul
        exact hmul.symm
      exact one_ne_zero h10
    obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hmod
    rw [hr, pow_mul]
    norm_num

private noncomputable def vectorRep [Invertible (2 : F)] (k : ℕ) : Spin F k →* SO F k where
  toFun x := ⟨LinearMap.toMatrix' (twistLin (spinGroup.toUnits x)
      (spinGroup.units_mem_lipschitzGroup x.2)), spin_toMatrix_mem_SO x⟩
  map_one' := by
    apply Subtype.ext
    change LinearMap.toMatrix' (twistLin (spinGroup.toUnits (1 : Spin F k)) _) = 1
    have h1 : spinGroup.toUnits (1 : Spin F k) = 1 := map_one _
    have hlin : twistLin (spinGroup.toUnits (1 : Spin F k))
        (spinGroup.units_mem_lipschitzGroup (1 : Spin F k).2) = LinearMap.id := by
      ext v
      refine congr_fun (ι_injective ?_) _
      simp [twistLin, ι_twistFun, h1]
    rw [hlin, LinearMap.toMatrix'_id]
  map_mul' x y := by
    apply Subtype.ext
    change LinearMap.toMatrix' (twistLin (spinGroup.toUnits (x * y)) _) =
      LinearMap.toMatrix' (twistLin (spinGroup.toUnits x) _) *
      LinearMap.toMatrix' (twistLin (spinGroup.toUnits y) _)
    rw [← LinearMap.toMatrix'_comp]
    congr 1
    ext v
    refine congr_fun (ι_injective ?_) _
    have hmul : spinGroup.toUnits (x * y) = spinGroup.toUnits x * spinGroup.toUnits y :=
      map_mul _ _ _
    simp only [twistLin, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, ι_twistFun,
      hmul, Units.val_mul, map_mul, mul_inv_rev, mul_assoc]

private lemma vectorRep_represents [Invertible (2 : F)] {k : ℕ} (x : Spin F k) :
    Represents x (vectorRep k x) := by
  intro v
  have h := ι_twistFun (spinGroup.toUnits x) (spinGroup.units_mem_lipschitzGroup x.2) v
  have huval : ((spinGroup.toUnits x : (CliffordAlgebra (stdForm F k))ˣ) :
      CliffordAlgebra (stdForm F k)) = x.1 := rfl
  have hinv : (↑(spinGroup.toUnits x)⁻¹ : CliffordAlgebra (stdForm F k)) =
      ((x⁻¹ : Spin F k) : CliffordAlgebra (stdForm F k)) := rfl
  rw [huval, spinGroup.involute_eq x.2, hinv] at h
  rw [← h]
  congr 1
  change twistFun (spinGroup.toUnits x) (spinGroup.units_mem_lipschitzGroup x.2) v =
    (LinearMap.toMatrix' (twistLin (spinGroup.toUnits x)
      (spinGroup.units_mem_lipschitzGroup x.2))).mulVec v
  simp [twistLin]

private lemma blockDiagMatrix_mulVec_inl {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin m) (Fin m) F) (v : Fin n → F) :
    (blockDiagMatrix A B).mulVec (inlLinear F n m v) = inlLinear F n m (A.mulVec v) := by
  ext k
  simp only [blockDiagMatrix, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, inlLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_equiv finSumFinEquiv.symm _
    (fun s => Matrix.fromBlocks A 0 0 B (finSumFinEquiv.symm k) s * s.elim v (fun _ => 0))
    (fun _ => rfl)]
  cases h : finSumFinEquiv.symm k with
  | inl i =>
    simp [Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
  | inr j =>
    simp [Fintype.sum_sum_type]

private lemma blockDiagMatrix_mulVec_inr {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin m) (Fin m) F) (w : Fin m → F) :
    (blockDiagMatrix A B).mulVec (inrLinear F n m w) = inrLinear F n m (B.mulVec w) := by
  ext k
  simp only [blockDiagMatrix, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, inrLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_equiv finSumFinEquiv.symm _
    (fun s => Matrix.fromBlocks A 0 0 B (finSumFinEquiv.symm k) s * s.elim (fun _ => 0) w)
    (fun _ => rfl)]
  cases h : finSumFinEquiv.symm k with
  | inl i =>
    simp [Fintype.sum_sum_type]
  | inr j =>
    simp [Fintype.sum_sum_type, Matrix.mulVec, dotProduct]

private lemma decomp_fin_add {n m : ℕ} (z : Fin (n + m) → F) :
    z = inlLinear F n m (fun i => z (finSumFinEquiv (.inl i))) +
      inrLinear F n m (fun j => z (finSumFinEquiv (.inr j))) := by
  ext k
  simp only [Pi.add_apply, inlLinear, inrLinear, LinearMap.coe_mk, AddHom.coe_mk]
  cases h : finSumFinEquiv.symm k with
  | inl i =>
    have hk : finSumFinEquiv (.inl i) = k := by rw [← h, Equiv.apply_symm_apply]
    simp only [Sum.elim_inl, add_zero, hk]
  | inr j =>
    have hk : finSumFinEquiv (.inr j) = k := by rw [← h, Equiv.apply_symm_apply]
    simp only [Sum.elim_inr, zero_add, hk]

private lemma vectorRep_spinProdHom [Invertible (2 : F)] (n m : ℕ)
    (x : Spin F n) (y : Spin F m) :
    (vectorRep (n + m) (spinProdHom n m (x, y))).1 =
      blockDiagMatrix (vectorRep n x).1 (vectorRep m y).1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  apply ι_injective
  simp only [Matrix.toLin'_apply]
  rw [← vectorRep_represents (spinProdHom n m (x, y)) z]
  set i₁ := CliffordAlgebra.map (inlIsometry F n m)
  set i₂ := CliffordAlgebra.map (inrIsometry F n m)
  have hφ : ((spinProdHom n m (x, y) : Spin F (n + m)) : CliffordAlgebra (stdForm F (n + m))) =
      i₁ x.1 * i₂ y.1 := rfl
  have hφinv : (((spinProdHom n m (x, y))⁻¹ : Spin F (n + m)) :
      CliffordAlgebra (stdForm F (n + m))) = i₂ (y⁻¹ : Spin F m).1 * i₁ (x⁻¹ : Spin F n).1 := by
    change star (i₁ x.1 * i₂ y.1) = i₂ (star y.1) * i₁ (star x.1)
    rw [star_mul, ← map_star, ← map_star]
  have hinl : ∀ v : Fin n → F,
      (i₁ x.1 * i₂ y.1) * ι (stdForm F (n + m)) (inlLinear F n m v) *
          (i₂ (y⁻¹ : Spin F m).1 * i₁ (x⁻¹ : Spin F n).1) =
        ι (stdForm F (n + m)) ((blockDiagMatrix (vectorRep n x).1 (vectorRep m y).1).mulVec
          (inlLinear F n m v)) := by
    intro v
    have hv : ι (stdForm F (n + m)) (inlLinear F n m v) = i₁ (ι (stdForm F n) v) :=
      (map_apply_ι (inlIsometry F n m) v).symm
    have hcomm : Commute (i₁ (ι (stdForm F n) v)) (i₂ y.1) :=
      commute_map_mul_map_of_isOrtho_of_mem_evenOdd_zero_right
        (inlIsometry F n m) (inrIsometry F n m) (inl_inr_isOrtho n m) _ _
        (ι_mem_evenOdd_one _ v) y.2.2
    have hyinv : i₂ y.1 * i₂ (y⁻¹ : Spin F m).1 = 1 := by
      rw [← map_mul, ← spinGroup.star_eq_inv, spinGroup.coe_mul_star_self y, map_one]
    have hrhs : ι (stdForm F (n + m)) (inlLinear F n m ((vectorRep n x).1.mulVec v)) =
        i₁ (ι (stdForm F n) ((vectorRep n x).1.mulVec v)) :=
      (map_apply_ι (inlIsometry F n m) _).symm
    rw [hv, blockDiagMatrix_mulVec_inl, hrhs, ← vectorRep_represents x v, map_mul, map_mul]
    calc
      i₁ x.1 * i₂ y.1 * i₁ (ι (stdForm F n) v) * (i₂ (y⁻¹ : Spin F m).1 * i₁ (x⁻¹ : Spin F n).1)
          = i₁ x.1 * (i₂ y.1 * i₁ (ι (stdForm F n) v)) * i₂ (y⁻¹ : Spin F m).1 *
              i₁ (x⁻¹ : Spin F n).1 := by simp only [mul_assoc]
      _ = i₁ x.1 * (i₁ (ι (stdForm F n) v) * i₂ y.1) * i₂ (y⁻¹ : Spin F m).1 *
              i₁ (x⁻¹ : Spin F n).1 := by rw [hcomm.eq]
      _ = i₁ x.1 * i₁ (ι (stdForm F n) v) * (i₂ y.1 * i₂ (y⁻¹ : Spin F m).1) *
              i₁ (x⁻¹ : Spin F n).1 := by simp only [mul_assoc]
      _ = i₁ x.1 * i₁ (ι (stdForm F n) v) * i₁ (x⁻¹ : Spin F n).1 := by rw [hyinv, mul_one]
  have hinr : ∀ w : Fin m → F,
      (i₁ x.1 * i₂ y.1) * ι (stdForm F (n + m)) (inrLinear F n m w) *
          (i₂ (y⁻¹ : Spin F m).1 * i₁ (x⁻¹ : Spin F n).1) =
        ι (stdForm F (n + m)) ((blockDiagMatrix (vectorRep n x).1 (vectorRep m y).1).mulVec
          (inrLinear F n m w)) := by
    intro w
    have hw : ι (stdForm F (n + m)) (inrLinear F n m w) = i₂ (ι (stdForm F m) w) :=
      (map_apply_ι (inrIsometry F n m) w).symm
    have hcomm : Commute (i₁ x.1) (i₂ (ι (stdForm F m) ((vectorRep m y).1.mulVec w))) :=
      commute_map_mul_map_of_isOrtho_of_mem_evenOdd_zero_left
        (inlIsometry F n m) (inrIsometry F n m) (inl_inr_isOrtho n m) _ _
        x.2.2 (ι_mem_evenOdd_one _ _)
    have hxinv : i₁ x.1 * i₁ (x⁻¹ : Spin F n).1 = 1 := by
      rw [← map_mul, ← spinGroup.star_eq_inv, spinGroup.coe_mul_star_self x, map_one]
    have hrhs : ι (stdForm F (n + m)) (inrLinear F n m ((vectorRep m y).1.mulVec w)) =
        i₂ (ι (stdForm F m) ((vectorRep m y).1.mulVec w)) :=
      (map_apply_ι (inrIsometry F n m) _).symm
    rw [hw, blockDiagMatrix_mulVec_inr, hrhs]
    calc
      i₁ x.1 * i₂ y.1 * i₂ (ι (stdForm F m) w) * (i₂ (y⁻¹ : Spin F m).1 * i₁ (x⁻¹ : Spin F n).1)
          = i₁ x.1 * (i₂ y.1 * i₂ (ι (stdForm F m) w) * i₂ (y⁻¹ : Spin F m).1) *
              i₁ (x⁻¹ : Spin F n).1 := by simp only [mul_assoc]
      _ = i₁ x.1 * i₂ (y.1 * ι (stdForm F m) w * (y⁻¹ : Spin F m).1) *
              i₁ (x⁻¹ : Spin F n).1 := by simp only [map_mul]
      _ = i₁ x.1 * i₂ (ι (stdForm F m) ((vectorRep m y).1.mulVec w)) *
              i₁ (x⁻¹ : Spin F n).1 := by rw [vectorRep_represents y w]
      _ = i₂ (ι (stdForm F m) ((vectorRep m y).1.mulVec w)) * (i₁ x.1 * i₁ (x⁻¹ : Spin F n).1) := by
            rw [hcomm.eq, mul_assoc]
      _ = i₂ (ι (stdForm F m) ((vectorRep m y).1.mulVec w)) := by rw [hxinv, mul_one]
  rw [hφ, hφinv, decomp_fin_add z, map_add, mul_add, add_mul, Matrix.mulVec_add, map_add,
    hinl, hinr]

end Helpers

end OMA.P_mo_407036

theorem OMA.solution : type_of% @OMA.S_mo_407036.main := by
  intro F _ _ n m
  refine ⟨OMA.P_mo_407036.vectorRep n, OMA.P_mo_407036.vectorRep m,
    OMA.P_mo_407036.vectorRep (n + m), OMA.P_mo_407036.spinProdHom n m, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => OMA.P_mo_407036.vectorRep_represents x
  · exact fun y => OMA.P_mo_407036.vectorRep_represents y
  · exact fun z => OMA.P_mo_407036.vectorRep_represents z
  · exact fun x y => OMA.P_mo_407036.vectorRep_spinProdHom n m x y
  · intro x y
    rfl

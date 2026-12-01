import OMAStatements.S_mo_302001

/-!
# Proof of MathOverflow 302001

We prove that for fixed `M : Matrix (Fin n) (Fin n) ℝ` and `N : Matrix (Fin n) (Fin m) ℝ`
with `N ≠ 0`, if `E = {X | rho (M - N * X) < 1}` is nonempty, then
`closure E = {X | rho (M - N * X) ≤ 1}`.
-/

namespace OMA.P_mo_302001

open OMA.S_mo_302001
open Matrix Polynomial

noncomputable section

/-! ### Part 1: Spectral radius characterizations and closedness of `F` -/

lemma spectrum_matrix_iff {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ (z • (1 : Matrix α α ℂ) - A).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

lemma rho_le_one_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    rho A ≤ 1 ↔ ∀ z : ℂ, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map (algebraMap ℝ ℂ)).det = 0 →
      ‖z‖ ≤ 1 := by
  simp only [rho, spectralRadius]
  constructor
  · intro h z hz
    have hmem : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) :=
      (spectrum_matrix_iff _ z).mpr hz
    have hle : (‖z‖₊ : ENNReal) ≤ ⨆ x ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), (‖x‖₊ : ENNReal) :=
      le_iSup₂ (f := fun x (_ : x ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) => (‖x‖₊ : ENNReal))
        z hmem
    have hle1 : (‖z‖₊ : ENNReal) ≤ 1 := hle.trans h
    exact_mod_cast hle1
  · intro h
    refine iSup₂_le fun z hz => ?_
    have hz0 := (spectrum_matrix_iff _ z).mp hz
    have hnorm : ‖z‖ ≤ 1 := h z hz0
    exact_mod_cast hnorm

lemma rho_lt_one_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    rho A < 1 ↔
      ∃ r : ℝ, r < 1 ∧ 0 ≤ r ∧
        ∀ z : ℂ, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map (algebraMap ℝ ℂ)).det = 0 →
          ‖z‖ ≤ r := by
  simp only [rho, spectralRadius]
  constructor
  · intro h
    have hne : (⨆ x ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), (‖x‖₊ : ENNReal)) ≠ ⊤ := h.ne_top
    set s := ⨆ x ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), (‖x‖₊ : ENNReal)
    refine ⟨s.toReal, ?_, ENNReal.toReal_nonneg, fun z hz => ?_⟩
    · rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal hne ENNReal.one_ne_top).mpr h
    have hmem : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := (spectrum_matrix_iff _ z).mpr hz
    have hle : (‖z‖₊ : ENNReal) ≤ s :=
      le_iSup₂ (f := fun x (_ : x ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) => (‖x‖₊ : ENNReal))
        z hmem
    have hle' := ENNReal.toReal_mono hne hle
    simpa using hle'
  · rintro ⟨r, hr1, _, h⟩
    have hle : (⨆ x ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), (‖x‖₊ : ENNReal)) ≤
        ENNReal.ofReal r := by
      refine iSup₂_le fun z hz => ?_
      have hnorm : ‖z‖ ≤ r := h z ((spectrum_matrix_iff _ z).mp hz)
      calc (‖z‖₊ : ENNReal) = ENNReal.ofReal (‖z‖₊ : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by simpa using hnorm)
    exact hle.trans_lt (ENNReal.ofReal_lt_one.mpr hr1)

lemma det_sub_eq_eval_charpoly {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (z : ℂ) :
    (z • (1 : Matrix α α ℂ) - A).det = A.charpoly.eval z := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  have hev : (Matrix.scalar α (X : ℂ[X]) - C.mapMatrix A).det.eval z =
      ((Matrix.scalar α (X : ℂ[X]) - C.mapMatrix A).map (Polynomial.evalRingHom z)).det := by
    simpa using (RingHom.map_det (Polynomial.evalRingHom z)
      (Matrix.scalar α (X : ℂ[X]) - C.mapMatrix A))
  rw [hev]
  congr 1
  ext i j
  simp [Matrix.scalar, Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma isClosed_rho_le_one (n : ℕ) :
    IsClosed {A : Matrix (Fin n) (Fin n) ℝ | rho A ≤ 1} := by
  have heq : {A : Matrix (Fin n) (Fin n) ℝ | rho A ≤ 1} =
      ⋂ (z : ℂ) (_ : 1 < ‖z‖),
        {A : Matrix (Fin n) (Fin n) ℝ |
          (‖z‖ - 1) ^ n ≤ ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map (algebraMap ℝ ℂ)).det‖} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, rho_le_one_iff]
    constructor
    · intro h z hz
      set AC := A.map (algebraMap ℝ ℂ)
      set p := AC.charpoly
      have hmonic : p.Monic := Matrix.charpoly_monic AC
      have hsplits : p.Splits := IsAlgClosed.splits p
      have hdeg : p.natDegree = n := by
        dsimp only [p]
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hroots_card : p.roots.card = n := by
        rw [← hdeg]
        exact hsplits.natDegree_eq_card_roots.symm
      have hp_eq : p = (p.roots.map (fun r => X - C r)).prod := by
        simpa [hmonic.leadingCoeff] using hsplits.eq_prod_roots
      have heval : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - AC).det =
          (p.roots.map (fun r => z - r)).prod := by
        rw [det_sub_eq_eval_charpoly]
        change p.eval z = _
        rw [hp_eq]
        simp [Polynomial.eval_multiset_prod]
      have hnorm_prod : ∀ s : Multiset ℂ,
          ‖(s.map (fun r => z - r)).prod‖ = (s.map (fun r => ‖z - r‖)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [ih]
      rw [heval, hnorm_prod]
      have hterm : ∀ r ∈ p.roots, ‖z‖ - 1 ≤ ‖z - r‖ := by
        intro r hr
        have hroot : p.IsRoot r := (mem_roots hmonic.ne_zero).mp hr
        have hdet0 : (r • (1 : Matrix (Fin n) (Fin n) ℂ) - AC).det = 0 := by
          rw [det_sub_eq_eval_charpoly]
          exact hroot
        have hr1 : ‖r‖ ≤ 1 := h r hdet0
        linarith [norm_sub_norm_le z r]
      have hprod_ge : ∀ s : Multiset ℂ, (∀ r ∈ s, ‖z‖ - 1 ≤ ‖z - r‖) →
          (‖z‖ - 1) ^ s.card ≤ (s.map (fun r => ‖z - r‖)).prod := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
          exact mul_le_mul (hs a (Multiset.mem_cons_self _ _))
            (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))
            (pow_nonneg (by linarith) _) (by linarith [hs a (Multiset.mem_cons_self _ _)])
      rw [← hroots_card]
      exact hprod_ge p.roots hterm
    · intro h z hz
      by_contra hgt
      push Not at hgt
      have hge := h z hgt
      rw [hz, norm_zero] at hge
      have hpos : 0 < (‖z‖ - 1) ^ n := pow_pos (by linarith) n
      linarith
  rw [heq]
  refine isClosed_iInter fun z => isClosed_iInter fun _ => ?_
  have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ =>
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map (algebraMap ℝ ℂ)).det‖) := by
    refine Continuous.norm ?_
    refine Continuous.matrix_det ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.map_apply]
    refine continuous_const.sub ?_
    exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  exact isClosed_Ici.preimage hcont

lemma closure_E_subset_F {n m : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) :
    closure {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) < 1} ⊆
      {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) ≤ 1} := by
  have hcont : Continuous (fun X : Matrix (Fin m) (Fin n) ℝ => M - N * X) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    refine continuous_const.sub (continuous_finsetSum _ fun k _ => ?_)
    exact continuous_const.mul ((continuous_apply j).comp (continuous_apply k))
  have hclosed : IsClosed {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) ≤ 1} :=
    (isClosed_rho_le_one n).preimage hcont
  exact closure_minimal (fun X (hX : rho (M - N * X) < 1) => hX.le) hclosed

/-! ### Part 2: Matrix conjugation, block triangularity, and linear map eigenvalues -/

lemma det_conj_matrix {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : Matrix β α ℂ) (Q : Matrix α β ℂ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (A : Matrix α α ℂ) (z : ℂ) :
    (z • (1 : Matrix β β ℂ) - P * A * Q).det = (z • (1 : Matrix α α ℂ) - A).det := by
  have hid : z • (1 : Matrix β β ℂ) - P * A * Q = P * (z • (1 : Matrix α α ℂ) - A) * Q := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hPQ, Matrix.mul_assoc]
  let e : (α → ℂ) ≃ₗ[ℂ] (β → ℂ) :=
    { toFun := P.mulVec
      invFun := Q.mulVec
      map_add' := fun x y => Matrix.mulVec_add P x y
      map_smul' := fun c x => Matrix.mulVec_smul P c x
      left_inv := fun x => by
        rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
      right_inv := fun y => by
        rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec] }
  have hcard : Fintype.card β = Fintype.card α := by
    have hfin := e.symm.finrank_eq
    simpa [Module.finrank_pi] using hfin
  let σ : β ≃ α := Fintype.equivOfCardEq hcard
  have hreidx_lhs : (z • (1 : Matrix β β ℂ) - P * A * Q).det =
      ((P.reindex σ (Equiv.refl α)) * (z • (1 : Matrix α α ℂ) - A) *
        (Q.reindex (Equiv.refl α) σ)).det := by
    rw [hid, ← Matrix.det_reindex_self σ (P * (z • (1 : Matrix α α ℂ) - A) * Q)]
    apply congr_arg Matrix.det
    ext i j
    simp [Matrix.mul_apply, Matrix.reindex_apply]
  have hPQ_reidx : P.reindex σ (Equiv.refl α) * Q.reindex (Equiv.refl α) σ = 1 := by
    ext i j
    have h1 : (P * Q) (σ.symm i) (σ.symm j) = (1 : Matrix β β ℂ) (σ.symm i) (σ.symm j) :=
      congr_fun (congr_fun hPQ (σ.symm i)) (σ.symm j)
    simpa [Matrix.mul_apply, Matrix.reindex_apply, Matrix.one_apply] using h1
  rw [hreidx_lhs, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    hPQ_reidx, Matrix.det_one, one_mul]

lemma linearMap_toMatrix_conj_det {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (bV : Module.Basis ι ℝ V) (bW : Module.Basis κ ℝ W)
    (e : V ≃ₗ[ℝ] W) (f : V →ₗ[ℝ] V) (z : ℂ) :
    (z • (1 : Matrix κ κ ℂ) -
        (LinearMap.toMatrix bW bW (e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap)).map
          (algebraMap ℝ ℂ)).det =
      (z • (1 : Matrix ι ι ℂ) - (LinearMap.toMatrix bV bV f).map (algebraMap ℝ ℂ)).det := by
  set P : Matrix κ ι ℝ := LinearMap.toMatrix bV bW e.toLinearMap
  set Q : Matrix ι κ ℝ := LinearMap.toMatrix bW bV e.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix_comp bW bV bW, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix_comp bV bW bV, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
  have hconj : LinearMap.toMatrix bW bW (e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap) =
      P * LinearMap.toMatrix bV bV f * Q := by
    rw [LinearMap.toMatrix_comp bW bV bW, LinearMap.toMatrix_comp bW bV bV, Matrix.mul_assoc]
  have hPQ_C : P.map (algebraMap ℝ ℂ) * Q.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
  have hQP_C : Q.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hQP, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
  rw [hconj, Matrix.map_mul, Matrix.map_mul]
  exact det_conj_matrix _ _ hPQ_C hQP_C _ z

lemma det_smul_real_iff {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    (z • (1 : Matrix α α ℂ) - (t : ℂ) • A).det = 0 ↔
      ((z / (t : ℂ)) • (1 : Matrix α α ℂ) - A).det = 0 := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have heq : z • (1 : Matrix α α ℂ) - (t : ℂ) • A =
      (t : ℂ) • ((z / (t : ℂ)) • (1 : Matrix α α ℂ) - A) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ htC]
  rw [heq, Matrix.det_smul, mul_eq_zero]
  simp [pow_ne_zero _ htC]

noncomputable def projOfIsCompl {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C C' : Submodule ℝ V) (hCC' : IsCompl C C') : V →ₗ[ℝ] C' :=
  (LinearMap.snd ℝ C C').comp (Submodule.prodEquivOfIsCompl C C' hCC').symm.toLinearMap

lemma projOfIsCompl_eq_zero_of_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C C' : Submodule ℝ V} (hCC' : IsCompl C C') {x : V} (hx : x ∈ C) :
    projOfIsCompl C C' hCC' x = 0 := by
  let e := Submodule.prodEquivOfIsCompl C C' hCC'
  have he : e (⟨x, hx⟩, 0) = x := by
    change ((⟨x, hx⟩ : C) : V) + ((0 : C') : V) = x
    simp
  have hsymm : e.symm x = (⟨x, hx⟩, 0) := e.injective (by rw [e.apply_symm_apply, he])
  change (e.symm x).2 = 0
  rw [hsymm]

lemma projOfIsCompl_eq_self_of_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C C' : Submodule ℝ V} (hCC' : IsCompl C C') {x : V} (hx : x ∈ C') :
    projOfIsCompl C C' hCC' x = ⟨x, hx⟩ := by
  let e := Submodule.prodEquivOfIsCompl C C' hCC'
  have he : e (0, ⟨x, hx⟩) = x := by
    change ((0 : C) : V) + ((⟨x, hx⟩ : C') : V) = x
    simp
  have hsymm : e.symm x = (0, ⟨x, hx⟩) := e.injective (by rw [e.apply_symm_apply, he])
  change (e.symm x).2 = ⟨x, hx⟩
  rw [hsymm]

lemma det_invariant_subspace_eq {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι₁ ι₂ ι : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι]
    {C C' : Submodule ℝ V} (hCC' : IsCompl C C')
    (bC : Module.Basis ι₁ ℝ C) (bC' : Module.Basis ι₂ ℝ C') (bV : Module.Basis ι ℝ V)
    (f : V →ₗ[ℝ] V) (hfC : ∀ x ∈ C, f x ∈ C) (z : ℂ) :
    (z • (1 : Matrix ι ι ℂ) - (LinearMap.toMatrix bV bV f).map (algebraMap ℝ ℂ)).det =
      (z • (1 : Matrix ι₁ ι₁ ℂ) -
          (LinearMap.toMatrix bC bC (f.restrict hfC)).map (algebraMap ℝ ℂ)).det *
        (z • (1 : Matrix ι₂ ι₂ ℂ) -
          (LinearMap.toMatrix bC' bC'
            ((projOfIsCompl C C' hCC').comp (f.comp C'.subtype))).map (algebraMap ℝ ℂ)).det := by
  let bsum : Module.Basis (ι₁ ⊕ ι₂) ℝ (C × C') := bC.prod bC'
  let e : (C × C') ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl C C' hCC'
  have h1 := linearMap_toMatrix_conj_det bV bsum e.symm f z
  rw [← h1]
  have he_inl : ∀ j : ι₁, e (bsum (Sum.inl j)) = (bC j : V) := by
    intro j
    simp [e, bsum]
  have he_inr : ∀ j : ι₂, e (bsum (Sum.inr j)) = (bC' j : V) := by
    intro j
    simp [e, bsum]
  have hM : LinearMap.toMatrix bsum bsum (e.symm.toLinearMap ∘ₗ f ∘ₗ e.symm.symm.toLinearMap) =
      Matrix.fromBlocks
        (LinearMap.toMatrix bC bC (f.restrict hfC))
        (LinearMap.toMatrix bC' bC
          ((LinearMap.fst ℝ C C').comp (e.symm.toLinearMap.comp (f.comp C'.subtype))))
        0
        (LinearMap.toMatrix bC' bC'
          ((projOfIsCompl C C' hCC').comp (f.comp C'.subtype))) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_symm, he_inl]
      have hmem : f (bC j : V) ∈ C := hfC _ (bC j).2
      have hfst : e.symm (f (bC j : V)) = (⟨f (bC j : V), hmem⟩, 0) := by
        apply e.injective
        rw [e.apply_symm_apply]
        simp [e]
      rw [hfst]
      simp [bsum, LinearMap.restrict_apply]
    · simp only [Matrix.fromBlocks_apply₁₂, LinearMap.toMatrix_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_symm, he_inr, Submodule.coe_subtype]
      simp [bsum]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm, he_inl]
      have hmem : f (bC j : V) ∈ C := hfC _ (bC j).2
      have hfst : e.symm (f (bC j : V)) = (⟨f (bC j : V), hmem⟩, 0) := by
        apply e.injective
        rw [e.apply_symm_apply]
        simp [e]
      rw [hfst]
      simp [bsum]
    · simp only [Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_symm, he_inr, Submodule.coe_subtype]
      change (bsum.repr (e.symm (f (bC' j : V)))) (Sum.inr i) =
        (bC'.repr ((e.symm (f (bC' j : V))).2)) i
      simp [bsum]
  have heq_det : (z • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ) -
        (LinearMap.toMatrix bsum bsum (e.symm.toLinearMap ∘ₗ f ∘ₗ e.symm.symm.toLinearMap)).map
          (algebraMap ℝ ℂ)) =
      Matrix.fromBlocks
        (z • (1 : Matrix ι₁ ι₁ ℂ) -
          (LinearMap.toMatrix bC bC (f.restrict hfC)).map (algebraMap ℝ ℂ))
        (- ((LinearMap.toMatrix bC' bC
          ((LinearMap.fst ℝ C C').comp (e.symm.toLinearMap.comp (f.comp C'.subtype)))).map
            (algebraMap ℝ ℂ)))
        0
        (z • (1 : Matrix ι₂ ι₂ ℂ) -
          (LinearMap.toMatrix bC' bC'
            ((projOfIsCompl C C' hCC').comp (f.comp C'.subtype))).map (algebraMap ℝ ℂ)) := by
    rw [hM]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  rw [heq_det, Matrix.det_fromBlocks_zero₂₁]

/-! ### Part 3: Controllable filtration, grading, and perturbation -/

lemma exists_rel_compl {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (P Q : Submodule ℝ V) (hPQ : P ≤ Q) :
    ∃ R : Submodule ℝ V, R ≤ Q ∧ P ⊓ R = ⊥ ∧ P ⊔ R = Q := by
  let P0 : Submodule ℝ Q := P.comap Q.subtype
  obtain ⟨R0, hR0⟩ := P0.exists_isCompl
  refine ⟨R0.map Q.subtype, Submodule.map_subtype_le Q R0, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨hxP, y, hyR0, rfl⟩
    have hyP0 : y ∈ P0 := hxP
    have hybot : y ∈ P0 ⊓ R0 := ⟨hyP0, hyR0⟩
    rw [hR0.inf_eq_bot, Submodule.mem_bot] at hybot
    simp [hybot]
  · refine le_antisymm (sup_le hPQ (Submodule.map_subtype_le Q R0)) ?_
    intro x hxQ
    have hx_mem : (⟨x, hxQ⟩ : Q) ∈ P0 ⊔ R0 := by rw [hR0.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx_mem with ⟨⟨p, hpQ⟩, hpP0, ⟨r, hrQ⟩, hrR0, hpr⟩
    have hprV : p + r = x := congr_arg Subtype.val hpr
    rw [← hprV]
    exact Submodule.add_mem_sup hpP0 ⟨⟨r, hrQ⟩, hrR0, rfl⟩

private lemma complProj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P Q : Submodule ℝ V) (hPQ : IsCompl P Q) :
    ∃ p : V →ₗ[ℝ] V, (∀ v, p v ∈ P) ∧ (∀ v, v - p v ∈ Q) := by
  have hex : ∀ v : V, ∃ a : V, a ∈ P ∧ v - a ∈ Q := fun v => by
    have hv : v ∈ P ⊔ Q := by rw [hPQ.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, hab⟩
    refine ⟨a, ha, ?_⟩
    have hsub : v - a = b := by rw [← hab]; exact add_sub_cancel_left a b
    rwa [hsub]
  have huniq : ∀ v a₁ a₂ : V, a₁ ∈ P → v - a₁ ∈ Q → a₂ ∈ P → v - a₂ ∈ Q → a₁ = a₂ := by
    intro v a₁ a₂ ha₁ hb₁ ha₂ hb₂
    have hmem : a₁ - a₂ ∈ P ⊓ Q := by
      refine ⟨P.sub_mem ha₁ ha₂, ?_⟩
      have heq : a₁ - a₂ = (v - a₂) - (v - a₁) := by abel
      rw [heq]
      exact Q.sub_mem hb₂ hb₁
    rw [hPQ.inf_eq_bot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  let f : V → V := fun v => Classical.choose (hex v)
  have hfP : ∀ v, f v ∈ P := fun v => (Classical.choose_spec (hex v)).1
  have hfQ : ∀ v, v - f v ∈ Q := fun v => (Classical.choose_spec (hex v)).2
  refine ⟨{
    toFun := f
    map_add' := fun x y => by
      refine huniq (x + y) (f (x + y)) (f x + f y) (hfP _) (hfQ _) (P.add_mem (hfP x) (hfP y)) ?_
      have heq : (x + y) - (f x + f y) = (x - f x) + (y - f y) := by abel
      rw [heq]
      exact Q.add_mem (hfQ x) (hfQ y)
    map_smul' := fun c x => by
      change f (c • x) = c • f x
      refine huniq (c • x) (f (c • x)) (c • f x) (hfP _) (hfQ _) (P.smul_mem c (hfP x)) ?_
      have heq : c • x - c • f x = c • (x - f x) := by rw [smul_sub]
      rw [heq]
      exact Q.smul_mem c (hfQ x)
  }, hfP, hfQ⟩

lemma controllable_K_top {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} (A : V →ₗ[ℝ] V) (B : (Fin m → ℝ) →ₗ[ℝ] V)
    (hctrl : (⨆ k : ℕ, LinearMap.range ((A ^ k) ∘ₗ B)) = ⊤) :
    ∃ N : ℕ,
      let K : ℕ → Submodule ℝ V := fun k =>
        Nat.rec ⊥ (fun _ W => (W ⊔ LinearMap.range B).comap A) k
      K (N + 1) = ⊤ := by
  let K : ℕ → Submodule ℝ V := fun k =>
    Nat.rec ⊥ (fun _ W => (W ⊔ LinearMap.range B).comap A) k
  have hK0 : K 0 = ⊥ := rfl
  have hK_succ : ∀ k, K (k + 1) = (K k ⊔ LinearMap.range B).comap A := fun _ => rfl
  have hmono : Monotone K := by
    refine monotone_nat_of_le_succ fun k => ?_
    induction k with
    | zero => rw [hK0]; exact bot_le
    | succ k ih =>
      rw [hK_succ k, hK_succ (k + 1)]
      exact Submodule.comap_mono (sup_le_sup_right ih _)
  have hstab : ∃ N : ℕ, K (N + 1) = K N := by
    by_contra hne
    push Not at hne
    have hlt : ∀ k : ℕ, K k < K (k + 1) :=
      fun k => lt_of_le_of_ne (hmono (Nat.le_succ k)) (hne k).symm
    have hfalse : ∀ (f : ℕ → ℕ), (∀ k, f k < f (k + 1)) → ∀ d, f (d + 1) ≤ d → False := by
      intro f hf d hb
      have hge : ∀ k : ℕ, k ≤ f k := by
        intro k
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih => have := hf k; omega
      have := hge (d + 1)
      omega
    exact hfalse _ (fun k => Submodule.finrank_lt_finrank_of_lt (hlt k))
      (Module.finrank ℝ V) (Submodule.finrank_le _)
  obtain ⟨N, hN_stab⟩ := hstab
  have hrange_sup : LinearMap.range B ⊔ LinearMap.range A = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hctrl]
    refine iSup_le fun k => ?_
    cases k with
    | zero => exact le_sup_of_le_left (by rw [pow_zero]; change LinearMap.range (LinearMap.id ∘ₗ B) ≤ _; rw [LinearMap.id_comp])
    | succ k =>
      refine le_sup_of_le_right ?_
      rintro _ ⟨x, rfl⟩
      change (A ^ (k + 1)) (B x) ∈ LinearMap.range A
      rw [pow_succ', Module.End.mul_apply]
      exact ⟨(A ^ k) (B x), rfl⟩
  set S := K N ⊔ LinearMap.range B
  have hS_sup : S ⊔ LinearMap.range A = ⊤ := by
    rw [sup_assoc, sup_comm (LinearMap.range B), ← sup_assoc]
    calc (K N ⊔ LinearMap.range A) ⊔ LinearMap.range B
        = K N ⊔ (LinearMap.range A ⊔ LinearMap.range B) := sup_assoc _ _ _
      _ = K N ⊔ (LinearMap.range B ⊔ LinearMap.range A) := by rw [sup_comm (LinearMap.range A)]
      _ = K N ⊔ ⊤ := by rw [hrange_sup]
      _ = ⊤ := sup_top_eq _
  let f : V →ₗ[ℝ] (V ⧸ S) := S.mkQ.comp A
  have hker_f : LinearMap.ker f = S.comap A := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrange_f : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro y _
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective S y
    have hv : v ∈ S ⊔ LinearMap.range A := by rw [hS_sup]; trivial
    rcases Submodule.mem_sup.mp hv with ⟨s, hs, _, ⟨x, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    change S.mkQ (A x) = S.mkQ (s + A x)
    have hs0 : S.mkQ s = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact hs
    rw [map_add, hs0, zero_add]
  have hdim_f := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange_f, finrank_top, hker_f] at hdim_f
  have hdim_S := Submodule.finrank_quotient_add_finrank S
  have hdim_eq : Module.finrank ℝ (S.comap A) = Module.finrank ℝ S := by omega
  have hKN_eq_S : K N = S := by
    obtain ⟨R, hRS, hKNR_inf, hKNR_sup⟩ := exists_rel_compl (K N) S le_sup_left
    obtain ⟨T, hST⟩ := S.exists_isCompl
    let RT : Submodule ℝ V := R ⊔ T
    have hK_compl : IsCompl (K N) RT := by
      refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_), codisjoint_iff.mpr ?_⟩
      · rintro v ⟨hvK, hvRT⟩
        rcases Submodule.mem_sup.mp hvRT with ⟨r, hr, t, ht, rfl⟩
        have htr : t ∈ S ⊓ T := by
          refine ⟨?_, ht⟩
          have hvS : r + t ∈ S := (le_sup_left : K N ≤ S) hvK
          have hsub := S.sub_mem hvS (hRS hr)
          rwa [add_sub_cancel_left] at hsub
        rw [hST.inf_eq_bot, Submodule.mem_bot] at htr
        subst htr
        rw [add_zero] at hvK
        have hvr : r ∈ K N ⊓ R := ⟨hvK, hr⟩
        rw [hKNR_inf, Submodule.mem_bot] at hvr
        simp [hvr]
      · dsimp [RT]
        rw [← sup_assoc, hKNR_sup, hST.sup_eq_top]
    obtain ⟨p_KN, hpKN_P, hpKN_Q⟩ := complProj (K N) RT hK_compl
    obtain ⟨p_T, hpT_P, hpT_Q⟩ := complProj T S hST.symm
    let ψ : V →ₗ[ℝ] V := p_KN + p_T.comp A
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hv' : p_KN v + p_T (A v) = 0 := hv
      have hpT_mem : p_T (A v) ∈ T := hpT_P (A v)
      have hpKN_mem : p_KN v ∈ S := (le_sup_left : K N ≤ S) (hpKN_P v)
      have h_eq : p_KN v = - p_T (A v) := eq_neg_of_add_eq_zero_left hv'
      have hpT_S : p_T (A v) ∈ S := by
        rw [← neg_neg (p_T (A v)), ← h_eq]
        exact S.neg_mem hpKN_mem
      have hpT_zero : p_T (A v) = 0 := by
        have hmem : p_T (A v) ∈ S ⊓ T := ⟨hpT_S, hpT_mem⟩
        rw [hST.inf_eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      have hpKN_zero : p_KN v = 0 := by rw [h_eq, hpT_zero, neg_zero]
      have hv_RT : v ∈ RT := by
        have hsub := hpKN_Q v
        rw [hpKN_zero, sub_zero] at hsub
        exact hsub
      have hAv_S : A v ∈ S := by
        have hsub := hpT_Q (A v)
        rw [hpT_zero, sub_zero] at hsub
        exact hsub
      have hv_KN : v ∈ K N := by
        have hv1 : v ∈ K (N + 1) := hAv_S
        rwa [hN_stab] at hv1
      have hbot : v ∈ K N ⊓ RT := ⟨hv_KN, hv_RT⟩
      rw [hK_compl.inf_eq_bot, Submodule.mem_bot] at hbot
      exact hbot
    have hψ_surj : Function.Surjective ψ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ψ) rfl).mp hψ_inj
    refine le_antisymm le_sup_left fun x hxS => ?_
    obtain ⟨v, hv⟩ := hψ_surj x
    have hv' : p_KN v + p_T (A v) = x := hv
    have hpT_mem : p_T (A v) ∈ T := hpT_P (A v)
    have hpT_S : p_T (A v) ∈ S := by
      have hsub : p_T (A v) = x - p_KN v := eq_sub_of_add_eq' hv'
      rw [hsub]
      exact S.sub_mem hxS ((le_sup_left : K N ≤ S) (hpKN_P v))
    have hpT_zero : p_T (A v) = 0 := by
      have hmem : p_T (A v) ∈ S ⊓ T := ⟨hpT_S, hpT_mem⟩
      rw [hST.inf_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    rw [hpT_zero, add_zero] at hv'
    rw [← hv']
    exact hpKN_P v
  have hB_le : LinearMap.range B ≤ K N := by
    rw [hKN_eq_S]
    exact le_sup_right
  have hKN_inv : ∀ v ∈ K N, A v ∈ K N := by
    intro v hv
    have hv' : v ∈ K (N + 1) := hN_stab.symm ▸ hv
    have hmem : A v ∈ S := hv'
    rwa [← hKN_eq_S] at hmem
  have hKN_top : K N = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hctrl]
    refine iSup_le fun k => ?_
    induction k with
    | zero =>
      rw [pow_zero]
      change LinearMap.range (LinearMap.id ∘ₗ B) ≤ K N
      rw [LinearMap.id_comp]
      exact hB_le
    | succ k ih =>
      rintro _ ⟨x, rfl⟩
      change (A ^ (k + 1)) (B x) ∈ K N
      rw [pow_succ', Module.End.mul_apply]
      exact hKN_inv _ (ih ⟨x, rfl⟩)
  refine ⟨N, ?_⟩
  change K (N + 1) = ⊤
  rw [hN_stab]
  exact hKN_top

lemma controllable_grading {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} (A : V →ₗ[ℝ] V) (B : (Fin m → ℝ) →ₗ[ℝ] V)
    (hctrl : (⨆ k : ℕ, LinearMap.range ((A ^ k) ∘ₗ B)) = ⊤) :
    ∃ (N : ℕ) (E B_sub : Fin (N + 1) → Submodule ℝ V),
      DirectSum.IsInternal E ∧
      (∀ k, B_sub k ≤ E k ⊓ LinearMap.range B) ∧
      (⨆ k, B_sub k) = LinearMap.range B ∧
      (∀ k : Fin (N + 1), ∀ u ∈ E k,
        A u ∈ (if _hk : k.1 = 0 then (⊥ : Submodule ℝ V)
          else E ⟨k.1 - 1, by omega⟩) ⊔ LinearMap.range B) := by
  obtain ⟨N0, hN0⟩ := controllable_K_top A B hctrl
  -- `N0` satisfies `K (N0 + 1) = ⊤`; if `N0 = 0`, `K 1 = ⊤`, else `N := N0` and `K (N + 1) = ⊤`.
  let K : ℕ → Submodule ℝ V := fun k =>
    Nat.rec ⊥ (fun _ W => (W ⊔ LinearMap.range B).comap A) k
  have hK0 : K 0 = ⊥ := rfl
  have hK_succ : ∀ k, K (k + 1) = (K k ⊔ LinearMap.range B).comap A := fun _ => rfl
  have hmono : Monotone K := by
    refine monotone_nat_of_le_succ fun k => ?_
    induction k with
    | zero => rw [hK0]; exact bot_le
    | succ k ih =>
      rw [hK_succ k, hK_succ (k + 1)]
      exact Submodule.comap_mono (sup_le_sup_right ih _)
  have hKN : K (N0 + 1) = ⊤ := hN0
  have hstep_ind : ∀ r : ℕ, r ≤ N0 + 1 →
      ∃ (E B_sub : Fin (N0 + 1) → Submodule ℝ V),
        (∀ k : Fin (N0 + 1), N0 + 1 - r ≤ k.1 →
          K k.1 ⊓ E k = ⊥ ∧ K k.1 ⊔ E k = K (k.1 + 1) ∧
          B_sub k ≤ E k ⊓ LinearMap.range B ∧
          (LinearMap.range B ⊓ K k.1) ⊔ B_sub k = LinearMap.range B ⊓ K (k.1 + 1)) ∧
        (∀ k : Fin (N0 + 1), N0 + 1 - r ≤ k.1 → ∀ _hk : k.1 < N0,
          Submodule.map A (E ⟨k.1 + 1, by omega⟩) ≤ E k ⊔ LinearMap.range B) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ => ⊥, fun _ => ⊥, fun k hk => ?_, fun k hk _ => ?_⟩
      · omega
      · omega
    | succ r ih =>
      intro hr
      obtain ⟨E0, B0, h1, h2⟩ := ih (Nat.le_of_succ_le hr)
      let k0 : ℕ := N0 - r
      have hk0_lt : k0 < N0 + 1 := by omega
      let k0_fin : Fin (N0 + 1) := ⟨k0, hk0_lt⟩
      -- Choose `B_sub k0_fin` complement of `range B ⊓ K k0` in `range B ⊓ K (k0 + 1)`
      have hBk_le : LinearMap.range B ⊓ K k0 ≤ LinearMap.range B ⊓ K (k0 + 1) :=
        inf_le_inf_left _ (hmono (Nat.le_succ k0))
      obtain ⟨Bk0, hBk0_le, hBk0_inf, hBk0_sup⟩ := exists_rel_compl _ _ hBk_le
      -- Choose `V_k0` from `E0 ⟨k0 + 1, ...⟩` when `k0 < N0`
      have hVk_exists : ∃ V_k0 : Submodule ℝ V,
          V_k0 ≤ K (k0 + 1) ∧
          (K k0 ⊔ (LinearMap.range B ⊓ K (k0 + 1))) ⊓ V_k0 = ⊥ ∧
          (∀ _hk : k0 < N0, Submodule.map A (E0 ⟨k0 + 1, by omega⟩) ≤ V_k0 ⊔ LinearMap.range B) := by
        by_cases hk0N : k0 < N0
        · let E_above := E0 ⟨k0 + 1, by omega⟩
          have h_above := h1 ⟨k0 + 1, by omega⟩ (by dsimp; omega)
          obtain ⟨RB, hRB_le, hRB_inf, hRB_sup⟩ :=
            exists_rel_compl (LinearMap.range B ⊓ K (k0 + 1)) (LinearMap.range B) inf_le_left
          have hdisj_KRB : K (k0 + 1) ⊓ RB = ⊥ := by
            rw [eq_bot_iff]
            rintro x ⟨hxK, hxRB⟩
            have hxB : x ∈ LinearMap.range B := hRB_le hxRB
            have hx_in : x ∈ (LinearMap.range B ⊓ K (k0 + 1)) ⊓ RB := ⟨⟨hxB, hxK⟩, hxRB⟩
            rwa [hRB_inf] at hx_in
          have hsup_KRB : K (k0 + 1) ⊔ RB = K (k0 + 1) ⊔ LinearMap.range B := by
            refine le_antisymm (sup_le le_sup_left (hRB_le.trans le_sup_right)) ?_
            refine sup_le le_sup_left ?_
            intro x hxB
            have : x ∈ (LinearMap.range B ⊓ K (k0 + 1)) ⊔ RB := by rw [hRB_sup]; exact hxB
            rcases Submodule.mem_sup.mp this with ⟨y, hy, z, hz, rfl⟩
            exact Submodule.add_mem_sup hy.2 hz
          let S_amb := K (k0 + 1) ⊔ LinearMap.range B
          let K_sub : Submodule ℝ S_amb := (K (k0 + 1)).comap S_amb.subtype
          let RB_sub : Submodule ℝ S_amb := RB.comap S_amb.subtype
          have hcompl_amb : IsCompl K_sub RB_sub := by
            rw [isCompl_iff, disjoint_iff, codisjoint_iff]
            refine ⟨?_, ?_⟩
            · rw [eq_bot_iff]
              rintro ⟨x, hxS⟩ ⟨hxK, hxRB⟩
              have hx0 : x ∈ K (k0 + 1) ⊓ RB := ⟨hxK, hxRB⟩
              rw [hdisj_KRB, Submodule.mem_bot] at hx0
              exact Subtype.ext hx0
            · rw [eq_top_iff]
              rintro ⟨x, hxS⟩ _
              have hx' : x ∈ K (k0 + 1) ⊔ RB := by rw [hsup_KRB]; exact hxS
              rcases Submodule.mem_sup.mp hx' with ⟨y, hyK, z, hzRB, rfl⟩
              have hy_mem : (⟨y, Submodule.mem_sup_left hyK⟩ : S_amb) ∈ K_sub := hyK
              have hz_mem : (⟨z, Submodule.mem_sup_right (hRB_le hzRB)⟩ : S_amb) ∈ RB_sub := hzRB
              exact Submodule.add_mem_sup hy_mem hz_mem
          have hA_map : Submodule.map A E_above ≤ S_amb := by
            rintro _ ⟨u, huE, rfl⟩
            have hK_above : K (k0 + 1) ⊔ E_above = K (k0 + 2) := h_above.2.1
            have huK : u ∈ K (k0 + 2) := hK_above ▸ Submodule.mem_sup_right huE
            exact huK
          let A_res : E_above →ₗ[ℝ] S_amb := LinearMap.codRestrict S_amb (A.comp E_above.subtype)
            fun ⟨u, hu⟩ => hA_map ⟨u, hu, rfl⟩
          let e_amb := Submodule.prodEquivOfIsCompl K_sub RB_sub hcompl_amb
          let proj : S_amb →ₗ[ℝ] K_sub := (LinearMap.fst ℝ K_sub RB_sub).comp e_amb.symm.toLinearMap
          let φ : E_above →ₗ[ℝ] K (k0 + 1) :=
            (S_amb.subtype.comp ((K_sub.subtype).comp (proj.comp A_res))) |>.codRestrict
              (K (k0 + 1)) fun u => (proj (A_res u)).2
          let V_k0 : Submodule ℝ V := (LinearMap.range φ).map (K (k0 + 1)).subtype
          refine ⟨V_k0, Submodule.map_subtype_le _ _, ?_, fun _ => ?_⟩
          · rw [eq_bot_iff]
            rintro w ⟨hw_base, hwV⟩
            rcases hwV with ⟨_, ⟨⟨u, huE⟩, rfl⟩, rfl⟩
            change (φ ⟨u, huE⟩ : V) ∈ K k0 ⊔ (LinearMap.range B ⊓ K (k0 + 1)) at hw_base
            have hdiff : A u - (φ ⟨u, huE⟩ : V) ∈ RB := by
              have hsum : e_amb (e_amb.symm (A_res ⟨u, huE⟩)) = A_res ⟨u, huE⟩ :=
                e_amb.apply_symm_apply _
              have hval : ((e_amb.symm (A_res ⟨u, huE⟩)).1 : V) +
                  ((e_amb.symm (A_res ⟨u, huE⟩)).2 : V) = A u := by
                have hval_S : ((e_amb.symm (A_res ⟨u, huE⟩)).1 : S_amb) +
                    ((e_amb.symm (A_res ⟨u, huE⟩)).2 : S_amb) = A_res ⟨u, huE⟩ := hsum
                exact congr_arg Subtype.val hval_S
              have hsub : A u - (φ ⟨u, huE⟩ : V) =
                  ((e_amb.symm (A_res ⟨u, huE⟩)).2 : V) := by
                change A u - ((e_amb.symm (A_res ⟨u, huE⟩)).1 : V) = _
                rw [← hval]
                abel
              rw [hsub]
              exact (e_amb.symm (A_res ⟨u, huE⟩)).2.2
            have hAu : A u ∈ K k0 ⊔ LinearMap.range B := by
              have hbase_le : K k0 ⊔ (LinearMap.range B ⊓ K (k0 + 1)) ≤ K k0 ⊔ LinearMap.range B :=
                sup_le le_sup_left (inf_le_left.trans le_sup_right)
              have h1' : (φ ⟨u, huE⟩ : V) ∈ K k0 ⊔ LinearMap.range B :=
                hbase_le hw_base
              have h2' : A u - (φ ⟨u, huE⟩ : V) ∈ K k0 ⊔ LinearMap.range B :=
                Submodule.mem_sup_right (hRB_le hdiff)
              have : (φ ⟨u, huE⟩ : V) + (A u - (φ ⟨u, huE⟩ : V)) = A u := add_sub_cancel _ _
              rw [← this]
              exact Submodule.add_mem _ h1' h2'
            have huK1 : u ∈ K (k0 + 1) := hAu
            have hu0 : u ∈ K (k0 + 1) ⊓ E_above := ⟨huK1, huE⟩
            rw [h_above.1, Submodule.mem_bot] at hu0
            subst hu0
            have : (⟨0, huE⟩ : E_above) = 0 := rfl
            simp [this]
          · rintro _ ⟨u, huE, rfl⟩
            have hsum : e_amb (e_amb.symm (A_res ⟨u, huE⟩)) = A_res ⟨u, huE⟩ :=
              e_amb.apply_symm_apply _
            have hval : (φ ⟨u, huE⟩ : V) +
                ((e_amb.symm (A_res ⟨u, huE⟩)).2 : V) = A u := by
              have hval_S : ((e_amb.symm (A_res ⟨u, huE⟩)).1 : S_amb) +
                  ((e_amb.symm (A_res ⟨u, huE⟩)).2 : S_amb) = A_res ⟨u, huE⟩ := hsum
              exact congr_arg Subtype.val hval_S
            rw [← hval]
            refine Submodule.add_mem_sup ⟨φ ⟨u, huE⟩, ⟨⟨u, huE⟩, rfl⟩, rfl⟩ ?_
            exact hRB_le (e_amb.symm (A_res ⟨u, huE⟩)).2.2
        · refine ⟨⊥, bot_le, inf_bot_eq _, fun hk => absurd hk hk0N⟩
      obtain ⟨V_k0, hVk0_le, hVk0_inf, hVk0_map⟩ := hVk_exists
      let Base := K k0 ⊔ (LinearMap.range B ⊓ K (k0 + 1))
      have hBase_le : Base ⊔ V_k0 ≤ K (k0 + 1) :=
        sup_le (sup_le (hmono (Nat.le_succ k0)) inf_le_right) hVk0_le
      obtain ⟨Dk0, hDk0_le, hDk0_inf, hDk0_sup⟩ := exists_rel_compl _ _ hBase_le
      let Ek0 : Submodule ℝ V := Bk0 ⊔ V_k0 ⊔ Dk0
      let E' : Fin (N0 + 1) → Submodule ℝ V := Function.update E0 k0_fin Ek0
      let B' : Fin (N0 + 1) → Submodule ℝ V := Function.update B0 k0_fin Bk0
      refine ⟨E', B', fun k hk => ?_, fun k hk hkN => ?_⟩
      · by_cases hkk0 : k = k0_fin
        · subst hkk0
          have hKk0_Ek0 : K k0 ⊓ Ek0 = ⊥ := by
            rw [eq_bot_iff]
            rintro x ⟨hxK, hxE⟩
            rcases Submodule.mem_sup.mp hxE with ⟨bv, hbv, d, hdD, rfl⟩
            rcases Submodule.mem_sup.mp hbv with ⟨b, hbB, v, hvV, rfl⟩
            have hbv_in : b + v ∈ K (k0 + 1) :=
              Submodule.add_mem _ (hBk0_le hbB).2 (hVk0_le hvV)
            have hd_in : d ∈ (Base ⊔ V_k0) ⊓ Dk0 := by
              refine ⟨?_, hdD⟩
              have hd_eq : d = (b + v + d) - (b + v) := by abel
              rw [hd_eq]
              have hsum_in : b + v + d ∈ K k0 := hxK
              have hbase_in : (b + v + d) - b ∈ Base ⊔ V_k0 := by
                have hb_in : b ∈ LinearMap.range B ⊓ K (k0 + 1) := hBk0_le hbB
                exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left hsum_in))
                  (Submodule.mem_sup_left (Submodule.mem_sup_right hb_in))
              have : (b + v + d) - (b + v) = ((b + v + d) - b) - v := by abel
              rw [this]
              exact Submodule.sub_mem _ hbase_in (Submodule.mem_sup_right hvV)
            rw [hDk0_inf, Submodule.mem_bot] at hd_in
            subst hd_in
            rw [add_zero] at hxK
            have hv_in : v ∈ Base ⊓ V_k0 := by
              refine ⟨?_, hvV⟩
              have hv_eq : v = (b + v) - b := by abel
              rw [hv_eq]
              exact Submodule.sub_mem _ (Submodule.mem_sup_left hxK)
                (Submodule.mem_sup_right (hBk0_le hbB))
            rw [hVk0_inf, Submodule.mem_bot] at hv_in
            subst hv_in
            rw [add_zero] at hxK
            have hb_in : b ∈ (LinearMap.range B ⊓ K k0) ⊓ Bk0 :=
              ⟨⟨(hBk0_le hbB).1, hxK⟩, hbB⟩
            rw [hBk0_inf] at hb_in
            simpa only [add_zero] using hb_in
          have hKk0_sup : K k0 ⊔ Ek0 = K (k0 + 1) := by
            refine le_antisymm ?_ ?_
            · exact sup_le (hmono (Nat.le_succ k0))
                (sup_le (sup_le ((hBk0_le).trans inf_le_right) hVk0_le) hDk0_le)
            · rw [← hDk0_sup]
              refine sup_le (sup_le (sup_le le_sup_left ?_) ?_) ?_
              · intro x hx
                have : x ∈ (LinearMap.range B ⊓ K k0) ⊔ Bk0 := by rw [hBk0_sup]; exact hx
                rcases Submodule.mem_sup.mp this with ⟨y, hy, z, hz, rfl⟩
                exact Submodule.add_mem_sup hy.2
                  (Submodule.mem_sup_left (Submodule.mem_sup_left hz))
              · exact le_sup_right.trans (le_sup_left.trans le_sup_right)
              · exact le_sup_right.trans le_sup_right
          dsimp only [E', B']
          rw [Function.update_self, Function.update_self]
          exact ⟨hKk0_Ek0, hKk0_sup, le_inf (le_sup_left.trans le_sup_left)
            (hBk0_le.trans inf_le_left), hBk0_sup⟩
        · have hne : k.1 ≠ k0 := fun h => hkk0 (Fin.ext h)
          have hge : N0 + 1 - r ≤ k.1 := by omega
          simpa [E', B', Function.update_of_ne hkk0] using h1 k hge
      · by_cases hkk0 : k = k0_fin
        · subst hkk0
          have hk0_lt' : k0 + 1 < N0 + 1 := by simp only [k0_fin] at hkN; omega
          have hne_above : (⟨k0 + 1, hk0_lt'⟩ : Fin (N0 + 1)) ≠ k0_fin := by
            intro h; have := congr_arg Fin.val h; dsimp [k0_fin] at this; omega
          change Submodule.map A (E' ⟨k0 + 1, hk0_lt'⟩) ≤ E' k0_fin ⊔ LinearMap.range B
          dsimp only [E']
          rw [Function.update_of_ne hne_above, Function.update_self]
          exact (hVk0_map hkN).trans (sup_le_sup_right (le_sup_right.trans le_sup_left) _)
        · have hne_k : k.1 ≠ k0 := fun h => hkk0 (Fin.ext h)
          have hge : N0 + 1 - r ≤ k.1 := by omega
          have hk_lt' : k.1 + 1 < N0 + 1 := by omega
          have hne_above : (⟨k.1 + 1, hk_lt'⟩ : Fin (N0 + 1)) ≠ k0_fin := by
            intro h; have := congr_arg Fin.val h; dsimp [k0_fin] at this; omega
          change Submodule.map A (E' ⟨k.1 + 1, hk_lt'⟩) ≤ E' k ⊔ LinearMap.range B
          dsimp only [E']
          rw [Function.update_of_ne hne_above, Function.update_of_ne hkk0]
          exact h2 k hge hkN
  obtain ⟨E, B_sub, hE1, hE2⟩ := hstep_ind (N0 + 1) le_rfl
  have hE1' : ∀ k : Fin (N0 + 1), K k.1 ⊓ E k = ⊥ ∧ K k.1 ⊔ E k = K (k.1 + 1) ∧
      B_sub k ≤ E k ⊓ LinearMap.range B ∧
      (LinearMap.range B ⊓ K k.1) ⊔ B_sub k = LinearMap.range B ⊓ K (k.1 + 1) :=
    fun k => hE1 k (by omega)
  -- Show `⨆ j < k, E j = K k` and `DirectSum.IsInternal E`
  have hsup_K : ∀ k : ℕ, k ≤ N0 + 1 →
      (⨆ j : Fin (N0 + 1), if j.1 < k then E j else ⊥) = K k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hK0]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N0 + 1 := Nat.le_of_succ_le hk
      have ihk := ih hk_le
      have hsplit : (⨆ j : Fin (N0 + 1), if j.1 < k + 1 then E j else ⊥) =
          (⨆ j : Fin (N0 + 1), if j.1 < k then E j else ⊥) ⊔ E ⟨k, hk⟩ := by
        refine le_antisymm (iSup_le fun j => ?_) (sup_le (iSup_le fun j => ?_) ?_)
        · by_cases hjk : j.1 < k
          · simp only [show j.1 < k + 1 by omega, ↓reduceIte]
            exact le_sup_of_le_left (le_iSup_of_le j (by simp [hjk]))
          · by_cases hj_eq : j.1 = k
            · have : j = ⟨k, hk⟩ := Fin.ext hj_eq
              subst this
              simp only [Nat.lt_succ_self, ↓reduceIte]
              exact le_sup_right
            · simp [show ¬ j.1 < k + 1 by omega]
        · by_cases hjk : j.1 < k
          · simp only [hjk, ↓reduceIte]
            exact le_iSup_of_le j (by simp [show j.1 < k + 1 by omega])
          · simp [hjk]
        · exact le_iSup_of_le ⟨k, hk⟩ (by simp)
      rw [hsplit, ihk]
      exact (hE1' ⟨k, hk⟩).2.1
  have hsup_B : ∀ k : ℕ, k ≤ N0 + 1 →
      (⨆ j : Fin (N0 + 1), if j.1 < k then B_sub j else ⊥) = LinearMap.range B ⊓ K k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hK0]
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      have hsplit : (⨆ j : Fin (N0 + 1), if j.1 < k + 1 then B_sub j else ⊥) =
          (⨆ j : Fin (N0 + 1), if j.1 < k then B_sub j else ⊥) ⊔ B_sub ⟨k, hk⟩ := by
        refine le_antisymm (iSup_le fun j => ?_) (sup_le (iSup_le fun j => ?_) ?_)
        · by_cases hjk : j.1 < k
          · simp only [show j.1 < k + 1 by omega, ↓reduceIte]
            exact le_sup_of_le_left (le_iSup_of_le j (by simp [hjk]))
          · by_cases hj_eq : j.1 = k
            · have : j = ⟨k, hk⟩ := Fin.ext hj_eq
              subst this
              simp only [Nat.lt_succ_self, ↓reduceIte]
              exact le_sup_right
            · simp [show ¬ j.1 < k + 1 by omega]
        · by_cases hjk : j.1 < k
          · simp only [hjk, ↓reduceIte]
            exact le_iSup_of_le j (by simp [show j.1 < k + 1 by omega])
          · simp [hjk]
        · exact le_iSup_of_le ⟨k, hk⟩ (by simp)
      rw [hsplit, ihk]
      exact (hE1' ⟨k, hk⟩).2.2.2
  have hiSup_E : (⨆ k : Fin (N0 + 1), E k) = ⊤ := by
    have := hsup_K (N0 + 1) le_rfl
    rw [hKN] at this
    simp only [Fin.is_lt, ↓reduceIte] at this
    exact this
  have hiSup_B : (⨆ k : Fin (N0 + 1), B_sub k) = LinearMap.range B := by
    have := hsup_B (N0 + 1) le_rfl
    rw [hKN, inf_top_eq] at this
    simp only [Fin.is_lt, ↓reduceIte] at this
    exact this
  have hinternal_E : DirectSum.IsInternal E := by
    refine ⟨?_, ?_⟩
    · have hinj_lm : Function.Injective (DirectSum.coeLinearMap E) := by
        classical
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro f hf
        by_contra hne
        let s := Finset.univ.filter (fun j : Fin (N0 + 1) => f j ≠ 0)
        have hs_ne : s.Nonempty := by
          by_contra hs_empty
          rw [Finset.not_nonempty_iff_eq_empty] at hs_empty
          apply hne
          ext j
          have hj : j ∉ s := by rw [hs_empty]; simp
          simpa [s] using hj
        let kmax := s.max' hs_ne
        have hkmax_mem : kmax ∈ s := Finset.max'_mem s hs_ne
        have hf_kmax : f kmax ≠ 0 := (Finset.mem_filter.mp hkmax_mem).2
        have hf_sum : DirectSum.coeLinearMap E f = ∑ j : Fin (N0 + 1), (f j : V) := by
          conv_lhs => rw [← DirectSum.sum_univ_of f]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [DirectSum.coeLinearMap_of]
        have hsum_s : ∑ j ∈ s, (f j : V) = 0 := by
          have hsum_univ : ∑ j : Fin (N0 + 1), (f j : V) = 0 := hf_sum.symm.trans hf
          rw [← hsum_univ]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjs => ?_
          have hj0 : f j = 0 := by simpa [s] using hjs
          simp [hj0]
        have hsum_split : (f kmax : V) = - ∑ j ∈ s.erase kmax, (f j : V) := by
          have hadd := Finset.add_sum_erase s (fun j => (f j : V)) hkmax_mem
          rw [hsum_s] at hadd
          exact eq_neg_of_add_eq_zero_left hadd
        have h_in_K : (f kmax : V) ∈ K kmax.1 := by
          rw [hsum_split]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
          have hjm : j ∈ s := Finset.mem_of_mem_erase hj
          have hjne : j ≠ kmax := Finset.ne_of_mem_erase hj
          have hj_le : j ≤ kmax := Finset.le_max' s j hjm
          have hj_lt : j.1 < kmax.1 := lt_of_le_of_ne hj_le (fun h => hjne (Fin.ext h))
          have hEj : E j ≤ K kmax.1 := by
            rw [← hsup_K kmax.1 (Nat.le_of_lt kmax.2)]
            exact le_iSup_of_le j (by simp [hj_lt])
          exact hEj (f j).2
        have h_inf : (f kmax : V) ∈ K kmax.1 ⊓ E kmax := ⟨h_in_K, (f kmax).2⟩
        rw [(hE1' kmax).1, Submodule.mem_bot] at h_inf
        exact hf_kmax (Subtype.ext h_inf)
      exact hinj_lm
    · have hsurj_lm : LinearMap.range (DirectSum.coeLinearMap E) = ⊤ := by
        rw [eq_top_iff, ← hiSup_E]
        refine iSup_le fun k x hx => ?_
        refine ⟨DirectSum.of (fun j => E j) k ⟨x, hx⟩, ?_⟩
        simp [DirectSum.coeLinearMap_of]
      exact LinearMap.range_eq_top.mp hsurj_lm
  refine ⟨N0, E, B_sub, hinternal_E, fun k => (hE1' k).2.2.1, hiSup_B, fun k u hu => ?_⟩
  split_ifs with hk0
  · rw [bot_sup_eq]
    have hK1 : u ∈ K 1 := by
      have : E k ≤ K (k.1 + 1) := (hE1' k).2.1 ▸ le_sup_right
      have huK := this hu
      rwa [hk0] at huK
    have hK1_eq : K 1 = (⊥ ⊔ LinearMap.range B).comap A := by
      change K (0 + 1) = _
      rw [hK_succ 0, hK0]
    rw [hK1_eq, Submodule.mem_comap, bot_sup_eq] at hK1
    exact hK1
  · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
    have hk_lt : k.1 < N0 + 1 := k.2
    let k_prev : Fin (N0 + 1) := ⟨k.1 - 1, by omega⟩
    have hlt : k_prev.1 < N0 := by simp [k_prev]; omega
    have hmap := hE2 k_prev (by omega) hlt
    have heq : (⟨k_prev.1 + 1, by simp [k_prev]; omega⟩ : Fin (N0 + 1)) = k :=
      Fin.ext (by simp [k_prev]; omega)
    rw [heq] at hmap
    exact hmap ⟨u, hu, rfl⟩


/-! ### Part 4: Full proof of `OMA.S_mo_302001.main` -/

noncomputable def gradingScale {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : ℕ} {E : Fin N → Submodule ℝ V} (hE : DirectSum.IsInternal E)
    (c : Fin N → ℝ) : V →ₗ[ℝ] V :=
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hE
  e.toLinearMap ∘ₗ (DirectSum.lmap fun k => c k • LinearMap.id) ∘ₗ e.symm.toLinearMap

lemma gradingScale_of {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : ℕ} {E : Fin N → Submodule ℝ V} (hE : DirectSum.IsInternal E)
    (c : Fin N → ℝ) (k : Fin N) {x : V} (hx : x ∈ E k) :
    gradingScale hE c x = c k • x := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hE
  have hsymm : e.symm x = DirectSum.of (fun j => E j) k ⟨x, hx⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    change x = DirectSum.coeLinearMap E (DirectSum.of (fun j => E j) k ⟨x, hx⟩)
    rw [DirectSum.coeLinearMap_of]
  change e.toLinearMap ((DirectSum.lmap fun j => c j • LinearMap.id) (e.symm x)) = c k • x
  rw [hsymm, DirectSum.lmap_of, LinearMap.smul_apply, LinearMap.id_apply]
  have hsmul : (DirectSum.of (fun j => E j) k) (c k • (⟨x, hx⟩ : E k)) =
      c k • (DirectSum.of (fun j => E j) k) ⟨x, hx⟩ :=
    (DirectSum.lof ℝ (Fin N) (fun j => E j) k).map_smul (c k) ⟨x, hx⟩
  rw [hsmul, map_smul]
  change c k • (DirectSum.coeLinearMap E (DirectSum.of (fun j => E j) k ⟨x, hx⟩)) = c k • x
  rw [DirectSum.coeLinearMap_of]

lemma gradingScale_comp {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : ℕ} {E : Fin N → Submodule ℝ V} (hE : DirectSum.IsInternal E)
    (c₁ c₂ : Fin N → ℝ) :
    gradingScale hE c₁ ∘ₗ gradingScale hE c₂ = gradingScale hE (fun k => c₁ k * c₂ k) := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hE
  apply LinearMap.ext
  intro v
  change e.toLinearMap ((DirectSum.lmap fun k => c₁ k • LinearMap.id)
      (e.symm (e ((DirectSum.lmap fun k => c₂ k • LinearMap.id) (e.symm v))))) =
    e.toLinearMap ((DirectSum.lmap fun k => (c₁ k * c₂ k) • LinearMap.id) (e.symm v))
  rw [e.symm_apply_apply]
  congr 1
  induction (e.symm v) using DirectSum.induction_on with
  | zero => simp
  | of k u => simp [DirectSum.lmap_of, smul_smul, mul_comm]
  | add x y hx hy => simp [map_add, hx, hy]

lemma gradingScale_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : ℕ} {E : Fin N → Submodule ℝ V} (hE : DirectSum.IsInternal E) :
    gradingScale hE (fun _ => 1) = LinearMap.id := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hE
  apply LinearMap.ext
  intro v
  change e.toLinearMap ((DirectSum.lmap fun k : Fin N => (1 : ℝ) • (LinearMap.id : E k →ₗ[ℝ] E k))
    (e.symm v)) = v
  have h1 : ∀ x : DirectSum (Fin N) (fun k => E k),
      DirectSum.lmap (fun k : Fin N => (1 : ℝ) • (LinearMap.id : E k →ₗ[ℝ] E k)) x = x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of k u => simp
    | add x y hx hy => simp
  rw [h1]
  exact e.apply_symm_apply v

lemma gradingScale_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : ℕ} {E : Fin N → Submodule ℝ V} (hE : DirectSum.IsInternal E)
    (c : Fin N → ℝ) (v : V) :
    gradingScale hE c v =
      ∑ k : Fin N, c k •
        (((LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hE).symm v k : E k) : V) := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hE
  have hv_sum : e.symm v = ∑ k : Fin N, DirectSum.of (fun j => E j) k (e.symm v k) :=
    (DirectSum.sum_univ_of (e.symm v)).symm
  change e.toLinearMap ((DirectSum.lmap fun k => c k • LinearMap.id) (e.symm v)) = _
  conv_lhs => rw [hv_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [DirectSum.lmap_of, LinearMap.smul_apply, LinearMap.id_apply]
  have hsmul : (DirectSum.of (fun j => E j) k) (c k • (e.symm v k)) =
      c k • (DirectSum.of (fun j => E j) k) (e.symm v k) :=
    (DirectSum.lof ℝ (Fin N) (fun j => E j) k).map_smul (c k) (e.symm v k)
  rw [hsmul, map_smul]
  change c k • (DirectSum.coeLinearMap E (DirectSum.of (fun j => E j) k (e.symm v k))) = _
  rw [DirectSum.coeLinearMap_of]

theorem main :
    ∀ (n m : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ), N ≠ 0 →
      {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) < 1}.Nonempty →
      closure {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) < 1} =
        {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) ≤ 1} := by
  intro n m M N hN0 hE_ne
  refine subset_antisymm (closure_E_subset_F M N) ?_
  intro X0 hX0
  obtain ⟨X1, hX1⟩ := hE_ne
  set M0 : Matrix (Fin n) (Fin n) ℝ := M - N * X0
  set Y1 : Matrix (Fin m) (Fin n) ℝ := X1 - X0
  have hM0_le : rho M0 ≤ 1 := hX0
  have hM1_lt : rho (M0 - N * Y1) < 1 := by
    have heq : M0 - N * Y1 = M - N * X1 := by
      dsimp only [M0, Y1]
      rw [Matrix.mul_sub]
      abel
    rw [heq]
    exact hX1
  -- Work on `V := Fin n → ℝ`
  let A0 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := M0.mulVecLin
  let B0 : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := N.mulVecLin
  let C : Submodule ℝ (Fin n → ℝ) := ⨆ k : ℕ, LinearMap.range ((A0 ^ k) ∘ₗ B0)
  have hB0_le_C : LinearMap.range B0 ≤ C := by
    refine le_iSup_of_le 0 ?_
    rw [pow_zero]
    change LinearMap.range B0 ≤ LinearMap.range (LinearMap.id ∘ₗ B0)
    rw [LinearMap.id_comp]
  have hA0_C : ∀ x ∈ C, A0 x ∈ C := by
    intro x hx
    have hmap : Submodule.map A0 C ≤ C := by
      dsimp only [C]
      rw [Submodule.map_iSup]
      refine iSup_le fun k => ?_
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      refine Submodule.mem_iSup_of_mem (k + 1) ⟨y, ?_⟩
      change (A0 ^ (k + 1)) (B0 y) = A0 ((A0 ^ k) (B0 y))
      rw [pow_succ', Module.End.mul_apply]
    exact hmap ⟨x, hx, rfl⟩
  -- Pick complement `C'` of `C`
  obtain ⟨C', hCC'⟩ := C.exists_isCompl
  let bC := Module.finBasis ℝ C
  let bC' := Module.finBasis ℝ C'
  let bV := Pi.basisFun ℝ (Fin n)
  have hA0_mat : LinearMap.toMatrix bV bV A0 = M0 := by
    ext i j
    simp [bV, A0, Matrix.mulVec_single]
  -- Controllability on `C`
  let A_C : C →ₗ[ℝ] C := A0.restrict hA0_C
  let B_C : (Fin m → ℝ) →ₗ[ℝ] C := B0.codRestrict C fun y => hB0_le_C ⟨y, rfl⟩
  have hctrl_C : (⨆ k : ℕ, LinearMap.range ((A_C ^ k) ∘ₗ B_C)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨v, hv⟩ _
    have hv' : v ∈ ⨆ k : ℕ, LinearMap.range ((A0 ^ k) ∘ₗ B0) := hv
    have hmap_eq : (⨆ k : ℕ, LinearMap.range ((A_C ^ k) ∘ₗ B_C)).map C.subtype = C := by
      rw [Submodule.map_iSup]
      refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun k => ?_)
      · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ((A_C ^ k) (B_C y)).2
      · rintro _ ⟨y, rfl⟩
        refine Submodule.mem_iSup_of_mem k ⟨(A_C ^ k) (B_C y), ⟨y, rfl⟩, ?_⟩
        have hpow : ∀ r : ℕ, ((A_C ^ r) (B_C y) : Fin n → ℝ) = (A0 ^ r) (B0 y) := by
          intro r
          induction r with
          | zero => rfl
          | succ r ih =>
            rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
            rfl
        exact hpow k
    have : (⟨v, hv⟩ : C) ∈ (⨆ k : ℕ, LinearMap.range ((A_C ^ k) ∘ₗ B_C)) := by
      have hv_map : v ∈ (⨆ k : ℕ, LinearMap.range ((A_C ^ k) ∘ₗ B_C)).map C.subtype := by
        rw [hmap_eq]; exact hv
      rcases hv_map with ⟨⟨w, hw⟩, hmem, rfl⟩
      exact hmem
    exact this
  -- Eigenvalues of `A_C` have norm `≤ 1`
  have heig_AC : ∀ z : ℂ,
      (z • (1 : Matrix (Fin (Module.finrank ℝ C)) (Fin (Module.finrank ℝ C)) ℂ) -
        (LinearMap.toMatrix bC bC A_C).map (algebraMap ℝ ℂ)).det = 0 →
      ‖z‖ ≤ 1 := by
    intro z hz
    refine (rho_le_one_iff M0).mp hM0_le z ?_
    rw [← hA0_mat, det_invariant_subspace_eq hCC' bC bC' bV A0 hA0_C z]
    rw [hz, zero_mul]
  -- Eigenvalues of quotient map `A_quot` have norm `≤ r < 1`
  let A_quot : C' →ₗ[ℝ] C' := (projOfIsCompl C C' hCC').comp (A0.comp C'.subtype)
  have hY1_quot : ∀ v : C',
      projOfIsCompl C C' hCC' ((M0 - N * Y1).mulVecLin (v : Fin n → ℝ)) = A_quot v := by
    intro v
    have hNY1_C : (N * Y1).mulVecLin (v : Fin n → ℝ) ∈ C := by
      have : (N * Y1).mulVecLin (v : Fin n → ℝ) = B0 (Y1.mulVec (v : Fin n → ℝ)) := by
        simp [B0, Matrix.mulVec_mulVec]
      rw [this]
      exact hB0_le_C ⟨_, rfl⟩
    have hsub : (M0 - N * Y1).mulVecLin (v : Fin n → ℝ) =
        A0 (v : Fin n → ℝ) - (N * Y1).mulVecLin (v : Fin n → ℝ) := by
      simp [A0]
    rw [hsub, map_sub, projOfIsCompl_eq_zero_of_mem hCC' hNY1_C, sub_zero]
    rfl
  obtain ⟨r, hr1, hr0, hr_spec⟩ := (rho_lt_one_iff (M0 - N * Y1)).mp hM1_lt
  have heig_quot : ∀ z : ℂ,
      (z • (1 : Matrix (Fin (Module.finrank ℝ C')) (Fin (Module.finrank ℝ C')) ℂ) -
        (LinearMap.toMatrix bC' bC' A_quot).map (algebraMap ℝ ℂ)).det = 0 →
      ‖z‖ ≤ r := by
    intro z hz
    refine hr_spec z ?_
    have hM1_mat : LinearMap.toMatrix bV bV (M0 - N * Y1).mulVecLin = M0 - N * Y1 := by
      ext i j
      rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Matrix.mulVecLin_apply,
        Pi.basisFun_apply, Matrix.mulVec_single, op_smul_eq_smul, one_smul]
      rfl
    have hM1_C : ∀ x ∈ C, (M0 - N * Y1).mulVecLin x ∈ C := by
      intro x hx
      have h1 : (M0 - N * Y1).mulVecLin x = A0 x - B0 (Y1.mulVec x) := by
        simp [A0, B0, Matrix.mulVec_mulVec]
      rw [h1]
      exact C.sub_mem (hA0_C x hx) (hB0_le_C ⟨_, rfl⟩)
    rw [← hM1_mat, det_invariant_subspace_eq hCC' bC bC' bV (M0 - N * Y1).mulVecLin hM1_C z]
    have hquot_eq : ((projOfIsCompl C C' hCC').comp ((M0 - N * Y1).mulVecLin.comp C'.subtype)) = A_quot := by
      apply LinearMap.ext
      intro v
      exact hY1_quot v
    rw [hquot_eq, hz, mul_zero]
  -- Apply grading on `C`
  obtain ⟨Kmax, E, B_sub, hE_int, hB_sub_le, hB_sub_sup, hA_step⟩ :=
    controllable_grading A_C B_C hctrl_C
  -- Construct linear right inverse of `B0 : (Fin m → ℝ) →ₗ[ℝ] LinearMap.range B0`
  let B0_cod : (Fin m → ℝ) →ₗ[ℝ] LinearMap.range B0 :=
    B0.codRestrict (LinearMap.range B0) fun y => ⟨y, rfl⟩
  have hB0_surj : LinearMap.range B0_cod = ⊤ :=
    LinearMap.range_eq_top.mpr fun ⟨_, y, rfl⟩ => ⟨y, rfl⟩
  obtain ⟨R, hBR⟩ := LinearMap.exists_rightInverse_of_surjective B0_cod hB0_surj
  -- Define `D(t) : C →ₗ[ℝ] C` for `t > 0` via `gradingScale`
  let equivE : DirectSum (Fin (Kmax + 1)) (fun k => E k) ≃ₗ[ℝ] C :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hE_int
  let D_fun : ℝ → C →ₗ[ℝ] C := fun t => gradingScale hE_int (fun k => t ^ (-(k.1 : ℤ)))
  let Dinv_fun : ℝ → C →ₗ[ℝ] C := fun t => gradingScale hE_int (fun k => t ^ (k.1 : ℤ))
  have hD_inv : ∀ t : ℝ, t ≠ 0 → D_fun t ∘ₗ Dinv_fun t = LinearMap.id := by
    intro t ht
    dsimp only [D_fun, Dinv_fun]
    rw [gradingScale_comp]
    have hfun : (fun k : Fin (Kmax + 1) => t ^ (-(k.1 : ℤ)) * t ^ (k.1 : ℤ)) = fun _ => 1 := by
      ext k; rw [← zpow_add₀ ht]; simp
    rw [hfun, gradingScale_one]
  have hDinv_D : ∀ t : ℝ, t ≠ 0 → Dinv_fun t ∘ₗ D_fun t = LinearMap.id := by
    intro t ht
    dsimp only [D_fun, Dinv_fun]
    rw [gradingScale_comp]
    have hfun : (fun k : Fin (Kmax + 1) => t ^ (k.1 : ℤ) * t ^ (-(k.1 : ℤ))) = fun _ => 1 := by
      ext k; rw [← zpow_add₀ ht]; simp
    rw [hfun, gradingScale_one]
  -- Check `Dinv_fun t` preserves `LinearMap.range B_C`
  have hDinv_B : ∀ t : ℝ, ∀ b ∈ LinearMap.range B_C, Dinv_fun t b ∈ LinearMap.range B_C := by
    intro t b hb
    rw [← hB_sub_sup] at hb ⊢
    have hle : (⨆ k, B_sub k) ≤ (⨆ k, B_sub k).comap (Dinv_fun t) := by
      refine iSup_le fun k x hx => ?_
      have hxE : x ∈ E k := (hB_sub_le k hx).1
      rw [Submodule.mem_comap, gradingScale_of hE_int _ k hxE]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem k hx)
    exact hle hb
  -- Check `Δ(t) := A_C - Dinv_fun t ∘ₗ (t • A_C) ∘ₗ D_fun t` maps into `LinearMap.range B_C`
  let A_t : ℝ → C →ₗ[ℝ] C := fun t => Dinv_fun t ∘ₗ (t • A_C) ∘ₗ D_fun t
  let Δ_C : ℝ → C →ₗ[ℝ] C := fun t => A_C - A_t t
  have hΔ_range : ∀ t : ℝ, t ≠ 0 → ∀ v : C, Δ_C t v ∈ LinearMap.range B_C := by
    intro t ht v
    have hv_sum : equivE.symm v = ∑ k : Fin (Kmax + 1),
        DirectSum.of (fun j => E j) k (equivE.symm v k) := by
      exact (DirectSum.sum_univ_of (equivE.symm v)).symm
    have hv_eq : v = ∑ k : Fin (Kmax + 1), ((equivE.symm v k : E k) : C) := by
      calc v = equivE.toLinearMap (equivE.symm v) := (equivE.apply_symm_apply v).symm
        _ = ∑ k : Fin (Kmax + 1), ((equivE.symm v k : E k) : C) := by
            conv_lhs => rw [hv_sum, map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            change ((DirectSum.coeLinearMap E
              (DirectSum.of (fun j => E j) k (equivE.symm v k)) : C)) = _
            rw [DirectSum.coeLinearMap_of]
    rw [hv_eq, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    set u := ((equivE.symm v k : E k) : C)
    have huE : u ∈ E k := (equivE.symm v k).2
    have hAu := hA_step k u huE
    have hD_u : D_fun t u = (t ^ (-(k.1 : ℤ))) • u :=
      gradingScale_of hE_int _ k huE
    change A_C u - Dinv_fun t (t • A_C (D_fun t u)) ∈ LinearMap.range B_C
    rw [hD_u, map_smul A_C, smul_smul, map_smul (Dinv_fun t)]
    by_cases hk0 : k.1 = 0
    · simp only [dif_pos hk0, bot_sup_eq] at hAu
      simp only [hk0, CharP.cast_eq_zero, neg_zero, zpow_zero, mul_one]
      exact Submodule.sub_mem _ hAu (Submodule.smul_mem _ _ (hDinv_B t _ hAu))
    · simp only [dif_neg hk0] at hAu
      rcases Submodule.mem_sup.mp hAu with ⟨e, heE, b, hbB, hA_eq⟩
      let k' : Fin (Kmax + 1) := ⟨k.1 - 1, by omega⟩
      have hDinv_e : Dinv_fun t e = (t ^ (k'.1 : ℤ)) • e :=
        gradingScale_of hE_int _ k' heE
      rw [← hA_eq, map_add, hDinv_e, smul_add, smul_smul]
      have hexp : t * t ^ (-(k.1 : ℤ)) * t ^ (k'.1 : ℤ) = 1 := by
        have hk_int : (k'.1 : ℤ) = (k.1 : ℤ) - 1 := by
          simp only [k']; omega
        rw [hk_int, ← zpow_one_add₀ ht, ← zpow_add₀ ht]
        rw [show (1 : ℤ) + -(k.1 : ℤ) + ((k.1 : ℤ) - 1) = 0 by omega, zpow_zero]
      rw [hexp, one_smul]
      have hsub_eq : e + b - (e + (t * t ^ (-(k.1 : ℤ))) • Dinv_fun t b) =
          b - (t * t ^ (-(k.1 : ℤ))) • Dinv_fun t b := by abel
      rw [hsub_eq]
      exact Submodule.sub_mem _ hbB (Submodule.smul_mem _ _ (hDinv_B t _ hbB))
  -- Lift `Δ_C t` to `Y_mat t : Matrix (Fin m) (Fin n) ℝ`
  obtain ⟨RB_comp, hRB_comp⟩ := (LinearMap.range B0).exists_isCompl
  let bM := Pi.basisFun ℝ (Fin m)
  let R_ext : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    R.comp (projOfIsCompl RB_comp (LinearMap.range B0) hRB_comp.symm)
  let Y_lin : ℝ → (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := fun t =>
    R_ext.comp (C.subtype.comp ((Δ_C t).comp (projOfIsCompl C' C hCC'.symm)))
  let Y_mat : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t =>
    LinearMap.toMatrix bV bM (Y_lin t)
  have hD1 : D_fun 1 = LinearMap.id := by
    dsimp only [D_fun]
    have hfun : (fun k : Fin (Kmax + 1) => (1 : ℝ) ^ (-(k.1 : ℤ))) = fun _ => 1 := by
      ext k; simp
    rw [hfun, gradingScale_one]
  have hDinv1 : Dinv_fun 1 = LinearMap.id := by
    dsimp only [Dinv_fun]
    have hfun : (fun k : Fin (Kmax + 1) => (1 : ℝ) ^ (k.1 : ℤ)) = fun _ => 1 := by
      ext k; simp
    rw [hfun, gradingScale_one]
  have hY1_zero : Y_mat 1 = 0 := by
    have hΔ1 : Δ_C 1 = 0 := by
      ext v
      simp [Δ_C, A_t, hD1, hDinv1]
    ext i j
    simp [Y_mat, Y_lin, hΔ1]
  have hcont_Y : ContinuousAt Y_mat 1 := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    have hD_expand : ∀ t : ℝ, ∀ v : C,
        D_fun t v = ∑ k : Fin (Kmax + 1), (t ^ (-(k.1 : ℤ))) • ((equivE.symm v k : E k) : C) :=
      fun t v => gradingScale_sum hE_int (fun k => t ^ (-(k.1 : ℤ))) v
    have hDinv_expand : ∀ t : ℝ, ∀ w : C,
        Dinv_fun t w = ∑ l : Fin (Kmax + 1), (t ^ (l.1 : ℤ)) • ((equivE.symm w l : E l) : C) :=
      fun t w => gradingScale_sum hE_int (fun l => t ^ (l.1 : ℤ)) w
    let v0 : C := projOfIsCompl C' C hCC'.symm (bV j)
    have heq_fun : ∀ t : ℝ, Y_mat t i j =
        R_ext (C.subtype (A_C v0)) i -
          ∑ l : Fin (Kmax + 1), ∑ k : Fin (Kmax + 1),
            (t ^ (l.1 : ℤ) * (t * t ^ (-(k.1 : ℤ)))) *
              R_ext (C.subtype ((equivE.symm (A_C ((equivE.symm v0 k : E k) : C)) l : E l) : C)) i := by
      intro t
      have h1 : Y_mat t i j = R_ext (C.subtype (Δ_C t v0)) i := by
        dsimp only [Y_mat, Y_lin, bM, v0]
        rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
        rfl
      rw [h1]
      change R_ext (C.subtype (A_C v0 - Dinv_fun t (t • A_C (D_fun t v0)))) i = _
      rw [map_sub, map_sub, Pi.sub_apply]
      congr 1
      rw [hD_expand t v0, map_sum, Finset.smul_sum, hDinv_expand t _]
      rw [map_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      have hterm : equivE.symm (∑ k : Fin (Kmax + 1), t • A_C ((t ^ (-(k.1 : ℤ))) •
            ((equivE.symm v0 k : E k) : C))) l =
          ∑ k : Fin (Kmax + 1), (t * t ^ (-(k.1 : ℤ))) •
            equivE.symm (A_C ((equivE.symm v0 k : E k) : C)) l := by
        rw [map_sum]
        rw [DirectSum.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, DirectSum.smul_apply, map_smul, map_smul, DirectSum.smul_apply, smul_smul]
      rw [hterm]
      have hlin_sum : R_ext (C.subtype ((∑ k : Fin (Kmax + 1), (t * t ^ (-(k.1 : ℤ))) •
            equivE.symm (A_C ((equivE.symm v0 k : E k) : C)) l : E l) : C)) i =
          ∑ k : Fin (Kmax + 1), (t * t ^ (-(k.1 : ℤ))) *
            R_ext (C.subtype ((equivE.symm (A_C ((equivE.symm v0 k : E k) : C)) l : E l) : C)) i := by
        have hcoe : ((∑ k : Fin (Kmax + 1), (t * t ^ (-(k.1 : ℤ))) •
              equivE.symm (A_C ((equivE.symm v0 k : E k) : C)) l : E l) : C) =
            ∑ k : Fin (Kmax + 1), (t * t ^ (-(k.1 : ℤ))) •
              ((equivE.symm (A_C ((equivE.symm v0 k : E k) : C)) l : E l) : C) := by
          rw [Submodule.coe_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Submodule.coe_smul]
        rw [hcoe, map_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      rw [hlin_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hcont_rhs : ContinuousAt (fun t : ℝ =>
        R_ext (C.subtype (A_C v0)) i -
          ∑ l : Fin (Kmax + 1), ∑ k : Fin (Kmax + 1),
            (t ^ (l.1 : ℤ) * (t * t ^ (-(k.1 : ℤ)))) *
              R_ext (C.subtype ((equivE.symm (A_C ((equivE.symm v0 k : E k) : C)) l : E l) : C)) i) 1 := by
      refine ContinuousAt.sub continuousAt_const (tendsto_finsetSum _ fun l _ =>
        tendsto_finsetSum _ fun k _ => ContinuousAt.mul ?_ continuousAt_const)
      refine ContinuousAt.mul (continuousAt_zpow₀ _ _ (by norm_num))
        (ContinuousAt.mul continuousAt_id (continuousAt_zpow₀ _ _ (by norm_num)))
    exact hcont_rhs.congr (Filter.Eventually.of_forall fun t => (heq_fun t).symm)
  -- For any `t ∈ Set.Ioo (0 : ℝ) 1`, `rho (M - N * (X0 + Y_mat t)) < 1`
  have hspec_t : ∀ t : ℝ, 0 < t → t < 1 → rho (M - N * (X0 + Y_mat t)) < 1 := by
    intro t ht0 ht1
    have ht_ne : t ≠ 0 := ht0.ne'
    have hMat_eq : M - N * (X0 + Y_mat t) = M0 - N * Y_mat t := by
      dsimp only [M0]
      rw [Matrix.mul_add]
      abel
    rw [hMat_eq, rho_lt_one_iff]
    refine ⟨max t r, max_lt ht1 hr1, le_max_of_le_right hr0, fun z hz => ?_⟩
    have hinv_C : ∀ x ∈ C, (M0 - N * Y_mat t).mulVecLin x ∈ C := by
      intro x hx
      have h1 : (M0 - N * Y_mat t).mulVecLin x = A0 x - B0 ((Y_mat t).mulVec x) := by
        simp [A0, B0, Matrix.mulVec_mulVec]
      rw [h1]
      exact C.sub_mem (hA0_C x hx) (hB0_le_C ⟨_, rfl⟩)
    have hY_mulVec : ∀ x : Fin n → ℝ, (Y_mat t).mulVec x = Y_lin t x := by
      intro x
      have h2 := LinearMap.toMatrix_mulVec_repr bV bM (Y_lin t) x
      have hrepr_v : ⇑(bV.repr x) = x := by ext k; simp [bV]
      have hrepr_m : ⇑(bM.repr (Y_lin t x)) = Y_lin t x := by ext k; simp [bM]
      rw [hrepr_v, hrepr_m] at h2
      exact h2
    have hC_restrict : (M0 - N * Y_mat t).mulVecLin.restrict hinv_C = A_t t := by
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      apply Subtype.ext
      have hproj : projOfIsCompl C' C hCC'.symm x = ⟨x, hx⟩ :=
        projOfIsCompl_eq_self_of_mem hCC'.symm hx
      have hΔ_mem := hΔ_range t ht_ne ⟨x, hx⟩
      rcases hΔ_mem with ⟨y_pre, hy_pre⟩
      have hΔ_rangeB0 : C.subtype (Δ_C t ⟨x, hx⟩) ∈ LinearMap.range B0 := by
        refine ⟨y_pre, ?_⟩
        have hcoe : (B_C y_pre : Fin n → ℝ) = B0 y_pre := rfl
        rw [← hcoe, hy_pre]
        rfl
      have hprojB0 : projOfIsCompl RB_comp (LinearMap.range B0) hRB_comp.symm
            (C.subtype (Δ_C t ⟨x, hx⟩)) = ⟨C.subtype (Δ_C t ⟨x, hx⟩), hΔ_rangeB0⟩ :=
        projOfIsCompl_eq_self_of_mem hRB_comp.symm hΔ_rangeB0
      have hBR_eq : B0 (R (projOfIsCompl RB_comp (LinearMap.range B0) hRB_comp.symm
            (C.subtype (Δ_C t ⟨x, hx⟩)))) =
          C.subtype (Δ_C t ⟨x, hx⟩) := by
        have h1 := LinearMap.congr_fun hBR
          (projOfIsCompl RB_comp (LinearMap.range B0) hRB_comp.symm (C.subtype (Δ_C t ⟨x, hx⟩)))
        have h2 : (B0_cod (R (projOfIsCompl RB_comp (LinearMap.range B0) hRB_comp.symm
              (C.subtype (Δ_C t ⟨x, hx⟩)))) : Fin n → ℝ) =
            ((projOfIsCompl RB_comp (LinearMap.range B0) hRB_comp.symm
              (C.subtype (Δ_C t ⟨x, hx⟩)) : LinearMap.range B0) : Fin n → ℝ) :=
          congr_arg Subtype.val h1
        change B0 (R (projOfIsCompl RB_comp (LinearMap.range B0) hRB_comp.symm
              (C.subtype (Δ_C t ⟨x, hx⟩)))) =
            ((projOfIsCompl RB_comp (LinearMap.range B0) hRB_comp.symm
              (C.subtype (Δ_C t ⟨x, hx⟩)) : LinearMap.range B0) : Fin n → ℝ) at h2
        rw [h2, hprojB0]
      change (M0 - N * Y_mat t) *ᵥ x = C.subtype (A_t t ⟨x, hx⟩)
      rw [Matrix.sub_mulVec]
      change A0 x - (N * Y_mat t).mulVecLin x = C.subtype (A_t t ⟨x, hx⟩)
      have hNY : (N * Y_mat t).mulVecLin x = B0 (Y_lin t x) := by
        simp [B0, hY_mulVec]
      rw [hNY]
      have hY_x : B0 (Y_lin t x) = C.subtype (Δ_C t ⟨x, hx⟩) := by
        simp only [Y_lin, LinearMap.comp_apply, R_ext, hproj]
        exact hBR_eq
      rw [hY_x]
      change C.subtype (A_C ⟨x, hx⟩) - C.subtype (Δ_C t ⟨x, hx⟩) = C.subtype (A_t t ⟨x, hx⟩)
      simp [Δ_C]
    have hquot_eq : (projOfIsCompl C C' hCC').comp ((M0 - N * Y_mat t).mulVecLin.comp C'.subtype) =
        A_quot := by
      apply LinearMap.ext
      intro v
      have hNY_C : (N * Y_mat t).mulVecLin (v : Fin n → ℝ) ∈ C := by
        have : (N * Y_mat t).mulVecLin (v : Fin n → ℝ) = B0 ((Y_mat t).mulVec (v : Fin n → ℝ)) := by
          simp [B0, Matrix.mulVec_mulVec]
        rw [this]
        exact hB0_le_C ⟨_, rfl⟩
      have hsub : (M0 - N * Y_mat t).mulVecLin (v : Fin n → ℝ) =
          A0 (v : Fin n → ℝ) - (N * Y_mat t).mulVecLin (v : Fin n → ℝ) := by
        simp [A0]
      change projOfIsCompl C C' hCC' ((M0 - N * Y_mat t).mulVecLin (v : Fin n → ℝ)) = A_quot v
      rw [hsub, map_sub, projOfIsCompl_eq_zero_of_mem hCC' hNY_C, sub_zero]
      rfl
    have hM_mat : LinearMap.toMatrix bV bV (M0 - N * Y_mat t).mulVecLin = M0 - N * Y_mat t := by
      ext a b
      rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Matrix.mulVecLin_apply,
        Pi.basisFun_apply, Matrix.mulVec_single, op_smul_eq_smul, one_smul]
      rfl
    rw [← hM_mat, det_invariant_subspace_eq hCC' bC bC' bV (M0 - N * Y_mat t).mulVecLin hinv_C z,
      hC_restrict, hquot_eq] at hz
    rcases mul_eq_zero.mp hz with hz_C | hz_quot
    · refine le_trans ?_ (le_max_left t r)
      let P := LinearMap.toMatrix bC bC (D_fun t)
      let Pinv := LinearMap.toMatrix bC bC (Dinv_fun t)
      let MA := LinearMap.toMatrix bC bC A_C
      have hPPinv : P * Pinv = 1 := by
        rw [← LinearMap.toMatrix_comp bC bC bC, hD_inv t ht_ne, LinearMap.toMatrix_id]
      have hPinvP : Pinv * P = 1 := by
        rw [← LinearMap.toMatrix_comp bC bC bC, hDinv_D t ht_ne, LinearMap.toMatrix_id]
      have hAt_mat : LinearMap.toMatrix bC bC (A_t t) = Pinv * (t • MA) * P := by
        dsimp only [A_t]
        rw [LinearMap.toMatrix_comp bC bC bC, LinearMap.toMatrix_comp bC bC bC,
          map_smul, Matrix.mul_assoc]
      rw [hAt_mat] at hz_C
      let P_C := P.map (algebraMap ℝ ℂ)
      let Pinv_C := Pinv.map (algebraMap ℝ ℂ)
      let MA_C := MA.map (algebraMap ℝ ℂ)
      have hPinvP_C : Pinv_C * P_C = 1 := by
        rw [← Matrix.map_mul, hPinvP, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
      have hPPinv_C : P_C * Pinv_C = 1 := by
        rw [← Matrix.map_mul, hPPinv, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
      have hmap_At : (Pinv * (t • MA) * P).map (algebraMap ℝ ℂ) =
          Pinv_C * ((t : ℂ) • MA_C) * P_C := by
        rw [Matrix.map_mul, Matrix.map_mul]
        congr 1
        congr 1
        ext a b
        simp [MA_C, smul_eq_mul]
      rw [hmap_At, det_conj_matrix Pinv_C P_C hPinvP_C hPPinv_C ((t : ℂ) • MA_C) z,
        det_smul_real_iff MA_C ht_ne z] at hz_C
      have hnorm_div : ‖z / (t : ℂ)‖ ≤ 1 := heig_AC (z / (t : ℂ)) hz_C
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_le_one ht0] at hnorm_div
      exact hnorm_div
    · exact le_trans (heig_quot z hz_quot) (le_max_right t r)
  -- Conclude `X0 ∈ closure {X | rho (M - N * X) < 1}` by taking `t → 1⁻` in `Set.Ioo 0 1`
  have h1_mem : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    exact ⟨by norm_num, le_rfl⟩
  have hne : (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp h1_mem
  have htend : Filter.Tendsto (fun t : ℝ => X0 + Y_mat t)
      (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)) (nhds X0) := by
    have hcont_X0 : ContinuousAt (fun t : ℝ => X0 + Y_mat t) 1 :=
      continuousAt_const.add hcont_Y
    have hval1 : X0 + Y_mat 1 = X0 := by rw [hY1_zero, add_zero]
    have htend0 : Filter.Tendsto (fun t : ℝ => X0 + Y_mat t) (nhds 1) (nhds X0) := by
      have ht := hcont_X0.tendsto
      rwa [hval1] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds htend0
  have hevent : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1),
      X0 + Y_mat t ∈ {X : Matrix (Fin m) (Fin n) ℝ | rho (M - N * X) < 1} :=
    eventually_nhdsWithin_of_forall fun t ht => hspec_t t ht.1 ht.2
  exact mem_closure_of_tendsto htend hevent

end

end OMA.P_mo_302001

theorem OMA.solution : type_of% @OMA.S_mo_302001.main := by
  exact OMA.P_mo_302001.main

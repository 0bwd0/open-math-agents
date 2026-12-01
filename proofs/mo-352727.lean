import OMAStatements.S_mo_352727
import Mathlib

open OMA.S_mo_352727

noncomputable section

private lemma eval_smul_of_isHomogeneous {σ : Type*} [Fintype σ] {d : ℕ} {f : MvPolynomial σ ℂ}
    (hf : f.IsHomogeneous d) (c : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (fun i => c * x i) f = c ^ d * MvPolynomial.eval x f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : σ, m i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.mp hm)
  have hprod : (∏ i : σ, (c * x i) ^ m i) = c ^ d * ∏ i : σ, x i ^ m i := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private lemma isHomogeneous_aeval_C_mul_X {σ τ : Type*} {d : ℕ} {f : MvPolynomial σ ℂ}
    (hf : f.IsHomogeneous d) (s : σ → ℂ) (e : σ → τ) :
    (MvPolynomial.aeval (fun i => MvPolynomial.C (s i) * MvPolynomial.X (e i)) f).IsHomogeneous d := by
  rw [f.as_sum, map_sum]
  refine Finset.sum_induction _ (fun p : MvPolynomial τ ℂ => p.IsHomogeneous d)
    (fun _ _ hp hq => hp.add hq) (MvPolynomial.isHomogeneous_zero τ ℂ d) fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = d := by
    have h := hf (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul,
    mul_one]
  suffices h : (m.prod fun i k => (MvPolynomial.C (s i) * MvPolynomial.X (e i)) ^ k).IsHomogeneous d by
    exact h.C_mul _
  have hprod : (m.prod fun i k => (MvPolynomial.C (s i) * MvPolynomial.X (e i)) ^ k) =
      MvPolynomial.C (m.prod fun i k => s i ^ k) *
      (m.prod fun i k => (MvPolynomial.X (e i) : MvPolynomial τ ℂ) ^ k) := by
    unfold Finsupp.prod
    simp_rw [mul_pow, ← map_pow]
    rw [Finset.prod_mul_distrib, map_prod]
  rw [hprod]
  apply MvPolynomial.IsHomogeneous.C_mul
  rw [← hdeg]
  unfold Finsupp.prod
  induction m.support using Finset.cons_induction with
  | empty =>
    simpa using MvPolynomial.isHomogeneous_one τ ℂ
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (MvPolynomial.isHomogeneous_X_pow (e a) (m a)).mul ih

private lemma det_fromBlocks_zero₂₁ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ) :
    (Matrix.fromBlocks A B 0 D).det = A.det * D.det := by
  rw [Matrix.twoBlockTriangular_det (Matrix.fromBlocks A B 0 D) (fun x : m ⊕ n => (x.isLeft : Prop))]
  · congr 1
    · let e : m ≃ {x : m ⊕ n // (x.isLeft : Prop)} :=
        { toFun := fun i => ⟨Sum.inl i, rfl⟩
          invFun := fun x => match x with | ⟨Sum.inl i, _⟩ => i
          left_inv := fun _ => rfl
          right_inv := fun x => match x with | ⟨Sum.inl _, _⟩ => rfl }
      rw [← Matrix.det_submatrix_equiv_self e]
      rfl
    · let e : n ≃ {x : m ⊕ n // ¬(x.isLeft : Prop)} :=
        { toFun := fun j => ⟨Sum.inr j, by simp⟩
          invFun := fun x => match x with | ⟨Sum.inr j, _⟩ => j
          left_inv := fun _ => rfl
          right_inv := fun x => match x with | ⟨Sum.inr _, _⟩ => rfl }
      rw [← Matrix.det_submatrix_equiv_self e]
      rfl
  · rintro (i | i) hi (j | j) hj
    · simp at hi
    · simp at hi
    · rfl
    · simp at hj

private lemma det_fromBlocks_zero₁₂ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    (Matrix.fromBlocks A 0 C D).det = A.det * D.det := by
  rw [Matrix.twoBlockTriangular_det' (Matrix.fromBlocks A 0 C D) (fun x : m ⊕ n => (x.isLeft : Prop))]
  · congr 1
    · let e : m ≃ {x : m ⊕ n // (x.isLeft : Prop)} :=
        { toFun := fun i => ⟨Sum.inl i, rfl⟩
          invFun := fun x => match x with | ⟨Sum.inl i, _⟩ => i
          left_inv := fun _ => rfl
          right_inv := fun x => match x with | ⟨Sum.inl _, _⟩ => rfl }
      rw [← Matrix.det_submatrix_equiv_self e]
      rfl
    · let e : n ≃ {x : m ⊕ n // ¬(x.isLeft : Prop)} :=
        { toFun := fun j => ⟨Sum.inr j, by simp⟩
          invFun := fun x => match x with | ⟨Sum.inr j, _⟩ => j
          left_inv := fun _ => rfl
          right_inv := fun x => match x with | ⟨Sum.inr _, _⟩ => rfl }
      rw [← Matrix.det_submatrix_equiv_self e]
      rfl
  · rintro (i | i) hi (j | j) hj
    · simp at hj
    · rfl
    · simp at hi
    · simp at hi

private lemma basisMatrix_change {n k : ℕ} (u : Gr n k)
    (b₁ b₂ : Module.Basis (Fin k) ℂ u.1) :
    basisMatrix u b₂ = basisMatrix u b₁ * b₁.toMatrix b₂ := by
  ext i j
  simp only [basisMatrix, Matrix.of_apply, Matrix.mul_apply, Module.Basis.toMatrix_apply]
  have hsum : b₂ j = ∑ r : Fin k, (b₁.repr (b₂ j) r) • b₁ r := (b₁.sum_repr (b₂ j)).symm
  have hcoe : (b₂ j : EuclideanSpace ℂ (Fin n)) =
      ∑ r : Fin k, (b₁.repr (b₂ j) r) • (b₁ r : EuclideanSpace ℂ (Fin n)) := by
    simp_rw [← Submodule.coe_smul, ← Submodule.coe_sum, ← hsum]
  rw [hcoe]
  simp [mul_comm]

private lemma plucker_change_basis {n k : ℕ} (u : Gr n k)
    (b₁ b₂ : Module.Basis (Fin k) ℂ u.1) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ I : PluckerIdx n k,
      ((basisMatrix u b₂).submatrix (I.1.orderEmbOfFin I.2) id).det =
      c * ((basisMatrix u b₁).submatrix (I.1.orderEmbOfFin I.2) id).det := by
  refine ⟨(b₁.toMatrix b₂).det, ?_, ?_⟩
  · intro h0
    have h1 := congrArg Matrix.det (b₁.toMatrix_mul_toMatrix_flip b₂)
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro I
    have hsub : (basisMatrix u b₂).submatrix (I.1.orderEmbOfFin I.2) id =
        (basisMatrix u b₁).submatrix (I.1.orderEmbOfFin I.2) id * b₁.toMatrix b₂ := by
      rw [basisMatrix_change u b₁ b₂]
      ext i j
      simp [Matrix.mul_apply]
    rw [hsub, Matrix.det_mul, mul_comm]

private def orthoCompl' (n k l : ℕ) (hkl : k + l = n) (u : Gr n k) : Gr n l :=
  ⟨u.1ᗮ, by
    have h := Submodule.finrank_add_finrank_orthogonal u.1
    rw [u.2, finrank_euclideanSpace, Fintype.card_fin] at h
    omega⟩

private def complIdx {n k l : ℕ} (hkl : k + l = n) (I : PluckerIdx n k) : PluckerIdx n l :=
  ⟨I.1ᶜ, by
    rw [Finset.card_compl, Fintype.card_fin, I.2]
    omega⟩

private def complIdxEquiv {n k l : ℕ} (hkl : k + l = n) :
    PluckerIdx n k ≃ PluckerIdx n l where
  toFun := complIdx hkl
  invFun := complIdx (by omega : l + k = n)
  left_inv I := Subtype.ext (compl_compl I.1)
  right_inv J := Subtype.ext (compl_compl J.1)

private def eSum {n k l : ℕ} (hkl : k + l = n) : Fin k ⊕ Fin l ≃ Fin n :=
  finSumFinEquiv.trans (finCongr hkl)

private def splitEquiv {n k l : ℕ} (hkl : k + l = n) (I : PluckerIdx n k) :
    Fin k ⊕ Fin l ≃ Fin n :=
  Equiv.ofBijective
    (Sum.elim (I.1.orderEmbOfFin I.2) ((complIdx hkl I).1.orderEmbOfFin (complIdx hkl I).2))
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [hkl]⟩
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl ((I.1.orderEmbOfFin I.2).injective h)
      · exfalso
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        have ha : I.1.orderEmbOfFin I.2 a ∈ I.1 := Finset.orderEmbOfFin_mem I.1 I.2 a
        have hb : (complIdx hkl I).1.orderEmbOfFin (complIdx hkl I).2 b ∈ I.1ᶜ :=
          Finset.orderEmbOfFin_mem (complIdx hkl I).1 (complIdx hkl I).2 b
        rw [← h] at hb
        exact (Finset.mem_compl.mp hb) ha
      · exfalso
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        have ha : (complIdx hkl I).1.orderEmbOfFin (complIdx hkl I).2 a ∈ I.1ᶜ :=
          Finset.orderEmbOfFin_mem (complIdx hkl I).1 (complIdx hkl I).2 a
        have hb : I.1.orderEmbOfFin I.2 b ∈ I.1 := Finset.orderEmbOfFin_mem I.1 I.2 b
        rw [h] at ha
        exact (Finset.mem_compl.mp ha) hb
      · exact congrArg Sum.inr (((complIdx hkl I).1.orderEmbOfFin (complIdx hkl I).2).injective h))

private def permIdx {n k l : ℕ} (hkl : k + l = n) (I : PluckerIdx n k) : Equiv.Perm (Fin n) :=
  (eSum hkl).symm.trans (splitEquiv hkl I)

private def signIdx {n k l : ℕ} (hkl : k + l = n) (I : PluckerIdx n k) : ℂ :=
  ((Equiv.Perm.sign (permIdx hkl I) : ℤ) : ℂ)

private lemma star_signIdx {n k l : ℕ} (hkl : k + l = n) (I : PluckerIdx n k) :
    star (signIdx hkl I) = signIdx hkl I := by
  simp [signIdx]

private lemma exists_orthonormalBasis_gr {n k : ℕ} (u : Gr n k) :
    Nonempty (OrthonormalBasis (Fin k) ℂ u.1) := by
  have hcard : Module.finrank ℂ u.1 = Fintype.card (Fin k) := by
    rw [u.2, Fintype.card_fin]
  have hortho : Orthonormal ℂ ((∅ : Set (Fin k)).domRestrict (fun _ : Fin k => (0 : u.1))) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩
    exact False.elim hi
  obtain ⟨b, _⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b⟩

private lemma plucker_orthoCompl' {n k l : ℕ} (hkl : k + l = n) (u : Gr n k) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ I : PluckerIdx n k,
      plucker (orthoCompl' n k l hkl u) (complIdx hkl I) =
      c * signIdx hkl I * star (plucker u I) := by
  obtain ⟨e₁⟩ := exists_orthonormalBasis_gr u
  obtain ⟨e₂⟩ := exists_orthonormalBasis_gr (orthoCompl' n k l hkl u)
  let A : Matrix (Fin n) (Fin k) ℂ := basisMatrix u e₁.toBasis
  let B : Matrix (Fin n) (Fin l) ℂ := basisMatrix (orthoCompl' n k l hkl u) e₂.toBasis
  have hAA : A.conjTranspose * A = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, basisMatrix, Matrix.of_apply,
      Matrix.one_apply]
    have hinner : inner ℂ (e₁ a : EuclideanSpace ℂ (Fin n)) (e₁ b : EuclideanSpace ℂ (Fin n)) =
        if a = b then 1 else 0 := by
      have := (orthonormal_iff_ite.mp e₁.orthonormal) a b
      simpa using this
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [dotProduct, mul_comm] using hinner
  have hBB : B.conjTranspose * B = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, basisMatrix, Matrix.of_apply,
      Matrix.one_apply]
    have hinner : inner ℂ (e₂ a : EuclideanSpace ℂ (Fin n)) (e₂ b : EuclideanSpace ℂ (Fin n)) =
        if a = b then 1 else 0 := by
      have := (orthonormal_iff_ite.mp e₂.orthonormal) a b
      simpa using this
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [dotProduct, mul_comm] using hinner
  have hAB : A.conjTranspose * B = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, B, basisMatrix, Matrix.of_apply,
      Matrix.zero_apply]
    have hinner : inner ℂ (e₁ a : EuclideanSpace ℂ (Fin n)) (e₂ b : EuclideanSpace ℂ (Fin n)) = 0 :=
      (e₂ b).2 (e₁ a : EuclideanSpace ℂ (Fin n)) (e₁ a).2
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [dotProduct, mul_comm] using hinner
  have hBA : B.conjTranspose * A = 0 := by
    simpa using congrArg Matrix.conjTranspose hAB
  let W : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => Sum.elim (fun a => A i a) (fun b => B i b) ((eSum hkl).symm j)
  have hWW : W.conjTranspose * W = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    have hEq : (p = q) ↔ ((eSum hkl).symm p = (eSum hkl).symm q) :=
      ((eSum hkl).symm.injective.eq_iff).symm
    simp only [hEq]
    cases hp : (eSum hkl).symm p with
    | inl a =>
      cases hq : (eSum hkl).symm q with
      | inl b =>
        simpa [W, hp, hq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun hAA a) b
      | inr b =>
        simpa [W, hp, hq, Matrix.mul_apply, Matrix.conjTranspose_apply] using
          congrFun (congrFun hAB a) b
    | inr a =>
      cases hq : (eSum hkl).symm q with
      | inl b =>
        simpa [W, hp, hq, Matrix.mul_apply, Matrix.conjTranspose_apply] using
          congrFun (congrFun hBA a) b
      | inr b =>
        simpa [W, hp, hq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun hBB a) b
  have hWdet : W.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hWW
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hduality : ∀ I : PluckerIdx n k,
      (B.submatrix ((complIdx hkl I).1.orderEmbOfFin (complIdx hkl I).2) id).det =
      W.det * signIdx hkl I * star (A.submatrix (I.1.orderEmbOfFin I.2) id).det := by
    intro I
    let A₁ : Matrix (Fin k) (Fin k) ℂ := A.submatrix (I.1.orderEmbOfFin I.2) id
    let B₁ : Matrix (Fin k) (Fin l) ℂ := B.submatrix (I.1.orderEmbOfFin I.2) id
    let A₂ : Matrix (Fin l) (Fin k) ℂ :=
      A.submatrix ((complIdx hkl I).1.orderEmbOfFin (complIdx hkl I).2) id
    let B₂ : Matrix (Fin l) (Fin l) ℂ :=
      B.submatrix ((complIdx hkl I).1.orderEmbOfFin (complIdx hkl I).2) id
    let M : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ := Matrix.fromBlocks A₁ B₁ A₂ B₂
    have hM_eq : M = W.submatrix (splitEquiv hkl I) (eSum hkl) := by
      ext (r | r) (c | c) <;>
        simp [M, W, A₁, B₁, A₂, B₂, splitEquiv]
    have hMM : M.conjTranspose * M = 1 := by
      rw [hM_eq]
      ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        Matrix.one_apply]
      rw [Equiv.sum_comp (splitEquiv hkl I)
        (fun i => star (W i (eSum hkl x)) * W i (eSum hkl y))]
      have hxy := congrFun (congrFun hWW (eSum hkl x)) (eSum hkl y)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hxy
    have hblock1 : A₁.conjTranspose * A₁ + A₂.conjTranspose * A₂ = 1 := by
      ext i j
      have h := congrFun (congrFun hMM (Sum.inl i)) (Sum.inl j)
      simpa [M, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.one_apply] using h
    have hblock2 : A₁.conjTranspose * B₁ + A₂.conjTranspose * B₂ = 0 := by
      ext i j
      have h := congrFun (congrFun hMM (Sum.inl i)) (Sum.inr j)
      simpa [M, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.one_apply] using h
    have hprod : Matrix.fromBlocks A₁.conjTranspose A₂.conjTranspose 0 1 * M =
        Matrix.fromBlocks 1 0 A₂ B₂ := by
      dsimp only [M]
      rw [Matrix.fromBlocks_multiply]
      simp [hblock1, hblock2]
    have hdet := congrArg Matrix.det hprod
    rw [Matrix.det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one, Matrix.det_one, one_mul, Matrix.det_conjTranspose] at hdet
    have hMdet : M.det = signIdx hkl I * W.det := by
      rw [hM_eq]
      have hsub : W.submatrix (splitEquiv hkl I) (eSum hkl) =
          (W.submatrix (permIdx hkl I) id).submatrix (eSum hkl) (eSum hkl) := by
        ext x y
        simp [permIdx]
      rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute]
      rfl
    rw [hMdet] at hdet
    change B₂.det = W.det * signIdx hkl I * star A₁.det
    rw [← hdet]
    ring
  obtain ⟨c₁, hc₁, hpl₁⟩ := plucker_change_basis u e₁.toBasis
    (Module.finBasisOfFinrankEq ℂ u.1 u.2)
  obtain ⟨c₂, hc₂, hpl₂⟩ := plucker_change_basis (orthoCompl' n k l hkl u) e₂.toBasis
    (Module.finBasisOfFinrankEq ℂ (orthoCompl' n k l hkl u).1 (orthoCompl' n k l hkl u).2)
  refine ⟨c₂ * W.det * (star c₁)⁻¹, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero hc₂ hWdet) (inv_ne_zero (star_ne_zero.mpr hc₁))
  · intro I
    change ((basisMatrix (orthoCompl' n k l hkl u) _).submatrix _ id).det = _
    rw [hpl₂ (complIdx hkl I), hduality I]
    have h1 : plucker u I = c₁ * (A.submatrix (I.1.orderEmbOfFin I.2) id).det := hpl₁ I
    rw [h1, star_mul']
    have hsc₁ : star c₁ ≠ 0 := star_ne_zero.mpr hc₁
    field_simp [hsc₁]

private lemma isZariskiClosed_preimage_orthoCompl' {n k l : ℕ} (hkl : k + l = n)
    {Z : Set (Gr n l)} (hZ : IsZariskiClosed Z) :
    IsZariskiClosed (orthoCompl' n k l hkl ⁻¹' Z) := by
  obtain ⟨S, hS⟩ := hZ
  let e := complIdxEquiv hkl
  let transform :
      (Σ d : ℕ, { f : MvPolynomial (PluckerIdx n l) ℂ // f.IsHomogeneous d }) →
      (Σ d : ℕ, { f : MvPolynomial (PluckerIdx n k) ℂ // f.IsHomogeneous d }) :=
    fun p =>
      ⟨p.1,
        ⟨MvPolynomial.aeval
          (fun J : PluckerIdx n l =>
            MvPolynomial.C (signIdx hkl (e.symm J)) * MvPolynomial.X (e.symm J))
          (MvPolynomial.map (starRingEnd ℂ) p.2.1),
         isHomogeneous_aeval_C_mul_X (p.2.2.map (starRingEnd ℂ)) _ _⟩⟩
  refine ⟨transform '' S, fun u => ?_⟩
  rw [Set.mem_preimage, hS (orthoCompl' n k l hkl u)]
  obtain ⟨c, hc, hpl⟩ := plucker_orthoCompl' hkl u
  have hpl' : ∀ J : PluckerIdx n l,
      plucker (orthoCompl' n k l hkl u) J =
      c * (signIdx hkl (e.symm J) * star (plucker u (e.symm J))) := by
    intro J
    have := hpl (e.symm J)
    have hJ : complIdx hkl (e.symm J) = J := e.apply_symm_apply J
    rw [hJ] at this
    rw [this]
    ring
  have heval_iff : ∀ p ∈ S,
      MvPolynomial.eval (plucker (orthoCompl' n k l hkl u)) p.2.1 = 0 ↔
      MvPolynomial.eval (plucker u) (transform p).2.1 = 0 := by
    intro p _
    have hfun : plucker (orthoCompl' n k l hkl u) =
        fun J => c * (signIdx hkl (e.symm J) * star (plucker u (e.symm J))) :=
      funext hpl'
    have htr : MvPolynomial.eval (plucker u) (transform p).2.1 =
        starRingEnd ℂ (MvPolynomial.eval
          (fun J => signIdx hkl (e.symm J) * star (plucker u (e.symm J))) p.2.1) := by
      rw [MvPolynomial.map_eval]
      dsimp only [transform]
      have hcomp :
          (MvPolynomial.aeval (plucker u)).comp
            (MvPolynomial.aeval (fun J : PluckerIdx n l =>
              MvPolynomial.C (signIdx hkl (e.symm J)) * MvPolynomial.X (e.symm J))) =
          MvPolynomial.aeval
            (starRingEnd ℂ ∘ fun J => signIdx hkl (e.symm J) * star (plucker u (e.symm J))) := by
        apply MvPolynomial.algHom_ext
        intro J
        simp only [AlgHom.coe_comp, Function.comp_apply, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply, ← starRingEnd_apply]
        have hs := star_signIdx hkl (e.symm J)
        rw [← starRingEnd_apply] at hs
        rw [starRingEnd_self_apply, hs]
      have hval := AlgHom.congr_fun hcomp (MvPolynomial.map (starRingEnd ℂ) p.2.1)
      simpa [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using hval
    rw [hfun, eval_smul_of_isHomogeneous p.2.2, htr]
    have hcd : c ^ p.1 ≠ 0 := pow_ne_zero p.1 hc
    rw [mul_eq_zero, or_iff_right hcd]
    exact (map_eq_zero (starRingEnd ℂ)).symm
  constructor
  · rintro hu _ ⟨p, hp, rfl⟩
    exact (heval_iff p hp).mp (hu p hp)
  · intro hu p hp
    exact (heval_iff p hp).mpr (hu (transform p) ⟨p, hp, rfl⟩)

private lemma continuous_orthoCompl' {n k l : ℕ} (hkl : k + l = n) :
    @Continuous (Gr n k) (Gr n l) (zariskiTopology n k) (zariskiTopology n l)
      (orthoCompl' n k l hkl) := by
  let _ := zariskiTopology n k
  let _ := zariskiTopology n l
  rw [continuous_iff_isClosed]
  intro Z hZ
  have hZ' : IsZariskiClosed Z := by
    rw [← isOpen_compl_iff] at hZ
    change IsZariskiClosed Zᶜᶜ at hZ
    simpa only [compl_compl] using hZ
  have hpre : IsZariskiClosed (orthoCompl' n k l hkl ⁻¹' Z) :=
    isZariskiClosed_preimage_orthoCompl' hkl hZ'
  rw [← isOpen_compl_iff]
  change IsZariskiClosed (orthoCompl' n k l hkl ⁻¹' Z)ᶜᶜ
  simpa only [compl_compl] using hpre

private def orthoComplHomeomorph (n k : ℕ) (hk : k ≤ n) :
    @Homeomorph (Gr n k) (Gr n (n - k)) (zariskiTopology n k) (zariskiTopology n (n - k)) := by
  let _ := zariskiTopology n k
  let _ := zariskiTopology n (n - k)
  exact
    { toFun := orthoCompl n k hk
      invFun := orthoCompl' n (n - k) k (Nat.sub_add_cancel hk)
      left_inv := fun u => Subtype.ext (Submodule.orthogonal_orthogonal u.1)
      right_inv := fun v => Subtype.ext (Submodule.orthogonal_orthogonal v.1)
      continuous_toFun := continuous_orthoCompl' (Nat.add_sub_of_le hk)
      continuous_invFun := continuous_orthoCompl' (Nat.sub_add_cancel hk) }

end

theorem OMA.solution : type_of% @OMA.S_mo_352727.main := by
  intro n k hk U hU_open hU_dense
  let _ := zariskiTopology n k
  let _ := zariskiTopology n (n - k)
  let h := orthoComplHomeomorph n k hk
  exact ⟨h.isOpen_image.mpr hU_open,
    h.surjective.denseRange.dense_image h.continuous hU_dense⟩

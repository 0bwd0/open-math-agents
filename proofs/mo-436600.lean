import OMAStatements.S_mo_436600

/- Crux: For every field k, finite type σ of variables, family of finite types b i
   indexed by i : ℕ, and every family of matrices D i with rows b i and columns
   b (i+1) over MvPolynomial σ k, if every entry of every D i has constant
   coefficient zero and the pair D (i+1), D i acting on column vectors is exact
   for every i : ℕ, then for every i : ℕ with Fintype.card σ < i, b i is empty.
   The induction maintains exactness above the number of variables set to zero. -/

open OMA.S_mo_436600 MvPolynomial
open scoped Matrix DirectSum

universe u v w

namespace OMA.BigradedResolution

private abbrev Matrices (R : Type*) (b : ℕ → Type*) :=
  ∀ i : ℕ, Matrix (b i) (b (i + 1)) R

private def mapMatrices {R S : Type*} [CommRing R] [CommRing S]
    {b : ℕ → Type*} (f : R →+* S) (D : Matrices R b) : Matrices S b :=
  fun i => (D i).map f

private theorem mapMatrices_mulVec {R S : Type*} [CommRing R] [CommRing S]
    {b : ℕ → Type*} [∀ i, Fintype (b i)] (f : R →+* S) (D : Matrices R b)
    (i : ℕ) (x : b (i + 1) → R) :
    f ∘ (D i).mulVec x = (mapMatrices f D i).mulVec (f ∘ x) :=
  funext fun j => RingHom.map_mulVec f _ _ j

private theorem exact_map_equiv {R S : Type*} [CommRing R] [CommRing S]
    {b : ℕ → Type*} [∀ i, Fintype (b i)] (e : R ≃+* S) (D : Matrices R b)
    (i : ℕ) (h : Function.Exact (D (i + 1)).mulVec (D i).mulVec) :
    Function.Exact (mapMatrices e.toRingHom D (i + 1)).mulVec
      (mapMatrices e.toRingHom D i).mulVec := by
  let f := e.toRingHom
  have surj (j : ℕ) : Function.Surjective (fun x : b j → R => f ∘ x) :=
    fun x => ⟨e.symm ∘ x, funext fun a => e.apply_symm_apply (x a)⟩
  intro x
  obtain ⟨x, rfl⟩ := surj (i+1) x
  change (mapMatrices f D i).mulVec (f ∘ x) = 0 ↔ _
  rw [← mapMatrices_mulVec]
  constructor
  · intro hx
    have hz : (D i).mulVec x = 0 := by
      funext j
      have h' : e ((D i).mulVec x j) = 0 := congrFun hx j
      exact e.injective (h'.trans (map_zero e).symm)
    obtain ⟨y, hy⟩ := (h x).mp hz
    exact ⟨f ∘ y, (mapMatrices_mulVec f D _ y).symm.trans (congrArg (f ∘ ·) hy)⟩
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := surj (i+2) y
    change (mapMatrices f D (i+1)).mulVec (f ∘ y) = _ at hy
    rw [← mapMatrices_mulVec] at hy
    have hy' : (D (i+1)).mulVec y = x :=
      funext fun j => e.injective (congrFun hy j)
    rw [← hy', h.apply_apply_eq_zero]
    exact funext fun _ => map_zero f

private theorem reduce_variable {R : Type*} [CommRing R] [IsDomain R]
    {b : ℕ → Type*} [∀ i, Fintype (b i)]
    (D : Matrices (Polynomial R) b) (q : ℕ)
    (hc : ∀ i x, (D i).mulVec ((D (i+1)).mulVec x) = 0)
    (he : ∀ i, q ≤ i → Function.Exact (D (i+1)).mulVec (D i).mulVec) :
    let E := mapMatrices Polynomial.constantCoeff D
    (∀ i x, (E i).mulVec ((E (i+1)).mulVec x) = 0) ∧
      ∀ i, q+1 ≤ i → Function.Exact (E (i+1)).mulVec (E i).mulVec := by
  let f : Polynomial R →+* R := Polynomial.constantCoeff
  let E := mapMatrices f D
  change (∀ i x, (E i).mulVec ((E (i+1)).mulVec x) = 0) ∧ _
  have surj (j : ℕ) : Function.Surjective (fun x : b j → Polynomial R => f ∘ x) :=
    fun x => ⟨Polynomial.C ∘ x, funext fun a => by simp [f]⟩
  have hcE (i : ℕ) (x : b (i+2) → R) : (E i).mulVec ((E (i+1)).mulVec x) = 0 := by
    obtain ⟨x, rfl⟩ := surj (i+2) x
    simp only [E, ← mapMatrices_mulVec, hc]
    exact funext fun _ => map_zero f
  refine ⟨hcE, ?_⟩
  intro i hi
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  intro z
  refine ⟨?_, ?_⟩
  · intro hz
    obtain ⟨x, rfl⟩ := surj (i+2) z
    change (E (i+1)).mulVec (f ∘ x) = 0 at hz
    rw [show E = mapMatrices f D from rfl, ← mapMatrices_mulVec] at hz
    have hd (j : b (i+1)) : Polynomial.X ∣ (D (i+1)).mulVec x j :=
      Polynomial.X_dvd_iff.mpr (congrFun hz j)
    choose y hy using hd
    have hxy : (D (i+1)).mulVec x = (Polynomial.X : Polynomial R) • y :=
      funext hy
    have hdy : (D i).mulVec y = 0 := by
      have h := hc i x
      rw [hxy, Matrix.mulVec_smul] at h
      exact funext fun j =>
        (mul_eq_zero.mp (congrFun h j)).resolve_left Polynomial.X_ne_zero
    obtain ⟨w, hw⟩ := (he i (by omega) y).mp hdy
    have hker : (D (i+1)).mulVec (x - (Polynomial.X : Polynomial R) • w) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw, hxy, sub_self]
    obtain ⟨t, ht⟩ := (he (i+1) (by omega) _).mp hker
    refine ⟨f ∘ t, ?_⟩
    change (E (i+2)).mulVec (f ∘ t) = _
    rw [show E = mapMatrices f D from rfl, ← mapMatrices_mulVec, ht]
    funext j
    simp [f, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨z, rfl⟩
    exact hcE _ z

private theorem reduce_all_fin {k : Type u} [Field k]
    {b : ℕ → Type w} [∀ i, Fintype (b i)] (s q : ℕ)
    (D : Matrices (MvPolynomial (Fin s) k) b)
    (hc : ∀ i x, (D i).mulVec ((D (i+1)).mulVec x) = 0)
    (he : ∀ i, q ≤ i → Function.Exact (D (i+1)).mulVec (D i).mulVec)
    (hm : ∀ i a c, MvPolynomial.constantCoeff (D i a c) = 0)
    (i : ℕ) (hi : s + q < i) : IsEmpty (b i) := by
  induction s generalizing q with
  | zero =>
    have hD (j : ℕ) : D j = 0 := by
      apply Matrix.ext
      intro a c
      apply (MvPolynomial.isEmptyRingEquiv k (Fin 0)).injective
      change _ = (MvPolynomial.isEmptyRingEquiv k (Fin 0)) 0
      rw [map_zero, MvPolynomial.isEmptyRingEquiv_eq_coeff_zero]
      exact hm j a c
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hz (x : b (j+1) → MvPolynomial (Fin 0) k) : x = 0 := by
      obtain ⟨y, hy⟩ := he j (by omega) x |>.mp (by rw [hD, Matrix.zero_mulVec])
      simpa only [hD, Matrix.zero_mulVec] using hy.symm
    refine ⟨fun a => ?_⟩
    exact one_ne_zero (congrFun (hz (fun _ => 1)) a)
  | succ s ih =>
    let e := (MvPolynomial.finSuccEquiv k s).toRingEquiv
    let P := mapMatrices e.toRingHom D
    have hp (j : ℕ) (x : b (j+2) → Polynomial (MvPolynomial (Fin s) k)) :
        (P j).mulVec ((P (j+1)).mulVec x) = 0 := by
      have hx : x = e.toRingHom ∘ (e.symm ∘ x) :=
        funext fun a => (e.apply_symm_apply (x a)).symm
      rw [hx]
      simp only [P, ← mapMatrices_mulVec, hc]
      exact funext fun _ => map_zero e.toRingHom
    have hpe (j : ℕ) (hj : q ≤ j) := exact_map_equiv e D j (he j hj)
    obtain ⟨hEc, hEe⟩ := reduce_variable P q hp hpe
    refine ih (q+1) _ hEc hEe ?_ (by omega)
    intro j a c
    change MvPolynomial.coeff 0 ((e (D j a c)).coeff 0) = 0
    rw [show e (D j a c) = MvPolynomial.finSuccEquiv k s (D j a c) from rfl,
      MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_zero_zero]
    exact hm j a c

private theorem minimal_chain_bound {k : Type u} [Field k] {σ : Type*} [Fintype σ]
    {b : ℕ → Type w} [∀ i, Fintype (b i)]
    (D : Matrices (MvPolynomial σ k) b)
    (he : ∀ i, Function.Exact (D (i+1)).mulVec (D i).mulVec)
    (hm : ∀ i a c, MvPolynomial.constantCoeff (D i a c) = 0)
    (i : ℕ) (hi : Fintype.card σ < i) : IsEmpty (b i) := by
  classical
  let e := Fintype.equivFin σ
  let r := (MvPolynomial.renameEquiv k e).toRingEquiv
  let E := mapMatrices r.toRingHom D
  have hE (j : ℕ) := exact_map_equiv r D j (he j)
  refine reduce_all_fin (Fintype.card σ) 0 E
    (fun j => (hE j).apply_apply_eq_zero) (fun j _ => hE j) ?_ i (by simpa using hi)
  intro j a c
  change MvPolynomial.coeff 0 (MvPolynomial.rename e (D j a c)) = 0
  simpa only [Finsupp.mapDomain_zero] using
    (MvPolynomial.coeff_rename_mapDomain e e.injective (D j a c) 0).trans (hm j a c)

section Grading

variable {k : Type u} [Field k] {n m : ℕ}

private abbrev Degree := ℤ × ℤ
private abbrev Exponent (n m : ℕ) := Variables n m →₀ ℕ

private theorem bidegree_add (e f : Exponent n m) :
    monomialBidegree (e + f) = monomialBidegree e + monomialBidegree f := by
  apply Prod.ext <;> simp [monomialBidegree, Finsupp.add_apply, Finset.sum_add_distrib]

private theorem bidegree_zero : monomialBidegree (0 : Exponent n m) = 0 := by
  simp [monomialBidegree]

private theorem eq_zero_of_bidegree_zero {e : Exponent n m}
    (h : monomialBidegree e = 0) : e = 0 := by
  have h₁ : (∑ i : Fin (n+1), (e (Sum.inl i) : ℤ)) = 0 := congrArg Prod.fst h
  have h₂ : (∑ i : Fin (m+1), (e (Sum.inr i) : ℤ)) = 0 := congrArg Prod.snd h
  apply Finsupp.ext
  intro j
  cases j with
  | inl j =>
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Int.natCast_nonneg _)).mp h₁
      j (Finset.mem_univ j)
    simpa using hj
  | inr j =>
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Int.natCast_nonneg _)).mp h₂
      j (Finset.mem_univ j)
    simpa using hj

private theorem internal_of_proj {A : Type*} [AddCommMonoid A]
    (P : Degree → AddSubmonoid A) (p : Degree → A →+ A)
    (hp : ∀ d x, p d x ∈ P d)
    (hfix : ∀ d e (x : A), x ∈ P e → p d x = if d = e then x else 0)
    (hs : ∀ x, ∃ s : Finset Degree, (∑ d ∈ s, p d x) = x) :
    DirectSum.IsInternal P := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply DirectSum.ext
    intro d
    let f := (p d).comp (DirectSum.coeAddMonoidHom P)
    let g : (⨁ i, P i) →+ A :=
      (P d).subtype.comp (DFinsupp.evalAddMonoidHom (β := fun i => ↥(P i)) d)
    have hfg : f = g := by
      apply DirectSum.addHom_ext
      intro e z
      change p d (DirectSum.coeAddMonoidHom P (DirectSum.of (fun i => ↥(P i)) e z)) =
        ((DirectSum.of (fun i => ↥(P i)) e z d : P d) : A)
      rw [DirectSum.coeAddMonoidHom_of, hfix d e _ z.property]
      by_cases h : d = e
      · subst e
        simp
      · rw [if_neg h, DirectSum.of_eq_of_ne _ _ _ h]
        rfl
    apply Subtype.ext
    change g x = g y
    rw [← hfg]
    exact congrArg (p d) hxy
  · intro x
    obtain ⟨s, hs⟩ := hs x
    refine ⟨∑ d ∈ s, DirectSum.of (fun i => P i) d ⟨p d x, hp d x⟩, ?_⟩
    simpa only [map_sum, DirectSum.coeAddMonoidHom_of] using hs

private abbrev Free (k : Type u) [Field k] (n m r : ℕ) :=
  Fin r → BigradedRing k n m

private def shiftPiece {r : ℕ} (a : Fin r → Degree) (d : Degree) :
    AddSubmonoid (Free k n m r) where
  carrier := {x | ∀ j e, monomialBidegree e + a j ≠ d → coeff e (x j) = 0}
  zero_mem' := fun _ _ _ => coeff_zero _
  add_mem' := fun hx hy j e h => by
    change coeff e (_ + _) = 0
    rw [coeff_add, hx j e h, hy j e h, add_zero]

private def shiftProj {r : ℕ} (a : Fin r → Degree) (d : Degree) :
    Free k n m r →+ Free k n m r where
  toFun x j := AddMonoidAlgebra.ofCoeff
    ((AddMonoidAlgebra.coeff (x j)).filter (fun e => monomialBidegree e + a j = d))
  map_zero' := by
    funext j
    apply MvPolynomial.ext
    intro e
    simp [MvPolynomial.coeff, Finsupp.filter_apply]
  map_add' x y := by
    funext j
    apply MvPolynomial.ext
    intro e
    by_cases h : monomialBidegree e + a j = d <;>
      simp [MvPolynomial.coeff, h]

private theorem coeff_shiftProj {r : ℕ} (a : Fin r → Degree) (d : Degree)
    (x : Free k n m r) (j : Fin r) (e : Exponent n m) :
    coeff e (shiftProj a d x j) =
      if monomialBidegree e + a j = d then coeff e (x j) else 0 := rfl

private theorem shiftPiece_internal {r : ℕ} (a : Fin r → Degree) :
    DirectSum.IsInternal (shiftPiece (k := k) (n := n) (m := m) a) := by
  classical
  refine internal_of_proj (shiftPiece a) (shiftProj a) ?_ ?_ ?_
  · intro d x j e hne
    simp [coeff_shiftProj, hne]
  · intro d d' x hx
    funext j
    apply MvPolynomial.ext
    intro e
    rw [coeff_shiftProj]
    by_cases h : d = d'
    · subst d'
      rw [if_pos rfl]
      split_ifs with he
      · rfl
      · exact (hx j e he).symm
    · rw [if_neg h]
      split_ifs with he
      · exact hx j e (he.trans_ne h)
      · exact (coeff_zero e).symm
  · intro x
    let s := Finset.univ.biUnion fun j : Fin r =>
      (x j).support.image (fun e => monomialBidegree e + a j)
    refine ⟨s, ?_⟩
    funext j
    apply MvPolynomial.ext
    intro e
    simp only [Finset.sum_apply, coeff_sum, coeff_shiftProj]
    by_cases he : e ∈ (x j).support
    · have hmem : monomialBidegree e + a j ∈ s :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ he⟩
      simp [Finset.sum_ite_eq, hmem]
    · simp [MvPolynomial.notMem_support_iff.mp he]

private noncomputable def shiftedFree {r : ℕ} (a : Fin r → Degree) :
    Bigrading (k := k) (n := n) (m := m) (Free k n m r) where
  piece := shiftPiece a
  internal := shiftPiece_internal a
  monomial_smul e c d x hx := by
    classical
    intro j f h
    change coeff f (monomial e c * x j) = 0
    rw [coeff_monomial_mul']
    split_ifs with hef
    · have h' : monomialBidegree (f - e) + a j ≠ d := by
        intro hh
        apply h
        rw [← hh, ← add_assoc, ← bidegree_add, add_comm e, tsub_add_cancel_of_le hef]
      rw [hx j (f-e) h', mul_zero]
    · rfl

private theorem shift_single_mem {r : ℕ} (a : Fin r → Degree) (j : Fin r)
    (e : Exponent n m) (c : k) :
    Pi.single j (monomial e c) ∈
      (shiftedFree a).piece (monomialBidegree e + a j) := by
  classical
  intro i f hf
  by_cases hi : i = j
  · subst i
    have hfe : e ≠ f := fun h => hf (h ▸ rfl)
    simp [coeff_monomial, hfe]
  · simp [Pi.single_eq_of_ne hi]

private theorem shift_basis_mem {r : ℕ} (a : Fin r → Degree) (j : Fin r) :
    Pi.basisFun (BigradedRing k n m) (Fin r) j ∈ (shiftedFree a).piece (a j) := by
  simpa only [Pi.basisFun_apply, ← MvPolynomial.one_def, bidegree_zero, zero_add] using
    shift_single_mem a j (0 : Exponent n m) (1 : k)

variable {M : Type v} [AddCommGroup M] [Module (BigradedRing k n m) M]

private noncomputable def project (G : Bigrading (k := k) (n := n) (m := m) M)
    (d : Degree) : M →+ M :=
  letI := G.internal.chooseDecomposition
  (G.piece d).subtype.comp
    ((DFinsupp.evalAddMonoidHom (β := fun i => ↥(G.piece i)) d).comp
      (DirectSum.decomposeAddEquiv G.piece).toAddMonoidHom)

private theorem project_mem (G : Bigrading (k := k) (n := n) (m := m) M)
    (d : Degree) (x : M) : project G d x ∈ G.piece d := by
  letI := G.internal.chooseDecomposition
  exact (DirectSum.decompose G.piece x d).property

private theorem project_of_mem (G : Bigrading (k := k) (n := n) (m := m) M)
    (d e : Degree) (x : M) (hx : x ∈ G.piece e) :
    project G d x = if d = e then x else 0 := by
  letI := G.internal.chooseDecomposition
  change (DirectSum.decompose G.piece x d : M) = _
  by_cases h : d = e
  · subst e
    rw [if_pos rfl, DirectSum.decompose_of_mem_same _ hx]
  · rw [if_neg h, DirectSum.decompose_of_mem_ne _ hx (Ne.symm h)]

private theorem project_sum (G : Bigrading (k := k) (n := n) (m := m) M)
    (x : M) : ∃ s : Finset Degree, (∑ d ∈ s, project G d x) = x := by
  classical
  letI := G.internal.chooseDecomposition
  exact ⟨_, DirectSum.sum_support_decompose G.piece x⟩

private theorem project_commutes {N : Type*} [AddCommGroup N]
    [Module (BigradedRing k n m) N]
    (G : Bigrading (k := k) (n := n) (m := m) M)
    (H : Bigrading (k := k) (n := n) (m := m) N)
    (f : M →ₗ[BigradedRing k n m] N) (hf : PreservesBidegree G H f)
    (d : Degree) (x : M) : f (project G d x) = project H d (f x) := by
  letI := G.internal.chooseDecomposition
  refine DirectSum.Decomposition.inductionOn (ℳ := G.piece) ?_ ?_ ?_ x
  · simp
  · intro e y
    rw [project_of_mem G d e _ y.property, project_of_mem H d e _ (hf e _ y.property)]
    split_ifs <;> simp
  · intro x y hx hy
    simp only [map_add, hx, hy]

private noncomputable def kernelGrading {N : Type*} [AddCommGroup N]
    [Module (BigradedRing k n m) N]
    (G : Bigrading (k := k) (n := n) (m := m) M)
    (H : Bigrading (k := k) (n := n) (m := m) N)
    (f : M →ₗ[BigradedRing k n m] N) (hf : PreservesBidegree G H f) :
    Bigrading (k := k) (n := n) (m := m) (LinearMap.ker f) where
  piece d := (G.piece d).comap (LinearMap.ker f).subtype.toAddMonoidHom
  internal := by
    let p (d : Degree) : LinearMap.ker f →+ LinearMap.ker f :=
      { toFun := fun x => ⟨project G d x, by
          change f (project G d x) = 0
          rw [project_commutes G H f hf, LinearMap.mem_ker.mp x.property, map_zero]⟩
        map_zero' := Subtype.ext (map_zero (project G d))
        map_add' := fun x y => Subtype.ext (map_add (project G d) (x : M) (y : M)) }
    refine internal_of_proj _ p (fun d x => project_mem G d x) ?_ ?_
    · intro d e x hx
      apply Subtype.ext
      change project G d x = _
      have hx' : (x : M) ∈ G.piece e := hx
      rw [project_of_mem G d e _ hx']
      split_ifs <;> rfl
    · intro x
      obtain ⟨s, hs⟩ := project_sum G (x : M)
      refine ⟨s, Subtype.ext ?_⟩
      change (LinearMap.ker f).subtype (∑ d ∈ s, p d x) = x
      rw [map_sum]
      exact hs
  monomial_smul e c d x hx := G.monomial_smul e c d x hx

private theorem project_smul (G : Bigrading (k := k) (n := n) (m := m) M)
    (d a : Degree) (x : M) (hx : x ∈ G.piece a) (p : BigradedRing k n m) :
    project G d (p • x) =
      ∑ e ∈ p.support, if d = monomialBidegree e + a then monomial e (coeff e p) • x else 0 := by
  calc
    project G d (p • x) = project G d ((∑ e ∈ p.support, monomial e (coeff e p)) • x) :=
      congrArg (fun q : BigradedRing k n m => project G d (q • x)) (MvPolynomial.as_sum p)
    _ = _ := by
      rw [Finset.sum_smul, map_sum]
      apply Finset.sum_congr rfl
      intro e _
      exact project_of_mem G d _ _ (G.monomial_smul _ _ _ _ hx)

private theorem project_smul_same (G : Bigrading (k := k) (n := n) (m := m) M)
    (d : Degree) (x : M) (hx : x ∈ G.piece d) (p : BigradedRing k n m) :
    project G d (p • x) = (C (MvPolynomial.constantCoeff p) : BigradedRing k n m) • x := by
  classical
  have h (e : Exponent n m) : d = monomialBidegree e + d ↔ e = 0 := by
    constructor
    · intro he
      apply eq_zero_of_bidegree_zero
      exact add_right_cancel (he.symm.trans (zero_add d).symm)
    · rintro rfl
      simp [bidegree_zero]
  rw [project_smul G d d x hx p]
  simp only [h, Finset.sum_ite_eq', monomial_zero', MvPolynomial.constantCoeff_eq]
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, zero_smul]

private theorem project_smul_mem (G : Bigrading (k := k) (n := n) (m := m) M)
    (d a : Degree) (x : M) (hx : x ∈ G.piece a) (p : BigradedRing k n m)
    (N : Submodule (BigradedRing k n m) M) (hN : x ∈ N) :
    project G d (p • x) ∈ N := by
  rw [project_smul G d a x hx p]
  apply sum_mem
  intro e _
  split_ifs
  · exact N.smul_mem _ hN
  · exact N.zero_mem

private theorem finite_homogeneous_generators
    [Module.Finite (BigradedRing k n m) M]
    (G : Bigrading (k := k) (n := n) (m := m) M) :
    ∃ s : Finset M, Submodule.span (BigradedRing k n m) (s : Set M) = ⊤ ∧
      ∀ x ∈ s, ∃ a, x ∈ G.piece a := by
  classical
  letI := G.internal.chooseDecomposition
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := BigradedRing k n m) (M := M)
  let t := s.biUnion fun x =>
    (DirectSum.decompose G.piece x).support.image (fun d => project G d x)
  refine ⟨t, ?_, ?_⟩
  · apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    intro x hx
    change x ∈ s at hx
    rw [← DirectSum.sum_support_decompose G.piece x]
    apply sum_mem
    intro d hd
    apply Submodule.subset_span
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hd⟩
  · intro x hx
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨d, project_mem G d y⟩

private theorem generator_map_preserves {r : ℕ} (a : Fin r → Degree)
    (G : Bigrading (k := k) (n := n) (m := m) M)
    (v : Fin r → M) (hv : ∀ i, v i ∈ G.piece (a i)) :
    PreservesBidegree (shiftedFree a) G (Module.piEquiv (Fin r) (BigradedRing k n m) M v) := by
  intro d x hx
  rw [Module.piEquiv_apply_apply]
  apply sum_mem
  intro j _
  have heq : (x j) • v j = (∑ e ∈ (x j).support, monomial e (coeff e (x j))) • v j :=
    congrArg (fun p : BigradedRing k n m => p • v j) (MvPolynomial.as_sum (x j))
  rw [heq, Finset.sum_smul]
  apply sum_mem
  intro e _
  by_cases h : monomialBidegree e + a j = d
  · exact h ▸ G.monomial_smul e _ _ _ (hv j)
  · have hz := (show ∀ j e, monomialBidegree e + a j ≠ d → coeff e (x j) = 0 from hx) j e h
    rw [hz, monomial_zero, zero_smul]
    exact zero_mem _

private structure Cover (G : Bigrading (k := k) (n := n) (m := m) M) where
  rank : ℕ
  degree : Fin rank → Degree
  map : Free k n m rank →ₗ[BigradedRing k n m] M
  homogeneous : PreservesBidegree (shiftedFree degree) G map
  surjective : Function.Surjective map
  minimal : ∀ x, map x = 0 → ∀ j, MvPolynomial.constantCoeff (x j) = 0

private theorem exists_cover [Module.Finite (BigradedRing k n m) M]
    (G : Bigrading (k := k) (n := n) (m := m) M) : Nonempty (Cover G) := by
  classical
  let R := BigradedRing k n m
  let good (s : Finset M) := Submodule.span R (s : Set M) = ⊤ ∧
    ∀ x ∈ s, ∃ a, x ∈ G.piece a
  have hex : ∃ r : ℕ, ∃ s : Finset M, s.card = r ∧ good s := by
    obtain ⟨s, hs⟩ := finite_homogeneous_generators G
    exact ⟨s.card, s, rfl, hs⟩
  obtain ⟨s, hcard, hs, hh⟩ := Nat.find_spec hex
  let e : Fin s.card ≃ {x // x ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let v (i : Fin s.card) : M := e i
  have hv : Set.range v = (s : Set M) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have heinj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  choose a ha using fun i => hh (v i) (e i).property
  let f := Module.piEquiv (Fin s.card) R M v
  refine ⟨⟨s.card, a, f, generator_map_preserves a G v ha,
    (Module.surjective_piEquiv_apply_iff (Fin s.card) R M v).2 (hv.symm ▸ hs), ?_⟩⟩
  intro x hx j
  by_contra hj
  let P := Submodule.span R ((s.erase (v j) : Finset M) : Set M)
  have hothers (i : Fin s.card) (hi : i ≠ j) : v i ∈ P :=
    Submodule.subset_span (Finset.mem_erase.mpr ⟨fun heq => hi (heinj heq), (e i).property⟩)
  have hz : (∑ i, x i • v i) = 0 := by
    simpa only [f, Module.piEquiv_apply_apply] using hx
  have hrel := congrArg (project G (a j)) hz
  rw [map_sum, map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    project_smul_same G _ _ (ha j)] at hrel
  have hsum : (∑ i ∈ Finset.univ.erase j, project G (a j) (x i • v i)) ∈ P :=
    sum_mem fun i hi => project_smul_mem G _ _ _ (ha i) _ P
      (hothers i (Finset.mem_erase.mp hi).1)
  have hcv : (C (MvPolynomial.constantCoeff (x j)) : R) • v j ∈ P := by
    rw [eq_neg_of_add_eq_zero_left hrel]
    exact P.neg_mem hsum
  have hvj : v j ∈ P := by
    have h := P.smul_mem (C (MvPolynomial.constantCoeff (x j))⁻¹) hcv
    rwa [smul_smul, ← map_mul, inv_mul_cancel₀ hj, map_one, one_smul] at h
  have htop : P = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    intro y hy
    by_cases heq : y = v j
    · exact heq ▸ hvj
    · exact Submodule.subset_span (Finset.mem_erase.mpr ⟨heq, hy⟩)
  have hsmall : Nat.find hex ≤ (s.erase (v j)).card :=
    Nat.find_min' hex ⟨s.erase (v j), rfl, htop, fun y hy => hh y (Finset.mem_erase.mp hy).2⟩
  exact (Nat.not_lt_of_ge hsmall) (hcard ▸ Finset.card_erase_lt_of_mem (e j).property)

private noncomputable def chooseCover [Module.Finite (BigradedRing k n m) M]
    (G : Bigrading (k := k) (n := n) (m := m) M) : Cover G :=
  Classical.choice (exists_cover G)

private structure Stage (k : Type u) [Field k] (n m : ℕ) where
  rank : ℕ
  degree : Fin rank → Degree
  syzygy : Submodule (BigradedRing k n m) (Free k n m rank)
  grading : Bigrading (k := k) (n := n) (m := m) syzygy
  inclusion : PreservesBidegree grading (shiftedFree degree) syzygy.subtype
  minimal : ∀ (x : syzygy) j, MvPolynomial.constantCoeff (x.val j) = 0

private noncomputable def Cover.stage {G : Bigrading (k := k) (n := n) (m := m) M}
    (C : Cover G) : Stage k n m where
  rank := C.rank
  degree := C.degree
  syzygy := LinearMap.ker C.map
  grading := kernelGrading (shiftedFree C.degree) G C.map C.homogeneous
  inclusion := fun _ _ hx => hx
  minimal := fun x => C.minimal x (LinearMap.mem_ker.mp x.property)

private noncomputable def Stage.cover (S : Stage k n m) : Cover S.grading :=
  chooseCover S.grading

private noncomputable def Stage.next (S : Stage k n m) : Stage k n m :=
  S.cover.stage

private noncomputable def Stage.differential (S : Stage k n m) :
    Free k n m S.next.rank →ₗ[BigradedRing k n m] Free k n m S.rank :=
  S.syzygy.subtype.comp S.cover.map

private theorem Stage.differential_homogeneous (S : Stage k n m) :
    PreservesBidegree (shiftedFree S.next.degree) (shiftedFree S.degree) S.differential :=
  fun d x hx => S.inclusion d _ (S.cover.homogeneous d x hx)

private theorem Stage.differential_range (S : Stage k n m) :
    LinearMap.range S.differential = S.syzygy := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    exact (S.cover.map y).property
  · intro hx
    obtain ⟨y, hy⟩ := S.cover.surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

private theorem Stage.differential_ker (S : Stage k n m) :
    LinearMap.ker S.differential = S.next.syzygy :=
  LinearMap.ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype _)

private noncomputable def resolutionStages {G : Bigrading (k := k) (n := n) (m := m) M}
    (C : Cover G) : ℕ → Stage k n m
  | 0 => C.stage
  | i+1 => (resolutionStages C i).next

end Grading

end OMA.BigradedResolution

open OMA.BigradedResolution in
theorem OMA.solution : type_of% @OMA.S_mo_436600.main := by
  classical
  intro k _ n m M _ _ _ G
  let R := BigradedRing k n m
  let C := chooseCover G
  let S := resolutionStages C
  let F (i : ℕ) : ModuleCat R := ModuleCat.of R (Free k n m (S i).rank)
  let grading (i : ℕ) : Bigrading (k := k) (n := n) (m := m) (F i) :=
    shiftedFree (S i).degree
  let d (i : ℕ) : F (i+1) →ₗ[R] F i := (S i).differential
  have he (i : ℕ) : Function.Exact (d (i+1)) (d i) := by
    apply LinearMap.exact_iff.mpr
    exact ((S i).differential_ker).trans ((S (i+1)).differential_range).symm
  have hε : Function.Exact (d 0) C.map := by
    apply LinearMap.exact_iff.mpr
    exact ((S 0).differential_range).symm
  let D : Matrices R (fun i => Fin (S i).rank) := fun i => LinearMap.toMatrix' (d i)
  have hD (i : ℕ) : (D i).mulVec = (d i : F (i+1) → F i) :=
    funext fun x => LinearMap.toMatrix'_mulVec (d i) x
  have hmin (i : ℕ) (a : Fin (S i).rank) (b : Fin (S (i+1)).rank) :
      MvPolynomial.constantCoeff (D i a b) = 0 := by
    change MvPolynomial.constantCoeff (LinearMap.toMatrix' (d i) a b) = 0
    rw [LinearMap.toMatrix'_apply]
    exact (S i).minimal ((S i).cover.map (Pi.single b 1)) a
  refine ⟨F, grading, d, C.map, ?_, ?_, ?_, C.homogeneous, he, hε, C.surjective⟩
  · intro i
    exact ⟨(S i).rank, Pi.basisFun R _, fun j => ⟨_, shift_basis_mem (S i).degree j⟩⟩
  · intro i hi
    have hcard : Fintype.card (Variables n m) < i := by
      simp only [Variables, Fintype.card_sum, Fintype.card_fin]
      omega
    have hE (j : ℕ) : Function.Exact (D (j+1)).mulVec (D j).mulVec := by
      rw [hD, hD]
      exact he j
    letI := minimal_chain_bound D hE hmin i hcard
    exact ⟨fun f g => funext fun j => isEmptyElim j⟩
  · intro i
    exact (S i).differential_homogeneous

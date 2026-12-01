import OMAStatements.S_mo_188329
import Mathlib

open CategoryTheory

namespace OMA_mo_188329_Proof

noncomputable section

/-! ### Part 1: Reducedness is preserved by arbitrary limits in `CommRingCat` -/

private lemma isReduced_of_isLimit {J : Type} [SmallCategory J]
    (F : J ⥤ CommRingCat.{0}) (c : Limits.Cone F) (hc : Limits.IsLimit c)
    (hred : ∀ j, IsReduced (F.obj j)) : IsReduced c.pt := by
  constructor
  intro x ⟨n, hn⟩
  have hπ : ∀ j, c.π.app j x = 0 := by
    intro j
    have hjn : (c.π.app j x) ^ n = 0 := by
      rw [← map_pow, hn, map_zero]
    have := hred j
    exact IsReduced.eq_zero (c.π.app j x) ⟨n, hjn⟩
  let φ₁ : CommRingCat.of (Polynomial ℤ) ⟶ c.pt :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom c.pt) x)
  let φ₂ : CommRingCat.of (Polynomial ℤ) ⟶ c.pt :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom c.pt) 0)
  have hφ : φ₁ = φ₂ := by
    apply hc.hom_ext
    intro j
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · ext k
      simp [φ₁, φ₂]
    · simp [φ₁, φ₂, hπ j]
  have hX := congrArg (fun f : CommRingCat.of (Polynomial ℤ) ⟶ c.pt => f Polynomial.X) hφ
  simpa [φ₁, φ₂] using hX

/-! ### Helper: Explicit pullback subalgebra and limit cone in `CommAlgCat` -/

private def pullbackSubalg {A R₁ R₂ R₃ : Type} [CommRing A]
    [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [Algebra A R₁] [Algebra A R₂] [Algebra A R₃]
    (f : R₁ →ₐ[A] R₃) (g : R₂ →ₐ[A] R₃) : Subalgebra A (R₁ × R₂) where
  carrier := { p : R₁ × R₂ | f p.1 = g p.2 }
  mul_mem' {p q} hp hq := by
    show f (p.1 * q.1) = g (p.2 * q.2)
    rw [map_mul, map_mul, hp, hq]
  add_mem' {p q} hp hq := by
    show f (p.1 + q.1) = g (p.2 + q.2)
    rw [map_add, map_add, hp, hq]
  algebraMap_mem' a := by simp [AlgHom.commutes]

private def pullbackFstAlg {A R₁ R₂ R₃ : Type} [CommRing A]
    [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [Algebra A R₁] [Algebra A R₂] [Algebra A R₃]
    (f : R₁ →ₐ[A] R₃) (g : R₂ →ₐ[A] R₃) :
    pullbackSubalg f g →ₐ[A] R₁ :=
  (AlgHom.fst A R₁ R₂).comp (pullbackSubalg f g).val

private def pullbackSndAlg {A R₁ R₂ R₃ : Type} [CommRing A]
    [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [Algebra A R₁] [Algebra A R₂] [Algebra A R₃]
    (f : R₁ →ₐ[A] R₃) (g : R₂ →ₐ[A] R₃) :
    pullbackSubalg f g →ₐ[A] R₂ :=
  (AlgHom.snd A R₁ R₂).comp (pullbackSubalg f g).val

private def algPullbackCone {A R₁ R₂ R₃ : Type} [CommRing A]
    [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [Algebra A R₁] [Algebra A R₂] [Algebra A R₃]
    (f : R₁ →ₐ[A] R₃) (g : R₂ →ₐ[A] R₃) :
    Limits.PullbackCone (CommAlgCat.ofHom f) (CommAlgCat.ofHom g) :=
  Limits.PullbackCone.mk
    (W := CommAlgCat.of A (pullbackSubalg f g))
    (CommAlgCat.ofHom (pullbackFstAlg f g))
    (CommAlgCat.ofHom (pullbackSndAlg f g))
    (by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro ⟨⟨x, y⟩, hxy⟩
      exact hxy)

private def algPullbackConeIsLimit {A R₁ R₂ R₃ : Type} [CommRing A]
    [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [Algebra A R₁] [Algebra A R₂] [Algebra A R₃]
    (f : R₁ →ₐ[A] R₃) (g : R₂ →ₐ[A] R₃) :
    Limits.IsLimit (algPullbackCone f g) :=
  Limits.PullbackCone.IsLimit.mk _
    (fun s =>
      CommAlgCat.ofHom
        { toFun := fun x =>
            ⟨(s.fst x, s.snd x), by
              have hc := congrArg (fun h : s.pt ⟶ CommAlgCat.of A R₃ => h x) s.condition
              exact hc⟩
          map_one' := Subtype.ext (Prod.ext (map_one s.fst.hom) (map_one s.snd.hom))
          map_mul' := fun x y =>
            Subtype.ext (Prod.ext (map_mul s.fst.hom x y) (map_mul s.snd.hom x y))
          map_zero' := Subtype.ext (Prod.ext (map_zero s.fst.hom) (map_zero s.snd.hom))
          map_add' := fun x y =>
            Subtype.ext (Prod.ext (map_add s.fst.hom x y) (map_add s.snd.hom x y))
          commutes' := fun a =>
            Subtype.ext (Prod.ext (s.fst.hom.commutes a) (s.snd.hom.commutes a)) })
    (fun s => by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro x
      rfl)
    (fun s => by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro x
      rfl)
    (fun s m hm₁ hm₂ => by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro x
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun h : s.pt ⟶ CommAlgCat.of A R₁ => h x) hm₁
      · exact congrArg (fun h : s.pt ⟶ CommAlgCat.of A R₂ => h x) hm₂)

/-! ### Parts 2 & 3: Counterexample for Noetherianness and FiniteType -/

private def evalZeroAlg : Polynomial (Polynomial ℚ) →ₐ[ℚ] Polynomial ℚ :=
  (Polynomial.aeval (0 : Polynomial ℚ)).restrictScalars ℚ

private def constAlg : ℚ →ₐ[ℚ] Polynomial ℚ :=
  Algebra.ofId ℚ (Polynomial ℚ)

private abbrev NonNoethPB := pullbackSubalg evalZeroAlg constAlg

private lemma evalZeroAlg_apply (p : Polynomial (Polynomial ℚ)) :
    evalZeroAlg p = p.coeff 0 := by
  simp [evalZeroAlg, Polynomial.aeval_def, Polynomial.eval₂_at_zero]

private lemma not_isNoetherianRing_nonNoethPB : ¬ IsNoetherianRing NonNoethPB := by
  intro hNoeth
  let I : Ideal NonNoethPB := RingHom.ker (pullbackSndAlg evalZeroAlg constAlg).toRingHom
  obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing I
  let d : ℕ := 1 + s.sup (fun x => (x.1.1.coeff 1).natDegree)
  let h : NonNoethPB :=
    ⟨(Polynomial.monomial 1 (Polynomial.X ^ d), 0), by
      show evalZeroAlg (Polynomial.monomial 1 (Polynomial.X ^ d)) = constAlg 0
      simp [evalZeroAlg_apply]⟩
  have hhI : h ∈ I := by
    change (0 : ℚ) = 0
    rfl
  rw [← hs, Submodule.mem_span_finset] at hhI
  obtain ⟨a, -, ha⟩ := hhI
  have h1 : (h.1.1.coeff 1).coeff d = 1 := by
    simp [h]
  have hsum : (∑ x ∈ s, a x • x).1.1 = ∑ x ∈ s, (a x).1.1 * x.1.1 := by
    change (pullbackFstAlg evalZeroAlg constAlg) (∑ x ∈ s, a x • x) =
      ∑ x ∈ s, (a x).1.1 * x.1.1
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rfl
  have hcoeff1 : ((∑ x ∈ s, a x • x).1.1.coeff 1).coeff d = 0 := by
    rw [hsum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro x hx
    have hxI : x ∈ I := by
      rw [← hs]
      exact Ideal.subset_span hx
    have hx2 : x.1.2 = 0 := hxI
    have hx0 : x.1.1.coeff 0 = 0 := by
      have hmem : evalZeroAlg x.1.1 = constAlg x.1.2 := x.2
      rw [evalZeroAlg_apply, hx2, map_zero] at hmem
      exact hmem
    have ha0 : (a x).1.1.coeff 0 = Polynomial.C (a x).1.2 := by
      have hmem : evalZeroAlg (a x).1.1 = constAlg (a x).1.2 := (a x).2
      rw [evalZeroAlg_apply] at hmem
      exact hmem
    have hmul : ((a x).1.1 * x.1.1).coeff 1 = Polynomial.C (a x).1.2 * x.1.1.coeff 1 := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp [hx0, ha0]
    rw [hmul, Polynomial.coeff_C_mul]
    have hdeg : (x.1.1.coeff 1).natDegree < d := by
      have hle : (x.1.1.coeff 1).natDegree ≤ s.sup (fun y => (y.1.1.coeff 1).natDegree) :=
        Finset.le_sup (f := fun y : NonNoethPB => (y.1.1.coeff 1).natDegree) hx
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  rw [ha] at hcoeff1
  linarith

private lemma noetherian_counterexample :
    ∃ (R₁ R₂ R₃ : CommRingCat.{0}) (f : R₁ ⟶ R₃) (g : R₂ ⟶ R₃),
      IsNoetherianRing R₁ ∧ IsNoetherianRing R₂ ∧ IsNoetherianRing R₃ ∧
      ¬ IsNoetherianRing ↑(Limits.pullback f g) := by
  let R₁ : CommRingCat.{0} := CommRingCat.of (Polynomial (Polynomial ℚ))
  let R₂ : CommRingCat.{0} := CommRingCat.of ℚ
  let R₃ : CommRingCat.{0} := CommRingCat.of (Polynomial ℚ)
  let f : R₁ ⟶ R₃ := CommRingCat.ofHom evalZeroAlg.toRingHom
  let g : R₂ ⟶ R₃ := CommRingCat.ofHom constAlg.toRingHom
  refine ⟨R₁, R₂, R₃, f, g, inferInstance, inferInstance, inferInstance, ?_⟩
  intro hNoeth
  let cone : Limits.PullbackCone f g :=
    Limits.PullbackCone.mk
      (W := CommRingCat.of NonNoethPB)
      (CommRingCat.ofHom (pullbackFstAlg evalZeroAlg constAlg).toRingHom)
      (CommRingCat.ofHom (pullbackSndAlg evalZeroAlg constAlg).toRingHom)
      (by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro ⟨⟨x, y⟩, hxy⟩
        exact hxy)
  have hlim : Limits.IsLimit cone :=
    Limits.PullbackCone.IsLimit.mk _
      (fun s =>
        CommRingCat.ofHom
          { toFun := fun x =>
              ⟨(s.fst x, s.snd x), by
                have hc := congrArg (fun h : s.pt ⟶ R₃ => h x) s.condition
                exact hc⟩
            map_one' := Subtype.ext (Prod.ext (map_one s.fst.hom) (map_one s.snd.hom))
            map_mul' := fun x y =>
              Subtype.ext (Prod.ext (map_mul s.fst.hom x y) (map_mul s.snd.hom x y))
            map_zero' := Subtype.ext (Prod.ext (map_zero s.fst.hom) (map_zero s.snd.hom))
            map_add' := fun x y =>
              Subtype.ext (Prod.ext (map_add s.fst.hom x y) (map_add s.snd.hom x y)) })
      (fun s => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        rfl)
      (fun s => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        rfl)
      (fun s m hm₁ hm₂ => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        apply Subtype.ext
        apply Prod.ext
        · exact congrArg (fun h : s.pt ⟶ R₁ => h x) hm₁
        · exact congrArg (fun h : s.pt ⟶ R₂ => h x) hm₂)
  let e : Limits.pullback f g ≅ CommRingCat.of NonNoethPB :=
    (Limits.limit.isLimit _).conePointUniqueUpToIso hlim
  have hPB : IsNoetherianRing NonNoethPB :=
    isNoetherianRing_of_ringEquiv _ e.commRingCatIsoToRingEquiv
  exact not_isNoetherianRing_nonNoethPB hPB

private lemma finiteType_polynomial {R : Type} [CommRing R] :
    Algebra.FiniteType R (Polynomial R) := by
  rw [Algebra.FiniteType.iff_quotient_mvPolynomial'']
  exact ⟨1, (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom,
    (MvPolynomial.uniqueAlgEquiv R (Fin 1)).surjective⟩

private lemma finiteType_counterexample :
    ∃ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A)
      (R₁ R₂ R₃ : CommAlgCat.{0} A) (f : R₁ ⟶ R₃) (g : R₂ ⟶ R₃)
      (c : Limits.PullbackCone f g),
      Nonempty (Limits.IsLimit c) ∧
      Algebra.FiniteType A R₁ ∧ Algebra.FiniteType A R₂ ∧ Algebra.FiniteType A R₃ ∧
      ¬ Algebra.FiniteType A c.pt := by
  have hft1 : Algebra.FiniteType ℚ (Polynomial ℚ) := finiteType_polynomial
  have hft2 : Algebra.FiniteType (Polynomial ℚ) (Polynomial (Polynomial ℚ)) :=
    finiteType_polynomial
  have hft12 : Algebra.FiniteType ℚ (Polynomial (Polynomial ℚ)) :=
    Algebra.FiniteType.trans hft1 hft2
  have hftSelf : Algebra.FiniteType ℚ ℚ :=
    Algebra.FiniteType.of_surjective (AlgHom.id ℚ ℚ) Function.surjective_id
  refine ⟨ℚ, inferInstance, inferInstance,
    CommAlgCat.of ℚ (Polynomial (Polynomial ℚ)),
    CommAlgCat.of ℚ ℚ,
    CommAlgCat.of ℚ (Polynomial ℚ),
    CommAlgCat.ofHom evalZeroAlg,
    CommAlgCat.ofHom constAlg,
    algPullbackCone evalZeroAlg constAlg,
    ⟨algPullbackConeIsLimit evalZeroAlg constAlg⟩,
    hft12, hftSelf, hft1, ?_⟩
  intro hft
  have : Algebra.FiniteType ℚ NonNoethPB := hft
  have hNoeth : IsNoetherianRing NonNoethPB := Algebra.FiniteType.isNoetherianRing ℚ NonNoethPB
  exact not_isNoetherianRing_nonNoethPB hNoeth

/-! ### Part 4: `Module.Finite` is preserved by finite limits over a Noetherian base -/

private lemma moduleFinite_of_isLimit (A : Type) [CommRing A] [IsNoetherianRing A]
    {J : Type} [SmallCategory J] [Finite J] (F : J ⥤ CommAlgCat.{0} A)
    (c : Limits.Cone F) (hc : Limits.IsLimit c)
    (hfin : ∀ j, Module.Finite A (F.obj j)) : Module.Finite A c.pt := by
  let Φ : c.pt →ₗ[A] (∀ j, F.obj j) :=
    { toFun := fun x j => c.π.app j x
      map_add' := fun x y => by ext j; exact map_add (c.π.app j).hom x y
      map_smul' := fun a x => by ext j; exact map_smul (c.π.app j).hom a x }
  have hΦ : Function.Injective Φ := by
    intro x y hxy
    let φ₁ : CommAlgCat.of A (Polynomial A) ⟶ c.pt :=
      CommAlgCat.ofHom (Polynomial.aeval x)
    let φ₂ : CommAlgCat.of A (Polynomial A) ⟶ c.pt :=
      CommAlgCat.ofHom (Polynomial.aeval y)
    have hφ : φ₁ = φ₂ := by
      apply hc.hom_ext
      intro j
      apply CommAlgCat.hom_ext
      apply Polynomial.algHom_ext
      have hj := congrFun hxy j
      simpa [φ₁, φ₂, Φ] using hj
    have hX := congrArg (fun f : CommAlgCat.of A (Polynomial A) ⟶ c.pt => f Polynomial.X) hφ
    simpa [φ₁, φ₂] using hX
  have : ∀ j, Module.Finite A (F.obj j) := hfin
  have : Module.Finite A (∀ j, F.obj j) := inferInstance
  exact Module.Finite.of_injective Φ hΦ

/-! ### Part 5: `Module.Finite` fails for pullbacks over a general commutative ring -/

private lemma mvEval_eq_of_eq_on_vars {p : MvPolynomial ℕ ℚ} {f g : ℕ → ℚ}
    (h : ∀ k ∈ p.vars, f k = g k) : MvPolynomial.eval f p = MvPolynomial.eval g p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  apply Finsupp.prod_congr
  intro k hk
  have hk_vars : k ∈ p.vars :=
    MvPolynomial.support_subset_vars_of_mem_support hd hk
  rw [h k hk_vars]

private lemma moduleFinite_counterexample :
    ∃ (A : Type) (_ : CommRing A)
      (R₁ R₂ R₃ : CommAlgCat.{0} A) (f : R₁ ⟶ R₃) (g : R₂ ⟶ R₃)
      (c : Limits.PullbackCone f g),
      Nonempty (Limits.IsLimit c) ∧
      Module.Finite A R₁ ∧ Module.Finite A R₂ ∧ Module.Finite A R₃ ∧
      ¬ Module.Finite A c.pt := by
  let A := MvPolynomial ℕ ℚ
  let _ : Algebra A ℚ := (MvPolynomial.eval (0 : ℕ → ℚ)).toAlgebra
  have hsurj : Function.Surjective (Algebra.ofId A ℚ : A →ₐ[A] ℚ) := by
    intro q
    refine ⟨MvPolynomial.C q, ?_⟩
    show MvPolynomial.eval (0 : ℕ → ℚ) (MvPolynomial.C q) = q
    simp
  have hfinQ : Module.Finite A ℚ :=
    Module.Finite.of_surjective (Algebra.ofId A ℚ).toLinearMap hsurj
  let f : A →ₐ[A] ℚ := Algebra.ofId A ℚ
  refine ⟨A, inferInstance,
    CommAlgCat.of A A, CommAlgCat.of A A, CommAlgCat.of A ℚ,
    CommAlgCat.ofHom f, CommAlgCat.ofHom f,
    algPullbackCone f f,
    ⟨algPullbackConeIsLimit f f⟩,
    Module.Finite.self A, Module.Finite.self A, hfinQ, ?_⟩
  intro hfinP
  have : Module.Finite A (pullbackSubalg f f) := hfinP
  let I : Ideal A := RingHom.ker (MvPolynomial.eval (0 : ℕ → ℚ))
  let ψ : pullbackSubalg f f →ₗ[A] I :=
    { toFun := fun p =>
        ⟨p.1.1 - p.1.2, by
          show MvPolynomial.eval (0 : ℕ → ℚ) (p.1.1 - p.1.2) = 0
          have hp : MvPolynomial.eval (0 : ℕ → ℚ) p.1.1 = MvPolynomial.eval (0 : ℕ → ℚ) p.1.2 :=
            p.2
          rw [map_sub, hp, sub_self]⟩
      map_add' := fun p q => by
        apply Subtype.ext
        change (p.1.1 + q.1.1) - (p.1.2 + q.1.2) = (p.1.1 - p.1.2) + (q.1.1 - q.1.2)
        ring
      map_smul' := fun a p => by
        apply Subtype.ext
        change (a * p.1.1) - (a * p.1.2) = a * (p.1.1 - p.1.2)
        ring }
  have hψ : Function.Surjective ψ := by
    intro ⟨x, hx⟩
    refine ⟨⟨(x, 0), ?_⟩, by ext; simp [ψ]⟩
    show MvPolynomial.eval (0 : ℕ → ℚ) x = MvPolynomial.eval (0 : ℕ → ℚ) 0
    rw [map_zero]
    exact hx
  have : Module.Finite A I := Module.Finite.of_surjective ψ hψ
  have hfg : I.FG := Submodule.FG.of_finite
  obtain ⟨s, hs⟩ := hfg
  let N : ℕ := 1 + s.sup (fun p => p.vars.sup id)
  have hXN : MvPolynomial.X N ∈ I := by
    show MvPolynomial.eval (0 : ℕ → ℚ) (MvPolynomial.X N) = 0
    simp
  rw [← hs, Submodule.mem_span_finset] at hXN
  obtain ⟨c, -, hc⟩ := hXN
  let eN : ℕ → ℚ := fun k => if k = N then 1 else 0
  have heval1 : MvPolynomial.eval eN (MvPolynomial.X N) = 1 := by
    simp [eN]
  have heval0 : MvPolynomial.eval eN (∑ p ∈ s, c p • p) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro p hp
    rw [smul_eq_mul, map_mul]
    have hpI : p ∈ I := by
      rw [← hs]
      exact Ideal.subset_span hp
    have hp0 : MvPolynomial.eval eN p = MvPolynomial.eval (0 : ℕ → ℚ) p := by
      apply mvEval_eq_of_eq_on_vars
      intro k hk
      have hkle : k ≤ p.vars.sup id := Finset.le_sup (f := id) hk
      have hple : p.vars.sup id ≤ s.sup (fun q => q.vars.sup id) :=
        Finset.le_sup (f := fun q : A => q.vars.sup id) hp
      have hne : k ≠ N := by omega
      simp [eN, hne]
    rw [hp0, hpI, mul_zero]
  rw [hc] at heval0
  linarith

end

end OMA_mo_188329_Proof

theorem OMA.solution : type_of% @OMA.S_mo_188329.main := by
  exact ⟨OMA_mo_188329_Proof.isReduced_of_isLimit,
    OMA_mo_188329_Proof.noetherian_counterexample,
    OMA_mo_188329_Proof.finiteType_counterexample,
    OMA_mo_188329_Proof.moduleFinite_of_isLimit,
    OMA_mo_188329_Proof.moduleFinite_counterexample⟩

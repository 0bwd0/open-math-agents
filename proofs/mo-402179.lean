import OMAStatements.S_mo_402179

open Algebra Polynomial Ideal
open scoped IntermediateField.algebraAdjoinAdjoin

namespace OMA.Simultaneous402179

open OMA.S_mo_402179

private noncomputable abbrev R : Subalgebra ℂ L := Algebra.adjoin ℂ {RatFunc.X}

private noncomputable def x : R := ⟨RatFunc.X, Algebra.self_mem_adjoin_singleton ℂ _⟩

private noncomputable def polyEquiv : ℂ[X] ≃ₐ[ℂ] R :=
  Polynomial.algEquivOfTranscendental ℂ RatFunc.X RatFunc.transcendental_X

private theorem polyEquiv_X : polyEquiv Polynomial.X = x := by
  ext
  simp [polyEquiv, x]

private instance : IsPrincipalIdealRing R :=
  IsPrincipalIdealRing.of_surjective polyEquiv.toRingHom polyEquiv.surjective

private instance : IsFractionRing R L := by
  let e : (IntermediateField.adjoin ℂ ({RatFunc.X} : Set L)) ≃ₐ[ℂ] L :=
    (IntermediateField.equivOfEq RatFunc.adjoin_X).trans IntermediateField.topEquiv
  let f : (IntermediateField.adjoin ℂ ({RatFunc.X} : Set L)) ≃ₐ[R] L :=
    { e.toRingEquiv with commutes' := fun _ => rfl }
  exact IsFractionRing.of_algEquiv f

private theorem x_prime : Prime x := by
  rw [← polyEquiv_X]
  exact (MulEquiv.prime_iff polyEquiv).2 Polynomial.prime_X

private theorem sub_one_prime : Prime (x - 1) := by
  rw [← polyEquiv_X, ← map_one polyEquiv, ← map_sub]
  exact (MulEquiv.prime_iff polyEquiv).2 (by simpa using (Polynomial.prime_X_sub_C (1 : ℂ)))

private noncomputable def parameter (a b : ℂ) : R :=
  x ^ 3 + algebraMap ℂ R a * x ^ 2 + algebraMap ℂ R b * x

private theorem parameter_transcendental (a b : ℂ) :
    Transcendental ℂ (parameter a b : L) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c, hc⟩
  have he : Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C b * Polynomial.X = (Polynomial.C c : ℂ[X]) := by
    apply polyEquiv.injective
    apply Subtype.ext
    simpa [parameter, polyEquiv, x, RatFunc.algebraMap_eq_C] using hc
  have hcoeff := congrArg (fun p : ℂ[X] => p.coeff 3) he
  norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hcoeff

set_option maxHeartbeats 1000000 in
private theorem equal_orders {E : Type*} [Field E] [Algebra L E] [FiniteDimensional L E]
    {a b : ℂ} [IsGalois (IntermediateField.adjoin ℂ {(parameter a b : L)}) E]
    {P Q : Ideal (integralClosure R E)} [P.IsPrime] [Q.IsPrime]
    (hP : algebraMap R (integralClosure R E) (parameter a b) ∈ P)
    (hQ : algebraMap R (integralClosure R E) (parameter a b) ∈ Q) :
    multiplicity P (span {algebraMap R (integralClosure R E) (parameter a b)}) =
      multiplicity Q (span {algebraMap R (integralClosure R E) (parameter a b)}) := by
  classical
  let h : L := parameter a b
  let A : Subalgebra ℂ L := Algebra.adjoin ℂ {h}
  let K : IntermediateField ℂ L := IntermediateField.adjoin ℂ {h}
  let S := integralClosure R E
  let t : A := ⟨h, Algebra.self_mem_adjoin_singleton ℂ h⟩
  let eA := Polynomial.algEquivOfTranscendental ℂ h (parameter_transcendental a b)
  have hA : A ≤ R := Algebra.adjoin_le (by
    rintro _ rfl
    exact (parameter a b).property)
  letI : Algebra A R := (Subalgebra.inclusion hA).toAlgebra
  letI : IsScalarTower ℂ A R := Subalgebra.inclusion.isScalarTower_left hA ℂ
  letI : IsScalarTower A R E := Subalgebra.inclusion.isScalarTower_right hA E
  letI : Algebra A S := ((algebraMap R S).comp (algebraMap A R)).toAlgebra
  haveI : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower A S E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsPrincipalIdealRing A :=
    IsPrincipalIdealRing.of_surjective eA.toRingHom eA.surjective
  have ht' : (algebraMap A R) t = parameter a b := Subtype.ext rfl
  have hmonic : (Polynomial.X ^ 3 + (Polynomial.C (algebraMap ℂ A a) * Polynomial.X ^ 2 +
      Polynomial.C (algebraMap ℂ A b) * Polynomial.X - Polynomial.C t)).Monic := by
    apply Polynomial.monic_X_pow_add
    apply lt_of_le_of_lt ?_ (show (2 : WithBot ℕ) < 3 by norm_num)
    refine (degree_sub_le _ _).trans (max_le ?_ (degree_C_le.trans (by norm_num)))
    refine (degree_add_le _ _).trans (max_le (degree_C_mul_X_pow_le 2 (algebraMap ℂ A a)) ?_)
    simpa only [pow_one] using
      (degree_C_mul_X_pow_le 1 (algebraMap ℂ A b)).trans (by norm_num : (1 : WithBot ℕ) ≤ 2)
  have hIntX : IsIntegral A x := by
    refine ⟨_, hmonic, ?_⟩
    change (Polynomial.aeval x) (Polynomial.X ^ 3 +
      (Polynomial.C (algebraMap ℂ A a) * Polynomial.X ^ 2 +
      Polynomial.C (algebraMap ℂ A b) * Polynomial.X - Polynomial.C t)) = 0
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      ← IsScalarTower.algebraMap_apply, ht', parameter]
    ring
  have hRint : Algebra.IsIntegral A R := by
    have hsub : (⊤ : Subalgebra ℂ R) ≤ (integralClosure A R).restrictScalars ℂ := by
      have hgen : Algebra.adjoin ℂ ({x} : Set R) = ⊤ := by
        apply top_unique
        intro y _
        obtain ⟨p, rfl⟩ := polyEquiv.surjective y
        have hp : polyEquiv p = p.aeval x := by
          have he : polyEquiv.toAlgHom = Polynomial.aeval x :=
            Polynomial.algHom_ext (show polyEquiv Polynomial.X = _ from
              polyEquiv_X.trans (Polynomial.aeval_X x).symm)
          exact DFunLike.congr_fun he p
        rw [hp]
        exact p.aeval_mem_adjoin_singleton ℂ x
      rw [← hgen]
      exact Algebra.adjoin_le (by
        intro y hy
        obtain rfl := Set.mem_singleton_iff.1 hy
        exact (mem_integralClosure_iff A R).2 hIntX)
    exact ⟨fun y => hsub (Set.mem_univ y)⟩
  haveI : Algebra.IsIntegral A R := hRint
  haveI : Algebra.IsIntegral A S := Algebra.IsIntegral.trans R
  haveI : IsIntegralClosure S A E := by
    refine ⟨IsIntegralClosure.algebraMap_injective S R E, ?_⟩
    intro y
    constructor
    · intro hy
      exact (IsIntegralClosure.isIntegral_iff (A := S) (R := R)).1 hy.tower_top
    · rintro ⟨z, rfl⟩
      exact (Algebra.IsIntegral.isIntegral (R := A) z).map (IsScalarTower.toAlgHom A S E)
  haveI : FiniteDimensional K L := by
    have hn : ¬ ∃ c, h = RatFunc.C c := by
      rintro ⟨c, hc⟩
      apply parameter_transcendental a b
      change IsAlgebraic ℂ h
      rw [hc, ← RatFunc.algebraMap_eq_C]
      exact isAlgebraic_algebraMap c
    have hX := RatFunc.isAlgebraic_adjoin_simple_X h hn
    haveI := IntermediateField.adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp hX)
    exact (RatFunc.IntermediateField.adjoinXEquiv K).toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional K E := FiniteDimensional.trans K L E
  let p : Ideal A := span {t}
  have ht : Prime t := by
    have he : eA Polynomial.X = t := Subtype.ext (by simp [eA, t])
    rw [← he]
    exact (MulEquiv.prime_iff eA).2 Polynomial.prime_X
  haveI : p.IsPrime := Ideal.isPrime_span_singleton_of_prime ht
  have hp0 : p ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr ht.ne_zero
  haveI : p.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp0
  have hMap : p.map (algebraMap A S) = span {algebraMap R S (parameter a b)} := by
    rw [show p = span {t} from rfl, Ideal.map_span, Set.image_singleton,
      IsScalarTower.algebraMap_apply A R S, ht']
  have lies (J : Ideal S) [J.IsPrime] (hj : algebraMap R S (parameter a b) ∈ J) :
      J ∈ Ideal.primesOver p S := by
    refine ⟨inferInstance, (Ideal.liesOver_iff _ _).2 ?_⟩
    refine (inferInstance : p.IsMaximal).eq_of_le ?_ ?_
    · exact (J.comap_isPrime (algebraMap A S)).ne_top
    · rw [← Ideal.map_le_iff_le_comap, hMap, Ideal.span_singleton_le_iff_mem]
      exact hj
  obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq A K E S (lies P hP) (lies Q hQ)
  have hram := p.ramificationIdx'_comap_eq (galRestrict A K E S σ) P
  rw [hσ] at hram
  haveI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R L E S
  have hMap0 : p.map (algebraMap A S) ≠ ⊥ := by
    have hi : Function.Injective (algebraMap A S) := fun u v huv => by
      apply FaithfulSMul.algebraMap_injective A E
      simpa only [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap S E) huv
    exact (Ideal.map_eq_bot_iff_of_injective hi).not.mpr hp0
  rw [Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hMap0 ‹Q.IsPrime›,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hMap0 ‹P.IsPrime›, hMap] at hram
  exact hram.symm

private theorem order_mul {S : Type*} [CommRing S] [IsDedekindDomain S]
    (P : Ideal S) [P.IsPrime] (hp : P ≠ ⊥) {u v : S} (hu : u ≠ 0) (hv : v ≠ 0) :
    multiplicity P (span {u * v}) = multiplicity P (span {u}) + multiplicity P (span {v}) := by
  rw [← Ideal.span_singleton_mul_span_singleton]
  have primeP := Ideal.prime_of_isPrime hp ‹P.IsPrime›
  apply multiplicity_mul primeP
  apply FiniteMultiplicity.of_prime_left primeP
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
  exact mul_ne_zero hu hv

private theorem order_not_mem {S : Type*} [CommRing S] [IsDedekindDomain S]
    {P : Ideal S} {u : S} (hu : u ∉ P) : multiplicity P (span {u}) = 0 := by
  apply multiplicity_eq_zero.mpr
  rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]

end OMA.Simultaneous402179

open OMA.S_mo_402179 OMA.Simultaneous402179

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402179.main) := by
  rintro ⟨E, instField, instAlg, hfin, hg₁, hg₂⟩
  letI := instField
  letI := instAlg
  letI : FiniteDimensional L E := hfin
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  let S := integralClosure R E
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 (by
    intro u v h
    apply IsFractionRing.injective R L
    apply (algebraMap L E).injective
    simpa only [← IsScalarTower.algebraMap_apply R S E, IsScalarTower.algebraMap_apply R L E]
      using congrArg (algebraMap S E) h)
  haveI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R L E S
  let p := span ({x} : Set R)
  let q := span ({x - 1} : Set R)
  haveI : p.IsPrime := Ideal.isPrime_span_singleton_of_prime x_prime
  haveI : q.IsPrime := Ideal.isPrime_span_singleton_of_prime sub_one_prime
  haveI : p.IsMaximal := Ideal.IsPrime.isMaximal inferInstance
    (Ideal.span_singleton_eq_bot.not.mpr x_prime.ne_zero)
  haveI : q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance
    (Ideal.span_singleton_eq_bot.not.mpr sub_one_prime.ne_zero)
  obtain ⟨P : Ideal S, hPmax, hPover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) p
  obtain ⟨Q : Ideal S, hQmax, hQover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) q
  haveI : P.IsPrime := hPmax.isPrime
  haveI : Q.IsPrime := hQmax.isPrime
  let u := algebraMap R S x
  let v := algebraMap R S (x - 1)
  have hvu : v = u - 1 := by simp [u, v]
  have hu₀ : u ≠ 0 := fun hu => x_prime.ne_zero (FaithfulSMul.algebraMap_injective R S (hu.trans (map_zero _).symm))
  have hv₀ : v ≠ 0 := fun hv => sub_one_prime.ne_zero (FaithfulSMul.algebraMap_injective R S (hv.trans (map_zero _).symm))
  have huP : u ∈ P := by
    change x ∈ P.under R
    rw [← Ideal.over_def P p]
    exact Ideal.subset_span (Set.mem_singleton x)
  have hvQ : v ∈ Q := by
    change x - 1 ∈ Q.under R
    rw [← Ideal.over_def Q q]
    exact Ideal.subset_span (Set.mem_singleton (x - 1))
  have hvP : v ∉ P := by
    intro hvP
    have := P.sub_mem huP hvP
    rw [hvu, sub_sub_cancel] at this
    exact hPmax.ne_top (P.eq_top_iff_one.2 this)
  have huQ : u ∉ Q := by
    intro huQ
    have := Q.sub_mem huQ hvQ
    rw [hvu, sub_sub_cancel] at this
    exact hQmax.ne_top (Q.eq_top_iff_one.2 this)
  have hP₀ : P ≠ ⊥ := fun he => hu₀ (Ideal.mem_bot.1 (he ▸ huP))
  have hQ₀ : Q ≠ ⊥ := fun he => hv₀ (Ideal.mem_bot.1 (he ▸ hvQ))
  have hf : (parameter (-2) 1 : L) = f := by
    change RatFunc.X ^ 3 + algebraMap ℂ L (-2) * RatFunc.X ^ 2 +
      algebraMap ℂ L 1 * RatFunc.X = _
    simp only [map_neg, map_ofNat, map_one, f]
    ring
  have hg : (parameter (-1) 0 : L) = g := by
    change RatFunc.X ^ 3 + algebraMap ℂ L (-1) * RatFunc.X ^ 2 +
      algebraMap ℂ L 0 * RatFunc.X = _
    simp only [map_neg, map_one, map_zero, g]
    ring
  haveI : IsGalois (IntermediateField.adjoin ℂ {(parameter (-2) 1 : L)}) E := by
    rw [hf]
    exact hg₁
  haveI : IsGalois (IntermediateField.adjoin ℂ {(parameter (-1) 0 : L)}) E := by
    rw [hg]
    exact hg₂
  have hfu : algebraMap R S (parameter (-2) 1) = u * v ^ 2 := by
    rw [hvu]
    simp only [parameter, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, u]
    ring
  have hgv : algebraMap R S (parameter (-1) 0) = u ^ 2 * v := by
    rw [hvu]
    simp only [parameter, map_add, map_mul, map_pow, map_neg, map_one, map_zero, u]
    ring
  have ha := equal_orders (a := -2) (b := 1) (P := P) (Q := Q)
    (by rw [hfu]; exact P.mul_mem_right _ huP)
    (by rw [hfu]; exact Q.mul_mem_left _ (Q.pow_mem_of_mem hvQ 2 (by decide)))
  have hb := equal_orders (a := -1) (b := 0) (P := P) (Q := Q)
    (by rw [hgv]; exact P.mul_mem_right _ (P.pow_mem_of_mem huP 2 (by decide)))
    (by rw [hgv]; exact Q.mul_mem_left _ hvQ)
  rw [hfu, order_mul P hP₀ hu₀ (pow_ne_zero 2 hv₀), order_mul Q hQ₀ hu₀ (pow_ne_zero 2 hv₀),
    pow_two, order_mul P hP₀ hv₀ hv₀, order_mul Q hQ₀ hv₀ hv₀,
    order_not_mem hvP, order_not_mem huQ] at ha
  rw [hgv, order_mul P hP₀ (pow_ne_zero 2 hu₀) hv₀, order_mul Q hQ₀ (pow_ne_zero 2 hu₀) hv₀,
    pow_two, order_mul P hP₀ hu₀ hu₀, order_mul Q hQ₀ hu₀ hu₀,
    order_not_mem hvP, order_not_mem huQ] at hb
  have hpos : 0 < multiplicity P (span {u}) :=
    multiplicity_pos_of_dvd (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem P).2 huP))
  omega

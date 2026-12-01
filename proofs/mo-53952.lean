import OMAStatements.S_mo_53952
import Mathlib

open Cardinal

private lemma infinite_of_isAlgClosed (k : Type) [Field k] [IsAlgClosed k] : Infinite k := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  let : Fintype k := Fintype.ofFinite k
  let p : Polynomial k := 1 + ∏ x : k, (Polynomial.X - Polynomial.C x)
  have hdeg_prod : (∏ x : k, (Polynomial.X - Polynomial.C x)).natDegree = Fintype.card k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)]
    simp
  have hpos : 0 < Fintype.card k := Fintype.card_pos
  have hdeg_p : p.natDegree = Fintype.card k := by
    have hlt : (1 : Polynomial k).natDegree < (∏ x : k, (Polynomial.X - Polynomial.C x)).natDegree := by
      rw [Polynomial.natDegree_one, hdeg_prod]
      exact hpos
    simpa [p, add_comm] using Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
  have hdeg_ne : p.degree ≠ 0 := by
    have hp_ne : p ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg_p
      omega
    rw [Polynomial.degree_eq_natDegree hp_ne, hdeg_p]
    exact_mod_cast hpos.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg_ne
  have heval : p.eval r = 1 := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hzero : (∏ x : k, (r - x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (sub_self r)
    rw [hzero, add_zero]
  rw [Polynomial.IsRoot.def, heval] at hr
  exact one_ne_zero hr

private lemma card_mvPolynomial_eq (k S : Type) [Field k] [Infinite S]
    (h : Cardinal.mk k ≤ Cardinal.mk S) :
    Cardinal.mk (MvPolynomial S k) = Cardinal.mk S := by
  have h1 : Cardinal.mk (S →₀ ℕ) = Cardinal.mk S := by
    rw [Cardinal.mk_finsupp_nat, max_eq_left (Cardinal.aleph0_le_mk S)]
  have hinf : Infinite (S →₀ ℕ) := by
    rw [← Cardinal.aleph0_le_mk_iff, h1]
    exact Cardinal.aleph0_le_mk S
  have e : MvPolynomial S k ≃ ((S →₀ ℕ) →₀ k) := (MvPolynomial.basisMonomials S k).repr.toEquiv
  rw [Cardinal.mk_congr e, Cardinal.mk_finsupp_of_infinite, h1, max_eq_left h]

private lemma card_ratFunc_le (k : Type) [Field k] [Infinite k] :
    Cardinal.mk (RatFunc k) ≤ Cardinal.mk k := by
  have hpoly : Cardinal.mk (Polynomial k) = Cardinal.mk k := by
    have e : Polynomial k ≃ (ℕ →₀ k) := (Polynomial.basisMonomials k).repr.toEquiv
    rw [Cardinal.mk_congr e, Cardinal.mk_finsupp_of_infinite,
      Cardinal.mk_nat, max_eq_right (Cardinal.aleph0_le_mk k)]
  let f : Polynomial k × nonZeroDivisors (Polynomial k) → RatFunc k :=
    fun p => algebraMap (Polynomial k) (RatFunc k) p.1 /
      algebraMap (Polynomial k) (RatFunc k) p.2.1
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) x
    exact ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩
  calc
    Cardinal.mk (RatFunc k) ≤ Cardinal.mk (Polynomial k × nonZeroDivisors (Polynomial k)) :=
      Cardinal.mk_le_of_surjective hf
    _ = Cardinal.mk (Polynomial k) * Cardinal.mk (nonZeroDivisors (Polynomial k)) := by
      simp [Cardinal.mk_prod]
    _ ≤ Cardinal.mk (Polynomial k) * Cardinal.mk (Polynomial k) :=
      mul_le_mul_right (Cardinal.mk_subtype_le _) _
    _ = Cardinal.mk k * Cardinal.mk k := by rw [hpoly]
    _ = Cardinal.mk k := Cardinal.mul_eq_self (Cardinal.aleph0_le_mk k)

private lemma not_bijective_algebraMap_ratFunc (k : Type) [Field k] :
    ¬ Function.Bijective (algebraMap k (RatFunc k)) := by
  intro hbij
  obtain ⟨c, hc⟩ := hbij.2 (RatFunc.X : RatFunc k)
  have hX : (RatFunc.X : RatFunc k) = algebraMap (Polynomial k) (RatFunc k) Polynomial.X := rfl
  have hC : algebraMap k (RatFunc k) c = algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c) :=
    (IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k) c)
  rw [hX, hC] at hc
  have hEq : Polynomial.C c = Polynomial.X :=
    IsFractionRing.injective (Polynomial k) (RatFunc k) hc
  have h1 := congrArg (fun p : Polynomial k => p.coeff 1) hEq
  simp at h1

private lemma residue_field_classification (k S : Type) [Field k] [IsAlgClosed k]
    (h : Cardinal.mk k ≤ Cardinal.mk S) (L : Type) [Field L] [Algebra k L] :
    (∃ m : Ideal (MvPolynomial S k), m.IsMaximal ∧
      Nonempty ((MvPolynomial S k ⧸ m) ≃ₐ[k] L)) ↔
    Cardinal.mk L ≤ Cardinal.mk S := by
  have : Infinite k := infinite_of_isAlgClosed k
  have : Infinite S := by
    rw [← Cardinal.aleph0_le_mk_iff]
    exact le_trans (Cardinal.aleph0_le_mk k) h
  constructor
  · rintro ⟨m, _, ⟨e⟩⟩
    have hsurj : Function.Surjective (fun p : MvPolynomial S k => e (Ideal.Quotient.mk m p)) :=
      e.surjective.comp Ideal.Quotient.mk_surjective
    calc
      Cardinal.mk L ≤ Cardinal.mk (MvPolynomial S k) := Cardinal.mk_le_of_surjective hsurj
      _ = Cardinal.mk S := card_mvPolynomial_eq k S h
  · intro hL
    obtain ⟨g⟩ := (Cardinal.le_def L S).mp hL
    have hsurj_f : Function.Surjective (Function.invFun g) :=
      Function.invFun_surjective g.injective
    let φ : MvPolynomial S k →ₐ[k] L := MvPolynomial.aeval (Function.invFun g)
    have hsurj_φ : Function.Surjective φ := by
      intro y
      obtain ⟨s, rfl⟩ := hsurj_f y
      exact ⟨MvPolynomial.X s, by simp [φ]⟩
    refine ⟨RingHom.ker φ.toRingHom, RingHom.ker_isMaximal_of_surjective φ.toRingHom hsurj_φ, ?_⟩
    exact ⟨Ideal.quotientKerAlgEquivOfSurjective hsurj_φ⟩

private lemma weak_nullstellensatz_iff (k S : Type) [Field k] [IsAlgClosed k] :
    (∀ m : Ideal (MvPolynomial S k), m.IsMaximal →
      Function.Bijective (algebraMap k (MvPolynomial S k ⧸ m))) ↔
    Cardinal.mk S < Cardinal.mk k := by
  have : Infinite k := infinite_of_isAlgClosed k
  constructor
  · intro hAll
    by_contra hnot
    have hle : Cardinal.mk k ≤ Cardinal.mk S := le_of_not_gt hnot
    have hrat : Cardinal.mk (RatFunc k) ≤ Cardinal.mk S :=
      le_trans (card_ratFunc_le k) hle
    obtain ⟨m, hm, ⟨e⟩⟩ := (residue_field_classification k S hle (RatFunc k)).mpr hrat
    have hbij : Function.Bijective (algebraMap k (MvPolynomial S k ⧸ m)) := hAll m hm
    have hcomp : Function.Bijective (algebraMap k (RatFunc k)) := by
      have heq : (algebraMap k (RatFunc k) : k → RatFunc k) =
          e ∘ algebraMap k (MvPolynomial S k ⧸ m) := by
        funext c
        simp
      rw [heq]
      exact e.bijective.comp hbij
    exact not_bijective_algebraMap_ratFunc k hcomp
  · intro hlt m hm
    have : m.IsMaximal := hm
    let L := MvPolynomial S k ⧸ m
    let : Field L := Ideal.Quotient.field m
    by_cases hfin : Finite S
    · let : Fintype S := Fintype.ofFinite S
      have hft : Algebra.FiniteType k L := by
        rw [Algebra.FiniteType.iff_quotient_mvPolynomial']
        exact ⟨S, inferInstance, Ideal.Quotient.mkₐ k m, Ideal.Quotient.mk_surjective⟩
      have : Module.Finite k L := finite_of_finite_type_of_isJacobsonRing k L
      exact IsAlgClosed.algebraMap_bijective_of_isIntegral
    · have : Infinite S := not_finite_iff_infinite.mp hfin
      have hrank_R : Module.rank k (MvPolynomial S k) = Cardinal.mk S := by
        have hb := (MvPolynomial.basisMonomials S k).mk_eq_rank
        simp only [Cardinal.lift_id] at hb
        rw [← hb, Cardinal.mk_finsupp_nat, max_eq_left (Cardinal.aleph0_le_mk S)]
      have hrank_L : Module.rank k L ≤ Cardinal.mk S := by
        rw [← hrank_R]
        exact LinearMap.rank_le_of_surjective (Ideal.Quotient.mkₐ k m).toLinearMap
          Ideal.Quotient.mk_surjective
      have halg : Algebra.IsAlgebraic k L := by
        by_contra hnotalg
        have : Algebra.Transcendental k L :=
          Algebra.transcendental_iff_not_isAlgebraic.mpr hnotalg
        have hrank_eq : Module.rank k L = Cardinal.mk L :=
          Algebra.Transcendental.rank_eq_cardinalMk k L
        have hkL : Cardinal.mk k ≤ Cardinal.mk L :=
          Cardinal.mk_le_of_injective (RingHom.injective (algebraMap k L))
        have hcontra : Cardinal.mk k ≤ Cardinal.mk S := by
          calc
            Cardinal.mk k ≤ Cardinal.mk L := hkL
            _ = Module.rank k L := hrank_eq.symm
            _ ≤ Cardinal.mk S := hrank_L
        exact not_le_of_gt hlt hcontra
      have : Algebra.IsIntegral k L := Algebra.IsAlgebraic.isIntegral
      exact IsAlgClosed.algebraMap_bijective_of_isIntegral

private lemma ker_eq_iff_exists_algEquiv (k S : Type) [Field k]
    (L₁ L₂ : Type) [Field L₁] [Field L₂] [Algebra k L₁] [Algebra k L₂]
    (φ₁ : MvPolynomial S k →ₐ[k] L₁) (φ₂ : MvPolynomial S k →ₐ[k] L₂)
    (hφ₁ : Function.Surjective φ₁) (hφ₂ : Function.Surjective φ₂) :
    RingHom.ker φ₁.toRingHom = RingHom.ker φ₂.toRingHom ↔
      ∃ e : L₁ ≃ₐ[k] L₂, e.toAlgHom.comp φ₁ = φ₂ := by
  constructor
  · intro hker
    have hker' : RingHom.ker φ₁ = RingHom.ker φ₂ := hker
    let e₁ := Ideal.quotientKerAlgEquivOfSurjective hφ₁
    let e₂ := Ideal.quotientKerAlgEquivOfSurjective hφ₂
    let e₀ := Ideal.quotientEquivAlgOfEq k hker'
    refine ⟨(e₁.symm.trans e₀).trans e₂, ?_⟩
    apply AlgHom.ext
    intro p
    change e₂ (e₀ (e₁.symm (φ₁ p))) = φ₂ p
    rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply, Ideal.quotientEquivAlgOfEq_mk,
      Ideal.quotientKerAlgEquivOfSurjective_mk]
  · rintro ⟨e, rfl⟩
    ext p
    simp [RingHom.mem_ker]

theorem OMA.solution : type_of% @OMA.S_mo_53952.main := by
  intro k S _ _
  refine ⟨weak_nullstellensatz_iff k S, ?_, ?_⟩
  · intro h L _ _
    exact residue_field_classification k S h L
  · intro L₁ L₂ _ _ _ _ φ₁ φ₂ hφ₁ hφ₂
    exact ker_eq_iff_exists_algEquiv k S L₁ L₂ φ₁ φ₂ hφ₁ hφ₂

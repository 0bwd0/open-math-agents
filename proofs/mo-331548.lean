import OMAStatements.S_mo_331548
import Mathlib

open scoped TensorProduct

private lemma algebraMap_surjective_away_of_finite
    {K R : Type*} [Field K] [CommRing R] [Algebra K R] [Module.Finite K R] (h : R) :
    Function.Surjective (algebraMap R (Localization.Away h)) := by
  classical
  obtain ⟨p, hp_monic, hp_eval⟩ := IsIntegral.of_finite (R := K) h
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  set r := p.natTrailingDegree
  have hcr : p.coeff r ≠ 0 := by
    simpa [r, Polynomial.trailingCoeff] using Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp_ne
  have hr_mem : r ∈ p.support := Polynomial.mem_support_iff.mpr hcr
  set L := Localization.Away h
  set φ : R →+* L := algebraMap R L
  set u : Lˣ := (IsLocalization.Away.algebraMap_isUnit (S := L) h).unit
  have hu : (u : L) = φ h := rfl
  have hsum0 : ∑ j ∈ p.support, algebraMap K L (p.coeff j) * (u : L) ^ j = 0 := by
    have h1 : φ (Polynomial.eval₂ (algebraMap K R) h p) = 0 := by rw [hp_eval, map_zero]
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum] at h1
    simpa [φ, hu, IsScalarTower.algebraMap_apply K R L] using h1
  have hsum1 : ∑ j ∈ p.support,
      algebraMap K L (p.coeff j) * ((u : L) ^ j * (↑u⁻¹ : L) ^ (r + 1)) = 0 := by
    have h2 : (∑ j ∈ p.support, algebraMap K L (p.coeff j) * (u : L) ^ j) *
        (↑u⁻¹ : L) ^ (r + 1) = 0 := by rw [hsum0, zero_mul]
    rw [Finset.sum_mul] at h2
    simpa [mul_assoc] using h2
  have hsplit := Finset.add_sum_erase p.support
    (fun j => algebraMap K L (p.coeff j) * ((u : L) ^ j * (↑u⁻¹ : L) ^ (r + 1))) hr_mem
  rw [hsum1] at hsplit
  have hterm_r : (u : L) ^ r * (↑u⁻¹ : L) ^ (r + 1) = (↑u⁻¹ : L) := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hterm_gt : ∀ j ∈ p.support.erase r,
      (u : L) ^ j * (↑u⁻¹ : L) ^ (r + 1) = φ h ^ (j - r - 1) := by
    intro j hj
    have hj_ne : j ≠ r := (Finset.mem_erase.mp hj).1
    have hj_mem : j ∈ p.support := (Finset.mem_erase.mp hj).2
    have hle : r ≤ j := Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hj_mem)
    have hlt : r + 1 ≤ j := by omega
    have hsub : j = (j - r - 1) + (r + 1) := by omega
    conv_lhs => rw [hsub, pow_add, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, hu]
  set y : R := -algebraMap K R (p.coeff r)⁻¹ *
    ∑ j ∈ p.support.erase r, algebraMap K R (p.coeff j) * h ^ (j - r - 1)
  have hy : φ y = (↑u⁻¹ : L) := by
    have hEq : algebraMap K L (p.coeff r) * (↑u⁻¹ : L) +
        ∑ j ∈ p.support.erase r, algebraMap K L (p.coeff j) * φ h ^ (j - r - 1) = 0 := by
      rw [← hterm_r]
      refine Eq.trans ?_ hsplit
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hterm_gt j hj]
    have hEq2 : algebraMap K L (p.coeff r) * (↑u⁻¹ : L) =
        -∑ j ∈ p.support.erase r, algebraMap K L (p.coeff j) * φ h ^ (j - r - 1) :=
      eq_neg_of_add_eq_zero_left hEq
    have hEq3 := congrArg (algebraMap K L (p.coeff r)⁻¹ * ·) hEq2
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcr, map_one, one_mul] at hEq3
    rw [hEq3]
    simp only [y, φ, map_mul, map_neg, map_sum, map_pow, ← IsScalarTower.algebraMap_apply K R L]
    ring
  intro z
  obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj h z
  refine ⟨a * y ^ n, ?_⟩
  calc
    φ (a * y ^ n) = φ a * (↑u⁻¹ : L) ^ n := by rw [map_mul, map_pow, hy]
    _ = z * (u : L) ^ n * (↑u⁻¹ : L) ^ n := by rw [← hz, hu]
    _ = z := by rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]

private lemma rank_le_of_standardEtalePresentation
    {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (P : StandardEtalePresentation K S) :
    Module.rank K S ≤ P.f.natDegree := by
  let e : S ≃ₐ[K] Localization.Away (AdjoinRoot.mk P.f P.g) :=
    P.equivRing.trans P.equivAwayAdjoinRoot
  let R := AdjoinRoot P.f
  let b : Module.Basis (Fin P.f.natDegree) K R := AdjoinRoot.powerBasisAux' P.monic_f
  have hfin : Module.Finite K R := Module.Finite.of_basis b
  have hrankR : Module.rank K R = P.f.natDegree := by
    have h := b.mk_eq_rank
    simpa using h.symm
  have hsurj : Function.Surjective (Algebra.linearMap R (Localization.Away (AdjoinRoot.mk P.f P.g))) :=
    algebraMap_surjective_away_of_finite (K := K) (AdjoinRoot.mk P.f P.g)
  have hsurjK : Function.Surjective
      (IsScalarTower.toAlgHom K R (Localization.Away (AdjoinRoot.mk P.f P.g))).toLinearMap :=
    hsurj
  have hleLoc : Module.rank K (Localization.Away (AdjoinRoot.mk P.f P.g)) ≤ P.f.natDegree := by
    calc
      Module.rank K (Localization.Away (AdjoinRoot.mk P.f P.g))
          ≤ Module.rank K R := LinearMap.rank_le_of_surjective _ hsurjK
      _ = P.f.natDegree := hrankR
  have hEq := LinearEquiv.lift_rank_eq e.toLinearEquiv
  rw [← Cardinal.lift_le.{u_1, u_2}]
  -- We compare via lift cleanly
  have hleLift : Cardinal.lift.{u_1} (Module.rank K S) ≤
      Cardinal.lift.{u_2} (P.f.natDegree : Cardinal) := by
    rw [hEq]
    exact Cardinal.lift_le.mpr hleLoc
  simpa using hleLift

private lemma pi_localization_away_injective
    {R : Type*} [CommRing R] {s : Finset R} (hs : Ideal.span (s : Set R) = ⊤) :
    Function.Injective
      (fun x : R => fun g : s => algebraMap R (Localization.Away g.1) x) := by
  intro x y hxy
  have hdiff : ∀ g : s, algebraMap R (Localization.Away g.1) (x - y) = 0 := by
    intro g
    have hg := congrFun hxy g
    dsimp only at hg
    rw [map_sub, hg, sub_self]
  let I : Ideal R :=
    { carrier := {r | r * (x - y) = 0}
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [add_mul, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {a} ha => by simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢; rw [mul_assoc, ha, mul_zero] }
  have hle : Ideal.span (s : Set R) ≤ I.radical := by
    rw [Ideal.span_le]
    intro g hg
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (x := g)
      ((hdiff ⟨g, hg⟩).trans (map_zero _).symm)
    rw [mul_zero] at hn
    exact ⟨n, hn⟩
  rw [hs, top_le_iff] at hle
  have h1 : (1 : R) ∈ I.radical := by rw [hle]; trivial
  obtain ⟨k, hk⟩ := h1
  rw [one_pow] at hk
  change (1 : R) * (x - y) = 0 at hk
  rw [one_mul] at hk
  exact sub_eq_zero.mp hk

theorem OMA.solution : type_of% @OMA.S_mo_331548.main := by
  classical
  intro A B _ _ _ _
  let S : Set B := {g : B | Algebra.IsStandardEtale A (Localization.Away g)}
  have hS_top : Ideal.span S = ⊤ := by
    by_contra hne
    obtain ⟨M, hM_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span S) hne
    have : M.IsPrime := hM_max.isPrime
    have hEtaleAt : Algebra.IsEtaleAt A M := by
      have huniv : Algebra.etaleLocus A B = Set.univ :=
        Algebra.etaleLocus_eq_univ_iff_etale.mpr inferInstance
      have hmem : (⟨M, hM_max.isPrime⟩ : PrimeSpectrum B) ∈ Algebra.etaleLocus A B := by
        rw [huniv]; trivial
      exact Algebra.mem_etaleLocus_iff.mp hmem
    obtain ⟨g, hgM, hgStd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) M
    exact hgM (hle (Ideal.subset_span hgStd))
  obtain ⟨s, hs_sub, hs_top⟩ := (Ideal.span_eq_top_iff_finite S).mp hS_top
  have hpres : ∀ g : s, StandardEtalePresentation A (Localization.Away g.1) := fun g =>
    Classical.choice (hs_sub g.2).nonempty_standardEtalePresentation
  let M : ℕ := Finset.univ.sup (fun g : s => (hpres g).f.natDegree)
  refine ⟨s.card * M, ?_⟩
  intro P
  let K := P.asIdeal.ResidueField
  let t : Finset (K ⊗[A] B) := s.image (fun g => (1 : K) ⊗ₜ[A] g)
  have ht_top : Ideal.span (t : Set (K ⊗[A] B)) = ⊤ := by
    have hmap : (Ideal.span (s : Set B)).map
        (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := B)).toRingHom = ⊤ := by
      rw [hs_top, Ideal.map_top]
    rw [Ideal.map_span] at hmap
    convert hmap using 2
    ext x
    simp [t, Algebra.TensorProduct.includeRight_apply]
  let φ : (K ⊗[A] B) →ₗ[K] (∀ g : s, Localization.Away ((1 : K) ⊗ₜ[A] g.1)) :=
    LinearMap.pi fun g =>
      (IsScalarTower.toAlgHom K (K ⊗[A] B) (Localization.Away ((1 : K) ⊗ₜ[A] g.1))).toLinearMap
  have hinj : Function.Injective φ := by
    intro x y hxy
    apply pi_localization_away_injective ht_top
    funext ⟨u, hu⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
    exact congrFun hxy ⟨g, hg⟩
  have hrank_le : Module.rank K (K ⊗[A] B) ≤
      Module.rank K (∀ g : s, Localization.Away ((1 : K) ⊗ₜ[A] g.1)) :=
    LinearMap.rank_le_of_injective φ hinj
  have hfree : ∀ g : s, Module.Free K (Localization.Away ((1 : K) ⊗ₜ[A] g.1)) := fun _ =>
    Module.Free.of_divisionRing K _
  rw [rank_pi] at hrank_le
  have hterm : ∀ g : s,
      Module.rank K (Localization.Away ((1 : K) ⊗ₜ[A] g.1)) ≤ (M : Cardinal) := by
    intro g
    let e : K ⊗[A] Localization.Away g.1 ≃ₐ[K] Localization.Away ((1 : K) ⊗ₜ[A] g.1) :=
      IsLocalization.Away.tensorProductEquivTMulRight A K g.1 (Localization.Away g.1)
    let hPbase : StandardEtalePresentation K (K ⊗[A] Localization.Away g.1) :=
      (hpres g).baseChange (T := K)
    have hdeg : hPbase.f.natDegree = (hpres g).f.natDegree :=
      (hpres g).monic_f.natDegree_map (algebraMap A K)
    have hr := rank_le_of_standardEtalePresentation hPbase
    rw [hdeg] at hr
    have hEq := e.toLinearEquiv.rank_eq
    rw [← hEq]
    exact hr.trans (Nat.cast_le.mpr (Finset.le_sup (f := fun g : s => (hpres g).f.natDegree) (Finset.mem_univ g)))
  calc
    Module.rank K (K ⊗[A] B)
        ≤ Cardinal.sum (fun g : s => Module.rank K (Localization.Away ((1 : K) ⊗ₜ[A] g.1))) := hrank_le
    _ ≤ Cardinal.sum (fun _ : s => (M : Cardinal)) :=
        Cardinal.sum_le_sum _ _ hterm
    _ = ((s.card * M : ℕ) : Cardinal) := by
        simp [Cardinal.sum_const, Cardinal.mk_fintype, Fintype.card_coe]

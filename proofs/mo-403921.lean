import OMAStatements.S_mo_403921
import Mathlib

open OMA.S_mo_403921

private lemma isUnit_natCast_of_ringChar_ne {A : Type*} [CommRing A] [IsLocalRing A]
    {p : ℕ} (hp : p.Prime) (hchar : ringChar (IsLocalRing.ResidueField A) ≠ p) :
    IsUnit (p : A) := by
  have hne0 : (p : IsLocalRing.ResidueField A) ≠ 0 := by
    intro h0
    have hdvd : ringChar (IsLocalRing.ResidueField A) ∣ p :=
      (ringChar.spec (IsLocalRing.ResidueField A) p).mp h0
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hEq
    · exact CharP.ringChar_ne_one h1
    · exact hchar hEq
  have hres : IsLocalRing.residue A (p : A) ≠ 0 := by
    simpa [map_natCast] using hne0
  have hnotmem : (p : A) ∉ IsLocalRing.maximalIdeal A := by
    rwa [← IsLocalRing.ker_residue, RingHom.mem_ker]
  exact IsLocalRing.notMem_maximalIdeal.mp hnotmem

private lemma subsingleton_coinvariants_of_char_ne
    (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A]
    (h2 : ringChar (IsLocalRing.ResidueField A) ≠ 2)
    (h3 : ringChar (IsLocalRing.ResidueField A) ≠ 3)
    (h5 : ringChar (IsLocalRing.ResidueField A) ≠ 5) :
    Subsingleton (coinvariants A) := by
  have hu2 : IsUnit (2 : A) := isUnit_natCast_of_ringChar_ne Nat.prime_two h2
  have hu3 : IsUnit (3 : A) := isUnit_natCast_of_ringChar_ne Nat.prime_three h3
  have hu5 : IsUnit (5 : A) := isUnit_natCast_of_ringChar_ne Nat.prime_five h5
  have hu15 : IsUnit (15 : A) := by
    have h15 : (15 : A) = (3 : A) * (5 : A) := by norm_num
    rw [h15]
    exact hu3.mul hu5
  let u : Aˣ := hu2.unit
  let v : Aˣ := hu15.unit
  have hmkQ : Submodule.mkQ (actionSubmodule A) = 0 := by
    apply exteriorPower.linearMap_ext
    ext w
    change Submodule.Quotient.mk (exteriorPower.ιMulti ℤ 2 w) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have hw : w = ![w 0, w 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hw]
    let a : A := w 0
    let b : A := w 1
    let a' : A := ((v⁻¹ : Aˣ) : A) * a
    have hgen :
        exteriorPower.ιMulti ℤ 2 ![(u : A) ^ 2 * a', (u : A) ^ 2 * b] -
          exteriorPower.ιMulti ℤ 2 ![a', b] ∈ actionSubmodule A :=
      Submodule.subset_span ⟨u, a', b, rfl⟩
    have hu_sq : (u : A) ^ 2 = (4 : A) := by
      have : (u : A) = 2 := hu2.unit_spec
      rw [this]
      norm_num
    have hv_eq : (15 : A) * a' = a := by
      dsimp only [a']
      have hvspec : (v : A) = 15 := hu15.unit_spec
      rw [← hvspec, ← mul_assoc]
      simp
    have hstep1 :
        exteriorPower.ιMulti ℤ 2 ![(u : A) ^ 2 * a', (u : A) ^ 2 * b] =
          (16 : ℤ) • exteriorPower.ιMulti ℤ 2 ![a', b] := by
      rw [hu_sq]
      have hvec1 : ![(4 : A) * a', (4 : A) * b] =
          Function.update ![a', (4 : A) * b] 0 ((4 : ℤ) • a') := by
        ext i
        fin_cases i
        · simp [zsmul_eq_mul]
        · simp
      rw [hvec1, AlternatingMap.map_update_smul]
      have hupd1 : Function.update ![a', (4 : A) * b] 0 a' = ![a', (4 : A) * b] := by
        ext i
        fin_cases i <;> simp
      rw [hupd1]
      have hvec2 : ![a', (4 : A) * b] =
          Function.update ![a', b] 1 ((4 : ℤ) • b) := by
        ext i
        fin_cases i
        · simp
        · simp [zsmul_eq_mul]
      rw [hvec2, AlternatingMap.map_update_smul, smul_smul]
      have hupd2 : Function.update ![a', b] 1 b = ![a', b] := by
        ext i
        fin_cases i <;> simp
      rw [hupd2]
      norm_num
    have hstep2 :
        (16 : ℤ) • exteriorPower.ιMulti ℤ 2 ![a', b] -
          exteriorPower.ιMulti ℤ 2 ![a', b] =
          exteriorPower.ιMulti ℤ 2 ![a, b] := by
      have h15z :
          (16 : ℤ) • exteriorPower.ιMulti ℤ 2 ![a', b] -
            exteriorPower.ιMulti ℤ 2 ![a', b] =
            (15 : ℤ) • exteriorPower.ιMulti ℤ 2 ![a', b] := by
        module
      rw [h15z]
      have hvec3 : ![a, b] = Function.update ![a', b] 0 ((15 : ℤ) • a') := by
        ext i
        fin_cases i
        · simp [zsmul_eq_mul, hv_eq]
        · simp
      rw [hvec3, AlternatingMap.map_update_smul]
      have hupd3 : Function.update ![a', b] 0 a' = ![a', b] := by
        ext i
        fin_cases i <;> simp
      rw [hupd3]
    rwa [hstep1, hstep2] at hgen
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (actionSubmodule A) x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (actionSubmodule A) y
  simp [hmkQ]

private lemma nontrivial_coinvariants_of_surj_card_four
    {A k : Type*} [CommRing A] [Field k] [Fintype k]
    (φ : A →+* k) (hφ : Function.Surjective φ) (hk : Fintype.card k = 4) :
    Nontrivial (coinvariants A) := by
  have : CharP k 2 := by
    have hchar_dvd : ringChar k ∣ 4 := by
      rw [← hk]
      have hcard_zero : (Fintype.card k : k) = 0 := by
        simp
      exact (ringChar.spec k (Fintype.card k)).mp hcard_zero
    have hprime_or_zero := CharP.char_is_prime_or_zero k (ringChar k)
    have hchar2 : ringChar k = 2 := by
      rcases hprime_or_zero with hprime | hzero
      · have hle : ringChar k ≤ 4 := Nat.le_of_dvd (by norm_num) hchar_dvd
        have hge : 2 ≤ ringChar k := hprime.two_le
        interval_cases h : ringChar k
        · rfl
        · norm_num at hchar_dvd
        · exact absurd hprime (by norm_num)
      · rw [hzero] at hchar_dvd
        norm_num at hchar_dvd
    rw [← hchar2]
    exact ringChar.charP k
  let : Algebra (ZMod 2) k := ZMod.algebra k 2
  have : Module.Finite (ZMod 2) k := Module.Finite.of_finite
  have hfinrank : Module.finrank (ZMod 2) k = 2 := by
    have hpow := FiniteField.pow_finrank_eq_card 2 k
    rw [hk] at hpow
    have hpow2 : 2 ^ Module.finrank (ZMod 2) k = 2 ^ 2 := by simpa using hpow
    exact Nat.pow_right_injective (by norm_num) hpow2
  let b : Module.Basis (Fin 2) (ZMod 2) k := Module.finBasisOfFinrankEq (ZMod 2) k hfinrank
  have hdet_mul : ∀ (c : k), c ≠ 0 → ∀ (v : Fin 2 → k), b.det (fun i => c * v i) = b.det v := by
    intro c hc
    let L : k ≃ₗ[ZMod 2] k :=
      { toFun := fun x => c * x
        map_add' := fun x y => mul_add c x y
        map_smul' := fun r x => by
          simp [Algebra.smul_def, mul_left_comm]
        invFun := fun x => c⁻¹ * x
        left_inv := fun x => by simp [← mul_assoc, inv_mul_cancel₀ hc]
        right_inv := fun x => by simp [← mul_assoc, mul_inv_cancel₀ hc] }
    let f : k [⋀^Fin 2]→ₗ[ZMod 2] ZMod 2 := b.det.compLinearMap L.toLinearMap
    have hfeq : f = f b • b.det := AlternatingMap.eq_smul_basis_det b f
    have hunit : IsUnit (f b) := by
      have hmap : (fun i => L (b i)) = ⇑(b.map L) := by
        ext i
        exact (b.map_apply L i).symm
      change IsUnit (b.det (fun i => L (b i)))
      rw [hmap]
      exact b.isUnit_det (b.map L)
    have hfb1 : f b = 1 := by simpa using hunit
    intro v
    have hv := congrArg (fun (g : k [⋀^Fin 2]→ₗ[ZMod 2] ZMod 2) => g v) hfeq
    simpa [f, L, hfb1] using hv
  let g : A [⋀^Fin 2]→ₗ[ℤ] ZMod 2 :=
    { toFun := fun v => b.det (fun i => φ (v i))
      map_update_add' := fun v i x y => by
        have hup : (fun j => φ (Function.update v i (x + y) j)) =
            Function.update (fun j => φ (v j)) i (φ x + φ y) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        have hup1 : (fun j => φ (Function.update v i x j)) =
            Function.update (fun j => φ (v j)) i (φ x) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        have hup2 : (fun j => φ (Function.update v i y j)) =
            Function.update (fun j => φ (v j)) i (φ y) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [hup, hup1, hup2, AlternatingMap.map_update_add]
      map_update_smul' := fun v i z x => by
        have hup : (fun j => φ (Function.update v i (z • x) j)) =
            Function.update (fun j => φ (v j)) i ((z : ZMod 2) • φ x) := by
          ext j
          by_cases hji : j = i
          · subst hji
            simp [Algebra.smul_def]
          · simp [hji]
        have hup1 : (fun j => φ (Function.update v i x j)) =
            Function.update (fun j => φ (v j)) i (φ x) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [hup, hup1, AlternatingMap.map_update_smul]
        simp [zsmul_eq_mul]
      map_eq_zero_of_eq' := fun v i j h hij => by
        exact b.det.map_eq_zero_of_eq (fun t => φ (v t)) (by simp [h]) hij }
  let F : ⋀[ℤ]^2 A →ₗ[ℤ] ZMod 2 := exteriorPower.alternatingMapLinearEquiv g
  have hF_apply : ∀ (v : Fin 2 → A), F (exteriorPower.ιMulti ℤ 2 v) = b.det (fun i => φ (v i)) := by
    intro v
    have h := exteriorPower.alternatingMapLinearEquiv_symm_apply F v
    have hsymm : exteriorPower.alternatingMapLinearEquiv.symm F = g :=
      LinearEquiv.symm_apply_apply _ g
    rw [hsymm] at h
    exact h.symm
  have hker : actionSubmodule A ≤ LinearMap.ker F := by
    rw [actionSubmodule, Submodule.span_le]
    rintro x ⟨u, a, b', rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hF_apply, hF_apply]
    have hu_ne : (φ (u : A)) ^ 2 ≠ 0 := by
      have hunit : IsUnit (φ (u : A)) := (Units.isUnit u).map φ
      exact pow_ne_zero 2 hunit.ne_zero
    have hvec : (fun i => φ (![(u : A) ^ 2 * a, (u : A) ^ 2 * b'] i)) =
        (fun i => (φ (u : A)) ^ 2 * φ (![a, b'] i)) := by
      ext i
      fin_cases i <;> simp [map_mul, map_pow]
    rw [hvec, hdet_mul _ hu_ne, sub_self]
  let Q : coinvariants A →ₗ[ℤ] ZMod 2 := Submodule.liftQ (actionSubmodule A) F hker
  obtain ⟨a0, ha0⟩ := hφ (b 0)
  obtain ⟨a1, ha1⟩ := hφ (b 1)
  have hQ_ne : Q (Submodule.Quotient.mk (exteriorPower.ιMulti ℤ 2 ![a0, a1])) ≠ 0 := by
    change F (exteriorPower.ιMulti ℤ 2 ![a0, a1]) ≠ 0
    rw [hF_apply]
    have hvec : (fun i => φ (![a0, a1] i)) = b := by
      ext i
      fin_cases i
      · simpa using ha0
      · simpa using ha1
    rw [hvec, b.det_self]
    exact one_ne_zero
  refine ⟨⟨Submodule.Quotient.mk (exteriorPower.ιMulti ℤ 2 ![a0, a1]), 0, ?_⟩⟩
  intro h0
  apply hQ_ne
  rw [h0, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_403921.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ _ h2 h3 h5
    exact subsingleton_coinvariants_of_char_ne A h2 h3 h5
  · intro A _ _ _ _ hcard
    exact nontrivial_coinvariants_of_surj_card_four (IsLocalRing.residue A)
      IsLocalRing.residue_surjective hcard
  · refine ⟨PowerSeries (GaloisField 2 2), inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · intro hfield
      have hX0 : (PowerSeries.X : PowerSeries (GaloisField 2 2)) ≠ 0 := PowerSeries.X_ne_zero
      obtain ⟨y, hy⟩ := hfield.mul_inv_cancel hX0
      have h0 : PowerSeries.constantCoeff (PowerSeries.X * y : PowerSeries (GaloisField 2 2)) =
          PowerSeries.constantCoeff (1 : PowerSeries (GaloisField 2 2)) :=
        congrArg PowerSeries.constantCoeff hy
      simp at h0
    · let : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
      have hcard : Fintype.card (GaloisField 2 2) = 4 := by
        rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
        norm_num
      exact nontrivial_coinvariants_of_surj_card_four PowerSeries.constantCoeff
        (fun x => ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩) hcard

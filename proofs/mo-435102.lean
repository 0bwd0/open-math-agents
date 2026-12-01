import OMAStatements.S_mo_435102
import Mathlib

open PowerSeries IsLocalRing

private lemma mem_maximalIdeal_sq_iff {k : Type*} [Field k] (f : k⟦X⟧) :
    f ∈ (maximalIdeal k⟦X⟧) ^ 2 ↔ ∃ g : k⟦X⟧, f = X ^ 2 * g := by
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact Iff.rfl

private lemma coeff_one_eq_zero_of_mem_sq {k : Type*} [Field k] {f : k⟦X⟧}
    (hf : f ∈ (maximalIdeal k⟦X⟧) ^ 2) : coeff 1 f = 0 := by
  rcases (mem_maximalIdeal_sq_iff f).mp hf with ⟨g, rfl⟩
  rw [PowerSeries.coeff_X_pow_mul' (n := 2) (d := 1) g]
  simp

private lemma eq_C_coeff_one_mul_X_add_sq {k : Type*} [Field k] {f : k⟦X⟧}
    (hf : f ∈ maximalIdeal k⟦X⟧) :
    ∃ g : k⟦X⟧, f = C (coeff 1 f) * X + X ^ 2 * g := by
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton] at hf
  rcases hf with ⟨h, rfl⟩
  have h1 : coeff 1 (X * h) = constantCoeff h := by
    rw [mul_comm, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff]
  have hsub : h - C (constantCoeff h) ∈ maximalIdeal k⟦X⟧ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton] at hsub
  rcases hsub with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  rw [h1]
  have hh : h = C (constantCoeff h) + X * g := eq_add_of_sub_eq' hg
  conv_lhs => rw [hh]
  ring

private lemma part1 :
    ∀ (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R],
      (∃ s : (maximalIdeal R).Cotangent →ₗ[R] maximalIdeal R,
        ∀ v, (maximalIdeal R).toCotangent (s v) = v) ↔ IsField R := by
  intro R _ _ _ _
  let m := maximalIdeal R
  constructor
  · rintro ⟨s, hs⟩
    by_cases hm : m = ⊥
    · exact { exists_pair_ne := exists_pair_ne R
              mul_comm := mul_comm
              mul_inv_cancel := fun {a} ha => by
                have ha' : a ∉ m := by
                  rw [hm]
                  exact ha
                exact (IsLocalRing.notMem_maximalIdeal.mp ha').exists_right_inv }
    · have hsub : Subsingleton m.Cotangent := by
        obtain ⟨x, hx, hx0⟩ : ∃ x ∈ m, x ≠ 0 := by
          by_contra h
          push Not at h
          apply hm
          ext y
          simp only [Submodule.mem_bot]
          exact ⟨fun hy => h y hy, fun hy => hy.symm ▸ m.zero_mem⟩
        refine ⟨fun u v => ?_⟩
        have hzero : ∀ w : m.Cotangent, w = 0 := by
          intro w
          have hsmul : x • s w = 0 := by
            rw [← map_smul, Ideal.Cotangent.smul_eq_zero_of_mem hx, map_zero]
          have hmul : x * (s w : R) = 0 := congrArg Subtype.val hsmul
          have hsw : (s w : R) = 0 := (mul_eq_zero.mp hmul).resolve_left hx0
          have hsw' : s w = 0 := Subtype.ext hsw
          rw [← hs w, hsw', map_zero]
        rw [hzero u, hzero v]
      have hidem : m ^ 2 = m := by
        rw [sq]
        exact (Ideal.cotangent_subsingleton_iff m).mp hsub
      by_contra hF
      have hlt : m ^ 2 < m := (IsLocalRing.maximalIdeal_sq_lt_maximalIdeal (R := R)).mpr hF
      exact (ne_of_lt hlt) hidem
  · intro hF
    have hnotlt : ¬ (m ^ 2 < m) := by
      rw [IsLocalRing.maximalIdeal_sq_lt_maximalIdeal (R := R)]
      exact not_not.mpr hF
    have hle : m ^ 2 ≤ m := Ideal.pow_le_self (by decide)
    have heq : m ^ 2 = m := by
      by_contra hne
      exact hnotlt (lt_of_le_of_ne hle hne)
    have hsub : Subsingleton m.Cotangent :=
      (Ideal.cotangent_subsingleton_iff m).mpr (by
        change m * m = m
        rw [← sq]
        exact heq)
    exact ⟨0, fun v => Subsingleton.elim _ _⟩

private lemma part2 :
    ∀ (k : Type*) [Field k],
      let m := maximalIdeal k⟦X⟧
      ¬ ∃ s : m.Cotangent → m,
        (∀ v, m.toCotangent (s v) = v) ∧
        ∀ (e : k⟦X⟧ ≃ₐ[k] k⟦X⟧) (x y : m),
          (y : k⟦X⟧) = e (x : k⟦X⟧) →
          e (s (m.toCotangent x) : k⟦X⟧) = (s (m.toCotangent y) : k⟦X⟧) := by
  intro k _
  dsimp only
  rintro ⟨s, hs_sec, hs_eq⟩
  let m := maximalIdeal k⟦X⟧
  have h1mX : IsUnit (1 - X : k⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have h1pX : IsUnit (1 + X : k⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  obtain ⟨u, hu⟩ := h1mX.exists_right_inv
  obtain ⟨v, hv⟩ := h1pX.exists_right_inv
  let a : k⟦X⟧ := X * u
  let b : k⟦X⟧ := X * v
  have ha0 : constantCoeff a = 0 := by simp [a]
  have hb0 : constantCoeff b = 0 := by simp [b]
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha0
  have hb : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero' hb0
  have ha_mul : a * (1 - X) = X := by
    calc a * (1 - X) = X * ((1 - X) * u) := by ring
    _ = X * 1 := by rw [hu]
    _ = X := mul_one X
  have hb_mul : b * (1 + X) = X := by
    calc b * (1 + X) = X * ((1 + X) * v) := by ring
    _ = X * 1 := by rw [hv]
    _ = X := mul_one X
  have hba : PowerSeries.subst b a = X := by
    have h1 := congrArg (PowerSeries.substAlgHom hb) ha_mul
    simp only [map_mul, map_sub, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at h1
    have h2 : (1 - b) * (1 + X) = 1 := by
      calc (1 - b) * (1 + X) = (1 + X) - b * (1 + X) := by ring
      _ = (1 + X) - X := by rw [hb_mul]
      _ = 1 := by ring
    calc PowerSeries.subst b a
        = PowerSeries.subst b a * ((1 - b) * (1 + X)) := by rw [h2, mul_one]
      _ = (PowerSeries.subst b a * (1 - b)) * (1 + X) := by ring
      _ = b * (1 + X) := by rw [h1]
      _ = X := hb_mul
  have hab : PowerSeries.subst a b = X := by
    have h1 := congrArg (PowerSeries.substAlgHom ha) hb_mul
    simp only [map_mul, map_add, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at h1
    have h2 : (1 + a) * (1 - X) = 1 := by
      calc (1 + a) * (1 - X) = (1 - X) + a * (1 - X) := by ring
      _ = (1 - X) + X := by rw [ha_mul]
      _ = 1 := by ring
    calc PowerSeries.subst a b
        = PowerSeries.subst a b * ((1 + a) * (1 - X)) := by rw [h2, mul_one]
      _ = (PowerSeries.subst a b * (1 + a)) * (1 - X) := by ring
      _ = a * (1 - X) := by rw [h1]
      _ = X := ha_mul
  let φ : k⟦X⟧ ≃ₐ[k] k⟦X⟧ :=
    AlgEquiv.ofAlgHom (PowerSeries.substAlgHom ha) (PowerSeries.substAlgHom hb)
      (AlgHom.ext fun f => by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, PowerSeries.coe_substAlgHom]
        rw [PowerSeries.subst_comp_subst_apply hb ha f, hab, PowerSeries.X_subst])
      (AlgHom.ext fun f => by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, PowerSeries.coe_substAlgHom]
        rw [PowerSeries.subst_comp_subst_apply ha hb f, hba, PowerSeries.X_subst])
  have hφX : φ X = a := PowerSeries.substAlgHom_X ha
  have hX_mem : (X : k⟦X⟧) ∈ m := by
    dsimp only [m]
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.subset_span rfl
  have ha_mem : a ∈ m := by
    dsimp only [m]
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton]
    exact ⟨u, rfl⟩
  let xX : m := ⟨X, hX_mem⟩
  let xa : m := ⟨a, ha_mem⟩
  have hcot_eq : m.toCotangent xa = m.toCotangent xX := by
    rw [Ideal.toCotangent_eq, mem_maximalIdeal_sq_iff]
    refine ⟨u, ?_⟩
    have hu1 : u - 1 = X * u := by linear_combination hu
    calc (xa : k⟦X⟧) - (xX : k⟦X⟧) = X * (u - 1) := by simp [xa, xX, a]; ring
      _ = X * (X * u) := by rw [hu1]
      _ = X ^ 2 * u := by ring
  let y : m := s (m.toCotangent xX)
  have hφy : φ (y : k⟦X⟧) = (y : k⟦X⟧) := by
    have h1 := hs_eq φ xX xa hφX.symm
    rw [hcot_eq] at h1
    exact h1
  have hy_sub : (y : k⟦X⟧) - X ∈ m ^ 2 := by
    change (y : k⟦X⟧) - (xX : k⟦X⟧) ∈ m ^ 2
    exact (Ideal.toCotangent_eq m).mp (hs_sec (m.toCotangent xX))
  rcases (mem_maximalIdeal_sq_iff ((y : k⟦X⟧) - X)).mp hy_sub with ⟨g, hg⟩
  have hy_eq : (y : k⟦X⟧) = X + X ^ 2 * g := eq_add_of_sub_eq' hg
  have hcu : constantCoeff u = 1 := by
    have h := congrArg constantCoeff hu
    simp at h
    exact h
  have hca1 : coeff 1 a = 1 := by
    change coeff 1 (X * u) = 1
    rw [mul_comm, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff]
    exact hcu
  have hca2 : coeff 2 a = 1 := by
    have h1 : coeff 2 (a * (1 - X)) = 0 := by
      rw [ha_mul, PowerSeries.coeff_X]
      simp
    have h2 : a * (1 - X) = a - a * X := by ring
    rw [h2, map_sub, PowerSeries.coeff_succ_mul_X, hca1] at h1
    exact sub_eq_zero.mp h1
  have hcφg : constantCoeff (φ g) = constantCoeff g := by
    have hsub : g - C (constantCoeff g) ∈ maximalIdeal k⟦X⟧ := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
      simp
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton] at hsub
    rcases hsub with ⟨h, hh⟩
    have hg' : g = C (constantCoeff g) + X * h := eq_add_of_sub_eq' hh
    have hφg : φ g = C (constantCoeff g) + a * φ h := by
      conv_lhs => rw [hg']
      rw [map_add, map_mul, hφX]
      have hC : φ (C (constantCoeff g)) = C (constantCoeff g) :=
        φ.commutes (constantCoeff g)
      rw [hC]
    rw [hφg, map_add, map_mul, ha0, zero_mul, add_zero, PowerSeries.constantCoeff_C]
  have hc2_y : coeff 2 (y : k⟦X⟧) = constantCoeff g := by
    rw [hy_eq, map_add, PowerSeries.coeff_X]
    have hX2 : coeff 2 (X ^ 2 * g) = constantCoeff g := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simpa using (PowerSeries.coeff_X_pow_mul g 2 0)
    simp [hX2]
  have hc2_φy : coeff 2 (φ (y : k⟦X⟧)) = 1 + constantCoeff g := by
    have hφy_eq : φ (y : k⟦X⟧) = a + X ^ 2 * (u ^ 2 * φ g) := by
      conv_lhs => rw [hy_eq]
      rw [map_add, map_mul, map_pow, hφX]
      change a + (X * u) ^ 2 * φ g = a + X ^ 2 * (u ^ 2 * φ g)
      ring
    rw [hφy_eq, map_add, hca2]
    have hX2 : coeff 2 (X ^ 2 * (u ^ 2 * φ g)) = coeff 0 (u ^ 2 * φ g) :=
      PowerSeries.coeff_X_pow_mul (u ^ 2 * φ g) 2 0
    rw [hX2, PowerSeries.coeff_zero_eq_constantCoeff]
    simp [hcu, hcφg]
  have hcontra : constantCoeff g = 1 + constantCoeff g :=
    calc constantCoeff g = coeff 2 (y : k⟦X⟧) := hc2_y.symm
      _ = coeff 2 (φ (y : k⟦X⟧)) := by rw [hφy]
      _ = 1 + constantCoeff g := hc2_φy
  have h := congrArg (· - constantCoeff g) hcontra
  simp at h

private lemma part3 :
    ∀ (k : Type*) [Field k],
      let m := maximalIdeal k⟦X⟧
      ∃ s : m.Cotangent →ₗ[k] m,
        (∀ v, m.toCotangent (s v) = v) ∧
        ∀ (e : k⟦X⟧ ≃ₐ[k] k⟦X⟧) (c : k),
          e X = C c * X →
          ∀ (x y : m), (y : k⟦X⟧) = e (x : k⟦X⟧) →
          e (s (m.toCotangent x) : k⟦X⟧) = (s (m.toCotangent y) : k⟦X⟧) := by
  intro k _
  dsimp only
  let m := maximalIdeal k⟦X⟧
  let c1 : m.Cotangent → k := fun v =>
    coeff 1 ((Classical.choose (Ideal.toCotangent_surjective m v) : m) : k⟦X⟧)
  have hc1_toCotangent : ∀ x : m, c1 (m.toCotangent x) = coeff 1 (x : k⟦X⟧) := by
    intro x
    have hspec := Classical.choose_spec (Ideal.toCotangent_surjective m (m.toCotangent x))
    rw [Ideal.toCotangent_eq] at hspec
    have h0 := coeff_one_eq_zero_of_mem_sq hspec
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hmem : ∀ r : k, C r * X ∈ m := by
    intro r
    dsimp only [m]
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton]
    exact ⟨C r, mul_comm _ _⟩
  let s : m.Cotangent →ₗ[k] m :=
    { toFun := fun v => ⟨C (c1 v) * X, hmem (c1 v)⟩
      map_add' := fun u v => by
        obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective m u
        obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective m v
        apply Subtype.ext
        change C (c1 (m.toCotangent x + m.toCotangent y)) * X =
          C (c1 (m.toCotangent x)) * X + C (c1 (m.toCotangent y)) * X
        rw [← map_add, hc1_toCotangent, hc1_toCotangent, hc1_toCotangent]
        change C (coeff 1 ((x : k⟦X⟧) + (y : k⟦X⟧))) * X = _
        rw [map_add, map_add, add_mul]
      map_smul' := fun r v => by
        obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective m v
        apply Subtype.ext
        have hsmul : r • m.toCotangent x = m.toCotangent (r • x) :=
          ((m.toCotangent.restrictScalars k).map_smul r x).symm
        simp only [RingHom.id_apply]
        change C (c1 (r • m.toCotangent x)) * X = ((r • (⟨C (c1 (m.toCotangent x)) * X, hmem _⟩ : m) : m) : k⟦X⟧)
        rw [hsmul, hc1_toCotangent, hc1_toCotangent]
        have hxsmul : ((r • x : m) : k⟦X⟧) = C r * (x : k⟦X⟧) := by
          rw [Submodule.coe_smul_of_tower, Algebra.smul_def]
          rfl
        have hrhs : ((r • (⟨C (coeff 1 (x : k⟦X⟧)) * X, hmem _⟩ : m) : m) : k⟦X⟧) =
            C r * (C (coeff 1 (x : k⟦X⟧)) * X) := by
          rw [Submodule.coe_smul_of_tower, Algebra.smul_def]
          rfl
        rw [hxsmul, hrhs, PowerSeries.coeff_C_mul, map_mul, mul_assoc] }
  refine ⟨s, ?_, ?_⟩
  · intro v
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective m v
    rw [Ideal.toCotangent_eq]
    change C (c1 (m.toCotangent x)) * X - (x : k⟦X⟧) ∈ m ^ 2
    rw [hc1_toCotangent]
    rcases eq_C_coeff_one_mul_X_add_sq x.2 with ⟨g, hg⟩
    rw [mem_maximalIdeal_sq_iff]
    refine ⟨-g, ?_⟩
    linear_combination -hg
  · intro e c he x y hy
    change e (C (c1 (m.toCotangent x)) * X) = C (c1 (m.toCotangent y)) * X
    rw [hc1_toCotangent, hc1_toCotangent]
    rcases eq_C_coeff_one_mul_X_add_sq x.2 with ⟨g, hg⟩
    have hC1 : e (C (coeff 1 (x : k⟦X⟧))) = C (coeff 1 (x : k⟦X⟧)) :=
      e.commutes (coeff 1 (x : k⟦X⟧))
    have hey : (y : k⟦X⟧) = C (coeff 1 (x : k⟦X⟧) * c) * X + X ^ 2 * (C (c ^ 2) * e g) := by
      rw [hy]
      conv_lhs => rw [hg]
      rw [map_add, map_mul, map_mul, map_pow, he, hC1, map_mul, map_pow]
      ring
    have hcy : coeff 1 (y : k⟦X⟧) = coeff 1 (x : k⟦X⟧) * c := by
      have hX2 : coeff 1 (X ^ 2 * (C (c ^ 2) * e g)) = 0 :=
        coeff_one_eq_zero_of_mem_sq ((mem_maximalIdeal_sq_iff _).mpr ⟨_, rfl⟩)
      rw [hey, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, hX2]
      simp
    rw [hcy, map_mul, he, hC1, map_mul]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_435102.main :=
  ⟨part1, part2, part3⟩

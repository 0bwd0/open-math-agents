import OMAStatements.S_mo_42568
import Mathlib

open OMA.S_mo_42568

private lemma center_isVonNeumannRegular {R : Type*} [Ring R] (hR : IsVonNeumannRegular R)
    (z : Subring.center R) : ∃ t : Subring.center R, z * t * z = z := by
  obtain ⟨s, hs⟩ := hR z.1
  have hz : ∀ g : R, g * z.1 = z.1 * g := Subring.mem_center_iff.mp z.2
  have he_mem : z.1 * s ∈ Subring.center R := by
    rw [Subring.mem_center_iff]
    intro g
    have h1 : g * (z.1 * s) = (z.1 * s) * g * (z.1 * s) := by
      calc g * (z.1 * s) = (g * z.1) * s := by rw [mul_assoc]
        _ = (z.1 * g) * s := by rw [hz g]
        _ = (z.1 * s * z.1) * g * s := by rw [hs]
        _ = (z.1 * s) * (z.1 * g) * s := by simp only [mul_assoc]
        _ = (z.1 * s) * (g * z.1) * s := by rw [← hz g]
        _ = (z.1 * s) * g * (z.1 * s) := by simp only [mul_assoc]
    have h2 : (z.1 * s) * g = (z.1 * s) * g * (z.1 * s) := by
      calc (z.1 * s) * g = (s * z.1) * g := by rw [← hz s]
        _ = s * (z.1 * g) := by rw [mul_assoc]
        _ = s * (g * z.1) := by rw [← hz g]
        _ = s * (g * (z.1 * s * z.1)) := by rw [hs]
        _ = (s * g * z.1) * (s * z.1) := by simp only [mul_assoc]
        _ = (s * (z.1 * g)) * (z.1 * s) := by rw [mul_assoc s g z.1, hz g, hz s]
        _ = (z.1 * s) * g * (z.1 * s) := by rw [← mul_assoc s z.1 g, hz s]
    exact h1.trans h2.symm
  have he : ∀ g : R, g * (z.1 * s) = (z.1 * s) * g := Subring.mem_center_iff.mp he_mem
  have hzt : z.1 * (z.1 * s * s) = z.1 * s := by
    calc z.1 * (z.1 * s * s) = (z.1 * (z.1 * s)) * s := by simp only [mul_assoc]
      _ = (z.1 * (s * z.1)) * s := by rw [← hz s]
      _ = (z.1 * s * z.1) * s := by simp only [mul_assoc]
      _ = z.1 * s := by rw [hs]
  have htz : (z.1 * s * s) * z.1 = z.1 * s := by
    calc (z.1 * s * s) * z.1 = z.1 * s * (s * z.1) := by simp only [mul_assoc]
      _ = z.1 * s * (z.1 * s) := by rw [hz s]
      _ = (z.1 * s * z.1) * s := by simp only [mul_assoc]
      _ = z.1 * s := by rw [hs]
  have het : (z.1 * s) * (z.1 * s * s) = z.1 * s * s := by
    calc (z.1 * s) * (z.1 * s * s) = (z.1 * s * z.1) * s * s := by simp only [mul_assoc]
      _ = z.1 * s * s := by rw [hs]
  have ht_mem : z.1 * s * s ∈ Subring.center R := by
    rw [Subring.mem_center_iff]
    intro g
    calc g * (z.1 * s * s) = g * ((z.1 * s) * (z.1 * s * s)) := by rw [het]
      _ = (g * (z.1 * s)) * (z.1 * s * s) := by simp only [mul_assoc]
      _ = ((z.1 * s) * g) * (z.1 * s * s) := by rw [he g]
      _ = ((z.1 * s * s) * z.1) * g * (z.1 * s * s) := by rw [htz]
      _ = (z.1 * s * s) * (z.1 * g) * (z.1 * s * s) := by simp only [mul_assoc]
      _ = (z.1 * s * s) * (g * z.1) * (z.1 * s * s) := by rw [← hz g]
      _ = (z.1 * s * s) * g * (z.1 * (z.1 * s * s)) := by simp only [mul_assoc]
      _ = (z.1 * s * s) * g * (z.1 * s) := by rw [hzt]
      _ = (z.1 * s * s) * (g * (z.1 * s)) := by rw [mul_assoc]
      _ = (z.1 * s * s) * ((z.1 * s) * g) := by rw [he g]
      _ = ((z.1 * s * s) * (z.1 * s)) * g := by rw [← mul_assoc]
      _ = ((z.1 * s) * (z.1 * s * s)) * g := by rw [he (z.1 * s * s)]
      _ = (z.1 * s * s) * g := by rw [het]
  refine ⟨⟨z.1 * s * s, ht_mem⟩, ?_⟩
  apply Subtype.ext
  change z.1 * (z.1 * s * s) * z.1 = z.1
  rw [hzt, hs]

private lemma prod_isVonNeumannRegular {F S : Type*} [Field F] [Ring S]
    (hS : IsVonNeumannRegular S) : IsVonNeumannRegular (F × S) := by
  rintro ⟨a, b⟩
  obtain ⟨s, hs⟩ := hS b
  refine ⟨(a⁻¹, s), ?_⟩
  ext
  · by_cases ha : a = 0 <;> simp [ha]
  · exact hs

theorem OMA.solution : type_of% @OMA.S_mo_42568.main := by
  constructor
  · intro R _ M _ hR
    constructor
    · intro x
      induction x using OreLocalization.ind with
      | _ r s =>
        rcases s.2 with ⟨c, hcM, hc⟩
        change (c : R) = (s : R) at hc
        obtain ⟨t, ht⟩ := center_isVonNeumannRegular hR c
        have hct_not_mem : c * t ∉ M := by
          intro hct
          have h1 : c * t * c ∈ M := M.mul_mem_right c hct
          rw [ht] at h1
          exact hcM h1
        have hu_mem : ((c * t : Subring.center R) : R) ∈ centralCompl R M :=
          ⟨c * t, hct_not_mem, rfl⟩
        refine ⟨(t : R) * r, ?_⟩
        change ((t : R) * r) /ₒ (1 : centralCompl R M) = r /ₒ s
        rw [OreLocalization.oreDiv_eq_iff]
        refine ⟨⟨((c * t : Subring.center R) : R), hu_mem⟩, (s : R), ?_, ?_⟩
        · change ((c * t : Subring.center R) : R) * r = (s : R) * ((t : R) * r)
          rw [Subring.coe_mul, hc, mul_assoc]
        · change ((c * t : Subring.center R) : R) * (s : R) = (s : R) * 1
          rw [mul_one, ← hc, ← Subring.coe_mul, ht]
    · intro r
      constructor
      · intro hr
        rw [← OreLocalization.zero_oreDiv (1 : centralCompl R M)] at hr
        change r /ₒ (1 : centralCompl R M) = (0 : R) /ₒ (1 : centralCompl R M) at hr
        rw [OreLocalization.oreDiv_eq_iff] at hr
        rcases hr with ⟨u, v, huv, hvu⟩
        have hv : v = (u : R) := by
          simpa using hvu.symm
        have hur : (u : R) * r = 0 := by
          simpa [hv] using huv.symm
        rcases u.2 with ⟨c, hcM, hc⟩
        change (c : R) = (u : R) at hc
        obtain ⟨t, ht⟩ := center_isVonNeumannRegular hR c
        have hct_not_mem : c * t ∉ M := by
          intro hct
          have h1 : c * t * c ∈ M := M.mul_mem_right c hct
          rw [ht] at h1
          exact hcM h1
        have hprod : (c * t) * (1 - c * t) = 0 := by
          calc (c * t) * (1 - c * t) = c * t - (c * t * c) * t := by ring
            _ = c * t - c * t := by rw [ht]
            _ = 0 := sub_self _
        have h1_sub_mem : 1 - c * t ∈ M := by
          have h0 : (c * t) * (1 - c * t) ∈ M := by rw [hprod]; exact M.zero_mem
          exact (Ideal.IsPrime.mem_or_mem inferInstance h0).resolve_left hct_not_mem
        refine ⟨1 - c * t, h1_sub_mem, ?_⟩
        have hcr : (c : R) * r = 0 := by rwa [hc]
        calc ((1 - c * t : Subring.center R) : R) * r
            = (1 - (c : R) * (t : R)) * r := by simp
          _ = r - ((t : R) * (c : R)) * r := by
                rw [sub_mul, one_mul, (Subring.mem_center_iff.mp c.2) (t : R)]
          _ = r - (t : R) * ((c : R) * r) := by rw [mul_assoc]
          _ = r := by rw [hcr, mul_zero, sub_zero]
      · rintro ⟨m, hmM, hmr⟩
        have h1m_not_mem : 1 - m ∉ M := by
          intro h1m
          have h1 : (1 : Subring.center R) ∈ M := by
            have := M.add_mem h1m hmM
            simpa using this
          exact (Ideal.IsMaximal.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem M h1 isUnit_one)
        have hu_mem : ((1 - m : Subring.center R) : R) ∈ centralCompl R M :=
          ⟨1 - m, h1m_not_mem, rfl⟩
        rw [← OreLocalization.zero_oreDiv (1 : centralCompl R M)]
        change r /ₒ (1 : centralCompl R M) = (0 : R) /ₒ (1 : centralCompl R M)
        rw [OreLocalization.oreDiv_eq_iff]
        refine ⟨⟨((1 - m : Subring.center R) : R), hu_mem⟩, ((1 - m : Subring.center R) : R), ?_, rfl⟩
        change ((1 - m : Subring.center R) : R) * 0 = ((1 - m : Subring.center R) : R) * r
        rw [mul_zero]
        symm
        calc ((1 - m : Subring.center R) : R) * r
            = (1 - (m : R)) * r := by simp
          _ = r - (m : R) * r := by rw [sub_mul, one_mul]
          _ = 0 := by rw [hmr, sub_self]
  · intro F _ S _ hS
    refine ⟨prod_isVonNeumannRegular hS, ?_⟩
    let π : Subring.center (F × S) →+* F :=
      (RingHom.fst F S).comp (Subring.center (F × S)).subtype
    have hπ_surj : Function.Surjective π := by
      intro a
      have ha_mem : (a, (0 : S)) ∈ Subring.center (F × S) := by
        rw [Subring.mem_center_iff]
        rintro ⟨x, y⟩
        ext
        · exact mul_comm x a
        · simp
      exact ⟨⟨(a, 0), ha_mem⟩, rfl⟩
    let M : Ideal (Subring.center (F × S)) := RingHom.ker π
    have hM_max : M.IsMaximal := RingHom.ker_isMaximal_of_surjective π hπ_surj
    refine ⟨M, hM_max, ?_⟩
    have hs_ne_zero : ∀ s : centralCompl (F × S) M, s.1.1 ≠ 0 := by
      intro s h0
      rcases s.2 with ⟨c, hcM, hc⟩
      change (c : F × S) = (s : F × S) at hc
      apply hcM
      change π c = 0
      change c.1.1 = 0
      rw [hc]
      exact h0
    let fS : centralCompl (F × S) M →* Units F :=
      { toFun := fun s => Units.mk0 s.1.1 (hs_ne_zero s)
        map_one' := by ext; rfl
        map_mul' := fun s₁ s₂ => by ext; rfl }
    let φ : OreLocalization (centralCompl (F × S) M) (F × S) →+* F :=
      OreLocalization.universalHom (RingHom.fst F S) fS (fun _ => rfl)
    have hφ_surj : Function.Surjective φ := by
      intro a
      refine ⟨OreLocalization.numeratorRingHom (S := centralCompl (F × S) M) (a, 0), ?_⟩
      exact OreLocalization.universalHom_commutes (f := RingHom.fst F S) (fS := fS) (hf := fun _ => rfl)
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using OreLocalization.ind with
      | _ r s =>
        have hx' : (((fS s)⁻¹ : Units F) : F) * r.1 = 0 := by
          rw [← hx]
          exact (OreLocalization.universalHom_apply (f := RingHom.fst F S) (fS := fS)
            (hf := fun _ => rfl)).symm
        have hr1 : r.1 = 0 := by
          have hunit : IsUnit (((fS s)⁻¹ : Units F) : F) := Units.isUnit _
          exact (hunit.mul_right_eq_zero).mp hx'
        have hu_mem : ((s.1.1 : F), (0 : S)) ∈ centralCompl (F × S) M := by
          have hc_mem : ((s.1.1 : F), (0 : S)) ∈ Subring.center (F × S) := by
            rw [Subring.mem_center_iff]
            rintro ⟨a, b⟩
            ext
            · exact mul_comm a s.1.1
            · simp
          refine ⟨⟨((s.1.1 : F), (0 : S)), hc_mem⟩, ?_, rfl⟩
          intro hmem
          exact hs_ne_zero s hmem
        rw [← OreLocalization.zero_oreDiv (1 : centralCompl (F × S) M)]
        rw [OreLocalization.oreDiv_eq_iff]
        refine ⟨⟨((s.1.1 : F), (0 : S)), hu_mem⟩, ((1 : F), (0 : S)), ?_, ?_⟩
        · change ((s.1.1 : F), (0 : S)) * (0 : F × S) = ((1 : F), (0 : S)) * r
          ext
          · simp [hr1]
          · simp
        · change ((s.1.1 : F), (0 : S)) * (1 : F × S) = ((1 : F), (0 : S)) * (s : F × S)
          ext <;> simp
    exact (RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).toMulEquiv.isField (Field.toIsField F)

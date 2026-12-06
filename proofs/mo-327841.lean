import OMAStatements.S_mo_327841
import Mathlib

namespace OMA.P327841
open scoped MonoidAlgebra
open OMA.S_mo_327841

variable {G : Type*} [Group G] [Finite G] (H : Subgroup G) (r : G ⧸ H → G)

def secEquiv (hr : ∀ q, (r q : G ⧸ H) = q) : (G ⧸ H) × H ≃ G where
  toFun p := r p.1 * p.2
  invFun g := ((g : G ⧸ H), ⟨(r (g : G ⧸ H))⁻¹ * g, by
    rw [← QuotientGroup.eq, hr]⟩)
  left_inv p := by
    obtain ⟨q, h⟩ := p
    have hq : ((r q * h : G) : G ⧸ H) = q := by
      rw [QuotientGroup.mk_mul_of_mem _ h.2, hr]
    ext
    · exact hq
    · simp [hq]
  right_inv g := by simp

noncomputable def Sg : ℂ[G] := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite H
  exact ∑ g : G, ∑ h : H, MonoidAlgebra.single (g * h * g⁻¹) (1 : ℂ)

lemma cA_eq (hr : ∀ q, (r q : G ⧸ H) = q) :
    cosetAverage H r = ((Nat.card H : ℂ)⁻¹ * (Nat.card H : ℂ)⁻¹) • Sg H := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite H
  letI := Fintype.ofFinite (G ⧸ H)
  unfold cosetAverage Sg
  rw [← (secEquiv H r hr).sum_comp, Fintype.sum_prod_type]
  have inner : ∀ (q : G ⧸ H) (h0 : H),
      ∑ h : H, MonoidAlgebra.single (secEquiv H r hr (q, h0) * h * (secEquiv H r hr (q, h0))⁻¹)
        (1 : ℂ) = ∑ h : H, MonoidAlgebra.single (r q * h * (r q)⁻¹) 1 := by
    intro q h0
    conv_rhs => rw [← (MulAut.conj h0).toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp [secEquiv, mul_assoc]
  simp_rw [inner, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card]
  rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp

lemma Sg_comm (k : G) :
    MonoidAlgebra.single k (1 : ℂ) * Sg H = Sg H * MonoidAlgebra.single k 1 := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite H
  unfold Sg
  simp_rw [Finset.mul_sum, Finset.sum_mul, MonoidAlgebra.single_mul_single, one_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun g => ?_
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [mul_assoc]

end OMA.P327841

open scoped MonoidAlgebra in
open OMA.P327841 OMA.S_mo_327841 in
theorem OMA.solution : type_of% @OMA.S_mo_327841.main := by
  intro G V _ _ _ _ _ ρ _ H r hr
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite H
  set T := ρ.asAlgebraHom (cosetAverage H r) with hTdef
  have hcomm : ∀ (g : G) (v : V), T (ρ g v) = ρ g (T v) := by
    intro g v
    have hc : cosetAverage H r * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single g 1 * cosetAverage H r := by
      rw [cA_eq H r hr, smul_mul_assoc, mul_smul_comm, Sg_comm]
    have := congrArg (fun x => ρ.asAlgebraHom x v) hc
    simpa [map_mul, Representation.asAlgebraHom_single_one] using this
  let f := T.intertwiningMap_of_isIntertwiningMap ρ ρ hcomm
  obtain ⟨c0, hc0⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 f
  have hT : T = c0 • (1 : Module.End ℂ V) := by
    ext v
    have := congrArg (fun F : Representation.IntertwiningMap ρ ρ => F v) hc0
    simp only [Representation.IntertwiningMap.algebraMap_apply] at this
    rw [LinearMap.smul_apply, Module.End.one_apply]
    exact this.symm
  set χ : ℂ := ∑ h : H, LinearMap.trace ℂ V (ρ h) with hχ
  have htr1 : ∀ (g : G) (h : H), LinearMap.trace ℂ V (ρ (g * h * g⁻¹)) = LinearMap.trace ℂ V (ρ h) := by
    intro g h
    rw [ρ.map_mul, ρ.map_mul, mul_assoc, LinearMap.trace_mul_comm, mul_assoc, ← ρ.map_mul,
      inv_mul_cancel, ρ.map_one, mul_one]
  have htrT : LinearMap.trace ℂ V T =
      (Nat.card H : ℂ)⁻¹ * (Nat.card H : ℂ)⁻¹ * (Nat.card G : ℂ) * χ := by
    rw [hTdef, cA_eq H r hr, map_smul, map_smul, Sg]
    simp only [map_sum, Representation.asAlgebraHom_single_one, htr1, Finset.sum_const,
      Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul, smul_eq_mul]
    ring
  have hinv : (Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) : ℂ) =
      (Nat.card H : ℂ)⁻¹ * χ := by
    have hcard : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    letI : Invertible (Fintype.card H : ℂ) := invertibleOfNonzero hcard
    rw [← (Representation.isProj_averageMap (ρ.comp H.subtype)).trace]
    simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum,
      Representation.asAlgebraHom_of, smul_eq_mul, invOf_eq_inv, Fintype.card_eq_nat_card]
    rfl
  have hntriv : Nontrivial V := by
    have h1 := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
    exact IsSimpleModule.nontrivial (ℂ[G]) ρ.asModule
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have htrT2 : LinearMap.trace ℂ V T = c0 * Module.finrank ℂ V := by
    rw [hT, map_smul, LinearMap.trace_one, smul_eq_mul]
  have hG : (Nat.card G : ℂ) = (H.index : ℂ) * (Nat.card H : ℂ) := by
    rw [← Nat.cast_mul, H.index_mul_card]
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hT, hinv]
  congr 1
  rw [htrT, hG] at htrT2
  rw [eq_div_iff hdim, ← htrT2]
  field_simp

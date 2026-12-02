import OMAStatements.S_mo_352373
import Mathlib

namespace OMA.W278

variable {G U : Type*} [Group G] [Fintype G] [AddCommGroup U] [Module ℂ U]

noncomputable def avg (R : Representation ℂ G U) : U →ₗ[ℂ] U :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, R g

theorem avg_apply (R : Representation ℂ G U) (x : U) :
    avg R x = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, R g x := by
  simp [avg, LinearMap.sum_apply]

theorem avg_mem (R : Representation ℂ G U) (x : U) : avg R x ∈ R.invariants := by
  intro h
  rw [avg_apply, map_smul, map_sum]
  congr 1
  exact Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective h) _ _
    (fun g => by rw [map_mul, Module.End.mul_apply])

theorem avg_comp (R : Representation ℂ G U) (g : G) (x : U) : avg R (R g x) = avg R x := by
  rw [avg_apply, avg_apply]
  congr 1
  exact Fintype.sum_bijective (· * g) (Group.mulRight_bijective g) _ _
    (fun h => by rw [map_mul, Module.End.mul_apply])

theorem avg_id (R : Representation ℂ G U) (x : U) (hx : x ∈ R.invariants) : avg R x = x := by
  rw [avg_apply]
  have : ∀ g, R g x = x := hx
  simp only [this, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by simp), one_smul]

noncomputable def proj (R : Representation ℂ G U) : U →ₗ[ℂ] R.invariants :=
  LinearMap.codRestrict R.invariants (avg R) (avg_mem R)

theorem uniq (R : Representation ℂ G U) (q : U →ₗ[ℂ] R.invariants)
    (h1 : ∀ x : R.invariants, q x = x) (h2 : ∀ g x, q (R g x) = q x) : q = proj R := by
  ext x
  have e1 : q (avg R x) = ⟨avg R x, avg_mem R x⟩ := h1 ⟨_, _⟩
  have e2 : q (avg R x) = q x := by
    rw [avg_apply, map_smul, map_sum]
    simp only [h2, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by simp), one_smul]
  rw [← e2, e1]
  rfl

theorem trace_proj [FiniteDimensional ℂ U] (R : Representation ℂ G U) (T : U →ₗ[ℂ] U) :
    LinearMap.trace ℂ R.invariants ((proj R).comp (T.comp R.invariants.subtype)) =
      ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, LinearMap.trace ℂ U ((R g).comp T) := by
  rw [show (proj R).comp (T.comp R.invariants.subtype) = ((proj R).comp T).comp R.invariants.subtype
    from rfl, LinearMap.trace_comp_comm' (R.invariants.subtype) ((proj R).comp T)]
  have : R.invariants.subtype ∘ₗ ((proj R).comp T) = avg R ∘ₗ T := by
    ext x; rfl
  rw [this, avg, LinearMap.smul_comp, map_smul, smul_eq_mul, ← map_sum (LinearMap.trace ℂ U)]
  congr 2
  ext x
  simp [LinearMap.sum_apply]

end OMA.W278

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_352373.main := by
  intro m n h V W _ _ _ _ _ _ ρ η _ _ R
  refine ⟨OMA.W278.proj R, ⟨fun x => ?_, fun i j x => ?_, fun σ τ => ?_⟩, ?_⟩
  · exact Subtype.ext (OMA.W278.avg_id R x x.2)
  · exact Subtype.ext (OMA.W278.avg_comp R _ x)
  · rw [OMA.W278.trace_proj, Fintype.card_perm, Fintype.card_fin, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [R, Representation.character, MonoidHom.comp_apply, Representation.tprod_apply,
      map_mul]
    rw [← TensorProduct.map_comp, LinearMap.trace_tensorProduct']
    rfl
  · rintro q ⟨h1, h2, _⟩
    apply OMA.W278.uniq R q h1
    intro g
    induction g using Equiv.Perm.swap_induction_on with
    | one => intro x; simp
    | swap_mul f a b _ ih =>
      intro x
      rw [map_mul, Module.End.mul_apply, h2, ih]

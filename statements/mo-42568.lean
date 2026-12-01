import Mathlib

/-!
# localization at central maximal ideals
[Source](https://mathoverflow.net/questions/42568)

For a von Neumann regular ring `R` and a maximal ideal `M` of its center `Z(R)`,
the localization map `R → R_M` is surjective with kernel `M R = { r ∈ R | ∃ m ∈ M, m * r = r }`
(so `R_M ≃+* R / M R`). Conversely, even under the von Neumann regular hypothesis,
no global restriction beyond having such a field quotient holds: for any field `F`
and any von Neumann regular ring `S`, the product `F × S` is von Neumann regular
and has a maximal ideal `M` of its center with `(F × S)_M` a commutative field.
-/

namespace OMA.S_mo_42568

/-- A ring `R` is von Neumann regular if every `r : R` satisfies `r = r * s * r` for some `s`. -/
def IsVonNeumannRegular (R : Type*) [Ring R] : Prop :=
  ∀ r : R, ∃ s : R, r * s * r = r

/-- The central multiplicative set `Z(R) \ M` viewed as a submonoid of `R`. -/
def centralCompl (R : Type*) [Ring R] (M : Ideal (Subring.center R)) [M.IsPrime] : Submonoid R :=
  M.primeCompl.map (Subring.center R).subtype.toMonoidHom

/-- Any central submonoid of a ring satisfies the Ore condition. -/
instance centralOreSet (R : Type*) [Ring R] (M : Ideal (Subring.center R)) [M.IsPrime] :
    OreLocalization.OreSet (centralCompl R M) where
  ore_right_cancel r₁ r₂ s h := by
    rcases s.2 with ⟨c, _, hc⟩
    refine ⟨s, ?_⟩
    have hcomm : ∀ g : R, g * (s : R) = (s : R) * g := by
      intro g
      rw [← hc]
      exact (Subring.mem_center_iff.mp c.2) g
    rw [← hcomm r₁, ← hcomm r₂, h]
  oreNum r _ := r
  oreDenom _ s := s
  ore_eq r s := by
    rcases s.2 with ⟨c, _, hc⟩
    rw [← hc]
    exact ((Subring.mem_center_iff.mp c.2) r).symm

theorem main :
    (∀ (R : Type) [Ring R] (M : Ideal (Subring.center R)) [M.IsMaximal],
      IsVonNeumannRegular R →
      Function.Surjective (OreLocalization.numeratorRingHom (S := centralCompl R M)) ∧
      (∀ r : R, OreLocalization.numeratorRingHom (S := centralCompl R M) r = 0 ↔
        ∃ m : Subring.center R, m ∈ M ∧ (m : R) * r = r)) ∧
    (∀ (F : Type) [Field F] (S : Type) [Ring S],
      IsVonNeumannRegular S →
      IsVonNeumannRegular (F × S) ∧
      ∃ (M : Ideal (Subring.center (F × S))) (_ : M.IsMaximal),
        IsField (OreLocalization (centralCompl (F × S) M) (F × S))) := by
  sorry

end OMA.S_mo_42568

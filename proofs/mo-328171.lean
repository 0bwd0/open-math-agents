import OMAStatements.S_mo_328171
import Mathlib

namespace W328171

open OMA.S_mo_328171

universe u

variable {G : Type u} [Group G]

theorem central (l : G) (hl : l ∈ absCenter G) (g : G) : g * l = l * g := by
  have h := hl (MulAut.conj g)
  rw [MulAut.conj_apply] at h
  calc g * l = g * l * g⁻¹ * g := by group
    _ = l * g := by rw [h]

theorem conj_mem (h : G) : MulAut.conj h ∈ centVar G := by
  intro β hβ
  ext g
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply]
  have hl := hβ h
  have hc := central _ hl (β g)
  rw [map_mul, map_mul, map_inv]
  have e1 : h * β g * h⁻¹ = h * (β g * (h⁻¹ * β h)) * (β h)⁻¹ := by group
  rw [e1, hc]
  group

theorem conj_aut_mem (φ α : MulAut G) (hα : α ∈ centVar G) : φ * α * φ⁻¹ ∈ centVar G := by
  intro β hβ
  have hβ' : φ⁻¹ * β * φ ∈ absCentralAut G := by
    intro g
    have h1 := hβ (φ g)
    have h2 := h1 φ⁻¹
    have e : g⁻¹ * (φ⁻¹ * β * φ) g = φ⁻¹ ((φ g)⁻¹ * β (φ g)) := by
      rw [map_mul, map_inv, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self]
    rw [e, h2]
    exact h1
  have h := hα _ hβ'
  calc φ * α * φ⁻¹ * β = φ * (α * (φ⁻¹ * β * φ)) * φ⁻¹ := by group
    _ = φ * ((φ⁻¹ * β * φ) * α) * φ⁻¹ := by rw [h]
    _ = β * (φ * α * φ⁻¹) := by group

end W328171

theorem OMA.solution : type_of% @OMA.S_mo_328171.main := by
  intro G _
  refine ⟨?_, ?_⟩
  · rw [Subgroup.characteristic_iff_map_le]
    intro φ
    unfold OMA.S_mo_328171.E
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨z, ⟨g, α, hα, rfl⟩, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨φ g, φ * α * φ⁻¹, W328171.conj_aut_mem φ α hα, ?_⟩
    show φ (g⁻¹ * α g) = (φ g)⁻¹ * (φ * α * φ⁻¹) (φ g)
    rw [map_mul, map_inv, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self]
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g₁, g₂, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨g₁⁻¹, MulAut.conj g₂, W328171.conj_mem g₂, ?_⟩
    rw [MulAut.conj_apply, commutatorElement_def]
    group

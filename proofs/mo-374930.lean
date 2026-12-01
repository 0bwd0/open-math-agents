import OMAStatements.S_mo_374930
import Mathlib

open OMA.S_mo_374930
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_374930.main := by
  intro G A B C _ _ _ _ _ _ _ _ _ _ _ _ _ α β γ i p hi hp hinj hex hsur hunit hclosed
  refine ⟨fun x y h => Subtype.ext (hinj h), ?_, ?_⟩
  · rintro b ⟨K, hc, hK⟩
    constructor
    · intro hb
      have hm : b ∈ LinearMap.range i := hex.symm ▸ (show b ∈ LinearMap.ker p from hb)
      obtain ⟨a, rfl⟩ := hm
      exact ⟨a, ⟨K, hc, fun g hg => hinj ((hi g a).trans (hK g hg))⟩, rfl⟩
    · rintro ⟨a, _, rfl⟩
      have hm : i a ∈ LinearMap.range i := ⟨a, rfl⟩
      rwa [hex] at hm
  · rintro c ⟨K, hc, hK⟩
    obtain ⟨v, hv⟩ := hsur c
    let N := LinearMap.ker p
    letI : CompleteSpace N := hclosed.completeSpace_coe
    obtain ⟨u, hu, z, hz, huv⟩ := Submodule.exists_add_mem_mem_orthogonal (K := N) v
    have hu0 : p u = 0 := hu
    have hzc : p z = c := by simpa [huv, hu0] using hv
    refine ⟨z, ⟨K, hc, ?_⟩, hzc⟩
    intro g hg
    have hor : β g z ∈ Nᗮ := by
      apply (Submodule.mem_orthogonal' N _).2
      intro w hw
      have hw0 : p w = 0 := hw
      have hw' : β g⁻¹ w ∈ N := by
        change p _ = 0
        rw [hp, hw0, map_zero]
      have he : β g (β g⁻¹ w) = w := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [← he, hunit]
      exact (Submodule.mem_orthogonal' N _).1 hz _ hw'
    have hk : β g z - z ∈ N := by
      change p _ = 0
      rw [map_sub, hp, hzc, hK g hg, sub_self]
    have hboth : β g z - z ∈ N ⊓ Nᗮ := ⟨hk, (Nᗮ).sub_mem hor hz⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hboth
    exact sub_eq_zero.mp hboth

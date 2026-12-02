import OMAStatements.S_mo_476736
import Mathlib

namespace OMA.W253

open OMA.S_mo_476736
open scoped LinearAlgebra.Projectivization

theorem part_n (n p : ℕ) [Fact p.Prime] : C n p n = n := by
  have hsp : KSpanning n p n (Finset.univ.image (Pi.basisFun (ZMod p) (Fin n))) := by
    intro W hW
    have hWt : W = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hW, Module.finrank_fin_fun]
    refine ⟨Pi.basisFun (ZMod p) (Fin n), fun i => by simp, ?_⟩
    rw [hWt]
    exact (Pi.basisFun (ZMod p) (Fin n)).span_eq
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨_, hsp, ?_⟩
    rw [Finset.card_image_of_injective _ (Pi.basisFun (ZMod p) (Fin n)).injective]
    simp
  · refine le_csInf ⟨_, _, hsp, rfl⟩ ?_
    rintro c ⟨S, hS, rfl⟩
    obtain ⟨v, hvS, hv⟩ := hS ⊤ (by rw [finrank_top, Module.finrank_fin_fun])
    have h1 : Submodule.span (ZMod p) (S : Set (Fin n → ZMod p)) = ⊤ := by
      rw [eq_top_iff, ← hv]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact hvS i
    have h2 := finrank_span_finset_le_card (R := ZMod p) S
    rw [Set.finrank, h1, finrank_top, Module.finrank_fin_fun] at h2
    exact h2

theorem part_1 (n p : ℕ) [Fact p.Prime] : C n p 1 = (p ^ n - 1) / (p - 1) := by
  have hcard : Nat.card (ℙ (ZMod p) (Fin n → ZMod p)) = (p ^ n - 1) / (p - 1) := by
    rw [Projectivization.card'']
    simp
  rw [← hcard]
  classical
  let _ : Fintype (ℙ (ZMod p) (Fin n → ZMod p)) := Fintype.ofFinite _
  have hsp : KSpanning n p 1
      (Finset.univ.image (fun x : ℙ (ZMod p) (Fin n → ZMod p) => x.rep)) := by
    intro W hW
    refine ⟨fun _ => (Projectivization.mk'' W hW).rep, fun i => by simp, ?_⟩
    rw [Set.range_const, ← Projectivization.submodule_eq, Projectivization.submodule_mk'']
  have hinj : Function.Injective (fun x : ℙ (ZMod p) (Fin n → ZMod p) => x.rep) := by
    intro x y h
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep y]
    simp only at h
    simp only [h]
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨_, hsp, ?_⟩
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]
  · refine le_csInf ⟨_, _, hsp, rfl⟩ ?_
    rintro c ⟨S, hS, rfl⟩
    have hc : ∀ x : ℙ (ZMod p) (Fin n → ZMod p), ∃ w ∈ S,
        Submodule.span (ZMod p) {w} = x.submodule := by
      intro x
      obtain ⟨v, hvS, hv⟩ := hS x.submodule x.finrank_submodule
      refine ⟨v 0, hvS 0, ?_⟩
      rw [← hv, Set.range_unique]
      rfl
    choose g hgS hg using hc
    let g' : ℙ (ZMod p) (Fin n → ZMod p) → S := fun x => ⟨g x, hgS x⟩
    have : Function.Injective g' := by
      intro x y h
      apply Projectivization.submodule_injective
      rw [← hg x, ← hg y]
      simp only [g', Subtype.mk.injEq] at h
      rw [h]
    have := Nat.card_le_card_of_injective g' this
    simpa using this

end OMA.W253

theorem OMA.solution : type_of% @OMA.S_mo_476736.main := by
  intro n p hp _
  have := Fact.mk hp
  exact ⟨OMA.W253.part_1 n p, OMA.W253.part_n n p⟩

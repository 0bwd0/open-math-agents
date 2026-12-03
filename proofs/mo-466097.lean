import OMAStatements.S_mo_466097
import Mathlib

namespace OMA.S_mo_466097

theorem solution_aux : type_of% @OMA.S_mo_466097.main := by
  intro p q m a b
  constructor
  · rintro ⟨c, d, ha, hb⟩
    refine ⟨c, fun hmem => ?_⟩
    let φ : (Fin q → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => ∑ j, v j * d j
        map_add' := fun v w => by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
    have hle : Submodule.span (ZMod 2) (Set.range (fun k => row (a k) c)) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact ha k
    have h0 : φ (row b c) = 0 := hle hmem
    change (∑ j, row b c j * d j) = 0 at h0
    rw [hb] at h0
    exact one_ne_zero h0
  · rintro ⟨c, hnotmem⟩
    let S : Submodule (ZMod 2) (Fin q → ZMod 2) :=
      Submodule.span (ZMod 2) (Set.range (fun k => row (a k) c))
    let v : Fin q → ZMod 2 := row b c
    let qv : (Fin q → ZMod 2) ⧸ S := Submodule.Quotient.mk v
    have hqv : qv ≠ 0 := by
      intro h0
      exact hnotmem ((Submodule.Quotient.mk_eq_zero S).mp h0)
    let B := Module.Basis.ofVectorSpace (ZMod 2) ((Fin q → ZMod 2) ⧸ S)
    have hex : ∃ i, B.repr qv i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hrepr : B.repr qv = 0 := by
        ext i
        exact hall i
      exact hqv (B.repr.injective (by rw [hrepr, map_zero]))
    obtain ⟨i, hi⟩ := hex
    let ψ : ((Fin q → ZMod 2) ⧸ S) →ₗ[ZMod 2] ZMod 2 := B.coord i
    have hψv : ψ qv = 1 := by
      have hne : ψ qv ≠ 0 := hi
      generalize ψ qv = z at hne ⊢
      fin_cases z
      · exact absurd rfl hne
      · rfl
    let φ : (Fin q → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ψ.comp S.mkQ
    let d : Fin q → ZMod 2 := fun j => φ (Pi.single j 1)
    have hφ_eq : ∀ w : Fin q → ZMod 2, φ w = ∑ j, w j * d j := fun w => by
      have hw : w = ∑ j : Fin q, w j • Pi.single j (1 : ZMod 2) := by
        ext k
        simp [Pi.single_apply]
      conv_lhs => rw [hw]
      simp [map_sum, map_smul, smul_eq_mul, d]
    refine ⟨c, d, ?_, ?_⟩
    · intro k
      rw [← hφ_eq]
      have hmem : row (a k) c ∈ S := Submodule.subset_span ⟨k, rfl⟩
      change ψ (S.mkQ (row (a k) c)) = 0
      rw [(Submodule.Quotient.mk_eq_zero S).mpr hmem, map_zero]
    · rw [← hφ_eq]
      exact hψv

end OMA.S_mo_466097

theorem OMA.solution : type_of% @OMA.S_mo_466097.main := OMA.S_mo_466097.solution_aux

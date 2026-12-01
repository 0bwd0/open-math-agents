import OMAStatements.S_mo_168909
import Mathlib
open scoped ContDiff BigOperators Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168909.main) := by
  intro h
  obtain ⟨k,g,a,_,ha⟩ := h (fun x j => x^j) (fun j => contDiff_id.pow j)
  let V := Submodule.span ℝ (Set.range g)
  have hmem (j : ℕ) : (fun x : ℝ => x^j) ∈ V := by
    have he : (fun x : ℝ => x^j) = ∑ i, a i j • g i := by
      ext x
      simpa [Finset.sum_apply, mul_comm] using ha x j
    rw [he]
    exact V.sum_mem fun i _ => V.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have hi : LinearIndependent ℝ (fun j : ℕ => fun x : ℝ => x^j) := by
    let L : ℝ[X] →ₗ[ℝ] (ℝ → ℝ) := LinearMap.pi fun x => (Polynomial.aeval x).toLinearMap
    have hL : Function.Injective L := fun p q hp => Polynomial.funext fun x => by simpa [L] using congrFun hp x
    have hh := (Polynomial.basisMonomials ℝ).linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hL)
    have he : L ∘ (Polynomial.basisMonomials ℝ) = (fun j : ℕ => fun x : ℝ => x^j) := by
      funext j x
      simp [Function.comp_def,L,Polynomial.coe_basisMonomials]
    rwa [he] at hh
  let v (j : ℕ) : V := ⟨_, hmem j⟩
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp V.subtype hi
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range g)
  have : Finite ℕ := hv.finite
  exact not_finite ℕ

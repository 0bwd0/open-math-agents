import OMAStatements.S_mo_358460
import Mathlib

open OMA.S_mo_358460 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_358460.main := by
  classical
  intro G n _ _ _ _ S _ hS _ ρ hρ
  let A := ∑ s ∈ S, ρ s
  have hA : A.IsHermitian := by
    change (∑ s ∈ S, ρ s).conjTranspose = _
    rw [Matrix.conjTranspose_sum]
    simp only [hρ]
    exact Finset.sum_nbij' (fun s : G => s⁻¹) (fun s : G => s⁻¹) hS hS (by simp) (by simp) (by simp)
  refine ⟨hA.eigenvectorBasis, fun j => S.card - hA.eigenvalues j, ?_, ?_⟩
  · intro j i x
    let v := (hA.eigenvectorBasis j).ofLp
    have he : A.mulVec v = (hA.eigenvalues j : ℂ) • v := by
      simpa [v, Complex.real_smul] using hA.mulVec_eigenvectorBasis j
    have hsum : (∑ s ∈ S, (ρ (x * s)).mulVec v) = (hA.eigenvalues j : ℂ) • (ρ x).mulVec v := by
      simp only [map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sum, ← Matrix.sum_mulVec]
      change (ρ x).mulVec (A.mulVec v) = _
      rw [he, Matrix.mulVec_smul]
    have hi := congrFun hsum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    change (S.card : ℂ) * (ρ x).mulVec v i - _ = _
    rw [hi]
    push_cast
    ring
  · intro f j i
    simp [OMA.S_mo_358460.fourier, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply]

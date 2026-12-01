import OMAStatements.S_mo_201108
import Mathlib

open OMA.S_mo_201108

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201108.main) := by
  intro h
  have hp : Polarized Complex.basisOneI := by
    refine ⟨fun x y => star x * y, ?_, ?_, ?_, ?_, ?_⟩
    · intros; ring
    · intro x c y; change star x * (c * y) = _; ring
    · intro x y; simp [mul_comm]
    · intro x hx
      change 0 < ((starRingEnd ℂ) x * x).re
      rw [mul_comm, Complex.mul_conj]
      exact Complex.normSq_pos.mpr hx
    · intro i j
      fin_cases i <;> fin_cases j
      · exact ⟨0, by norm_num [Complex.basisOneI]⟩
      · exact ⟨1, by norm_num [Complex.basisOneI]⟩
      · exact ⟨-1, by norm_num [Complex.basisOneI]⟩
      · exact ⟨0, by norm_num [Complex.basisOneI]⟩
  have hs : Function.Surjective (fun z : ℂ => z ^ 2) := by
    intro w
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
    exact ⟨z, hz⟩
  obtain ⟨a,b,hab⟩ := h ℂ 2 Complex.basisOneI hp (fun z => z^2) (differentiable_id.pow 2) (by
    intro l hl
    rw [hs.range_eq]
    exact Set.image_univ_of_surjective (fun w => ⟨w-l, sub_add_cancel w l⟩))
  have h0 := hab 0
  have h1 := hab 1
  have h2 := hab 2
  norm_num [smul_eq_mul] at h0 h1 h2
  have hc : (2 : ℂ) = 0 := by
    linear_combination h2 - 2*h1 + h0
  norm_num at hc

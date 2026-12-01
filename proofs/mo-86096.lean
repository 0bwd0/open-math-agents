import OMAStatements.S_mo_86096
import Mathlib

open OMA.S_mo_86096

private def tr (a : ℤ) : Mat := !![1, a; 0, 1]
private def d : Mat := !![1, 0; 0, 2]
private theorem tr_mem (N : ℕ) (a : ℤ) : Gamma N (tr a) := by
  simp [Gamma, tr, Matrix.det_fin_two]
private theorem d_mem (N : ℕ) : Delta N d := by
  norm_num [Delta, d, Matrix.det_fin_two]
private theorem intertwine (a : ℤ) : d * tr (a + a) = tr a * d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d, tr, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_86096.main := by
  intro N inst χ
  constructor
  · rintro ⟨f, _, hres, hconj⟩
    apply MonoidHom.ext
    intro x
    let a : ℤ := ((Multiplicative.toAdd x).val : ℤ)
    have ha : (a : ZMod N) = Multiplicative.toAdd x := by simp [a]
    have h := hconj d (tr (a+a)) (tr a) (d_mem N) (tr_mem N _) (tr_mem N _) (intertwine a)
    rw [hres _ (tr_mem N a)] at h
    change χ (Multiplicative.ofAdd (a : ZMod N)) = χ (Multiplicative.ofAdd ((a+a : ℤ) : ZMod N)) at h
    rw [Int.cast_add, ofAdd_add, map_mul, ha] at h
    change χ x = χ x * χ x at h
    exact (mul_left_cancel (show χ x * χ x = χ x * 1 by simpa using h.symm))
  · rintro rfl
    refine ⟨fun _ => 1, ?_, ?_, ?_⟩ <;> simp

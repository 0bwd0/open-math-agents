import OMAStatements.S_mo_292843
import Mathlib

open Matrix OMA.S_mo_292843

theorem OMA.solution : type_of% @OMA.S_mo_292843.main := by
  intro n hn K hK r hr t ht Y hY hev
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let c : ℝ := r * n
  have hc : 0 < c := mul_pos hr hn'
  have hd : t + c ≠ 0 := ne_of_gt (by positivity)
  have he : t^2 + c ≠ 0 := ne_of_gt (by positivity)
  have sym : K.transpose = K := by simpa [Matrix.IsHermitian] using hK.isHermitian
  have ps : (K.transpose * K).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self K
  have solve (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (x y : Fin n → ℝ)
      (h : (A + c • 1) *ᵥ x = y) : (A + c • 1)⁻¹ *ᵥ y = x := by
    have pd : (A + c • 1).PosDef := by
      rw [add_comm]; exact (Matrix.PosDef.one.smul hc).add_posSemidef hA
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp pd.isUnit), Matrix.one_mulVec]
  have ha : rkhs K r Y = (1 / (t + c)) • Y := by
    apply solve K hK
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, hev, smul_smul, smul_smul, ← add_smul]
    convert one_smul ℝ Y using 2
    field_simp <;> ring
  have hb : ridge K r Y = (t / (t^2 + c)) • Y := by
    apply solve _ ps
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, sym, hev, Matrix.mulVec_smul, hev]
    simp only [smul_smul, ← add_smul]
    congr 1
    field_simp <;> ring
  refine ⟨ha, hb, ?_⟩
  rw [ha,hb]
  constructor
  · intro h
    have hh : 1 / (t + c) = t / (t^2 + c) := by
      by_contra hne
      have hz : (1 / (t + c) - t / (t^2 + c)) • Y = 0 := by rw [sub_smul, h, sub_self]
      exact hY ((smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))
    have hc' : (t-1)*c = 0 := by field_simp [hd,he] at hh; nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc').resolve_right hc.ne')
  · rintro rfl; simp

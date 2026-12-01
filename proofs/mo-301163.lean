import OMAStatements.S_mo_301163
import Mathlib
open OMA.S_mo_301163 Filter Topology
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
private lemma rep (U : E ≃ₗᵢ[ℂ] E) (x : E) : ∀ z, delta U x z = ∑ i : Fin 2, dyad (![U x - x, x] i) (![(U x), U x - x] i) z := by
  intro z
  simp [Fin.sum_univ_two, delta, dyad, sub_smul, smul_sub]
private lemma upper (U : E ≃ₗᵢ[ℂ] E) (x : E) : nuclear (delta U x) ≤ 2 * ‖U x - x‖ * ‖x‖ := by
  apply csInf_le
  · use 0
    rintro _ ⟨n,v,w,h,rfl⟩
    positivity
  · refine ⟨2, _, _, rep U x, ?_⟩
    simp [Fin.sum_univ_two]; ring
private lemma lower (U : E ≃ₗᵢ[ℂ] E) (x z : E) (hz : ‖z‖ = 1) : ‖delta U x z‖ ≤ nuclear (delta U x) := by
  apply le_csInf
  · exact ⟨_,2,_,_,rep U x,rfl⟩
  · rintro _ ⟨n,v,w,h,rfl⟩
    rw [h]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    simp only [dyad,norm_smul]
    have H := norm_inner_le_norm (𝕜 := ℂ) (w i) z
    rw [hz,mul_one] at H
    simpa [mul_comm] using mul_le_mul_of_nonneg_right H (norm_nonneg (v i))
private lemma unitbound (U : E ≃ₗᵢ[ℂ] E) (a x : E) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (d : ℝ) (hd : 0 ≤ d) (H : ∀ v, nuclear (delta U v) ≤ d * ‖v‖ ^ 2) (A : ‖U a - a‖ ≤ d) : ‖U x - x‖ ≤ 9*d := by
  let z := U a
  have hz : ‖z‖ = 1 := by simp [z,ha]
  have B (v : E) := (lower U v z hz).trans (H v)
  have hs : ‖x+a‖ ≤ 2 := by linarith [norm_add_le x a]
  have B1 : ‖delta U (x+a) z‖ ≤ 4*d := (B _).trans (by nlinarith [mul_nonneg hd (show 0 ≤ 4 - ‖x+a‖^2 by nlinarith [norm_nonneg (x+a)])])
  have B2 := B x
  have B3 := B a
  rw [hx] at B2
  rw [ha] at B3
  have C : ‖delta U (x+a) z - delta U x z - delta U a z‖ ≤ 6*d := by
    have l := norm_sub_le (delta U (x+a) z - delta U x z) (delta U a z)
    have m := norm_sub_le (delta U (x+a) z) (delta U x z)
    linarith
  have eqn : U x - x = (delta U (x+a) z - delta U x z - delta U a z) + inner ℂ a (z-a) • x + inner ℂ x (z-a) • a - inner ℂ x a • (z-a) := by
    simp [delta,dyad,z,map_add,inner_add_left,inner_sub_right,add_smul,sub_smul,smul_add,smul_sub,U.inner_map_map,inner_self_eq_norm_sq_to_K,ha] <;> abel
  have err (v w : E) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : ‖inner ℂ v (z-a) • w‖ ≤ d := by
    rw [norm_smul, hw,mul_one]; exact (norm_inner_le_norm _ _).trans (by simpa [hv,z] using A)
  have last : ‖inner ℂ x a • (z-a)‖ ≤ d := by
    rw [norm_smul]; have k := norm_inner_le_norm (𝕜 := ℂ) x a
    rw [hx,ha,one_mul] at k
    exact (mul_le_mul_of_nonneg_right k (norm_nonneg _)).trans (by simpa [z] using A)
  rw [eqn]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add_left (norm_add_le _ _) _
    _ ≤ _ := add_le_add_left (add_le_add_left (norm_add_le _ _) _) _
    _ ≤ _ := by linarith [err a x ha hx,err x a hx ha]
theorem OMA.solution : type_of% @OMA.S_mo_301163.main := by
  intro E _ _ _ _ U _ _ cont
  constructor
  · intro h e he
    filter_upwards [h (e/2) (by positivity)] with t ht x
    exact (upper _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right (ht x) (norm_nonneg x)])
  · intro h e he
    obtain ⟨b,hb0⟩ := exists_ne (0:E)
    let a := (‖b‖⁻¹ : ℂ) • b
    have ha : ‖a‖ = 1 := by simp [a,norm_smul,norm_ne_zero_iff.mpr hb0]
    have c := (Metric.tendsto_nhds.mp (cont a)) (e/9) (by positivity)
    filter_upwards [h (e/9) (by positivity),c] with t ht hta x
    rw [dist_eq_norm] at hta
    by_cases hx : x = 0
    · simp [hx]
    let y := (‖x‖⁻¹ : ℂ) • x
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hy : ‖y‖ = 1 := by simp [y,norm_smul,hn]
    have hb := unitbound (U t) a y ha hy (e/9) (by positivity) ht hta.le
    have hyx : (‖x‖ : ℂ) • y = x := by simp [y,smul_smul,hn]
    have eqn : U t x - x = (‖x‖ : ℂ) • (U t y - y) := by rw [smul_sub,← (U t).map_smul,hyx]
    rw [eqn,norm_smul]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_norm]
    nlinarith [mul_le_mul_of_nonneg_left hb (norm_nonneg x)]

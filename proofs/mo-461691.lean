import OMAStatements.S_mo_461691
import Mathlib
open UniformSpace
open UniformSpace.Completion
theorem OMA.solution : type_of% @OMA.S_mo_461691.main := by
  intro V _ _ h
  suffices hs : Function.Surjective (fun v : V => (v : Completion V)) by
    exact (Completion.isUniformInducing_coe V).completeSpace_congr hs |>.mpr inferInstance
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector ℝ x hp.ne'
  let K : Set V := {v | ‖(v : Completion V) - x‖ ≤ 2 * (g v - ‖x‖)}
  have hc : IsClosed K := isClosed_le (by fun_prop) (by fun_prop)
  have hv : Convex ℝ K := by
    intro u hu v hv a b ha hb hab
    change ‖(u : Completion V) - x‖ ≤ 2 * (g u - ‖x‖) at hu
    change ‖(v : Completion V) - x‖ ≤ 2 * (g v - ‖x‖) at hv
    dsimp [K]
    change ‖((a • u + b • v : V) : Completion V) - x‖ ≤
      2 * (g ((a • u + b • v : V) : Completion V) - ‖x‖)
    simp only [Completion.coe_add, Completion.coe_smul]
    have he : (a • (u : Completion V) + b • (v : Completion V)) - x =
        a • ((u : Completion V)-x) + b • ((v : Completion V)-x) := by
      calc
        (a • (u : Completion V) + b • (v : Completion V)) - x =
            a • (u : Completion V) + b • (v : Completion V) - (a+b) • x := by rw [hab, one_smul]
        _ = a • ((u : Completion V)-x) + b • ((v : Completion V)-x) := by module
    rw [he]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
      map_add, map_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb,
      congrArg (· * ‖x‖) hab]
  have approx (e : ℝ) (he : 0 < e) : ∃ v ∈ K, ‖v‖ < (1+2*e)*‖x‖ := by
    let U : Set (Completion V) := {y | ‖y-x‖ < 2*(g y-‖x‖)} ∩ {y | ‖y‖ < (1+2*e)*‖x‖}
    have hopen : IsOpen U := (isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
    have hm : (1+e) • x ∈ U := by
      have heq : (1+e) • x - x = e • x := by rw [add_smul, one_smul]; abel
      constructor
      · change ‖(1+e) • x - x‖ < 2 * (g ((1+e) • x) - ‖x‖)
        rw [heq]
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos he,
          map_smul, smul_eq_mul, hgx, RCLike.ofReal_real_eq_id, id_eq]
        nlinarith [mul_pos he hp]
      · change ‖(1+e) • x‖ < (1+2*e)*‖x‖
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < 1+e by linarith),
          smul_eq_mul]
        nlinarith [mul_pos he hp]
    obtain ⟨v, hv⟩ := Completion.denseRange_coe.mem_nhds (hopen.mem_nhds hm)
    refine ⟨v, ?_, by simpa using hv.2⟩
    change ‖(v : Completion V) - x‖ ≤ 2 * (g v - ‖x‖)
    exact hv.1.le
  obtain ⟨w, hw, -⟩ := approx 1 one_pos
  obtain ⟨v, ⟨hv, hmin⟩, -⟩ := h K ⟨w, hw⟩ hv hc
  have hle : ‖v‖ ≤ ‖x‖ := by
    by_contra! hh
    obtain ⟨z, hz, hlt⟩ := approx ((‖v‖-‖x‖)/(4*‖x‖)) (by positivity)
    have heq : (1 + 2 * ((‖v‖ - ‖x‖)/(4*‖x‖))) * ‖x‖ = (‖v‖ + ‖x‖) / 2 := by
      field_simp [ne_of_gt hp]
      ring
    have hmz := hmin z hz
    rw [heq] at hlt
    nlinarith
  have hdiff : ‖(v : Completion V)-x‖ ≤ 0 := by
    change ‖(v : Completion V)-x‖ ≤ 2 * (g v - ‖x‖) at hv
    have hb := g.le_opNorm (v : Completion V)
    simp only [hg, one_mul, Completion.norm_coe, Real.norm_eq_abs] at hb
    nlinarith [le_abs_self (g (v : Completion V))]
  have hz : (v : Completion V)-x = 0 := norm_eq_zero.mp (le_antisymm hdiff (norm_nonneg _))
  exact ⟨v, sub_eq_zero.mp hz⟩

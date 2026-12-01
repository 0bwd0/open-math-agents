import OMAStatements.S_mo_306789
import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_306789.main := by
  intro Ω _ P _ n d _ _ X a b ε hab hε hm hi hid hb
  classical
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let m := fun j : Fin d => ∫ z, X 0 z j ∂P
  let Y := fun (j : Fin d) (i : Fin n) (ω : Ω) => X i ω j - m j
  let S := fun (j : Fin d) (ω : Ω) => ∑ i, Y j i ω
  let t : ℝ := n * ε / d
  let R := Real.exp (-(2 * n * ε^2) / ((d : ℝ)^2 * (b-a)^2))
  let E := fun j : Fin d => {ω : Ω | t ≤ S j ω} ∪ {ω : Ω | t ≤ - S j ω}
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htail (j : Fin d) : P.real (E j) ≤ 2 * R := by
    let c : ℝ≥0 := (‖b-a‖₊ / 2)^2
    have hs (i : Fin n) : HasSubgaussianMGF (Y j i) c P := by
      have he : (∫ z, X i z j ∂P) = m j := by
        dsimp [m]
        exact ((hid i).comp (measurable_pi_apply j)).integral_eq
      have h := hasSubgaussianMGF_of_mem_Icc
        ((measurable_pi_apply j).comp (hm i)).aemeasurable (hb i j)
      have h' : HasSubgaussianMGF
          (fun ω => X i ω j - ∫ z, X i z j ∂P) c P := by
        simpa [c, Function.comp_def] using h
      simpa [Y, he] using h'
    have hiy : iIndepFun (Y j) P := hi.comp (fun _ (x : Fin d → ℝ) => x j - m j)
      (fun _ => (measurable_pi_apply j).sub measurable_const)
    have hS := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hiy
      (fun i _ => hs i)
    have eqR : Real.exp (-t^2 / (2 * ((∑ _i : Fin n, c : ℝ≥0) : ℝ))) = R := by
      dsimp [R]; congr 1
      simp [c, t, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)]
      field_simp
      <;> ring
    have h1 : P.real {ω | t ≤ S j ω} ≤ R := eqR ▸ hS.measure_ge_le ht
    have h2 : P.real {ω | t ≤ - S j ω} ≤ R := eqR ▸ hS.neg.measure_ge_le ht
    exact (measureReal_union_le _ _).trans (by linarith)
  have hsub : {ω | ε ≤ ∑ j : Fin d, |(∑ i : Fin n, X i ω j) / n - m j|} ⊆ ⋃ j, E j := by
    intro ω hω
    change ε ≤ ∑ j : Fin d, |(∑ i : Fin n, X i ω j) / n - m j| at hω
    by_contra hh
    have hlt (j : Fin d) : |(∑ i : Fin n, X i ω j) / n - m j| < ε / d := by
      have hj : ω ∉ E j := fun hj => hh (mem_iUnion.mpr ⟨j,hj⟩)
      change ¬ (t ≤ S j ω ∨ t ≤ - S j ω) at hj
      have hs : |S j ω| < t := abs_lt.mpr
        ⟨by linarith [lt_of_not_ge (fun h => hj (Or.inr h))],
         by linarith [lt_of_not_ge (fun h => hj (Or.inl h))]⟩
      have hrewrite : (∑ i : Fin n, X i ω j) / n - m j = S j ω / n := by
        simp [S, Y, Finset.sum_sub_distrib]
        field_simp
        <;> ring
      rw [hrewrite, abs_div, abs_of_pos hn, div_lt_iff₀ hn]
      calc
        |S j ω| < t := hs
        _ = ε / d * n := by unfold t; ring
    have hsum := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
      (fun j _ => hlt j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have : (d : ℝ) * (ε / d) = ε := by field_simp
    linarith
  calc
    _ ≤ P.real (⋃ j, E j) := measureReal_mono hsub
    _ ≤ ∑ j, P.real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _j : Fin d, 2 * R := Finset.sum_le_sum (fun j _ => htail j)
    _ = _ := by simp [R]; ring

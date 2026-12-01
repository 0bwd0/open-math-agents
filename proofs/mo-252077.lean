import OMAStatements.S_mo_252077
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252077.main) := by
  intro h
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ => ℝ) 2))
  letI : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) 2) := by
    apply TopologicalSpace.isSeparable_univ_iff.mp
    have hs := ((Set.countable_range (b : ℕ → _)).isSeparable.span (R := ℝ)).closure
    rwa [← Submodule.topologicalClosure_coe, b.dense_span] at hs
  let A : ℝ → ℝ := fun z => if z = 0 then 1 else -1
  have hc := h (lp (fun _ : ℕ => ℝ) 2) b (fun _ => b 0) (fun z => A z • b 0) A (by
    intro z i
    rw [map_smul, lp.coeFn_smul]
    by_cases hz : z = 0 <;> simp [A, hz])
  obtain ⟨δ, hd, hh⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) 1 one_pos
  have hp : 0 < δ / 2 := by linarith
  have he := hh (x := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos hp]; linarith)
  norm_num [A, hp.ne', Real.dist_eq] at he

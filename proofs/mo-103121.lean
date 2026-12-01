import OMAStatements.S_mo_103121
import Mathlib
open Filter Topology Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_103121.main := by
  intro n hn A _ _ b f x T hT
  constructor
  · constructor
    · intro h v w
      conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
      conv_rhs => rw [← b.sum_repr v, ← b.sum_repr w]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, h]
    · intro h i j
      exact h _ _
  · constructor
    · intro h
      refine ⟨T 1, ?_⟩
      have he (u : A) : T (u - x) = (u - x) * T 1 := by simpa using h (u - x) 1
      simpa only [he] using (hasFDerivAt_iff_isLittleO.mp hT)
    · rintro ⟨a, ha⟩
      let R : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip a
      have hR : HasFDerivAt f R x := hasFDerivAt_iff_isLittleO.mpr ha
      have eq := hT.unique hR
      intro v w
      rw [eq]
      change (v * w) * a = v * (w * a)
      exact mul_assoc _ _ _

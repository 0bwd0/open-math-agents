import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2
import Mathlib

/-!
# Two independent points have a one-dimensional common annihilator

Step `Erdos101.erdos_101.R9.H2.R5.H2.R1.H1.R2.H2`:

```
∀ u v a b : Fin 3 → ℝ, v ≠ 0 → b ≠ 0 → (∀ t : ℝ, u ≠ t • v) → (∀ t : ℝ, a ≠ t • b) →
  ¬ ((a 0 * u 0 + a 1 * u 1 + a 2 * u 2 = 0) ∧ (a 0 * v 0 + a 1 * v 1 + a 2 * v 2 = 0) ∧
     (b 0 * u 0 + b 1 * u 1 + b 2 * u 2 = 0) ∧ (b 0 * v 0 + b 1 * v 1 + b 2 * v 2 = 0))
```

Read `a` and `b` as the linear functionals `φ_a w = ∑ i, a i * w i` and
`φ_b w = ∑ i, b i * w i` on the three-dimensional real vector space `V = Fin 3 → ℝ`.
The hypothesis `∀ t, a ≠ t • b` says exactly that `φ_a` and `φ_b` are linearly
independent (a proportionality `φ_a = c • φ_b` reads off at the coordinate vectors
`Pi.single i 1` and gives `a = c • b`).  Likewise `v ≠ 0` together with
`∀ t, u ≠ t • v` says that `u` and `v` are linearly independent, so
`W = span {u, v}` is two-dimensional.

The four equations say that both `u` and `v` are killed by both functionals, i.e. that
`φ_a, φ_b ∈ W.dualAnnihilator`, the dual annihilator of `W`.  Hence
`span {φ_a, φ_b} ≤ W.dualAnnihilator`, and `finrank (span {φ_a, φ_b}) = 2` because
`φ_a` and `φ_b` are independent.

On the other hand, `finrank W + finrank W.dualAnnihilator = finrank V = 3`, so
`finrank W.dualAnnihilator = 3 - 2 = 1`.  Monotonicity of `finrank` gives
`2 ≤ 1`, a contradiction.
-/

open scoped Classical
open Module

namespace MBimrose101

/-- The linear functional `w ↦ ∑ i, a i * w i` attached to a vector `a : Fin 3 → ℝ`. -/
noncomputable def dualOf (a : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin 3, a i • LinearMap.proj (φ := fun _ => ℝ) i

lemma dualOf_apply (a w : Fin 3 → ℝ) : dualOf a w = ∑ i : Fin 3, a i * w i := by
  simp [dualOf]

/-- The explicit form used in the statement of the step. -/
lemma dualOf_apply_eq (a w : Fin 3 → ℝ) :
    dualOf a w = a 0 * w 0 + a 1 * w 1 + a 2 * w 2 := by
  rw [dualOf_apply, Fin.sum_univ_three]

/-- Coordinates are read off by evaluating at the standard basis vectors. -/
lemma dualOf_single (a : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) :
    dualOf a (Pi.single i x) = a i * x := by
  rw [dualOf_apply, Fintype.sum_eq_single i, Pi.single_eq_same]
  rintro j hj
  rw [Pi.single_eq_of_ne hj, mul_zero]

lemma dualOf_injective : Function.Injective dualOf := by
  intro a b h
  funext i
  have h1 := congrArg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ => f (Pi.single i 1)) h
  simpa [dualOf_single] using h1

/-- A functional killing both `u` and `v` belongs to the dual annihilator of their span. -/
lemma mem_dualAnnihilator_span_pair {u v : Fin 3 → ℝ} {f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ}
    (hu : f u = 0) (hv : f v = 0) :
    f ∈ (Submodule.span ℝ (Set.range ![u, v])).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  intro x hx
  have hle : Set.range ![u, v] ⊆ (LinearMap.ker f : Set (Fin 3 → ℝ)) := by
    rintro y ⟨i, rfl⟩
    fin_cases i
    · simpa using hu
    · simpa using hv
  exact Submodule.span_le.mpr hle hx

end MBimrose101

open MBimrose101

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H2 := by
  rintro u v a b hv hb huv hab ⟨hau, hav, hbu, hbv⟩
  -- The two functionals vanish on `u` and on `v`.
  have hAu : dualOf a u = 0 := by rw [dualOf_apply_eq]; exact hau
  have hAv : dualOf a v = 0 := by rw [dualOf_apply_eq]; exact hav
  have hBu : dualOf b u = 0 := by rw [dualOf_apply_eq]; exact hbu
  have hBv : dualOf b v = 0 := by rw [dualOf_apply_eq]; exact hbv
  -- `u` and `v` are linearly independent.
  have huv_ind : LinearIndependent ℝ ![u, v] := by
    rw [linearIndependent_fin2]
    refine ⟨?_, ?_⟩
    · simpa using hv
    · intro c hc
      exact huv c (by simpa using hc.symm)
  -- `φ_a` and `φ_b` are linearly independent.
  have hAB_ind : LinearIndependent ℝ ![dualOf a, dualOf b] := by
    rw [linearIndependent_fin2]
    refine ⟨?_, ?_⟩
    · intro h0
      apply hb
      funext i
      have h1 : dualOf b (Pi.single i 1) = 0 := by
        have h2 := congrArg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ => f (Pi.single i 1)) h0
        simpa using h2
      simpa [dualOf_single] using h1
    · intro c hc
      apply hab c
      funext i
      have h := congrArg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ => f (Pi.single i 1)) hc
      simpa [dualOf_single] using h.symm
  -- The span of `u` and `v` is two-dimensional.
  have hW_fin : finrank ℝ (Submodule.span ℝ (Set.range ![u, v])) = 2 := by
    rw [finrank_span_eq_card huv_ind]
    simp
  -- Both functionals lie in its dual annihilator.
  have hA_ann : dualOf a ∈ (Submodule.span ℝ (Set.range ![u, v])).dualAnnihilator :=
    mem_dualAnnihilator_span_pair hAu hAv
  have hB_ann : dualOf b ∈ (Submodule.span ℝ (Set.range ![u, v])).dualAnnihilator :=
    mem_dualAnnihilator_span_pair hBu hBv
  have hspan_le : Submodule.span ℝ (Set.range ![dualOf a, dualOf b])
      ≤ (Submodule.span ℝ (Set.range ![u, v])).dualAnnihilator := by
    rw [Submodule.span_le]
    rintro f ⟨i, rfl⟩
    fin_cases i
    · exact hA_ann
    · exact hB_ann
  -- The span of the two functionals is two-dimensional.
  have hspan_fin : finrank ℝ (Submodule.span ℝ (Set.range ![dualOf a, dualOf b])) = 2 := by
    rw [finrank_span_eq_card hAB_ind]
    simp
  -- But the annihilator is one-dimensional.
  have hann : finrank ℝ (Submodule.span ℝ (Set.range ![u, v])).dualAnnihilator = 1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq
      (K := ℝ) (V := Fin 3 → ℝ) (W := Submodule.span ℝ (Set.range ![u, v]))
    rw [hW_fin, Module.finrank_fintype_fun_eq_card] at h
    simp at h
    omega
  have hle := Submodule.finrank_mono hspan_le
  rw [hspan_fin, hann] at hle
  omega

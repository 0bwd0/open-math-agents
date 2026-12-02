import OMAStatements.S_mo_504769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_504769.main := by
  intro G _ A B
  constructor
  · intro h
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    have hA : g ∈ A := (Subgroup.mem_inf.mp hg).1
    have hB : g ∈ B := (Subgroup.mem_inf.mp hg).2
    have := @h (⟨g, hA⟩, 1) (1, ⟨g, hB⟩) (by simp)
    have h1 := congrArg (fun p : A × B => (p.1 : G)) this
    simpa using h1
  · intro h p q hpq
    simp only at hpq
    have key : (q.1 : G)⁻¹ * p.1 = q.2 * (p.2 : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hpq]; group
    have hmem : (q.1 : G)⁻¹ * p.1 ∈ A ⊓ B := by
      refine Subgroup.mem_inf.mpr ⟨A.mul_mem (A.inv_mem q.1.2) p.1.2, ?_⟩
      rw [key]; exact B.mul_mem q.2.2 (B.inv_mem p.2.2)
    rw [h, Subgroup.mem_bot] at hmem
    have e1 : (p.1 : G) = q.1 := by
      rw [inv_mul_eq_one] at hmem; exact hmem.symm
    have e2 : (p.2 : G) = q.2 := by
      rw [e1] at hpq; exact mul_left_cancel hpq
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)


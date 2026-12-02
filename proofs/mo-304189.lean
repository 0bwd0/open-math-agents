import OMAStatements.S_mo_304189
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304189.main := by
  intro k _
  constructor
  · apply eq_top_iff.mpr
    rw [← RatFunc.adjoin_X]
    rw [IntermediateField.adjoin_simple_le_iff]
    set E := IntermediateField.adjoin k
        {(RatFunc.X ^ 6 + RatFunc.X ^ 2 : RatFunc k), (RatFunc.X ^ 3 : RatFunc k)}
    have h1 : (RatFunc.X ^ 6 + RatFunc.X ^ 2 : RatFunc k) ∈ E :=
      IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
    have h3 : (RatFunc.X ^ 3 : RatFunc k) ∈ E :=
      IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
    have h2 : (RatFunc.X ^ 2 : RatFunc k) ∈ E := by
      have := E.sub_mem h1 (E.mul_mem h3 h3)
      convert this using 1; ring
    have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    have := E.div_mem h3 h2
    convert this using 1
    field_simp
  · intro h
    let S : Subalgebra k (Polynomial k) :=
      { carrier := {p | p.coeff 1 = 0}
        mul_mem' := by
          intro a b ha hb
          change a.coeff 1 = 0 at ha
          change b.coeff 1 = 0 at hb
          change (a * b).coeff 1 = 0
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
          simp [ha, hb]
        add_mem' := by
          intro a b ha hb
          change a.coeff 1 = 0 at ha
          change b.coeff 1 = 0 at hb
          change (a + b).coeff 1 = 0
          simp [ha, hb]
        algebraMap_mem' := by
          intro r
          simp }
    have hle : Algebra.adjoin k
        {(Polynomial.X ^ 6 + Polynomial.X ^ 2 : Polynomial k), (Polynomial.X ^ 3 : Polynomial k)} ≤ S := by
      rw [Algebra.adjoin_le_iff]
      intro p hp
      rcases hp with rfl | rfl
      · show (Polynomial.X ^ 6 + Polynomial.X ^ 2 : Polynomial k).coeff 1 = 0
        simp [Polynomial.coeff_X_pow]
      · show (Polynomial.X ^ 3 : Polynomial k).coeff 1 = 0
        simp [Polynomial.coeff_X_pow]
    have hX : (Polynomial.X : Polynomial k) ∈ S := hle (h ▸ Algebra.mem_top)
    have : (Polynomial.X : Polynomial k).coeff 1 = 0 := hX
    simp at this

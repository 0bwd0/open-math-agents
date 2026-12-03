import OMAStatements.S_mo_348612
import Mathlib

open OMA.S_mo_348612

private lemma perm_fin3_cases (g : Equiv.Perm (Fin 3)) :
    g = 1 ∨ g = σ ∨ g = σ * σ ∨
      g = Equiv.swap 0 1 ∨ g = Equiv.swap 1 2 ∨ g = Equiv.swap 2 0 := by
  revert g
  decide

private lemma σ_comm_t : e σ * t = t * e σ := by
  have h1 : σ * Equiv.swap (0 : Fin 3) 1 = Equiv.swap 1 2 * σ := by decide
  have h2 : σ * Equiv.swap (1 : Fin 3) 2 = Equiv.swap 2 0 * σ := by decide
  have h3 : σ * Equiv.swap (2 : Fin 3) 0 = Equiv.swap 0 1 * σ := by decide
  simp only [t, e, mul_add, add_mul, MonoidAlgebra.single_mul_single, mul_one, h1, h2, h3]
  abel

private lemma σ_comm_pow2 : e σ * e (σ * σ) = e (σ * σ) * e σ := by
  have h : σ * (σ * σ) = (σ * σ) * σ := by decide
  simp only [e, MonoidAlgebra.single_mul_single, mul_one, h]

theorem OMA.solution : type_of% @OMA.S_mo_348612.main := by
  constructor
  · intro f
    constructor
    · intro hcomm
      have hconj : ∀ g : Equiv.Perm (Fin 3), f g = f (σ * g * σ⁻¹) := by
        intro g
        have hc := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) => x (σ * g)) hcomm
        have hl : (e σ * f) (σ * g) = f g := by
          simp only [e, MonoidAlgebra.single_mul_apply_aux (fun _ => by simp), one_mul]
          rw [← Finsupp.sum_single f]
          simp only [MonoidAlgebra.single_mul_single, mul_one, Finsupp.sum_apply,
            Finsupp.single_apply]
          rw [Finset.sum_eq_single g]
          · simp
          · intro b _ hb
            rw [if_neg]
            intro h
            exact hb (mul_left_cancel h.symm)
          · intro hg
            simp [Finsupp.notMem_support_iff.mp hg]
        have hr : (f * e σ) (σ * g) = f (σ * g * σ⁻¹) := by
          rw [← Finsupp.sum_single f]
          simp only [e, Finsupp.sum_mul, MonoidAlgebra.single_mul_single, mul_one,
            Finsupp.sum_apply, Finsupp.single_apply]
          rw [Finset.sum_eq_single (σ * g * σ⁻¹)]
          · simp [mul_assoc]
          · intro b _ hb
            rw [if_neg]
            intro h
            apply hb
            have h' : b * σ * σ⁻¹ = σ * g * σ⁻¹ := congrArg (· * σ⁻¹) h
            simpa [mul_assoc] using h'
          · intro hg
            simp [Finsupp.notMem_support_iff.mp hg]
        rw [hl, hr] at hc
        exact hc
      have h01 : σ * Equiv.swap (0 : Fin 3) 1 * σ⁻¹ = Equiv.swap 1 2 := by decide
      have h12 : σ * Equiv.swap (1 : Fin 3) 2 * σ⁻¹ = Equiv.swap 2 0 := by decide
      have hf12 : f (Equiv.swap 1 2) = f (Equiv.swap 0 1) := by
        rw [← h01]; exact (hconj (Equiv.swap 0 1)).symm
      have hf20 : f (Equiv.swap 2 0) = f (Equiv.swap 0 1) := by
        rw [← h12, ← hf12]; exact (hconj (Equiv.swap 1 2)).symm
      have hdecomp : f = f 1 • e 1 + f σ • e σ + f (σ * σ) • e (σ * σ) +
          f (Equiv.swap 0 1) • t := by
        ext g
        have hne : (1 : Equiv.Perm (Fin 3)) ≠ σ ∧ (1 : Equiv.Perm (Fin 3)) ≠ σ * σ ∧
            (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 ∧ (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 ∧
            (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 2 0 ∧
            σ ≠ σ * σ ∧ σ ≠ Equiv.swap 0 1 ∧ σ ≠ Equiv.swap 1 2 ∧ σ ≠ Equiv.swap 2 0 ∧
            σ * σ ≠ Equiv.swap 0 1 ∧ σ * σ ≠ Equiv.swap 1 2 ∧ σ * σ ≠ Equiv.swap 2 0 ∧
            Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2 ∧
            Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 2 0 ∧
            Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 2 0 := by decide
        rcases perm_fin3_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [e, t, MonoidAlgebra.single_apply, hne, Ne.symm, hf12, hf20]
      rw [hdecomp]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · intro hmem
      let C : Submodule ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
        { carrier := {f | e σ * f = f * e σ}
          add_mem' := fun ha hb => by
            change e σ * (_ + _) = (_ + _) * e σ
            rw [mul_add, add_mul, ha, hb]
          zero_mem' := by simp
          smul_mem' := fun c x hx => by
            change e σ * (c • x) = (c • x) * e σ
            rw [mul_smul_comm, smul_mul_assoc, hx] }
      have hsub : Submodule.span ℂ {e 1, e σ, e (σ * σ), t} ≤ C := by
        rw [Submodule.span_le]
        rintro x (rfl | rfl | rfl | rfl)
        · change e σ * e 1 = e 1 * e σ
          simp [e, MonoidAlgebra.single_mul_single]
        · rfl
        · exact σ_comm_pow2
        · exact σ_comm_t
      exact hsub hmem
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) => x 1) hc
    have h1 := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) => x σ) hc
    have h2 := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) => x (σ * σ)) hc
    have h3 := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) => x (Equiv.swap 0 1)) hc
    have hne : (1 : Equiv.Perm (Fin 3)) ≠ σ ∧ (1 : Equiv.Perm (Fin 3)) ≠ σ * σ ∧
        (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 ∧ (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 ∧
        (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 2 0 ∧
        σ ≠ σ * σ ∧ σ ≠ Equiv.swap 0 1 ∧ σ ≠ Equiv.swap 1 2 ∧ σ ≠ Equiv.swap 2 0 ∧
        σ * σ ≠ Equiv.swap 0 1 ∧ σ * σ ≠ Equiv.swap 1 2 ∧ σ * σ ≠ Equiv.swap 2 0 ∧
        Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2 ∧
        Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 2 0 ∧
        Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 2 0 := by decide
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul, e, t, MonoidAlgebra.single_apply,
      hne, Ne.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2 h3
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

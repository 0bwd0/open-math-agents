import OMAStatements.S_mo_404602
import Mathlib

open OMA.S_mo_404602
open scoped BigOperators

private theorem orth {n : ℕ} (u v : Word n) :
    (∑ j, sign (u j) * sign (v j) = 0) ↔ edge u v := by
  classical
  have h (j : Fin n) : sign (u j) * sign (v j) = 1 - 2 * (if u j ≠ v j then 1 else 0 : ℝ) := by
    cases hu : u j <;> cases hv : v j <;> norm_num [sign]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_eq_zero, edge]
  norm_cast
  exact eq_comm

private theorem strict_score {n : ℕ} [NeZero n] (t : ℝ) (w : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    t < score w B ↔ ∀ i, t < |∑ j, B i j * w j| := by
  classical
  simp [score, Finset.lt_inf'_iff]

theorem OMA.solution : type_of% @OMA.S_mo_404602.main := by
  classical
  intro n hn w A _
  constructor
  · intro optimal ⟨C, hc, hval, hed⟩
    let e := (C.equivFinOfCardEq hc).symm
    let B : Matrix (Fin n) (Fin n) ℝ := fun i j => sign ((e i).val j)
    have hb : Had B := by
      constructor
      · intro i j
        cases hbit : (e i).val j <;> simp [B, sign, hbit]
      · intro i l hil
        apply (orth _ _).2
        apply hed _ (e i).property _ (e l).property
        intro he
        exact hil (e.injective (Subtype.ext he))
    apply (not_lt_of_ge (optimal B hb))
    apply (strict_score _ _ _).2
    intro i
    exact hval _ (e i).property
  · intro h B hb
    by_contra! hlt
    let r (i : Fin n) : Word n := fun j => decide (B i j = 1)
    have hr (i j : Fin n) : sign (r i j) = B i j := by
      rcases hb.1 i j with h | h <;> norm_num [r, sign, h]
    have he (i l : Fin n) (h : i ≠ l) : edge (r i) (r l) := by
      apply (orth _ _).1
      simpa only [hr] using hb.2 i l h
    have inj : Function.Injective r := by
      intro i l eqr
      by_contra hil
      have hh := he i l hil
      simp [edge, eqr] at hh
      exact (NeZero.ne n) hh.symm
    apply h
    refine ⟨Finset.univ.image r, by simp [Finset.card_image_of_injective _ inj], ?_, ?_⟩
    · intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      simpa [rowValue, hr] using (strict_score _ _ _).1 hlt i
    · intro u hu v hv huv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hv
      exact he i l (fun h => huv (congrArg r h))

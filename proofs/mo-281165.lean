import OMAStatements.S_mo_281165
import Mathlib
open OMA.S_mo_281165
open scoped BigOperators
private lemma quad {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) :
    B.PosSemidef ↔ B.IsHermitian ∧ ∀ x : ι → ℝ, 0 ≤ ∑ i, ∑ j, x i * B i j * x j := by
  classical
  constructor
  · intro h
    refine ⟨h.1, fun x => ?_⟩
    have hh := h.2 (Finsupp.equivFunOnFinite.symm x)
    simpa [Finsupp.sum_fintype, star_trivial] using hh
  · rintro ⟨hs,h⟩
    refine ⟨hs, fun x => ?_⟩
    simpa [Finsupp.sum_fintype, star_trivial] using h x

theorem OMA.solution : type_of% @OMA.S_mo_281165.main := by
  intro n d hn hd A M hs hdiag hoff hc
  refine (quad A).2 ⟨hs, fun x => ?_⟩
  let u (i : Fin n) (k : Fin d) := x (i,k)
  let t (i : Fin n) := length (u i)
  have h := ((quad _).1 hc).2 t
  simp only [Matrix.of_apply] at h
  have h' : 0 ≤ ∑ i, ∑ j, form (fun k l => A (i,k) (j,l)) (u i) (u j) := by
    apply h.trans
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases e : i = j
    · subst j
      simpa [t, pow_two, mul_left_comm, mul_assoc, mul_comm] using hdiag i (u i)
    · simp only [if_neg e]
      have hh := (abs_le.mp (hoff i j e (u i) (u j))).1
      dsimp [t]
      linarith only [hh]
  rw [Fintype.sum_prod_type]
  simpa only [form, Fintype.sum_prod_type, u, Finset.sum_comm (s := (Finset.univ : Finset (Fin d))) (t := (Finset.univ : Finset (Fin n)))] using h'

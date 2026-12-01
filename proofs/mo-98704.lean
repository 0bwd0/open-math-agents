import OMAStatements.S_mo_98704
import Mathlib
open OMA.S_mo_98704
private abbrev D := Fin 2
private def v (i : D) : ℂ := if i = 0 then 1 else Complex.I
private noncomputable def u : Matrix.unitaryGroup D ℂ := ⟨Matrix.diagonal v, by
  rw [Matrix.mem_unitaryGroup_iff]; change Matrix.diagonal v * (Matrix.diagonal v).conjTranspose = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; fin_cases i <;> simp [v]⟩
private lemma formula (U : Matrix.unitaryGroup D ℂ) (a b : D → D) : avg 2 1 U a b = (U.val (a 0) (b 0) * star (U.val (a 1) (b 1)) + U.val (a 1) (b 1) * star (U.val (a 0) (b 0))) / 2 := by
  have h : (Finset.univ : Finset (Equiv.Perm D)) = {1, Equiv.swap 0 1} := by decide
  have hn : (1 : Equiv.Perm D) ≠ Equiv.swap 0 1 := by decide
  unfold avg; change (∑ p : Equiv.Perm D, ∏ i : D, if i.val < 1 then _ else _) / _ = _
  rw [h, Finset.sum_insert (by simpa using hn), Finset.sum_singleton]; norm_num [Fin.prod_univ_two, Nat.factorial]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_98704.main) := by
  intro h; obtain ⟨ρ, hr⟩ := h 2 1 (by decide) (by decide)
  have e := ρ.map_mul u u
  rw [hr, hr] at e
  have row (b : D → D) : avg 2 1 u id b = 0 := by
    rw [formula]; generalize b 0 = x; generalize b 1 = y
    fin_cases x <;> fin_cases y <;> simp [u, Matrix.diagonal_apply, v]
  have eq := congrArg (fun M : Matrix (D → D) (D → D) ℂ => M id id) e
  change avg 2 1 (u*u) id id = (avg 2 1 u * avg 2 1 u) id id at eq
  rw [Matrix.mul_apply] at eq
  simp only [row, zero_mul, Finset.sum_const_zero] at eq
  rw [formula] at eq
  change ((Matrix.diagonal v * Matrix.diagonal v) 0 0 * star ((Matrix.diagonal v * Matrix.diagonal v) 1 1) + (Matrix.diagonal v * Matrix.diagonal v) 1 1 * star ((Matrix.diagonal v * Matrix.diagonal v) 0 0)) / 2 = 0 at eq
  norm_num [Matrix.diagonal_mul_diagonal, v] at eq

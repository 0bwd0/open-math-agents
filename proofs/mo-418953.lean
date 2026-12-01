import OMAStatements.S_mo_418953
import Mathlib
open OMA.S_mo_418953
private def shift (c : ℕ) : Lattice ≃ Lattice where
  toFun j := fun k => j k + if k = 0 then (c : ℤ) else 0
  invFun j := fun k => j k - if k = 0 then (c : ℤ) else 0
  left_inv j := by ext; simp
  right_inv j := by ext; simp

private lemma hp : 0 < (2 : ENNReal).toReal := by norm_num
private noncomputable def pull (e : Lattice ≃ Lattice) (f : H) : H :=
  ⟨fun i => f (e i), (memℓp_gen_iff hp).2 (e.summable_iff.2 ((memℓp_gen_iff hp).1 f.property))⟩
private noncomputable def perm (e : Lattice ≃ Lattice) : H ≃ₗᵢ[ℂ] H where
  toFun := pull e
  invFun := pull e.symm
  left_inv f := by apply lp.ext; funext i; change f (e (e.symm i)) = f i; simp
  right_inv f := by apply lp.ext; funext i; change f (e.symm (e i)) = f i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp f]
    exact congrArg (fun x : ℝ => x ^ (1 / (2 : ENNReal).toReal)) (e.tsum_eq (fun i => ‖f i‖ ^ (2 : ENNReal).toReal))

theorem OMA.solution : type_of% @OMA.S_mo_418953.main := by
  intro c hc
  refine ⟨perm (shift c).symm, ?_⟩
  intro i j h
  have hij : (shift c).symm i ≠ j := by
    intro he
    have hi : i = shift c j := (shift c).symm_apply_eq.mp he
    subst i
    apply h
    simp [shift, Fin.sum_univ_three]
  change (ket j) ((shift c).symm i) = 0
  simp [ket, lp.single_apply, Pi.single_eq_of_ne hij]

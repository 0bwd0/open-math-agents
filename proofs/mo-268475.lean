import OMAStatements.S_mo_268475
import Mathlib

private def proj (k : Type) [Field k] : OMA.S_mo_268475.Sym k 4 →ₗ[k] OMA.S_mo_268475.Sym k 2 where
  toFun v := ![v 1, 0, v 3]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' a v := by ext i; fin_cases i <;> simp

private lemma proj_apply {k : Type} [Field k] (v : OMA.S_mo_268475.Sym k 4) : proj k v = ![v 1, 0, v 3] := rfl

set_option maxHeartbeats 2000000 in
private theorem equivariant (k : Type) [Field k] [CharP k 2] : OMA.S_mo_268475.intertwines (proj k) := by
  intro A h v
  rw [Matrix.det_fin_two] at h
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have h4 : (4 : k) = 0 := by linear_combination 2*h2
  have h3 : (3 : k) = 1 := by linear_combination h2
  have hd : A 0 0 * A 1 1 + A 0 1 * A 1 0 = 1 := by linear_combination h + (A 0 1 * A 1 0)*h2
  ext t
  fin_cases t <;> norm_num [proj_apply, OMA.S_mo_268475.act, Fin.sum_univ_succ, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp [h2, h3, h4]
  · linear_combination (v 1 * A 0 0 ^ 2 + v 3 * A 0 1 ^ 2) * hd
  · linear_combination (v 1 * A 1 0 ^ 2 + v 3 * A 1 1 ^ 2) * hd

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268475.main) := by
  intro h
  let k := AlgebraicClosure (ZMod 2)
  have ne : proj k ≠ 0 := by
    intro e
    have he := congrArg (fun f : OMA.S_mo_268475.Sym k 4 →ₗ[k] OMA.S_mo_268475.Sym k 2 => f (fun _ => 1) 0) e
    simpa [proj_apply] using he
  have eq := ((h k 2).1 4 2).1 ⟨proj k, equivariant k, ne⟩
  omega

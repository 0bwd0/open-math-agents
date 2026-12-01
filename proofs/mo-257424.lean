import OMAStatements.S_mo_257424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro D R _ _ _ _ _ _ a b c f g he
  let F := f.restrictScalars D
  let G := g.restrictScalars D
  have h : LinearMap.range F = LinearMap.ker G := by
    ext x
    change x ∈ LinearMap.range f ↔ x ∈ LinearMap.ker g
    rw [he]
  have eqn := G.finrank_range_add_finrank_ker
  rw [← h] at eqn
  have hu := F.finrank_range_le
  have hv := (LinearMap.range G).finrank_le
  have H : Module.finrank D (Fin b → R) ≤ Module.finrank D (Fin a → R) + Module.finrank D (Fin c → R) := by omega
  apply Nat.le_of_mul_le_mul_right (c := Module.finrank D R) _ Module.finrank_pos
  simpa [Module.finrank_pi_fintype, add_mul] using H

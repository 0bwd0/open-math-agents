import OMAStatements.S_mo_395525
import Mathlib

/-!
Take the lexicographic order on one-line notation, lifted from `Lex (Fin n → Fin n)`.
Its strict order is by definition the lexicographic comparison. An ascending adjacent
swap agrees with `u` before position `i` and is larger at `i`. For `n = 4`, the
permutation `0 3 2 1` (three inversions) is below `1 0 2 3` (one inversion).
-/

theorem OMA.solution : type_of% @OMA.S_mo_395525.main := by
  let L : (n : ℕ) → LinearOrder (Equiv.Perm (Fin n)) := fun n =>
    LinearOrder.lift' (fun w : Equiv.Perm (Fin n) => toLex (⇑w : Fin n → Fin n))
      (fun a b h => DFunLike.coe_injective (toLex.injective h))
  have h1 : ∀ n (u v : Equiv.Perm (Fin n)), (L n).lt u v ↔
      ∃ i, (∀ j, j < i → u j = v j) ∧ u i < v i := fun _ _ _ => Iff.rfl
  refine ⟨L, h1, ?_, ?_⟩
  · intro n u i j hij hu
    rw [h1]
    have hlt : i < j := by
      rw [Fin.lt_def]
      omega
    refine ⟨i, fun k hk => ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hk)
        (ne_of_lt (lt_trans hk hlt))]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact hu
  · refine ⟨Equiv.swap (1 : Fin 4) 3, Equiv.swap (0 : Fin 4) 1, ?_, ?_⟩
    · rw [h1]
      exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by decide⟩
    · unfold OMA.S_mo_395525.invCount
      decide

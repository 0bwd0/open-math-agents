import OMAStatements.S_mo_333523
import Mathlib
namespace OMA.S_mo_333523
private theorem finitePath (n : ℕ) : Finite (Path n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [Path.eq_1]; infer_instance
    | succ n =>
      rw [Path.eq_2]
      haveI (i : Fin (n+1)) : Finite (Path i.val) := ih _ i.isLt
      haveI (i : Fin (n+1)) : Finite (Path (n-i.val)) := ih _ (by omega)
      infer_instance
private noncomputable instance pathFin (n : ℕ) : Fintype (Path n) := @Fintype.ofFinite _ (finitePath n)
private theorem countPath (n : ℕ) : Fintype.card (Path n) = catalan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [← Nat.card_eq_fintype_card, Path.eq_1]
    | succ n =>
      let e : Path (n+1) ≃ ((i : Fin (n+1)) × Path i.val × Path (n-i.val)) := Equiv.cast (Path.eq_2 n)
      rw [Fintype.card_congr e, Fintype.card_sigma, catalan_succ]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.card_prod, ih _ i.isLt, ih _ (by omega : n-i.val < n+1)]
end OMA.S_mo_333523
open OMA.S_mo_333523
theorem OMA.solution : type_of% @OMA.S_mo_333523.main := by
  classical
  intro n
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Sym.card_sym_eq_multichoose, countPath, Nat.multichoose_eq]

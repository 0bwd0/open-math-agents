import OMAStatements.S_mo_450256
import Mathlib

open OMA.S_mo_450256

private def pre {X M : Type} [AddCommMonoid M] (f : X → X) : AddMonoid.End (X → M) where
  toFun a x := a (f x)
  map_zero' := rfl
  map_add' _ _ := rfl

private def cut {X M : Type} [AddCommMonoid M] (p : X → Prop) [DecidablePred p] (f : X → X) : AddMonoid.End (X → M) where
  toFun a x := if p x then a (f x) else 0
  map_zero' := by ext; simp
  map_add' a b := by ext x; by_cases h : p x <;> simp [h]

private def ev {X M : Type} [AddCommMonoid M] (a : X → M) (x : X) : AddMonoid.End (X → M) →+ M where
  toFun f := f a x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_450256.main := by
  classical
  intro V M _ _ _ idem n hn
  have hp : 0 < n := by omega
  let push (v : V) (i : Fin n) (x : V → ℕ) := Function.update x v (i.val + n * x v)
  let pop (v : V) (x : V → ℕ) := Function.update x v (x v / n)
  let test (v : V) (i : Fin n) (x : V → ℕ) := x v % n = i.val
  have remn (v i x) : (push v i x) v % n = i.val := by simp [push, Nat.mod_eq_of_lt i.isLt]
  have undo (v i x) : pop v (push v i x) = x := by
    funext w
    by_cases h : w = v
    · subst w; simp [pop, push, Nat.add_mul_div_left, hp, Nat.div_eq_of_lt i.isLt]
    · simp [pop, push, Function.update_of_ne h]
  refine ⟨?_, fun v i => pre (push v i), fun v i => cut (test v i) (pop v), ?_, ?_, ?_, ?_⟩
  · intro A; apply AddMonoidHom.ext; intro a; funext x; exact idem _
  · intro v i j hij; apply AddMonoidHom.ext; intro a; funext x
    change (if test v j (push v i x) then _ else _) = 0
    simp [test, remn, show i.val ≠ j.val from fun h => hij (Fin.ext h)]
  · intro v i; apply AddMonoidHom.ext; intro a; funext x
    change (if test v i (push v i x) then a (pop v (push v i x)) else 0) = a x
    simp [test, remn, undo]
  · intro v; apply AddMonoidHom.ext; intro a; funext x
    change ev a x (∑ i, cut (test v i) (pop v) * pre (push v i)) = a x
    rw [map_sum]
    change (∑ i : Fin n, if test v i x then a (push v i (pop v x)) else 0) = a x
    let k : Fin n := ⟨x v % n, Nat.mod_lt _ hp⟩
    rw [Finset.sum_eq_single k]
    · have h : push v k (pop v x) = x := by
        funext w; by_cases hw : w = v
        · subst w; simp [push, pop, k, Nat.mod_add_div]
        · simp [push, pop, Function.update_of_ne hw]
      rw [if_pos (show test v k x from rfl), h]
    · intro b _ hb; exact if_neg (fun he => hb (Fin.ext he.symm))
    · simp
  · intro v w hv i j; apply AddMonoidHom.ext; intro a; funext x
    change (if test w j (push v i x) then a (pop w (push v i x)) else 0) = (if test w j x then a (push v i (pop w x)) else 0)
    have ht : test w j (push v i x) ↔ test w j x := by simp [test, push, Function.update_of_ne hv.symm]
    have hc : pop w (push v i x) = push v i (pop w x) := by
      funext z; by_cases hz : z = v
      · subst z; simp [push, pop, Function.update_of_ne hv]
      · by_cases hw : z = w
        · subst z; simp [push, pop, Function.update_of_ne hv.symm]
        · simp [push, pop, Function.update_of_ne hz, Function.update_of_ne hw]
    simp only [ht, hc]

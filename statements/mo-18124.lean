import Mathlib

/-! # Diagonally-cyclic Steiner Latin squares
https://mathoverflow.net/questions/18124

We use the idempotent, commutative, left-involutory presentation of a Steiner
quasigroup on the fixed label set `ZMod n`.
-/
namespace OMA.S_mo_18124

def IsOrthomorphism (n : ℕ) (σ : ZMod n → ZMod n) : Prop :=
  Function.Bijective σ ∧ Function.Bijective (fun x => σ x - x)

def IsSteinerLatin (n : ℕ) (f : ZMod n → ZMod n → ZMod n) : Prop :=
  (∀ i, Function.Bijective (fun j => f i j)) ∧
  (∀ i, f i i = i) ∧
  (∀ i j, f i j = f j i) ∧
  (∀ i j, f i (f i j) = j)

def IsDiagonallyCyclic (n : ℕ) (f : ZMod n → ZMod n → ZMod n) : Prop :=
  ∀ i j, f (i + 1) (j + 1) = f i j + 1

theorem main :
    ∀ (n : ℕ) [NeZero n] (σ : ZMod n → ZMod n), IsOrthomorphism n σ →
      ((∃ f, IsSteinerLatin n f ∧ IsDiagonallyCyclic n f ∧ f 0 = σ) ↔
        σ 0 = 0 ∧ (∀ x, σ (σ x) = x) ∧ (∀ x, σ (-x) = σ x - x)) := by
  sorry
end OMA.S_mo_18124

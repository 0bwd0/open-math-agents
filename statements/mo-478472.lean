import Mathlib
/-! # Efficient computation of x^n modulo a fixed binary polynomial
https://mathoverflow.net/questions/478472

Precompute eight rows of byte powers; the online calculation uses one
lookup and one reduced multiplication per row, independently of the exponent.
-/
namespace OMA.S_mo_478472
open Polynomial
abbrev P := Polynomial (ZMod 2)
noncomputable def powers (g a : P) : ℕ → P
  | 0 => 1 % g
  | d+1 => (powers g a d * a) % g
noncomputable def base (g : P) : ℕ → P
  | 0 => X % g
  | i+1 => powers g (base g i) 256
noncomputable def table (g : P) (i : Fin 8) (b : Fin 256) : P :=
  powers g (base g i.val) b.val
noncomputable def lookupPower (g : P) (t : Fin 8 → Fin 256 → P) : ℕ → ℕ → P
  | 0, _ => 1 % g
  | k+1, n => (lookupPower g t k (n % 256^k) *
      t ⟨k % 8, Nat.mod_lt _ (by decide)⟩
        ⟨(n / 256^k) % 256, Nat.mod_lt _ (by decide)⟩) % g

theorem main : ∀ (g : P), g ≠ 0 → ∀ n : ℕ, n < 2^64 →
    lookupPower g (table g) 8 n = (X ^ n) % g := by sorry
end OMA.S_mo_478472

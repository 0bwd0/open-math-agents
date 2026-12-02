import OMAStatements.S_mo_361894

namespace OMA.X_mo_361894
open OMA.S_mo_361894
def support : Finset ℕ := {1,2,3,4,6,8,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,768}
def coeff : ℕ → ℤ
  | 1 => 5
  | 2 => -7
  | 3 => -6
  | 4 => 6
  | 6 => 10
  | 8 => -8
  | 12 => -9
  | 16 => 9
  | 18 => -5
  | 24 => 10
  | 32 => -6
  | 36 => 6
  | 48 => -12
  | 64 => 6
  | 72 => -5
  | 96 => 11
  | 128 => -5
  | 144 => 6
  | 192 => -8
  | 288 => -7
  | 384 => 7
  | 576 => 4
  | 768 => -4
  | _ => 0
def q (a b : ℕ) : ℚ := (coeff a : ℚ) * coeff b *
  (1 / (rad (a*b*(a+b)/(Nat.gcd a b)^3) : ℚ))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16000 in
lemma negative : ∑ a ∈ support, ∑ b ∈ support, q a b < 0 := by decide +kernel
end OMA.X_mo_361894
open OMA.S_mo_361894 OMA.X_mo_361894 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361894.main) := by
  intro h
  have pos : ∀ a ∈ support, 1 ≤ a := by
    intro a ha
    by_contra hh
    have : a=0 := by omega
    subst a
    exact (by decide : 0 ∉ support) ha
  have nonneg := h support (fun a => (coeff a : ℝ)) pos
  have neg := (Rat.cast_lt (K := ℝ)).mpr negative
  push_cast [q,k] at neg
  exact (not_lt_of_ge nonneg) neg

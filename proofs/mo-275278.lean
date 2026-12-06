import OMAStatements.S_mo_275278
import Mathlib

namespace X275278

def P (n : ℕ) : Prop := (Nat.Coprime n (Nat.totient n) ∧ n.primeFactors.card = 3 ↔
      n = 255 ∨ n = 345 ∨ n = 435 ∨ n = 455 ∨ n = 561)

instance (n : ℕ) : Decidable (P n) := by unfold P; infer_instance

theorem c0 : ∀ n < 150, P n := by decide +kernel
theorem c1 : ∀ n < 150, P (n + 150) := by decide +kernel
theorem c2 : ∀ n < 150, P (n + 300) := by decide +kernel
theorem c3 : ∀ n < 112, P (n + 450) := by decide +kernel

end X275278

theorem OMA.solution : type_of% @OMA.S_mo_275278.main := by
  intro n hn
  show X275278.P n
  rcases lt_or_ge n 150 with h | h
  · exact X275278.c0 n h
  rcases lt_or_ge n 300 with h' | h'
  · have := X275278.c1 (n - 150) (by omega)
    rwa [Nat.sub_add_cancel h] at this
  rcases lt_or_ge n 450 with h'' | h''
  · have := X275278.c2 (n - 300) (by omega)
    rwa [Nat.sub_add_cancel h'] at this
  · have := X275278.c3 (n - 450) (by omega)
    rwa [Nat.sub_add_cancel h''] at this

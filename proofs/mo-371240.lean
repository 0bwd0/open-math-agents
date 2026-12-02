import OMAStatements.S_mo_371240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371240.main := by
  intro P hP
  refine ⟨?_, ⟨_, rfl⟩⟩
  induction P using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | @insert p s hps ih =>
    have hp := hP p (Finset.mem_insert_self p s)
    obtain ⟨x, y, ih⟩ := ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
    obtain ⟨a, b, hab⟩ := hp.2
    rw [Finset.prod_insert hps]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq' := (hP q (Finset.mem_insert_of_mem hq)).1
      rw [Nat.coprime_primes hp.1 hq']
      rintro rfl; exact hps hq
    rw [Nat.totient_mul hcop, Nat.totient_prime hp.1]
    refine ⟨a * x - b * y, a * y + b * x, ?_⟩
    have h1 : ((p - 1 : ℕ) : ℤ) = a ^ 2 + b ^ 2 := by
      rw [Nat.cast_sub hp.1.one_le]; push_cast; linarith
    push_cast
    rw [h1, ih]; ring

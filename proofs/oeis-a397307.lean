import OMAStatements.S_oeis_a397307
import Mathlib

open OMA.S_oeis_a397307

private def s (n : ℕ) := (((Finset.Icc 1 n).filter (fun k => Nat.Prime (n - 2 ^ k))).image (fun k => n - 2 ^ k))

private theorem hs (n p : ℕ) : p ∈ s n ↔ Nat.Prime p ∧ ∃ k : ℕ, 0 < k ∧ p + 2 ^ k = n := by
  simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨k, ⟨⟨hk, _⟩, hp⟩, rfl⟩
    refine ⟨hp, k, hk, ?_⟩
    have hpos := hp.pos
    omega
  · rintro ⟨hp, k, hk, he⟩
    have hkn := Nat.lt_two_pow_self (n := k)
    have he' : n - 2 ^ k = p := by omega
    exact ⟨k, ⟨⟨hk, by omega⟩, he' ▸ hp⟩, he'⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a397307.main := by
  constructor
  · intro n
    change (s n).card = _
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    exact hs n p
  · ext n
    change (Odd n ∧ (s n).card = 0) ↔ Odd n ∧ _
    apply and_congr_right
    intro _
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · rintro h ⟨p, k, hp, hk, he⟩
      exact h p ((hs n p).2 ⟨hp, k, hk, he.symm⟩)
    · intro h p hp
      obtain ⟨hpp, k, hk, he⟩ := (hs n p).1 hp
      exact h ⟨p, k, hpp, hk, he.symm⟩

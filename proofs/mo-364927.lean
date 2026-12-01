import OMAStatements.S_mo_364927
import Mathlib

open NumberField

theorem OMA.solution : type_of% @OMA.S_mo_364927.main := by
  classical
  intro K _ _ a _
  let I := Ideal.span ({a} : Set (RingOfIntegers K))
  let R := RingOfIntegers K ⧸ I
  let f := Ideal.Quotient.mk I
  let N := Nat.card R
  change I.IsPrime ↔ a = 0 ∨ (2 ≤ N ∧ ∀ b, ¬ a ∣ b → a ∣ b ^ (N - 1) - 1)
  by_cases ha : a = 0
  · subst a
    simp [I]
    infer_instance
  have hI : I ≠ ⊥ := fun h => ha (Ideal.span_singleton_eq_bot.mp h)
  letI : Finite R := Ideal.finiteQuotientOfFreeOfNeBot I hI
  letI : Fintype R := Fintype.ofFinite R
  have hn : N = Fintype.card R := Nat.card_eq_fintype_card
  have hz (b : RingOfIntegers K) : f b = 0 ↔ a ∣ b := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  constructor
  · intro hp
    letI : IsDomain R := (Ideal.Quotient.isDomain_iff_prime I).mpr hp
    letI : Field R := (Finite.isField_of_domain R).toField
    right
    constructor
    · rw [hn]; exact Fintype.one_lt_card
    · intro b hb
      apply (hz _).mp
      rw [map_sub, map_pow, map_one, sub_eq_zero, hn]
      exact FiniteField.pow_card_sub_one_eq_one _ (fun h => hb ((hz b).mp h))
  · rintro (h | ⟨hN, he⟩)
    · exact (ha h).elim
    haveI : Nontrivial R := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    constructor
    · exact Ideal.Quotient.nontrivial_iff.mp inferInstance
    · intro x y hxy
      by_cases hx : a ∣ x
      · exact Or.inl (Ideal.mem_span_singleton.mpr hx)
      right
      have hpow := (hz _).mpr (he x hx)
      rw [map_sub, map_pow, map_one, sub_eq_zero] at hpow
      have hprod : f x * f y = 0 := by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hxy
      have hsucc : N - 1 = (N - 2) + 1 := by omega
      rw [hsucc, pow_succ] at hpow
      apply Ideal.mem_span_singleton.mpr
      apply (hz _).mp
      calc f y = (f x ^ (N - 2) * f x) * f y := by rw [hpow, one_mul]
           _ = 0 := by rw [mul_assoc, hprod, mul_zero]

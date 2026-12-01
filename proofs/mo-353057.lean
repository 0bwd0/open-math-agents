import OMAStatements.S_mo_353057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_353057.main := by
  constructor
  · intro A B T _ _ _ _ _ _ _ _ _ _ _ hinj hj p hp ht
    let q := algebraMap A B p
    have hn : q ≠ 0 := fun h => hp.ne_zero (hinj (h.trans (map_zero _).symm))
    have he : algebraMap B T q = algebraMap A T p := IsScalarTower.algebraMap_apply A B T p |>.symm
    let I : Ideal B := Ideal.span {q}
    let J : Ideal T := Ideal.span {algebraMap A T p}
    have hJ : J.IsPrime := (Ideal.span_singleton_prime ht.ne_zero).mpr ht
    change Prime q ↔ I.IsRadical
    constructor
    · intro h
      exact ((Ideal.span_singleton_prime hn).mpr h).isRadical
    · intro h
      apply (Ideal.span_singleton_prime hn).mp
      have hc : J.comap (algebraMap B T) = I := by
        apply le_antisymm
        · intro x hx
          rw [← h.radical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
          intro P hP
          obtain ⟨hIP, hP⟩ := hP
          have : P.IsPrime := hP
          have hb : Ideal.comap (algebraMap B T) ⊥ ≤ P := by
            change RingHom.ker (algebraMap B T) ≤ P
            rw [(RingHom.injective_iff_ker_eq_bot (algebraMap B T)).mp hj]
            exact bot_le
          obtain ⟨Q, _, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P ⊥ hb
          have hq : algebraMap A T p ∈ Q := by
            rw [← he]
            change q ∈ Q.comap _
            rw [e]
            exact hIP (Ideal.subset_span (Set.mem_singleton q))
          have hle : J ≤ Q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq)
          rw [← e]
          exact hle hx
        · apply Ideal.span_le.mpr
          apply Set.singleton_subset_iff.mpr
          change algebraMap B T q ∈ J
          rw [he]
          exact Ideal.subset_span (Set.mem_singleton _)
      change I.IsPrime
      rw [← hc]
      exact Ideal.IsPrime.comap (algebraMap B T)
  · intro A B _ _ _ _ _ r hr hu a ha
    constructor
    · intro h
      apply ha.not_isUnit
      simpa only [hr _] using h.map r
    · intro x y e
      have H := congrArg r e
      rw [hr, map_mul] at H
      exact (ha.isUnit_or_isUnit H).imp (hu _) (hu _)

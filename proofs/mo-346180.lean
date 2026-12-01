import OMAStatements.S_mo_346180
import Mathlib

open OMA.S_mo_346180 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_346180.main := by
  classical
  constructor
  · intro R _ ι _ Q hQ f g
    constructor
    · rintro ⟨n, hn⟩ i hfr
      have hi : g * f ^ n ∈ Q i := by simpa [mul_comm] using Ideal.mem_iInf.mp hn i
      exact ((Ideal.isPrimary_iff.mp (hQ i)).2 hi).resolve_right (fun h => hfr (Ideal.mem_radical_of_pow_mem h))
    · intro h
      have each (i : ι) : ∃ n : ℕ, f ^ n * g ∈ Q i := by
        by_cases hi : f ∈ (Q i).radical
        · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hi
          exact ⟨n, (Q i).mul_mem_right g hn⟩
        · exact ⟨0, by simpa using h i hi⟩
      choose n hn using each
      refine ⟨∑ i, n i, Ideal.mem_iInf.mpr ?_⟩
      intro i
      have hle : n i ≤ ∑ j, n j := Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      rw [ht, add_comm, pow_add, mul_assoc]
      exact (Q i).mul_mem_left _ (hn i)
  · intro k _ _ d I f
    rw [zeroLocus_span]
    unfold zClosure
    rw [zeroLocus_span]
    simp only [Set.mem_singleton_iff, forall_eq]
    ext x
    constructor
    · intro hx
      apply mem_zeroLocus_iff.mpr
      intro p hp
      have hfp : f * p ∈ vanishingIdeal k (zeroLocus k I) := by
        apply mem_vanishingIdeal_iff.mpr
        intro y hy
        rw [map_mul]
        by_cases hf : aeval y f = 0
        · simp [hf]
        · have hpy := mem_vanishingIdeal_iff.mp hp y ⟨hy, hf⟩
          simp [hpy]
      rw [vanishingIdeal_zeroLocus_eq_radical] at hfp
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hfp
      have hsat : p ^ n ∈ sat I f := ⟨n, by simpa [mul_pow] using hn⟩
      have hz := hx (p ^ n) hsat
      rw [map_pow] at hz
      by_contra hne
      exact pow_ne_zero n hne hz
    · intro hx p hp
      apply mem_zeroLocus_iff.mp hx p
      apply mem_vanishingIdeal_iff.mpr
      rintro y ⟨hy, hf⟩
      obtain ⟨n, hn⟩ := hp
      have hz := mem_zeroLocus_iff.mp hy _ hn
      rw [map_mul, map_pow] at hz
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero n hf)

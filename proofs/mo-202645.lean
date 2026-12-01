import OMAStatements.S_mo_202645
import Mathlib

private lemma habs (x : ℤ) : (x.natAbs : ℚ) = |(x : ℚ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

private lemma intprod (x : ℤ) (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun p : Nat.Primes => padicNorm p.val x) ∧
    (∏ᶠ p : Nat.Primes, padicNorm p.val x) = |(x : ℚ)|⁻¹ := by
  classical
  let s : Finset Nat.Primes := x.natAbs.primeFactors.subtype Nat.Prime
  have he (p : Nat.Primes) : padicNorm p.val x = ((p.val : ℚ) ^ x.natAbs.factorization p.val)⁻¹ := by
    simp [padicNorm, hx, Nat.factorization_def _ p.property, padicValInt]
  have hs : Function.mulSupport (fun p : Nat.Primes => padicNorm p.val x) ⊆ (s : Set Nat.Primes) := by
    intro p hp
    change padicNorm p.val x ≠ 1 at hp
    by_contra hh
    have hn : ¬ p.val ∣ x.natAbs := fun h => hh (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.property,h,Int.natAbs_ne_zero.mpr hx⟩))
    exact hp (by simp [he, Nat.factorization_eq_zero_of_not_dvd hn])
  refine ⟨s.finite_toSet.subset hs, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ hs]
  simp_rw [he]
  rw [Finset.prod_inv_distrib, ← habs]
  congr 1
  change (∏ p ∈ x.natAbs.primeFactors.subtype Nat.Prime, (p.val : ℚ) ^ x.natAbs.factorization p.val) = _
  rw [Finset.prod_subtype_of_mem (fun p : ℕ => (p : ℚ) ^ x.natAbs.factorization p) (fun _ h => Nat.prime_of_mem_primeFactors h)]
  exact_mod_cast (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr hx)).symm

theorem OMA.solution : type_of% @OMA.S_mo_202645.main := by
  constructor
  · intro x hx
    let a := x.num
    let b : ℤ := x.den
    have ha : a ≠ 0 := Rat.num_ne_zero.mpr hx
    have hb : b ≠ 0 := by dsimp [b]; exact_mod_cast x.den_nz
    have hx' : x = (a : ℚ) / (b : ℚ) := by simpa [a,b] using (Rat.num_div_den x).symm
    have he (p : Nat.Primes) : padicNorm p.val x = padicNorm p.val a / padicNorm p.val b := by
      letI : Fact p.val.Prime := ⟨p.property⟩
      rw [hx', padicNorm.div]
    simp_rw [he]
    rw [finprod_div_distrib (intprod a ha).1 (intprod b hb).1, (intprod a ha).2, (intprod b hb).2, hx', abs_div]
    have h1 : |(a : ℚ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast ha)
    have h2 : |(b : ℚ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hb)
    field_simp
  · intro x hx
    simp [padicNorm, hx]
    rw [← div_eq_mul_inv, one_le_div₀ (by positivity), ← habs]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hx)) (pow_padicValNat_dvd (p := 2))

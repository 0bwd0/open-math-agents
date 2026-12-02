import OMAReductions.R_OeisA5258_conjecture_R2
import Mathlib

/-!
Step OeisA5258.conjecture.R2.H1: hypothesis H1 of reduction OeisA5258.conjecture.R2.

Let `f` be an integer polynomial with constant coefficient `1`, let the prime `p` divide its
leading coefficient exactly once, and let `p` divide every coefficient above degree `d`. If `f`
is reducible over the rationals, then it has a rational factor of degree between `1` and `d`.

Proof. The constant coefficient is `1`, so `f` is primitive, and by Gauss's lemma it is reducible
over the integers: `f = A * B` with neither factor a unit. Since `f` is primitive, a constant
factor would be a unit, so both factors have positive degree. The leading coefficient of `f` is
the product of those of `A` and `B`, and `p` divides it only once, so `p` misses the leading
coefficient of one factor, say `A`. Reducing modulo `p`, the image of `f` is nonzero (its
constant coefficient is `1`) and has degree at most `d`, and it is the product of the images of
`A` and `B`. The image of `A` keeps the degree of `A`, so the degree of `A` is at most `d`. The
image of `A` over the rationals is then the required factor.
-/

namespace OMA.A5258R2H1Proof

open Polynomial

theorem low_degree_factor (p d : ℕ) (f : ℤ[X]) (hp : p.Prime) (h0 : f.coeff 0 = 1)
    (hlead : (p : ℤ) ∣ f.leadingCoeff) (hlead2 : ¬ (p : ℤ) ^ 2 ∣ f.leadingCoeff)
    (hcoeff : ∀ k : ℕ, d < k → (p : ℤ) ∣ f.coeff k)
    (hred : ¬ Irreducible (f.map (Int.castRingHom ℚ))) :
    ∃ g : ℚ[X], g ∣ f.map (Int.castRingHom ℚ) ∧ 0 < g.natDegree ∧ g.natDegree ≤ d := by
  have : Fact p.Prime := ⟨hp⟩
  -- `f` is primitive, since its constant coefficient is `1`.
  have hprim : f.IsPrimitive := by
    intro r hr
    have h := (C_dvd_iff_dvd_coeff r f).mp hr 0
    rw [h0] at h
    exact isUnit_of_dvd_one h
  -- Gauss's lemma: `f` is not irreducible over the integers.
  have hredZ : ¬ Irreducible f := fun h =>
    hred ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp h)
  -- `f` is not a unit: a unit is a constant, so it would be `1`, against `p ∣ leadingCoeff f`.
  have hnu : ¬ IsUnit f := by
    intro hu
    have hd : f.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hl : f.leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff, hd, h0]
    rw [hl] at hlead
    have h1 : p ∣ 1 := by exact_mod_cast hlead
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  -- A factorization into two non-units.
  obtain ⟨G, H, hGH, hG, hH⟩ : ∃ G H : ℤ[X], f = G * H ∧ ¬ IsUnit G ∧ ¬ IsUnit H := by
    by_contra hcon
    apply hredZ
    refine ⟨hnu, ?_⟩
    intro a b hab
    by_cases ha : IsUnit a
    · exact Or.inl ha
    · by_cases hb : IsUnit b
      · exact Or.inr hb
      · exact absurd ⟨a, b, hab, ha, hb⟩ hcon
  -- `p` divides at most one of the two leading coefficients.
  have hone : ¬ ((p : ℤ) ∣ G.leadingCoeff ∧ (p : ℤ) ∣ H.leadingCoeff) := by
    rintro ⟨h1, h2⟩
    apply hlead2
    rw [hGH, leadingCoeff_mul, pow_two]
    exact mul_dvd_mul h1 h2
  -- The factor whose leading coefficient `p` misses has the required degree.
  have claim : ∀ A B : ℤ[X], f = A * B → ¬ IsUnit A → ¬ (p : ℤ) ∣ A.leadingCoeff →
      ∃ g : ℚ[X], g ∣ f.map (Int.castRingHom ℚ) ∧ 0 < g.natDegree ∧ g.natDegree ≤ d := by
    intro A B hAB hA hpA
    have hAprim : A.IsPrimitive := isPrimitive_of_dvd hprim ⟨B, hAB⟩
    -- A primitive constant is a unit, so `A` has positive degree.
    have hApos : 0 < A.natDegree := by
      rw [Nat.pos_iff_ne_zero]
      intro hA0
      apply hA
      have hAC : A = C (A.coeff 0) := eq_C_of_natDegree_eq_zero hA0
      have hu : IsUnit (A.coeff 0) := hAprim (A.coeff 0) ⟨1, by rw [mul_one]; exact hAC⟩
      rw [hAC]
      exact isUnit_C.mpr hu
    -- Reduction modulo `p`.
    have hfbar0 : (f.map (Int.castRingHom (ZMod p))).coeff 0 = 1 := by
      rw [coeff_map, h0, map_one]
    have hfbar_ne : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
      intro h
      rw [h, coeff_zero] at hfbar0
      exact zero_ne_one hfbar0
    have hfbar_deg : (f.map (Int.castRingHom (ZMod p))).natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_map, eq_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hcoeff k hk)
    have hmul : f.map (Int.castRingHom (ZMod p)) =
        A.map (Int.castRingHom (ZMod p)) * B.map (Int.castRingHom (ZMod p)) := by
      rw [hAB, Polynomial.map_mul]
    have hAbar : A.map (Int.castRingHom (ZMod p)) ≠ 0 := by
      intro h
      apply hfbar_ne
      rw [hmul, h, zero_mul]
    have hBbar : B.map (Int.castRingHom (ZMod p)) ≠ 0 := by
      intro h
      apply hfbar_ne
      rw [hmul, h, mul_zero]
    have hAdeg : (A.map (Int.castRingHom (ZMod p))).natDegree = A.natDegree := by
      apply natDegree_map_of_leadingCoeff_ne_zero
      rw [eq_intCast]
      intro h
      exact hpA ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
    have hsum : (f.map (Int.castRingHom (ZMod p))).natDegree =
        (A.map (Int.castRingHom (ZMod p))).natDegree +
          (B.map (Int.castRingHom (ZMod p))).natDegree := by
      rw [hmul, natDegree_mul hAbar hBbar]
    have hle : A.natDegree ≤ d := by omega
    refine ⟨A.map (Int.castRingHom ℚ), ?_, ?_, ?_⟩
    · rw [hAB, Polynomial.map_mul]
      exact dvd_mul_right _ _
    · rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]
      exact hApos
    · rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]
      exact hle
  by_cases hpG : (p : ℤ) ∣ G.leadingCoeff
  · have hpH : ¬ (p : ℤ) ∣ H.leadingCoeff := fun h => hone ⟨hpG, h⟩
    exact claim H G (by rw [hGH, mul_comm]) hH hpH
  · exact claim G H hGH hG hpG

end OMA.A5258R2H1Proof

theorem OMA.solution : OMA.R_OeisA5258_conjecture_R2.H1 := by
  intro p d f hp h0 hlead hlead2 hcoeff hred
  exact OMA.A5258R2H1Proof.low_degree_factor p d f hp h0 hlead hlead2 hcoeff hred

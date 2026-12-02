import OMAStatements.S_mo_344252
import Mathlib

namespace W208C

theorem cop (m : ℤ) (c d : ℤ) (hc : c ≠ 0) (h : ∃ x y q : ℤ, x * c + y * d = 1 + m * q) :
    ∃ t : ℤ, IsCoprime c (d + t * m) := by
  classical
  obtain ⟨x, y, q, hxy⟩ := h
  set S : Finset ℕ := c.natAbs.primeFactors.filter (fun p : ℕ => ¬ (p : ℤ) ∣ d) with hS
  refine ⟨∏ p ∈ S, (p : ℤ), ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
  apply Nat.coprime_of_dvd
  intro k hk hkc hkd
  have hkc' : (k : ℤ) ∣ c := Int.natCast_dvd.mpr hkc
  have hkd' : (k : ℤ) ∣ d + (∏ p ∈ S, (p : ℤ)) * m := Int.natCast_dvd.mpr hkd
  have hkp : Prime (k : ℤ) := Nat.prime_iff_prime_int.mp hk
  by_cases hd : (k : ℤ) ∣ d
  · -- k does not divide the product
    have h1 : ¬ (k : ℤ) ∣ ∏ p ∈ S, (p : ℤ) := by
      intro hdiv
      obtain ⟨p, hpS, hkp'⟩ := (Prime.dvd_finsetProd_iff hkp _).mp hdiv
      rw [hS, Finset.mem_filter, Nat.mem_primeFactors] at hpS
      have : k = p := (Nat.prime_dvd_prime_iff_eq hk hpS.1.1).mp (Int.natCast_dvd_natCast.mp hkp')
      subst this
      exact hpS.2 hd
    have h2 : ¬ (k : ℤ) ∣ m := by
      intro hm
      have : (k : ℤ) ∣ 1 := by
        have e : (1 : ℤ) = x * c + y * d - m * q := by linarith
        rw [e]
        exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hkc' _) (dvd_mul_of_dvd_right hd _))
          (dvd_mul_of_dvd_left hm _)
      exact hkp.not_dvd_one this
    have h3 : (k : ℤ) ∣ (∏ p ∈ S, (p : ℤ)) * m := by
      have := dvd_sub hkd' hd
      simpa using this
    rcases hkp.dvd_or_dvd h3 with h4 | h4
    · exact h1 h4
    · exact h2 h4
  · have h1 : (k : ℤ) ∣ ∏ p ∈ S, (p : ℤ) := by
      apply Finset.dvd_prod_of_mem
      rw [hS, Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hk, hkc, Int.natAbs_ne_zero.mpr hc⟩, hd⟩
    apply hd
    have := dvd_sub hkd' (dvd_mul_of_dvd_left h1 m)
    simpa using this

end W208C

namespace W208C
open OMA.S_mo_344252

theorem surj (m : ℕ+) : Function.Surjective (reduce m) := by
  intro s
  set a := s.1 0 0 with ha
  set b := s.1 0 1 with hb
  set c := s.1 1 0 with hc
  set d := s.1 1 1 with hd
  have hdet : a * d - b * c = 1 := by
    have := s.2; rw [Matrix.det_fin_two] at this; exact this
  set c₁ : ℤ := (c.val : ℤ) + (m : ℕ) with hc₁
  have hc1 : ((c₁ : ℤ) : ZMod (m : ℕ)) = c := by simp [c₁]
  have hcpos : c₁ ≠ 0 := by positivity
  have hex : ∃ x y q : ℤ, x * c₁ + y * (d.val : ℤ) = 1 + ((m : ℕ) : ℤ) * q := by
    have h0 : (((-(b.val : ℤ)) * c₁ + (a.val : ℤ) * (d.val : ℤ) - 1 : ℤ) : ZMod (m : ℕ)) = 0 := by
      push_cast; rw [hc1]; simp only [ZMod.natCast_val, ZMod.cast_id', id]; linear_combination hdet
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    exact ⟨-(b.val : ℤ), a.val, q, by linarith⟩
  obtain ⟨t, ht⟩ := cop ((m : ℕ) : ℤ) c₁ (d.val : ℤ) hcpos hex
  set d₀ : ℤ := (d.val : ℤ) + t * ((m : ℕ) : ℤ) with hd₀
  have hd0 : ((d₀ : ℤ) : ZMod (m : ℕ)) = d := by simp [d₀]
  obtain ⟨u, v, huv⟩ := ht
  set τ : ℤ := (a.val : ℤ) * u + (b.val : ℤ) * v with hτ
  have huv' : (u : ZMod (m : ℕ)) * c + (v : ZMod (m : ℕ)) * d = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod (m : ℕ)) huv
    push_cast at h; rwa [hc1, hd0] at h
  have hτ' : (τ : ZMod (m : ℕ)) = a * u + b * v := by simp [τ]
  refine ⟨⟨!![v + τ * c₁, -u + τ * d₀; c₁, d₀], by
    rw [Matrix.det_fin_two_of]; linear_combination huv⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · change ((v + τ * c₁ : ℤ) : ZMod (m : ℕ)) = a
    push_cast; rw [hτ', hc1]; linear_combination (-(v : ZMod (m : ℕ))) * hdet + a * huv'
  · change ((-u + τ * d₀ : ℤ) : ZMod (m : ℕ)) = b
    push_cast; rw [hτ', hd0]; linear_combination (u : ZMod (m : ℕ)) * hdet + b * huv'
  · exact hc1
  · exact hd0

end W208C

namespace W208C
open OMA.S_mo_344252

theorem dense (h : ∀ m : ℕ+, Function.Surjective (reduce m)) : DenseRange embed := by
  classical
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨B, hB⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, w, hw, hsub⟩ := isOpen_pi_iff.mp hV B.1 hB
  obtain ⟨A, hA⟩ := h (∏ i ∈ I, i) (B.1 (∏ i ∈ I, i))
  refine ⟨embed A, ?_, A, rfl⟩
  apply hsub
  intro i hi
  have key : (embed A).1 i = B.1 i := by
    have hdvd : (i : ℕ) ∣ ((∏ i ∈ I, i : ℕ+) : ℕ) := by
      rw [Finset.PNat.coe_prod]; exact Finset.dvd_prod_of_mem _ hi
    ext a b
    rw [← B.2 i _ hdvd a b, ← hA]
    change ((A.1 a b : ℤ) : ZMod (i : ℕ)) = ZMod.castHom hdvd _ ((A.1 a b : ℤ) : ZMod _)
    rw [map_intCast]
  change (embed A).1 i ∈ w i
  rw [key]; exact (hw i hi).2

end W208C

theorem OMA.solution : type_of% @OMA.S_mo_344252.main :=
  ⟨fun _ => W208C.surj, fun h => W208C.dense h⟩

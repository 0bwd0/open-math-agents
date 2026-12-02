import OMAStatements.S_mo_97210
import Mathlib

namespace OMA.W202b

open Polynomial

theorem intg {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (P Q : A) (hP : P ≠ 0)
    (h : Q * Q = P * (P * P + Q)) : ∃ y : A, Q = y * P ∧ P = y * y - y := by
  set K := FractionRing A
  have hPK : algebraMap A K P ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective A K)]
  set ξ : K := algebraMap A K Q / algebraMap A K P
  have hq : ξ * algebraMap A K P = algebraMap A K Q := div_mul_cancel₀ _ hPK
  have hξ : ξ * ξ - ξ = algebraMap A K P := by
    have h' := congrArg (algebraMap A K) h
    simp only [map_mul, map_add] at h'
    apply mul_right_cancel₀ (mul_ne_zero hPK hPK)
    linear_combination (ξ * algebraMap A K P + algebraMap A K Q - algebraMap A K P) * hq + h'
  have hint : IsIntegral A ξ := by
    refine ⟨X ^ 2 - X - C P, ?_, ?_⟩
    · have : (X ^ 2 - X - C P : A[X]) = X ^ 2 + (-X - C P) := by ring
      rw [this]
      refine Monic.add_of_left (monic_X_pow 2) ?_
      have : degree (-X - C P : A[X]) ≤ 1 := by
        rw [sub_eq_add_neg, ← neg_add]
        rw [degree_neg]
        exact (degree_add_le _ _).trans (max_le degree_X_le (degree_C_le.trans zero_le_one))
      exact this.trans_lt (by rw [degree_X_pow]; norm_num)
    · simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
      rw [← hξ]; ring
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨y, ?_, ?_⟩
  · apply IsFractionRing.injective A K
    rw [map_mul, hy, hq]
  · apply IsFractionRing.injective A K
    rw [map_sub, map_mul, hy, hξ]

theorem core {K : Type*} [Field K] (G : ℕ → AddSubgroup (Polynomial K)) (hG0 : G 0 = ⊥)
    (hGsub : ∀ (i : ℕ) (p : Polynomial K), p ∈ G i →
      p ∈ OMA.S_mo_97210.loopSet (⊤ : NonUnitalSubring K))
    (huniq : ∀ p ∈ OMA.S_mo_97210.loopSet (⊤ : NonUnitalSubring K),
      ∃! h : Polynomial (Polynomial K), h.eval 1 = p ∧ ∀ i : ℕ, h.coeff i ∈ G i)
    (hmul : ∀ (i j : ℕ) (p q : Polynomial K), p ∈ G i → q ∈ G j → p * q ∈ G (i + j)) :
    False := by
  set u : K[X] := X ^ 2 - X with hu
  have memL : ∀ q : K[X], u * q ∈ OMA.S_mo_97210.loopSet (⊤ : NonUnitalSubring K) :=
    fun q => ⟨q, fun _ => NonUnitalSubring.mem_top _, rfl⟩
  have dmul : ∀ (x y : K[X]) (hx hy : Polynomial (Polynomial K)),
      (hx.eval 1 = x ∧ ∀ i : ℕ, hx.coeff i ∈ G i) → (hy.eval 1 = y ∧ ∀ i : ℕ, hy.coeff i ∈ G i) →
      ((hx * hy).eval 1 = x * y ∧ ∀ i : ℕ, (hx * hy).coeff i ∈ G i) := by
    intro x y hx hy h1 h2
    refine ⟨by rw [eval_mul, h1.1, h2.1], fun i => ?_⟩
    rw [coeff_mul]
    refine AddSubgroup.sum_mem _ (fun pr hpr => ?_)
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hpr
    rw [← this]
    exact hmul _ _ _ _ (h1.2 _) (h2.2 _)
  have dadd : ∀ (x y : K[X]) (hx hy : Polynomial (Polynomial K)),
      (hx.eval 1 = x ∧ ∀ i : ℕ, hx.coeff i ∈ G i) → (hy.eval 1 = y ∧ ∀ i : ℕ, hy.coeff i ∈ G i) →
      ((hx + hy).eval 1 = x + y ∧ ∀ i : ℕ, (hx + hy).coeff i ∈ G i) := by
    intro x y hx hy h1 h2
    refine ⟨by rw [eval_add, h1.1, h2.1], fun i => ?_⟩
    rw [coeff_add]
    exact add_mem (h1.2 _) (h2.2 _)
  obtain ⟨P, hP, -⟩ := huniq (u * 1) (memL 1)
  obtain ⟨Q, hQ, -⟩ := huniq (u * X) (memL X)
  have key : Q * Q = P * (P * P + Q) := by
    have d1 := dmul _ _ _ _ hP (dadd _ _ _ _ (dmul _ _ _ _ hP hP) hQ)
    have d2 := dmul _ _ _ _ hQ hQ
    have e : u * 1 * (u * 1 * (u * 1) + u * X) = u * X * (u * X) := by
      rw [hu]; ring
    rw [e] at d1
    have m : u * X * (u * X) ∈ OMA.S_mo_97210.loopSet (⊤ : NonUnitalSubring K) := by
      rw [mul_assoc]; exact memL _
    obtain ⟨h0, -, hh0⟩ := huniq _ m
    rw [hh0 _ d1, hh0 _ d2]
  have hu0 : u ≠ 0 := by
    intro h
    have := congrArg (fun p : K[X] => p.coeff 2) h
    simp [hu, coeff_X] at this
  have hP0 : P ≠ 0 := by
    intro h
    have := hP.1
    rw [h, eval_zero, mul_one] at this
    exact hu0 this.symm
  obtain ⟨y, hy1, hy2⟩ := intg P Q hP0 key
  have hy1e : y.eval 1 = X := by
    have := hQ.1
    rw [hy1, eval_mul, hP.1, mul_one, mul_comm u] at this
    exact mul_right_cancel₀ hu0 this
  have hc0 : P.coeff 0 = 0 := by
    have := hP.2 0
    rw [hG0] at this
    exact (AddSubgroup.mem_bot).1 this
  have hy0 : y.coeff 0 * (y.coeff 0 - 1) = 0 := by
    have := hc0
    rw [hy2, coeff_sub, mul_coeff_zero] at this
    linear_combination this
  have side : ∀ r : K, r * r - r = 0 →
      (Polynomial.map (Polynomial.evalRingHom r) y = 0 ∨
        Polynomial.map (Polynomial.evalRingHom r) y = 1) ∧
      (Polynomial.map (Polynomial.evalRingHom r) y).eval 1 = r := by
    intro r hr
    set φ := Polynomial.mapRingHom (Polynomial.evalRingHom r) with hφ
    have hφP : φ P = 0 := by
      ext k
      rw [hφ, coe_mapRingHom, coeff_map, coeff_zero]
      obtain ⟨q, -, hq⟩ := hGsub k _ (hP.2 k)
      rw [coe_evalRingHom, hq, eval_mul]
      simp only [eval_sub, eval_pow, eval_X, mul_eq_zero]
      left; linear_combination hr
    have e2 := congrArg φ hy2
    rw [hφP, map_sub, map_mul] at e2
    have e3 : φ y * (φ y - 1) = 0 := by linear_combination -e2
    refine ⟨?_, ?_⟩
    · rcases mul_eq_zero.1 e3 with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    · rw [eval_map]
      have := Polynomial.eval₂_hom (Polynomial.evalRingHom r) (1 : K[X]) (p := y)
      rw [map_one] at this
      rw [this, hy1e, coe_evalRingHom, eval_X]
  obtain ⟨s0, v0⟩ := side 0 (by ring)
  obtain ⟨s1, v1⟩ := side 1 (by ring)
  have a0 : (y.coeff 0).eval 0 = 0 := by
    rcases s0 with h | h
    · have := congrArg (fun p : K[X] => p.coeff 0) h
      simpa [coeff_map] using this
    · rw [h, eval_one] at v0; exact absurd v0 one_ne_zero
  have a1 : (y.coeff 0).eval 1 = 1 := by
    rcases s1 with h | h
    · rw [h, eval_zero] at v1; exact absurd v1.symm one_ne_zero
    · have := congrArg (fun p : K[X] => p.coeff 0) h
      simpa [coeff_map] using this
  rcases mul_eq_zero.1 hy0 with h | h
  · rw [h, eval_zero] at a1; exact zero_ne_one a1
  · rw [sub_eq_zero.1 h, eval_one] at a0; exact one_ne_zero a0

end OMA.W202b

theorem OMA.solution : type_of% @OMA.S_mo_97210.main := by
  intro hall
  obtain ⟨G, hG0, hGsub, huniq, hmul⟩ := hall (ULift ℚ) (⊤ : NonUnitalSubring (ULift ℚ))
  exact OMA.W202b.core G hG0 hGsub huniq hmul

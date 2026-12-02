import OMAStatements.S_mo_94072
import Mathlib

namespace OMA.W294

open MvPolynomial

theorem ev {a n : ℕ} (g : Fin n → MvPolynomial (Fin a) ℂ) (t : Fin a → ℂ)
    (p : MvPolynomial (Fin n) ℂ) :
    aeval t (aeval g p) = aeval (fun i => aeval t (g i)) p :=
  comp_aeval_apply g (aeval t) p

theorem vanishing_range {a n : ℕ} (g : Fin n → MvPolynomial (Fin a) ℂ) :
    vanishingIdeal ℂ (Set.range fun t : Fin a → ℂ => fun i => aeval t (g i)) =
      RingHom.ker (aeval g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin a) ℂ) := by
  ext p
  rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
  constructor
  · intro h
    apply MvPolynomial.funext
    intro t
    have := h _ ⟨t, rfl⟩
    rw [← ev] at this
    simpa using this
  · rintro h _ ⟨t, rfl⟩
    rw [← ev]
    rw [h]; simp

theorem dim_range {a n : ℕ} (g : Fin n → MvPolynomial (Fin a) ℂ)
    (hs : Function.Surjective (aeval g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin a) ℂ)) :
    OMA.S_mo_94072.dim (Set.range fun t : Fin a → ℂ => fun i => aeval t (g i)) =
      ((a : ℕ) : WithBot ℕ∞) := by
  unfold OMA.S_mo_94072.dim
  rw [vanishing_range]
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective hs).toRingEquiv]
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

noncomputable def gV : Fin 3 → MvPolynomial (Fin 2) ℂ := ![X 0, X 0 * X 1, X 1]

noncomputable def gF : Fin 3 → MvPolynomial (Fin 1) ℂ := ![0, 0, X 0]

noncomputable def V : Set (Fin 3 → ℂ) :=
  Set.range fun t : Fin 2 → ℂ => fun i => aeval t (gV i)

theorem surjV : Function.Surjective
    (aeval gV : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨X 0, by simp [gV]⟩
  · exact ⟨X 2, by simp [gV]⟩

theorem surjF : Function.Surjective
    (aeval gF : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exact ⟨X 2, by simp [gF]⟩

theorem V_eq : V = zeroLocus ℂ (RingHom.ker
    (aeval gV : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ)) := by
  ext v
  rw [mem_zeroLocus_iff]
  constructor
  · rintro ⟨t, rfl⟩ p hp
    rw [← ev]
    rw [RingHom.mem_ker] at hp
    rw [hp]; simp
  · intro h
    have hm : (X 1 - X 0 * X 2 : MvPolynomial (Fin 3) ℂ) ∈ RingHom.ker
        (aeval gV : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) := by
      rw [RingHom.mem_ker]; simp [gV]
    have h1 := h _ hm
    simp at h1
    refine ⟨![v 0, v 2], ?_⟩
    funext i
    fin_cases i <;> simp [gV]
    linear_combination -h1

theorem img_vanish :
    vanishingIdeal ℂ (OMA.S_mo_94072.proj (show 2 ≤ 3 by norm_num) '' V) = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [mem_vanishingIdeal_iff] at hp
  rw [Ideal.mem_bot]
  have hX : (X 0 : MvPolynomial (Fin 2) ℂ) * p = 0 := by
    apply MvPolynomial.funext
    intro x
    by_cases h0 : x 0 = 0
    · simp [h0]
    · have : x ∈ OMA.S_mo_94072.proj (show 2 ≤ 3 by norm_num) '' V := by
        refine ⟨fun i => aeval ![x 0, x 1 / x 0] (gV i), ⟨_, rfl⟩, ?_⟩
        funext i
        fin_cases i
        · simp [OMA.S_mo_94072.proj, gV]
        · simp [OMA.S_mo_94072.proj, gV]
          field_simp
      have h2 := hp x this
      rw [map_mul]
      change _ * aeval x p = _
      rw [h2]; simp
  rcases mul_eq_zero.mp hX with h | h
  · exact absurd h (X_ne_zero 0)
  · exact h

theorem fiber_eq : V ∩ OMA.S_mo_94072.proj (show 2 ≤ 3 by norm_num) ⁻¹' {0} =
    Set.range fun t : Fin 1 → ℂ => fun i => aeval t (gF i) := by
  ext v
  constructor
  · rintro ⟨⟨t, rfl⟩, hv⟩
    have h0 := congrFun hv 0
    simp [OMA.S_mo_94072.proj, gV] at h0
    refine ⟨![t 1], ?_⟩
    funext i
    fin_cases i <;> simp [gF, gV, h0]
  · rintro ⟨t, rfl⟩
    refine ⟨⟨![0, t 0], ?_⟩, ?_⟩
    · funext i
      fin_cases i <;> simp [gF, gV]
    · funext i
      fin_cases i <;> simp [gF, OMA.S_mo_94072.proj]

end OMA.W294

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_94072.main := by
  intro h
  have hV := OMA.W294.dim_range OMA.W294.gV OMA.W294.surjV
  have hF := OMA.W294.dim_range OMA.W294.gF OMA.W294.surjF
  have hI : OMA.S_mo_94072.dim (OMA.S_mo_94072.proj (show 2 ≤ 3 by norm_num) '' OMA.W294.V)
      = ((2 : ℕ) : WithBot ℕ∞) := by
    unfold OMA.S_mo_94072.dim
    rw [OMA.W294.img_vanish, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  have hprime : (vanishingIdeal ℂ OMA.W294.V).IsPrime := by
    unfold OMA.W294.V
    rw [OMA.W294.vanishing_range]
    exact RingHom.ker_isPrime _
  have hmem : (0 : Fin 2 → ℂ) ∈ OMA.S_mo_94072.proj (show 2 ≤ 3 by norm_num) '' OMA.W294.V := by
    refine ⟨fun i => aeval 0 (OMA.W294.gV i), ⟨0, rfl⟩, ?_⟩
    funext i
    fin_cases i <;> simp [OMA.S_mo_94072.proj, OMA.W294.gV]
  have := h ℂ 3 2 (by norm_num) OMA.W294.V 2 2 ⟨_, OMA.W294.V_eq⟩ hprime hV hI 0 hmem
  rw [OMA.W294.fiber_eq, hF] at this
  norm_num at this


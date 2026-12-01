import OMAStatements.S_mo_233089

namespace OMA.Proof_mo_233089

open OMA.S_mo_233089
open Filter MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

private noncomputable def householder {n : ℕ} (w₁ w₂ : Space n)
    (_hw₁ : ‖w₁‖ = 1) (_hw₂ : ‖w₂‖ = 1) : Space n ≃ₗᵢ[ℝ] Space n :=
  if h : w₁ = w₂ then LinearIsometryEquiv.refl ℝ (Space n)
  else
    let z : Space n := w₁ - w₂
    let hz : z ≠ 0 := sub_ne_zero.mpr h
    let hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    let fFun : Space n → Space n := fun x => x - (2 * ⟪z, x⟫_ℝ / ‖z‖ ^ 2) • z
    let fMap : Space n →ₗ[ℝ] Space n :=
      { toFun := fFun
        map_add' := fun x y => by
          simp only [fFun, inner_add_right, mul_add, add_div, add_smul]
          abel
        map_smul' := fun c x => by
          simp only [fFun, inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
          congr 1
          ring }
    have hf_invol : ∀ x : Space n, fMap (fMap x) = x := fun x => by
      dsimp [fMap, fFun]
      have hzz : ⟪z, z⟫_ℝ = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
      have hinner : ⟪z, x - (2 * ⟪z, x⟫_ℝ / ‖z‖ ^ 2) • z⟫_ℝ = -⟪z, x⟫_ℝ := by
        rw [inner_sub_right, inner_smul_right, hzz]
        field_simp [hz2]
        ring
      rw [hinner, sub_sub, ← add_smul]
      have hcoeff : (2 * ⟪z, x⟫_ℝ / ‖z‖ ^ 2 + 2 * -⟪z, x⟫_ℝ / ‖z‖ ^ 2) = 0 := by ring
      rw [hcoeff, zero_smul, sub_zero]
    have hnorm : ∀ x : Space n, ‖fMap x‖ = ‖x‖ := fun x => by
      dsimp [fMap, fFun]
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
        real_inner_comm x z]
      have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have halg : ∀ a b c : ℝ, c ≠ 0 →
          a ^ 2 - 2 * (2 * b / c ^ 2 * b) + (2 * b / c ^ 2) ^ 2 * c ^ 2 = a ^ 2 := by
        intro a b c hc
        rw [div_pow]
        field_simp [hc]
        ring
      exact halg ‖x‖ ⟪x, z⟫_ℝ ‖z‖ hz0
    { toLinearEquiv :=
        { toFun := fMap
          invFun := fMap
          left_inv := hf_invol
          right_inv := hf_invol
          map_add' := fMap.map_add
          map_smul' := fMap.map_smul }
      norm_map' := hnorm }

private lemma householder_apply {n : ℕ} (w₁ w₂ : Space n)
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) :
    householder w₁ w₂ hw₁ hw₂ w₁ = w₂ := by
  dsimp [householder]
  split_ifs with h
  · simpa using h
  · set z : Space n := w₁ - w₂
    have hz : z ≠ 0 := sub_ne_zero.mpr h
    have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    have h12 : ⟪w₁ - w₂, w₁ + w₂⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hw₁, hw₂, real_inner_comm w₂ w₁]
      ring
    have h2z : 2 * ⟪z, w₁⟫_ℝ = ‖z‖ ^ 2 := by
      have hsum : (2 : ℝ) • w₁ = (w₁ - w₂) + (w₁ + w₂) := by
        module
      have hin : ⟪z, (2 : ℝ) • w₁⟫_ℝ = ⟪z, w₁ - w₂⟫_ℝ + ⟪z, w₁ + w₂⟫_ℝ := by
        rw [hsum, inner_add_right]
      rw [inner_smul_right] at hin
      have hzz : ⟪z, w₁ - w₂⟫_ℝ = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
      rw [hin, hzz, h12, add_zero]
    change w₁ - (2 * ⟪z, w₁⟫_ℝ / ‖z‖ ^ 2) • z = w₂
    rw [h2z, div_self hz2, one_smul]
    simp [z]

private lemma energy_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n)) (d : Fin (n + 1) → ℝ)
    (hd : StrictMono d) (u : Fin (n + 1) → Space n) (r : ℕ) (hr : 1 ≤ r)
    (hu0 : ⟪u 0, b 0⟫_ℝ ≠ 0) :
    sInf (energy b d u r '' {x | ‖x‖ = 1}) - d 0 ≠ 0 := by
  let ε : ℝ := d ⟨1, by omega⟩ - d 0
  have hε : 0 < ε := by
    refine sub_pos.mpr (hd ?_)
    rw [Fin.lt_def, Fin.val_zero]
    dsimp
    omega
  let α : ℝ := ⟪u 0, b 0⟫_ℝ
  have hα : 0 < α ^ 2 := sq_pos_of_ne_zero hu0
  let θ : ℝ := min 1 (ε / (2 * (‖u 0‖ ^ 2 + 1)))
  have hθ_pos : 0 < θ := lt_min one_pos (div_pos hε (by positivity))
  have hθ_le_one : θ ≤ 1 := min_le_left _ _
  have hθ_le_eps : θ * ‖u 0‖ ^ 2 ≤ ε / 2 := by
    have h1 : θ ≤ ε / (2 * (‖u 0‖ ^ 2 + 1)) := min_le_right _ _
    have h2 : θ * (‖u 0‖ ^ 2 + 1) ≤ ε / 2 := by
      calc
        θ * (‖u 0‖ ^ 2 + 1) ≤ (ε / (2 * (‖u 0‖ ^ 2 + 1))) * (‖u 0‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ε / 2 := by field_simp
    nlinarith [sq_nonneg ‖u 0‖]
  let η : ℝ := min (ε / 2) ((θ / 2) * α ^ 2)
  have hη : 0 < η := lt_min (half_pos hε) (mul_pos (half_pos hθ_pos) hα)
  have hmem : (energy b d u r '' {x | ‖x‖ = 1}).Nonempty := by
    refine ⟨energy b d u r (b 0), b 0, ?_, rfl⟩
    exact b.orthonormal.1 0
  have hle_all : ∀ z ∈ energy b d u r '' {x | ‖x‖ = 1}, d 0 + η ≤ z := by
    rintro z ⟨x, hx, rfl⟩
    simp only [Set.mem_setOf_eq] at hx
    let a : ℝ := ⟪b 0, x⟫_ℝ
    let y : Space n := x - a • b 0
    have hy_inner : ⟪b 0, y⟫_ℝ = 0 := by
      dsimp [y, a]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 0]
      ring
    have hy_sq : ‖y‖ ^ 2 + a ^ 2 = 1 := by
      dsimp [y, a]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, b.orthonormal.1 0, hx,
        inner_smul_right, real_inner_comm x (b 0)]
      ring
    have hparseval : ∑ i : Fin (n + 1), ⟪b i, x⟫_ℝ ^ 2 = 1 := by
      have hp := b.sum_sq_norm_inner_right x
      simp only [Real.norm_eq_abs, sq_abs, hx, one_pow] at hp
      exact hp
    have hsum_diff : (∑ i : Fin (n + 1), d i * ⟪b i, x⟫_ℝ ^ 2) - d 0 =
        ∑ i : Fin (n + 1), (d i - d 0) * ⟪b i, x⟫_ℝ ^ 2 := by
      calc
        (∑ i : Fin (n + 1), d i * ⟪b i, x⟫_ℝ ^ 2) - d 0
            = (∑ i : Fin (n + 1), d i * ⟪b i, x⟫_ℝ ^ 2) - d 0 * ∑ i : Fin (n + 1), ⟪b i, x⟫_ℝ ^ 2 := by
              rw [hparseval, mul_one]
        _ = ∑ i : Fin (n + 1), (d i * ⟪b i, x⟫_ℝ ^ 2 - d 0 * ⟪b i, x⟫_ℝ ^ 2) := by
              rw [Finset.mul_sum, Finset.sum_sub_distrib]
        _ = ∑ i : Fin (n + 1), (d i - d 0) * ⟪b i, x⟫_ℝ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => by ring
    have hspec : ε * ‖y‖ ^ 2 ≤ (∑ i : Fin (n + 1), d i * ⟪b i, x⟫_ℝ ^ 2) - d 0 := by
      rw [hsum_diff]
      have hterm : ∀ i : Fin (n + 1),
          (if i = 0 then (0 : ℝ) else ε * ⟪b i, x⟫_ℝ ^ 2) ≤ (d i - d 0) * ⟪b i, x⟫_ℝ ^ 2 := by
        intro i
        by_cases hi : i = 0
        · subst hi; simp
        · rw [if_neg hi]
          have h1le : (⟨1, by omega⟩ : Fin (n + 1)) ≤ i := by
            change 1 ≤ i.val
            have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
            omega
          have hdi : ε ≤ d i - d 0 := sub_le_sub_right (hd.monotone h1le) (d 0)
          exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
      have hsum_ineq : (∑ i : Fin (n + 1), if i = 0 then (0 : ℝ) else ε * ⟪b i, x⟫_ℝ ^ 2) ≤
          ∑ i : Fin (n + 1), (d i - d 0) * ⟪b i, x⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i
      have hleft : (∑ i : Fin (n + 1), if i = 0 then (0 : ℝ) else ε * ⟪b i, x⟫_ℝ ^ 2) =
          ε * ‖y‖ ^ 2 := by
        have hsplit : (∑ i : Fin (n + 1), ⟪b i, x⟫_ℝ ^ 2) =
            ⟪b 0, x⟫_ℝ ^ 2 + ∑ i : Fin (n + 1), if i = 0 then (0 : ℝ) else ⟪b i, x⟫_ℝ ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => ⟪b i, x⟫_ℝ ^ 2)
            (Finset.mem_univ (0 : Fin (n + 1)))]
          congr 1
          rw [← Finset.add_sum_erase Finset.univ
            (fun i => if i = 0 then (0 : ℝ) else ⟪b i, x⟫_ℝ ^ 2)
            (Finset.mem_univ (0 : Fin (n + 1)))]
          rw [if_pos rfl, zero_add]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [if_neg (Finset.mem_erase.mp hi).1]
        have hy_sum : (∑ i : Fin (n + 1), if i = 0 then (0 : ℝ) else ⟪b i, x⟫_ℝ ^ 2) = ‖y‖ ^ 2 := by
          linarith [hparseval, hy_sq]
        calc
          (∑ i : Fin (n + 1), if i = 0 then (0 : ℝ) else ε * ⟪b i, x⟫_ℝ ^ 2)
              = ∑ i : Fin (n + 1), ε * (if i = 0 then (0 : ℝ) else ⟪b i, x⟫_ℝ ^ 2) := by
                refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          _ = ε * ∑ i : Fin (n + 1), if i = 0 then (0 : ℝ) else ⟪b i, x⟫_ℝ ^ 2 := by
                rw [Finset.mul_sum]
          _ = ε * ‖y‖ ^ 2 := by rw [hy_sum]
      linarith
    have h0mem : (0 : Fin (n + 1)) ∈
        (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < r) := by
      simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_zero, true_and]
      omega
    have hproj : ⟪u 0, x⟫_ℝ ^ 2 ≤
        ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < r), ⟪u j, x⟫_ℝ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin (n + 1) => ⟪u j, x⟫_ℝ ^ 2)
        (fun j _ => sq_nonneg _) h0mem
    have hux_decomp : ⟪u 0, x⟫_ℝ = a * α + ⟪u 0, y⟫_ℝ := by
      have hx_eq : x = a • b 0 + y := by dsimp [y]; abel
      conv_lhs => rw [hx_eq]
      rw [inner_add_right, inner_smul_right]
    have hcs : ⟪u 0, y⟫_ℝ ^ 2 ≤ ‖u 0‖ ^ 2 * ‖y‖ ^ 2 := by
      have h1 : |⟪u 0, y⟫_ℝ| ≤ ‖u 0‖ * ‖y‖ := abs_real_inner_le_norm (u 0) y
      have h2 : |⟪u 0, y⟫_ℝ| ^ 2 ≤ (‖u 0‖ * ‖y‖) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg ⟪u 0, y⟫_ℝ, mul_nonneg (norm_nonneg (u 0)) (norm_nonneg y)]) h1
      rw [sq_abs, mul_pow] at h2
      exact h2
    have hsq_ineq : (1 / 2 : ℝ) * (a * α) ^ 2 - ⟪u 0, y⟫_ℝ ^ 2 ≤ ⟪u 0, x⟫_ℝ ^ 2 := by
      rw [hux_decomp]
      nlinarith [sq_nonneg (a * α + 2 * ⟪u 0, y⟫_ℝ)]
    have hproj_theta : (θ / 2) * α ^ 2 * a ^ 2 - θ * ‖u 0‖ ^ 2 * ‖y‖ ^ 2 ≤ ⟪u 0, x⟫_ℝ ^ 2 := by
      have h1 : θ * ((1 / 2 : ℝ) * (a * α) ^ 2 - ⟪u 0, y⟫_ℝ ^ 2) ≤ θ * ⟪u 0, x⟫_ℝ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_ineq hθ_pos.le
      have h2 : θ * ⟪u 0, x⟫_ℝ ^ 2 ≤ ⟪u 0, x⟫_ℝ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hθ_le_one
      have h3 : θ * ⟪u 0, y⟫_ℝ ^ 2 ≤ θ * (‖u 0‖ ^ 2 * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hθ_pos.le
      linarith [show θ * ((1 / 2 : ℝ) * (a * α) ^ 2) = (θ / 2) * α ^ 2 * a ^ 2 by ring]
    have hfinal : d 0 + η ≤ energy b d u r x := by
      dsimp [energy]
      have hcomb : η ≤ (ε / 2) * ‖y‖ ^ 2 + (θ / 2) * α ^ 2 * a ^ 2 := by
        have h1 : η * ‖y‖ ^ 2 ≤ (ε / 2) * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        have h2 : η * a ^ 2 ≤ (θ / 2) * α ^ 2 * a ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        have hsum : η * (‖y‖ ^ 2 + a ^ 2) ≤ (ε / 2) * ‖y‖ ^ 2 + (θ / 2) * α ^ 2 * a ^ 2 := by
          linarith
        simpa [hy_sq] using hsum
      have hyeps : (ε / 2) * ‖y‖ ^ 2 ≤ (ε - θ * ‖u 0‖ ^ 2) * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [hθ_le_eps]) (sq_nonneg _)
      linarith
    exact hfinal
  have hinf : d 0 + η ≤ sInf (energy b d u r '' {x | ‖x‖ = 1}) := le_csInf hmem hle_all
  linarith

private lemma zero_measure_inner_eq_zero {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n))
    (ν : Measure (Fin (n + 1) → Space n)) [IsProbabilityMeasure ν]
    (horth : ∀ᵐ u ∂ν, Orthonormal ℝ u)
    (hinv : ∀ R : Space n ≃ₗᵢ[ℝ] Space n,
      Measure.map (fun u : Fin (n + 1) → Space n => fun i => R (u i)) ν = ν) :
    ν {u : Fin (n + 1) → Space n | ⟪u 0, b 0⟫_ℝ = 0} = 0 := by
  let E0 : Set (Fin (n + 1) → Space n) := {u | ⟪u 0, b 0⟫_ℝ = 0}
  have hE0_meas : MeasurableSet E0 := by
    have hcont : Continuous (fun u : Fin (n + 1) → Space n => ⟪u 0, b 0⟫_ℝ) :=
      (continuous_apply 0).inner continuous_const
    exact (isClosed_singleton.preimage hcont).measurableSet
  have hEv_eq : ∀ v : Space n, ‖v‖ = 1 →
      ν {u : Fin (n + 1) → Space n | ⟪u 0, v⟫_ℝ = 0} = ν E0 := by
    intro v hv
    let R : Space n ≃ₗᵢ[ℝ] Space n := householder v (b 0) hv (b.orthonormal.1 0)
    have hRv : R v = b 0 := householder_apply v (b 0) hv (b.orthonormal.1 0)
    let mapR : (Fin (n + 1) → Space n) → (Fin (n + 1) → Space n) := fun u i => R (u i)
    have hcontR : Continuous mapR :=
      continuous_pi fun i => R.continuous.comp (continuous_apply i)
    have hpre : mapR ⁻¹' E0 = {u : Fin (n + 1) → Space n | ⟪u 0, v⟫_ℝ = 0} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_setOf_eq, E0, mapR]
      rw [← hRv, R.inner_map_map]
    rw [← hpre, ← Measure.map_apply hcontR.measurable hE0_meas, hinv R]
  let w : ℝ → Space n := fun t => ∑ i : Fin (n + 1), t ^ i.val • b i
  have hw_ne : ∀ t : ℝ, w t ≠ 0 := by
    intro t ht
    have h0 : ⟪b 0, w t⟫_ℝ = 0 := by rw [ht, inner_zero_right]
    have h1 : ⟪b 0, w t⟫_ℝ = 1 := by
      dsimp [w]
      rw [inner_sum]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [b.orthonormal.1 0]
      · intro i _ hne
        rw [inner_smul_right, b.orthonormal.2 hne.symm, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    linarith
  let v : ℝ → Space n := fun t => (‖w t‖)⁻¹ • w t
  have hv_norm : ∀ t : ℝ, ‖v t‖ = 1 := fun t => by
    dsimp [v]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne t))]
  let E : ℕ → Set (Fin (n + 1) → Space n) := fun k => {u | ⟪u 0, v (k : ℝ)⟫_ℝ = 0}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k => by
    have hcont : Continuous (fun u : Fin (n + 1) → Space n => ⟪u 0, v (k : ℝ)⟫_ℝ) :=
      (continuous_apply 0).inner continuous_const
    exact (isClosed_singleton.preimage hcont).measurableSet
  have hbound_ae : ∀ N : ℕ, ∀ᵐ u ∂ν,
      (∑ k ∈ Finset.range N, (E k).indicator (fun _ => (1 : ℝ≥0∞)) u) ≤ (n : ℝ≥0∞) := by
    intro N
    filter_upwards [horth] with u hu
    have hu0 : u 0 ≠ 0 := by
      intro h0
      have hnorm1 := hu.1 0
      rw [h0, norm_zero] at hnorm1
      linarith
    let P : Polynomial ℝ := ∑ i : Fin (n + 1), Polynomial.C ⟪u 0, b i⟫_ℝ * Polynomial.X ^ i.val
    have hP_ne : P ≠ 0 := by
      intro hP0
      have hall : ∀ i : Fin (n + 1), ⟪u 0, b i⟫_ℝ = 0 := by
        intro i
        have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff i.val) hP0
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_zero] at hcoeff
        rw [Finset.sum_eq_single i] at hcoeff
        · simpa using hcoeff
        · intro j _ hne
          rw [if_neg (fun h => hne (Fin.ext h.symm))]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hnorm : ‖u 0‖ ^ 2 = 0 := by
        have hp := b.sum_sq_norm_inner_right (u 0)
        simp only [Real.norm_eq_abs, sq_abs] at hp
        rw [← hp]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_comm, hall i, zero_pow two_ne_zero]
      have h0 : ‖u 0‖ = 0 := sq_eq_zero_iff.mp hnorm
      exact hu0 (norm_eq_zero.mp h0)
    have hP_deg : P.natDegree ≤ n :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    let S : Finset ℕ := (Finset.range N).filter (fun k => u ∈ E k)
    have hS_card : S.card ≤ n := by
      let Z : Finset ℝ := S.image (Nat.cast : ℕ → ℝ)
      have hZ_sub : Z.val ⊆ P.roots := by
        intro t ht
        rw [Finset.mem_val, Finset.mem_image] at ht
        rcases ht with ⟨k, hk, rfl⟩
        rw [Finset.mem_filter] at hk
        have hinner0 : ⟪u 0, v (k : ℝ)⟫_ℝ = 0 := hk.2
        have hw0 : ⟪u 0, w (k : ℝ)⟫_ℝ = 0 := by
          dsimp [v] at hinner0
          rw [inner_smul_right] at hinner0
          exact (mul_eq_zero.mp hinner0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hw_ne _)))
        have heval : P.eval (k : ℝ) = 0 := by
          dsimp [P]
          simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          dsimp [w] at hw0
          rw [inner_sum] at hw0
          simp only [inner_smul_right] at hw0
          simpa [mul_comm] using hw0
        exact Polynomial.mem_roots'.mpr ⟨hP_ne, heval⟩
      have hZ_card : Z.card = S.card :=
        Finset.card_image_of_injective S Nat.cast_injective
      calc
        S.card = Z.card := hZ_card.symm
        _ ≤ P.natDegree := Polynomial.card_le_degree_of_subset_roots hZ_sub
        _ ≤ n := hP_deg
    have hind : (∑ k ∈ Finset.range N, (E k).indicator (fun _ => (1 : ℝ≥0∞)) u) = (S.card : ℝ≥0∞) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : u ∈ E k
      · simp [hk]
      · simp [hk]
    rw [hind]
    exact Nat.cast_le.mpr hS_card
  have hN_ineq : ∀ N : ℕ, (N : ℝ≥0∞) * ν E0 ≤ (n : ℝ≥0∞) := by
    intro N
    calc
      (N : ℝ≥0∞) * ν E0 = ∑ k ∈ Finset.range N, ν (E k) := by
        calc
          (N : ℝ≥0∞) * ν E0 = ∑ _k ∈ Finset.range N, ν E0 := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ k ∈ Finset.range N, ν (E k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            exact (hEv_eq (v (k : ℝ)) (hv_norm (k : ℝ))).symm
      _ = ∑ k ∈ Finset.range N, ∫⁻ u, (E k).indicator (fun _ => (1 : ℝ≥0∞)) u ∂ν := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_indicator (hE_meas k), lintegral_one, Measure.restrict_apply .univ,
          Set.univ_inter]
      _ = ∫⁻ u, (∑ k ∈ Finset.range N, (E k).indicator (fun _ => (1 : ℝ≥0∞)) u) ∂ν := by
        rw [lintegral_finsetSum]
        intro k _
        exact measurable_const.indicator (hE_meas k)
      _ ≤ ∫⁻ _ : Fin (n + 1) → Space n, (n : ℝ≥0∞) ∂ν :=
        lintegral_mono_ae (hbound_ae N)
      _ = (n : ℝ≥0∞) := by
        rw [lintegral_const, measure_univ, mul_one]
  by_contra hp
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hp (ENNReal.natCast_ne_top n)
  exact not_lt_of_ge (hN_ineq N) hN

private theorem main_proved :
    ∀ m : ℕ → ℕ, (∀ k, m k ≤ k) →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ≤ (m k : ℝ)) →
    ∀ᶠ n : ℕ in atTop,
      ∀ (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n)) (d : Fin (n + 1) → ℝ),
        StrictMono d →
        ∀ ν : Measure (Fin (n + 1) → Space n), IsProbabilityMeasure ν →
          (∀ᵐ u ∂ν, Orthonormal ℝ u) →
          (∀ R : Space n ≃ₗᵢ[ℝ] Space n,
            Measure.map (fun u : Fin (n + 1) → Space n => fun i => R (u i)) ν = ν) →
          ν {u | sInf (energy b d u (m (n + 1)) '' {x | ‖x‖ = 1}) - d 0 = 0} = 0 := by
  rintro m _ ⟨c, hc_pos, hmc⟩
  rw [eventually_atTop] at hmc ⊢
  rcases hmc with ⟨K, hK⟩
  refine ⟨max K (Nat.ceil (1 / c) + 1), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hm_ge : 1 ≤ m (n + 1) := by
    have hKn : K ≤ n + 1 := by omega
    have hcm : c * ((n + 1 : ℕ) : ℝ) ≤ (m (n + 1) : ℝ) := hK (n + 1) hKn
    have h1c : (1 / c : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have hceil : (Nat.ceil (1 / c) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right K _) hn)
      have hle := Nat.le_ceil (1 / c)
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have h1cm : (1 : ℝ) ≤ (m (n + 1) : ℝ) := by
      calc
        (1 : ℝ) = c * (1 / c) := by field_simp [hc_pos.ne']
        _ ≤ c * ((n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1c hc_pos.le
        _ ≤ (m (n + 1) : ℝ) := hcm
    exact_mod_cast h1cm
  intro b d hd ν _ horth hinv
  have hsub : {u : Fin (n + 1) → Space n |
      sInf (energy b d u (m (n + 1)) '' {x | ‖x‖ = 1}) - d 0 = 0} ⊆
      {u : Fin (n + 1) → Space n | ⟪u 0, b 0⟫_ℝ = 0} := by
    intro u hu
    by_contra hu0
    exact energy_lower_bound hn1 b d hd u (m (n + 1)) hm_ge hu0 hu
  exact measure_mono_null hsub (zero_measure_inner_eq_zero b ν horth hinv)

end OMA.Proof_mo_233089

theorem OMA.solution : type_of% @OMA.S_mo_233089.main :=
  OMA.Proof_mo_233089.main_proved

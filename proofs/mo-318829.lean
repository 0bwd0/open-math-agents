import OMAStatements.S_mo_318829

/-!
# Proof of MathOverflow 318829: Partial first moment of the Skellam distribution
-/

namespace OMA.S_mo_318829

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma poissonMass_eq (μ : ℝ≥0) (n : ℕ) :
    poissonMass μ n = Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / (n.factorial : ℝ) :=
  poissonMeasure_real_singleton μ n

private lemma poissonMass_nonneg (μ : ℝ≥0) (n : ℕ) : 0 ≤ poissonMass μ n := by
  rw [poissonMass_eq]
  positivity

private lemma poissonMass_succ (μ : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * poissonMass μ (n + 1) = (μ : ℝ) * poissonMass μ n := by
  rw [poissonMass_eq, poissonMass_eq, Nat.factorial_succ]
  push_cast
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]
  ring

private lemma summable_poissonMass (μ : ℝ≥0) : Summable (poissonMass μ) := by
  have h : poissonMass μ = fun n => Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / (n.factorial : ℝ) :=
    funext (poissonMass_eq μ)
  rw [h]
  exact (hasSum_one_poissonMeasure μ).summable

private lemma summable_mul_poissonMass (μ : ℝ≥0) :
    Summable (fun n : ℕ => (n : ℝ) * poissonMass μ n) := by
  have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * poissonMass μ (n + 1)) := by
    simpa only [poissonMass_succ] using (summable_poissonMass μ).mul_left (μ : ℝ)
  exact (summable_nat_add_iff 1).mp h1

private lemma skellam_inj : Function.Injective (fun z : ℕ × ℕ => (z.2 + z.1, z.2)) := by
  rintro ⟨k₁, y₁⟩ ⟨k₂, y₂⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (by omega) h.2

private lemma summable_shift_mul (f g : ℕ → ℝ)
    (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) :
    Summable (fun z : ℕ × ℕ => f (z.2 + z.1) * g z.2) := by
  have hfn : Summable (fun n : ℕ => ‖f n‖) :=
    hf.congr fun n => (Real.norm_of_nonneg (hf0 n)).symm
  have hgn : Summable (fun n : ℕ => ‖g n‖) :=
    hg.congr fun n => (Real.norm_of_nonneg (hg0 n)).symm
  exact (summable_mul_of_summable_norm hfn hgn).comp_injective skellam_inj

private lemma bessel0_eq (μ₁ μ₂ : ℝ≥0) :
    Real.exp (-((μ₁ : ℝ) + μ₂)) * ((μ₂ : ℝ) * besselI 0 (2 * Real.sqrt ((μ₁ : ℝ) * μ₂))) =
      (μ₂ : ℝ) * ∑' y : ℕ, poissonMass μ₁ y * poissonMass μ₂ y := by
  set r := Real.sqrt ((μ₁ : ℝ) * μ₂)
  have hr_sq : r ^ 2 = (μ₁ : ℝ) * μ₂ := Real.sq_sqrt (by positivity)
  rw [besselI, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [poissonMass_eq, poissonMass_eq]
  have hpow : (2 * r / 2) ^ (2 * y + 0) = (μ₁ : ℝ) ^ y * (μ₂ : ℝ) ^ y := by
    have h1 : 2 * r / 2 = r := by ring
    rw [h1, add_zero, pow_mul, hr_sq, mul_pow]
  rw [hpow, add_zero, neg_add, Real.exp_add]
  ring

private lemma bessel1_eq (μ₁ μ₂ : ℝ≥0) :
    Real.exp (-((μ₁ : ℝ) + μ₂)) *
        (Real.sqrt ((μ₁ : ℝ) * μ₂) * besselI 1 (2 * Real.sqrt ((μ₁ : ℝ) * μ₂))) =
      (μ₁ : ℝ) * ∑' y : ℕ, poissonMass μ₁ y * poissonMass μ₂ (y + 1) := by
  set r := Real.sqrt ((μ₁ : ℝ) * μ₂)
  have hr_sq : r ^ 2 = (μ₁ : ℝ) * μ₂ := Real.sq_sqrt (by positivity)
  rw [besselI, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [poissonMass_eq, poissonMass_eq]
  have hpow : r * (2 * r / 2) ^ (2 * y + 1) = (μ₁ : ℝ) * (μ₁ : ℝ) ^ y * (μ₂ : ℝ) ^ (y + 1) := by
    have h1 : 2 * r / 2 = r := by ring
    rw [h1, pow_add, pow_one, pow_mul]
    calc
      r * ((r ^ 2) ^ y * r) = (r ^ 2) ^ y * r ^ 2 := by ring
      _ = ((μ₁ : ℝ) * μ₂) ^ y * ((μ₁ : ℝ) * μ₂) := by rw [hr_sq]
      _ = (μ₁ : ℝ) * (μ₁ : ℝ) ^ y * (μ₂ : ℝ) ^ (y + 1) := by rw [pow_succ]; ring
  rw [neg_add, Real.exp_add]
  calc
    Real.exp (-(μ₁ : ℝ)) * Real.exp (-(μ₂ : ℝ)) *
        (r * ((2 * r / 2) ^ (2 * y + 1) / ((y.factorial : ℝ) * ((y + 1).factorial : ℝ))))
        = Real.exp (-(μ₁ : ℝ)) * Real.exp (-(μ₂ : ℝ)) *
            ((r * (2 * r / 2) ^ (2 * y + 1)) / ((y.factorial : ℝ) * ((y + 1).factorial : ℝ))) := by ring
    _ = Real.exp (-(μ₁ : ℝ)) * Real.exp (-(μ₂ : ℝ)) *
          (((μ₁ : ℝ) * (μ₁ : ℝ) ^ y * (μ₂ : ℝ) ^ (y + 1)) / ((y.factorial : ℝ) * ((y + 1).factorial : ℝ))) := by
          rw [hpow]
    _ = (μ₁ : ℝ) * ((Real.exp (-(μ₁ : ℝ)) * (μ₁ : ℝ) ^ y / (y.factorial : ℝ)) *
          (Real.exp (-(μ₂ : ℝ)) * (μ₂ : ℝ) ^ (y + 1) / ((y + 1).factorial : ℝ))) := by ring

private lemma sum_S1_aux {p q : ℕ → ℝ} {μ₁ : ℝ}
    (hs1 : Summable (fun z : ℕ × ℕ => ((z.2 + z.1 : ℕ) : ℝ) * p (z.2 + z.1) * q z.2))
    (hp_succ : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * p (n + 1) = μ₁ * p n) :
    (∑' z : ℕ × ℕ, ((z.2 + z.1 : ℕ) : ℝ) * p (z.2 + z.1) * q z.2) =
      μ₁ * (∑' k : ℕ, ∑' y : ℕ, p (y + k) * q y) + μ₁ * ∑' y : ℕ, p y * q (y + 1) := by
  rw [hs1.tsum_prod]
  let F : ℕ → ℝ := fun k => ∑' y : ℕ, ((y + k : ℕ) : ℝ) * p (y + k) * q y
  have houter : Summable F := hs1.prod
  have houter1 : Summable (fun k : ℕ => F (k + 1)) := (summable_nat_add_iff 1).mpr houter
  change ∑' k : ℕ, F k = _
  rw [tsum_eq_zero_add' houter1]
  have h0 : F 0 = μ₁ * ∑' y : ℕ, p y * q (y + 1) := by
    let G : ℕ → ℝ := fun y => ((y + 0 : ℕ) : ℝ) * p (y + 0) * q y
    have h0s : Summable G := hs1.prod_factor 0
    have h0s1 : Summable (fun y : ℕ => G (y + 1)) := (summable_nat_add_iff 1).mpr h0s
    change ∑' y : ℕ, G y = _
    rw [tsum_eq_zero_add' h0s1]
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, zero_add, ← tsum_mul_left]
    refine tsum_congr fun y => ?_
    simp only [G, add_zero]
    rw [hp_succ y]
    ring
  have hsucc : (∑' k : ℕ, F (k + 1)) = μ₁ * (∑' k : ℕ, ∑' y : ℕ, p (y + k) * q y) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [F]
    rw [← tsum_mul_left]
    refine tsum_congr fun y => ?_
    have hidx : y + (k + 1) = (y + k) + 1 := by omega
    rw [hidx, hp_succ (y + k)]
    ring
  rw [h0, hsucc, add_comm]

private lemma sum_S2_aux {p q : ℕ → ℝ} {μ₂ : ℝ}
    (hs0 : Summable (fun z : ℕ × ℕ => p (z.2 + z.1) * q z.2))
    (hs2 : Summable (fun z : ℕ × ℕ => p (z.2 + z.1) * ((z.2 : ℝ) * q z.2)))
    (hq_succ : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * q (n + 1) = μ₂ * q n) :
    (∑' z : ℕ × ℕ, p (z.2 + z.1) * ((z.2 : ℝ) * q z.2)) =
      μ₂ * (∑' k : ℕ, ∑' y : ℕ, p (y + k) * q y) - μ₂ * ∑' y : ℕ, p y * q y := by
  rw [hs2.tsum_prod]
  have hs2' : Summable (Function.uncurry fun k y : ℕ => p (y + k) * ((y : ℝ) * q y)) := hs2
  rw [← hs2'.tsum_comm]
  let F : ℕ → ℝ := fun y => ∑' k : ℕ, p (y + k) * ((y : ℝ) * q y)
  have houter2 : Summable F := hs2.prod_symm.prod
  have houter2_1 : Summable (fun y : ℕ => F (y + 1)) := (summable_nat_add_iff 1).mpr houter2
  change ∑' y : ℕ, F y = _
  rw [tsum_eq_zero_add' houter2_1]
  have h0' : F 0 = 0 := by simp [F]
  rw [h0', zero_add]
  have hsucc :
      (∑' y : ℕ, F (y + 1)) =
      μ₂ * ∑' y : ℕ, ∑' k : ℕ, p (y + (k + 1)) * q y := by
    rw [← tsum_mul_left]
    refine tsum_congr fun y => ?_
    simp only [F]
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [hq_succ y]
    have hidx : (y + 1) + k = y + (k + 1) := by omega
    rw [hidx]
    ring
  rw [hsucc]
  have hdiag : Summable (fun y : ℕ => p y * q y) := by
    have hinj : Function.Injective (fun y : ℕ => (0, y)) := fun y₁ y₂ h => (Prod.ext_iff.1 h).2
    exact hs0.comp_injective hinj
  let R : ℕ → ℝ := fun y => ∑' k : ℕ, p (y + k) * q y
  have hrow : Summable R := hs0.prod_symm.prod
  have hsplit :
      (∑' y : ℕ, ∑' k : ℕ, p (y + (k + 1)) * q y) =
      (∑' y : ℕ, R y) - (∑' y : ℕ, p y * q y) := by
    rw [← hrow.tsum_sub hdiag]
    refine tsum_congr fun y => ?_
    let G : ℕ → ℝ := fun k => p (y + k) * q y
    have hfy : Summable G := hs0.prod_symm.prod_factor y
    have hfy1 : Summable (fun k : ℕ => G (k + 1)) := (summable_nat_add_iff 1).mpr hfy
    have hdecomp : (∑' k : ℕ, G k) = G 0 + ∑' k : ℕ, G (k + 1) := tsum_eq_zero_add' hfy1
    change ∑' k : ℕ, G (k + 1) = (∑' k : ℕ, G k) - G 0
    linarith
  have hnonneg_comm : (∑' k : ℕ, ∑' y : ℕ, p (y + k) * q y) = ∑' y : ℕ, R y := by
    have hs0' : Summable (Function.uncurry fun k y : ℕ => p (y + k) * q y) := hs0
    exact hs0'.tsum_comm.symm
  rw [hsplit, ← hnonneg_comm]
  ring

private lemma lhs_aux {p q : ℕ → ℝ}
    (hs1 : Summable (fun z : ℕ × ℕ => ((z.2 + z.1 : ℕ) : ℝ) * p (z.2 + z.1) * q z.2))
    (hs2 : Summable (fun z : ℕ × ℕ => p (z.2 + z.1) * ((z.2 : ℝ) * q z.2))) :
    (∑' k : ℕ, (k : ℝ) * ∑' y : ℕ, p (y + k) * q y) =
      (∑' z : ℕ × ℕ, ((z.2 + z.1 : ℕ) : ℝ) * p (z.2 + z.1) * q z.2) -
        (∑' z : ℕ × ℕ, p (z.2 + z.1) * ((z.2 : ℝ) * q z.2)) := by
  have hs_diff : Summable (fun z : ℕ × ℕ => (z.1 : ℝ) * (p (z.2 + z.1) * q z.2)) := by
    refine (hs1.sub hs2).congr fun z => ?_
    push_cast
    ring
  calc
    (∑' k : ℕ, (k : ℝ) * ∑' y : ℕ, p (y + k) * q y)
        = ∑' k : ℕ, ∑' y : ℕ, (k : ℝ) * (p (y + k) * q y) := by
          refine tsum_congr fun k => tsum_mul_left.symm
    _ = ∑' z : ℕ × ℕ, (z.1 : ℝ) * (p (z.2 + z.1) * q z.2) := hs_diff.tsum_prod.symm
    _ = (∑' z : ℕ × ℕ, ((z.2 + z.1 : ℕ) : ℝ) * p (z.2 + z.1) * q z.2) -
          (∑' z : ℕ × ℕ, p (z.2 + z.1) * ((z.2 : ℝ) * q z.2)) := by
          rw [← hs1.tsum_sub hs2]
          refine tsum_congr fun z => ?_
          push_cast
          ring

private lemma main_aux (p q : ℕ → ℝ) (μ₁ μ₂ b0 b1 : ℝ)
    (hs0 : Summable (fun z : ℕ × ℕ => p (z.2 + z.1) * q z.2))
    (hs1 : Summable (fun z : ℕ × ℕ => ((z.2 + z.1 : ℕ) : ℝ) * p (z.2 + z.1) * q z.2))
    (hs2 : Summable (fun z : ℕ × ℕ => p (z.2 + z.1) * ((z.2 : ℝ) * q z.2)))
    (hp_succ : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * p (n + 1) = μ₁ * p n)
    (hq_succ : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * q (n + 1) = μ₂ * q n)
    (hb0 : b0 = μ₂ * ∑' y : ℕ, p y * q y)
    (hb1 : b1 = μ₁ * ∑' y : ℕ, p y * q (y + 1)) :
    (∑' k : ℕ, (k : ℝ) * ∑' y : ℕ, p (y + k) * q y) =
      (μ₁ - μ₂) * (∑' k : ℕ, ∑' y : ℕ, p (y + k) * q y) + (b0 + b1) := by
  rw [lhs_aux hs1 hs2, sum_S1_aux hs1 hp_succ, sum_S2_aux hs0 hs2 hq_succ, hb0, hb1]
  ring

end OMA.S_mo_318829

theorem OMA.solution : type_of% @OMA.S_mo_318829.main := by
  intro μ₁ μ₂ _ _
  dsimp only
  have hs0 := OMA.S_mo_318829.summable_shift_mul
    (OMA.S_mo_318829.poissonMass μ₁) (OMA.S_mo_318829.poissonMass μ₂)
    (OMA.S_mo_318829.summable_poissonMass μ₁)
    (OMA.S_mo_318829.summable_poissonMass μ₂)
    (OMA.S_mo_318829.poissonMass_nonneg μ₁)
    (OMA.S_mo_318829.poissonMass_nonneg μ₂)
  have hs1 := OMA.S_mo_318829.summable_shift_mul
    (fun n : ℕ => (n : ℝ) * OMA.S_mo_318829.poissonMass μ₁ n)
    (OMA.S_mo_318829.poissonMass μ₂)
    (OMA.S_mo_318829.summable_mul_poissonMass μ₁)
    (OMA.S_mo_318829.summable_poissonMass μ₂)
    (fun n => mul_nonneg (Nat.cast_nonneg n) (OMA.S_mo_318829.poissonMass_nonneg μ₁ n))
    (OMA.S_mo_318829.poissonMass_nonneg μ₂)
  have hs2 := OMA.S_mo_318829.summable_shift_mul
    (OMA.S_mo_318829.poissonMass μ₁)
    (fun n : ℕ => (n : ℝ) * OMA.S_mo_318829.poissonMass μ₂ n)
    (OMA.S_mo_318829.summable_poissonMass μ₁)
    (OMA.S_mo_318829.summable_mul_poissonMass μ₂)
    (OMA.S_mo_318829.poissonMass_nonneg μ₁)
    (fun n => mul_nonneg (Nat.cast_nonneg n) (OMA.S_mo_318829.poissonMass_nonneg μ₂ n))
  simp only [OMA.S_mo_318829.skellamMass, OMA.S_mo_318829.nonnegativeMass]
  rw [mul_add]
  exact OMA.S_mo_318829.main_aux
    (OMA.S_mo_318829.poissonMass μ₁) (OMA.S_mo_318829.poissonMass μ₂)
    (μ₁ : ℝ) (μ₂ : ℝ)
    (Real.exp (-((μ₁ : ℝ) + μ₂)) * ((μ₂ : ℝ) * OMA.S_mo_318829.besselI 0 (2 * Real.sqrt ((μ₁ : ℝ) * μ₂))))
    (Real.exp (-((μ₁ : ℝ) + μ₂)) * (Real.sqrt ((μ₁ : ℝ) * μ₂) * OMA.S_mo_318829.besselI 1 (2 * Real.sqrt ((μ₁ : ℝ) * μ₂))))
    hs0 hs1 hs2
    (OMA.S_mo_318829.poissonMass_succ μ₁)
    (OMA.S_mo_318829.poissonMass_succ μ₂)
    (OMA.S_mo_318829.bessel0_eq μ₁ μ₂)
    (OMA.S_mo_318829.bessel1_eq μ₁ μ₂)

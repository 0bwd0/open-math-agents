import OMAStatements.S_mo_511509
import Mathlib
open OMA.S_mo_511509
private lemma part {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (s : Finset (Idx m)) :
    (∑ x ∈ s, |A x.1 x.2|) ≤ Real.sqrt s.card * energy A s := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun x => |A x.1 x.2|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have ha := Real.sq_sqrt (show (0:ℝ) ≤ s.card by positivity)
  have hb := Real.sq_sqrt (show 0 ≤ ∑ x ∈ s, A x.1 x.2 ^ 2 by positivity)
  unfold energy
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rwa [mul_pow, ha, hb]

theorem OMA.solution : type_of% @OMA.S_mo_511509.main := by
  classical
  intro m k hk hkm P Q hP hQ tP tQ rP rQ hne s hs
  let A := P-Q
  change ratio A ≤ angleBound A s ∧ angleBound A s ≤ m ∧ (energy A sᶜ = 0 → angleBound A s ≤ _)
  have e (t : Finset (Idx m)) : energy A t ^ 2 = ∑ x ∈ t, A x.1 x.2 ^ 2 := Real.sq_sqrt (by positivity)
  have parts : energy A s ^ 2 + energy A sᶜ ^ 2 = energy A Finset.univ ^ 2 := by simp only [e, Finset.sum_add_sum_compl]
  have card : (s.card : ℝ) + sᶜ.card = (m:ℝ)^2 := by
    exact_mod_cast (show s.card + sᶜ.card = m^2 by rw [add_comm, Finset.card_compl_add_card]; simp [Idx, pow_two])
  have a := Real.sq_sqrt (show (0:ℝ) ≤ s.card by positivity)
  have b := Real.sq_sqrt (show (0:ℝ) ≤ sᶜ.card by positivity)
  have nn (t : Finset (Idx m)) : 0 ≤ energy A t := Real.sqrt_nonneg _
  constructor
  · apply div_le_div_of_nonneg_right _ (nn _)
    exact (Finset.sum_add_sum_compl s (fun x => |A x.1 x.2|)).symm.le.trans (add_le_add (part A s) (part A sᶜ))
  constructor
  · unfold angleBound
    apply div_le_of_le_mul₀ (nn _) (by positivity)
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg (by positivity) (nn _))
    have hh : (Real.sqrt s.card ^ 2 + Real.sqrt sᶜ.card ^ 2) * (energy A s ^ 2 + energy A sᶜ ^ 2) = ((m:ℝ)*energy A Finset.univ)^2 := by rw [a,b,card,parts,mul_pow]
    nlinarith only [hh, sq_nonneg (Real.sqrt s.card * energy A sᶜ - Real.sqrt sᶜ.card * energy A s)]
  · intro hz
    unfold angleBound
    rw [hz, mul_zero, add_zero]
    apply div_le_of_le_mul₀ (nn _) (Real.sqrt_nonneg _)
    apply mul_le_mul _ _ (nn _) (Real.sqrt_nonneg _)
    · apply Real.sqrt_le_sqrt
      exact_mod_cast hs
    · nlinarith [nn Finset.univ, nn s]

import OMAStatements.S_mo_426874
import Mathlib
open MeasureTheory Set OMA.S_mo_426874

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426874.main) := by
  intro H
  obtain ⟨c,k,hc,hk,a,ha,H⟩ := H (1/2) (by norm_num) (by norm_num)
  let A : ℝ := (1/8 : ℝ) ^ (-a)
  have hA : 1 ≤ A := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (neg_nonpos.mpr ha)
  obtain ⟨m,hm⟩ := exists_nat_gt (8*c*A)
  let n := m+2
  have hn : 2 ≤ n := by dsimp [n]; omega
  let B : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Icc 0 (1/8 : ℝ))
  have coords {x} (hx : x ∈ B) (i : Fin n) : x i ∈ Icc (0:ℝ) (1/8) := hx i (mem_univ i)
  have close {x} (hx : x ∈ B) (i j : Fin n) : |x i-x j| ≤ 1/8 := by
    obtain ⟨hi,hi'⟩ := coords hx i
    obtain ⟨hj,hj'⟩ := coords hx j
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have sub : B ⊆ region n (1/2) := by
    intro x hx
    refine ⟨fun i => ⟨(coords hx i).1, le_trans (coords hx i).2 (by norm_num)⟩, fun i => ?_⟩
    letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨j,hj, lt_of_le_of_lt (close hx i j) (by norm_num)⟩
  let D : ℝ := (2:ℝ)^(n-1)
  have weq {x} (hx : x ∈ B) : weight n (1/8) (1/2) (1/2) x = D^n := by
    have hh : (4:ℝ) ^ (1/2:ℝ) = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
    simp only [weight, max_eq_left (close hx _ _), min_eq_left (show (1/8:ℝ) ≤ 1/2 by norm_num), show (1/2:ℝ)/(1/8)=4 by norm_num, hh, D, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have vol : volume B = ENNReal.ofReal ((1/8:ℝ)^n) := by
    dsimp [B]
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by norm_num)]
  have h := H n hn (1/8) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hlow : ENNReal.ofReal ((D*(1/8))^n) ≤ ∫⁻ x in region n (1/2), ENNReal.ofReal (weight n (1/8) (1/2) (1/2) x) := calc
    ENNReal.ofReal ((D*(1/8))^n) = ∫⁻ _x in B, ENNReal.ofReal (D^n) := by
      rw [mul_pow, ENNReal.ofReal_mul (by dsimp [D]; positivity), setLIntegral_const, vol]
    _ = ∫⁻ x in B, ENNReal.ofReal (weight n (1/8) (1/2) (1/2) x) := by
      apply setLIntegral_congr_fun (MeasurableSet.univ_pi fun i => measurableSet_Icc)
      intro x hx
      exact congrArg ENNReal.ofReal (weq hx).symm
    _ ≤ _ := lintegral_mono_set sub
  have hu := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlow.trans h)
  have hδ : (1/2:ℝ)^(k*(n:ℝ)) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hsmall : (D*(1/8))^n ≤ (c*A)^n := calc
    _ ≤ c^n * (1/2:ℝ)^(k*(n:ℝ)) * A := hu
    _ ≤ c^n * 1 * A := by gcongr
    _ ≤ (c*A)^n := by
      rw [mul_pow, mul_one]
      gcongr
      simpa using (pow_le_pow_right₀ hA (show 1 ≤ n by omega))
  have hbig : c*A < D*(1/8) := by
    have hpow : n-1 < 2^(n-1) := Nat.lt_two_pow_self
    have hh : ((n-1:ℕ):ℝ) < D := by
      dsimp [D]
      exact_mod_cast hpow
    have he : n-1=m+1 := by dsimp [n]
    rw [he] at hh
    push_cast at hh
    linarith
  exact (not_lt_of_ge hsmall) (pow_lt_pow_left₀ hbig (by positivity) (by omega))

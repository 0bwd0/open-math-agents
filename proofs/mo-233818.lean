import OMAStatements.S_mo_233818

open Filter OMA.S_mo_233818
open scoped Topology BigOperators

namespace OMA.P_mo_233818

private def coprimeCount (D N : ℕ) : ℕ :=
  ((Finset.Ico 1 (1 + N)).filter (fun k => D.Coprime k)).card

private lemma count_mono (D : ℕ) : Monotone (coprimeCount D) := by
  intro a b h
  unfold coprimeCount
  apply Finset.card_le_card
  intro m hm
  obtain ⟨ht, hg⟩ := Finset.mem_filter.mp hm
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hl, by omega⟩, hg⟩

private lemma count_multiple (D k : ℕ) :
    coprimeCount D (D * k) = D.totient * k := by
  induction k with
  | zero => simp [coprimeCount]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    let b := 1 + D * k
    have partition : Finset.Ico 1 (b+D) = Finset.Ico 1 b ∪ Finset.Ico b (b+D) :=
      (Finset.Ico_union_Ico_eq_Ico (by dsimp [b]; omega) (by omega)).symm
    have disj : Disjoint ((Finset.Ico 1 b).filter (fun x => D.Coprime x))
        ((Finset.Ico b (b+D)).filter (fun x => D.Coprime x)) := by
      apply Finset.disjoint_left.mpr
      intro x hl hr
      have h₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hl).1).2
      have h₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
      omega
    change ((Finset.Ico 1 (1 + (D*k+D))).filter (fun x => D.Coprime x)).card = _
    rw [← Nat.add_assoc, show 1 + D*k = b from rfl, partition, Finset.filter_union,
      Finset.card_union_of_disjoint disj, Nat.filter_coprime_Ico_eq_totient]
    exact congrArg (· + D.totient) ih

private lemma count_limit (D : ℕ) (hD : 0 < D) :
    Tendsto (fun N : ℕ => (coprimeCount D N : ℝ) / N) atTop (𝓝 ((D.totient : ℝ) / D)) := by
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have close : ∀ᶠ N : ℕ in atTop,
      ‖(coprimeCount D N : ℝ) / N - (D.totient : ℝ) / D‖ ≤ (D.totient : ℝ) / N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    let k := N / D
    have hlo : D*k ≤ N := Nat.mul_div_le N D
    have hhi : N ≤ D*(k+1) := by
      have hm := Nat.mod_lt N hD
      have he := Nat.mod_add_div N D
      dsimp [k]
      rw [Nat.mul_succ]
      omega
    have hLc := (count_mono D) hlo
    have hUc := (count_mono D) hhi
    rw [count_multiple] at hLc hUc
    have loR : (D:ℝ)*k ≤ N := by exact_mod_cast hlo
    have hiR : (N:ℝ) ≤ (D:ℝ)*((k:ℝ)+1) := by exact_mod_cast hhi
    have L : (D.totient:ℝ)*k ≤ coprimeCount D N := by exact_mod_cast hLc
    have U : (coprimeCount D N:ℝ) ≤ (D.totient:ℝ)*((k:ℝ)+1) := by exact_mod_cast hUc
    have hφ : (0:ℝ) ≤ D.totient := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> field_simp [hNr, hDr, hNr.ne', hDr.ne'] <;>
      nlinarith [mul_le_mul_of_nonneg_left L hDr.le, mul_le_mul_of_nonneg_left U hDr.le,
        mul_le_mul_of_nonneg_left loR hφ, mul_le_mul_of_nonneg_left hiR hφ]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) close
    (tendsto_const_div_atTop_nhds_zero_nat (D.totient : ℝ))

lemma all_balanced : LocallyBalanced (Set.univ : Set ℕ) := by
  classical
  intro P hP
  let D := ∏ p ∈ P, p
  have hD : 0 < D := Finset.prod_pos fun p hp => (hP p hp).pos
  have cop (m : ℕ) : D.Coprime m ↔ ∀ p ∈ P, ¬p ∣ m := by
    change (∏ p ∈ P, p).Coprime m ↔ _
    rw [Nat.coprime_prod_left_iff]
    exact forall_congr' fun p => forall_congr' fun hp => (hP p hp).coprime_iff_not_dvd
  have hu (N : ℕ) : selectedUpTo Set.univ N = Finset.Ico 1 (1+N) := by
    ext m
    simp only [selectedUpTo, Finset.mem_filter, Set.mem_univ, and_true, Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hc (N : ℕ) : ((selectedUpTo Set.univ N).filter (fun m => ∀ p ∈ P, ¬p ∣ m)).card =
      coprimeCount D N := by
    rw [hu]
    unfold coprimeCount
    congr 1
    ext m
    simp only [Finset.mem_filter, cop]
  have hs (N : ℕ) : (selectedUpTo Set.univ N).card = N := by
    rw [hu, Nat.card_Ico]
    omega
  have hf : D.primeFactors = P := Nat.primeFactors_prod hP
  have hq := Nat.totient_eq_mul_prod_factors D
  rw [hf] at hq
  have hr : (D.totient:ℝ) = (D:ℝ) * ∏ p ∈ P, (1-(p:ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
      Rat.cast_one, Rat.cast_inv] using congrArg (fun q : ℚ => (q : ℝ)) hq
  have he : (D.totient:ℝ) / D = ∏ p ∈ P, (1-1/(p:ℝ)) := by
    rw [hr, mul_div_cancel_left₀ _ (by exact_mod_cast hD.ne')]
    simp only [one_div]
  simpa only [hc, hs, he] using count_limit D hD

end OMA.P_mo_233818


namespace OMA.P_mo_233818

open OMA.S_mo_233818 Filter
open scoped Topology BigOperators

private theorem accepts_univ : LinearPrimeSelectable (Set.univ : Set ℕ) := by
  let M : Machine := ⟨1, 1, 0, 0, fun _ _ => .halt true⟩
  refine ⟨M, 1, fun n => ⟨true, ?_, by simp⟩⟩
  rw [one_mul] <;> rfl

theorem printed_ratio_fails :
    ¬ Tendsto (primeRatio (Set.univ : Set ℕ)) atTop (𝓝 1) := by
  classical
  intro h
  have he := (tendsto_order.1 h).1 (1 / 2 : ℝ) (by norm_num)
  obtain ⟨B, hB⟩ := eventually_atTop.1 he
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp 4)
  let N := 2 * (k + B + 1)
  have hBN : B ≤ N := by dsimp [N]; omega
  have hN : 0 < N := by dsimp [N]; omega
  have hratio := hB N hBN
  have huniv (n : ℕ) : selectedUpTo Set.univ n = Finset.Icc 1 n := by
    simp [selectedUpTo]
  rw [primeRatio, huniv, huniv] at hratio
  have hsub : Finset.Icc (k + 1) N ⊆ Finset.Icc 1 N := by
    intro m hm
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.1 hm
    exact Finset.mem_Icc.2 ⟨by omega, hu⟩
  have hden : 2 * (N : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) := calc
    2 * (N : ℝ) ≤ ((Finset.Icc (k + 1) N).card : ℝ) * 4 := by
      have hc : 2 * N ≤ (Finset.Icc (k + 1) N).card * 4 := by
        rw [Nat.card_Icc]
        dsimp [N]
        omega
      exact_mod_cast hc
    _ = ∑ _m ∈ Finset.Icc (k + 1) N, (4 : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ m ∈ Finset.Icc (k + 1) N, Real.log (m : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      have hkm : k ≤ m := Nat.le_trans (Nat.le_succ k) (Finset.mem_Icc.1 hm).1
      calc
        4 = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log (m : ℝ) :=
          Real.log_le_log (Real.exp_pos _) (le_trans hk.le (by exact_mod_cast hkm))
    _ ≤ ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => Real.log_natCast_nonneg m)
  have hnum : ((Finset.Icc 1 (N - 1)).filter Nat.Prime).card ≤ N := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    omega
  have hnumR : ((((Finset.Icc 1 (N - 1)).filter Nat.Prime).card : ℕ) : ℝ) ≤ N := by
    exact_mod_cast hnum
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hdpos : 0 < ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) := by linarith
  have hbad := (lt_div_iff₀ hdpos).1 hratio
  linarith

theorem printed_finish (balanced : LocallyBalanced (Set.univ : Set ℕ)) :
    type_of% @OMA.S_mo_233818.main :=
  ⟨Set.univ, accepts_univ, Set.infinite_univ, balanced, printed_ratio_fails⟩

end OMA.P_mo_233818

theorem OMA.solution : type_of% @OMA.S_mo_233818.main :=
  OMA.P_mo_233818.printed_finish OMA.P_mo_233818.all_balanced

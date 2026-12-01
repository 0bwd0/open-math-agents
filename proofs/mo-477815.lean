import OMAStatements.S_mo_477815
import Mathlib

open OMA.S_mo_477815 Filter Topology

namespace OMA.P_mo_477815

noncomputable section

private def iterM {n : ℕ} (M : Fin n → Fin n → ℝ) : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, x => x
  | k + 1, x => fun i => ∑ j, M i j * iterM M k x j

private lemma iterM_nonneg {n : ℕ} (M : Fin n → Fin n → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∀ k i, 0 ≤ iterM M k x i := by
  intro k
  induction k with
  | zero => exact hx
  | succ k ih =>
    intro i
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hM i j) (ih j))

private lemma iterM_mono {n : ℕ} (M : Fin n → Fin n → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) {x y : Fin n → ℝ} (hxy : ∀ i, x i ≤ y i) :
    ∀ k i, iterM M k x i ≤ iterM M k y i := by
  intro k
  induction k with
  | zero => exact hxy
  | succ k ih =>
    intro i
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih j) (hM i j))

private lemma iterM_bound {n : ℕ} (M : Fin n → Fin n → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (x : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hcx : ∀ i, ∑ j, M i j * x j ≤ c * x i) :
    ∀ k i, iterM M k x i ≤ c ^ k * x i := by
  intro k
  induction k with
  | zero =>
    intro i
    simp [iterM]
  | succ k ih =>
    intro i
    calc
      iterM M (k + 1) x i = ∑ j, M i j * iterM M k x j := rfl
      _ ≤ ∑ j, M i j * (c ^ k * x j) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih j) (hM i j))
      _ = c ^ k * ∑ j, M i j * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ c ^ k * (c * x i) := mul_le_mul_of_nonneg_left (hcx i) (pow_nonneg hc k)
      _ = c ^ (k + 1) * x i := by ring

private lemma dot_iterM_ge {n : ℕ} (M : Fin n → Fin n → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (u x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (r : ℝ) (hr : 0 ≤ r) (hu : ∀ j, r * u j ≤ ∑ i, M i j * u i) :
    ∀ k, r ^ k * ∑ i, u i * x i ≤ ∑ i, u i * iterM M k x i := by
  intro k
  induction k with
  | zero =>
    simp [iterM]
  | succ k ih =>
    have hnonneg : ∀ j, 0 ≤ iterM M k x j := iterM_nonneg M hM x hx k
    calc
      r ^ (k + 1) * ∑ i, u i * x i = r * (r ^ k * ∑ i, u i * x i) := by ring
      _ ≤ r * ∑ i, u i * iterM M k x i := mul_le_mul_of_nonneg_left ih hr
      _ = ∑ j, (r * u j) * iterM M k x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ ∑ j, (∑ i, M i j * u i) * iterM M k x j :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hu j) (hnonneg j))
      _ = ∑ i, u i * (∑ j, M i j * iterM M k x j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

private lemma geom_partial_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, q ^ k ≤ (1 - q)⁻¹ := by
  have h1 : 0 < 1 - q := sub_pos.mpr hq1
  rw [geom_sum_eq (ne_of_lt hq1)]
  rw [show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
    field_simp [ne_of_gt h1, ne_of_lt (sub_neg.mpr hq1)]
    ring]
  rw [div_eq_mul_inv]
  calc
    (1 - q ^ N) * (1 - q)⁻¹ ≤ 1 * (1 - q)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (le_of_lt h1))
      linarith [pow_nonneg hq0 N]
    _ = (1 - q)⁻¹ := one_mul _

private lemma exists_pos_mulVec_gt {n : ℕ} [Nonempty (Fin n)]
    (M : Fin n → Fin n → ℝ)
    (hM_nonneg : ∀ i j, 0 ≤ M i j)
    (hconn : ∀ i j : Fin n, Relation.ReflTransGen (fun u v => 0 < M u v) i j)
    (u : Fin n → ℝ) (hu_pos : ∀ i, 0 < u i)
    (hu_gt : ∀ j, u j < ∑ i, M i j * u i) :
    ∃ z : Fin n → ℝ, (∀ i, 0 < z i) ∧ ∀ i, z i < ∑ j, M i j * z j := by
  let ones : Fin n → ℝ := fun _ => 1
  have hones_nonneg : ∀ i, 0 ≤ ones i := fun _ => zero_le_one
  let T : Set ℝ :=
    {t : ℝ | 0 < t ∧ ∃ C : ℝ, ∀ N : ℕ, ∀ i : Fin n,
      ∑ k ∈ Finset.range N, t⁻¹ ^ k * iterM M k ones i ≤ C}
  have hT_nonempty : T.Nonempty := by
    let K : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, M i j
    have hK_pos : 0 < K := by
      have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, M i j :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hM_nonneg i j))
      linarith
    have hK_bound : ∀ i, ∑ j, M i j * ones j ≤ K * ones i := by
      intro i
      simp only [ones, mul_one]
      have h1 : ∑ j, M i j ≤ ∑ i', ∑ j, M i' j :=
        Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (fun j _ => hM_nonneg i' j))
          (Finset.mem_univ i)
      linarith
    refine ⟨2 * K, by linarith, 2, fun N i => ?_⟩
    have hstep : ∀ k, (2 * K)⁻¹ ^ k * iterM M k ones i ≤ ((1 / 2 : ℝ)) ^ k := by
      intro k
      have hb := iterM_bound M hM_nonneg ones K (le_of_lt hK_pos) hK_bound k i
      simp only [ones, mul_one] at hb
      calc
        (2 * K)⁻¹ ^ k * iterM M k ones i ≤ (2 * K)⁻¹ ^ k * K ^ k :=
          mul_le_mul_of_nonneg_left hb (pow_nonneg (inv_nonneg.mpr (by linarith)) k)
        _ = ((2 * K)⁻¹ * K) ^ k := by rw [mul_pow]
        _ = ((1 / 2 : ℝ)) ^ k := by
          congr 1
          field_simp [ne_of_gt hK_pos]
    calc
      ∑ k ∈ Finset.range N, (2 * K)⁻¹ ^ k * iterM M k ones i
          ≤ ∑ k ∈ Finset.range N, ((1 / 2 : ℝ)) ^ k :=
        Finset.sum_le_sum (fun k _ => hstep k)
      _ ≤ (1 - (1 / 2 : ℝ))⁻¹ := geom_partial_sum_le (by norm_num) (by norm_num) N
      _ = 2 := by norm_num
  let r : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j => (∑ i, M i j * u i) / u j)
  have hr_gt_one : 1 < r := by
    rw [Finset.lt_inf'_iff]
    intro j _
    rw [one_lt_div (hu_pos j)]
    exact hu_gt j
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
  have hr_le : ∀ j, r * u j ≤ ∑ i, M i j * u i := by
    intro j
    have h1 : r ≤ (∑ i, M i j * u i) / u j := Finset.inf'_le _ (Finset.mem_univ j)
    exact (le_div_iff₀ (hu_pos j)).mp h1
  have hT_lb : ∀ t ∈ T, r ≤ t := by
    intro t ht
    by_contra hlt
    push Not at hlt
    rcases ht with ⟨ht_pos, C, hC⟩
    have hsum_u_pos : 0 < ∑ i : Fin n, u i :=
      Finset.sum_pos (fun i _ => hu_pos i) Finset.univ_nonempty
    have hN_le : ∀ N : ℕ, (N : ℝ) ≤ C := by
      intro N
      have h1 : ∑ i : Fin n, u i * (∑ k ∈ Finset.range N, t⁻¹ ^ k * iterM M k ones i)
          ≤ C * ∑ i : Fin n, u i := by
        calc
          ∑ i : Fin n, u i * (∑ k ∈ Finset.range N, t⁻¹ ^ k * iterM M k ones i)
              ≤ ∑ i : Fin n, u i * C :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hC N i) (le_of_lt (hu_pos i)))
          _ = C * ∑ i : Fin n, u i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => by ring)
      have h2 : (N : ℝ) * ∑ i : Fin n, u i ≤
          ∑ i : Fin n, u i * (∑ k ∈ Finset.range N, t⁻¹ ^ k * iterM M k ones i) := by
        calc
          (N : ℝ) * ∑ i : Fin n, u i
              = ∑ _k ∈ Finset.range N, (1 : ℝ) * ∑ i : Fin n, u i := by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range N, (t⁻¹ * r) ^ k * ∑ i : Fin n, u i := by
            refine Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right ?_ (le_of_lt hsum_u_pos))
            have hrt : 1 ≤ t⁻¹ * r := by
              rw [inv_mul_eq_div, one_le_div ht_pos]
              exact le_of_lt hlt
            exact one_le_pow₀ hrt
          _ = ∑ k ∈ Finset.range N, t⁻¹ ^ k * (r ^ k * ∑ i : Fin n, u i * ones i) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            simp only [ones, mul_one, mul_pow, mul_assoc]
          _ ≤ ∑ k ∈ Finset.range N, t⁻¹ ^ k * ∑ i : Fin n, u i * iterM M k ones i := by
            refine Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left ?_
              (pow_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) k))
            exact dot_iterM_ge M hM_nonneg u ones hones_nonneg r (le_of_lt hr_pos) hr_le k
          _ = ∑ i : Fin n, u i * (∑ k ∈ Finset.range N, t⁻¹ ^ k * iterM M k ones i) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by ring))
      have h3 : (N : ℝ) * ∑ i : Fin n, u i ≤ C * ∑ i : Fin n, u i := le_trans h2 h1
      exact le_of_mul_le_mul_right h3 hsum_u_pos
    obtain ⟨N, hN⟩ := exists_nat_gt C
    linarith [hN_le N]
  have hT_bdd : BddBelow T := ⟨r, hT_lb⟩
  let ρ : ℝ := sInf T
  have hr_le_ρ : r ≤ ρ := le_csInf hT_nonempty hT_lb
  have hρ_gt_one : 1 < ρ := lt_of_lt_of_le hr_gt_one hr_le_ρ
  have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ_gt_one
  -- Define S(t) for t ∈ T and establish its properties
  let P : ℝ → ℕ → Fin n → ℝ :=
    fun t N i => ∑ k ∈ Finset.range N, t⁻¹ ^ k * iterM M k ones i
  let S : ℝ → Fin n → ℝ := fun t i => ⨆ N : ℕ, P t N i
  have hS_props : ∀ t ∈ T,
      (∀ i, 1 ≤ S t i) ∧
      (∀ i, ∑ j, M i j * S t j = t * (S t i - 1)) ∧
      (let B := Finset.univ.sup' Finset.univ_nonempty (S t)
       1 ≤ B ∧ t / B ≤ 2 * (t - ρ)) := by
    intro t ht
    rcases ht with ⟨ht_pos, C, hC⟩
    have hP_mono : ∀ i, Monotone (fun N => P t N i) := by
      intro i
      refine monotone_nat_of_le_succ (fun N => ?_)
      simp only [P, Finset.sum_range_succ]
      have hterm : 0 ≤ t⁻¹ ^ N * iterM M N ones i :=
        mul_nonneg (pow_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) N)
          (iterM_nonneg M hM_nonneg ones hones_nonneg N i)
      linarith
    have hP_bdd : ∀ i, BddAbove (Set.range (fun N => P t N i)) := by
      intro i
      refine ⟨C, ?_⟩
      rintro _ ⟨N, rfl⟩
      exact hC N i
    have hP_tendsto : ∀ i, Tendsto (fun N => P t N i) atTop (𝓝 (S t i)) :=
      fun i => tendsto_atTop_ciSup (hP_mono i) (hP_bdd i)
    have hS_ge_one : ∀ i, 1 ≤ S t i := by
      intro i
      have h1 : P t 1 i = 1 := by simp [P, iterM, ones]
      rw [← h1]
      exact le_ciSup (hP_bdd i) 1
    have hS_eq : ∀ i, ∑ j, M i j * S t j = t * (S t i - 1) := by
      intro i
      have hstep : ∀ N, P t (N + 1) i = 1 + t⁻¹ * ∑ j, M i j * P t N j := by
        intro N
        simp only [P]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, iterM, ones]
        rw [add_comm]
        congr 1
        rw [Finset.mul_sum]
        have : ∑ j, t⁻¹ * (M i j * ∑ k ∈ Finset.range N, t⁻¹ ^ k * iterM M k ones j) =
            ∑ k ∈ Finset.range N, t⁻¹ ^ (k + 1) * ∑ j, M i j * iterM M k ones j := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [pow_succ']
          ring
        exact this.symm
      have hlim1 : Tendsto (fun N => P t (N + 1) i) atTop (𝓝 (S t i)) :=
        (tendsto_add_atTop_iff_nat 1).mpr (hP_tendsto i)
      have hlim2 : Tendsto (fun N => 1 + t⁻¹ * ∑ j, M i j * P t N j) atTop
          (𝓝 (1 + t⁻¹ * ∑ j, M i j * S t j)) := by
        apply Tendsto.const_add
        apply Tendsto.const_mul
        exact tendsto_finsetSum _ (fun j _ => (hP_tendsto j).const_mul (M i j))
      have heq : S t i = 1 + t⁻¹ * ∑ j, M i j * S t j := by
        refine tendsto_nhds_unique hlim1 ?_
        simpa only [← hstep] using hlim2
      have hsub : S t i - 1 = t⁻¹ * ∑ j, M i j * S t j := by linarith
      calc
        ∑ j, M i j * S t j = t * (t⁻¹ * ∑ j, M i j * S t j) := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht_pos), one_mul]
        _ = t * (S t i - 1) := by rw [hsub]
    let B := Finset.univ.sup' Finset.univ_nonempty (S t)
    have hB_ge_one : 1 ≤ B := by
      obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
      exact le_trans (hS_ge_one i₀) (Finset.le_sup' (S t) (Finset.mem_univ i₀))
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge_one
    have hS_le_B : ∀ i, S t i ≤ B := fun i => Finset.le_sup' (S t) (Finset.mem_univ i)
    have hB_bound : t / B ≤ 2 * (t - ρ) := by
      let θ : ℝ := 1 - B⁻¹
      have hθ_nonneg : 0 ≤ θ := by
        have : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB_ge_one
        linarith
      have hS_sub : ∀ i, ∑ j, M i j * S t j ≤ (t * θ) * S t i := by
        intro i
        rw [hS_eq i]
        have h1 : S t i * B⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ hB_pos, one_mul]
          exact hS_le_B i
        have h2 : S t i - 1 ≤ θ * S t i := by
          dsimp [θ]
          nlinarith
        nlinarith
      let t' : ℝ := t * (1 - (2 * B)⁻¹)
      have hhalf_pos : 0 < 1 - (2 * B)⁻¹ := by
        have : (2 * B)⁻¹ ≤ 1 / 2 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) (by linarith)
        linarith
      have ht'_pos : 0 < t' := mul_pos ht_pos hhalf_pos
      have ht'_mem : t' ∈ T := by
        refine ⟨ht'_pos, B * (1 - θ / (1 - (2 * B)⁻¹))⁻¹, fun N i => ?_⟩
        let q : ℝ := θ / (1 - (2 * B)⁻¹)
        have hq0 : 0 ≤ q := div_nonneg hθ_nonneg (le_of_lt hhalf_pos)
        have hq1 : q < 1 := by
          rw [div_lt_one hhalf_pos]
          dsimp [θ]
          have : (2 * B)⁻¹ < B⁻¹ := inv_strictAnti₀ hB_pos (by linarith)
          linarith
        have hterm : ∀ k, t'⁻¹ ^ k * iterM M k ones i ≤ B * q ^ k := by
          intro k
          have hm1 : iterM M k ones i ≤ iterM M k (S t) i :=
            iterM_mono M hM_nonneg hS_ge_one k i
          have hm2 : iterM M k (S t) i ≤ (t * θ) ^ k * S t i :=
            iterM_bound M hM_nonneg (S t) (t * θ) (mul_nonneg (le_of_lt ht_pos) hθ_nonneg) hS_sub k i
          have hm3 : (t * θ) ^ k * S t i ≤ (t * θ) ^ k * B :=
            mul_le_mul_of_nonneg_left (hS_le_B i) (pow_nonneg (mul_nonneg (le_of_lt ht_pos) hθ_nonneg) k)
          have hiter : iterM M k ones i ≤ (t * θ) ^ k * B := le_trans (le_trans hm1 hm2) hm3
          calc
            t'⁻¹ ^ k * iterM M k ones i ≤ t'⁻¹ ^ k * ((t * θ) ^ k * B) :=
              mul_le_mul_of_nonneg_left hiter (pow_nonneg (inv_nonneg.mpr (le_of_lt ht'_pos)) k)
            _ = B * (t'⁻¹ * (t * θ)) ^ k := by rw [mul_pow]; ring
            _ = B * q ^ k := by
              congr 2
              dsimp [t', q]
              field_simp [ne_of_gt ht_pos, ne_of_gt hhalf_pos]
        calc
          ∑ k ∈ Finset.range N, t'⁻¹ ^ k * iterM M k ones i
              ≤ ∑ k ∈ Finset.range N, B * q ^ k :=
            Finset.sum_le_sum (fun k _ => hterm k)
          _ = B * ∑ k ∈ Finset.range N, q ^ k := (Finset.mul_sum _ _ _).symm
          _ ≤ B * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left (geom_partial_sum_le hq0 hq1 N) (le_of_lt hB_pos)
      have hρ_le_t' : ρ ≤ t' := csInf_le hT_bdd ht'_mem
      dsimp [t'] at hρ_le_t'
      have hrew : t * (1 - (2 * B)⁻¹) = t - t / (2 * B) := by
        field_simp [ne_of_gt hB_pos]
      rw [hrew] at hρ_le_t'
      have hrew2 : t / B = 2 * (t / (2 * B)) := by
        field_simp [ne_of_gt hB_pos]
      linarith
    exact ⟨hS_ge_one, hS_eq, hB_ge_one, hB_bound⟩
  -- Pick sequence t_m ∈ T converging to ρ
  have hex_seq : ∀ m : ℕ, ∃ t ∈ T, t < ρ + 1 / ((m : ℝ) + 1) := by
    intro m
    have hlt : sInf T < ρ + 1 / ((m : ℝ) + 1) := by
      dsimp [ρ]
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    exact exists_lt_of_csInf_lt hT_nonempty hlt
  choose t_seq ht_mem ht_lt using hex_seq
  have ht_ge : ∀ m, ρ ≤ t_seq m := fun m => csInf_le hT_bdd (ht_mem m)
  have ht_tendsto : Tendsto t_seq atTop (𝓝 ρ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ ht_ge (fun m => le_of_lt (ht_lt m))
    simpa only [add_zero] using (tendsto_const_nhds (x := ρ)).add tendsto_one_div_add_atTop_nhds_zero_nat
  let B_seq : ℕ → ℝ := fun m => Finset.univ.sup' Finset.univ_nonempty (S (t_seq m))
  let z_seq : ℕ → Fin n → ℝ := fun m i => S (t_seq m) i / B_seq m
  have hz_mem : ∀ m, z_seq m ∈ Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
    intro m i _
    have hprops := hS_props (t_seq m) (ht_mem m)
    have hB_ge : 1 ≤ B_seq m := hprops.2.2.1
    have hB_pos : 0 < B_seq m := lt_of_lt_of_le zero_lt_one hB_ge
    refine ⟨div_nonneg (le_trans zero_le_one (hprops.1 i)) (le_of_lt hB_pos), ?_⟩
    rw [div_le_one hB_pos]
    exact Finset.le_sup' (S (t_seq m)) (Finset.mem_univ i)
  have hcomp : IsCompact (Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨z, hz_box, φ, hφ_mono, hz_tendsto⟩ := hcomp.tendsto_subseq hz_mem
  have hz_nonneg : ∀ i, 0 ≤ z i := fun i => (hz_box i (Set.mem_univ i)).1
  have hz_coord : ∀ i, Tendsto (fun m => z_seq (φ m) i) atTop (𝓝 (z i)) :=
    fun i => (tendsto_pi_nhds.mp hz_tendsto) i
  have hsum_z_ge_one : 1 ≤ ∑ i : Fin n, z i := by
    have hsum_seq : ∀ m, 1 ≤ ∑ i : Fin n, z_seq (φ m) i := by
      intro m
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (S (t_seq (φ m)))
      have hB_pos : 0 < B_seq (φ m) :=
        lt_of_lt_of_le zero_lt_one (hS_props (t_seq (φ m)) (ht_mem (φ m))).2.2.1
      have hzi₀ : z_seq (φ m) i₀ = 1 := by
        dsimp [z_seq, B_seq]
        rw [← hi₀, div_self (ne_of_gt hB_pos)]
      have hnonneg : ∀ i, 0 ≤ z_seq (φ m) i := fun i => (hz_mem (φ m) i (Set.mem_univ i)).1
      calc
        1 = z_seq (φ m) i₀ := hzi₀.symm
        _ ≤ ∑ i : Fin n, z_seq (φ m) i :=
          Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ i₀)
    have hsum_tendsto : Tendsto (fun m => ∑ i : Fin n, z_seq (φ m) i) atTop (𝓝 (∑ i : Fin n, z i)) :=
      tendsto_finsetSum _ (fun i _ => hz_coord i)
    exact ge_of_tendsto' hsum_tendsto hsum_seq
  have hz_eig : ∀ i, ∑ j, M i j * z j = ρ * z i := by
    intro i
    have hstep : ∀ m, ∑ j, M i j * z_seq (φ m) j =
        t_seq (φ m) * z_seq (φ m) i - t_seq (φ m) / B_seq (φ m) := by
      intro m
      have hprops := hS_props (t_seq (φ m)) (ht_mem (φ m))
      have hB_pos : 0 < B_seq (φ m) := lt_of_lt_of_le zero_lt_one hprops.2.2.1
      have heq := hprops.2.1 i
      calc
        ∑ j, M i j * z_seq (φ m) j = (∑ j, M i j * S (t_seq (φ m)) j) / B_seq (φ m) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun j _ => by dsimp [z_seq]; ring)
        _ = (t_seq (φ m) * (S (t_seq (φ m)) i - 1)) / B_seq (φ m) := by rw [heq]
        _ = t_seq (φ m) * z_seq (φ m) i - t_seq (φ m) / B_seq (φ m) := by
          dsimp [z_seq]
          field_simp [ne_of_gt hB_pos]
    have hlim_lhs : Tendsto (fun m => ∑ j, M i j * z_seq (φ m) j) atTop (𝓝 (∑ j, M i j * z j)) :=
      tendsto_finsetSum _ (fun j _ => (hz_coord j).const_mul (M i j))
    have ht_sub : Tendsto (fun m => t_seq (φ m)) atTop (𝓝 ρ) :=
      ht_tendsto.comp hφ_mono.tendsto_atTop
    have herr_zero : Tendsto (fun m => t_seq (φ m) / B_seq (φ m)) atTop (𝓝 0) := by
      have hupper : Tendsto (fun m => 2 * (t_seq (φ m) - ρ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m => 2 * (t_seq (φ m) - ρ)) atTop (𝓝 (2 * (ρ - ρ))) :=
          (ht_sub.sub tendsto_const_nhds).const_mul 2
        simpa only [sub_self, mul_zero] using h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
      · intro m
        have ht_pos : 0 < t_seq (φ m) := (ht_mem (φ m)).1
        have hB_pos : 0 < B_seq (φ m) :=
          lt_of_lt_of_le zero_lt_one (hS_props (t_seq (φ m)) (ht_mem (φ m))).2.2.1
        exact div_nonneg (le_of_lt ht_pos) (le_of_lt hB_pos)
      · intro m
        exact (hS_props (t_seq (φ m)) (ht_mem (φ m))).2.2.2
    have hlim_rhs : Tendsto (fun m => t_seq (φ m) * z_seq (φ m) i - t_seq (φ m) / B_seq (φ m))
        atTop (𝓝 (ρ * z i)) := by
      simpa only [sub_zero] using (ht_sub.mul (hz_coord i)).sub herr_zero
    exact tendsto_nhds_unique hlim_lhs (by simpa only [← hstep] using hlim_rhs)
  have hex_pos : ∃ j₀ : Fin n, 0 < z j₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : Fin n, z i ≤ 0 := Finset.sum_nonpos (fun i _ => hall i)
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_pos
  have hz_pos : ∀ i, 0 < z i := by
    intro i
    have hpath := hconn i j₀
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact hj₀
    | @head a b hab _ ih =>
      have hterm : 0 < M a b * z b := mul_pos hab ih
      have hle : M a b * z b ≤ ∑ k, M a k * z k :=
        Finset.single_le_sum (fun k _ => mul_nonneg (hM_nonneg a k) (hz_nonneg k)) (Finset.mem_univ b)
      have hρz : 0 < ρ * z a := by
        rw [← hz_eig a]
        linarith
      exact pos_of_mul_pos_right hρz (le_of_lt hρ_pos)
  refine ⟨z, hz_pos, fun i => ?_⟩
  rw [hz_eig i]
  nlinarith [hz_pos i, hρ_gt_one]

private lemma posCoeff_pos {n : ℕ} (e : EqType n) : 0 < e.posCoeff := by
  cases e <;> norm_num [EqType.posCoeff]

private lemma negCoeff_nonneg {n : ℕ} (e : EqType n) (j : Fin n) : 0 ≤ e.negCoeff j := by
  cases e <;> simp only [EqType.negCoeff] <;> split_ifs <;> norm_num

private lemma hasEdge_imp_negCoeff_pos {n : ℕ} (e : EqType n) (j : Fin n)
    (h : e.hasEdge j) : 0 < e.negCoeff j := by
  cases e with
  | prod u v =>
    simp only [EqType.hasEdge] at h
    simp only [EqType.negCoeff]
    rcases h with rfl | rfl <;> simp <;> split_ifs <;> norm_num
  | lin u =>
    simp only [EqType.hasEdge] at h
    subst h
    simp [EqType.negCoeff]
  | sq u =>
    simp only [EqType.hasEdge] at h
    subst h
    simp [EqType.negCoeff]

private lemma sum_negCoeff_mul {n : ℕ} (e : EqType n) (z : Fin n → ℝ) :
    ∑ j : Fin n, e.negCoeff j * z j =
      match e with
      | .prod u v => z u + z v
      | .lin u => z u
      | .sq u => z u := by
  cases e with
  | prod u v =>
    simp only [EqType.negCoeff, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | lin u =>
    simp only [EqType.negCoeff, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | sq u =>
    simp only [EqType.negCoeff, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private def stepMap {n : ℕ} (eqs : Fin n → EqType n) (w : Fin n → ℝ) (x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  match eqs i with
  | .prod j k => w i + x j * x k
  | .lin j => w i + x j
  | .sq j => Real.sqrt (w i + x j)

private lemma stepMap_continuous {n : ℕ} (eqs : Fin n → EqType n) (w : Fin n → ℝ) :
    Continuous (stepMap eqs w) := by
  apply continuous_pi
  intro i
  dsimp [stepMap]
  cases eqs i with
  | prod j k => fun_prop
  | lin j => fun_prop
  | sq j => fun_prop

private lemma stepMap_mono {n : ℕ} (eqs : Fin n → EqType n) (w : Fin n → ℝ)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    ∀ i, stepMap eqs w x i ≤ stepMap eqs w y i := by
  intro i
  dsimp [stepMap]
  cases eqs i with
  | prod j k =>
    have hyk : 0 ≤ y k := le_trans (hx k) (hxy k)
    have hmul : x j * x k ≤ y j * y k :=
      mul_le_mul (hxy j) (hxy k) (hx k) (le_trans (hx j) (hxy j))
    linarith
  | lin j => linarith [hxy j]
  | sq j =>
    apply Real.sqrt_le_sqrt
    linarith [hxy j]

end

end OMA.P_mo_477815

open OMA.S_mo_477815 OMA.P_mo_477815 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_477815.main := by
  intro n hn a ha eqs _hvalid hconn ⟨v, hv_pos, hv_ineq⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M : Fin n → Fin n → ℝ := fun i j => (eqs i).negCoeff j / (eqs i).posCoeff
  have hM_nonneg : ∀ i j, 0 ≤ M i j :=
    fun i j => div_nonneg (negCoeff_nonneg (eqs i) j) (le_of_lt (posCoeff_pos (eqs i)))
  have hM_conn : ∀ i j : Fin n, Relation.ReflTransGen (fun u v => 0 < M u v) i j := by
    intro i j
    refine Relation.ReflTransGen.mono (fun u v huv => ?_) i j (hconn i j)
    exact div_pos (hasEdge_imp_negCoeff_pos (eqs u) v huv) (posCoeff_pos (eqs u))
  let u_vec : Fin n → ℝ := fun i => (eqs i).posCoeff * v i
  have hu_pos : ∀ i, 0 < u_vec i := fun i => mul_pos (posCoeff_pos (eqs i)) (hv_pos i)
  have hu_gt : ∀ j, u_vec j < ∑ i, M i j * u_vec i := by
    intro j
    have hrew : ∑ i, M i j * u_vec i = ∑ i, (eqs i).negCoeff j * v i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp [M, u_vec]
      field_simp [ne_of_gt (posCoeff_pos (eqs i))]
    rw [hrew]
    exact hv_ineq j
  obtain ⟨z, hz_pos, hz_gt⟩ := exists_pos_mulVec_gt M hM_nonneg hM_conn u_vec hu_pos hu_gt
  have hz_ineq : ∀ i, (eqs i).posCoeff * z i < ∑ j, (eqs i).negCoeff j * z j := by
    intro i
    have h1 := hz_gt i
    have h2 : ∑ j, M i j * z j = (∑ j, (eqs i).negCoeff j * z j) / (eqs i).posCoeff := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => by dsimp [M]; ring)
    rw [h2, lt_div_iff₀ (posCoeff_pos (eqs i))] at h1
    linarith
  -- Construct supersolution u_i = 1 - ε * z_i with u_i > 0 and s_i(u) > 0
  let bound : Fin n → ℝ := fun i =>
    match eqs i with
    | .prod j k => min (1 / (2 * z i)) ((z j + z k - z i) / (2 * z j * z k))
    | .lin _ => 1 / (2 * z i)
    | .sq _ => 1 / (2 * z i)
  have hbound_pos : ∀ i, 0 < bound i := by
    intro i
    have hi := hz_ineq i
    rw [sum_negCoeff_mul] at hi
    dsimp [bound]
    cases heq : eqs i with
    | prod j k =>
      rw [heq] at hi
      simp only [EqType.posCoeff, one_mul] at hi
      apply lt_min
      · exact div_pos one_pos (mul_pos two_pos (hz_pos i))
      · exact div_pos (by linarith) (mul_pos (mul_pos two_pos (hz_pos j)) (hz_pos k))
    | lin j => exact div_pos one_pos (mul_pos two_pos (hz_pos i))
    | sq j => exact div_pos one_pos (mul_pos two_pos (hz_pos i))
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty bound
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hbound_pos i
  let u : Fin n → ℝ := fun i => 1 - ε * z i
  have hu_val_pos : ∀ i, 0 < u i := by
    intro i
    have hle : ε ≤ bound i := Finset.inf'_le bound (Finset.mem_univ i)
    have hle1 : ε ≤ 1 / (2 * z i) := by
      dsimp [bound] at hle
      cases heq : eqs i with
      | prod j k => rw [heq] at hle; exact le_trans hle (min_le_left _ _)
      | lin j => rw [heq] at hle; exact hle
      | sq j => rw [heq] at hle; exact hle
    have hmul : ε * z i ≤ 1 / 2 := by
      have h1 : ε * (2 * z i) ≤ 1 := (le_div_iff₀ (mul_pos two_pos (hz_pos i))).mp hle1
      linarith
    dsimp [u]
    linarith
  have hsu_pos : ∀ i, 0 < (eqs i).eval a u i := by
    intro i
    have hi := hz_ineq i
    rw [sum_negCoeff_mul] at hi
    have hle : ε ≤ bound i := Finset.inf'_le bound (Finset.mem_univ i)
    cases heq : eqs i with
    | prod j k =>
      dsimp [bound] at hle
      rw [heq] at hi hle
      simp only [EqType.posCoeff, one_mul] at hi
      have hle2 : ε ≤ (z j + z k - z i) / (2 * z j * z k) := le_trans hle (min_le_right _ _)
      have hmul : ε * (2 * z j * z k) ≤ z j + z k - z i :=
        (le_div_iff₀ (mul_pos (mul_pos two_pos (hz_pos j)) (hz_pos k))).mp hle2
      simp only [EqType.eval, u]
      apply mul_pos (ha i)
      have hdiff : (1 - ε * z i) - (1 - ε * z j) * (1 - ε * z k) =
          ε * (z j + z k - z i - ε * z j * z k) := by ring
      rw [hdiff]
      apply mul_pos hε_pos
      linarith
    | lin j =>
      rw [heq] at hi
      simp only [EqType.posCoeff, one_mul] at hi
      simp only [EqType.eval, u]
      apply mul_pos (ha i)
      have hdiff : (1 - ε * z i) - (1 - ε * z j) = ε * (z j - z i) := by ring
      rw [hdiff]
      exact mul_pos hε_pos (by linarith)
    | sq j =>
      rw [heq] at hi
      simp only [EqType.posCoeff] at hi
      simp only [EqType.eval, u]
      apply mul_pos (ha i)
      have hdiff : (1 - ε * z i) ^ 2 - (1 - ε * z j) =
          ε * (z j - 2 * z i) + (ε * z i) ^ 2 := by ring
      rw [hdiff]
      have h1 : 0 < ε * (z j - 2 * z i) := mul_pos hε_pos (by linarith)
      have h2 : 0 ≤ (ε * z i) ^ 2 := sq_nonneg _
      linarith
  -- Scale w_i = lam * v_i / a_i so that stepMap eqs w u ≤ u
  let lam : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => (eqs i).eval a u i / v i)
  have hlam_pos : 0 < lam := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact div_pos (hsu_pos i) (hv_pos i)
  let w : Fin n → ℝ := fun i => lam * v i / a i
  have hw_pos : ∀ i, 0 < w i := fun i => div_pos (mul_pos hlam_pos (hv_pos i)) (ha i)
  have hstep_u : ∀ i, stepMap eqs w u i ≤ u i := by
    intro i
    have hlam_le : lam ≤ (eqs i).eval a u i / v i := Finset.inf'_le _ (Finset.mem_univ i)
    have hlam_mul : lam * v i ≤ (eqs i).eval a u i := (le_div_iff₀ (hv_pos i)).mp hlam_le
    have hw_le : w i ≤ (eqs i).eval a u i / a i := by
      dsimp [w]
      exact div_le_div_of_nonneg_right hlam_mul (le_of_lt (ha i))
    dsimp [stepMap]
    cases heq : eqs i with
    | prod j k =>
      rw [heq] at hw_le
      simp only [EqType.eval] at hw_le
      rw [mul_div_cancel_left₀ _ (ne_of_gt (ha i))] at hw_le
      linarith
    | lin j =>
      rw [heq] at hw_le
      simp only [EqType.eval] at hw_le
      rw [mul_div_cancel_left₀ _ (ne_of_gt (ha i))] at hw_le
      linarith
    | sq j =>
      rw [heq] at hw_le
      simp only [EqType.eval] at hw_le
      rw [mul_div_cancel_left₀ _ (ne_of_gt (ha i))] at hw_le
      have hsq : w i + u j ≤ (u i) ^ 2 := by linarith
      calc
        Real.sqrt (w i + u j) ≤ Real.sqrt ((u i) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = u i := Real.sqrt_sq (le_of_lt (hu_val_pos i))
  have hstep_zero_pos : ∀ i, 0 < stepMap eqs w 0 i := by
    intro i
    dsimp [stepMap]
    cases eqs i with
    | prod j k => simp only [mul_zero, add_zero]; exact hw_pos i
    | lin j => simp only [add_zero]; exact hw_pos i
    | sq j => simp only [add_zero]; exact Real.sqrt_pos.mpr (hw_pos i)
  -- Iterate stepMap from 0 to get fixed point x*
  let seq : ℕ → Fin n → ℝ := fun m => (stepMap eqs w)^[m] 0
  have hseq_bounds : ∀ m i, 0 ≤ seq m i ∧ seq m i ≤ u i := by
    intro m
    induction m with
    | zero =>
      intro i
      exact ⟨le_refl 0, le_of_lt (hu_val_pos i)⟩
    | succ m ih =>
      intro i
      have hrew : seq (m + 1) i = stepMap eqs w (seq m) i := by
        simp [seq, Function.iterate_succ_apply']
      rw [hrew]
      refine ⟨?_, ?_⟩
      · exact le_trans (le_of_lt (hstep_zero_pos i))
          (stepMap_mono eqs w (fun _ => le_refl 0) (fun j => (ih j).1) i)
      · exact le_trans
          (stepMap_mono eqs w (fun j => (ih j).1) (fun j => (ih j).2) i)
          (hstep_u i)
  have hseq_le_succ : ∀ m i, seq m i ≤ seq (m + 1) i := by
    intro m
    induction m with
    | zero =>
      intro i
      have hrew : seq 1 i = stepMap eqs w 0 i := by simp [seq]
      rw [hrew]
      exact le_of_lt (hstep_zero_pos i)
    | succ m ih =>
      intro i
      have hrew1 : seq (m + 1) i = stepMap eqs w (seq m) i := by
        simp [seq, Function.iterate_succ_apply']
      have hrew2 : seq (m + 2) i = stepMap eqs w (seq (m + 1)) i := by
        simp [seq, Function.iterate_succ_apply']
      rw [hrew1, hrew2]
      exact stepMap_mono eqs w (fun j => (hseq_bounds m j).1) ih i
  let x : Fin n → ℝ := fun i => ⨆ m : ℕ, seq m i
  have hseq_bdd : ∀ i, BddAbove (Set.range (fun m => seq m i)) := by
    intro i
    refine ⟨u i, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (hseq_bounds m i).2
  have hseq_mono : ∀ i, Monotone (fun m => seq m i) :=
    fun i => monotone_nat_of_le_succ (fun m => hseq_le_succ m i)
  have hseq_tendsto : Tendsto seq atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro i
    exact tendsto_atTop_ciSup (hseq_mono i) (hseq_bdd i)
  have hx_fixed : stepMap eqs w x = x := by
    have hlim1 : Tendsto (fun m => stepMap eqs w (seq m)) atTop (𝓝 (stepMap eqs w x)) :=
      ((stepMap_continuous eqs w).tendsto x).comp hseq_tendsto
    have hlim2 : Tendsto (fun m => seq (m + 1)) atTop (𝓝 x) :=
      (tendsto_add_atTop_iff_nat 1).mpr hseq_tendsto
    have hstep_eq : (fun m => stepMap eqs w (seq m)) = (fun m => seq (m + 1)) := by
      ext m i
      simp [seq, Function.iterate_succ_apply']
    rw [hstep_eq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have hx_pos : ∀ i, 0 < x i := by
    intro i
    have h1 : seq 1 i = stepMap eqs w 0 i := by simp [seq]
    calc
      0 < stepMap eqs w 0 i := hstep_zero_pos i
      _ = seq 1 i := h1.symm
      _ ≤ x i := le_ciSup (hseq_bdd i) 1
  have heval : ∀ i, (eqs i).eval a x i = lam * v i := by
    intro i
    have hfi : stepMap eqs w x i = x i := congrFun hx_fixed i
    dsimp [stepMap] at hfi
    cases heq : eqs i with
    | prod j k =>
      rw [heq] at hfi
      simp only [EqType.eval]
      have hsub : x i - x j * x k = w i := by linarith
      rw [hsub]
      dsimp [w]
      exact mul_div_cancel₀ _ (ne_of_gt (ha i))
    | lin j =>
      rw [heq] at hfi
      simp only [EqType.eval]
      have hsub : x i - x j = w i := by linarith
      rw [hsub]
      dsimp [w]
      exact mul_div_cancel₀ _ (ne_of_gt (ha i))
    | sq j =>
      rw [heq] at hfi
      simp only [EqType.eval]
      have hnonneg : 0 ≤ w i + x j := le_of_lt (add_pos (hw_pos i) (hx_pos j))
      have hsq : (x i) ^ 2 = w i + x j := by
        rw [← hfi, Real.sq_sqrt hnonneg]
      have hsub : (x i) ^ 2 - x j = w i := by linarith
      rw [hsub]
      dsimp [w]
      exact mul_div_cancel₀ _ (ne_of_gt (ha i))
  refine ⟨x, hx_pos, ?_, ?_⟩
  · intro i
    dsimp only
    rw [heval i]
    exact mul_pos hlam_pos (hv_pos i)
  · intro i
    dsimp only
    simp_rw [heval]
    have hrew : ∑ j, (eqs j).negCoeff i * (lam * v j) =
        lam * ∑ j, (eqs j).negCoeff i * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hrew]
    have hrew2 : (eqs i).posCoeff * (lam * v i) = lam * ((eqs i).posCoeff * v i) := by ring
    rw [hrew2]
    exact mul_lt_mul_of_pos_left (hv_ineq i) hlam_pos

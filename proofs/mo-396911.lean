import OMAStatements.S_mo_396911
import Mathlib

namespace OMA.S_mo_396911

private def bSign (c : Bool) : ℝ := if c then 1 else -1

private lemma bSign_sq (c : Bool) : bSign c ^ 2 = 1 := by
  cases c <;> norm_num [bSign]

private lemma cosh_le_exp_sq_half (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  have h := Real.cosh_le_exp_half_sq x
  rwa [Real.cosh_eq] at h

private lemma sum_prod_exp_sign {m : ℕ} (a : Fin m → ℝ) :
    (∑ s : Fin m → Bool, Real.exp (∑ j : Fin m, a j * bSign (s j))) =
      ∏ j : Fin m, (Real.exp (a j) + Real.exp (-a j)) := by
  have h1 : ∀ s : Fin m → Bool,
      Real.exp (∑ j : Fin m, a j * bSign (s j)) = ∏ j : Fin m, Real.exp (a j * bSign (s j)) :=
    fun s => Real.exp_sum Finset.univ _
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (j : Fin m) (c : Bool) => Real.exp (a j * bSign c))]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp [Fintype.sum_bool, bSign]

private lemma sum_sign_eq_zero {m : ℕ} (j : Fin m) :
    (∑ s : Fin m → Bool, bSign (s j)) = 0 := by
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun s k => if k = j then !s k else s k
      invFun := fun s k => if k = j then !s k else s k
      left_inv := fun s => by funext k; split_ifs <;> simp
      right_inv := fun s => by funext k; split_ifs <;> simp }
  have h1 : (∑ s : Fin m → Bool, bSign (s j)) = ∑ s : Fin m → Bool, bSign (flip s j) :=
    (Equiv.sum_comp flip (fun s => bSign (s j))).symm
  have h2 : ∀ s : Fin m → Bool, bSign (flip s j) = -bSign (s j) := by
    intro s
    simp only [flip, Equiv.coe_fn_mk, ite_true, bSign]
    cases s j <;> norm_num
  simp_rw [h2, Finset.sum_neg_distrib] at h1
  linarith

private theorem w_main :
    ∀ K : ℝ, 0 < K →
      ∃ m : ℕ, 0 < m ∧
      ∃ (y : Bool → (Fin m → Bool) → Bool × Fin m → ℝ)
        (w : Bool × Fin m → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, (w i)^2) = 1 ∧
        (∀ i, mean (fun b s => y b s i) = 0) ∧
        (∀ b s, (∑ i, (y b s i)^2) = (m : ℝ)) ∧
        (∀ v : Bool × Fin m → ℝ, ∀ t : ℝ,
          mean (fun b s => Real.exp (t * ∑ i, v i * y b s i)) ≤
            Real.exp (t^2 * (∑ i, (v i)^2) / 2)) ∧
        2 < mean (fun b s =>
          Real.exp (|∑ i, w i * ((y b s i)^2 - mean (fun b' s' => (y b' s' i)^2))| / K)) := by
  intro K hK
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * K)
  let m : ℕ := (k + 1) ^ 2
  have hm_pos : 0 < m := by positivity
  have hm_r_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
  let y : Bool → (Fin m → Bool) → Bool × Fin m → ℝ :=
    fun b s i => if i.1 = b then bSign (s i.2) else 0
  let w : Bool × Fin m → ℝ :=
    fun i => if i.1 = false then 1 / Real.sqrt (m : ℝ) else 0
  refine ⟨m, hm_pos, y, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp [w]
    split_ifs <;> positivity
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : (∑ j : Fin m, w (true, j) ^ 2) = 0 := by simp [w]
    have hfalse : (∑ j : Fin m, w (false, j) ^ 2) = 1 := by
      simp only [w, ite_true, one_div, inv_pow, Real.sq_sqrt hm_r_pos.le, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_r_pos.ne']
    rw [htrue, hfalse, zero_add]
  · intro ⟨bi, ji⟩
    unfold mean
    cases bi
    · have h1 : (∑ s : Fin m → Bool, y false s (false, ji)) = 0 := by
        simpa [y] using sum_sign_eq_zero ji
      have h2 : (∑ s : Fin m → Bool, y true s (false, ji)) = 0 := by simp [y]
      rw [h1, h2]; simp
    · have h1 : (∑ s : Fin m → Bool, y false s (true, ji)) = 0 := by simp [y]
      have h2 : (∑ s : Fin m → Bool, y true s (true, ji)) = 0 := by
        simpa [y] using sum_sign_eq_zero ji
      rw [h1, h2]; simp
  · intro b s
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> simp [y, bSign_sq]
  · intro v t
    unfold mean
    have hblock : ∀ b : Bool,
        (∑ s : Fin m → Bool, Real.exp (t * ∑ i, v i * y b s i)) / (2 : ℝ) ^ m ≤
          Real.exp (t ^ 2 * (∑ i, v i ^ 2) / 2) := by
      intro b
      have hinner : ∀ s : Fin m → Bool,
          t * ∑ i, v i * y b s i = ∑ j : Fin m, (t * v (b, j)) * bSign (s j) := by
        intro s
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum]
        cases b <;> simp [y, Finset.mul_sum, mul_assoc]
      simp_rw [hinner]
      rw [sum_prod_exp_sign]
      have hpow : (2 : ℝ) ^ m = ∏ _j : Fin m, (2 : ℝ) := by simp
      rw [hpow, ← Finset.prod_div_distrib]
      have hprod_le : (∏ j : Fin m, (Real.exp (t * v (b, j)) + Real.exp (-(t * v (b, j)))) / 2) ≤
          ∏ j : Fin m, Real.exp ((t * v (b, j)) ^ 2 / 2) := by
        refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => cosh_le_exp_sq_half _)
      rw [← Real.exp_sum] at hprod_le
      refine le_trans hprod_le (Real.exp_le_exp.2 ?_)
      have hsum_eq : (∑ j : Fin m, (t * v (b, j)) ^ 2 / 2) =
          t ^ 2 * (∑ j : Fin m, v (b, j) ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
      rw [hsum_eq]
      have hsub : (∑ j : Fin m, v (b, j) ^ 2) ≤ ∑ i : Bool × Fin m, v i ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        cases b
        · linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (v (true, j)))]
        · linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (v (false, j)))]
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsplit : ((∑ s, Real.exp (t * ∑ i, v i * y false s i)) +
        (∑ s, Real.exp (t * ∑ i, v i * y true s i))) / (2 * 2 ^ m) =
        ((∑ s, Real.exp (t * ∑ i, v i * y false s i)) / 2 ^ m +
        (∑ s, Real.exp (t * ∑ i, v i * y true s i)) / 2 ^ m) / 2 := by
      field_simp [h2m.ne']
    rw [hsplit]
    linarith [hblock false, hblock true]
  · have hmean_sq : ∀ i : Bool × Fin m, mean (fun b' s' => (y b' s' i) ^ 2) = 1 / 2 := by
      intro ⟨bi, ji⟩
      unfold mean
      have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by simp
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      cases bi
      · simp only [y, ite_true, ite_false, bSign_sq, zero_pow (by decide : 2 ≠ 0),
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero, hcard]
        field_simp [h2m.ne']
      · simp only [y, ite_true, ite_false, bSign_sq, zero_pow (by decide : 2 ≠ 0),
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, zero_add, hcard]
        field_simp [h2m.ne']
    simp_rw [hmean_sq]
    have habs_val : ∀ b s,
        |∑ i : Bool × Fin m, w i * (y b s i ^ 2 - 1 / 2)| = Real.sqrt (m : ℝ) / 2 := by
      intro b s
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue : (∑ j : Fin m, w (true, j) * (y b s (true, j) ^ 2 - 1 / 2)) = 0 := by
        simp [w]
      rw [htrue, zero_add]
      have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm_r_pos
      cases b
      · simp only [w, y, ite_true, bSign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have heq : (m : ℝ) * (1 / Real.sqrt (m : ℝ) * (1 - 1 / 2)) = Real.sqrt (m : ℝ) / 2 := by
          have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_r_pos.le
          field_simp [hsq_pos.ne']
          linarith
        rw [heq, abs_of_pos (by positivity)]
      · simp only [w, y, ite_true, ite_false, zero_pow (by decide : 2 ≠ 0), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have heq : (m : ℝ) * (1 / Real.sqrt (m : ℝ) * (0 - 1 / 2)) = -(Real.sqrt (m : ℝ) / 2) := by
          have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_r_pos.le
          field_simp [hsq_pos.ne']
          linarith
        rw [heq, abs_neg, abs_of_pos (by positivity)]
    simp_rw [habs_val]
    have hmean_const : mean (fun (_ : Bool) (_ : Fin m → Bool) =>
        Real.exp (Real.sqrt (m : ℝ) / 2 / K)) = Real.exp (Real.sqrt (m : ℝ) / 2 / K) := by
      unfold mean
      have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by simp
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      field_simp [h2m.ne']
      ring
    rw [hmean_const]
    have hsqrt_m : Real.sqrt (m : ℝ) = (k : ℝ) + 1 := by
      have hm_eq : (m : ℝ) = ((k : ℝ) + 1) ^ 2 := by
        dsimp [m]; push_cast; ring
      rw [hm_eq, Real.sqrt_sq (by positivity)]
    rw [hsqrt_m]
    have hgt1 : 1 < ((k : ℝ) + 1) / 2 / K := by
      rw [div_div, one_lt_div (by positivity)]
      linarith
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    exact lt_trans hexp1 (Real.exp_lt_exp.2 hgt1)

end OMA.S_mo_396911

theorem OMA.solution : type_of% @OMA.S_mo_396911.main := OMA.S_mo_396911.w_main

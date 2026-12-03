import OMAStatements.S_mo_215848

open MeasureTheory
open scoped ENNReal

namespace Mo215848Disproof

open OMA.S_mo_215848

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def v : Fin 4 → R2 :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -2]]

private def u : Fin 4 → ℝ := ![1, 0, 1, 0]

private noncomputable def x : R2 := WithLp.toLp 2 ![0, 0]

private noncomputable def V (i : Fin 4) : R3 := lift (v i) (u i)

private lemma finRotate_four_0 : finRotate 4 0 = 1 := by decide
private lemma finRotate_four_1 : finRotate 4 1 = 2 := by decide
private lemma finRotate_four_2 : finRotate 4 2 = 3 := by decide
private lemma finRotate_four_3 : finRotate 4 3 = 0 := by decide

private lemma lift_0 (p : R2) (h : ℝ) : lift p h 0 = p 0 := rfl
private lemma lift_1 (p : R2) (h : ℝ) : lift p h 1 = p 1 := rfl
private lemma lift_2 (p : R2) (h : ℝ) : lift p h 2 = h := rfl

private lemma x_0 : x 0 = 0 := rfl
private lemma x_1 : x 1 = 0 := rfl

private lemma v_0_0 : v 0 0 = 1 := rfl
private lemma v_0_1 : v 0 1 = 0 := rfl
private lemma v_1_0 : v 1 0 = 0 := rfl
private lemma v_1_1 : v 1 1 = 2 := rfl
private lemma v_2_0 : v 2 0 = -1 := rfl
private lemma v_2_1 : v 2 1 = 0 := rfl
private lemma v_3_0 : v 3 0 = 0 := rfl
private lemma v_3_1 : v 3 1 = -2 := rfl

private lemma u_0 : u 0 = 1 := rfl
private lemma u_1 : u 1 = 0 := rfl
private lemma u_2 : u 2 = 1 := rfl
private lemma u_3 : u 3 = 0 := rfl

private lemma isConvexPolygon_v : IsConvexPolygon 4 v := by
  intro i j hji hjr
  fin_cases i <;> fin_cases j <;>
    simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false,
      finRotate_four_0, finRotate_four_1, finRotate_four_2, finRotate_four_3,
      orient, v_0_0, v_0_1, v_1_0, v_1_1, v_2_0, v_2_1, v_3_0, v_3_1] <;>
    norm_num

private lemma x_mem_interior : x ∈ interior (convexHull ℝ (Set.range v)) := by
  rw [mem_interior]
  refine ⟨Metric.ball x (1 / 2), ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  intro p hp
  rw [Metric.mem_ball, EuclideanSpace.dist_eq] at hp
  simp only [Fin.sum_univ_two, x_0, x_1, Real.dist_eq, sub_zero, sq_abs] at hp
  have hsq : p 0 ^ 2 + p 1 ^ 2 < (1 / 2 : ℝ) ^ 2 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)).mp hp
  have ha1 : -(1 / 2 : ℝ) < p 0 := by nlinarith
  have ha2 : p 0 < 1 / 2 := by nlinarith
  have hb1 : -(1 / 2 : ℝ) < p 1 := by nlinarith
  have hb2 : p 1 < 1 / 2 := by nlinarith
  let w : Fin 4 → ℝ := ![(1 + 2 * p 0) / 4, (1 + p 1) / 4, (1 - 2 * p 0) / 4, (1 - p 1) / 4]
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> dsimp [w] <;> linarith
  have hw_sum : ∑ i : Fin 4, w i = 1 := by
    simp [Fin.sum_univ_four, w]
    ring
  have hp_eq : ∑ i : Fin 4, w i • v i = p := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_four, w, v_0_0, v_0_1, v_1_0, v_1_1, v_2_0, v_2_1, v_3_0,
      v_3_1] <;> ring
  rw [← hp_eq]
  exact (convex_convexHull ℝ (Set.range v)).sum_mem hw_nonneg hw_sum fun i _ =>
    subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩

private lemma not_coplanar_V : ¬ Coplanar ℝ (Set.range V) := by
  intro hcop
  have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range V)) ≤ 2 := hcop.finrank_le_two
  have htop : vectorSpan ℝ (Set.range V) = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have hd0 : V 0 - V 3 ∈ vectorSpan ℝ (Set.range V) :=
      vsub_mem_vectorSpan ℝ ⟨0, rfl⟩ ⟨3, rfl⟩
    have hd1 : V 1 - V 3 ∈ vectorSpan ℝ (Set.range V) :=
      vsub_mem_vectorSpan ℝ ⟨1, rfl⟩ ⟨3, rfl⟩
    have hd2 : V 2 - V 3 ∈ vectorSpan ℝ (Set.range V) :=
      vsub_mem_vectorSpan ℝ ⟨2, rfl⟩ ⟨3, rfl⟩
    have hp : p = ((p 2 + p 0) / 2) • (V 0 - V 3) +
        ((p 1 - 2 * p 2) / 4) • (V 1 - V 3) +
        ((p 2 - p 0) / 2) • (V 2 - V 3) := by
      ext k
      fin_cases k <;> simp [V, lift_0, lift_1, lift_2, v_0_0, v_0_1, v_1_0, v_1_1, v_2_0, v_2_1,
        v_3_0, v_3_1, u_0, u_1, u_2, u_3] <;> ring
    rw [hp]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hd0)
      (Submodule.smul_mem _ _ hd1)) (Submodule.smul_mem _ _ hd2)
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at hle
  omega

private lemma dist_V_formula (q : R3) (i : Fin 4) :
    dist q (V i) = Real.sqrt ((q 0 - v i 0) ^ 2 + (q 1 - v i 1) ^ 2 + (q 2 - u i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_three, V, lift_0, lift_1, lift_2, Real.dist_eq, sq_abs]

private lemma two_mul_sqrt_le (t r d : ℝ) :
    2 * Real.sqrt (r ^ 2 + d ^ 2) ≤
      Real.sqrt ((t - r) ^ 2 + d ^ 2) + Real.sqrt ((t + r) ^ 2 + d ^ 2) := by
  have h1 : 0 ≤ (t - r) ^ 2 + d ^ 2 := by positivity
  have h2 : 0 ≤ (t + r) ^ 2 + d ^ 2 := by positivity
  have h3 : 0 ≤ r ^ 2 + d ^ 2 := by positivity
  have hsq : (r ^ 2 + d ^ 2 - t ^ 2) ^ 2 ≤ ((t - r) ^ 2 + d ^ 2) * ((t + r) ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (t * d)]
  have hrt : r ^ 2 + d ^ 2 - t ^ 2 ≤
      Real.sqrt (((t - r) ^ 2 + d ^ 2) * ((t + r) ^ 2 + d ^ 2)) :=
    Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul h1] at hrt
  have hLHS : 0 ≤ 2 * Real.sqrt (r ^ 2 + d ^ 2) := by positivity
  have hRHS : 0 ≤ Real.sqrt ((t - r) ^ 2 + d ^ 2) + Real.sqrt ((t + r) ^ 2 + d ^ 2) := by
    positivity
  nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3]

private lemma sum_dist_two_thirds :
    ∑ i : Fin 4, dist (lift x (2 / 3)) (V i) = 2 * Real.sqrt 10 := by
  rw [Fin.sum_univ_four]
  simp only [dist_V_formula, lift_0, lift_1, lift_2, x_0, x_1,
    v_0_0, v_0_1, v_1_0, v_1_1, v_2_0, v_2_1, v_3_0, v_3_1, u_0, u_1, u_2, u_3]
  have h1 : Real.sqrt ((0 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 + (2 / 3 - 1) ^ 2) = Real.sqrt 10 / 3 := by
    rw [show ((0 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 + (2 / 3 - 1) ^ 2) = 10 / 9 by ring,
      Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt ((0 - 0 : ℝ) ^ 2 + (0 - 2) ^ 2 + (2 / 3 - 0) ^ 2) =
      2 * Real.sqrt 10 / 3 := by
    rw [show ((0 - 0 : ℝ) ^ 2 + (0 - 2) ^ 2 + (2 / 3 - 0) ^ 2) = 4 * (10 / 9) by ring,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  have h3 : Real.sqrt ((0 - -1 : ℝ) ^ 2 + (0 - 0) ^ 2 + (2 / 3 - 1) ^ 2) = Real.sqrt 10 / 3 := by
    rw [show ((0 - -1 : ℝ) ^ 2 + (0 - 0) ^ 2 + (2 / 3 - 1) ^ 2) = 10 / 9 by ring,
      Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : Real.sqrt ((0 - 0 : ℝ) ^ 2 + (0 - -2) ^ 2 + (2 / 3 - 0) ^ 2) =
      2 * Real.sqrt 10 / 3 := by
    rw [show ((0 - 0 : ℝ) ^ 2 + (0 - -2) ^ 2 + (2 / 3 - 0) ^ 2) = 4 * (10 / 9) by ring,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  linarith

private lemma isGeometricMedian_two_thirds : IsGeometricMedian V (lift x (2 / 3)) := by
  intro q
  rw [sum_dist_two_thirds, Fin.sum_univ_four]
  have hd0 : Real.sqrt ((q 0 - 1) ^ 2 + (q 2 - 1) ^ 2) ≤ dist q (V 0) := by
    rw [dist_V_formula, v_0_0, v_0_1, u_0]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (q 1)])
  have hd2 : Real.sqrt ((q 0 + 1) ^ 2 + (q 2 - 1) ^ 2) ≤ dist q (V 2) := by
    rw [dist_V_formula, v_2_0, v_2_1, u_2]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (q 1)])
  have hd1 : Real.sqrt ((q 1 - 2) ^ 2 + q 2 ^ 2) ≤ dist q (V 1) := by
    rw [dist_V_formula, v_1_0, v_1_1, u_1]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (q 0)])
  have hd3 : Real.sqrt ((q 1 + 2) ^ 2 + q 2 ^ 2) ≤ dist q (V 3) := by
    rw [dist_V_formula, v_3_0, v_3_1, u_3]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (q 0)])
  have h02 := two_mul_sqrt_le (q 0) 1 (q 2 - 1)
  have h13 := two_mul_sqrt_le (q 1) 2 (q 2)
  have hc1 : 0 ≤ 1 ^ 2 + (q 2 - 1) ^ 2 := by positivity
  have hc2 : 0 ≤ 2 ^ 2 + q 2 ^ 2 := by positivity
  have hcsq : (2 + q 2 - q 2 ^ 2) ^ 2 ≤ (1 ^ 2 + (q 2 - 1) ^ 2) * (2 ^ 2 + q 2 ^ 2) := by
    nlinarith [sq_nonneg (3 * q 2 - 2)]
  have hcrt : 2 + q 2 - q 2 ^ 2 ≤
      Real.sqrt ((1 ^ 2 + (q 2 - 1) ^ 2) * (2 ^ 2 + q 2 ^ 2)) :=
    Real.le_sqrt_of_sq_le hcsq
  rw [Real.sqrt_mul hc1] at hcrt
  have h10 : Real.sqrt 10 ≤ Real.sqrt (1 ^ 2 + (q 2 - 1) ^ 2) + Real.sqrt (2 ^ 2 + q 2 ^ 2) := by
    have hL : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg _
    have hR : 0 ≤ Real.sqrt (1 ^ 2 + (q 2 - 1) ^ 2) + Real.sqrt (2 ^ 2 + q 2 ^ 2) := by positivity
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), Real.sq_sqrt hc1, Real.sq_sqrt hc2]
  linarith

private lemma not_isGeometricMedian_four_fifths : ¬ IsGeometricMedian V (lift x (4 / 5)) := by
  intro hmed
  have hle := hmed (lift x (2 / 3))
  rw [sum_dist_two_thirds, Fin.sum_univ_four] at hle
  simp only [dist_V_formula, lift_0, lift_1, lift_2, x_0, x_1,
    v_0_0, v_0_1, v_1_0, v_1_1, v_2_0, v_2_1, v_3_0, v_3_1, u_0, u_1, u_2, u_3] at hle
  have hA : (0 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 + (4 / 5 - 1) ^ 2 = 26 / 25 := by ring
  have hA' : (0 - -1 : ℝ) ^ 2 + (0 - 0) ^ 2 + (4 / 5 - 1) ^ 2 = 26 / 25 := by ring
  have hB : (0 - 0 : ℝ) ^ 2 + (0 - 2) ^ 2 + (4 / 5 - 0) ^ 2 = 116 / 25 := by ring
  have hB' : (0 - 0 : ℝ) ^ 2 + (0 - -2) ^ 2 + (4 / 5 - 0) ^ 2 = 116 / 25 := by ring
  rw [hA, hA', hB, hB'] at hle
  have hsum : Real.sqrt (26 / 25) + Real.sqrt (116 / 25) ≤ Real.sqrt 10 := by linarith
  have hsq1 : (Real.sqrt (26 / 25) + Real.sqrt (116 / 25)) ^ 2 ≤ Real.sqrt 10 ^ 2 := by
    nlinarith [Real.sqrt_nonneg (26 / 25), Real.sqrt_nonneg (116 / 25), Real.sqrt_nonneg 10]
  have hprod : Real.sqrt (26 / 25) * Real.sqrt (116 / 25) ≤ 54 / 25 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 26 / 25),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 116 / 25),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  have hsq2 : (Real.sqrt (26 / 25) * Real.sqrt (116 / 25)) ^ 2 ≤ (54 / 25 : ℝ) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (26 / 25) * Real.sqrt (116 / 25) := by positivity
    nlinarith
  have hmul : (Real.sqrt (26 / 25) * Real.sqrt (116 / 25)) ^ 2 = (26 / 25) * (116 / 25) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  linarith

private noncomputable def T (i : Fin 4) (h : ℝ) : Set R3 :=
  convexHull ℝ {lift x h, V i, V (finRotate 4 i)}

private def Δ2 : Set R2 := {w : R2 | 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 0 + w 1 ≤ 1}

private noncomputable def L (h : ℝ) : R2 →ₗ[ℝ] R3 where
  toFun w := WithLp.toLp 2 ![w 0, 2 * w 1, (1 - h) * w 0 - h * w 1]
  map_add' w₁ w₂ := by
    ext k
    fin_cases k <;> simp <;> ring
  map_smul' c w := by
    ext k
    fin_cases k <;> simp <;> ring

private lemma L_0 (h : ℝ) (w : R2) : L h w 0 = w 0 := rfl
private lemma L_1 (h : ℝ) (w : R2) : L h w 1 = 2 * w 1 := rfl
private lemma L_2 (h : ℝ) (w : R2) : L h w 2 = (1 - h) * w 0 - h * w 1 := rfl

private noncomputable def signMap (sx sy : ℝ) : R3 →ₗ[ℝ] R3 where
  toFun p := WithLp.toLp 2 ![sx * p 0, sy * p 1, p 2]
  map_add' p q := by
    ext k
    fin_cases k <;> simp <;> ring
  map_smul' c p := by
    ext k
    fin_cases k <;> simp <;> ring

private lemma signMap_0 (sx sy : ℝ) (p : R3) : signMap sx sy p 0 = sx * p 0 := rfl
private lemma signMap_1 (sx sy : ℝ) (p : R3) : signMap sx sy p 1 = sy * p 1 := rfl
private lemma signMap_2 (sx sy : ℝ) (p : R3) : signMap sx sy p 2 = p 2 := rfl

private lemma isometry_signMap {sx sy : ℝ} (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1) :
    Isometry (signMap sx sy) := by
  rw [isometry_iff_dist_eq]
  intro p q
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_three, signMap_0, signMap_1, signMap_2, Real.dist_eq, sq_abs]
  have hx : (sx * p 0 - sx * q 0) ^ 2 = (p 0 - q 0) ^ 2 := by
    calc (sx * p 0 - sx * q 0) ^ 2 = sx ^ 2 * (p 0 - q 0) ^ 2 := by ring
      _ = (p 0 - q 0) ^ 2 := by rw [hsx, one_mul]
  have hy : (sy * p 1 - sy * q 1) ^ 2 = (p 1 - q 1) ^ 2 := by
    calc (sy * p 1 - sy * q 1) ^ 2 = sy ^ 2 * (p 1 - q 1) ^ 2 := by ring
      _ = (p 1 - q 1) ^ 2 := by rw [hsy, one_mul]
  linarith

private noncomputable def σ : Fin 4 → (R3 →ₗ[ℝ] R3)
  | 0 => signMap 1 1
  | 1 => signMap (-1) 1
  | 2 => signMap (-1) (-1)
  | 3 => signMap 1 (-1)

private lemma isometry_σ (i : Fin 4) : Isometry (σ i) := by
  fin_cases i <;> exact isometry_signMap (by norm_num) (by norm_num)

private lemma convex_Δ2 : Convex ℝ Δ2 := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hw₁.1, hw₂.1]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hw₁.2.1, hw₂.2.1]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hw₁.2.2, hw₂.2.2]

private lemma T0_eq (h : ℝ) : T 0 h = (fun p => lift x h + p) '' (L h '' Δ2) := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · refine ⟨L h (WithLp.toLp 2 ![0, 0]), ⟨WithLp.toLp 2 ![0, 0], ?_, rfl⟩, ?_⟩
        · simp [Δ2]
        · ext k; fin_cases k <;> simp [L_0, L_1, L_2, lift_0, lift_1, lift_2, x_0, x_1]
      · refine ⟨L h (WithLp.toLp 2 ![1, 0]), ⟨WithLp.toLp 2 ![1, 0], ?_, rfl⟩, ?_⟩
        · simp [Δ2]
        · ext k; fin_cases k <;> simp [L_0, L_1, L_2, lift_0, lift_1, lift_2, x_0, x_1,
            V, v_0_0, v_0_1, u_0]
      · refine ⟨L h (WithLp.toLp 2 ![0, 1]), ⟨WithLp.toLp 2 ![0, 1], ?_, rfl⟩, ?_⟩
        · simp [Δ2]
        · ext k; fin_cases k <;> simp [L_0, L_1, L_2, lift_0, lift_1, lift_2, x_0, x_1,
            V, v_1_0, v_1_1, u_1]
    · have hc : Convex ℝ (L h '' Δ2) := convex_Δ2.linear_image (L h)
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      rcases hp₁ with ⟨q₁, hq₁, rfl⟩
      rcases hp₂ with ⟨q₂, hq₂, rfl⟩
      refine ⟨a • q₁ + b • q₂, hc hq₁ hq₂ ha hb hab, ?_⟩
      ext k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc lift x h k + (a * q₁ k + b * q₂ k)
          = (a + b) * lift x h k + (a * q₁ k + b * q₂ k) := by rw [hab, one_mul]
        _ = a * (lift x h k + q₁ k) + b * (lift x h k + q₂ k) := by ring
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    let c : Fin 3 → ℝ := ![1 - w 0 - w 1, w 0, w 1]
    let pts : Fin 3 → R3 := ![lift x h, V 0, V (finRotate 4 0)]
    have hc_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ c j := by
      intro j _
      fin_cases j <;> dsimp [c] <;> linarith [hw.1, hw.2.1, hw.2.2]
    have hc_sum : ∑ j : Fin 3, c j = 1 := by
      simp [Fin.sum_univ_three, c]
      ring
    have hpt_mem : ∀ j ∈ (Finset.univ : Finset (Fin 3)), pts j ∈ T 0 h := by
      intro j _
      fin_cases j
      · exact subset_convexHull ℝ _ (by simp [pts])
      · exact subset_convexHull ℝ _ (by simp [pts])
      · exact subset_convexHull ℝ _ (by simp [pts])
    have heq : lift x h + L h w = ∑ j : Fin 3, c j • pts j := by
      ext k
      fin_cases k <;> simp [Fin.sum_univ_three, c, pts, L_0, L_1, L_2, lift_0, lift_1, lift_2,
        x_0, x_1, V, v_0_0, v_0_1, v_1_0, v_1_1, u_0, u_1] <;> ring
    dsimp only
    rw [heq]
    exact (convex_convexHull ℝ _).sum_mem hc_nonneg hc_sum hpt_mem

private lemma Ti_eq (i : Fin 4) (h : ℝ) : T i h = (σ i) '' T 0 h := by
  dsimp only [T]
  rw [LinearMap.image_convexHull]
  congr 1
  fin_cases i
  · ext p
    simp only [Fin.zero_eta, finRotate_four_0, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨lift x h, Or.inl rfl, by
          ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, lift_0, lift_1, lift_2,
            x_0, x_1]⟩
      · exact ⟨V 0, Or.inr (Or.inl rfl), by
          ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0, lift_1,
            lift_2, v_0_0, v_0_1, u_0]⟩
      · exact ⟨V 1, Or.inr (Or.inr rfl), by
          ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0, lift_1,
            lift_2, v_1_0, v_1_1, u_1]⟩
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · left; ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, lift_0, lift_1,
          lift_2, x_0, x_1]
      · right; left; ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0,
          lift_1, lift_2, v_0_0, v_0_1, u_0]
      · right; right; ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0,
          lift_1, lift_2, v_1_0, v_1_1, u_1]
  · ext p
    simp only [Fin.mk_one, finRotate_four_0, finRotate_four_1, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨lift x h, Or.inl rfl, by
          ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, lift_0, lift_1, lift_2,
            x_0, x_1]⟩
      · exact ⟨V 1, Or.inr (Or.inr rfl), by
          ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0, lift_1,
            lift_2, v_1_0, v_1_1, u_1]⟩
      · exact ⟨V 0, Or.inr (Or.inl rfl), by
          ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0, lift_1,
            lift_2, v_0_0, v_0_1, v_2_0, v_2_1, u_0, u_2]⟩
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · left; ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, lift_0, lift_1,
          lift_2, x_0, x_1]
      · right; right; ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0,
          lift_1, lift_2, v_0_0, v_0_1, v_2_0, v_2_1, u_0, u_2]
      · right; left; ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0,
          lift_1, lift_2, v_1_0, v_1_1, u_1]
  · ext p
    simp only [Fin.reduceFinMk, finRotate_four_0, finRotate_four_2, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨lift x h, Or.inl rfl, by
          ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, lift_0, lift_1, lift_2,
            x_0, x_1]⟩
      · exact ⟨V 0, Or.inr (Or.inl rfl), by
          ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0, lift_1,
            lift_2, v_0_0, v_0_1, v_2_0, v_2_1, u_0, u_2]⟩
      · exact ⟨V 1, Or.inr (Or.inr rfl), by
          ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0, lift_1,
            lift_2, v_1_0, v_1_1, v_3_0, v_3_1, u_1, u_3]⟩
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · left; ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, lift_0, lift_1,
          lift_2, x_0, x_1]
      · right; left; ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0,
          lift_1, lift_2, v_0_0, v_0_1, v_2_0, v_2_1, u_0, u_2]
      · right; right; ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0,
          lift_1, lift_2, v_1_0, v_1_1, v_3_0, v_3_1, u_1, u_3]
  · ext p
    simp only [Fin.reduceFinMk, finRotate_four_0, finRotate_four_3, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨lift x h, Or.inl rfl, by
          ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, lift_0, lift_1, lift_2,
            x_0, x_1]⟩
      · exact ⟨V 1, Or.inr (Or.inr rfl), by
          ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0, lift_1,
            lift_2, v_1_0, v_1_1, v_3_0, v_3_1, u_1, u_3]⟩
      · exact ⟨V 0, Or.inr (Or.inl rfl), by
          ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0, lift_1,
            lift_2, v_0_0, v_0_1, u_0]⟩
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · left; ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, lift_0, lift_1,
          lift_2, x_0, x_1]
      · right; right; ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0,
          lift_1, lift_2, v_0_0, v_0_1, u_0]
      · right; left; ext k; fin_cases k <;> simp [σ, signMap_0, signMap_1, signMap_2, V, lift_0,
          lift_1, lift_2, v_1_0, v_1_1, v_3_0, v_3_1, u_1, u_3]

private lemma normDet_L (h : ℝ) : (L h).normDet = Real.sqrt (4 + h ^ 2 + 4 * (1 - h) ^ 2) := by
  have hsq := (L h).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
  have hdet : (Matrix.gram ℝ (fun i => L h (EuclideanSpace.basisFun (Fin 2) ℝ i))).det =
      4 + h ^ 2 + 4 * (1 - h) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply, PiLp.inner_apply, Fin.sum_univ_three, L_0, L_1, L_2,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, RCLike.inner_apply, conj_trivial]
    norm_num
    ring
  rw [hdet] at hsq
  have hnonneg : 0 ≤ (L h).normDet := (L h).normDet_nonneg
  rw [← Real.sqrt_sq hnonneg, hsq]

private lemma measure_L_image (h : ℝ) (s : Set R2) :
    μHE[2] (L h '' s) = ENNReal.ofReal (L h).normDet * volume s := by
  have hm := (L h).euclideanHausdorffMeasure_image_eq_normDet_mul_volume s
  rwa [finrank_euclideanSpace_fin] at hm

private lemma measure_T (i : Fin 4) (h : ℝ) :
    μHE[2] (T i h) = ENNReal.ofReal (Real.sqrt (4 + h ^ 2 + 4 * (1 - h) ^ 2)) * volume Δ2 := by
  rw [Ti_eq, (isometry_σ i).euclideanHausdorffMeasure_image, T0_eq,
    (isometry_add_left (lift x h)).euclideanHausdorffMeasure_image, measure_L_image, normDet_L]

private lemma signs_T (i : Fin 4) (h : ℝ) {p : R3} (hp : p ∈ T i h) :
    match i with
    | 0 => 0 ≤ p 0 ∧ 0 ≤ p 1
    | 1 => p 0 ≤ 0 ∧ 0 ≤ p 1
    | 2 => p 0 ≤ 0 ∧ p 1 ≤ 0
    | 3 => 0 ≤ p 0 ∧ p 1 ≤ 0 := by
  rw [Ti_eq, T0_eq] at hp
  rcases hp with ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
  fin_cases i <;>
    simp only [σ, signMap_0, signMap_1, PiLp.add_apply, lift_0, lift_1, x_0, x_1, L_0, L_1] <;>
    constructor <;> linarith [hw.1, hw.2.1]

private lemma measure_inter_zero {i j : Fin 4} (hij : i ≠ j) (h : ℝ) :
    μHE[2] (T i h ∩ T j h) = 0 := by
  let Z : Set R2 := {w : R2 | w 0 = 0} ∪ {w : R2 | w 1 = 0}
  have hsub : T i h ∩ T j h ⊆ (σ i) '' ((fun p => lift x h + p) '' (L h '' Z)) := by
    intro p ⟨hpi, hpj⟩
    have hsi := signs_T i h hpi
    have hsj := signs_T j h hpj
    have hzero : p 0 = 0 ∨ p 1 = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all <;> first | (left; linarith) | (right; linarith)
    rw [Ti_eq, T0_eq] at hpi
    rcases hpi with ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    refine ⟨lift x h + L h w, ⟨L h w, ⟨w, ?_, rfl⟩, rfl⟩, rfl⟩
    rcases hzero with h0 | h1
    · left
      change w 0 = 0
      fin_cases i <;>
        simp only [σ, signMap_0, PiLp.add_apply, lift_0, x_0, L_0] at h0 <;>
        linarith
    · right
      change w 1 = 0
      fin_cases i <;>
        simp only [σ, signMap_1, PiLp.add_apply, lift_1, x_1, L_1] at h1 <;>
        linarith
  have hvolZ : volume Z = 0 := by
    let p0 : R2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).toLinearMap
    let p1 : R2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).toLinearMap
    have hS0 : LinearMap.ker p0 ≠ ⊤ := by
      intro htop
      have hmem : WithLp.toLp 2 ![1, 0] ∈ LinearMap.ker p0 := by rw [htop]; trivial
      simp [p0] at hmem
    have hS1 : LinearMap.ker p1 ≠ ⊤ := by
      intro htop
      have hmem : WithLp.toLp 2 ![0, 1] ∈ LinearMap.ker p1 := by rw [htop]; trivial
      simp [p1] at hmem
    have h0_eq : ({w : R2 | w 0 = 0} : Set R2) = (LinearMap.ker p0 : Set R2) := by
      ext w; simp [p0]
    have h1_eq : ({w : R2 | w 1 = 0} : Set R2) = (LinearMap.ker p1 : Set R2) := by
      ext w; simp [p1]
    have h0 : volume ({w : R2 | w 0 = 0}) = 0 := by
      rw [h0_eq]
      exact Measure.addHaar_submodule (volume : Measure R2) (LinearMap.ker p0) hS0
    have h1 : volume ({w : R2 | w 1 = 0}) = 0 := by
      rw [h1_eq]
      exact Measure.addHaar_submodule (volume : Measure R2) (LinearMap.ker p1) hS1
    exact measure_union_null h0 h1
  have hle : μHE[2] (T i h ∩ T j h) ≤ 0 := by
    calc μHE[2] (T i h ∩ T j h)
        ≤ μHE[2] ((σ i) '' ((fun p => lift x h + p) '' (L h '' Z))) := measure_mono hsub
      _ = μHE[2] ((fun p => lift x h + p) '' (L h '' Z)) :=
          (isometry_σ i).euclideanHausdorffMeasure_image _
      _ = μHE[2] (L h '' Z) :=
          (isometry_add_left (lift x h)).euclideanHausdorffMeasure_image _
      _ = ENNReal.ofReal (L h).normDet * volume Z := measure_L_image h Z
      _ = 0 := by rw [hvolZ, mul_zero]
  exact nonpos_iff_eq_zero.mp hle

private lemma measurableSet_T (i : Fin 4) (h : ℝ) : MeasurableSet (T i h) := by
  have hfin : ({lift x h, V i, V (finRotate 4 i)} : Set R3).Finite := by simp
  exact (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.measurableSet

private lemma fanArea_eq (h : ℝ) :
    fanArea 4 v u x h =
      4 * (ENNReal.ofReal (Real.sqrt (4 + h ^ 2 + 4 * (1 - h) ^ 2)) * volume Δ2) := by
  have hgraph : fanGraph 4 v u x h = (T 0 h ∪ T 1 h) ∪ (T 2 h ∪ T 3 h) := by
    ext p
    simp only [fanGraph, Set.mem_iUnion, Set.mem_union, T, V]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    · rintro ((h0 | h1) | (h2 | h3))
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
  rw [fanArea, hgraph]
  have h01 : μHE[2] (T 0 h ∪ T 1 h) = μHE[2] (T 0 h) + μHE[2] (T 1 h) := by
    have hadd := measure_union_add_inter (μ := (μHE[2] : Measure R3)) (T 0 h) (measurableSet_T 1 h)
    rw [measure_inter_zero (by decide) h, add_zero] at hadd
    exact hadd
  have h23 : μHE[2] (T 2 h ∪ T 3 h) = μHE[2] (T 2 h) + μHE[2] (T 3 h) := by
    have hadd := measure_union_add_inter (μ := (μHE[2] : Measure R3)) (T 2 h) (measurableSet_T 3 h)
    rw [measure_inter_zero (by decide) h, add_zero] at hadd
    exact hadd
  have h0123 : μHE[2] ((T 0 h ∪ T 1 h) ∩ (T 2 h ∪ T 3 h)) = 0 := by
    have heq : (T 0 h ∪ T 1 h) ∩ (T 2 h ∪ T 3 h) =
        ((T 0 h ∩ T 2 h) ∪ (T 0 h ∩ T 3 h)) ∪ ((T 1 h ∩ T 2 h) ∪ (T 1 h ∩ T 3 h)) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_union]
      tauto
    rw [heq]
    exact measure_union_null
      (measure_union_null (measure_inter_zero (by decide) h) (measure_inter_zero (by decide) h))
      (measure_union_null (measure_inter_zero (by decide) h) (measure_inter_zero (by decide) h))
  have hall := measure_union_add_inter (μ := (μHE[2] : Measure R3)) (T 0 h ∪ T 1 h)
    ((measurableSet_T 2 h).union (measurableSet_T 3 h))
  rw [h0123, add_zero, h01, h23, measure_T 0 h, measure_T 1 h, measure_T 2 h, measure_T 3 h] at hall
  rw [hall]
  ring

private lemma fanArea_min_four_fifths (h' : ℝ) :
    fanArea 4 v u x (4 / 5) ≤ fanArea 4 v u x h' := by
  rw [fanArea_eq (4 / 5), fanArea_eq h']
  have hq : 4 + (4 / 5 : ℝ) ^ 2 + 4 * (1 - 4 / 5) ^ 2 ≤ 4 + h' ^ 2 + 4 * (1 - h') ^ 2 := by
    nlinarith [sq_nonneg (h' - 4 / 5)]
  gcongr

end Mo215848Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215848.main) := by
  intro hmain
  have hmed := hmain 4 Mo215848Disproof.v Mo215848Disproof.u Mo215848Disproof.x
    (by decide)
    Mo215848Disproof.isConvexPolygon_v
    Mo215848Disproof.x_mem_interior
    Mo215848Disproof.not_coplanar_V
    ⟨2 / 3, Mo215848Disproof.isGeometricMedian_two_thirds⟩
    (4 / 5)
    Mo215848Disproof.fanArea_min_four_fifths
  exact Mo215848Disproof.not_isGeometricMedian_four_fifths hmed

import OMAStatements.S_mo_141140

namespace OMA.X_mo_141140

open OMA.S_mo_141140 Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators Topology

abbrev Cell (n : ℕ) := Fin n → Fin 4

def hadamard (a x : Fin 4) : ℂ :=
  if a.val = 0 ∨ x.val = 0 ∨ a.val = x.val then 1 else -1

def phase (a : Fin 4) : ℂ := if a.val = 0 then -1 else 1

theorem star_hadamard (a x : Fin 4) : star (hadamard a x) = hadamard a x := by
  unfold hadamard
  split <;> simp

theorem norm_hadamard (a x : Fin 4) : ‖hadamard a x‖ = 1 := by
  unfold hadamard
  split <;> simp

theorem hadamard_orthogonal (a b : Fin 4) :
    (∑ x : Fin 4, hadamard a x * hadamard b x) = if a = b then 4 else 0 := by
  have he : a = b ↔ a.val = b.val := ⟨congrArg Fin.val, Fin.ext⟩
  simp only [he]
  fin_cases a <;> fin_cases b <;> norm_num [hadamard, Fin.sum_univ_succ, Fin.val_succ]

noncomputable def row {n : ℕ} (a x : Cell n) : ℂ := ∏ i, hadamard (a i) (x i)

noncomputable def sign {n : ℕ} (a : Cell n) : ℂ := ∏ i, phase (a i)

theorem star_row {n : ℕ} (a x : Cell n) : star (row a x) = row a x := by
  change starRingEnd ℂ (∏ i, hadamard (a i) (x i)) = _
  rw [map_prod]
  simp [row, starRingEnd_apply, star_hadamard]

theorem norm_row {n : ℕ} (a x : Cell n) : ‖row a x‖ = 1 := by
  simp [row, norm_prod, norm_hadamard]

theorem norm_sign {n : ℕ} (a : Cell n) : ‖sign a‖ = 1 := by
  simp only [sign, norm_prod]
  exact Finset.prod_eq_one fun i _ => by unfold phase; split <;> simp

theorem sign_squared {n : ℕ} (a : Cell n) : sign a * sign a = 1 := by
  rw [sign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by unfold phase; split <;> simp

theorem row_orthogonal {n : ℕ} (a b : Cell n) :
    (∑ x : Cell n, row a x * row b x) = if a = b then (4 : ℂ) ^ n else 0 := by
  classical
  simp only [row, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => hadamard (a i) x * hadamard (b i) x)]
  simp only [hadamard_orthogonal]
  by_cases h : a = b
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    simpa only [h, if_false] using
      (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi) :
        (∏ j : Fin n, if a j = b j then (4 : ℂ) else 0) = 0)

noncomputable def block (n : ℕ) : Cell n → Cell n → ℂ :=
  ∑ a : Cell n, (((4 : ℂ) ^ n)⁻¹ * sign a) • (fun x y => row a x * row a y)

theorem block_apply {n : ℕ} (x y : Cell n) :
    block n x y = ((4 : ℂ) ^ n)⁻¹ * ∑ a : Cell n, sign a * row a x * row a y := by
  simp only [block, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem base_bound (x y : Fin 4) :
    ‖(4 : ℂ)⁻¹ * ∑ a : Fin 4, phase a * hadamard a x * hadamard a y‖ = 1 / 2 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [phase, hadamard, Fin.sum_univ_succ, Fin.val_succ, norm_mul, norm_inv]

theorem norm_block {n : ℕ} (x y : Cell n) : ‖block n x y‖ = (1 / 2 : ℝ) ^ n := by
  rewrite [block_apply]
  have hsum :
      (∑ a : Cell n, sign a * row a x * row a y) =
        ∏ i : Fin n, ∑ a : Fin 4, phase a * hadamard a (x i) * hadamard a (y i) := by
    simp only [sign, row, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun i a => phase a * hadamard a (x i) * hadamard a (y i))).symm
  rw [hsum, ← inv_pow]
  have hp : ((4 : ℂ)⁻¹) ^ n = ∏ _ : Fin n, (4 : ℂ)⁻¹ := by simp
  rw [hp, ← Finset.prod_mul_distrib, norm_prod]
  simp only [base_bound, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

noncomputable def coefficient {n : ℕ} (f : Cell n → ℂ) (a : Cell n) : ℂ :=
  ((4 : ℂ) ^ n)⁻¹ * ∑ x : Cell n, row a x * f x

theorem coefficient_row {n : ℕ} (a b : Cell n) :
    coefficient (row b) a = if a = b then 1 else 0 := by
  classical
  unfold coefficient
  rw [row_orthogonal a b]
  split <;> simp [show (4 : ℂ) ≠ 0 by norm_num]

noncomputable def root (n : ℕ) : ℝ := Real.sqrt ((4 : ℝ) ^ n)

theorem root_positive (n : ℕ) : 0 < root n := Real.sqrt_pos.2 (by positivity)

theorem root_sq (n : ℕ) : root n ^ 2 = (4 : ℝ) ^ n := Real.sq_sqrt (by positivity)

theorem root_sq_complex (n : ℕ) : (root n : ℂ) * (root n : ℂ) = (4 : ℂ) ^ n := by
  exact_mod_cast (show root n * root n = (4 : ℝ) ^ n by rw [← pow_two, root_sq])

noncomputable def rowVector {n : ℕ} (a : Cell n) : EuclideanSpace ℂ (Cell n) :=
  toLp 2 fun x => (root n : ℂ)⁻¹ * row a x

theorem inner_rowVector {n : ℕ} (a : Cell n) (f : Cell n → ℂ) :
    inner ℂ (rowVector a) (toLp 2 f : EuclideanSpace ℂ (Cell n)) =
      (root n : ℂ)⁻¹ * ∑ x : Cell n, row a x * f x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hstar : star (root n : ℂ) = (root n : ℂ) := by simp
  simp only [rowVector, ofLp_toLp, dotProduct, Pi.star_apply, star_mul, star_inv₀,
    hstar, star_row, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem rowVector_orthonormal (n : ℕ) : Orthonormal ℂ (rowVector (n := n)) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  have hr : (root n : ℂ) ≠ 0 := by exact_mod_cast (root_positive n).ne'
  change inner ℂ (rowVector a) (toLp 2 (fun x => (root n : ℂ)⁻¹ * row b x) :
    EuclideanSpace ℂ (Cell n)) = _
  rw [inner_rowVector]
  have hsum :
      (∑ x : Cell n, row a x * ((root n : ℂ)⁻¹ * row b x)) =
        (root n : ℂ)⁻¹ * ∑ x : Cell n, row a x * row b x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, ← mul_assoc, ← mul_inv, root_sq_complex, row_orthogonal a b]
  split <;> simp

theorem coefficient_sq_bound {n : ℕ} (f : Cell n → ℂ) :
    (∑ a : Cell n, ‖coefficient f a‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  let N : ℝ := (4 : ℝ) ^ n
  have hN : 0 < N := by dsimp [N]; positivity
  have hr : (root n : ℂ) ≠ 0 := by exact_mod_cast (root_positive n).ne'
  have hc (a : Cell n) : inner ℂ (rowVector a)
      (toLp 2 f : EuclideanSpace ℂ (Cell n)) = (root n : ℂ) * coefficient f a := by
    rw [inner_rowVector, coefficient, ← root_sq_complex]
    field_simp
  have h := (rowVector_orthonormal n).sum_inner_products_le (s := Finset.univ)
    (toLp 2 f : EuclideanSpace ℂ (Cell n))
  simp_rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (root_positive n), mul_pow, root_sq, ← Finset.mul_sum,
    EuclideanSpace.norm_sq_eq] at h
  have hf (i : Cell n) : ‖f i‖ ≤ ‖f‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg f)).1 le_rfl i
  have htotal : (∑ x : Cell n, ‖f x‖ ^ 2) ≤ N * ‖f‖ ^ 2 := by
    calc
      _ ≤ ∑ _ : Cell n, ‖f‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hf i) 2
      _ = _ := by simp [N, Fintype.card_fin, Nat.cast_pow]
  exact (mul_le_mul_iff_right₀ hN).mp (h.trans htotal)

noncomputable def witness (n : ℕ) : (Cell n → Cell n → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => ∑ a : Cell n, sign a * (((4 : ℂ) ^ n)⁻¹ ^ 2 *
          ∑ x : Cell n, ∑ y : Cell n, row a x * row a y * f x y)
      map_add' := by
        intro f g
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring }

theorem witness_rank {n : ℕ} (f g : Cell n → ℂ) :
    witness n (fun x y => f x * g y) =
      ∑ a : Cell n, sign a * coefficient f a * coefficient g a := by
  change (∑ a : Cell n, sign a * (((4 : ℂ) ^ n)⁻¹ ^ 2 *
          ∑ x : Cell n, ∑ y : Cell n, row a x * row a y * (f x * g y))) = _
  apply Finset.sum_congr rfl
  intro a _
  have hprod :
      (∑ x : Cell n, ∑ y : Cell n, row a x * row a y * (f x * g y)) =
        (∑ x : Cell n, row a x * f x) * (∑ y : Cell n, row a y * g y) := by
    rw [Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hprod]
  unfold coefficient
  ring

theorem witness_rank_bound {n : ℕ} (f g : Cell n → ℂ) :
    ‖witness n (fun x y => f x * g y)‖ ≤ ‖f‖ * ‖g‖ := by
  rw [witness_rank]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_sign, one_mul]
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    _ ≤ (∑ a : Cell n, ‖coefficient f a‖ ^ 2) * (∑ a : Cell n, ‖coefficient g a‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ‖f‖ ^ 2 * ‖g‖ ^ 2 := mul_le_mul
      (coefficient_sq_bound f) (coefficient_sq_bound g)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

theorem witness_block (n : ℕ) : witness n (block n) = 1 := by
  classical
  have hw (a : Cell n) : witness n (fun x y => row a x * row a y) = sign a := by
    rw [witness_rank]
    simp_rw [coefficient_row]
    rw [Fintype.sum_eq_single a]
    · simp
    · intro b hb
      simp [hb]
  unfold block
  rw [map_sum]
  simp only [map_smul, hw, smul_eq_mul, mul_assoc, sign_squared, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (pow_ne_zero n (by norm_num : (4 : ℂ) ≠ 0))

def Points := Σ n : ℕ, Cell n

instance : TopologicalSpace Points := ⊥
instance : DiscreteTopology Points := ⟨rfl⟩

abbrev K := OnePoint Points

def point (n : ℕ) (a : Cell n) : K := OnePoint.some (⟨n, a⟩ : Points)

noncomputable def kernel : K → K → ℂ
  | OnePoint.some ⟨n, a⟩, OnePoint.some ⟨m, b⟩ =>
      if h : m = n then block n a (h ▸ b) else 0
  | _, _ => 0

theorem kernel_point {n m : ℕ} (a : Cell n) (b : Cell m) (h : m ≠ n) :
    kernel (point n a) (point m b) = 0 := dif_neg h

theorem kernel_same {n : ℕ} (a b : Cell n) :
    kernel (point n a) (point n b) = block n a b := by
  simp [point, kernel]

theorem kernel_infty_left (q : K) : kernel OnePoint.infty q = 0 := by
  cases q using OnePoint.rec <;> rfl

theorem kernel_infty_right (p : K) : kernel p OnePoint.infty = 0 := by
  cases p using OnePoint.rec <;> rfl

theorem kernel_symm (p q : K) : kernel p q = kernel q p := by
  cases p using OnePoint.rec
  · simp [kernel_infty_left, kernel_infty_right]
  cases q using OnePoint.rec
  · simp [kernel_infty_left, kernel_infty_right]
  rename_i x y
  rcases x with ⟨n, a⟩
  rcases y with ⟨m, b⟩
  change kernel (point n a) (point m b) = kernel (point m b) (point n a)
  by_cases h : m = n
  · subst m
    simp only [kernel_same, block_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  · rw [kernel_point a b h, kernel_point b a (Ne.symm h)]

def earlyPoints (N : ℕ) : Set K :=
  Set.range fun p : (Σ n : Fin N, Cell n.val) => point p.1 p.2

theorem earlyPoints_finite (N : ℕ) : (earlyPoints N).Finite := Set.finite_range _

theorem late_kernel_bound {N : ℕ} {p : K} (hp : p ∉ earlyPoints N) (q : K) :
    ‖kernel p q‖ ≤ (1 / 2 : ℝ) ^ N := by
  cases p using OnePoint.rec
  · rw [kernel_infty_left, norm_zero]
    positivity
  rename_i x
  rcases x with ⟨n, a⟩
  have hn : N ≤ n := by
    by_contra! h
    exact hp ⟨⟨⟨n, h⟩, a⟩, rfl⟩
  cases q using OnePoint.rec
  · rw [kernel_infty_right, norm_zero]
    positivity
  rename_i y
  rcases y with ⟨m, b⟩
  change ‖kernel (point n a) (point m b)‖ ≤ (1 / 2 : ℝ) ^ N
  by_cases h : m = n
  · subst m
    rw [kernel_same, norm_block]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  · rw [kernel_point a b h, norm_zero]
    positivity

theorem point_open (x : Points) : IsOpen ({OnePoint.some x} : Set K) := by
  simpa only [Set.image_singleton] using
    OnePoint.isOpenMap_coe ({x} : Set Points) (isOpen_discrete _)

theorem early_compl_nhds (N : ℕ) : (earlyPoints N)ᶜ ∈ 𝓝 (OnePoint.infty : K) := by
  refine (earlyPoints_finite N).isClosed.isOpen_compl.mem_nhds ?_
  rintro ⟨⟨n, x⟩, h⟩
  exact OnePoint.coe_ne_infty (⟨n, x⟩ : Points) h

theorem kernel_continuous : Continuous (fun p : K × K => kernel p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, y⟩
  have hdecay : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  cases x using OnePoint.rec
  · apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hdecay.eventually_lt_const hε)
    have hfst : Tendsto Prod.fst (𝓝 ((OnePoint.infty : K), y)) (𝓝 (OnePoint.infty : K)) :=
      continuous_fst.continuousAt
    filter_upwards [hfst.eventually (early_compl_nhds N)] with p hp
    rw [kernel_infty_left, dist_zero_right]
    exact (late_kernel_bound hp p.2).trans_lt (hN N le_rfl)
  rename_i a
  cases y using OnePoint.rec
  · apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hdecay.eventually_lt_const hε)
    have hsnd : Tendsto Prod.snd (𝓝 (OnePoint.some a, (OnePoint.infty : K)))
        (𝓝 (OnePoint.infty : K)) := continuous_snd.continuousAt
    filter_upwards [hsnd.eventually (early_compl_nhds N)] with p hp
    rw [kernel_infty_right, dist_zero_right, kernel_symm p.1 p.2]
    exact (late_kernel_bound hp p.1).trans_lt (hN N le_rfl)
  rename_i b
  have ha : ({OnePoint.some a} : Set K) ∈ 𝓝 (OnePoint.some a) :=
    (point_open a).mem_nhds (by simp)
  have hb : ({OnePoint.some b} : Set K) ∈ 𝓝 (OnePoint.some b) :=
    (point_open b).mem_nhds (by simp)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hfst : Tendsto Prod.fst (𝓝 (OnePoint.some a, OnePoint.some b))
      (𝓝 (OnePoint.some a : K)) := continuous_fst.continuousAt
  have hsnd : Tendsto Prod.snd (𝓝 (OnePoint.some a, OnePoint.some b))
      (𝓝 (OnePoint.some b : K)) := continuous_snd.continuousAt
  filter_upwards [hfst.eventually ha, hsnd.eventually hb] with p hp hq
  have hp' : p.1 = OnePoint.some a := hp
  have hq' : p.2 = OnePoint.some b := hq
  simp [hp', hq', hε]

noncomputable def shifted (f : C(K, ℂ)) (n : ℕ) : Cell n → ℂ :=
  fun a => f (point n a) - f OnePoint.infty

theorem shifted_norm_le (f : C(K, ℂ)) (n : ℕ) : ‖shifted f n‖ ≤ 2 * ‖f‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro a
  exact (norm_sub_le _ _).trans (by
    simpa only [two_mul] using add_le_add (f.norm_coe_le_norm (point n a))
      (f.norm_coe_le_norm OnePoint.infty))

theorem shifted_tends_zero (f : C(K, ℂ)) :
    Tendsto (fun n => ‖shifted f n‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨S, _, hcompact, hmap⟩ :=
    OnePoint.continuousAt_infty.1 f.continuous.continuousAt _ (Metric.ball_mem_nhds _ hε)
  have hfinite : S.Finite := isCompact_iff_finite.1 hcompact
  obtain ⟨N, hN⟩ := (hfinite.image (fun x : Points => x.1)).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg (shifted f n))]
  apply (pi_norm_lt_iff hε).2
  intro a
  have ha : (⟨n, a⟩ : Points) ∉ S := fun h => hn.not_ge (hN ⟨⟨n, a⟩, h, rfl⟩)
  have hdist : dist (f (point n a)) (f OnePoint.infty) < ε := hmap ha
  simpa only [dist_eq_norm, shifted] using hdist

def assignment (x y : K) : Fin 2 → K := ![x, y]

noncomputable def counterexample (p : Fin 2 → K) : ℂ := kernel (p 0) (p 1)

theorem continuous_counterexample : Continuous counterexample := by
  have h : Continuous (fun p : Fin 2 → K => (p 0, p 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  exact kernel_continuous.comp h

theorem no_continuous_expansion : ¬ continuousExpansion (fun _ : Fin 2 => K) counterexample := by
  rintro ⟨a, hcost, hf⟩
  have hsum (x y : K) : HasSum (fun k => a k 0 x * a k 1 y) (kernel x y) := by
    simpa only [Fin.prod_univ_two, counterexample, assignment, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hf (assignment x y)
  let W (n k : ℕ) : ℂ := witness n (fun x y => shifted (a k 0) n x * shifted (a k 1) n y)
  have hWs (n : ℕ) : HasSum (W n) 1 := by
    have hB : HasSum (fun k x y => shifted (a k 0) n x * shifted (a k 1) n y) (block n) := by
      apply Pi.hasSum.2
      intro x
      apply Pi.hasSum.2
      intro y
      have hfour := (((hsum (point n x) (point n y)).sub (hsum OnePoint.infty (point n y))).sub
        (hsum (point n x) OnePoint.infty)).add (hsum OnePoint.infty OnePoint.infty)
      simp only [kernel_same, kernel_infty_left, kernel_infty_right, sub_zero, add_zero] at hfour
      refine hfour.congr_fun fun k => ?_
      unfold shifted
      ring
    simpa only [W, Function.comp_def, witness_block] using (witness n).hasSum hB
  have hWd (k : ℕ) : Tendsto (fun n => W n k) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => witness_rank_bound _ _) <| by
      simpa only [zero_mul] using
        (shifted_tends_zero (a k 0)).mul (shifted_tends_zero (a k 1))
  have hb (n k : ℕ) : ‖W n k‖ ≤ 4 * (‖a k 0‖ * ‖a k 1‖) := by
    calc
      _ ≤ ‖shifted (a k 0) n‖ * ‖shifted (a k 1) n‖ := witness_rank_bound _ _
      _ ≤ (2 * ‖a k 0‖) * (2 * ‖a k 1‖) := mul_le_mul
        (shifted_norm_le _ _) (shifted_norm_le _ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hC : Summable (fun k => 4 * (‖a k 0‖ * ‖a k 1‖)) := by
    have h : Summable (fun k => ‖a k 0‖ * ‖a k 1‖) := by simpa only [Fin.prod_univ_two] using hcost
    exact h.mul_left 4
  have hzero := tendsto_tsum_of_dominated_convergence hC hWd (Eventually.of_forall hb)
  have hone : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 0) := by
    simpa only [(fun n => (hWs n).tsum_eq), tsum_zero] using hzero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hone)

open scoped ENNReal

noncomputable def fair : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

instance : IsProbabilityMeasure fair := by
  unfold fair
  infer_instance

def coin (b : Bool) : ℂ := if b then 1 else -1

theorem coin_norm (b : Bool) : ‖coin b‖ = 1 := by cases b <;> simp [coin]

theorem coin_squared (b : Bool) : coin b * coin b = 1 := by cases b <;> simp [coin]

theorem coin_mean : (∫ b, coin b ∂fair) = 0 := by
  norm_num [fair, integral_bernoulliMeasure, coin, Complex.real_smul]

noncomputable def uniform (n : ℕ) : Measure (Cell n) := uniformOn Set.univ

instance (n : ℕ) : IsProbabilityMeasure (uniform n) := by
  unfold uniform
  infer_instance

theorem uniform_average (n : ℕ) (f : Cell n → ℂ) :
    (∫ a, f a ∂uniform n) = ((4 : ℂ) ^ n)⁻¹ * ∑ a, f a := by
  have hu : uniform n = (Fintype.card (Cell n) : ℝ≥0∞)⁻¹ • Measure.count := by
    ext s hs
    rw [uniform, uniformOn_univ, Measure.smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  rw [hu, integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  simp only [Fintype.card_fin]

noncomputable def sampleLaw (n : ℕ) : Measure (Cell n × Bool) := (uniform n).prod fair

instance (n : ℕ) : IsProbabilityMeasure (sampleLaw n) := by
  unfold sampleLaw
  infer_instance

abbrev Ω := (n : ℕ) → Cell n × Bool

noncomputable def law : Measure Ω := Measure.infinitePi sampleLaw

instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

noncomputable def leftValue {n : ℕ} (x : Cell n) (a : Cell n × Bool) : ℂ :=
  sign a.1 * row a.1 x * coin a.2

noncomputable def rightValue {n : ℕ} (y : Cell n) (a : Cell n × Bool) : ℂ :=
  row a.1 y * coin a.2

theorem leftValue_mean {n : ℕ} (x : Cell n) : (∫ a, leftValue x a ∂sampleLaw n) = 0 := by
  unfold leftValue sampleLaw
  rw [integral_prod_mul (fun a : Cell n => sign a * row a x) coin, coin_mean, mul_zero]

noncomputable def leftFactor : K → Ω → ℂ :=
  fun p ω => p.elim 0 (fun x => leftValue x.2 (ω x.1))

noncomputable def rightFactor : K → Ω → ℂ :=
  fun p ω => p.elim 0 (fun x => rightValue x.2 (ω x.1))

theorem leftFactor_measurable (p : K) : Measurable (leftFactor p) := by
  cases p using OnePoint.rec
  · exact measurable_const
  · rename_i a
    exact (Measurable.of_discrete (f := leftValue a.2)).comp (measurable_pi_apply a.1)

theorem rightFactor_measurable (p : K) : Measurable (rightFactor p) := by
  cases p using OnePoint.rec
  · exact measurable_const
  · rename_i a
    exact (Measurable.of_discrete (f := rightValue a.2)).comp (measurable_pi_apply a.1)

theorem leftFactor_bound (p : K) (ω : Ω) : ‖leftFactor p ω‖ ≤ 1 := by
  cases p using OnePoint.rec
  · change ‖(0 : ℂ)‖ ≤ 1
    simp
  · rename_i a
    change ‖leftValue a.2 (ω a.1)‖ ≤ 1
    simp [leftValue, norm_mul, norm_sign, norm_row, coin_norm]

theorem rightFactor_bound (p : K) (ω : Ω) : ‖rightFactor p ω‖ ≤ 1 := by
  cases p using OnePoint.rec
  · change ‖(0 : ℂ)‖ ≤ 1
    simp
  · rename_i a
    change ‖rightValue a.2 (ω a.1)‖ ≤ 1
    simp [rightValue, norm_mul, norm_row, coin_norm]

theorem kernel_average (p q : K) :
    (∫ ω, leftFactor p ω * rightFactor q ω ∂law) = kernel p q := by
  cases p using OnePoint.rec
  · rw [kernel_infty_left]
    simp [leftFactor]
  cases q using OnePoint.rec
  · rw [kernel_infty_right]
    simp [rightFactor]
  rename_i u v
  rcases u with ⟨n, x⟩
  rcases v with ⟨m, y⟩
  change (∫ ω : Ω, leftValue x (ω n) * rightValue y (ω m) ∂law) =
    kernel (point n x) (point m y)
  by_cases hm : m = n
  · subst m
    rw [kernel_same, block_apply]
    let f : Cell n → ℂ := fun a => sign a * row a x * row a y
    have hs (ω : Ω) : leftValue x (ω n) * rightValue y (ω n) = f (ω n).1 := by
      dsimp [leftValue, rightValue, f]
      calc
        _ = sign (ω n).1 * row (ω n).1 x * row (ω n).1 y * (coin (ω n).2 * coin (ω n).2) := by ring
        _ = _ := by rw [coin_squared, mul_one]
    simp only [hs]
    have hmap : law.map (fun ω : Ω => (ω n).1) = uniform n := by
      change law.map (Prod.fst ∘ Function.eval n) = _
      rw [← Measure.map_map measurable_fst (measurable_pi_apply n)]
      unfold law
      rw [Measure.infinitePi_map_eval]
      rw [sampleLaw, Measure.map_fst_prod, measure_univ, one_smul]
    have hf : Measurable f := Measurable.of_discrete
    rw [← integral_map (μ := law) (φ := fun ω : Ω => (ω n).1)
      (f := f) (measurable_fst.comp (measurable_pi_apply n)).aemeasurable
      hf.aestronglyMeasurable, hmap, uniform_average]
  · rw [kernel_point x y hm]
    let f : (Cell n × Bool) × (Cell m × Bool) → ℂ :=
      fun a => leftValue x a.1 * rightValue y a.2
    have hf : Measurable f := Measurable.of_discrete
    change (∫ ω : Ω, f (ω n, ω m) ∂law) = _
    rw [← integral_map (μ := law) (φ := fun ω : Ω => (ω n, ω m))
      (f := f) (by fun_prop) hf.aestronglyMeasurable]
    unfold law
    rw [Measure.infinitePi_map_eval_prod (Ne.symm hm)]
    unfold f
    rw [integral_prod_mul (leftValue x) (rightValue y), leftValue_mean, zero_mul]

theorem bounded_counterexample : boundedProductIntegral (fun _ : Fin 2 => K) counterexample := by
  let a : Fin 2 → K → Ω → ℂ := fun i => if i = 0 then leftFactor else rightFactor
  refine ⟨Ω, inferInstance, law, a, fun _ => 1, inferInstance, ?_, ?_, ?_⟩
  · intro i p
    fin_cases i <;> simp [a, leftFactor_measurable, rightFactor_measurable]
  · intro i p ω
    fin_cases i <;> simp [a, leftFactor_bound, rightFactor_bound]
  · intro p
    simpa [Fin.prod_univ_two, counterexample, a] using (kernel_average (p 0) (p 1)).symm

end OMA.X_mo_141140

open OMA.X_mo_141140

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141140.main) := by
  intro h
  exact no_continuous_expansion
    ((h 2 (by norm_num) (fun _ => K) counterexample).mpr ⟨continuous_counterexample, bounded_counterexample⟩)

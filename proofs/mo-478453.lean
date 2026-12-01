import OMAStatements.S_mo_478453
import Mathlib

open MeasureTheory Filter Topology
open OMA.S_mo_478453

private lemma piecewiseLinearMax_convexOn (n : ℕ) (a b c : Fin (n + 1) → ℝ) :
    ConvexOn ℝ Set.univ (piecewiseLinearMax n a b c) := by
  refine ⟨convex_univ, fun x _ y _ t s ht hs hts => ?_⟩
  refine Finset.sup'_le _ _ fun i _ => ?_
  have hx : a i * x.1 + b i * x.2 + c i ≤ piecewiseLinearMax n a b c x :=
    Finset.le_sup' (fun j => a j * x.1 + b j * x.2 + c j) (Finset.mem_univ i)
  have hy : a i * y.1 + b i * y.2 + c i ≤ piecewiseLinearMax n a b c y :=
    Finset.le_sup' (fun j => a j * y.1 + b j * y.2 + c j) (Finset.mem_univ i)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hlin : a i * (t * x.1 + s * y.1) + b i * (t * x.2 + s * y.2) + c i =
      t * (a i * x.1 + b i * x.2 + c i) + s * (a i * y.1 + b i * y.2 + c i) := by
    linear_combination -c i * hts
  nlinarith

private lemma abs_affine_le (a b c : ℝ) (x : ℝ × ℝ) :
    |a * x.1 + b * x.2 + c| ≤ (|a| + |b| + |c|) * (1 + ‖x‖) := by
  have hx1 : |x.1| ≤ ‖x‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact le_max_left _ _
  have hx2 : |x.2| ≤ ‖x‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact le_max_right _ _
  have h1 : |a * x.1 + b * x.2 + c| ≤ |a| * |x.1| + |b| * |x.2| + |c| := by
    calc |a * x.1 + b * x.2 + c|
        ≤ |a * x.1 + b * x.2| + |c| := abs_add_le _ _
      _ ≤ |a * x.1| + |b * x.2| + |c| := by linarith [abs_add_le (a * x.1) (b * x.2)]
      _ = |a| * |x.1| + |b| * |x.2| + |c| := by rw [abs_mul, abs_mul]
  have ha : 0 ≤ |a| := abs_nonneg a
  have hb : 0 ≤ |b| := abs_nonneg b
  have hc : 0 ≤ |c| := abs_nonneg c
  have hnorm : 0 ≤ ‖x‖ := norm_nonneg x
  nlinarith

private lemma piecewiseLinearMax_hasLinearGrowth (n : ℕ) (a b c : Fin (n + 1) → ℝ) :
    HasLinearGrowth (piecewiseLinearMax n a b c) := by
  refine ⟨∑ i : Fin (n + 1), (|a i| + |b i| + |c i|), fun x => ?_⟩
  rw [abs_le]
  have hnorm : 0 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  constructor
  · have h0 : a 0 * x.1 + b 0 * x.2 + c 0 ≤ piecewiseLinearMax n a b c x :=
      Finset.le_sup' (fun j => a j * x.1 + b j * x.2 + c j) (Finset.mem_univ 0)
    have h0_abs := (abs_le.mp (abs_affine_le (a 0) (b 0) (c 0) x)).1
    have hle_sum : |a 0| + |b 0| + |c 0| ≤ ∑ i : Fin (n + 1), (|a i| + |b i| + |c i|) :=
      Finset.single_le_sum (f := fun i => |a i| + |b i| + |c i|)
        (fun i _ => by positivity) (Finset.mem_univ 0)
    nlinarith
  · refine Finset.sup'_le _ _ fun i _ => ?_
    have hi_abs := (abs_le.mp (abs_affine_le (a i) (b i) (c i) x)).2
    have hle_sum : |a i| + |b i| + |c i| ≤ ∑ j : Fin (n + 1), (|a j| + |b j| + |c j|) :=
      Finset.single_le_sum (f := fun j => |a j| + |b j| + |c j|)
        (fun j _ => by positivity) (Finset.mem_univ i)
    nlinarith

private lemma exists_affine_minorant {f : ℝ × ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (x₀ : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b c : ℝ, (∀ x : ℝ × ℝ, a * x.1 + b * x.2 + c ≤ f x) ∧
      f x₀ - ε < a * x₀.1 + b * x₀.2 + c := by
  have hf_cont : Continuous f :=
    continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  let E : Set ((ℝ × ℝ) × ℝ) := {p | f p.1 ≤ p.2}
  have hE_conv : Convex ℝ E := by
    simpa [E] using hf.convex_epigraph
  have hE_closed : IsClosed E :=
    isClosed_le (hf_cont.comp continuous_fst) continuous_snd
  have hnot : (x₀, f x₀ - ε) ∉ E := by
    change ¬ (f x₀ ≤ f x₀ - ε)
    linarith
  obtain ⟨L, u, hLu, huL⟩ := geometric_hahn_banach_point_closed hE_conv hE_closed hnot
  let α : ℝ := L ((1, 0), 0)
  let β : ℝ := L ((0, 1), 0)
  let γ : ℝ := L ((0, 0), 1)
  have hL : ∀ p : (ℝ × ℝ) × ℝ, L p = α * p.1.1 + β * p.1.2 + γ * p.2 := by
    intro p
    have hp : p = p.1.1 • ((1, 0), 0) + p.1.2 • ((0, 1), 0) + p.2 • ((0, 0), 1) := by
      ext <;> simp
    conv_lhs => rw [hp]
    simp only [map_add, map_smul, smul_eq_mul, α, β, γ]
    ring
  have hx₀_mem : (x₀, f x₀) ∈ E := by simp [E]
  have h1 : α * x₀.1 + β * x₀.2 + γ * (f x₀ - ε) < u := by
    simpa [hL] using hLu
  have h2 : u < α * x₀.1 + β * x₀.2 + γ * f x₀ := by
    simpa [hL] using huL (x₀, f x₀) hx₀_mem
  have hγ : 0 < γ := by nlinarith
  refine ⟨-α / γ, -β / γ, u / γ, ?_, ?_⟩
  · intro x
    have hx_mem : (x, f x) ∈ E := by simp [E]
    have hx_lt : u < α * x.1 + β * x.2 + γ * f x := by
      simpa [hL] using huL (x, f x) hx_mem
    have hmul : (-α / γ * x.1 + -β / γ * x.2 + u / γ) * γ < f x * γ := by
      have : (-α / γ * x.1 + -β / γ * x.2 + u / γ) * γ = -α * x.1 - β * x.2 + u := by
        field_simp; ring
      linarith
    nlinarith
  · have hmul : (f x₀ - ε) * γ < (-α / γ * x₀.1 + -β / γ * x₀.2 + u / γ) * γ := by
      have : (-α / γ * x₀.1 + -β / γ * x₀.2 + u / γ) * γ = -α * x₀.1 - β * x₀.2 + u := by
        field_simp; ring
      linarith
    nlinarith

private lemma exists_seq_affine_minorants {f : ℝ × ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∃ (a b c : ℕ → ℝ), (∀ n x, a n * x.1 + b n * x.2 + c n ≤ f x) ∧
      ∀ x, Tendsto
        (fun N => piecewiseLinearMax N (fun i => a i.1) (fun i => b i.1) (fun i => c i.1) x)
        atTop (𝓝 (f x)) := by
  have hf_cont : Continuous f :=
    continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hex : ∀ q : (ℚ × ℚ) × ℕ, ∃ t : ℝ × ℝ × ℝ,
      (∀ x : ℝ × ℝ, t.1 * x.1 + t.2.1 * x.2 + t.2.2 ≤ f x) ∧
      f ((q.1.1 : ℝ), (q.1.2 : ℝ)) - 1 / ((q.2 : ℝ) + 1) <
        t.1 * (q.1.1 : ℝ) + t.2.1 * (q.1.2 : ℝ) + t.2.2 := by
    intro q
    obtain ⟨a, b, c, hle, hgt⟩ :=
      exists_affine_minorant hf ((q.1.1 : ℝ), (q.1.2 : ℝ)) (by positivity : (0 : ℝ) < 1 / ((q.2 : ℝ) + 1))
    exact ⟨(a, b, c), hle, hgt⟩
  choose g hg_le hg_gt using hex
  obtain ⟨e, he⟩ := exists_surjective_nat ((ℚ × ℚ) × ℕ)
  refine ⟨fun n => (g (e n)).1, fun n => (g (e n)).2.1, fun n => (g (e n)).2.2,
    fun n x => hg_le (e n) x, fun x => ?_⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨r₀, hr₀, hball1⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := x)) 1 one_pos
  obtain ⟨r₁, hr₁, hball2⟩ :=
    Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := x)) (δ / 3) (by positivity)
  set r : ℝ := r₀ / 3 with hr_def
  have hr : 0 < r := by positivity
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < δ / 3)
  let η : ℝ := min r (min r₁ (r * δ / 24))
  have hη : 0 < η := by positivity
  obtain ⟨q₁, hq₁l, hq₁u⟩ := exists_rat_btwn (show x.1 - η < x.1 + η by linarith)
  obtain ⟨q₂, hq₂l, hq₂u⟩ := exists_rat_btwn (show x.2 - η < x.2 + η by linarith)
  have hq₁_abs : |(q₁ : ℝ) - x.1| < η := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hq₂_abs : |(q₂ : ℝ) - x.2| < η := abs_lt.mpr ⟨by linarith, by linarith⟩
  let q : ℝ × ℝ := ((q₁ : ℝ), (q₂ : ℝ))
  have hq_dist : dist q x < η := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hq₁_abs, hq₂_abs⟩
  have hq_r : dist q x < r := lt_of_lt_of_le hq_dist (min_le_left _ _)
  have hq_r₁ : dist q x < r₁ := lt_of_lt_of_le hq_dist ((min_le_right _ _).trans (min_le_left _ _))
  have hq_δ : dist q x < r * δ / 24 :=
    lt_of_lt_of_le hq_dist ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨n₀, hn₀⟩ := he ((q₁, q₂), k)
  let a₀ : ℝ := (g (e n₀)).1
  let b₀ : ℝ := (g (e n₀)).2.1
  let c₀ : ℝ := (g (e n₀)).2.2
  have h_le₀ : ∀ y : ℝ × ℝ, a₀ * y.1 + b₀ * y.2 + c₀ ≤ f y := hg_le (e n₀)
  have h_gt₀ : f q - 1 / ((k : ℝ) + 1) < a₀ * q.1 + b₀ * q.2 + c₀ := by
    simpa [a₀, b₀, c₀, q, hn₀] using hg_gt ((q₁, q₂), k)
  have hfq1 : |f q - f x| < 1 := by
    have : dist q x < r₀ := by linarith
    simpa [Real.dist_eq] using hball1 this
  have hfqδ : |f q - f x| < δ / 3 := by
    simpa [Real.dist_eq] using hball2 hq_r₁
  have h_near : ∀ y : ℝ × ℝ, dist y q ≤ r → f y < f x + 1 := by
    intro y hy
    have hyx : dist y x < r₀ := by
      have := dist_triangle y q x
      linarith
    have := hball1 hyx
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  have h_inv_le : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h_a_bound : |a₀| ≤ 3 / r := by
    have hp : dist (q.1 + r, q.2) q ≤ r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos hr, hr.le]
    have hm : dist (q.1 - r, q.2) q ≤ r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos hr, hr.le]
    have h1 := h_le₀ (q.1 + r, q.2)
    have h2 := h_le₀ (q.1 - r, q.2)
    dsimp only at h1 h2
    have hfp := h_near (q.1 + r, q.2) hp
    have hfm := h_near (q.1 - r, q.2) hm
    have hfq_low : f x - 1 < f q := by linarith [(abs_lt.mp hfq1).1]
    rw [abs_le]
    constructor
    · rw [← neg_div, div_le_iff₀ hr]
      nlinarith
    · rw [le_div_iff₀ hr]
      nlinarith
  have h_b_bound : |b₀| ≤ 3 / r := by
    have hp : dist (q.1, q.2 + r) q ≤ r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos hr, hr.le]
    have hm : dist (q.1, q.2 - r) q ≤ r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos hr, hr.le]
    have h1 := h_le₀ (q.1, q.2 + r)
    have h2 := h_le₀ (q.1, q.2 - r)
    dsimp only at h1 h2
    have hfp := h_near (q.1, q.2 + r) hp
    have hfm := h_near (q.1, q.2 - r) hm
    have hfq_low : f x - 1 < f q := by linarith [(abs_lt.mp hfq1).1]
    rw [abs_le]
    constructor
    · rw [← neg_div, div_le_iff₀ hr]
      nlinarith
    · rw [le_div_iff₀ hr]
      nlinarith
  have h_diff : |a₀ * (x.1 - q.1) + b₀ * (x.2 - q.2)| < δ / 3 := by
    have hx1 : |x.1 - q.1| < r * δ / 24 := by
      have : |(q₁ : ℝ) - x.1| < r * δ / 24 :=
        lt_of_lt_of_le hq₁_abs ((min_le_right _ _).trans (min_le_right _ _))
      simpa [q, abs_sub_comm] using this
    have hx2 : |x.2 - q.2| < r * δ / 24 := by
      have : |(q₂ : ℝ) - x.2| < r * δ / 24 :=
        lt_of_lt_of_le hq₂_abs ((min_le_right _ _).trans (min_le_right _ _))
      simpa [q, abs_sub_comm] using this
    calc |a₀ * (x.1 - q.1) + b₀ * (x.2 - q.2)|
        ≤ |a₀ * (x.1 - q.1)| + |b₀ * (x.2 - q.2)| := abs_add_le _ _
      _ = |a₀| * |x.1 - q.1| + |b₀| * |x.2 - q.2| := by rw [abs_mul, abs_mul]
      _ ≤ (3 / r) * (r * δ / 24) + (3 / r) * (r * δ / 24) := by
          gcongr
      _ = δ / 4 := by field_simp; ring
      _ < δ / 3 := by linarith
  have h_val_n₀ : f x - δ < a₀ * x.1 + b₀ * x.2 + c₀ := by
    have hdiff_lo : -(δ / 3) < a₀ * (x.1 - q.1) + b₀ * (x.2 - q.2) := (abs_lt.mp h_diff).1
    have hfq_lo : -(δ / 3) < f q - f x := (abs_lt.mp hfqδ).1
    have hk' : 1 / ((k : ℝ) + 1) < δ / 3 := by simpa [Nat.cast_add, Nat.cast_one] using hk
    linarith
  refine ⟨n₀, fun N hN => ?_⟩
  have h_upper : piecewiseLinearMax N (fun i => (g (e i.1)).1) (fun i => (g (e i.1)).2.1)
      (fun i => (g (e i.1)).2.2) x ≤ f x :=
    Finset.sup'_le _ _ fun i _ => hg_le (e i.1) x
  have h_lower : a₀ * x.1 + b₀ * x.2 + c₀ ≤
      piecewiseLinearMax N (fun i => (g (e i.1)).1) (fun i => (g (e i.1)).2.1)
        (fun i => (g (e i.1)).2.2) x :=
    Finset.le_sup' (f := fun i : Fin (N + 1) =>
        (g (e i.1)).1 * x.1 + (g (e i.1)).2.1 * x.2 + (g (e i.1)).2.2)
      (Finset.mem_univ ⟨n₀, Nat.lt_succ_of_le hN⟩)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_478453.main := by
  intro μ ν _ _ hμ_int hν_int
  constructor
  · intro hcx n a b c
    exact hcx (piecewiseLinearMax n a b c)
      (piecewiseLinearMax_convexOn n a b c)
      (piecewiseLinearMax_hasLinearGrowth n a b c)
  · intro hpw f hf hlin
    obtain ⟨C, hC⟩ := hlin
    obtain ⟨a, b, c, hle, htend⟩ := exists_seq_affine_minorants hf
    let F : ℕ → ℝ × ℝ → ℝ := fun N x =>
      piecewiseLinearMax N (fun i => a i.1) (fun i => b i.1) (fun i => c i.1) x
    let M : ℝ := max (|a 0| + |b 0| + |c 0|) (max C 0)
    let bound : ℝ × ℝ → ℝ := fun x => M * (1 + ‖x‖)
    have hF_meas : ∀ N, ∀ (ρ : Measure (ℝ × ℝ)), AEStronglyMeasurable (F N) ρ := by
      intro N ρ
      have hcont : Continuous (F N) :=
        Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => by fun_prop
      exact hcont.aestronglyMeasurable
    have hbound_le : ∀ N x, ‖F N x‖ ≤ bound x := by
      intro N x
      rw [Real.norm_eq_abs, abs_le]
      have hnorm : 0 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      have h_lo : a 0 * x.1 + b 0 * x.2 + c 0 ≤ F N x :=
        Finset.le_sup' (f := fun i : Fin (N + 1) => a i.1 * x.1 + b i.1 * x.2 + c i.1)
          (Finset.mem_univ 0)
      have h_hi : F N x ≤ f x := Finset.sup'_le _ _ fun i _ => hle i.1 x
      have h0_abs := (abs_le.mp (abs_affine_le (a 0) (b 0) (c 0) x)).1
      have hf_abs := (abs_le.mp (hC x)).2
      have hM1 : |a 0| + |b 0| + |c 0| ≤ M := le_max_left _ _
      have hM2 : C ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      constructor
      · nlinarith
      · nlinarith
    have hbound_μ : Integrable bound μ :=
      ((integrable_const (1 : ℝ)).add hμ_int).const_mul M
    have hbound_ν : Integrable bound ν :=
      ((integrable_const (1 : ℝ)).add hν_int).const_mul M
    have hTμ : Tendsto (fun N => ∫ x, F N x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
      tendsto_integral_of_dominated_convergence bound
        (fun N => hF_meas N μ) hbound_μ
        (fun N => ae_of_all μ (hbound_le N))
        (ae_of_all μ htend)
    have hTν : Tendsto (fun N => ∫ x, F N x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) :=
      tendsto_integral_of_dominated_convergence bound
        (fun N => hF_meas N ν) hbound_ν
        (fun N => ae_of_all ν (hbound_le N))
        (ae_of_all ν htend)
    exact le_of_tendsto_of_tendsto' hTμ hTν fun N =>
      hpw N (fun i => a i.1) (fun i => b i.1) (fun i => c i.1)

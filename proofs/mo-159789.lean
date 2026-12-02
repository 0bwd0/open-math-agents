import OMAStatements.S_mo_159789

open OMA.S_mo_159789 MeasureTheory Set
open scoped Interval

namespace NoisyLocalizationProof

private noncomputable def profile (x : ℝ) : ℝ := Real.sqrt (1 + x^2)

private theorem profile_sq (x : ℝ) : profile x ^ 2 = 1 + x^2 := by
  exact Real.sq_sqrt (by positivity)

private theorem profile_pos (x : ℝ) : 0 < profile x :=
  Real.sqrt_pos.2 (by positivity)

private theorem abs_le_profile (x : ℝ) : |x| ≤ profile x := by
  apply (sq_le_sq₀ (abs_nonneg _) (profile_pos x).le).mp
  rw [sq_abs, profile_sq]
  linarith

private theorem profile_lipschitz (x y : ℝ) :
    |profile x - profile y| ≤ |x - y| := by
  have hsum : 0 < profile x + profile y := add_pos (profile_pos x) (profile_pos y)
  have hfactor : (profile x - profile y) * (profile x + profile y) = (x - y) * (x + y) := by
    calc
      _ = profile x ^ 2 - profile y ^ 2 := by ring
      _ = _ := by rw [profile_sq, profile_sq]; ring
  have habs := congrArg abs hfactor
  rw [abs_mul, abs_mul, abs_of_pos hsum] at habs
  apply le_of_mul_le_mul_right _ hsum
  rw [habs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_add_le x y).trans (add_le_add (abs_le_profile x) (abs_le_profile y))

private theorem profile_strict (x y a b : ℝ) (hxy : x ≠ y)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    profile (a*x + b*y) < a * profile x + b * profile y := by
  have hcross : 1 + x*y < profile x * profile y := by
    have hpos : 0 < profile x * profile y := mul_pos (profile_pos _) (profile_pos _)
    by_cases h : 0 ≤ 1 + x*y
    · apply (sq_lt_sq₀ h hpos.le).mp
      rw [mul_pow, profile_sq, profile_sq]
      have hd : 0 < (x-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
      nlinarith only [hd]
    · exact (lt_of_not_ge h).trans hpos
  apply (sq_lt_sq₀ (profile_pos _).le
    (add_pos (mul_pos ha (profile_pos _)) (mul_pos hb (profile_pos _))).le).mp
  have hsum : (a+b)^2 = 1 := by rw [hab]; norm_num
  have hlt := mul_lt_mul_of_pos_left hcross (show 0 < 2*a*b by positivity)
  calc
    _ = a^2 * (1+x^2) + b^2 * (1+y^2) + (2*a*b)*(1+x*y) := by
      rw [profile_sq]
      linear_combination -hsum
    _ < a^2 * (1+x^2) + b^2 * (1+y^2) + (2*a*b)*(profile x*profile y) :=
      add_lt_add_right hlt _
    _ = _ := by
      rw [← profile_sq x, ← profile_sq y]
      ring

private theorem profile_combo_le (x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    profile (a*x+b*y) ≤ a*profile x+b*profile y := by
  by_cases hxy : x = y
  · subst y
    rw [← add_mul, hab, one_mul, ← add_mul, hab, one_mul]
  · exact (profile_strict x y a b hxy ha hb hab).le

private theorem square_gap (x y a b : ℝ) (hab : a+b=1) :
    a*x^2+b*y^2-(a*x+b*y)^2 = a*b*(x-y)^2 := by
  linear_combination -(a*x^2+b*y^2)*hab

private noncomputable def landscape (ε r : ℝ) (x : Point) : ℝ :=
  ε * (profile (x.1-r) + x.2^2)

private theorem landscape_cont (ε r : ℝ) : Continuous (landscape ε r) :=
  continuous_const.mul
    (((continuous_fst.sub continuous_const).pow 2 |> continuous_const.add).sqrt.add
      (continuous_snd.pow 2))

private theorem landscape_strict (ε r : ℝ) (he : 0 < ε) :
    StrictConvexOn ℝ univ (landscape ε r) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hfirst : a*x.1+b*y.1-r = a*(x.1-r)+b*(y.1-r) := by
    linear_combination r * hab
  have hweak := profile_combo_le (x.1-r) (y.1-r) a b ha hb hab
  have hgap := square_gap x.2 y.2 a b hab
  have hsec : (a*x.2+b*y.2)^2 ≤ a*x.2^2+b*y.2^2 := by
    have hnonneg : 0 ≤ a*b*(x.2-y.2)^2 := by positivity
    linarith
  have hlt : profile (a*(x.1-r)+b*(y.1-r)) + (a*x.2+b*y.2)^2 <
      a*(profile (x.1-r)+x.2^2)+b*(profile (y.1-r)+y.2^2) := by
    by_cases hx : x.1 = y.1
    · have hy : x.2 ≠ y.2 := fun heq => hxy (Prod.ext hx heq)
      have hd : 0 < a*b*(x.2-y.2)^2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
      nlinarith only [hweak, hgap, hd]
    · have h := profile_strict (x.1-r) (y.1-r) a b
        (by intro h; apply hx; linarith) ha hb hab
      nlinarith only [h, hsec]
  change ε *(profile (a*x.1+b*y.1-r)+(a*x.2+b*y.2)^2) <
    a*(ε*(profile (x.1-r)+x.2^2))+b*(ε*(profile (y.1-r)+y.2^2))
  rw [hfirst]
  calc
    _ < ε * (a*(profile (x.1-r)+x.2^2)+b*(profile (y.1-r)+y.2^2)) :=
      mul_lt_mul_of_pos_left hlt he
    _ = _ := by ring

private theorem landscape_min (ε r : ℝ) (he : 0 < ε) (x : Point) (hx : x ≠ (r, 0)) :
    landscape ε r (r, 0) < landscape ε r x := by
  apply mul_lt_mul_of_pos_left _ he
  change profile (r-r) + (0:ℝ)^2 < profile (x.1-r)+x.2^2
  have h0 : profile 0 = 1 := by norm_num [profile]
  rw [sub_self, h0, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero]
  have hl : 1 ≤ profile (x.1-r) := by
    apply (sq_le_sq₀ (by norm_num) (profile_pos _).le).mp
    rw [profile_sq]
    nlinarith [sq_nonneg (x.1-r)]
  by_cases hf : x.1 = r
  · have hz : x.2 ≠ 0 := fun h => hx (Prod.ext hf h)
    linarith only [hl, sq_pos_of_ne_zero hz]
  · have hs : 1 < profile (x.1-r) := by
      apply (sq_lt_sq₀ (by norm_num) (profile_pos _).le).mp
      rw [profile_sq]
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hf)]
    linarith only [hs, sq_nonneg x.2]

private theorem landscapes_close (ε R : ℝ) (he : 0 < ε) (hR : 0 < R) (x : Point) :
    |landscape ε R x - landscape ε (-R) x| ≤ 2*ε*R := by
  unfold landscape
  rw [show ε*(profile (x.1-R)+x.2^2)-ε*(profile (x.1-(-R))+x.2^2) =
      ε*(profile (x.1-R)-profile (x.1-(-R))) by ring, abs_mul, abs_of_pos he]
  calc
    _ ≤ ε * |(x.1-R)-(x.1-(-R))| :=
      mul_le_mul_of_nonneg_left (profile_lipschitz _ _) he.le
    _ = _ := by
      rw [show (x.1-R)-(x.1-(-R)) = -(2*R) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
      ring

private instance noiseProbability : IsProbabilityMeasure noise where
  measure_univ := by
    rw [noise, Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num

private theorem bounded_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {g : Ω → ℝ} {B : ℝ}
    (hg : Measurable g) (h : ∀ s, 0 ≤ g s ∧ g s ≤ B) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable B
    (ae_of_all _ (fun s => by simpa [Real.norm_eq_abs, abs_of_nonneg (h s).1] using (h s).2))

private theorem integral_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} {B : ℝ}
    (hg : Measurable g) (h : ∀ s, 0 ≤ g s ∧ g s ≤ B) :
    0 ≤ (∫ s, g s ∂μ) ∧ (∫ s, g s ∂μ) ≤ B := by
  refine ⟨integral_nonneg (fun s => (h s).1), ?_⟩
  calc
    _ ≤ ∫ _ : Ω, B ∂μ := integral_mono (bounded_integrable μ hg h)
      (integrable_const _) (fun s => (h s).2)
    _ = B := by simp

private theorem difference_integrals {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} {C : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ s, |f s - g s| ≤ C) :
    |(∫ s, f s ∂μ) - (∫ s, g s ∂μ)| ≤ C := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const
    (μ := μ) (f := fun s => f s - g s) (C := C)
    (ae_of_all μ (fun s => by simpa only [Real.norm_eq_abs] using h s))

private theorem integral_pair_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} {C : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ s, C ≤ f s + g s) :
    C ≤ (∫ s, f s ∂μ) + (∫ s, g s ∂μ) := by
  rw [← integral_add hf hg]
  simpa using integral_mono (integrable_const C) (hf.add hg) h

private theorem uniform_shift {g : ℝ → ℝ} {B : ℝ}
    (hg : Measurable g) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ B) (a b : ℝ) :
    |(∫ x, g (a + x) ∂noise) - (∫ x, g (b + x) ∂noise)| ≤ B * |a - b| := by
  have hshift (c : ℝ) : (∫ x, g (c + x) ∂noise) = ∫ x in c..c+1, g x := by
    rw [noise, ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    simpa only [zero_add, add_zero] using
      intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 1) g c
  rw [hshift, hshift]
  have hint (u v : ℝ) : IntervalIntegrable g volume u v :=
    ⟨bounded_integrable _ hg hb, bounded_integrable _ hg hb⟩
  have hshort (u v : ℝ) (huv : u ≤ v) :
      0 ≤ (∫ x in u..v, g x) ∧ (∫ x in u..v, g x) ≤ B * (v-u) := by
    refine ⟨intervalIntegral.integral_nonneg_of_forall huv (fun x => (hb x).1), ?_⟩
    calc
      _ ≤ ∫ _x in u..v, B := intervalIntegral.integral_mono_on huv (hint u v)
        (intervalIntegrable_const) (fun x _ => (hb x).2)
      _ = _ := by rw [intervalIntegral.integral_const]; simp [mul_comm]
  have ordered (u v : ℝ) (huv : u ≤ v) :
      |(∫ x in u..u+1, g x) - (∫ x in v..v+1, g x)| ≤ B * (v-u) := by
    rw [intervalIntegral.integral_interval_sub_interval_comm
      (hint u (u+1)) (hint v (v+1)) (hint u v)]
    have h₁ := hshort u v huv
    have h₂ := hshort (u+1) (v+1) (add_le_add_left huv 1)
    rw [show v+1-(u+1) = v-u by ring] at h₂
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  by_cases hab : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact ordered a b hab
  · rw [abs_sub_comm (∫ x in a..a+1, g x), abs_of_pos (sub_pos.mpr (lt_of_not_ge hab))]
    exact ordered b a (le_of_not_ge hab)

private theorem measurable_slice {Ω : Type*} [MeasurableSpace Ω] (p : Policy Ω)
    (t : ℕ) (s : Ω) (v : ℝ) :
    Measurable (fun x : ℝ => p.update t (s, v+x)) :=
  (p.measurable_update t).comp (measurable_const.prodMk (measurable_const.add measurable_id))

private theorem average_properties {Ω : Type*} [MeasurableSpace Ω]
    (p : Policy Ω) {f : Point → ℝ} (hf : Measurable f) {g : Ω → ℝ} {B : ℝ}
    (hg : Measurable g) (hb : ∀ s, 0 ≤ g s ∧ g s ≤ B) (k : ℕ) :
    Measurable (average p f g k) ∧
      ∀ s, 0 ≤ average p f g k s ∧ average p f g k s ≤ B := by
  induction k with
  | zero => exact ⟨hg, hb⟩
  | succ k ih =>
    have hjoint : Measurable (fun a : Ω × ℝ =>
        average p f g k (p.update k (a.1, f (p.query k a.1) + a.2))) :=
      ih.1.comp ((p.measurable_update k).comp (measurable_fst.prodMk
        ((hf.comp ((p.measurable_query k).comp measurable_fst)).add measurable_snd)))
    constructor
    · exact (hjoint.stronglyMeasurable.integral_prod_right' (ν := noise)).measurable
    · intro s
      exact integral_bounded noise (ih.1.comp (measurable_slice p k s _))
        (fun _ => ih.2 _)

private theorem averages_close {Ω : Type*} [MeasurableSpace Ω] (p : Policy Ω)
    {f g : Point → ℝ} (hf : Measurable f) (hg : Measurable g)
    {loss : Ω → ℝ} {B D : ℝ} (hL : Measurable loss) (hB : ∀ s, 0 ≤ loss s ∧ loss s ≤ B)
    (h_B : 0 ≤ B) (hclose : ∀ x, |f x - g x| ≤ D)
    (k : ℕ) (s : Ω) :
    |average p f loss k s - average p g loss k s| ≤ (k : ℝ) * (B * D) := by
  induction k generalizing s with
  | zero => simp [average]
  | succ k ih =>
    let a := f (p.query k s)
    let b := g (p.query k s)
    let fₖ := average p f loss k
    let gₖ := average p g loss k
    have h₁ := average_properties p hf hL hB k
    have h₂ := average_properties p hg hL hB k
    let u := fun x : ℝ => p.update k (s, x)
    have hu : Measurable u := (p.measurable_update k).comp
      (measurable_const.prodMk measurable_id)
    have hf_a : Integrable (fun x : ℝ => fₖ (u (a+x))) noise :=
      bounded_integrable noise (h₁.1.comp (measurable_slice p k s a)) (fun _ => h₁.2 _)
    have hg_a : Integrable (fun x : ℝ => gₖ (u (a+x))) noise :=
      bounded_integrable noise (h₂.1.comp (measurable_slice p k s a)) (fun _ => h₂.2 _)
    let A := ∫ x, fₖ (u (a+x)) ∂noise
    let M := ∫ x, gₖ (u (a+x)) ∂noise
    let G := ∫ x, gₖ (u (b+x)) ∂noise
    have hAM : |A-M| ≤ (k : ℝ) * (B * D) :=
      difference_integrals noise hf_a hg_a (fun _ => ih _)
    have hMG : |M-G| ≤ B * D :=
      (uniform_shift (h₂.1.comp hu) (fun _ => h₂.2 _) a b).trans
        (mul_le_mul_of_nonneg_left (hclose _) h_B)
    change |A-G| ≤ (↑(k+1) : ℝ) * (B*D)
    calc
      _ = |(A-M)+(M-G)| := by congr 1; ring
      _ ≤ |A-M|+|M-G| := abs_add_le _ _
      _ ≤ (k : ℝ) * (B*D) + B*D := add_le_add hAM hMG
      _ = _ := by push_cast; ring

private theorem average_pair_lower {Ω : Type*} [MeasurableSpace Ω] (p : Policy Ω)
    {f : Point → ℝ} (hf : Measurable f) {g h : Ω → ℝ} {B C : ℝ}
    (hg : Measurable g) (hh : Measurable h)
    (hG : ∀ s, 0 ≤ g s ∧ g s ≤ B) (hH : ∀ s, 0 ≤ h s ∧ h s ≤ B)
    (hpair : ∀ s, C ≤ g s + h s) (k : ℕ) (s : Ω) :
    C ≤ average p f g k s + average p f h k s := by
  induction k generalizing s with
  | zero => exact hpair s
  | succ k ih =>
    have hgk := average_properties p hf hg hG k
    have hhk := average_properties p hf hh hH k
    have hmeas := measurable_slice p k s (f (p.query k s))
    exact integral_pair_lower noise
      (bounded_integrable noise (hgk.1.comp hmeas) (fun _ => hgk.2 _))
      (bounded_integrable noise (hhk.1.comp hmeas) (fun _ => hhk.2 _))
      (fun _ => ih _)

private theorem clipped_cont (R : ℝ) (x : Point) :
    Continuous (fun y => clippedLoss R y x) :=
  (((continuous_fst.sub continuous_const).pow 2 |>.add
      ((continuous_snd.sub continuous_const).pow 2)).sqrt).min continuous_const

private theorem clipped_bounds {R : ℝ} (hR : 0 < R) (x y : Point) :
    0 ≤ clippedLoss R x y ∧ clippedLoss R x y ≤ 2*R :=
  ⟨le_min (Real.sqrt_nonneg _) (by positivity), min_le_right _ _⟩

private theorem abs_le_separation (x y : Point) :
    |x.1-y.1| ≤ separation x y := by
  unfold separation
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg (x.2-y.2)]

private theorem clipped_pair {R : ℝ} (hR : 0 < R) (x : Point) :
    2*R ≤ clippedLoss R x (R, 0) + clippedLoss R x (-R, 0) := by
  by_cases hp : separation x (R, 0) ≤ 2*R
  · by_cases hn : separation x (-R, 0) ≤ 2*R
    · unfold clippedLoss
      rw [min_eq_left hp, min_eq_left hn]
      have h₁ := abs_le_separation x (R, 0)
      have h₂ := abs_le_separation x (-R, 0)
      have h₃ := neg_le_abs (x.1-R)
      have h₄ := le_abs_self (x.1-(-R))
      change |x.1-R| ≤ _ at h₁
      change |x.1-(-R)| ≤ _ at h₂
      linarith only [h₁,h₂,h₃,h₄]
    · have hm : clippedLoss R x (-R, 0) = 2*R := min_eq_right (le_of_not_ge hn)
      rw [hm]
      linarith only [(clipped_bounds hR x (R, 0)).1]
  · have hm : clippedLoss R x (R, 0) = 2*R := min_eq_right (le_of_not_ge hp)
    rw [hm]
    linarith only [(clipped_bounds hR x (-R, 0)).1]

private theorem origin_separation (r : ℝ) : separation (0, 0) (r, 0) = |r| := by
  simp [separation, Real.sqrt_sq_eq_abs]

theorem lower_bound {Ω : Type*} [MeasurableSpace Ω] (seed : Measure Ω)
    [IsProbabilityMeasure seed] (p : Policy Ω) (k : ℕ) (R δ : ℝ)
    (hR : 0 < R) (hδ : 0 < δ) :
    ∃ (f : Point → ℝ) (x : Point),
      Continuous f ∧ StrictConvexOn ℝ univ f ∧
      (∀ y, y ≠ x → f x < f y) ∧ separation (0, 0) x = R ∧
      R - δ ≤ risk seed p k R f x := by
  let ε : ℝ := δ / (((k : ℝ)+1)*(2*R)^2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let fp := landscape ε R
  let fn := landscape ε (-R)
  have hfp := (landscape_cont ε R).measurable
  have hfn := (landscape_cont ε (-R)).measurable
  let lp := fun s => clippedLoss R (p.output s) (R, 0)
  let ln := fun s => clippedLoss R (p.output s) (-R, 0)
  have mlp : Measurable lp := (clipped_cont R _).measurable.comp p.measurable_output
  have mln : Measurable ln := (clipped_cont R _).measurable.comp p.measurable_output
  have hp s : 0 ≤ lp s ∧ lp s ≤ 2*R := clipped_bounds hR _ _
  have hn s : 0 ≤ ln s ∧ ln s ≤ 2*R := clipped_bounds hR _ _
  have hpp := average_properties p hfp mlp hp k
  have hpn := average_properties p hfp mln hn k
  have hnn := average_properties p hfn mln hn k
  have hpair : 2*R ≤ risk seed p k R fp (R, 0) + risk seed p k R fp (-R, 0) :=
    integral_pair_lower seed
      (bounded_integrable seed hpp.1 hpp.2) (bounded_integrable seed hpn.1 hpn.2)
      (average_pair_lower p hfp mlp mln hp hn (fun s => clipped_pair hR (p.output s)) k)
  have hcloser : |risk seed p k R fp (-R, 0) - risk seed p k R fn (-R, 0)| ≤
      (k : ℝ) * ((2*R)*(2*ε*R)) :=
    difference_integrals seed
      (bounded_integrable seed hpn.1 hpn.2) (bounded_integrable seed hnn.1 hnn.2)
      (averages_close p hfp hfn mln hn (by positivity) (landscapes_close ε R hε hR) k)
  have hscale : ((k : ℝ)+1) * ((2*R)*(2*ε*R)) = δ := by
    dsimp [ε]
    have hk : 0 < (k : ℝ)+1 := by positivity
    field_simp
  have herr : (k : ℝ) * ((2*R)*(2*ε*R)) ≤ δ := calc
    _ ≤ ((k : ℝ)+1) * ((2*R)*(2*ε*R)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := hscale
  by_cases hpos : R-δ ≤ risk seed p k R fp (R, 0)
  · exact ⟨fp, (R, 0), landscape_cont ε R, landscape_strict ε R hε,
      landscape_min ε R hε, by rw [origin_separation, abs_of_pos hR], hpos⟩
  · have hshift : risk seed p k R fp (-R, 0) - risk seed p k R fn (-R, 0) ≤ δ :=
      (abs_le.mp hcloser).2.trans herr
    let a := risk seed p k R fp (R, 0)
    let b := risk seed p k R fp (-R, 0)
    let c := risk seed p k R fn (-R, 0)
    have ha : a ≤ R-δ := (lt_of_not_ge hpos).le
    have hb' : b ≤ δ+c := sub_le_iff_le_add.mp (show b-c ≤ δ from hshift)
    have hb : b ≤ c+δ := by simpa only [add_comm δ c] using hb'
    have hab : 2*R ≤ a+(c+δ) := hpair.trans (add_le_add_right hb a)
    have hc : 2*R ≤ R+c := by
      calc
        _ ≤ (R-δ)+(c+δ) := hab.trans (add_le_add_left ha (c+δ))
        _ = _ := by ring
    have hneg : R-δ ≤ c := (sub_le_self R hδ.le).trans (by linarith only [hc])
    exact ⟨fn, (-R, 0), landscape_cont ε (-R), landscape_strict ε (-R) hε,
      landscape_min ε (-R) hε, by rw [origin_separation, abs_neg, abs_of_pos hR], hneg⟩

theorem center_bound {Ω : Type*} [MeasurableSpace Ω] (seed : Measure Ω)
    [IsProbabilityMeasure seed] (k : ℕ) (R : ℝ) (f : Point → ℝ) (x : Point)
    (hx : separation (0, 0) x ≤ R) :
    risk seed centerPolicy k R f x ≤ R := by
  have h (k : ℕ) (s : Ω) :
      average centerPolicy f (fun _ : Ω => clippedLoss R (0, 0) x) k s =
        clippedLoss R (0, 0) x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (∫ _ : ℝ, average centerPolicy f (fun _ : Ω => clippedLoss R (0, 0) x) k s ∂noise)
        = clippedLoss R (0, 0) x
      rw [ih]
      simp
  change (∫ s, average centerPolicy f (fun _ : Ω => clippedLoss R (0, 0) x) k s ∂seed) ≤ R
  have hclipped : clippedLoss R (0, 0) x ≤ R :=
    (min_le_left (separation (0, 0) x) (2*R)).trans hx
  simpa [h] using hclipped

end NoisyLocalizationProof

theorem OMA.solution : type_of% @OMA.S_mo_159789.main :=
  ⟨by intro Ω _; exact NoisyLocalizationProof.lower_bound,
    by intro Ω _; exact NoisyLocalizationProof.center_bound⟩

import OMAStatements.S_mo_334845

/-!
Complete private formal proof of the quadrant Poisson-orchard statement MO 334845.
Question: Joseph O'Rourke. Statement formalization: @journeyseeker29-dotcom.
The angular heuristic is due to Anders Kaseorg, with the limiting constant
proposed by fedja. The exact model is the imported cellwise Poisson process
in the first quadrant; a full-plane formula is not substituted for it.

The proof combines Mecke insertion, exponential domination, exact void
probabilities, finite angular grids, the asymptotic area of their tubes,
and two applications of dominated convergence. The finite-grid upper bound
does not assume that the unobstructed rays form an interval.
Primary source: https://mathoverflow.net/questions/334845/visibility-in-a-growing-orchard
No bibliographical priority for the mathematical result is asserted here.
-/


/-!
Visibilité dans un verger de Poisson, question Q1 de Joseph O'Rourke.
Énoncé formalisé par @journeyseeker29-dotcom. La densité limite vient de
l'heuristique d'Anders Kaseorg, qui reprend la constante proposée par fedja.
Lauge Gregers Hedegaard a traité le plan complet dans son mémoire de 2019.
Le modèle ici est celui du premier quadrant. Le paramètre t vaut d*r*s,
où s est la distance au centre de l'arbre inséré. L'angle est moyenné dans
le quadrant. Les deux étapes séparent l'identité de Mecke et sa majoration
intégrable de la limite ponctuelle issue des ombres angulaires.
Source: https://mathoverflow.net/questions/334845/visibility-in-a-growing-orchard
-/
namespace OMA.R_mo_334845_R1

open OMA.S_mo_334845 MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

def H1 : Prop := ∀ d : ℝ≥0, 0 < d →
  let F : ℝ → ℝ → ℝ := fun r t =>
    (2 / Real.pi) * t * ∫ θ in Ioo 0 (Real.pi / 2),
      (orchardLaw d).real {ω | let s := t / ((d : ℝ) * r)
        let x : Plane := !₂[s * Real.cos θ, s * Real.sin θ]
        ∃ p : Plane, dist p x = r ∧
          (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q x) ∧
          ∀ i, IsTree ω i → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω i)}
  ∀ᶠ r : ℝ in 𝓝[>] 0,
    (ENNReal.ofReal (r ^ 2) * (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
        ENNReal.ofReal ((Real.pi / (2 * (d : ℝ))) * ∫ t in Ioi 0, F r t)) ∧
    AEStronglyMeasurable (F r) (volume.restrict (Ioi 0)) ∧
    ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F r t‖ ≤ 3 * (t * Real.exp (-(1/18 : ℝ)*t))

def H2 : Prop := ∀ d : ℝ≥0, 0 < d →
  let F : ℝ → ℝ → ℝ := fun r t =>
    (2 / Real.pi) * t * ∫ θ in Ioo 0 (Real.pi / 2),
      (orchardLaw d).real {ω | let s := t / ((d : ℝ) * r)
        let x : Plane := !₂[s * Real.cos θ, s * Real.sin θ]
        ∃ p : Plane, dist p x = r ∧
          (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q x) ∧
          ∀ i, IsTree ω i → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω i)}
  ∀ t : ℝ, 0 < t → Tendsto (fun r => F r t) (𝓝[>] 0)
    (𝓝 (t * (1+t) * Real.exp (-2*t)))

theorem integrable_moment (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t^n * Real.exp (-b*t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) hb
  simpa only [Real.rpow_natCast, Real.rpow_one] using h

theorem expected_radial_integral :
    (∫ t : ℝ in Ioi 0, t * (1 + t) * Real.exp (-2*t)) = 1/2 := by
  have h₁ := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 2) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have g₂ : Real.Gamma 2 = 1 := by
    convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num
  have g₃ : Real.Gamma 3 = 2 := by
    convert Real.Gamma_nat_eq_factorial 2 using 1 <;> norm_num
  norm_num [Real.rpow_one, Real.rpow_two, g₂, g₃] at h₁ h₂
  have he : (fun t : ℝ => t*(1+t)*Real.exp (-2*t)) =
      fun t => t^1*Real.exp (-2*t) + t^2*Real.exp (-2*t) := by
    funext t
    ring
  rw [he, integral_add (integrable_moment 1 (by norm_num : (0:ℝ)<2))
                        (integrable_moment 2 (by norm_num : (0:ℝ)<2))]
  simp only [pow_one, neg_mul]
  linarith


theorem main : H1 → H2 → type_of% @OMA.S_mo_334845.main := by
  intro hmecke hshadow d hd
  let F : ℝ → ℝ → ℝ := fun r t =>
    (2 / Real.pi) * t * ∫ θ in Ioo 0 (Real.pi / 2),
      (orchardLaw d).real {ω | let s := t / ((d : ℝ) * r)
        let x : Plane := !₂[s * Real.cos θ, s * Real.sin θ]
        ∃ p : Plane, dist p x = r ∧
          (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q x) ∧
          ∀ i, IsTree ω i → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω i)}

  have h₁ : ∀ᶠ r : ℝ in 𝓝[>] 0,
    (ENNReal.ofReal (r ^ 2) * (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
        ENNReal.ofReal ((Real.pi / (2 * (d : ℝ))) * ∫ t in Ioi 0, F r t)) ∧
    AEStronglyMeasurable (F r) (volume.restrict (Ioi 0)) ∧
    ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F r t‖ ≤ 3 * (t * Real.exp (-(1/18 : ℝ)*t)) := hmecke d hd
  have h₂ : ∀ t : ℝ, 0 < t → Tendsto (fun r => F r t) (𝓝[>] 0)
    (𝓝 (t * (1+t) * Real.exp (-2*t))) := hshadow d hd
  have hb : IntegrableOn (fun t : ℝ => 3 * (t * Real.exp (-(1/18:ℝ)*t))) (Ioi 0) := by
    simpa only [IntegrableOn, pow_one, Pi.mul_apply, Pi.ofNat_apply] using
      ((integrable_moment 1 (by norm_num : 0 < (1/18:ℝ))).const_mul (3:ℝ))
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun t : ℝ => 3 * (t * Real.exp (-(1/18:ℝ)*t)))
    (h₁.mono fun _ hr => hr.2.1) (h₁.mono fun _ hr => hr.2.2) hb
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun t ht => h₂ t ht)
  rw [expected_radial_integral] at h
  have hscale : (Real.pi / (2 * (d:ℝ))) * (1 / 2) = Real.pi / (4*d) := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    field_simp
    ring
  have hs := (ENNReal.continuous_ofReal.tendsto _).comp
       (tendsto_const_nhds.mul h : Tendsto (fun r => (Real.pi / (2 * (d:ℝ))) *
         ∫ t in Ioi 0, F r t) _ _)
  rw [hscale] at hs
  exact hs.congr' (h₁.mono fun _ hr => hr.1.symm)

end OMA.R_mo_334845_R1




/-!
Poisson orchard in the first quadrant: exact Mecke identity and exponential domination.
The source question is by Joseph O'Rourke; the root statement was formalized by
@journeyseeker29-dotcom. The angular normalization follows the parent reduction
and the heuristic of Anders Kaseorg, with the limiting constant proposed by fedja.
Lauge Gregers Hedegaard's 2019 thesis concerns the full-plane model; no full-plane
formula is substituted for the quadrant law here.

The proof uses the Poisson size-bias identity, insertion/deletion of a labelled
tree, the exact cell partition and polar change of variables, and a blocking
rectangle of area r*s/18. This first component proves H1; the later
finite-grid argument proves H2 and the complete root statement.
Primary source: https://mathoverflow.net/questions/334845/visibility-in-a-growing-orchard
-/



/-!
Private geometric measurability for the orchard of MO 334845.
The definitions of the orchard, its tree indices and centers are imported unchanged.
The compact closed unit ball parameterizes contact points; the retained circle
equation forces unit norm when the radius is positive, while including radius zero.
No asymptotic or Mecke formula is assumed or proved in this file.
-/

namespace MO334845Measurable

open OMA.S_mo_334845 MeasureTheory Set
open scoped ENNReal NNReal

def InsertionVisible (ω : Orchard) (x : Plane) (r : ℝ) : Prop :=
  ∃ p : Plane, dist p x = r ∧
    (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q x) ∧
    ∀ i, IsTree ω i → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω i)

lemma continuous_center (i : TreeIndex) : Continuous (fun ω : Orchard => center ω i) := by
  unfold OMA.S_mo_334845.center
  fun_prop

lemma isClosed_isTree (i : TreeIndex) : IsClosed {ω : Orchard | IsTree ω i} := by
  exact (isClosed_discrete {n : ℕ | i.2.2 < n}).preimage
    ((continuous_apply (i.1, i.2.1)).fst)

lemma isClosed_not_isTree (i : TreeIndex) : IsClosed {ω : Orchard | ¬ IsTree ω i} := by
  exact (isClosed_discrete {n : ℕ | ¬ i.2.2 < n}).preimage
    ((continuous_apply (i.1, i.2.1)).fst)

lemma forall_segment_iff (p c : Plane) (r : ℝ) :
    (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q c) ↔
      ∀ τ : unitInterval, r ≤ dist ((τ : ℝ) • p) c := by
  rw [segment_eq_image]
  simp only [smul_zero, zero_add, forall_mem_image]
  constructor
  · intro h τ
    exact h τ.property
  · intro h τ hτ
    exact h ⟨τ, hτ⟩

abbrev Parameters := Orchard × Plane × ℝ
abbrev Direction := ↥(Metric.closedBall (0 : Plane) 1)

noncomputable def contact (z : Parameters × Direction) : Plane :=
  z.1.2.1 + z.1.2.2 • (z.2 : Plane)

lemma continuous_contact : Continuous contact := by
  unfold contact
  fun_prop

lemma circle_contact {p x : Plane} {r : ℝ} (hp : dist p x = r) :
    ∃ u : Direction, x + r • (u : Plane) = p := by
  have hr : 0 ≤ r := hp ▸ dist_nonneg
  by_cases hzero : r = 0
  · have hpx : p = x := dist_eq_zero.mp (hp.trans hzero)
    refine ⟨⟨0, by simp⟩, ?_⟩
    simp [hzero, hpx]
  · have hn : ‖r⁻¹ • (p - x)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hr, ← dist_eq_norm, hp]
      exact inv_mul_cancel₀ hzero
    refine ⟨⟨r⁻¹ • (p - x), ?_⟩, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, hn] using (le_refl (1 : ℝ))
    · simp only [smul_smul, mul_inv_cancel₀ hzero, one_smul]
      abel

def ContactValid (z : Parameters × Direction) : Prop :=
  dist (contact z) z.1.2.1 = z.1.2.2 ∧
    (∀ τ : unitInterval, z.1.2.2 ≤ dist ((τ : ℝ) • contact z) z.1.2.1) ∧
    ∀ i : TreeIndex, ∀ τ : unitInterval,
      IsTree z.1.1 i → z.1.2.2 ≤ dist ((τ : ℝ) • contact z) (center z.1.1 i)

lemma isClosed_contactValid : IsClosed {z : Parameters × Direction | ContactValid z} := by
  have hc : Continuous (fun z : Parameters × Direction => z.1.2.1) := by fun_prop
  have hr : Continuous (fun z : Parameters × Direction => z.1.2.2) := by fun_prop
  have hω : Continuous (fun z : Parameters × Direction => z.1.1) := by fun_prop
  have hseg (τ : unitInterval) :
      Continuous (fun z : Parameters × Direction => (τ : ℝ) • contact z) :=
    continuous_contact.const_smul (τ : ℝ)
  have hcircle := isClosed_eq (continuous_contact.dist hc) hr
  have hself : IsClosed {z : Parameters × Direction |
      ∀ τ : unitInterval, z.1.2.2 ≤ dist ((τ : ℝ) • contact z) z.1.2.1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun τ => isClosed_le hr
      ((hseg τ).dist hc)
  have hothers : IsClosed {z : Parameters × Direction |
      ∀ i : TreeIndex, ∀ τ : unitInterval,
        IsTree z.1.1 i → z.1.2.2 ≤ dist ((τ : ℝ) • contact z) (center z.1.1 i)} := by
    simp only [imp_iff_not_or, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun τ =>
      ((isClosed_not_isTree i).preimage hω).union
        (isClosed_le hr ((hseg τ).dist
          ((continuous_center i).comp hω)))
  exact hcircle.inter (hself.inter hothers)

lemma insertionVisible_iff_contact (z : Parameters) :
    InsertionVisible z.1 z.2.1 z.2.2 ↔ ∃ u : Direction, ContactValid (z, u) := by
  constructor
  · rintro ⟨p, hp, hs, ho⟩
    obtain ⟨u, hu⟩ := circle_contact hp
    refine ⟨u, ?_⟩
    change dist (z.2.1 + z.2.2 • (u : Plane)) z.2.1 = z.2.2 ∧ _
    simp only [contact, hu]
    exact ⟨hp, (forall_segment_iff _ _ _).mp hs,
      fun i τ hi => (forall_segment_iff _ _ _).mp (ho i hi) τ⟩
  · rintro ⟨u, hp, hs, ho⟩
    exact ⟨contact (z, u), hp, (forall_segment_iff _ _ _).mpr hs,
      fun i hi => (forall_segment_iff _ _ _).mpr (fun τ => ho i τ hi)⟩

/-- Joint closedness holds for all real radii, including the degenerate radius zero. -/
theorem isClosed_insertionVisible :
    IsClosed {z : Parameters | InsertionVisible z.1 z.2.1 z.2.2} := by
  let : CompactSpace Direction := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Plane) 1)
  have he : {z : Parameters | InsertionVisible z.1 z.2.1 z.2.2} =
      Prod.fst '' {z : Parameters × Direction | ContactValid z} := by
    ext z
    rw [mem_ofPred_eq, insertionVisible_iff_contact]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨(z, u), hu, rfl⟩
    · rintro ⟨⟨z', u⟩, hu, hz⟩
      exact ⟨u, hz ▸ hu⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ isClosed_contactValid

theorem measurableSet_insertionVisible :
    MeasurableSet {z : Parameters | InsertionVisible z.1 z.2.1 z.2.2} :=
  isClosed_insertionVisible.measurableSet

lemma visible_iff_insertion (ω : Orchard) (r : ℝ) (i : TreeIndex) :
    Visible ω r i ↔ IsTree ω i ∧ InsertionVisible ω (center ω i) r := by
  constructor
  · rintro ⟨hi, p, hp, ho⟩
    exact ⟨hi, p, hp, ho i hi, ho⟩
  · rintro ⟨hi, p, hp, _, ho⟩
    exact ⟨hi, p, hp, ho⟩

theorem isClosed_visible (i : TreeIndex) :
    IsClosed {z : Orchard × ℝ | Visible z.1 z.2 i} := by
  have hm : Continuous (fun z : Orchard × ℝ => (z.1, center z.1 i, z.2)) :=
    continuous_fst.prodMk (((continuous_center i).comp continuous_fst).prodMk continuous_snd)
  convert ((isClosed_isTree i).preimage continuous_fst).inter
      (isClosed_insertionVisible.preimage hm) using 1
  ext z
  exact visible_iff_insertion z.1 z.2 i

theorem measurable_visibleCount :
    Measurable (fun z : Orchard × ℝ => visibleCount z.1 z.2) := by
  apply measurable_encard.comp
  exact measurable_set_iff.mpr fun i =>
    measurableSet_setOfPred.mp (isClosed_visible i).measurableSet

theorem measurable_insertion_indicator :
    Measurable ({z : Parameters | InsertionVisible z.1 z.2.1 z.2.2}.indicator
      (fun _ => (1 : ℝ))) :=
  measurable_const.indicator measurableSet_insertionVisible

noncomputable def insertionProbability (μ : Measure Orchard) (x : Plane) (r : ℝ) : ℝ :=
  μ.real {ω | InsertionVisible ω x r}

theorem measurable_insertionProbability (μ : Measure Orchard) [SFinite μ] :
    Measurable (fun z : Plane × ℝ => insertionProbability μ z.1 z.2) := by
  exact (measurable_measure_prodMk_right (μ := μ)
    measurableSet_insertionVisible).ennreal_toReal

noncomputable def angularAverage (μ : Measure Orchard) (d : ℝ) (r t : ℝ) : ℝ :=
  (2 / Real.pi) * t * ∫ θ in Ioo 0 (Real.pi / 2),
    insertionProbability μ !₂[(t / (d * r)) * Real.cos θ,
      (t / (d * r)) * Real.sin θ] r

theorem measurable_angularAverage (μ : Measure Orchard) [SFinite μ] (d : ℝ) :
    Measurable (fun z : ℝ × ℝ => angularAverage μ d z.1 z.2) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      ((!₂[(z.1.2 / (d * z.1.1)) * Real.cos z.2,
        (z.1.2 / (d * z.1.1)) * Real.sin z.2] : Plane), z.1.1)) := by
    fun_prop
  have hi := ((measurable_insertionProbability μ).comp hm).stronglyMeasurable
  have havg : Measurable (fun z : ℝ × ℝ => ∫ θ in Ioo 0 (Real.pi / 2),
      insertionProbability μ !₂[(z.2 / (d * z.1)) * Real.cos θ,
        (z.2 / (d * z.1)) * Real.sin θ] z.1) :=
    (hi.integral_prod_right' (ν := volume.restrict (Ioo 0 (Real.pi / 2)))).measurable
  exact (measurable_const.mul measurable_snd).mul havg

instance orchardLaw_probability (d : ℝ≥0) : IsProbabilityMeasure (orchardLaw d) := by
  unfold orchardLaw cellLaw
  infer_instance

/-- The exact angular integrand appearing in H1/H2 is jointly measurable;
no eventual restriction to positive radius or positive scaled distance is needed. -/
theorem measurable_orchard_angularAverage (d : ℝ≥0) :
    Measurable (fun z : ℝ × ℝ => angularAverage (orchardLaw d) d z.1 z.2) :=
  measurable_angularAverage (orchardLaw d) d

theorem aestronglyMeasurable_orchard_angularAverage (d : ℝ≥0) (r : ℝ) :
    AEStronglyMeasurable (angularAverage (orchardLaw d) d r)
      (volume.restrict (Ioi 0)) :=
  ((measurable_orchard_angularAverage d).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable

end MO334845Measurable


/-! Private finite-cell Mecke identity.  The positions are independent with a common
measure; no symmetry of the function of the ordered remaining positions is assumed.
The count reindexing is the elementary identity (n+1) P(N=n+1)=d P(N=n).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace MO334845Mecke

noncomputable section

lemma poisson_succ_mass (d : ℝ≥0) (n : ℕ) :
    (n + 1 : ℝ≥0∞) * poissonMeasure d {n+1} =
      (d : ℝ≥0∞) * poissonMeasure d {n} := by
  have hr : ((n+1 : ℕ) : ℝ) * (Real.exp (-(d:ℝ)) * (d:ℝ)^(n+1) /
      ((n+1).factorial : ℝ)) =
      (d:ℝ) * (Real.exp (-(d:ℝ)) * (d:ℝ)^n / (n.factorial:ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have he := congrArg ENNReal.ofReal hr
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg (n+1)),
    ENNReal.ofReal_mul d.coe_nonneg] at he
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal] at he
  simpa only [poissonMeasure_singleton, Nat.cast_add, Nat.cast_one] using he

/-- Poisson count reindexing, valid also for infinite nonnegative expectations. -/
theorem poisson_size_bias (d : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    (∫⁻ n, (n : ℝ≥0∞) * g n ∂poissonMeasure d) =
      (d : ℝ≥0∞) * ∫⁻ n, g (n+1) ∂poissonMeasure d := by
  simp only [lintegral_countable']
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  calc
    ((n+1 : ℕ) : ℝ≥0∞) * g (n+1) * poissonMeasure d {n+1}
        = (((n+1 : ℕ) : ℝ≥0∞) * poissonMeasure d {n+1}) * g (n+1) := by ac_rfl
    _ = ((d : ℝ≥0∞) * poissonMeasure d {n}) * g (n+1) := by
      rw [show ((n+1 : ℕ) : ℝ≥0∞) = (n+1 : ℝ≥0∞) by push_cast; rfl,
        poisson_succ_mass]
    _ = (d : ℝ≥0∞) * (g (n+1) * poissonMeasure d {n}) := by ac_rfl

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Integrating one selected coordinate and its ordered complement. -/
lemma delete_one_integral {n : ℕ} (i : Fin (n+1))
    (F : X → (Fin n → X) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, F (x i) (fun j => x (i.succAbove j)) ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      ∫⁻ y, ∫⁻ x, F y x ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  calc
    _ = ∫⁻ p, F p.1 p.2 ∂μ.prod (Measure.pi (fun _ : Fin n => μ)) := by
      exact hp.lintegral_comp hF
    _ = _ := lintegral_prod _ hF.aemeasurable

/-- The sum over all selected coordinates contributes exactly n+1 identical integrals. -/
lemma finite_mecke {n : ℕ} (F : X → (Fin n → X) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, ∑ i : Fin (n+1), F (x i) (fun j => x (i.succAbove j))
      ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      (n+1 : ℝ≥0∞) * ∫⁻ y, ∫⁻ x, F y x ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  rw [lintegral_finsetSum]
  · simp_rw [delete_one_integral μ _ F hF]
    simp
  · intro i _
    exact hF.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).measurable

/-- Contribution of one cell whose used positions are the first n coordinates. -/
def contribution (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞) :
    (n : ℕ) → (Fin n → X) → ℝ≥0∞
  | 0, _ => 0
  | n+1, x => ∑ i : Fin (n+1), F n (x i) (fun j => x (i.succAbove j))

/-- Mecke's identity for a Poisson number of independent positions in one cell.
The right side inserts one independently distributed marked point. -/
theorem poisson_cell_mecke (d : ℝ≥0)
    (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) :
    (∫⁻ n, ∫⁻ x, contribution F n x ∂Measure.pi (fun _ : Fin n => μ)
      ∂poissonMeasure d) =
      (d : ℝ≥0∞) * ∫⁻ n, ∫⁻ y, ∫⁻ x, F n y x
        ∂Measure.pi (fun _ : Fin n => μ) ∂μ ∂poissonMeasure d := by
  let g : ℕ → ℝ≥0∞ := fun n => match n with
    | 0 => 0
    | m+1 => ∫⁻ y, ∫⁻ x, F m y x ∂Measure.pi (fun _ : Fin m => μ) ∂μ
  calc
    _ = ∫⁻ n, (n : ℝ≥0∞) * g n ∂poissonMeasure d := by
      apply lintegral_congr
      intro n
      cases n with
      | zero => simp [contribution, g]
      | succ n => simpa [contribution, g] using finite_mecke μ (F n) (hF n)
    _ = _ := poisson_size_bias d g

lemma measurable_contribution
    (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) (n : ℕ) :
    Measurable (contribution F n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
      apply Finset.measurable_sum
      intro i _
      exact (hF n).comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i).measurable

variable [IsProbabilityMeasure μ]

omit [SigmaFinite μ] in
lemma prefix_measurePreserving (n : ℕ) :
    MeasurePreserving (fun x : ℕ → X => fun i : Fin n => x i)
      (Measure.infinitePi (fun _ : ℕ => μ)) (Measure.pi (fun _ : Fin n => μ)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi]

/-- The same identity for the actual cell representation: a Poisson count and an
independent infinite sequence, of which only the first count positions are used. -/
theorem sequence_cell_mecke (d : ℝ≥0)
    (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) :
    (∫⁻ cell : ℕ × (ℕ → X),
        contribution F cell.1 (fun i : Fin cell.1 => cell.2 i)
      ∂(poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ => μ))) =
      (d : ℝ≥0∞) * ∫⁻ n, ∫⁻ y, ∫⁻ x, F n y x
        ∂Measure.pi (fun _ : Fin n => μ) ∂μ ∂poissonMeasure d := by
  have hm : Measurable (fun cell : ℕ × (ℕ → X) =>
      contribution F cell.1 (fun i : Fin cell.1 => cell.2 i)) := by
    apply measurable_from_prod_countable_right
    intro n
    exact (measurable_contribution F hF n).comp (prefix_measurePreserving μ n).measurable
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ = ∫⁻ n, ∫⁻ x, contribution F n x ∂Measure.pi (fun _ : Fin n => μ)
        ∂poissonMeasure d := by
      apply lintegral_congr
      intro n
      exact (prefix_measurePreserving μ n).lintegral_comp (measurable_contribution F hF n)
    _ = _ := poisson_cell_mecke μ d F hF

/-- Insertion form on exactly the count-times-infinite-sequence cell law.
It applies in particular to uniform positions on the unit square. -/
theorem sequence_cell_insertion (d : ℝ≥0)
    (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) :
    (∫⁻ cell : ℕ × (ℕ → X),
        contribution F cell.1 (fun i : Fin cell.1 => cell.2 i)
      ∂(poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ => μ))) =
      (d : ℝ≥0∞) * ∫⁻ cell : ℕ × (ℕ → X), ∫⁻ y,
        F cell.1 y (fun i : Fin cell.1 => cell.2 i) ∂μ
        ∂(poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ => μ)) := by
  rw [sequence_cell_mecke μ d F hF]
  congr 1
  have hm : Measurable (fun cell : ℕ × (ℕ → X) =>
      ∫⁻ y, F cell.1 y (fun i : Fin cell.1 => cell.2 i) ∂μ) := by
    apply measurable_from_prod_countable_right
    intro n
    exact ((hF n).lintegral_prod_left' (μ := μ)).comp (prefix_measurePreserving μ n).measurable
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro n
  calc
    _ = ∫⁻ x, ∫⁻ y, F n y x ∂μ ∂Measure.pi (fun _ : Fin n => μ) :=
      lintegral_lintegral_swap (hF n).aemeasurable
    _ = _ := ((prefix_measurePreserving μ n).lintegral_comp
      ((hF n).lintegral_prod_left' (μ := μ))).symm

end

end MO334845Mecke

namespace MO334845Mecke

open OMA.S_mo_334845

/-- The insertion identity specialized to the exact uniform-square cell law of the statement. -/
theorem uniform_cell_insertion (d : ℝ≥0)
    (F : (n : ℕ) → (unitInterval × unitInterval) →
      (Fin n → unitInterval × unitInterval) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) :
    (∫⁻ cell : Cell,
      contribution F cell.1 (fun i : Fin cell.1 => cell.2 i) ∂cellLaw d) =
      (d : ℝ≥0∞) * ∫⁻ cell : Cell, ∫⁻ y,
        F cell.1 y (fun i : Fin cell.1 => cell.2 i) ∂volume ∂cellLaw d := by
  exact sequence_cell_insertion volume d F hF

end MO334845Mecke

namespace MO334845GlobalMecke

open OMA.S_mo_334845 MO334845Measurable MeasureTheory Set
open scoped ENNReal NNReal BigOperators

noncomputable section

abbrev Square := unitInterval × unitInterval
abbrev CellIndex := ℕ × ℕ

def index (c : CellIndex) (j : ℕ) : TreeIndex := (c.1, c.2, j)
def cellIndex (t : TreeIndex) : CellIndex := (t.1, t.2.1)

def location (c : CellIndex) (y : Square) : Plane :=
  !₂[(c.1 : ℝ) + (y.1 : ℝ), (c.2 : ℝ) + (y.2 : ℝ)]

def finiteCell {n : ℕ} (v : Fin n → Square) : Cell :=
  (n, fun j => if h : j < n then v ⟨j,h⟩ else 0)

def replace {n : ℕ} (ω : Orchard) (c : CellIndex) (v : Fin n → Square) : Orchard :=
  Function.update ω c (finiteCell v)

def Clear (ω : Orchard) (p : Plane) (r : ℝ) : Prop :=
  ∀ t, IsTree ω t → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω t)

lemma isTree_update_same (ω : Orchard) (c : CellIndex) (z : Cell) (j : ℕ) :
    IsTree (Function.update ω c z) (index c j) ↔ j < z.1 := by
  simp [IsTree, index]

lemma center_update_same (ω : Orchard) (c : CellIndex) (z : Cell) (j : ℕ) :
    center (Function.update ω c z) (index c j) = location c (z.2 j) := by
  simp [OMA.S_mo_334845.center, index, location]

lemma isTree_update_other (ω : Orchard) (c : CellIndex) (z : Cell) (t : TreeIndex)
    (ht : cellIndex t ≠ c) :
    IsTree (Function.update ω c z) t ↔ IsTree ω t := by
  change (t.1,t.2.1) ≠ c at ht
  simp [IsTree, ht]

lemma center_update_other (ω : Orchard) (c : CellIndex) (z : Cell) (t : TreeIndex)
    (ht : cellIndex t ≠ c) :
    center (Function.update ω c z) t = center ω t := by
  change (t.1,t.2.1) ≠ c at ht
  simp [OMA.S_mo_334845.center, ht]

lemma clear_update (ω : Orchard) (c : CellIndex) (z : Cell) (p : Plane) (r : ℝ) :
    Clear (Function.update ω c z) p r ↔
      (∀ j : Fin z.1, ∀ q ∈ segment ℝ (0 : Plane) p,
        r ≤ dist q (location c (z.2 j))) ∧
      (∀ t, cellIndex t ≠ c → IsTree ω t →
        ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω t)) := by
  constructor
  · intro h
    constructor
    · intro j q hq
      have hh := h (index c j) ((isTree_update_same ω c z j).mpr j.isLt) q hq
      simpa only [center_update_same] using hh
    · intro t htc ht q hq
      have hh := h t ((isTree_update_other ω c z t htc).mpr ht) q hq
      simpa only [center_update_other ω c z t htc] using hh
  · rintro ⟨hl, ho⟩ t ht q hq
    by_cases htc : cellIndex t = c
    · have he : t = index c t.2.2 := by
        rcases t with ⟨a,b,k⟩
        cases c with | mk c1 c2 =>
          simp only [cellIndex, Prod.mk.injEq] at htc
          simp [index, htc.1, htc.2]
      rw [he] at ht ⊢
      rw [isTree_update_same] at ht
      rw [center_update_same]
      exact hl ⟨t.2.2,ht⟩ q hq
    · rw [center_update_other ω c z t htc]
      exact ho t htc ((isTree_update_other ω c z t htc).mp ht) q hq

lemma clear_replace {n : ℕ} (ω : Orchard) (c : CellIndex) (v : Fin n → Square)
    (p : Plane) (r : ℝ) :
    Clear (replace ω c v) p r ↔
      (∀ j : Fin n, ∀ q ∈ segment ℝ (0 : Plane) p,
        r ≤ dist q (location c (v j))) ∧
      (∀ t, cellIndex t ≠ c → IsTree ω t →
        ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω t)) := by
  simpa [replace, finiteCell] using clear_update ω c (finiteCell v) p r

/-- Deleting a marked tree preserves exactly the other obstacle disks.  The marked
tree's own disk is retained by the self-disk clause of InsertionVisible. -/
theorem visible_delete_iff {n : ℕ} (ω : Orchard) (c : CellIndex)
    (v : Fin (n+1) → Square) (i : Fin (n+1)) (r : ℝ) :
    Visible (replace ω c v) r (index c i) ↔
      InsertionVisible (replace ω c (fun j => v (i.succAbove j))) (location c (v i)) r := by
  have hit : IsTree (replace ω c v) (index c i) := by
    exact (isTree_update_same ω c (finiteCell v) i).mpr i.isLt
  have hc : center (replace ω c v) (index c i) = location c (v i) := by
    unfold replace
    rw [center_update_same]
    simp only [finiteCell, dif_pos i.isLt]
  constructor
  · rintro ⟨_, p, hp, hall⟩
    rw [hc] at hp
    obtain ⟨hl,ho⟩ := (clear_replace ω c v p r).mp hall
    refine ⟨p,hp,hl i,?_⟩
    exact (clear_replace ω c (fun j => v (i.succAbove j)) p r).mpr
      ⟨fun j => hl (i.succAbove j),ho⟩
  · rintro ⟨p,hp,hself,hrest⟩
    refine ⟨hit,p,?_,?_⟩
    · simpa only [hc] using hp
    · obtain ⟨hl,ho⟩ := (clear_replace ω c (fun j => v (i.succAbove j)) p r).mp hrest
      apply (clear_replace ω c v p r).mpr
      refine ⟨?_,ho⟩
      exact (i.forall_iff_succAbove).mpr ⟨hself,hl⟩

/-- The unused coordinates of a cell do not affect insertion visibility. -/
theorem insertion_truncate (ω : Orchard) (c : CellIndex) (z : Cell) (x : Plane) (r : ℝ) :
    InsertionVisible (replace ω c (fun j : Fin z.1 => z.2 j)) x r ↔
      InsertionVisible (Function.update ω c z) x r := by
  simp only [InsertionVisible]
  apply exists_congr
  intro p
  rw [show (∀ i, IsTree (replace ω c (fun j : Fin z.1 => z.2 j)) i →
        ∀ q ∈ segment ℝ (0 : Plane) p,
          r ≤ dist q (center (replace ω c (fun j : Fin z.1 => z.2 j)) i)) ↔
      Clear (Function.update ω c z) p r from
      (clear_replace ω c (fun j : Fin z.1 => z.2 j) p r).trans
        (clear_update ω c z p r).symm]
  rfl

section Resample

variable {I Y : Type*} [DecidableEq I] [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ]

/-- Replacing one coordinate by a fresh independent sample preserves the product law. -/
theorem resample_measurePreserving (c : I) :
    MeasurePreserving (fun z : Y × (I → Y) => Function.update z.2 c z.1)
      (μ.prod (Measure.infinitePi (fun _ : I => μ)))
      (Measure.infinitePi (fun _ : I => μ)) := by
  have hm : Measurable (fun z : Y × (I → Y) => Function.update z.2 c z.1) := by fun_prop
  refine ⟨hm, Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.finite_toSet.countable (fun i _ => ht i))]
  by_cases hc : c ∈ s
  · have he : (fun z : Y × (I → Y) => Function.update z.2 c z.1) ⁻¹' Set.pi s t =
        (t c) ×ˢ Set.pi (s.erase c) t := by
      ext ⟨y,ω⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod]
      constructor
      · intro h
        refine ⟨by simpa using h c hc,?_⟩
        intro i hi
        exact (Function.update_of_ne (Finset.mem_erase.mp hi).1 y ω) ▸ h i (Finset.mem_erase.mp hi).2
      · rintro ⟨hy,hω⟩ i hi
        by_cases hic : i = c
        · subst i; simpa using hy
        · simpa [Function.update_of_ne hic] using hω i (Finset.mem_erase.mpr ⟨hic,hi⟩)
    rw [he, Measure.prod_prod, Measure.infinitePi_pi (fun _ : I => μ) (fun i _ => ht i)]
    exact Finset.mul_prod_erase s (fun i => μ (t i)) hc
  · have he : (fun z : Y × (I → Y) => Function.update z.2 c z.1) ⁻¹' Set.pi s t =
        Set.univ ×ˢ Set.pi s t := by
      ext ⟨y,ω⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ, true_and]
      apply forall_congr'
      intro i
      apply imp_congr_right
      intro hi
      have hic : i ≠ c := by rintro rfl; exact hc hi
      simp [Function.update_of_ne hic]
    rw [he, Measure.prod_prod, measure_univ, one_mul,
      Measure.infinitePi_pi (fun _ : I => μ) (fun i _ => ht i)]

theorem lintegral_resample (c : I) (f : (I → Y) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f ω ∂Measure.infinitePi (fun _ : I => μ)) =
      ∫⁻ ω, ∫⁻ y, f (Function.update ω c y) ∂μ
        ∂Measure.infinitePi (fun _ : I => μ) := by
  have hm : Measurable (fun z : Y × (I → Y) => f (Function.update z.2 c z.1)) :=
    hf.comp (resample_measurePreserving μ c).measurable
  calc
    _ = ∫⁻ z : Y × (I → Y), f (Function.update z.2 c z.1)
        ∂μ.prod (Measure.infinitePi (fun _ : I => μ)) :=
      ((resample_measurePreserving μ c).lintegral_comp hf).symm
    _ = ∫⁻ y, ∫⁻ ω, f (Function.update ω c y)
        ∂Measure.infinitePi (fun _ : I => μ) ∂μ := lintegral_prod _ hm.aemeasurable
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

end Resample

def visibleScore (ω : Orchard) (r : ℝ) (t : TreeIndex) : ℝ≥0∞ := by
  classical
  exact if Visible ω r t then 1 else 0

def cellScore (ω : Orchard) (c : CellIndex) (r : ℝ) : ℝ≥0∞ :=
  ∑' j, visibleScore ω r (index c j)

def insertedScore (ω : Orchard) (x : Plane) (r : ℝ) : ℝ≥0∞ := by
  classical
  exact if InsertionVisible ω x r then 1 else 0

def kernel (ω : Orchard) (c : CellIndex) (r : ℝ) (n : ℕ)
    (y : Square) (v : Fin n → Square) : ℝ≥0∞ :=
  insertedScore (replace ω c v) (location c y) r

lemma measurable_visibleScore (r : ℝ) (t : TreeIndex) :
    Measurable (fun ω => visibleScore ω r t) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact (isClosed_visible t).measurableSet.preimage
    (measurable_id.prodMk measurable_const)

lemma measurable_cellScore (c : CellIndex) (r : ℝ) :
    Measurable (fun ω => cellScore ω c r) :=
  Measurable.tsum (fun j => measurable_visibleScore r (index c j))

lemma measurable_insertedScore :
    Measurable (fun z : Orchard × Plane × ℝ => insertedScore z.1 z.2.1 z.2.2) :=
  Measurable.ite measurableSet_insertionVisible measurable_const measurable_const

lemma measurable_location (c : CellIndex) : Measurable (location c) := by
  unfold location
  fun_prop

lemma measurable_finiteCell (n : ℕ) :
    Measurable (fun v : Fin n → Square => finiteCell v) := by
  apply measurable_const.prodMk
  apply measurable_pi_lambda
  intro j
  by_cases hj : j < n
  · simpa only [finiteCell, dif_pos hj] using
      (measurable_pi_apply (⟨j,hj⟩ : Fin n) : Measurable (fun v : Fin n → Square => v ⟨j,hj⟩))
  · simpa only [finiteCell, dif_neg hj] using
      (measurable_const : Measurable (fun _ : Fin n → Square => (0 : Square)))

lemma measurable_replace (ω : Orchard) (c : CellIndex) (n : ℕ) :
    Measurable (fun v : Fin n → Square => replace ω c v) := by
  unfold replace
  exact (measurable_update ω (a := c)).comp (measurable_finiteCell n)

lemma measurable_kernel (ω : Orchard) (c : CellIndex) (r : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (kernel ω c r n)) := by
  change Measurable ((fun z : Orchard × Plane × ℝ => insertedScore z.1 z.2.1 z.2.2) ∘
    (fun z : Square × (Fin n → Square) => (replace ω c z.2, location c z.1, r)))
  exact measurable_insertedScore.comp
    (((measurable_replace ω c n).comp measurable_snd).prodMk
      (((measurable_location c).comp measurable_fst).prodMk measurable_const))

lemma cellScore_update (ω : Orchard) (c : CellIndex) (z : Cell) (r : ℝ) :
    cellScore (Function.update ω c z) c r =
      ∑ i : Fin z.1, visibleScore (Function.update ω c z) r (index c i) := by
  unfold cellScore
  rw [tsum_eq_sum (s := Finset.range z.1)]
  · exact (Fin.sum_univ_eq_sum_range _ _).symm
  · intro j hj
    have hn : ¬ Visible (Function.update ω c z) r (index c j) := by
      intro hv
      exact hj (Finset.mem_range.mpr ((isTree_update_same ω c z j).mp hv.1))
    simp [visibleScore,hn]

lemma visible_update_truncate (ω : Orchard) (c : CellIndex) (z : Cell)
    (i : Fin z.1) (r : ℝ) :
    Visible (Function.update ω c z) r (index c i) ↔
      Visible (replace ω c (fun j : Fin z.1 => z.2 j)) r (index c i) := by
  rw [visible_iff_insertion, visible_iff_insertion]
  have hit : IsTree (Function.update ω c z) (index c i) :=
    (isTree_update_same ω c z i).mpr i.isLt
  have hit' : IsTree (replace ω c (fun j : Fin z.1 => z.2 j)) (index c i) :=
    (isTree_update_same ω c (finiteCell (fun j : Fin z.1 => z.2 j)) i).mpr i.isLt
  have hc : center (replace ω c (fun j : Fin z.1 => z.2 j)) (index c i) =
      location c (z.2 i) := by
    unfold replace
    rw [center_update_same]
    simp only [finiteCell, dif_pos i.isLt]
  simp only [hit,hit',true_and,center_update_same,hc,insertion_truncate]

lemma cellScore_contribution (ω : Orchard) (c : CellIndex) (z : Cell) (r : ℝ) :
    cellScore (Function.update ω c z) c r =
      MO334845Mecke.contribution (kernel ω c r) z.1 (fun i : Fin z.1 => z.2 i) := by
  rw [cellScore_update]
  rcases z with ⟨n,s⟩
  cases n with
  | zero => simp [MO334845Mecke.contribution]
  | succ n =>
      apply Finset.sum_congr rfl
      intro i _
      simp only [visibleScore,kernel,insertedScore]
      rw [visible_update_truncate ω c (n+1,s) i r,
        visible_delete_iff ω c (fun j : Fin (n+1) => s j) i r]

/-- Mecke after fixing every exterior cell, using the exact visibility predicate. -/
theorem fixed_exterior_mecke (ω : Orchard) (c : CellIndex) (d : ℝ≥0) (r : ℝ) :
    (∫⁻ z, cellScore (Function.update ω c z) c r ∂cellLaw d) =
      (d : ℝ≥0∞) * ∫⁻ z, ∫⁻ y,
        insertedScore (Function.update ω c z) (location c y) r ∂volume ∂cellLaw d := by
  simp_rw [cellScore_contribution]
  rw [MO334845Mecke.uniform_cell_insertion d (kernel ω c r) (measurable_kernel ω c r)]
  congr 1
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro y
  simp only [kernel,insertedScore]
  rw [insertion_truncate ω c z (location c y) r]

lemma visibleCount_eq_cellScore (ω : Orchard) (r : ℝ) :
    (visibleCount ω r : ℝ≥0∞) = ∑' c : CellIndex, cellScore ω c r := by
  classical
  unfold visibleCount
  rw [← ENNReal.tsum_set_one, tsum_subtype _ (fun _ : TreeIndex => (1 : ℝ≥0∞))]
  change (∑' t : TreeIndex, if Visible ω r t then (1 : ℝ≥0∞) else 0) = _
  simp only [cellScore, visibleScore, index, ENNReal.tsum_prod']
  rfl

lemma measurable_insert_cell (c : CellIndex) (r : ℝ) :
    Measurable (fun z : Orchard × Square => insertedScore z.1 (location c z.2) r) := by
  change Measurable ((fun z : Orchard × Plane × ℝ => insertedScore z.1 z.2.1 z.2.2) ∘
    (fun z : Orchard × Square => (z.1,location c z.2,r)))
  exact measurable_insertedScore.comp
    (measurable_fst.prodMk
      (((measurable_location c).comp measurable_snd).prodMk measurable_const))

lemma expected_cell (c : CellIndex) (d : ℝ≥0) (r : ℝ) :
    (∫⁻ ω, cellScore ω c r ∂orchardLaw d) =
      (d : ℝ≥0∞) * ∫⁻ ω, ∫⁻ y, insertedScore ω (location c y) r ∂volume ∂orchardLaw d := by
  let : IsProbabilityMeasure (cellLaw d) := by unfold cellLaw; infer_instance
  have hr₁ := lintegral_resample (cellLaw d) c (fun ω => cellScore ω c r)
    (measurable_cellScore c r)
  have hm : Measurable (fun ω => ∫⁻ y, insertedScore ω (location c y) r ∂volume) :=
    (measurable_insert_cell c r).lintegral_prod_right'
  have hr₂ := lintegral_resample (cellLaw d) c
    (fun ω => ∫⁻ y, insertedScore ω (location c y) r ∂volume) hm
  change (∫⁻ ω, cellScore ω c r ∂Measure.infinitePi (fun _ : CellIndex => cellLaw d)) = _
  rw [hr₁]
  simp_rw [fixed_exterior_mecke]
  rw [lintegral_const_mul' (d : ℝ≥0∞) _ ENNReal.coe_ne_top]
  exact congrArg (fun z : ℝ≥0∞ => (d : ℝ≥0∞) * z) hr₂.symm

lemma measurableSet_fixed_insertion (x : Plane) (r : ℝ) :
    MeasurableSet {ω : Orchard | InsertionVisible ω x r} := by
  change MeasurableSet ((fun ω : Orchard => (ω,x,r)) ⁻¹'
    {z : Parameters | InsertionVisible z.1 z.2.1 z.2.2})
  exact measurableSet_insertionVisible.preimage
    (show Measurable (fun ω : Orchard => (ω,x,r)) from by fun_prop)

/-- Global Mecke for the exact orchard, before the geometric change to polar coordinates.
The formula holds for every real radius and every nonnegative intensity, and permits
infinite expectations. -/
theorem global_mecke (d : ℝ≥0) (r : ℝ) :
    (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      (d : ℝ≥0∞) * ∑' c : CellIndex, ∫⁻ y : Square,
        (orchardLaw d) {ω | InsertionVisible ω (location c y) r} ∂volume := by
  simp_rw [visibleCount_eq_cellScore]
  rw [lintegral_tsum (fun c => (measurable_cellScore c r).aemeasurable)]
  simp_rw [expected_cell]
  rw [ENNReal.tsum_mul_left]
  congr 1
  apply tsum_congr
  intro c
  rw [lintegral_lintegral_swap (measurable_insert_cell c r).aemeasurable]
  apply lintegral_congr
  intro y
  change (∫⁻ ω, {ω | InsertionVisible ω (location c y) r}.indicator
    (fun _ => (1 : ℝ≥0∞)) ω ∂orchardLaw d) = _
  apply lintegral_indicator_one
  exact measurableSet_fixed_insertion (location c y) r

end
end MO334845GlobalMecke


/-! Private void probabilities for the actual Poisson-count / iid-sequence model.
No Mecke identity is used. -/
namespace MO334845Void

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def CellAvoids (A : Set X) (c : ℕ × (ℕ → X)) : Prop :=
  ∀ k : ℕ, k < c.1 → c.2 k ∉ A

noncomputable def markedCellLaw (d : ℝ≥0) : Measure (ℕ × (ℕ → X)) :=
  (poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ => μ))

instance markedCellLaw_probability (d : ℝ≥0) : IsProbabilityMeasure (markedCellLaw μ d) := by
  unfold markedCellLaw
  infer_instance

lemma measurableSet_cellAvoids {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet {c : ℕ × (ℕ → X) | CellAvoids A c} := by
  simp only [CellAvoids, imp_iff_not_or, not_lt, ofPred_forall]
  exact MeasurableSet.iInter fun k =>
    (measurableSet_le measurable_fst measurable_const).union
      (hA.compl.preimage ((measurable_pi_apply k).comp measurable_snd))

lemma prefix_avoid_probability {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)) {x : ℕ → X | ∀ k, k < n → x k ∉ A} =
      μ Aᶜ ^ n := by
  have he : {x : ℕ → X | ∀ k, k < n → x k ∉ A} =
      Set.pi (Finset.range n) (fun _ => Aᶜ) := by
    ext x
    simp [Set.pi]
  rw [he, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun _ _ => hA.compl)]
  simp

lemma poisson_power_integral (d : ℝ≥0) (q : ℝ) (hq : 0 ≤ q) :
    (∫⁻ n : ℕ, ENNReal.ofReal q ^ n ∂poissonMeasure d) =
      ENNReal.ofReal (Real.exp ((d : ℝ) * (q - 1))) := by
  have hs : HasSum (fun n : ℕ => Real.exp (-(d : ℝ)) *
      ((d : ℝ) * q) ^ n / (n.factorial : ℝ))
      (Real.exp ((d : ℝ) * (q - 1))) := by
    have hb := (NormedSpace.expSeries_div_hasSum_exp ((d : ℝ) * q)).mul_left
      (Real.exp (-(d : ℝ)))
    have he : Real.exp (-(d : ℝ)) * NormedSpace.exp ((d : ℝ) * q) =
        Real.exp ((d : ℝ) * (q - 1)) := by
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring
    rw [he] at hb
    simpa only [mul_div_assoc] using hb
  rw [lintegral_countable', ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  apply tsum_congr
  intro n
  rw [poissonMeasure_singleton, ← ENNReal.ofReal_pow hq,
    ← ENNReal.ofReal_mul (pow_nonneg hq n)]
  congr 1
  rw [mul_pow]
  ring

/-- Exact void probability in a cell, including empty/full forbidden mark sets. -/
theorem cell_void_probability (d : ℝ≥0) {A : Set X} (hA : MeasurableSet A) :
    markedCellLaw μ d {c | CellAvoids A c} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * μ.real A)) := by
  unfold markedCellLaw
  rw [Measure.prod_apply (measurableSet_cellAvoids hA)]
  change (∫⁻ n : ℕ, (Measure.infinitePi (fun _ : ℕ => μ))
    {x : ℕ → X | ∀ k, k < n → x k ∉ A} ∂poissonMeasure d) = _
  simp_rw [prefix_avoid_probability μ hA]
  have hq : ENNReal.ofReal (μ.real Aᶜ) = μ Aᶜ :=
    ENNReal.ofReal_toReal (measure_ne_top μ Aᶜ)
  rw [← hq, poisson_power_integral d _ measureReal_nonneg]
  have hc : μ.real A + μ.real Aᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := μ) hA
  congr 2
  nlinarith

variable {ι : Type*}

/-- Independence gives the exact void probability for any finite collection of cells. -/
theorem finite_cells_void_probability (d : ℝ≥0) (s : Finset ι) (A : ι → Set X)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (Measure.infinitePi (fun _ : ι => markedCellLaw μ d))
      {ω | ∀ i ∈ s, CellAvoids (A i) (ω i)} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * ∑ i ∈ s, μ.real (A i))) := by
  classical
  have he : {ω : ι → ℕ × (ℕ → X) | ∀ i ∈ s, CellAvoids (A i) (ω i)} =
      Set.pi s (fun i => {c | CellAvoids (A i) c}) := rfl
  rw [he, Measure.infinitePi_pi (fun _ : ι => markedCellLaw μ d)
    (fun i hi => measurableSet_cellAvoids (hA i hi))]
  have hp : (∏ i ∈ s, markedCellLaw μ d {c | CellAvoids (A i) c}) =
      ∏ i ∈ s, ENNReal.ofReal (Real.exp (-(d : ℝ) * μ.real (A i))) :=
    Finset.prod_congr rfl (fun i hi => cell_void_probability μ d (hA i hi))
  rw [hp, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
    ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum]

end MO334845Void


namespace MO334845Void

open OMA.S_mo_334845 MeasureTheory Set
open scoped ENNReal NNReal BigOperators

def cellPoint (c : ℕ × ℕ) (u : unitInterval × unitInterval) : Plane :=
  !₂[(c.1 : ℝ) + (u.1 : ℝ), (c.2 : ℝ) + (u.2 : ℝ)]

def OrchardAvoids (B : Set Plane) (ω : Orchard) : Prop :=
  ∀ i, IsTree ω i → OMA.S_mo_334845.center ω i ∉ B

lemma continuous_cellPoint (c : ℕ × ℕ) : Continuous (cellPoint c) := by
  unfold cellPoint
  fun_prop

lemma orchardAvoids_iff_cells (B : Set Plane) (ω : Orchard) :
    OrchardAvoids B ω ↔ ∀ c : ℕ × ℕ, CellAvoids (cellPoint c ⁻¹' B) (ω c) := by
  constructor
  · intro h c k hk
    exact h (c.1, c.2, k) hk
  · intro h i hi
    exact h (i.1, i.2.1) i.2.2 hi

/-- Exact void probability in the imported orchard, when the region meets
only cells from the explicitly given finite set. -/
theorem orchard_void_probability_finite_cover (d : ℝ≥0) (B : Set Plane)
    (hB : MeasurableSet B) (s : Finset (ℕ × ℕ))
    (hcover : ∀ c u, cellPoint c u ∈ B → c ∈ s) :
    orchardLaw d {ω | OrchardAvoids B ω} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * ∑ c ∈ s,
        (volume : Measure (unitInterval × unitInterval)).real (cellPoint c ⁻¹' B))) := by
  have he : {ω : Orchard | OrchardAvoids B ω} =
      {ω | ∀ c ∈ s, CellAvoids (cellPoint c ⁻¹' B) (ω c)} := by
    ext ω
    rw [mem_ofPred_eq, orchardAvoids_iff_cells]
    constructor
    · exact fun h c _ => h c
    · intro h c k hk hc
      exact h c (hcover c ((ω c).2 k) hc) k hk hc
  rw [he]
  exact finite_cells_void_probability (volume : Measure (unitInterval × unitInterval))
    d s (fun c => cellPoint c ⁻¹' B)
    (fun c _ => hB.preimage (continuous_cellPoint c).measurable)

/-- A coordinate bound gives a concrete finite cover by lattice cells. -/
lemma finite_cover_of_coordinate_bound (B : Set Plane) (M : ℕ)
    (hB : ∀ z ∈ B, z 0 ≤ M ∧ z 1 ≤ M) :
    ∀ c u, cellPoint c u ∈ B →
      c ∈ (Finset.range (M+1)).product (Finset.range (M+1)) := by
  intro c u hu
  have hb := hB (cellPoint c u) hu
  have h0 : (c.1 : ℝ) + (u.1 : ℝ) ≤ M := hb.1
  have h1 : (c.2 : ℝ) + (u.2 : ℝ) ≤ M := hb.2
  have hc0 : c.1 ≤ M := by
    exact_mod_cast (show (c.1 : ℝ) ≤ M by linarith [u.1.property.1])
  have hc1 : c.2 ≤ M := by
    exact_mod_cast (show (c.2 : ℝ) ≤ M by linarith [u.2.property.1])
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hc0),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hc1)⟩

theorem orchard_void_probability_bounded (d : ℝ≥0) (B : Set Plane)
    (hB : MeasurableSet B) (M : ℕ) (hbound : ∀ z ∈ B, z 0 ≤ M ∧ z 1 ≤ M) :
    orchardLaw d {ω | OrchardAvoids B ω} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) *
        ∑ c ∈ (Finset.range (M+1)).product (Finset.range (M+1)),
          (volume : Measure (unitInterval × unitInterval)).real (cellPoint c ⁻¹' B))) :=
  orchard_void_probability_finite_cover d B hB _ (finite_cover_of_coordinate_bound B M hbound)

end MO334845Void


namespace MO334845Void

open OMA.S_mo_334845 MeasureTheory Set
open scoped ENNReal NNReal BigOperators

def pairToPlane (z : ℝ × ℝ) : Plane := !₂[z.1, z.2]

lemma pairToPlane_measurePreserving : MeasurePreserving pairToPlane := by
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)

lemma shifted_unit_interval (i : ℕ) :
    MeasurePreserving (fun u : unitInterval => (i : ℝ) + (u : ℝ)) volume
      (volume.restrict (Ico (i : ℝ) ((i : ℝ) + 1))) := by
  have ht := (measurePreserving_add_left (volume : Measure ℝ) (i : ℝ)).restrict_preimage
    (measurableSet_Icc (a := (i : ℝ)) (b := (i : ℝ) + 1))
  have he : (fun x : ℝ => (i : ℝ) + x) ⁻¹' Icc (i : ℝ) ((i : ℝ) + 1) = Icc 0 1 := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h0,h1⟩ <;> constructor <;> linarith
  rw [he] at ht
  rw [restrict_Ico_eq_restrict_Icc]
  exact ht.comp unitInterval.measurePreserving_coe

def coordinateCell (c : ℕ × ℕ) (u : unitInterval × unitInterval) : ℝ × ℝ :=
  ((c.1 : ℝ) + (u.1 : ℝ), (c.2 : ℝ) + (u.2 : ℝ))

def cellRectangle (c : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Ico (c.2 : ℝ) ((c.2 : ℝ) + 1)

lemma coordinateCell_measurePreserving (c : ℕ × ℕ) :
    MeasurePreserving (coordinateCell c) volume (volume.restrict (cellRectangle c)) := by
  have h := (shifted_unit_interval c.1).prod (shifted_unit_interval c.2)
  rw [Measure.prod_restrict] at h
  exact h

lemma cell_mass_eq {B : Set Plane} (hB : MeasurableSet B) (c : ℕ × ℕ) :
    (volume : Measure (unitInterval × unitInterval)) (cellPoint c ⁻¹' B) =
      volume ((pairToPlane ⁻¹' B) ∩ cellRectangle c) := by
  have hpre : MeasurableSet (pairToPlane ⁻¹' B) :=
    hB.preimage pairToPlane_measurePreserving.measurable
  have hm := (coordinateCell_measurePreserving c).measure_preimage hpre.nullMeasurableSet
  rw [Measure.restrict_apply hpre] at hm
  exact hm

lemma rectangle_index_unique {c d : ℕ × ℕ} {z : ℝ × ℝ}
    (hc : z ∈ cellRectangle c) (hd : z ∈ cellRectangle d) : c = d := by
  have hc0 := (Nat.floor_eq_iff ((Nat.cast_nonneg c.1).trans hc.1.1)).mpr hc.1
  have hd0 := (Nat.floor_eq_iff ((Nat.cast_nonneg d.1).trans hd.1.1)).mpr hd.1
  have hc1 := (Nat.floor_eq_iff ((Nat.cast_nonneg c.2).trans hc.2.1)).mpr hc.2
  have hd1 := (Nat.floor_eq_iff ((Nat.cast_nonneg d.2).trans hd.2.1)).mpr hd.2
  exact Prod.ext (hc0.symm.trans hd0) (hc1.symm.trans hd1)

lemma grid_union (M : ℕ) :
    (⋃ c ∈ (Finset.range M).product (Finset.range M), cellRectangle c) =
      Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M := by
  ext z
  constructor
  · intro hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.mp hz
    obtain ⟨hc0, hc1⟩ := Finset.mem_product.mp hc
    have h0 : (c.1 : ℝ) + 1 ≤ M := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hc0)
    have h1 : (c.2 : ℝ) + 1 ≤ M := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hc1)
    exact ⟨⟨(Nat.cast_nonneg c.1).trans hzc.1.1, hzc.1.2.trans_le h0⟩,
      ⟨(Nat.cast_nonneg c.2).trans hzc.2.1, hzc.2.2.trans_le h1⟩⟩
  · rintro ⟨hz0,hz1⟩
    refine mem_iUnion₂.mpr ⟨(⌊z.1⌋₊,⌊z.2⌋₊), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ((Nat.floor_lt hz0.1).mpr hz0.2),
          Finset.mem_range.mpr ((Nat.floor_lt hz1.1).mpr hz1.2)⟩
    · exact ⟨⟨Nat.floor_le hz0.1, Nat.lt_floor_add_one z.1⟩,
        ⟨Nat.floor_le hz1.1, Nat.lt_floor_add_one z.2⟩⟩

theorem sum_cell_masses {B : Set Plane} (hB : MeasurableSet B) (M : ℕ) :
    (∑ c ∈ (Finset.range M).product (Finset.range M),
      (volume : Measure (unitInterval × unitInterval)) (cellPoint c ⁻¹' B)) =
        volume ((pairToPlane ⁻¹' B) ∩ (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M)) := by
  classical
  simp_rw [cell_mass_eq hB]
  have hd : PairwiseDisjoint (↑((Finset.range M).product (Finset.range M)))
      (fun c => (pairToPlane ⁻¹' B) ∩ cellRectangle c) := by
    intro c _ d _ hcd
    apply Set.disjoint_left.mpr
    intro z hzc hzd
    exact hcd (rectangle_index_unique hzc.2 hzd.2)
  rw [← measure_biUnion_finset hd (fun c _ =>
    (hB.preimage pairToPlane_measurePreserving.measurable).inter
      (measurableSet_Ico.prod measurableSet_Ico))]
  congr 1
  rw [← grid_union M]
  ext z
  simp only [mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨c,hc,hBz,hcz⟩
    exact ⟨hBz,c,hc,hcz⟩
  · rintro ⟨hBz,c,hc,hcz⟩
    exact ⟨c,hc,hBz,hcz⟩

/-- Exact area identity: overlaps of the original closed cells have disappeared
through the atomless replacement of each Icc by Ico. -/
theorem sum_cell_masses_eq_area {B : Set Plane} (hB : MeasurableSet B) (M : ℕ)
    (hbox : ∀ z ∈ B, (0 ≤ z 0 ∧ z 0 < M) ∧ (0 ≤ z 1 ∧ z 1 < M)) :
    (∑ c ∈ (Finset.range M).product (Finset.range M),
      (volume : Measure (unitInterval × unitInterval)) (cellPoint c ⁻¹' B)) = volume B := by
  rw [sum_cell_masses hB M]
  have hs : pairToPlane ⁻¹' B ⊆ Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M := by
    intro z hz
    exact hbox (pairToPlane z) hz
  rw [inter_eq_left.mpr hs]
  exact pairToPlane_measurePreserving.measure_preimage hB.nullMeasurableSet

theorem sum_cell_real_masses_eq_area {B : Set Plane} (hB : MeasurableSet B) (M : ℕ)
    (hbox : ∀ z ∈ B, (0 ≤ z 0 ∧ z 0 < M) ∧ (0 ≤ z 1 ∧ z 1 < M)) :
    (∑ c ∈ (Finset.range M).product (Finset.range M),
      (volume : Measure (unitInterval × unitInterval)).real (cellPoint c ⁻¹' B)) =
      (volume : Measure Plane).real B := by
  have he := congrArg ENNReal.toReal (sum_cell_masses_eq_area hB M hbox)
  simpa only [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), measureReal_def] using he

/-- The imported cell process has the usual Poisson void law for every measurable
region in a bounded quadrant box. -/
theorem orchard_void_probability_area (d : ℝ≥0) (B : Set Plane) (hB : MeasurableSet B)
    (M : ℕ) (hbox : ∀ z ∈ B, (0 ≤ z 0 ∧ z 0 ≤ M) ∧ (0 ≤ z 1 ∧ z 1 ≤ M)) :
    orchardLaw d {ω | OrchardAvoids B ω} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (volume : Measure Plane).real B)) := by
  rw [orchard_void_probability_bounded d B hB M (fun z hz =>
    ⟨(hbox z hz).1.2, (hbox z hz).2.2⟩)]
  rw [sum_cell_real_masses_eq_area hB (M+1) (fun z hz => ?_)]
  have h := hbox z hz
  push_cast
  exact ⟨⟨h.1.1, by linarith [h.1.2]⟩, ⟨h.2.1, by linarith [h.2.2]⟩⟩

end MO334845Void




namespace MO334845Polar

open OMA.S_mo_334845 MO334845Measurable MO334845GlobalMecke MO334845Void
  MeasureTheory Set Real
open scoped ENNReal NNReal BigOperators

noncomputable section

def quadrant : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
def openQuadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
def polarQuadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 (Real.pi/2)

lemma cells_union : (⋃ c : ℕ × ℕ, cellRectangle c) = quadrant := by
  ext z
  constructor
  · intro hz
    obtain ⟨c,hc⟩ := mem_iUnion.mp hz
    exact ⟨(Nat.cast_nonneg c.1).trans hc.1.1,
      (Nat.cast_nonneg c.2).trans hc.2.1⟩
  · rintro ⟨hx,hy⟩
    exact mem_iUnion.mpr ⟨(⌊z.1⌋₊,⌊z.2⌋₊),
      ⟨⟨Nat.floor_le hx,Nat.lt_floor_add_one z.1⟩,
        ⟨Nat.floor_le hy,Nat.lt_floor_add_one z.2⟩⟩⟩

lemma cells_disjoint : Pairwise (fun c d => Disjoint (cellRectangle c) (cellRectangle d)) := by
  intro c d hcd
  apply Set.disjoint_left.mpr
  intro z hc hd
  exact hcd (rectangle_index_unique hc hd)

theorem sum_cell_lintegrals (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∑' c : ℕ × ℕ, ∫⁻ y : unitInterval × unitInterval, g (coordinateCell c y)) =
      ∫⁻ z in quadrant, g z := by
  simp_rw [(coordinateCell_measurePreserving _).lintegral_comp hg]
  have he := lintegral_iUnion (μ := volume) (s := cellRectangle)
    (fun c => measurableSet_Ico.prod measurableSet_Ico) cells_disjoint g
  rw [cells_union] at he
  exact he.symm

def insertionProb (d : ℝ≥0) (r : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  (orchardLaw d) {ω | InsertionVisible ω (pairToPlane z) r}

lemma measurable_insertionProb (d : ℝ≥0) (r : ℝ) : Measurable (insertionProb d r) := by
  change Measurable ((fun z : Plane × ℝ => (orchardLaw d)
    {ω | InsertionVisible ω z.1 z.2}) ∘ (fun z : ℝ × ℝ => (pairToPlane z,r)))
  exact (measurable_measure_prodMk_right (μ := orchardLaw d)
    measurableSet_insertionVisible).comp
      (pairToPlane_measurePreserving.measurable.prodMk measurable_const)

theorem mecke_quadrant (d : ℝ≥0) (r : ℝ) :
    (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      (d : ℝ≥0∞) * ∫⁻ z in quadrant, insertionProb d r z := by
  rw [global_mecke]
  congr 1
  exact sum_cell_lintegrals (insertionProb d r) (measurable_insertionProb d r)

lemma quadrant_restrict : (volume : Measure (ℝ × ℝ)).restrict quadrant =
    volume.restrict openQuadrant := by
  change (volume.prod volume).restrict (Ici 0 ×ˢ Ici 0) =
    (volume.prod volume).restrict (Ioi 0 ×ˢ Ioi 0)
  rw [← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Ioi_eq_restrict_Ici]

lemma polar_mem_openQuadrant {s θ : ℝ} (hs : 0 < s)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (s * Real.cos θ,s * Real.sin θ) ∈ openQuadrant ↔ θ ∈ Ioo 0 (Real.pi/2) := by
  change (0 < s * Real.cos θ ∧ 0 < s * Real.sin θ) ↔ _
  simp only [mul_pos_iff_of_pos_left hs]
  constructor
  · rintro ⟨hc,hn⟩
    have hpos : 0 < θ := by
      by_contra ht
      have ht' : θ ≤ 0 := le_of_not_gt ht
      rcases lt_or_eq_of_le ht' with hlt | rfl
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt hθ.1).not_gt hn
      · simp at hn
    have hhalf : θ < Real.pi/2 := by
      by_contra ht
      have ht' : Real.pi/2 ≤ θ := le_of_not_gt ht
      rcases lt_or_eq_of_le ht' with hlt | he
      · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hlt
          (by linarith [Real.pi_pos,hθ.2])).not_gt hc
      · rw [← he,Real.cos_pi_div_two] at hc
        exact lt_irrefl _ hc
    exact ⟨hpos,hhalf⟩
  · rintro ⟨h0,h1⟩
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],h1⟩,
      Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])⟩

lemma polarQuadrant_subset : polarQuadrant ⊆ polarCoord.target := by
  rintro ⟨s,θ⟩ ⟨hs,hθ⟩
  exact ⟨hs,by constructor <;> linarith [hθ.1,hθ.2,Real.pi_pos]⟩

/-- Polar coordinates on the first quadrant; boundaries are null, without any
finiteness requirement on the nonnegative integral. -/
theorem quadrant_polar_lintegral (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in quadrant, g z) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (Real.pi/2),
        ENNReal.ofReal s * g (s * Real.cos θ,s * Real.sin θ) := by
  rw [quadrant_restrict]
  have hQ : MeasurableSet openQuadrant := measurableSet_Ioi.prod measurableSet_Ioi
  have hP : MeasurableSet polarQuadrant := measurableSet_Ioi.prod measurableSet_Ioo
  have hp := lintegral_comp_polarCoord_symm (openQuadrant.indicator g)
  rw [lintegral_indicator hQ] at hp
  rw [← hp]
  have he : (∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • openQuadrant.indicator g (polarCoord.symm p)) =
      ∫⁻ p in polarCoord.target,
        polarQuadrant.indicator (fun p => ENNReal.ofReal p.1 * g (polarCoord.symm p)) p := by
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    change ENNReal.ofReal p.1 • openQuadrant.indicator g
      (p.1 * Real.cos p.2,p.1 * Real.sin p.2) = _
    have hm := polar_mem_openQuadrant hp.1 hp.2
    change (p.1 * Real.cos p.2,p.1 * Real.sin p.2) ∈ openQuadrant ↔ _ at hm
    by_cases hθ : p.2 ∈ Ioo 0 (Real.pi/2)
    · have hpol : p ∈ polarQuadrant := ⟨hp.1,hθ⟩
      rw [Set.indicator_of_mem (hm.mpr hθ), Set.indicator_of_mem hpol]
      rfl
    · have hpol : p ∉ polarQuadrant := fun h => hθ h.2
      rw [Set.indicator_of_notMem (fun h => hθ (hm.mp h)), Set.indicator_of_notMem hpol]
      simp
  rw [he,setLIntegral_indicator hP,inter_eq_left.mpr polarQuadrant_subset]
  change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi/2),
    ENNReal.ofReal p.1 * g (p.1 * Real.cos p.2,p.1 * Real.sin p.2)) = _
  change (∫⁻ p, ENNReal.ofReal p.1 * g (p.1 * Real.cos p.2,p.1 * Real.sin p.2)
    ∂(volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi/2))) = _
  rw [← Measure.prod_restrict]
  exact lintegral_prod _ ((measurable_fst.ennreal_ofReal.mul
    (hg.comp (show Measurable (fun p : ℝ × ℝ =>
      (p.1 * Real.cos p.2,p.1 * Real.sin p.2)) from by fun_prop))).aemeasurable)

theorem mecke_polar (d : ℝ≥0) (r : ℝ) :
    (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      (d : ℝ≥0∞) * ∫⁻ s in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (Real.pi/2),
        ENNReal.ofReal s * insertionProb d r (s * Real.cos θ,s * Real.sin θ) := by
  rw [mecke_quadrant,quadrant_polar_lintegral _ (measurable_insertionProb d r)]

/-- Positive radial rescaling, with the Jacobian and the radial weight both explicit. -/
lemma radial_rescale (a : ℝ) (ha : 0 < a) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (ENNReal.ofReal a)^2 * (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * h s) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * h (t/a) := by
  have hm : MeasurePreserving (fun s : ℝ => a*s)
      (ENNReal.ofReal a • volume) volume := by
    refine ⟨by fun_prop,?_⟩
    rw [Measure.map_smul]
    simpa only [abs_of_pos ha] using Real.smul_map_volume_mul_left ha.ne'
  have hp := hm.restrict_preimage (measurableSet_Ioi (a := (0 : ℝ)))
  have hs : (fun s : ℝ => a*s) ⁻¹' Ioi 0 = Ioi 0 := by
    ext s
    simp only [mem_preimage,mem_Ioi,mul_pos_iff_of_pos_left ha]
  rw [hs,Measure.restrict_smul] at hp
  have hf : Measurable (fun t : ℝ => ENNReal.ofReal t * h (t/a)) := by
    exact measurable_id.ennreal_ofReal.mul (hh.comp (by fun_prop))
  have he := hp.lintegral_comp hf
  have harg (s : ℝ) : a*s/a = s := by field_simp [ha.ne']
  rw [lintegral_smul_measure] at he
  simp only [smul_eq_mul] at he
  simp_rw [harg, ENNReal.ofReal_mul ha.le] at he
  simp_rw [mul_assoc] at he
  rw [lintegral_const_mul' (ENNReal.ofReal a) _ ENNReal.ofReal_ne_top] at he
  simpa only [pow_two,mul_assoc] using he

def angularProb (d : ℝ≥0) (r s : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (0 : ℝ) (Real.pi/2),
    insertionProb d r (s * Real.cos θ,s * Real.sin θ)

lemma measurable_angularProb (d : ℝ≥0) (r : ℝ) : Measurable (angularProb d r) := by
  have hm : Measurable (fun z : ℝ × ℝ =>
      insertionProb d r (z.1 * Real.cos z.2,z.1 * Real.sin z.2)) :=
    (measurable_insertionProb d r).comp (by fun_prop)
  exact hm.lintegral_prod_right' (ν := volume.restrict (Ioo 0 (Real.pi/2)))

/-- Scaled Mecke identity in ENNReal.  This is the identity part of H1 before
conversion to Bochner integrals and the normalization 2/pi. -/
theorem mecke_scaled (d : ℝ≥0) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (r^2) * (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      (d : ℝ≥0∞)⁻¹ * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal t * angularProb d r (t/((d:ℝ)*r)) := by
  have hdR : (0 : ℝ) < d := hd
  have hscale := radial_rescale ((d:ℝ)*r) (mul_pos hdR hr)
    (angularProb d r) (measurable_angularProb d r)
  rw [mecke_polar]
  simp_rw [lintegral_const_mul' (ENNReal.ofReal _) _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal (r^2) * ((d : ℝ≥0∞) *
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * angularProb d r s)) = _
  rw [← hscale]
  have hdE : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  have hc : ENNReal.ofReal (r^2) * (d : ℝ≥0∞) =
      (d : ℝ≥0∞)⁻¹ * (ENNReal.ofReal ((d:ℝ)*r))^2 := by
    rw [ENNReal.ofReal_mul d.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_pow hr.le]
    calc
      _ = (d : ℝ≥0∞) * (ENNReal.ofReal r)^2 := by ac_rfl
      _ = ((d : ℝ≥0∞)⁻¹ * d) * ((d : ℝ≥0∞) * (ENNReal.ofReal r)^2) := by
        rw [ENNReal.inv_mul_cancel hdE ENNReal.coe_ne_top,one_mul]
      _ = _ := by simp only [pow_two]; ac_rfl
  rw [← mul_assoc, hc, mul_assoc]

end
end MO334845Polar

namespace MO334845Polar

open OMA.S_mo_334845 MO334845Measurable MO334845Void MeasureTheory Set Real
open scoped ENNReal NNReal BigOperators

noncomputable section

lemma angularProb_ne_top (d : ℝ≥0) (r s : ℝ) : angularProb d r s ≠ ∞ := by
  have hb : angularProb d r s ≤ volume (Ioo (0 : ℝ) (Real.pi/2)) := by
    calc
      _ ≤ ∫⁻ θ in Ioo (0 : ℝ) (Real.pi/2), (1 : ℝ≥0∞) :=
        lintegral_mono fun _ => prob_le_one
      _ = _ := by simp
  exact ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) hb

lemma angularProb_ofReal_integral (d : ℝ≥0) (r s : ℝ) :
    ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) (Real.pi/2),
      insertionProbability (orchardLaw d) !₂[s*Real.cos θ,s*Real.sin θ] r) =
        angularProb d r s := by
  have hm : Measurable (fun θ : ℝ => insertionProb d r (s*Real.cos θ,s*Real.sin θ)) :=
    (measurable_insertionProb d r).comp (by fun_prop)
  change ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) (Real.pi/2),
    (insertionProb d r (s*Real.cos θ,s*Real.sin θ)).toReal) = _
  rw [integral_toReal hm.aemeasurable
    (Filter.Eventually.of_forall fun _ => (prob_le_one.trans_lt ENNReal.one_lt_top))]
  exact ENNReal.ofReal_toReal (angularProb_ne_top d r s)

lemma angularAverage_nonneg (d : ℝ≥0) (r t : ℝ) (ht : 0 ≤ t) :
    0 ≤ angularAverage (orchardLaw d) (d : ℝ) r t := by
  unfold angularAverage
  exact mul_nonneg (mul_nonneg (by positivity) ht)
    (integral_nonneg fun _ => measureReal_nonneg)

lemma ofReal_angularAverage (d : ℝ≥0) (r t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (angularAverage (orchardLaw d) (d : ℝ) r t) =
      ENNReal.ofReal (2/Real.pi) * ENNReal.ofReal t *
        angularProb d r (t/((d : ℝ)*r)) := by
  unfold angularAverage
  rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) ht),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (2/Real.pi : ℝ)),
    angularProb_ofReal_integral]

/-- Exact real-integral form of the Mecke identity.  Integrability is the only
extra premise; it is supplied by the separately proved exponential majorant. -/
theorem mecke_real (d : ℝ≥0) (hd : 0 < d) (r : ℝ) (hr : 0 < r)
    (hF : IntegrableOn (angularAverage (orchardLaw d) (d : ℝ) r) (Ioi 0)) :
    ENNReal.ofReal (r^2) * (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      ENNReal.ofReal ((Real.pi / (2*(d : ℝ))) *
        ∫ t in Ioi 0, angularAverage (orchardLaw d) (d : ℝ) r t) := by
  have hdR : (0 : ℝ) < d := hd
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      angularAverage (orchardLaw d) (d : ℝ) r :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => angularAverage_nonneg d r t ht.le
  have hc : ENNReal.ofReal (Real.pi/(2*(d : ℝ))) * ENNReal.ofReal (2/Real.pi) =
      (d : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi/(2*(d : ℝ)))]
    have he : Real.pi/(2*(d : ℝ))*(2/Real.pi) = (d : ℝ)⁻¹ := by
      field_simp [Real.pi_ne_zero, hdR.ne']
    rw [he, ENNReal.ofReal_inv_of_pos hdR, ENNReal.ofReal_coe_nnreal]
  rw [mecke_scaled d hd r hr, ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi/(2*(d : ℝ))),
    ofReal_integral_eq_lintegral_ofReal hF hnonneg]
  have he : (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (angularAverage (orchardLaw d) (d : ℝ) r t)) =
      ENNReal.ofReal (2/Real.pi) * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal t * angularProb d r (t/((d : ℝ)*r)) := by
    calc
      _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2/Real.pi) *
          (ENNReal.ofReal t * angularProb d r (t/((d : ℝ)*r))) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change ENNReal.ofReal (angularAverage (orchardLaw d) (d : ℝ) r t) = _
        rw [ofReal_angularAverage d r t ht.le, mul_assoc]
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [he, ← mul_assoc, hc]

end
end MO334845Polar


/-! Private blocking geometry for MO334845, with exact Euclidean distances.
The elementary witness uses the same horizontal coordinate as the blocking center.
No trigonometric approximation or visibility probability is assumed. -/
namespace MO334845BlockingRectangle

open OMA.S_mo_334845 Set MeasureTheory
open scoped ENNReal NNReal

lemma norm_vertical (b : ℝ) : ‖(!₂[0,b] : Plane)‖ = |b| := by
  have hs := EuclideanSpace.real_norm_sq_eq (!₂[0,b] : Plane)
  simp [Fin.sum_univ_two] at hs
  nlinarith [norm_nonneg (!₂[0,b] : Plane), abs_nonneg b, sq_abs b]

/-- A blocker in the central rectangle intersects every segment to the unit disk. -/
theorem horizontal_blocking_parameter (s v w : ℝ) (hs : 12 ≤ s)
    (hv : s/6 ≤ v ∧ v ≤ s/3) (hw : |w| ≤ 1/3)
    (p : Plane) (hp : dist p (!₂[s,0] : Plane) ≤ 1) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ dist (τ • p) (!₂[v,w] : Plane) < 1 := by
  have hpx : |p 0 - s| ≤ 1 := by
    have h := (PiLp.norm_apply_le (p - (!₂[s,0] : Plane)) 0).trans
      (show ‖p - (!₂[s,0] : Plane)‖ ≤ 1 by simpa only [dist_eq_norm] using hp)
    simpa using h
  have hpy : |p 1| ≤ 1 := by
    have h := (PiLp.norm_apply_le (p - (!₂[s,0] : Plane)) 1).trans
      (show ‖p - (!₂[s,0] : Plane)‖ ≤ 1 by simpa only [dist_eq_norm] using hp)
    simpa using h
  have hp0 : 0 < p 0 := by linarith [(abs_le.mp hpx).1]
  have hv0 : 0 ≤ v := by linarith [hv.1]
  let τ : ℝ := v / p 0
  have hτ0 : 0 ≤ τ := div_nonneg hv0 hp0.le
  have hτhalf : τ ≤ 1/2 := by
    apply (div_le_iff₀ hp0).mpr
    linarith [hv.2, (abs_le.mp hpx).1]
  have hprod : |τ * p 1| ≤ τ := by
    rw [abs_mul, abs_of_nonneg hτ0]
    simpa using mul_le_mul_of_nonneg_left hpy hτ0
  have hb : |τ * p 1 - w| ≤ 5/6 := by
    have ht := abs_sub_le (τ * p 1) 0 w
    simp only [sub_zero, zero_sub, abs_neg] at ht
    linarith
  have he : τ • p - (!₂[v,w] : Plane) = (!₂[0,τ * p 1 - w] : Plane) := by
    ext i
    fin_cases i
    · simp [τ, div_mul_cancel₀ v hp0.ne']
    · simp
  refine ⟨τ,hτ0,by linarith,?_⟩
  rw [dist_eq_norm,he,norm_vertical]
  linarith

theorem horizontal_blocking_segment (s v w : ℝ) (hs : 12 ≤ s)
    (hv : s/6 ≤ v ∧ v ≤ s/3) (hw : |w| ≤ 1/3)
    (p : Plane) (hp : dist p (!₂[s,0] : Plane) ≤ 1) :
    ∃ q ∈ segment ℝ (0 : Plane) p, dist q (!₂[v,w] : Plane) < 1 := by
  obtain ⟨τ,hτ0,hτ1,hτ⟩ := horizontal_blocking_parameter s v w hs hv hw p hp
  refine ⟨τ • p,?_,hτ⟩
  rw [segment_eq_image]
  exact ⟨τ,⟨hτ0,hτ1⟩,by simp⟩

def rotate (c d : ℝ) (p : Plane) : Plane :=
  !₂[c*p 0-d*p 1, d*p 0+c*p 1]

noncomputable def rotation (c d : ℝ) (hunit : c^2+d^2=1) : Plane ≃ₗᵢ[ℝ] Plane where
  toLinearEquiv :=
    { toFun := rotate c d
      invFun := rotate c (-d)
      left_inv := by
        intro p
        ext i
        fin_cases i <;> simp [rotate]
        · linear_combination p 0 * hunit
        · linear_combination p 1 * hunit
      right_inv := by
        intro p
        ext i
        fin_cases i <;> simp [rotate]
        · linear_combination p 0 * hunit
        · linear_combination p 1 * hunit
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> simp [rotate] <;> ring
      map_smul' := by
        intro a p
        ext i
        fin_cases i <;> simp [rotate] <;> ring }
  norm_map' := by
    intro p
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    calc
      (c*p 0-d*p 1)^2+(d*p 0+c*p 1)^2 = (c^2+d^2)*((p 0)^2+(p 1)^2) := by ring
      _ = _ := by rw [hunit,one_mul]

theorem rotated_blocking_segment (R : Plane ≃ₗᵢ[ℝ] Plane) (s v w : ℝ)
    (hs : 12 ≤ s) (hv : s/6 ≤ v ∧ v ≤ s/3) (hw : |w| ≤ 1/3)
    (p : Plane) (hp : dist p (R (!₂[s,0] : Plane)) ≤ 1) :
    ∃ q ∈ segment ℝ (0 : Plane) p, dist q (R (!₂[v,w] : Plane)) < 1 := by
  have hp' : dist (R.symm p) (!₂[s,0] : Plane) ≤ 1 := by
    calc
      dist (R.symm p) (!₂[s,0] : Plane) = dist p (R (!₂[s,0] : Plane)) := by
        simpa using R.symm.isometry.dist_eq p (R (!₂[s,0] : Plane))
      _ ≤ 1 := hp
  obtain ⟨τ,hτ0,hτ1,hτ⟩ := horizontal_blocking_parameter s v w hs hv hw (R.symm p) hp'
  refine ⟨τ • p,?_,?_⟩
  · rw [segment_eq_image]
    exact ⟨τ,⟨hτ0,hτ1⟩,by simp⟩
  · have h := R.isometry.dist_eq (τ • R.symm p) (!₂[v,w] : Plane)
    simpa only [map_smul,R.apply_symm_apply] using h.trans_lt hτ

end MO334845BlockingRectangle


namespace MO334845BlockingRectangle

open OMA.S_mo_334845 Set MeasureTheory
open scoped ENNReal NNReal

def baseRectangle (s : ℝ) (upper : Bool) : Set Plane :=
  (fun p : Plane => (p 0,p 1)) ⁻¹'
    (Icc (s/6) (s/3) ×ˢ if upper then Icc 0 (1/3) else Icc (-1/3) 0)

def rotatedRectangle (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ) (upper : Bool) : Set Plane :=
  R.symm ⁻¹' baseRectangle s upper

lemma measurableSet_baseRectangle (s : ℝ) (upper : Bool) : MeasurableSet (baseRectangle s upper) := by
  unfold baseRectangle
  split_ifs <;> exact (measurableSet_Icc.prod measurableSet_Icc).preimage (by fun_prop)

lemma measurableSet_rotatedRectangle (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ) (upper : Bool) :
    MeasurableSet (rotatedRectangle R s upper) :=
  (measurableSet_baseRectangle s upper).preimage R.symm.continuous.measurable

lemma planeToPair_measurePreserving : MeasurePreserving (fun p : Plane => (p 0,p 1)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma volume_baseRectangle (s : ℝ) (hs : 0 ≤ s) (upper : Bool) :
    volume (baseRectangle s upper) = ENNReal.ofReal (s/18) := by
  have hw : 0 ≤ s/3-s/6 := by linarith
  unfold baseRectangle
  split_ifs
  all_goals
    rw [planeToPair_measurePreserving.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
    change (volume : Measure ℝ).prod volume (_ ×ˢ _) = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul hw]
    congr 1
    ring

theorem volume_rotatedRectangle (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ) (hs : 0 ≤ s) (upper : Bool) :
    volume (rotatedRectangle R s upper) = ENNReal.ofReal (s/18) := by
  rw [rotatedRectangle, R.symm.measurePreserving.measure_preimage
    (measurableSet_baseRectangle s upper).nullMeasurableSet, volume_baseRectangle s hs]

lemma upper_rectangle_nonnegative (c d s : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hdc : d ≤ c) (hs : 12 ≤ s) {p : Plane} (hp : p ∈ baseRectangle s true) :
    0 ≤ rotate c d p 0 ∧ 0 ≤ rotate c d p 1 := by
  change (s/6 ≤ p 0 ∧ p 0 ≤ s/3) ∧ (0 ≤ p 1 ∧ p 1 ≤ 1/3) at hp
  have hv : 0 ≤ p 0 := by linarith [hp.1.1]
  have hm : 0 ≤ p 0-p 1 := by linarith [hp.1.1,hp.2.2]
  change 0 ≤ c*p 0-d*p 1 ∧ 0 ≤ d*p 0+c*p 1
  constructor
  · nlinarith [mul_nonneg hc hm, mul_nonneg (sub_nonneg.mpr hdc) hp.2.1]
  · exact add_nonneg (mul_nonneg hd hv) (mul_nonneg hc hp.2.1)

lemma lower_rectangle_nonnegative (c d s : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c ≤ d) (hs : 12 ≤ s) {p : Plane} (hp : p ∈ baseRectangle s false) :
    0 ≤ rotate c d p 0 ∧ 0 ≤ rotate c d p 1 := by
  change (s/6 ≤ p 0 ∧ p 0 ≤ s/3) ∧ (-1/3 ≤ p 1 ∧ p 1 ≤ 0) at hp
  have hv : 0 ≤ p 0 := by linarith [hp.1.1]
  have hm : 0 ≤ p 0+p 1 := by linarith [hp.1.1,hp.2.1]
  change 0 ≤ c*p 0-d*p 1 ∧ 0 ≤ d*p 0+c*p 1
  constructor
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hd hp.2.2).trans (mul_nonneg hc hv))
  · nlinarith [mul_nonneg hd hm, mul_nonneg (sub_nonneg.mpr hcd) (neg_nonneg.mpr hp.2.2)]

theorem rotatedRectangle_subset_quadrant (c d s : ℝ) (hunit : c^2+d^2=1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 12 ≤ s) :
    rotatedRectangle (rotation c d hunit) s (decide (d ≤ c)) ⊆
      {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1} := by
  intro z hz
  let R := rotation c d hunit
  by_cases hdc : d ≤ c
  · have hp : R.symm z ∈ baseRectangle s true := by simpa [rotatedRectangle,hdc,R] using hz
    have h := upper_rectangle_nonnegative c d s hc hd hdc hs hp
    change 0 ≤ (R (R.symm z)) 0 ∧ 0 ≤ (R (R.symm z)) 1 at h
    simpa using h
  · have hp : R.symm z ∈ baseRectangle s false := by simpa [rotatedRectangle,hdc,R] using hz
    have h := lower_rectangle_nonnegative c d s hc hd (le_of_not_ge hdc) hs hp
    change 0 ≤ (R (R.symm z)) 0 ∧ 0 ≤ (R (R.symm z)) 1 at h
    simpa using h

theorem every_point_blocks (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ) (hs : 12 ≤ s)
    (upper : Bool) {z : Plane} (hz : z ∈ rotatedRectangle R s upper)
    (p : Plane) (hp : dist p (R (!₂[s,0] : Plane)) ≤ 1) :
    ∃ q ∈ segment ℝ (0 : Plane) p, dist q z < 1 := by
  have hbase : R.symm z ∈ baseRectangle s upper := hz
  have hv : s/6 ≤ R.symm z 0 ∧ R.symm z 0 ≤ s/3 := hbase.1
  have hw : |R.symm z 1| ≤ 1/3 := by
    cases upper
    · have h : -1/3 ≤ R.symm z 1 ∧ R.symm z 1 ≤ 0 := hbase.2
      exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    · have h : 0 ≤ R.symm z 1 ∧ R.symm z 1 ≤ 1/3 := hbase.2
      exact abs_le.mpr ⟨by linarith [h.1],h.2⟩
  have he : (!₂[R.symm z 0,R.symm z 1] : Plane) = R.symm z := by
    ext i
    fin_cases i <;> simp
  simpa only [he,R.apply_symm_apply] using
    rotated_blocking_segment R s (R.symm z 0) (R.symm z 1) hs hv hw p hp

/-- A measurable rectangle of area s/18 inside the quadrant blocks every
segment from the origin to any point of the closed unit target disk. -/
theorem exists_blocking_rectangle (c d s : ℝ) (hunit : c^2+d^2=1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 12 ≤ s) :
    ∃ B : Set Plane, MeasurableSet B ∧
      B ⊆ {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1} ∧
      volume B = ENNReal.ofReal (s/18) ∧
      ∀ z ∈ B, ∀ p : Plane, dist p (!₂[s*c,s*d] : Plane) ≤ 1 →
        ∃ q ∈ segment ℝ (0 : Plane) p, dist q z < 1 := by
  let R := rotation c d hunit
  refine ⟨rotatedRectangle R s (decide (d ≤ c)),
    measurableSet_rotatedRectangle R s _,
    rotatedRectangle_subset_quadrant c d s hunit hc hd hs,
    volume_rotatedRectangle R s (by linarith) _, ?_⟩
  intro z hz p hp
  have he : R (!₂[s,0] : Plane) = (!₂[s*c,s*d] : Plane) := by
    ext i
    fin_cases i <;> simp [R,rotation,rotate,mul_comm]
  exact every_point_blocks R s hs _ hz p (he ▸ hp)

lemma rotatedRectangle_coordinate_bound (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ)
    (hs : 12 ≤ s) (upper : Bool) {z : Plane} (hz : z ∈ rotatedRectangle R s upper)
    (i : Fin 2) : |z i| ≤ s/3+1/3 := by
  have hb : R.symm z ∈ baseRectangle s upper := hz
  have hv : s/6 ≤ R.symm z 0 ∧ R.symm z 0 ≤ s/3 := hb.1
  have hv0 : 0 ≤ R.symm z 0 := by linarith [hv.1]
  have hw : |R.symm z 1| ≤ 1/3 := by
    cases upper
    · have h : -1/3 ≤ R.symm z 1 ∧ R.symm z 1 ≤ 0 := hb.2
      exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    · have h : 0 ≤ R.symm z 1 ∧ R.symm z 1 ≤ 1/3 := hb.2
      exact abs_le.mpr ⟨by linarith [h.1],h.2⟩
  have hsq := EuclideanSpace.real_norm_sq_eq (R.symm z)
  simp only [Fin.sum_univ_two] at hsq
  have hn : ‖R.symm z‖ ≤ R.symm z 0 + |R.symm z 1| := by
    nlinarith [norm_nonneg (R.symm z), abs_nonneg (R.symm z 1),
      sq_abs (R.symm z 1), mul_nonneg hv0 (abs_nonneg (R.symm z 1))]
  have hzNorm : ‖z‖ ≤ s/3+1/3 := by
    rw [← R.symm.norm_map z]
    linarith [hv.2]
  have hcoord : |z i| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  exact hcoord.trans hzNorm

/-- The same witness with an explicit finite quadrant box, ready for the void law. -/
theorem exists_blocking_rectangle_bounded (c d s : ℝ) (hunit : c^2+d^2=1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 12 ≤ s) :
    ∃ (M : ℕ) (B : Set Plane), MeasurableSet B ∧
      (∀ z ∈ B, (0 ≤ z 0 ∧ z 0 ≤ M) ∧ (0 ≤ z 1 ∧ z 1 ≤ M)) ∧
      volume B = ENNReal.ofReal (s/18) ∧
      ∀ z ∈ B, ∀ p : Plane, dist p (!₂[s*c,s*d] : Plane) ≤ 1 →
        ∃ q ∈ segment ℝ (0 : Plane) p, dist q z < 1 := by
  let R := rotation c d hunit
  let B := rotatedRectangle R s (decide (d ≤ c))
  let M : ℕ := ⌈s/3+1/3⌉₊
  refine ⟨M,B,measurableSet_rotatedRectangle R s _,?_,
    volume_rotatedRectangle R s (by linarith) _,?_⟩
  · intro z hz
    have hq := rotatedRectangle_subset_quadrant c d s hunit hc hd hs hz
    have h0 := rotatedRectangle_coordinate_bound R s hs _ hz 0
    have h1 := rotatedRectangle_coordinate_bound R s hs _ hz 1
    have hM : s/3+1/3 ≤ (M : ℝ) := Nat.le_ceil _
    exact ⟨⟨hq.1,(le_abs_self _).trans (h0.trans hM)⟩,
      ⟨hq.2,(le_abs_self _).trans (h1.trans hM)⟩⟩
  · intro z hz p hp
    have he : R (!₂[s,0] : Plane) = (!₂[s*c,s*d] : Plane) := by
      ext i
      fin_cases i <;> simp [R,rotation,rotate,mul_comm]
    exact every_point_blocks R s hs _ hz p (he ▸ hp)

end MO334845BlockingRectangle

namespace MO334845BlockingRectangle

open OMA.S_mo_334845 MO334845Measurable MO334845Void MeasureTheory Set
open scoped ENNReal NNReal Pointwise

/-- Positive dilations preserve the blocking geometry and multiply its area by r². -/
theorem exists_blocking_rectangle_radius (c d s r : ℝ) (hunit : c^2+d^2=1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 < r) (hs : 12*r ≤ s) :
    ∃ (M : ℕ) (B : Set Plane), MeasurableSet B ∧
      (∀ z ∈ B, (0 ≤ z 0 ∧ z 0 ≤ M) ∧ (0 ≤ z 1 ∧ z 1 ≤ M)) ∧
      volume B = ENNReal.ofReal (r*s/18) ∧
      ∀ z ∈ B, ∀ p : Plane, dist p (!₂[s*c,s*d] : Plane) ≤ r →
        ∃ q ∈ segment ℝ (0 : Plane) p, dist q z < r := by
  have hs' : 12 ≤ s/r := (le_div_iff₀ hr).mpr hs
  obtain ⟨M,B,hB,hbox,harea,hblocks⟩ :=
    exists_blocking_rectangle_bounded c d (s/r) hunit hc hd hs'
  let M' : ℕ := ⌈r*(M:ℝ)⌉₊
  refine ⟨M',r • B,hB.const_smul_of_ne_zero hr.ne',?_,?_,?_⟩
  · rintro z ⟨w,hw,rfl⟩
    have hh := hbox w hw
    have hM : r*(M:ℝ) ≤ (M':ℝ) := Nat.le_ceil _
    exact ⟨⟨mul_nonneg hr.le hh.1.1,(mul_le_mul_of_nonneg_left hh.1.2 hr.le).trans hM⟩,
      ⟨mul_nonneg hr.le hh.2.1,(mul_le_mul_of_nonneg_left hh.2.2 hr.le).trans hM⟩⟩
  · rw [Measure.addHaar_smul_of_nonneg volume hr.le, harea]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    field_simp [hr.ne']
  · rintro z ⟨w,hw,rfl⟩ p hp
    have htarget : r⁻¹ • (!₂[s*c,s*d] : Plane) = (!₂[(s/r)*c,(s/r)*d] : Plane) := by
      ext i
      fin_cases i <;> simp [div_eq_mul_inv] <;> ring
    have hp' : dist (r⁻¹ • p) (!₂[(s/r)*c,(s/r)*d] : Plane) ≤ 1 := by
      rw [← htarget,dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
      calc
        r⁻¹ * dist p (!₂[s*c,s*d] : Plane) ≤ r⁻¹*r :=
          mul_le_mul_of_nonneg_left hp (inv_pos.mpr hr).le
        _ = 1 := inv_mul_cancel₀ hr.ne'
    obtain ⟨q,hq,hclose⟩ := hblocks w hw (r⁻¹ • p) hp'
    refine ⟨r • q,?_,?_⟩
    · rw [segment_eq_image] at hq ⊢
      obtain ⟨τ,hτ,rfl⟩ := hq
      refine ⟨τ,hτ,?_⟩
      simp only [smul_zero,zero_add,smul_smul]
      congr 1
      field_simp [hr.ne']
    · rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hr]
      simpa using mul_lt_mul_of_pos_left hclose hr

theorem insertion_probability_radius_le_exp (intensity : ℝ≥0) (c d s r : ℝ)
    (hunit : c^2+d^2=1) (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 < r)
    (hs : 12*r ≤ s) :
    orchardLaw intensity {ω | InsertionVisible ω (!₂[s*c,s*d] : Plane) r} ≤
      ENNReal.ofReal (Real.exp (-(intensity : ℝ)*r*s/18)) := by
  obtain ⟨M,B,hB,hbox,harea,hblocks⟩ :=
    exists_blocking_rectangle_radius c d s r hunit hc hd hr hs
  have hsub : {ω | InsertionVisible ω (!₂[s*c,s*d] : Plane) r} ⊆
      {ω | OrchardAvoids B ω} := by
    intro ω hω i hi hz
    obtain ⟨p,hp,_,hclear⟩ := hω
    obtain ⟨q,hq,hclose⟩ := hblocks (OMA.S_mo_334845.center ω i) hz p hp.le
    exact hclose.not_ge (hclear i hi q hq)
  have hareaReal : (volume : Measure Plane).real B = r*s/18 := by
    have hh := congrArg ENNReal.toReal harea
    have hs0 : 0 ≤ s := by linarith
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ r*s/18)] using hh
  calc
    _ ≤ orchardLaw intensity {ω | OrchardAvoids B ω} := measure_mono hsub
    _ = _ := by
      rw [orchard_void_probability_area intensity B hB M hbox,hareaReal]
      congr 2
      ring

theorem insertion_probability_radius_real_le_exp (intensity : ℝ≥0) (c d s r : ℝ)
    (hunit : c^2+d^2=1) (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 < r)
    (hs : 12*r ≤ s) :
    (orchardLaw intensity).real {ω | InsertionVisible ω (!₂[s*c,s*d] : Plane) r} ≤
      Real.exp (-(intensity : ℝ)*r*s/18) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (insertion_probability_radius_le_exp intensity c d s r hunit hc hd hr hs)
  simpa only [measureReal_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h

end MO334845BlockingRectangle

namespace MO334845Domination

open OMA.S_mo_334845 MO334845Measurable MO334845BlockingRectangle
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

lemma insertion_probability_scaled_bound (intensity : ℝ≥0) (hd : 0 < intensity)
    (r t θ : ℝ) (hr : 0 < r) (ht : 0 < t)
    (hsmall : (intensity:ℝ)*r^2 ≤ 1) (hθ : θ ∈ Ioo 0 (Real.pi/2)) :
    insertionProbability (orchardLaw intensity)
      (!₂[(t/((intensity:ℝ)*r))*Real.cos θ,
        (t/((intensity:ℝ)*r))*Real.sin θ] : Plane) r ≤
      3*Real.exp (-(1/18:ℝ)*t) := by
  have hd' : (0:ℝ) < intensity := by exact_mod_cast hd
  have hunit : Real.cos θ^2+Real.sin θ^2=1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos,hθ.1],hθ.2.le⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc
    ⟨hθ.1.le,by linarith [Real.pi_pos,hθ.2]⟩
  by_cases hfar : 12*r ≤ t/((intensity:ℝ)*r)
  · have hb := insertion_probability_radius_real_le_exp intensity
      (Real.cos θ) (Real.sin θ) (t/((intensity:ℝ)*r)) r hunit hc hs hr hfar
    have he : -(intensity:ℝ)*r*(t/((intensity:ℝ)*r))/18 = -(1/18:ℝ)*t := by
      field_simp [hd'.ne',hr.ne']
    rw [he] at hb
    exact hb.trans (by nlinarith [Real.exp_pos (-(1/18:ℝ)*t)])
  · have ht12 : t < 12 := by
      have hh := (div_lt_iff₀ (mul_pos hd' hr)).mp (lt_of_not_ge hfar)
      nlinarith
    have he := Real.add_one_le_exp (-(1/18:ℝ)*t)
    have hp : insertionProbability (orchardLaw intensity)
        (!₂[(t/((intensity:ℝ)*r))*Real.cos θ,
          (t/((intensity:ℝ)*r))*Real.sin θ] : Plane) r ≤ 1 :=
      measureReal_le_one
    linarith

lemma angularAverage_nonneg (intensity : ℝ≥0) (r t : ℝ) (ht : 0 ≤ t) :
    0 ≤ angularAverage (orchardLaw intensity) intensity r t := by
  unfold angularAverage
  apply mul_nonneg (mul_nonneg (by positivity) ht)
  exact integral_nonneg fun _ => measureReal_nonneg

lemma angular_probability_integrable (intensity : ℝ≥0) (r t : ℝ) :
    IntegrableOn (fun θ : ℝ => insertionProbability (orchardLaw intensity)
      (!₂[(t/((intensity:ℝ)*r))*Real.cos θ,
        (t/((intensity:ℝ)*r))*Real.sin θ] : Plane) r) (Ioo 0 (Real.pi/2)) := by
  have hm : Measurable (fun θ : ℝ =>
      ((!₂[(t/((intensity:ℝ)*r))*Real.cos θ,
        (t/((intensity:ℝ)*r))*Real.sin θ] : Plane), r)) := by fun_prop
  apply (integrableOn_const (C := (1:ℝ)) (by simp [Real.volume_Ioo])).mono'
    ((measurable_insertionProbability (orchardLaw intensity)).comp hm).aestronglyMeasurable
  exact ae_of_all _ fun θ => by
    simp only [Function.comp_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ insertionProbability _ _ _ from measureReal_nonneg)]
    exact measureReal_le_one

theorem angularAverage_domination (intensity : ℝ≥0) (hd : 0 < intensity)
    (r : ℝ) (hr : 0 < r) (hsmall : (intensity:ℝ)*r^2 ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    ‖angularAverage (orchardLaw intensity) intensity r t‖ ≤
      3*(t*Real.exp (-(1/18:ℝ)*t)) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (angularAverage_nonneg intensity r t ht.le)]
  have hb := setIntegral_mono_on (angular_probability_integrable intensity r t)
    (integrableOn_const (C := 3*Real.exp (-(1/18:ℝ)*t))
      (by simp [Real.volume_Ioo])) measurableSet_Ioo
    (fun θ hθ => insertion_probability_scaled_bound intensity hd r t θ hr ht hsmall hθ)
  have hi : (∫ θ : ℝ in Ioo 0 (Real.pi/2),
      (3*Real.exp (-(1/18:ℝ)*t))) =
      (Real.pi/2)*(3*Real.exp (-(1/18:ℝ)*t)) := by
    rw [setIntegral_const,Real.volume_real_Ioo_of_le (by positivity)]
    simp
  rw [hi] at hb
  unfold angularAverage
  calc
    _ ≤ ((2/Real.pi)*t)*((Real.pi/2)*(3*Real.exp (-(1/18:ℝ)*t))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      field_simp

theorem eventually_angularAverage_domination (intensity : ℝ≥0) (hd : 0 < intensity) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (angularAverage (orchardLaw intensity) intensity r)
        (volume.restrict (Ioi 0)) ∧
      ∀ t : ℝ, 0 < t → ‖angularAverage (orchardLaw intensity) intensity r t‖ ≤
        3*(t*Real.exp (-(1/18:ℝ)*t)) := by
  have hlim : Tendsto (fun r : ℝ => (intensity:ℝ)*r^2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ => (intensity:ℝ)*r^2) := by fun_prop
    simpa using (hcont.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, (intensity:ℝ)*r^2 < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [self_mem_nhdsWithin,hsmall] with r hr hs
  exact ⟨aestronglyMeasurable_orchard_angularAverage intensity r,
    angularAverage_domination intensity hd r hr hs.le⟩

theorem integrable_majorant :
    IntegrableOn (fun t : ℝ => 3*(t*Real.exp (-(1/18:ℝ)*t))) (Ioi 0) := by
  have hh := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1:ℝ)) (p := 1)
    (by norm_num) (by norm_num) (by norm_num : 0 < (1/18:ℝ))
  simpa only [IntegrableOn,Real.rpow_one,Pi.mul_apply,Pi.ofNat_apply] using hh.const_mul (3:ℝ)

theorem eventually_angularAverage_integrable_domination (intensity : ℝ≥0)
    (hd : 0 < intensity) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      IntegrableOn (angularAverage (orchardLaw intensity) intensity r) (Ioi 0) ∧
      AEStronglyMeasurable (angularAverage (orchardLaw intensity) intensity r)
        (volume.restrict (Ioi 0)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi 0),
        ‖angularAverage (orchardLaw intensity) intensity r t‖ ≤
          3*(t*Real.exp (-(1/18:ℝ)*t)) := by
  filter_upwards [eventually_angularAverage_domination intensity hd] with r hr
  have hb := (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun t ht => hr.2 t ht
  exact ⟨integrable_majorant.mono' hr.1 hb,hr.1,hb⟩

end MO334845Domination

open OMA.S_mo_334845 MO334845Measurable MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

theorem MO334845H1Private.solution : OMA.R_mo_334845_R1.H1 := by
  intro d hd
  change ∀ᶠ r : ℝ in 𝓝[>] 0,
    (ENNReal.ofReal (r^2) * (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      ENNReal.ofReal ((Real.pi / (2*(d : ℝ))) *
        ∫ t in Ioi 0, angularAverage (orchardLaw d) (d : ℝ) r t)) ∧
    AEStronglyMeasurable (angularAverage (orchardLaw d) (d : ℝ) r)
      (volume.restrict (Ioi 0)) ∧
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      ‖angularAverage (orchardLaw d) (d : ℝ) r t‖ ≤
        3*(t*Real.exp (-(1/18:ℝ)*t))
  filter_upwards [self_mem_nhdsWithin,
    MO334845Domination.eventually_angularAverage_integrable_domination d hd] with r hr hdom
  exact ⟨MO334845Polar.mecke_real d hd r hr hdom.1,hdom.2⟩

namespace MO334845RayGeometry

noncomputable section

open OMA.S_mo_334845 MO334845Measurable Set

/-- Open tube of obstacle centres forbidden by the segment from the origin to y. -/
def tube (y : Plane) (r : ℝ) : Set Plane :=
  {c | ∃ t ∈ Icc (0 : ℝ) 1, dist (t • y) c < r}

def RayClear (ω : Orchard) (y : Plane) (r : ℝ) : Prop :=
  ∀ i, IsTree ω i → ∀ t ∈ Icc (0 : ℝ) 1, r ≤ dist (t • y) (center ω i)

theorem rayClear_iff_no_centres (ω : Orchard) (y : Plane) (r : ℝ) :
    RayClear ω y r ↔ ∀ i, IsTree ω i → center ω i ∉ tube y r := by
  simp only [RayClear,tube,Set.mem_ofPred_eq,not_exists,not_and,not_lt]

theorem isOpen_tube (y : Plane) (r : ℝ) : IsOpen (tube y r) := by
  have he : tube y r = ⋃ t ∈ Icc (0 : ℝ) 1, Metric.ball (t • y) r := by
    ext c
    simp [tube,dist_comm]
  rw [he]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

theorem tube_subset_ball (y : Plane) (r : ℝ) :
    tube y r ⊆ Metric.ball 0 (‖y‖+r) := by
  intro c ⟨t,ht,hc⟩
  rw [Metric.mem_ball,dist_zero_right]
  have hn : ‖t • y‖ ≤ ‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    nlinarith [norm_nonneg y,ht.2]
  have htri := dist_triangle c (t • y) 0
  rw [dist_zero_right,dist_zero_right,dist_comm c (t • y)] at htri
  linarith

theorem isBounded_tube (y : Plane) (r : ℝ) : Bornology.IsBounded (tube y r) :=
  Metric.isBounded_ball.subset (tube_subset_ball y r)

/-- First contact along a segment entering a closed target ball. The segment ending
at the first contact enters no point of the target's open ball. -/
theorem first_contact {x y : Plane} {r : ℝ}
    (hout : r < dist (0 : Plane) x) (hin : dist y x ≤ r) :
    ∃ u ∈ Icc (0 : ℝ) 1, dist (u • y) x = r ∧
      ∀ t ∈ Icc (0 : ℝ) 1, r ≤ dist (t • (u • y)) x := by
  let f : ℝ → ℝ := fun u => dist (u • y) x
  have hf : Continuous f := by fun_prop
  let S : Set ℝ := Icc 0 1 ∩ {u | f u ≤ r}
  have hS : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  have hSne : S.Nonempty := ⟨1,by simpa [S,f] using hin⟩
  obtain ⟨u,hu,hmin⟩ := hS.exists_isMinOn hSne continuousOn_id
  have hu01 : u ∈ Icc (0 : ℝ) 1 := hu.1
  have hf0 : r < f 0 := by simpa [f] using hout
  have hueq : f u = r := by
    rcases lt_or_eq_of_le (show f u ≤ r from hu.2) with hlt | heq
    · obtain ⟨v,hv,hfv⟩ :=
        intermediate_value_Ioo' hu01.1 hf.continuousOn ⟨hlt,hf0⟩
      have hvS : v ∈ S := ⟨⟨hv.1.le,hv.2.le.trans hu01.2⟩,hfv.le⟩
      have hminv : u ≤ v := hmin hvS
      exact False.elim (not_lt_of_ge hminv hv.2)
    · exact heq
  refine ⟨u,hu01,hueq,?_⟩
  intro t ht
  rw [smul_smul]
  change r ≤ f (t*u)
  by_contra hbad
  have hbad' : f (t*u) < r := lt_of_not_ge hbad
  have htu0 : 0 ≤ t*u := mul_nonneg ht.1 hu01.1
  have htu : t*u ≤ u := by nlinarith [hu01.1,ht.2]
  obtain ⟨v,hv,hfv⟩ :=
    intermediate_value_Ioo' htu0 hf.continuousOn ⟨hbad',hf0⟩
  have hvS : v ∈ S := ⟨⟨hv.1.le,(hv.2.le.trans htu).trans hu01.2⟩,hfv.le⟩
  have hminv : u ≤ v := hmin hvS
  exact not_lt_of_ge hminv (hv.2.trans_le htu)

/-- A clear segment reaching the target closed disk gives exact insertion visibility.
The target's own disk is handled by first_contact, not discarded. -/
theorem rayClear_implies_visible (ω : Orchard) {x y : Plane} {r : ℝ}
    (hout : r < dist (0 : Plane) x) (hin : dist y x ≤ r)
    (hclear : RayClear ω y r) : InsertionVisible ω x r := by
  obtain ⟨u,hu,hcontact,hself⟩ := first_contact hout hin
  refine ⟨u • y,hcontact,?_,?_⟩
  · exact (forall_segment_iff _ _ _).mpr fun t => hself t t.property
  · intro i hi
    apply (forall_segment_iff _ _ _).mpr
    intro t
    rw [smul_smul]
    apply hclear i hi (t*u)
    constructor
    · exact mul_nonneg t.property.1 hu.1
    · nlinarith [t.property.1,t.property.2,hu.1,hu.2]

/-- Moving a truncated endpoint by at most δ only requires reducing the obstacle
radius by δ. This estimate is rotation invariant and holds for every orchard. -/
theorem rayClear_perturb (ω : Orchard) {p y : Plane} {r δ u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hclose : dist y (u • p) ≤ δ)
    (hclear : RayClear ω p r) : RayClear ω y (r-δ) := by
  intro i hi t ht
  have hprod : t*u ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg ht.1 hu.1
    · nlinarith [ht.1,ht.2,hu.1,hu.2]
  have horig := hclear i hi (t*u) hprod
  rw [← smul_smul] at horig
  have hδ : 0 ≤ δ := dist_nonneg.trans hclose
  have hdist : dist (t • (u • p)) (t • y) ≤ δ := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,
      ← dist_eq_norm,dist_comm]
    nlinarith [ht.2,dist_nonneg (x := y) (y := u • p)]
  have htri := dist_triangle (t • (u • p)) (t • y) (center ω i)
  linarith

theorem visible_implies_perturbed_ray (ω : Orchard) {x : Plane} {r : ℝ}
    (hvis : InsertionVisible ω x r) :
    ∃ p : Plane, dist p x = r ∧ ∀ {y : Plane} {u δ : ℝ},
      u ∈ Icc (0 : ℝ) 1 → dist y (u • p) ≤ δ → RayClear ω y (r-δ) := by
  obtain ⟨p,hp,_,hothers⟩ := hvis
  refine ⟨p,hp,?_⟩
  intro y u δ hu hδ
  apply rayClear_perturb ω hu hδ
  intro i hi t ht
  exact (forall_segment_iff _ _ _).mp (hothers i hi) ⟨t,ht⟩

def gridHeight (r : ℝ) (m j : ℕ) : ℝ := -r + 2*r*j/m

def gridEnd (s r : ℝ) (m j : ℕ) : Plane := !₂[s,gridHeight r m j]

def shortGridEnd (s r : ℝ) (m j : ℕ) : Plane :=
  !₂[(1-1/(m:ℝ))*s,(1-1/(m:ℝ))*gridHeight r m j]

lemma gridHeight_bounds {r : ℝ} (hr : 0 ≤ r) {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    |gridHeight r m j| ≤ r := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hjR : (j:ℝ) ≤ m := by exact_mod_cast hj
  have hh0 : 0 ≤ 2*r*j/(m:ℝ) := by positivity
  have hh1 : 2*r*j/(m:ℝ) ≤ 2*r := (div_le_iff₀ hmR).mpr (by nlinarith)
  rw [gridHeight,abs_le]
  constructor <;> linarith

/-- Nearest grid point, with an explicit allowance outside the target interval. -/
lemma exists_gridHeight_near {r w δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    {m : ℕ} (hm : 0 < m) (hw : |w| ≤ r+δ) :
    ∃ j ≤ m, |w-gridHeight r m j| ≤ r/(m:ℝ)+δ := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hstep : 0 ≤ r/(m:ℝ) := div_nonneg hr.le hmR.le
  by_cases hwlo : w < -r
  · refine ⟨0,Nat.zero_le _,?_⟩
    simp only [gridHeight,Nat.cast_zero,mul_zero,zero_div,add_zero,sub_neg_eq_add]
    rw [abs_of_nonpos (by linarith)]
    linarith [(abs_le.mp hw).1]
  by_cases hwhi : r < w
  · refine ⟨m,le_rfl,?_⟩
    have he : gridHeight r m m = r := by
      unfold gridHeight
      rw [mul_div_cancel_right₀ _ hmR.ne']
      ring
    rw [he,abs_of_nonneg (by linarith)]
    linarith [(abs_le.mp hw).2]
  have hw0 : -r ≤ w := le_of_not_gt hwlo
  have hw1 : w ≤ r := le_of_not_gt hwhi
  let x : ℝ := (w+r)*(m:ℝ)/(2*r)
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) hmR.le) (by linarith)
  have hx1 : x ≤ m := (div_le_iff₀ (by linarith : 0 < 2*r)).mpr (by nlinarith)
  let j : ℕ := ⌊x+(1/2:ℝ)⌋₊
  have hjm : j ≤ m := by
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt (by linarith : 0 ≤ x+(1/2:ℝ))).mpr
    push_cast
    linarith
  have hj0 : (j:ℝ) ≤ x+1/2 := Nat.floor_le (by linarith)
  have hj1 : x+1/2 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hnear : |x-j| ≤ (1/2:ℝ) := by rw [abs_le]; constructor <;> linarith
  have he : w-gridHeight r m j = (2*r/(m:ℝ))*(x-j) := by
    dsimp [gridHeight,x]
    field_simp
    ring
  have hh := mul_le_mul_of_nonneg_left hnear (by positivity : 0 ≤ 2*r/(m:ℝ))
  refine ⟨j,hjm,?_⟩
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*r/(m:ℝ))]
  have heq : (2*r/(m:ℝ))*(1/2) = r/(m:ℝ) := by ring
  rw [heq] at hh
  linarith

-- The vertical norm calculation is the same elementary identity as in the
-- independently checked MO334845BlockingRectangle module of this collaboration.
lemma norm_vertical (b : ℝ) : ‖(!₂[0,b] : Plane)‖ = |b| := by
  have hs := EuclideanSpace.real_norm_sq_eq (!₂[0,b] : Plane)
  simp [Fin.sum_univ_two] at hs
  nlinarith [norm_nonneg (!₂[0,b] : Plane),abs_nonneg b,sq_abs b]

lemma norm_horizontal (b : ℝ) : ‖(!₂[b,0] : Plane)‖ = |b| := by
  have hs := EuclideanSpace.real_norm_sq_eq (!₂[b,0] : Plane)
  simp [Fin.sum_univ_two] at hs
  nlinarith [norm_nonneg (!₂[b,0] : Plane),abs_nonneg b,sq_abs b]

theorem full_grid_ray_implies_visible (ω : Orchard) (R : Plane ≃ₗᵢ[ℝ] Plane)
    {s r : ℝ} (hr : 0 < r) (hs : r < s) {m j : ℕ} (hm : 0 < m) (hj : j ≤ m)
    (hclear : RayClear ω (R (gridEnd s r m j)) r) :
    InsertionVisible ω (R (!₂[s,0] : Plane)) r := by
  apply rayClear_implies_visible ω (y := R (gridEnd s r m j)) _ _ hclear
  · simpa only [dist_zero_left,R.norm_map,norm_horizontal,abs_of_pos (hr.trans hs)] using hs
  · have he : (gridEnd s r m j) - (!₂[s,0] : Plane) =
        (!₂[0,gridHeight r m j] : Plane) := by
      ext i
      fin_cases i <;> simp [gridEnd]
    rw [R.isometry.dist_eq,dist_eq_norm,he,norm_vertical]
    exact gridHeight_bounds hr.le hm hj

/-- Quantitative approximation of a target contact by a truncated grid ray.
The sufficient threshold s≥(m+1)r is slightly stronger than needed in some cases,
and follows from the simpler threshold s≥2mr when m≥1. -/
theorem contact_near_short_grid {s r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 3 ≤ m)
    (hs : ((m:ℝ)+1)*r ≤ s) (p : Plane) (hp : dist p (!₂[s,0] : Plane) ≤ r) :
    ∃ j ≤ m, ∃ u ∈ Icc (0 : ℝ) 1,
      dist (shortGridEnd s r m j) (u • p) ≤ 2*r/(m:ℝ) := by
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : 0 < (m:ℝ) := by linarith
  have hs0 : 0 < s := by nlinarith
  have hpx : |p 0-s| ≤ r := by
    have h := (PiLp.norm_apply_le (p-(!₂[s,0] : Plane)) 0).trans
      (show ‖p-(!₂[s,0] : Plane)‖ ≤ r by simpa only [dist_eq_norm] using hp)
    simpa using h
  have hpy : |p 1| ≤ r := by
    have h := (PiLp.norm_apply_le (p-(!₂[s,0] : Plane)) 1).trans
      (show ‖p-(!₂[s,0] : Plane)‖ ≤ r by simpa only [dist_eq_norm] using hp)
    simpa using h
  have hp0 : 0 < p 0 := by nlinarith [(abs_le.mp hpx).1]
  have hmult : (m:ℝ)*s ≤ ((m:ℝ)+1)*p 0 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ (m:ℝ)+1)
      (show 0 ≤ p 0-(s-r) by linarith [(abs_le.mp hpx).1])]
  have hratio : s*r/p 0 ≤ r+r/(m:ℝ) := by
    apply (div_le_iff₀ hp0).mpr
    calc
      s*r ≤ (((m:ℝ)+1)*p 0*r)/(m:ℝ) :=
        (le_div_iff₀ hmpos).mpr (by nlinarith [mul_le_mul_of_nonneg_right hmult hr.le])
      _ = (r+r/(m:ℝ))*p 0 := by field_simp
  let w : ℝ := s*p 1/p 0
  have hw : |w| ≤ r+r/(m:ℝ) := by
    dsimp [w]
    rw [abs_div,abs_mul,abs_of_pos hs0,abs_of_pos hp0]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpy hs0.le) hp0.le).trans hratio
  obtain ⟨j,hjm,hj⟩ := exists_gridHeight_near hr (by positivity : 0 ≤ r/(m:ℝ))
    (show 0 < m by omega) hw
  let β : ℝ := 1-1/(m:ℝ)
  have hβ : β ∈ Icc (0 : ℝ) 1 := by
    have hi0 : 0 ≤ (1:ℝ)/(m:ℝ) := by positivity
    have hi1 : (1:ℝ)/(m:ℝ) ≤ 1 := (div_le_iff₀ hmpos).mpr (by linarith)
    constructor <;> dsimp [β] <;> linarith
  have hsr : r ≤ s/(m:ℝ) := (le_div_iff₀ hmpos).mpr (by nlinarith)
  have hβs : β*s ≤ p 0 := by
    have he : β*s = s-s/(m:ℝ) := by dsimp [β]; ring
    rw [he]
    linarith [(abs_le.mp hpx).1]
  let u : ℝ := β*s/p 0
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg hβ.1 hs0.le) hp0.le,
      (div_le_iff₀ hp0).mpr (by simpa using hβs)⟩
  have he : shortGridEnd s r m j - u • p =
      (!₂[0,β*(gridHeight r m j-w)] : Plane) := by
    ext i
    fin_cases i
    · simp [shortGridEnd,u,β,div_mul_cancel₀ _ hp0.ne']
    · simp [shortGridEnd,u,β,w]
      ring
  refine ⟨j,hjm,u,hu,?_⟩
  rw [dist_eq_norm,he,norm_vertical,abs_mul,abs_of_nonneg hβ.1,abs_sub_comm]
  have hh := mul_le_mul_of_nonneg_left hj hβ.1
  have hδ : 0 ≤ r/(m:ℝ) := by positivity
  calc
    β * |w-gridHeight r m j| ≤ β * (r/(m:ℝ)+r/(m:ℝ)) := hh
    _ ≤ 1 * (r/(m:ℝ)+r/(m:ℝ)) :=
      mul_le_mul_of_nonneg_right hβ.2 (add_nonneg hδ hδ)
    _ = 2*r/(m:ℝ) := by ring

theorem visible_implies_short_grid_ray (ω : Orchard) (R : Plane ≃ₗᵢ[ℝ] Plane)
    {s r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 3 ≤ m)
    (hs : ((m:ℝ)+1)*r ≤ s)
    (hvis : InsertionVisible ω (R (!₂[s,0] : Plane)) r) :
    ∃ j ≤ m, RayClear ω (R (shortGridEnd s r m j)) (r*(1-2/(m:ℝ))) := by
  obtain ⟨p,hp,hperturb⟩ := visible_implies_perturbed_ray ω hvis
  have hp' : dist (R.symm p) (!₂[s,0] : Plane) ≤ r := by
    calc
      _ = dist p (R (!₂[s,0] : Plane)) := by
        simpa using R.symm.isometry.dist_eq p (R (!₂[s,0] : Plane))
      _ ≤ r := hp.le
  obtain ⟨j,hj,u,hu,hclose⟩ := contact_near_short_grid hr hm hs (R.symm p) hp'
  refine ⟨j,hj,?_⟩
  have hdist : dist (R (shortGridEnd s r m j)) (u • p) ≤ 2*r/(m:ℝ) := by
    have he := R.isometry.dist_eq (shortGridEnd s r m j) (u • R.symm p)
    simpa only [map_smul,R.apply_symm_apply] using he.trans_le hclose
  have hclear := hperturb hu hdist
  have he : r-2*r/(m:ℝ) = r*(1-2/(m:ℝ)) := by ring
  simpa only [he] using hclear

theorem grid_event_subset_visible (R : Plane ≃ₗᵢ[ℝ] Plane)
    {s r : ℝ} (hr : 0 < r) (hs : r < s) {m : ℕ} (hm : 0 < m) :
    (⋃ j ∈ Finset.range (m+1), {ω | RayClear ω (R (gridEnd s r m j)) r}) ⊆
      {ω | InsertionVisible ω (R (!₂[s,0] : Plane)) r} := by
  intro ω hω
  simp only [Set.mem_iUnion] at hω
  obtain ⟨j,hj,hclear⟩ := hω
  exact full_grid_ray_implies_visible ω R hr hs hm
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hclear

theorem visible_subset_short_grid_event (R : Plane ≃ₗᵢ[ℝ] Plane)
    {s r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 3 ≤ m)
    (hs : ((m:ℝ)+1)*r ≤ s) :
    {ω | InsertionVisible ω (R (!₂[s,0] : Plane)) r} ⊆
      ⋃ j ∈ Finset.range (m+1),
        {ω | RayClear ω (R (shortGridEnd s r m j)) (r*(1-2/(m:ℝ)))} := by
  intro ω hω
  obtain ⟨j,hj,hclear⟩ := visible_implies_short_grid_ray ω R hr hm hs hω
  simp only [Set.mem_iUnion]
  exact ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),hclear⟩

end

end MO334845RayGeometry

namespace MO334845GridProbability

open OMA.S_mo_334845 MO334845Measurable MO334845Void MeasureTheory Set
open scoped ENNReal NNReal BigOperators Pointwise

noncomputable section

def Q : Set Plane := {z | 0 ≤ z 0 ∧ 0 ≤ z 1}

lemma measurableSet_Q : MeasurableSet Q := by
  change MeasurableSet ({z : Plane | 0 ≤ z 0} ∩ {z : Plane | 0 ≤ z 1})
  exact (isClosed_le continuous_const (by fun_prop)).measurableSet.inter
    (isClosed_le continuous_const (by fun_prop)).measurableSet

lemma center_mem_Q (ω : Orchard) (i : TreeIndex) : center ω i ∈ Q := by
  change 0 ≤ (i.1 : ℝ) + (((ω (i.1,i.2.1)).2 i.2.2).1 : ℝ) ∧
    0 ≤ (i.2.1 : ℝ) + (((ω (i.1,i.2.1)).2 i.2.2).2 : ℝ)
  let u := (ω (i.1,i.2.1)).2 i.2.2
  exact ⟨add_nonneg (Nat.cast_nonneg _) u.1.property.1,
    add_nonneg (Nat.cast_nonneg _) u.2.property.1⟩

lemma avoids_inter_Q (B : Set Plane) (ω : Orchard) :
    OrchardAvoids (B ∩ Q) ω ↔ OrchardAvoids B ω := by
  constructor
  · intro h i hi hb
    exact h i hi ⟨hb,center_mem_Q ω i⟩
  · intro h i hi hb
    exact h i hi hb.1

lemma measurableSet_avoids (B : Set Plane) (hB : MeasurableSet B) :
    MeasurableSet {ω | OrchardAvoids B ω} := by
  have he : {ω | OrchardAvoids B ω} = ⋂ i : TreeIndex,
      ({ω | IsTree ω i}ᶜ ∪ {ω | center ω i ∈ B}ᶜ) := by
    ext ω
    simp only [OrchardAvoids,mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff,
      imp_iff_not_or]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    (isClosed_isTree i).measurableSet.compl.union
      (hB.preimage (continuous_center i).measurable).compl

/-- The exact quadrant Poisson void law, for an arbitrary bounded Borel set. -/
theorem void_bounded (d : ℝ≥0) (B : Set Plane) (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    orchardLaw d {ω | OrchardAvoids B ω} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (volume : Measure Plane).real (B ∩ Q))) := by
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  obtain ⟨M,hM⟩ := exists_nat_ge C
  have hbox : ∀ z ∈ B ∩ Q,
      (0 ≤ z 0 ∧ z 0 ≤ M) ∧ (0 ≤ z 1 ∧ z 1 ≤ M) := by
    intro z hz
    have hc (i : Fin 2) : z i ≤ M := by
      calc
        z i ≤ ‖z i‖ := le_abs_self _
        _ ≤ ‖z‖ := PiLp.norm_apply_le z i
        _ ≤ C := hC z hz.1
        _ ≤ M := hM
    exact ⟨⟨hz.2.1,hc 0⟩,⟨hz.2.2,hc 1⟩⟩
  have he := orchard_void_probability_area d (B ∩ Q) (hB.inter measurableSet_Q) M hbox
  simpa only [avoids_inter_Q] using he

theorem void_bounded_real (d : ℝ≥0) (B : Set Plane) (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    (orchardLaw d).real {ω | OrchardAvoids B ω} =
      Real.exp (-(d : ℝ) * (volume : Measure Plane).real (B ∩ Q)) := by
  rw [measureReal_def,void_bounded d B hB hb,ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma avoids_union_finset {ι : Type*} (s : Finset ι) (B : ι → Set Plane) (ω : Orchard) :
    (∀ i ∈ s, OrchardAvoids (B i) ω) ↔ OrchardAvoids (⋃ i ∈ s, B i) ω := by
  constructor
  · intro h j hj hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hz
    exact h i hi j hj hzi
  · intro h i hi j hj hz
    exact h j hj (mem_iUnion₂.mpr ⟨i,hi,hz⟩)

/-- Finite intersections of clear-ray events are void events of a union, with
no independence assumption on the overlapping forbidden regions. -/
theorem intersection_void_real {ι : Type*} (d : ℝ≥0) (s : Finset ι) (B : ι → Set Plane)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) (hb : ∀ i ∈ s, Bornology.IsBounded (B i)) :
    (orchardLaw d).real {ω | ∀ i ∈ s, OrchardAvoids (B i) ω} =
      Real.exp (-(d : ℝ) * (volume : Measure Plane).real ((⋃ i ∈ s, B i) ∩ Q)) := by
  simp_rw [avoids_union_finset]
  exact void_bounded_real d _ (s.measurableSet_biUnion hB)
    ((Bornology.isBounded_biUnion s.finite_toSet).mpr hb)

def transformed (r : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane) (B : Set Plane) : Set Plane :=
  r • (R.symm ⁻¹' B)

lemma transformed_inter_Q (r : ℝ) (hr : 0 < r) (R : Plane ≃ₗᵢ[ℝ] Plane) (B : Set Plane) :
    transformed r R B ∩ Q = r • (R.symm ⁻¹' (B ∩ R ⁻¹' Q)) := by
  ext z
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,hz⟩
    refine ⟨w,⟨hw,?_⟩,rfl⟩
    change R (R.symm w) ∈ Q
    rw [R.apply_symm_apply]
    change 0 ≤ r * w 0 ∧ 0 ≤ r * w 1 at hz
    exact ⟨(mul_nonneg_iff_of_pos_left hr).mp hz.1,
      (mul_nonneg_iff_of_pos_left hr).mp hz.2⟩
  · rintro ⟨w,hw,rfl⟩
    refine ⟨⟨w,hw.1,rfl⟩,?_⟩
    have hq : w ∈ Q := by simpa only [mem_preimage,R.apply_symm_apply] using hw.2
    exact ⟨mul_nonneg hr.le hq.1,mul_nonneg hr.le hq.2⟩

lemma transformed_measurable (r : ℝ) (hr : 0 < r) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (B : Set Plane) (hB : MeasurableSet B) : MeasurableSet (transformed r R B) := by
  exact (hB.preimage R.symm.continuous.measurable).const_smul_of_ne_zero hr.ne'

lemma transformed_bounded (r : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (B : Set Plane) (hb : Bornology.IsBounded B) : Bornology.IsBounded (transformed r R B) := by
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨|r| * C,?_⟩
  rintro z ⟨w,hw,rfl⟩
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg r)
  simpa only [R.symm.norm_map] using hC (R.symm w) hw

/-- Rotation preserves area; the physical radius contributes exactly r². -/
theorem transformed_quadrant_area (r : ℝ) (hr : 0 < r)
    (R : Plane ≃ₗᵢ[ℝ] Plane) (B : Set Plane) (hB : MeasurableSet B) :
    (volume : Measure Plane).real (transformed r R B ∩ Q) =
      r^2 * (volume : Measure Plane).real (B ∩ R ⁻¹' Q) := by
  rw [transformed_inter_Q r hr R B,measureReal_def,
    Measure.addHaar_smul_of_nonneg volume hr.le]
  simp only [finrank_euclideanSpace,Fintype.card_fin]
  rw [R.symm.measurePreserving.measure_preimage
    (hB.inter (measurableSet_Q.preimage R.continuous.measurable)).nullMeasurableSet,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg r)]
  rfl

theorem transformed_void_real (d : ℝ≥0) (r : ℝ) (hr : 0 < r)
    (R : Plane ≃ₗᵢ[ℝ] Plane) (B : Set Plane) (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    (orchardLaw d).real {ω | OrchardAvoids (transformed r R B) ω} =
      Real.exp (-(d : ℝ)*r^2*(volume : Measure Plane).real (B ∩ R ⁻¹' Q)) := by
  rw [void_bounded_real d _ (transformed_measurable r hr R B hB)
    (transformed_bounded r R B hb),transformed_quadrant_area r hr R B hB]
  congr 1
  ring

def pairLift (B : Set (ℝ × ℝ)) : Set Plane := (fun z : Plane => (z 0,z 1)) ⁻¹' B

def rotatedQuadrant (R : Plane ≃ₗᵢ[ℝ] Plane) : Set (ℝ × ℝ) :=
  {z | R (pairToPlane z) ∈ Q}

lemma pairToPlane_coordinates (z : Plane) : pairToPlane (z 0,z 1) = z := by
  ext i
  fin_cases i <;> rfl

lemma measurable_rotatedQuadrant (R : Plane ≃ₗᵢ[ℝ] Plane) :
    MeasurableSet (rotatedQuadrant R) :=
  measurableSet_Q.preimage (R.continuous.measurable.comp pairToPlane_measurePreserving.measurable)

lemma pairLift_inter (R : Plane ≃ₗᵢ[ℝ] Plane) (B : Set (ℝ × ℝ)) :
    pairLift B ∩ R ⁻¹' Q = pairLift (B ∩ rotatedQuadrant R) := by
  ext z
  simp only [pairLift,rotatedQuadrant,mem_preimage,mem_inter_iff,mem_ofPred_eq,
    pairToPlane_coordinates]

theorem transformed_pair_area (r : ℝ) (hr : 0 < r)
    (R : Plane ≃ₗᵢ[ℝ] Plane) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (volume : Measure Plane).real (transformed r R (pairLift B) ∩ Q) =
      r^2 * (volume : Measure (ℝ × ℝ)).real (B ∩ rotatedQuadrant R) := by
  rw [transformed_quadrant_area r hr R (pairLift B)
    (hB.preimage MO334845BlockingRectangle.planeToPair_measurePreserving.measurable),
    pairLift_inter,measureReal_def,measureReal_def]
  unfold pairLift
  rw [MO334845BlockingRectangle.planeToPair_measurePreserving.measure_preimage
    (hB.inter (measurable_rotatedQuadrant R)).nullMeasurableSet]

lemma rotatedQuadrant_eq_coordinates (c d : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (hR : ∀ z, R z = MO334845BlockingRectangle.rotate c d z) :
    rotatedQuadrant R = {p : ℝ × ℝ | d*p.2 ≤ c*p.1 ∧ -(c*p.2) ≤ d*p.1} := by
  ext p
  change (0 ≤ (R (pairToPlane p)) 0 ∧ 0 ≤ (R (pairToPlane p)) 1) ↔ _
  rw [hR]
  change (0 ≤ c*p.1-d*p.2 ∧ 0 ≤ d*p.1+c*p.2) ↔ _
  constructor <;> rintro ⟨h0,h1⟩ <;> constructor <;> linarith

section Limits

open Filter Topology

/-- Any geometric area limit gives the corresponding probability limit for the
actual orchard law.  The scale, orientation and forbidden set may all vary. -/
theorem tendsto_transformed_void_of_area {X : Type*} {l : Filter X}
    (d : ℝ≥0) (r : X → ℝ) (R : X → Plane ≃ₗᵢ[ℝ] Plane) (B : X → Set Plane)
    (hr : ∀ᶠ x in l, 0 < r x)
    (hB : ∀ᶠ x in l, MeasurableSet (B x) ∧ Bornology.IsBounded (B x))
    (A : ℝ) (harea : Tendsto
      (fun x => (r x)^2 * (volume : Measure Plane).real (B x ∩ (R x) ⁻¹' Q)) l (𝓝 A)) :
    Tendsto (fun x => (orchardLaw d).real
      {ω | OrchardAvoids (transformed (r x) (R x) (B x)) ω}) l
      (𝓝 (Real.exp (-(d : ℝ)*A))) := by
  have he := (Real.continuous_exp.tendsto (-(d : ℝ)*A)).comp
    (tendsto_const_nhds.mul harea)
  apply he.congr'
  filter_upwards [hr,hB] with x hx hBx
  simp only [Function.comp_apply]
  rw [transformed_void_real d (r x) hx (R x) (B x) hBx.1 hBx.2]
  congr 1
  ring

theorem tendsto_transformed_void_normalized {X : Type*} {l : Filter X}
    (d : ℝ≥0) (r L : X → ℝ) (R : X → Plane ≃ₗᵢ[ℝ] Plane) (B : X → Set Plane)
    (t C : ℝ) (hr : ∀ᶠ x in l, 0 < r x)
    (hB : ∀ᶠ x in l, MeasurableSet (B x) ∧ Bornology.IsBounded (B x))
    (hscale : ∀ᶠ x in l, L x ≠ 0 ∧ (d : ℝ)*(r x)^2*L x = t)
    (harea : Tendsto (fun x =>
      (volume : Measure Plane).real (B x ∩ (R x) ⁻¹' Q) / L x) l (𝓝 C)) :
    Tendsto (fun x => (orchardLaw d).real
      {ω | OrchardAvoids (transformed (r x) (R x) (B x)) ω}) l
      (𝓝 (Real.exp (-t*C))) := by
  have he := (Real.continuous_exp.tendsto (-t*C)).comp
    (tendsto_const_nhds.mul harea)
  apply he.congr'
  filter_upwards [hr,hB,hscale] with x hx hBx hs
  simp only [Function.comp_apply]
  rw [transformed_void_real d (r x) hx (R x) (B x) hBx.1 hBx.2]
  congr 1
  rw [← hs.2]
  field_simp [hs.1]

end Limits

end
end MO334845GridProbability

namespace MO334845GridProbability

open OMA.S_mo_334845 MO334845Measurable MO334845Void MO334845RayGeometry
  MeasureTheory Set
open scoped ENNReal NNReal BigOperators Pointwise

noncomputable section

lemma measurableSet_rayClear (y : Plane) (r : ℝ) :
    MeasurableSet {ω | RayClear ω y r} := by
  simp_rw [rayClear_iff_no_centres]
  exact measurableSet_avoids (tube y r) (isOpen_tube y r).measurableSet

theorem finite_rays_probability {ι : Type*} (d : ℝ≥0) (s : Finset ι)
    (y : ι → Plane) (r : ℝ) :
    (orchardLaw d).real {ω | ∀ i ∈ s, RayClear ω (y i) r} =
      Real.exp (-(d : ℝ) * (volume : Measure Plane).real ((⋃ i ∈ s, tube (y i) r) ∩ Q)) := by
  simp_rw [rayClear_iff_no_centres]
  exact intersection_void_real d s (fun i => tube (y i) r)
    (fun i _ => (isOpen_tube (y i) r).measurableSet)
    (fun i _ => isBounded_tube (y i) r)

lemma transformed_tube (r : ℝ) (hr : 0 < r) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (y : Plane) (ρ : ℝ) : transformed r R (tube y ρ) = tube (r • R y) (r*ρ) := by
  ext z
  let w : Plane := R.symm (r⁻¹ • z)
  have hz : r • R w = z := by simp [w,smul_smul,hr.ne']
  rw [← hz]
  change r • R w ∈ r • (R.symm ⁻¹' tube y ρ) ↔ _
  rw [smul_mem_smul_set_iff₀ hr.ne']
  simp only [mem_preimage,R.symm_apply_apply]
  change (∃ t ∈ Icc (0 : ℝ) 1, dist (t • y) w < ρ) ↔
    ∃ t ∈ Icc (0 : ℝ) 1, dist (t • (r • R y)) (r • R w) < r*ρ
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  have hd : dist (t • (r • R y)) (r • R w) = r * dist (t • y) w := by
    calc
      _ = dist (r • R (t • y)) (r • R w) := by rw [map_smul,smul_comm]
      _ = _ := by rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hr,R.isometry.dist_eq]
  rw [hd]
  constructor <;> intro h <;> nlinarith

lemma transformed_union_finset {ι : Type*} (s : Finset ι) (B : ι → Set Plane)
    (r : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane) :
    transformed r R (⋃ i ∈ s, B i) = ⋃ i ∈ s, transformed r R (B i) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨i,hi,hwi⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨i,hi,⟨w,hwi,rfl⟩⟩
  · intro hz
    obtain ⟨i,hi,w,hw,hz⟩ := mem_iUnion₂.mp hz
    exact ⟨w,mem_iUnion₂.mpr ⟨i,hi,hw⟩,hz⟩

/-- Finite-ray probabilities in normalized, rotated coordinates. This is the
exact probabilistic input for the singleton, adjacent-pair and triple limits. -/
theorem scaled_finite_rays_probability {ι : Type*} (d : ℝ≥0) (s : Finset ι)
    (y : ι → Plane) (r : ℝ) (hr : 0 < r) (R : Plane ≃ₗᵢ[ℝ] Plane) (ρ : ℝ) :
    (orchardLaw d).real {ω | ∀ i ∈ s, RayClear ω (r • R (y i)) (r*ρ)} =
      Real.exp (-(d : ℝ)*r^2*
        (volume : Measure Plane).real ((⋃ i ∈ s, tube (y i) ρ) ∩ R ⁻¹' Q)) := by
  rw [finite_rays_probability]
  have he : (⋃ i ∈ s, tube (r • R (y i)) (r*ρ)) =
      transformed r R (⋃ i ∈ s, tube (y i) ρ) := by
    rw [transformed_union_finset]
    simp_rw [transformed_tube r hr]
  rw [he,transformed_quadrant_area r hr R _
    (s.measurableSet_biUnion (fun i _ => (isOpen_tube (y i) ρ).measurableSet))]
  congr 1
  ring

end
end MO334845GridProbability

namespace MO334845GridProbability

open OMA.S_mo_334845 MO334845RayGeometry MO334845Void Set MeasureTheory

lemma dist_sq_coordinates (p q : Plane) :
    (dist p q)^2 = (p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two]

lemma coordinate_distance_lt (p : Plane) (u v ρ : ℝ) (hρ : 0 < ρ) :
    dist (!₂[u,v] : Plane) p < ρ ↔ (p 0-u)^2+(p 1-v)^2 < ρ^2 := by
  have he := dist_sq_coordinates (!₂[u,v] : Plane) p
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at he
  have hn : 0 ≤ dist (!₂[u,v] : Plane) p := dist_nonneg
  constructor <;> intro h <;> nlinarith

/-- This is exactly the coordinate tube used by OrchardTubeArea. The positive
radius condition is essential because that definition uses a squared radius. -/
theorem coordinate_tube_eq (L a ρ : ℝ) (hL : 0 ≤ L) (hρ : 0 < ρ) :
    pairLift {p : ℝ × ℝ | ∃ u ∈ Icc 0 L, (p.1-u)^2+(p.2-a*u)^2 < ρ^2} =
      tube (!₂[L,a*L] : Plane) ρ := by
  ext p
  change (∃ u ∈ Icc 0 L, (p 0-u)^2+(p 1-a*u)^2 < ρ^2) ↔
    ∃ t ∈ Icc (0 : ℝ) 1, dist (t • (!₂[L,a*L] : Plane)) p < ρ
  constructor
  · rintro ⟨u,hu,hp⟩
    by_cases hz : L = 0
    · have hu0 : u = 0 := by rw [hz] at hu; linarith [hu.1,hu.2]
      refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
      simp only [zero_smul]
      have hd := (coordinate_distance_lt p 0 0 ρ hρ).mpr (by simpa [hu0] using hp)
      have hv : (!₂[0,0] : Plane) = 0 := by ext i; fin_cases i <;> rfl
      simpa only [hv] using hd
    · have hLp : 0 < L := lt_of_le_of_ne hL (Ne.symm hz)
      have ht : u/L ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu.1 hL,(div_le_one hLp).mpr hu.2⟩
      refine ⟨u/L,ht,?_⟩
      have he : (u/L) • (!₂[L,a*L] : Plane) = (!₂[u,a*u] : Plane) := by
        ext i
        fin_cases i <;> simp <;> field_simp [hz]
      rw [he]
      exact (coordinate_distance_lt p u (a*u) ρ hρ).mpr hp
  · rintro ⟨t,ht,hp⟩
    refine ⟨t*L,⟨mul_nonneg ht.1 hL,by nlinarith [ht.2]⟩,?_⟩
    have he : t • (!₂[L,a*L] : Plane) = (!₂[t*L,a*(t*L)] : Plane) := by
      ext i
      fin_cases i <;> simp [mul_comm,mul_left_comm]
    rw [he] at hp
    exact (coordinate_distance_lt p (t*L) (a*(t*L)) ρ hρ).mp hp

end MO334845GridProbability


/-!
Visibilité dans un quadrant de Poisson, MathOverflow 334845, question de Joseph O'Rourke.
Aire des bandes qui encadrent les tubes des rayons d'une grille. Les coordonnées sont
prises dans le repère orthonormé dont l'axe horizontal pointe vers l'arbre inséré.
-/
namespace OrchardTubeArea

open Set MeasureTheory
open scoped ENNReal

/-- Bande ouverte verticalement entre les deux droites de pentes a et b, élargie de R. -/
def band (k l a b R : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun x => a*x-R) (fun x => b*x+R) (Ioc k l)

theorem measurable_band (k l a b R : ℝ) : MeasurableSet (band k l a b R) := by
  exact measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioc

theorem band_volume {k l a b R : ℝ} (hk : 0 ≤ k) (hl : k ≤ l) (hab : a ≤ b) (hR : 0 ≤ R) :
    volume (band k l a b R) =
      ENNReal.ofReal ((b-a)*(l^2-k^2)/2 + 2*R*(l-k)) := by
  change (volume : Measure ℝ).prod volume (regionBetween _ _ _) = _
  have hf : Continuous (fun x : ℝ => a*x-R) := by fun_prop
  have hg : Continuous (fun x : ℝ => b*x+R) := by fun_prop
  rw [volume_regionBetween_eq_integral (hf.integrableOn_Ioc) (hg.integrableOn_Ioc)
    measurableSet_Ioc (fun x hx => by
      have h := mul_le_mul_of_nonneg_right hab (hk.trans hx.1.le)
      linarith)]
  congr 1
  rw [← intervalIntegral.integral_of_le hl]
  have he : ((fun x : ℝ => b*x+R) - fun x : ℝ => a*x-R) =
      fun x => (b-a)*x + (2*R) := by funext x; simp only [Pi.sub_apply]; ring
  rw [he, intervalIntegral.integral_add ((by fun_prop : Continuous (fun x : ℝ => (b-a)*x)).intervalIntegrable k l)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- Tube euclidien de rayon R autour du segment x ↦ (x,a*x), 0 ≤ x ≤ l. -/
def tube (l a R : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ u ∈ Icc 0 l, (p.1-u)^2+(p.2-a*u)^2 < R^2}

theorem tube_open (l a R : ℝ) : IsOpen (tube l a R) := by
  have he : tube l a R = ⋃ u ∈ Icc 0 l,
      {p : ℝ × ℝ | (p.1-u)^2+(p.2-a*u)^2 < R^2} := by ext; simp [tube]
  rw [he]
  apply isOpen_iUnion
  intro u
  apply isOpen_iUnion
  intro _
  exact isOpen_lt (by fun_prop) continuous_const

theorem tube_of_vertical {l a R x y : ℝ} (hx : x ∈ Icc 0 l) (hy : |y-a*x| < R) :
    (x,y) ∈ tube l a R := by
  refine ⟨x,hx,?_⟩
  change (x-x)^2+(y-a*x)^2 < R^2
  linarith only [sq_lt_sq' (abs_lt.mp hy).1 (abs_lt.mp hy).2]

/-- Si les bandes des deux pentes extrêmes se recouvrent, elles contiennent toute la bande. -/
theorem band_subset_tubes {k l L a b R : ℝ} (hk : 0 ≤ k) (hL : l ≤ L)
    (hab : a ≤ b) (hgap : (b-a)*l < 2*R) :
    band k l a b R ⊆ tube L a R ∪ tube L b R := by
  rintro ⟨x,y⟩ ⟨⟨hx0,hxl⟩,hyl,hyh⟩
  have hx : x ∈ Icc 0 L := ⟨hk.trans hx0.le, hxl.trans hL⟩
  change a*x-R < y at hyl
  change y < b*x+R at hyh
  have h := mul_le_mul_of_nonneg_left hxl (sub_nonneg.mpr hab)
  by_cases ha : y < a*x+R
  · exact Or.inl (tube_of_vertical hx (abs_lt.mpr ⟨by linarith, by linarith⟩))
  · exact Or.inr (tube_of_vertical hx (abs_lt.mpr ⟨by linarith, by linarith⟩))

/-- La distance euclidienne au segment contrôle ses écarts horizontal et vertical. -/
theorem tube_bounds {l a R x y : ℝ} (hR : 0 < R) (h : (x,y) ∈ tube l a R) :
    -R < x ∧ x < l+R ∧ |y-a*x| < R*(1+|a|) := by
  obtain ⟨u,hu,hd⟩ := h
  change (x-u)^2+(y-a*u)^2 < R^2 at hd
  have hx : |x-u| < R := by nlinarith [sq_abs (x-u),sq_nonneg (y-a*u),abs_nonneg (x-u)]
  have hy : |y-a*u| < R := by nlinarith [sq_abs (y-a*u),sq_nonneg (x-u),abs_nonneg (y-a*u)]
  have hdist : |y-a*x| ≤ |y-a*u| + |a| * |x-u| := by
    calc
      _ = |(y-a*u) - a*(x-u)| := by congr 1; ring
      _ ≤ _ := by simpa [abs_mul] using abs_sub (y-a*u) (a*(x-u))
  have hh := abs_lt.mp hx
  refine ⟨by linarith [hu.1, hh.1], by linarith [hu.2,hh.2], ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx.le (abs_nonneg a)]

/-- Réunion des tubes de pentes appartenant à S. -/
def family (l : ℝ) (S : Set ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  ⋃ a ∈ S, tube l a R

theorem family_open (l : ℝ) (S : Set ℝ) (R : ℝ) : IsOpen (family l S R) :=
  isOpen_iUnion fun a => isOpen_iUnion fun _ => tube_open l a R

def cap (i j R : ℝ) : Set (ℝ × ℝ) := (Ioc i j) ×ˢ (Ioo (-1-R) (1+R))

theorem cap_volume {i j R : ℝ} (hij : i ≤ j) :
    volume (cap i j R) = ENNReal.ofReal ((j-i)*(2+2*R)) := by
  rw [cap, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hij)]
  congr 1
  ring

theorem family_subset_bands {l a b R M : ℝ} {S : Set ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hML : M*l ≤ 1)
    (hS : ∀ w ∈ S, a ≤ w ∧ w ≤ b ∧ |w| ≤ M) :
    family l S R ⊆ band 0 l a b (R*(1+M)) ∪ (cap (-R) 0 R ∪ cap l (l+R) R) := by
  rintro ⟨x,y⟩ h
  obtain ⟨w, hwS, hw⟩ : ∃ w ∈ S, (x,y) ∈ tube l w R := by simpa [family] using h
  obtain ⟨haw,hwb,hwM⟩ := hS w hwS
  obtain ⟨hx0,hxL,hy⟩ := tube_bounds hR hw
  obtain ⟨u,hu,hd⟩ := hw
  change (x-u)^2+(y-w*u)^2 < R^2 at hd
  have hv : |y-w*u| < R := by
    nlinarith [sq_abs (y-w*u),sq_nonneg (x-u),abs_nonneg (y-w*u)]
  have hwu : |w*u| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_mul hwM hu.2 hu.1 hM).trans hML
  have hyB : y ∈ Ioo (-1-R) (1+R) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hv
    obtain ⟨h₃,h₄⟩ := abs_le.mp hwu
    exact ⟨by linarith, by linarith⟩
  by_cases hx : 0 < x
  · by_cases hxl : x ≤ l
    · apply Or.inl
      refine ⟨⟨hx,hxl⟩,?_,?_⟩
      · change a*x-R*(1+M) < y
        have he := (abs_lt.mp hy).1
        nlinarith [mul_le_mul_of_nonneg_right haw hx.le,
          mul_le_mul_of_nonneg_left hwM hR.le]
      · change y < b*x+R*(1+M)
        have he := (abs_lt.mp hy).2
        nlinarith [mul_le_mul_of_nonneg_right hwb hx.le,
          mul_le_mul_of_nonneg_left hwM hR.le]
    · exact Or.inr (Or.inr ⟨⟨lt_of_not_ge hxl,hxL.le⟩,hyB⟩)
  · exact Or.inr (Or.inl ⟨⟨hx0,le_of_not_gt hx⟩,hyB⟩)

/-- Le quadrant de départ, écrit dans le repère tourné (cos θ = c, sin θ = d). -/
def wedge (c d : ℝ) : Set (ℝ × ℝ) := {p | d*p.2 ≤ c*p.1 ∧ -(c*p.2) ≤ d*p.1}

theorem band_subset_wedge {k l a b R c d : ℝ}
    (hk : 0 ≤ k) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : |a| * l ≤ 1) (hb : |b| * l ≤ 1)
    (hleft : d*(1+R) ≤ c*k) (hright : c*(1+R) ≤ d*k) :
    band k l a b R ⊆ wedge c d := by
  rintro ⟨x,y⟩ ⟨⟨hx0,hxl⟩,hyl,hyh⟩
  change a*x-R < y at hyl
  change y < b*x+R at hyh
  have hx := hk.trans hx0.le
  have hax : |a*x| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left hxl (abs_nonneg a)).trans ha
  have hbx : |b*x| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left hxl (abs_nonneg b)).trans hb
  have htop : y ≤ 1+R := by linarith [(abs_le.mp hbx).2]
  have hbot : -y ≤ 1+R := by linarith [(abs_le.mp hax).1]
  exact ⟨(mul_le_mul_of_nonneg_left htop hd).trans
      (hleft.trans (mul_le_mul_of_nonneg_left hx0.le hc)),
    by simpa only [mul_neg] using ((mul_le_mul_of_nonneg_left hbot hc).trans
      (hright.trans (mul_le_mul_of_nonneg_left hx0.le hd)))⟩

/-- Inégalités d'aire finies, pour les rayons et toute région D qui contient la bande intérieure. -/
theorem area_bounds {k l L a b R M : ℝ} {S : Set ℝ} {D : Set (ℝ × ℝ)}
    (hk : 0 ≤ k) (hkl : k ≤ l) (hlL : l ≤ L)
    (hR : 0 < R) (hM : 0 ≤ M) (hML : M*L ≤ 1) (hab : a ≤ b)
    (ha : a ∈ S) (hb : b ∈ S) (hS : ∀ w ∈ S, a ≤ w ∧ w ≤ b ∧ |w| ≤ M)
    (hgap : (b-a)*l < 2*R) (hinside : band k l a b R ⊆ D) :
    (b-a)*(l^2-k^2)/2 + 2*R*(l-k) ≤ volume.real (family L S R ∩ D) ∧
    volume.real (family L S R ∩ D) ≤
      (b-a)*L^2/2 + 2*(R*(1+M))*L + 2*R*(2+2*R) := by
  have hL : 0 ≤ L := hk.trans (hkl.trans hlL)
  have hmr : 0 ≤ R*(1+M) := by positivity
  have h₁ := family_subset_bands (a := a) (b := b) hR hM hML hS
  have h₂ : family L S R ∩ D ⊆
      band 0 L a b (R*(1+M)) ∪ (cap (-R) 0 R ∪ cap L (L+R) R) :=
    inter_subset_left.trans h₁
  have h₃ : band k l a b R ⊆ family L S R ∩ D := by
    intro p hp
    refine ⟨?_,hinside hp⟩
    rcases band_subset_tubes hk hlL hab hgap hp with h | h
    · exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,h⟩⟩
    · exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,h⟩⟩
  have hc : volume (family L S R ∩ D) ≤
      volume (band 0 L a b (R*(1+M))) + (volume (cap (-R) 0 R) + volume (cap L (L+R) R)) :=
    (measure_mono h₂).trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
  rw [band_volume le_rfl hL hab hmr, cap_volume (by linarith : -R ≤ 0),
    cap_volume (by linarith : L ≤ L+R)] at hc
  have hc0 : 0 ≤ (0-(-R))*(2+2*R) := by nlinarith [sq_nonneg R]
  have hc1 : 0 ≤ (L+R-L)*(2+2*R) := by nlinarith [sq_nonneg R]
  have hba : 0 ≤ b-a := sub_nonneg.mpr hab
  have hb0 : 0 ≤ (b-a)*(L^2-0^2)/2 + 2*(R*(1+M))*(L-0) := by
    norm_num
    positivity
  rw [← ENNReal.ofReal_add hc0 hc1, ← ENNReal.ofReal_add hb0 (add_nonneg hc0 hc1)] at hc
  have huv : volume (family L S R ∩ D) ≤
      ENNReal.ofReal ((b-a)*L^2/2 + 2*(R*(1+M))*L + 2*R*(2+2*R)) := by
    convert hc using 2
    ring
  have h₄ : volume (band k l a b R) ≤ volume (family L S R ∩ D) := measure_mono h₃
  rw [band_volume hk hkl hab hR.le] at h₄
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top huv)).mp h₄,
    ENNReal.toReal_le_of_le_ofReal (by positivity) huv⟩

/-- Lorsque la cible recule à distance s, les pentes deviennent w/s. Après division par s,
seules les deux hauteurs extrêmes déterminent l'aire du tube réuni dans le quadrant. -/
theorem tendsto_family_area {W : Set ℝ} {a b α R c d : ℝ} (ha : a ∈ W) (hb : b ∈ W)
    (hW : W ⊆ Icc a b) (ha1 : -1 ≤ a) (hb1 : b ≤ 1)
    (hα : 0 < α) (hα1 : α ≤ 1) (hR : 0 < R) (hc : 0 < c) (hd : 0 < d)
    (hwidth : α*(b-a) ≤ 2*R) :
    Filter.Tendsto (fun s : ℝ => s⁻¹ * volume.real
      (family (α*s) ((fun w => w/s) '' W) R ∩ wedge c d)) Filter.atTop
      (nhds (2*R*α+(b-a)*α^2/2)) := by
  let k := max (d*(1+R)/c) (c*(1+R)/d)
  have hk : 0 ≤ k := le_trans (by positivity : 0 ≤ d*(1+R)/c) (le_max_left _ _)
  have hleft : d*(1+R) ≤ c*k := by
    rw [mul_comm c k]
    exact (div_le_iff₀ hc).mp (le_max_left _ _)
  have hright : c*(1+R) ≤ d*k := by
    rw [mul_comm d k]
    exact (div_le_iff₀ hd).mp (le_max_right _ _)
  let lo : ℝ → ℝ := fun z => (b-a)*((α-z)^2-(k*z)^2)/2+2*R*(α-(1+k)*z)
  let hi : ℝ → ℝ := fun z => (b-a)*α^2/2+2*R*(1+z)*α+2*R*(2+2*R)*z
  have hbr : ∀ᶠ s : ℝ in Filter.atTop,
      lo s⁻¹ ≤ s⁻¹*volume.real (family (α*s) ((fun w => w/s) '' W) R ∩ wedge c d) ∧
      s⁻¹*volume.real (family (α*s) ((fun w => w/s) '' W) R ∩ wedge c d) ≤ hi s⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 ((k+1)/α))] with s hs0
    have hs : 0 < s := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs0)
    have hks : k ≤ α*s-1 := by
      have h := (div_le_iff₀ hα).mp ((le_max_right _ _).trans hs0)
      linarith
    have hl := hk.trans hks
    have hba := (hW ha).2
    have hgap : (b/s-a/s)*(α*s-1) < 2*R := by
      have he : (b/s-a/s)*(α*s-1) = α*(b-a)-(b-a)/s := by field_simp
      rw [he]
      rcases eq_or_lt_of_le hba with he | h
      · simpa [he] using (show 0 < 2*R by positivity)
      · linarith [div_pos (sub_pos.mpr h) hs]
    have hM : 0 ≤ 1/s := by positivity
    have hML : (1/s)*(α*s) ≤ 1 := by
      convert hα1 using 1
      field_simp
    have hS : ∀ u ∈ (fun w : ℝ => w/s) '' W, a/s ≤ u ∧ u ≤ b/s ∧ |u| ≤ 1/s := by
      rintro _ ⟨w,hw,rfl⟩
      obtain ⟨hw1,hw2⟩ := hW hw
      refine ⟨div_le_div_of_nonneg_right hw1 hs.le,div_le_div_of_nonneg_right hw2 hs.le,?_⟩
      rw [abs_div,abs_of_pos hs]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨ha1.trans hw1, hw2.trans hb1⟩) hs.le
    have haS : a/s ∈ (fun w : ℝ => w/s) '' W := mem_image_of_mem _ ha
    have hbS : b/s ∈ (fun w : ℝ => w/s) '' W := mem_image_of_mem _ hb
    have hbound {w : ℝ} (hw : |w| ≤ 1/s) : |w| * (α*s-1) ≤ 1 :=
      (mul_le_mul hw (by linarith : α*s-1 ≤ α*s) hl hM).trans hML
    have hin := band_subset_wedge hk hc.le hd.le (hbound (hS _ haS).2.2)
      (hbound (hS _ hbS).2.2) hleft hright
    obtain ⟨hlo,hhi⟩ := area_bounds hk hks (by linarith : α*s-1 ≤ α*s) hR hM hML
      (div_le_div_of_nonneg_right hba hs.le) haS hbS hS hgap hin
    constructor
    · apply le_trans _ (mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hs.le))
      apply le_of_eq
      dsimp [lo]
      field_simp
      ring
    · apply le_trans (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hs.le))
      apply le_of_eq
      dsimp [hi]
      field_simp
  have f (g : ℝ → ℝ) (hg : Continuous g) :
      Filter.Tendsto (fun s : ℝ => g s⁻¹) Filter.atTop (nhds (g 0)) :=
    hg.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hlo0 : lo 0 = 2*R*α+(b-a)*α^2/2 := by dsimp [lo]; ring
  have hhi0 : hi 0 = 2*R*α+(b-a)*α^2/2 := by dsimp [hi]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun s : ℝ => lo s⁻¹)
    (h := fun s : ℝ => hi s⁻¹)
  · rw [← hlo0]
    exact f lo (by dsimp [lo]; fun_prop)
  · rw [← hhi0]
    exact f hi (by dsimp [hi]; fun_prop)
  · exact hbr.mono fun _ hh => hh.1
  · exact hbr.mono fun _ hh => hh.2

end OrchardTubeArea

namespace MO334845GridProbability

open OMA.S_mo_334845 MO334845RayGeometry MO334845Void Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

def normalizedTubes {ι : Type*} (s : Finset ι) (w : ι → ℝ) (α L ρ : ℝ) : Set Plane :=
  ⋃ i ∈ s, tube (!₂[α*L,α*w i] : Plane) ρ

lemma normalizedTubes_measurable {ι : Type*} (s : Finset ι) (w : ι → ℝ) (α L ρ : ℝ) :
    MeasurableSet (normalizedTubes s w α L ρ) :=
  s.measurableSet_biUnion (fun _ _ => (isOpen_tube _ _).measurableSet)

lemma normalizedTubes_bounded {ι : Type*} (s : Finset ι) (w : ι → ℝ) (α L ρ : ℝ) :
    Bornology.IsBounded (normalizedTubes s w α L ρ) :=
  (Bornology.isBounded_biUnion s.finite_toSet).mpr (fun _ _ => isBounded_tube _ _)

lemma normalizedTubes_coordinates {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (α L ρ : ℝ) (hα : 0 ≤ α) (hL : 0 < L) (hρ : 0 < ρ) :
    pairLift (OrchardTubeArea.family (α*L)
      ((fun z : ℝ => z/L) '' (w '' (s : Set ι))) ρ) = normalizedTubes s w α L ρ := by
  have he (i : ι) : pairLift (OrchardTubeArea.tube (α*L) (w i/L) ρ) =
      tube (!₂[α*L,α*w i] : Plane) ρ := by
    rw [show pairLift (OrchardTubeArea.tube (α*L) (w i/L) ρ) =
      tube (!₂[α*L,(w i/L)*(α*L)] : Plane) ρ from
        coordinate_tube_eq (α*L) (w i/L) ρ (mul_nonneg hα hL.le) hρ]
    have hv : (w i/L)*(α*L) = α*w i := by field_simp [hL.ne']
    rw [hv]
  ext p
  constructor
  · intro hp
    change (p 0,p 1) ∈ OrchardTubeArea.family (α*L)
      ((fun z : ℝ => z/L) '' (w '' (s : Set ι))) ρ at hp
    obtain ⟨a,ha,ht⟩ := mem_iUnion₂.mp hp
    obtain ⟨u,hu,rfl⟩ := ha
    obtain ⟨i,hi,rfl⟩ := hu
    exact mem_iUnion₂.mpr ⟨i,hi,by rw [← he i]; exact ht⟩
  · intro hp
    obtain ⟨i,hi,ht⟩ := mem_iUnion₂.mp hp
    change (p 0,p 1) ∈ OrchardTubeArea.family (α*L)
      ((fun z : ℝ => z/L) '' (w '' (s : Set ι))) ρ
    refine mem_iUnion₂.mpr ⟨w i/L,⟨w i,⟨i,hi,rfl⟩,rfl⟩,?_⟩
    rw [← he i] at ht
    exact ht

lemma pairLift_quadrant_area (R : Plane ≃ₗᵢ[ℝ] Plane) (B : Set (ℝ × ℝ))
    (hB : MeasurableSet B) :
    (volume : Measure Plane).real (pairLift B ∩ R ⁻¹' Q) =
      (volume : Measure (ℝ × ℝ)).real (B ∩ rotatedQuadrant R) := by
  rw [pairLift_inter,measureReal_def,measureReal_def]
  unfold pairLift
  rw [MO334845BlockingRectangle.planeToPair_measurePreserving.measure_preimage
    (hB.inter (measurable_rotatedQuadrant R)).nullMeasurableSet]

/-- Normalized area of a finite ray family, in the exact coordinate convention
used by the geometric area theorem. -/
theorem tendsto_normalizedTubes_area {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (α ρ c d a b : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (hR : ∀ z, R z = MO334845BlockingRectangle.rotate c d z)
    (ha : a ∈ w '' (s : Set ι)) (hb : b ∈ w '' (s : Set ι))
    (hw : ∀ i ∈ s, a ≤ w i ∧ w i ≤ b) (ha1 : -1 ≤ a) (hb1 : b ≤ 1)
    (hα : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ) (hc : 0 < c) (hd : 0 < d)
    (hwidth : α*(b-a) ≤ 2*ρ) :
    Tendsto (fun L : ℝ => (volume : Measure Plane).real
      (normalizedTubes s w α L ρ ∩ R ⁻¹' Q)/L) atTop
      (𝓝 (2*ρ*α+(b-a)*α^2/2)) := by
  have hw' : w '' (s : Set ι) ⊆ Icc a b := by
    rintro z ⟨i,hi,rfl⟩
    exact hw i hi
  have he := OrchardTubeArea.tendsto_family_area ha hb hw' ha1 hb1 hα hα1 hρ hc hd hwidth
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [← normalizedTubes_coordinates s w α L ρ hα.le hL hρ,
    pairLift_quadrant_area R _ (OrchardTubeArea.family_open _ _ _).measurableSet,
    rotatedQuadrant_eq_coordinates c d R hR]
  unfold OrchardTubeArea.wedge
  ring

lemma tendsto_normalized_length (d : ℝ≥0) (hd : 0 < d) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun r : ℝ => t/((d : ℝ)*r^2)) (𝓝[>] 0) atTop := by
  have hpow : Tendsto (fun r : ℝ => (r⁻¹)^2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have hdR : (0 : ℝ) < d := hd
  convert hpow.const_mul_atTop (div_pos ht hdR) using 1
  ext r
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

/-- Exact finite-ray probability limit for any fixed finite set of normalized
heights satisfying the overlap condition. No whole-grid convexity is assumed. -/
theorem tendsto_scaled_finite_rays {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (intensity : ℝ≥0) (hi : 0 < intensity) (t : ℝ) (ht : 0 < t)
    (α ρ c d a b : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (hR : ∀ z, R z = MO334845BlockingRectangle.rotate c d z)
    (ha : a ∈ w '' (s : Set ι)) (hb : b ∈ w '' (s : Set ι))
    (hw : ∀ i ∈ s, a ≤ w i ∧ w i ≤ b) (ha1 : -1 ≤ a) (hb1 : b ≤ 1)
    (hα : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ) (hc : 0 < c) (hd : 0 < d)
    (hwidth : α*(b-a) ≤ 2*ρ) :
    Tendsto (fun r : ℝ => (orchardLaw intensity).real {ω | ∀ i ∈ s,
      RayClear ω (r • R (!₂[α*(t/((intensity : ℝ)*r^2)),α*w i] : Plane)) (r*ρ)})
      (𝓝[>] 0) (𝓝 (Real.exp (-t*(2*ρ*α+(b-a)*α^2/2)))) := by
  let L : ℝ → ℝ := fun r => t/((intensity : ℝ)*r^2)
  let B : ℝ → Set Plane := fun r => normalizedTubes s w α (L r) ρ
  have harea := (tendsto_normalizedTubes_area s w α ρ c d a b R hR ha hb hw ha1 hb1
    hα hα1 hρ hc hd hwidth).comp (tendsto_normalized_length intensity hi t ht)
  have hscale : ∀ᶠ r : ℝ in 𝓝[>] 0, L r ≠ 0 ∧ (intensity : ℝ)*r^2*L r = t := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have hiR : (0 : ℝ) < intensity := hi
    constructor
    · exact (div_pos ht (mul_pos hiR (sq_pos_of_pos hr))).ne'
    · dsimp [L]
      field_simp [hiR.ne',hr.ne']
  have hp := tendsto_transformed_void_normalized intensity id L (fun _ => R) B t
    (2*ρ*α+(b-a)*α^2/2) self_mem_nhdsWithin
    (Filter.Eventually.of_forall fun r =>
      ⟨normalizedTubes_measurable s w α (L r) ρ,normalizedTubes_bounded s w α (L r) ρ⟩)
    hscale harea
  apply hp.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  congr 1
  ext ω
  change OrchardAvoids (transformed r R (⋃ i ∈ s, tube (!₂[α*L r,α*w i] : Plane) ρ)) ω ↔ _
  rw [transformed_union_finset]
  simp_rw [transformed_tube r hr]
  exact (avoids_union_finset s (fun i => tube (r • R (!₂[α*L r,α*w i] : Plane)) (r*ρ)) ω).symm.trans
    (by simp only [RayClear,OrchardAvoids,tube,mem_ofPred_eq,not_exists,not_and,not_lt,L])

end
end MO334845GridProbability


/-!
Finite-grid probability identities for the private orchard argument.
The upper bound is universal. Equality assumes that the true grid indices
form an interval, in the one-step endpoint form `hchain` below.
No geometric or Poisson assertion is assumed implicitly.
-/

namespace MO334845Grid

open Set MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : ℕ → Set Ω)

def eventUnion (n : ℕ) : Set Ω := ⋃ i ∈ Finset.range n, A i

omit [MeasurableSpace Ω] in
lemma prefix_succ (n : ℕ) : eventUnion A (n+1) = eventUnion A n ∪ A n := by
  ext x
  simp only [eventUnion, Set.mem_iUnion, Finset.mem_range, Set.mem_union]
  constructor
  · rintro ⟨i,hi,hx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact Or.inl ⟨i,hi,hx⟩
    · exact Or.inr hx
  · rintro (⟨i,hi,hx⟩ | hx)
    · exact ⟨i,Nat.lt_succ_of_lt hi,hx⟩
    · exact ⟨n,Nat.lt_succ_self n,hx⟩

omit [MeasurableSpace Ω] in
lemma subset_prefix (n : ℕ) : A n ⊆ eventUnion A (n+1) := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),hx⟩⟩

/-- The expected number of runs of true events bounds their union probability. -/
theorem measure_prefix_add_adjacent_le (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    μ.real (eventUnion A (n+1)) +
        ∑ i ∈ Finset.range n, μ.real (A i ∩ A (i+1)) ≤
      ∑ i ∈ Finset.range (n+1), μ.real (A i) := by
  induction n with
  | zero => simp [eventUnion]
  | succ n ih =>
      have hu := measureReal_union_add_inter (μ := μ)
        (s := eventUnion A (n+1)) (hA (n+1))
      have hm : μ.real (A n ∩ A (n+1)) ≤
          μ.real (eventUnion A (n+1) ∩ A (n+1)) :=
        measureReal_mono (Set.inter_subset_inter_left _ (subset_prefix A n))
      rw [prefix_succ A (n+1), Finset.sum_range_succ,
        Finset.sum_range_succ (f := fun i => μ.real (A i))]
      linarith

omit [MeasurableSpace Ω] in
lemma prefix_inter_eq
    (hchain : ∀ i j, i ≤ j → A i ∩ A (j+1) ⊆ A j) (n : ℕ) :
    eventUnion A (n+1) ∩ A (n+1) = A n ∩ A (n+1) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hnext⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hi,hxi⟩ := Set.mem_iUnion.mp hi
    exact ⟨hchain i n (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) ⟨hxi,hnext⟩,hnext⟩
  · exact Set.inter_subset_inter_left _ (subset_prefix A n)

/-- Equality holds when hits cannot have a gap between a previous hit and a new hit. -/
theorem measure_prefix_add_adjacent_eq (hA : ∀ i, MeasurableSet (A i))
    (hchain : ∀ i j, i ≤ j → A i ∩ A (j+1) ⊆ A j) (n : ℕ) :
    μ.real (eventUnion A (n+1)) +
        ∑ i ∈ Finset.range n, μ.real (A i ∩ A (i+1)) =
      ∑ i ∈ Finset.range (n+1), μ.real (A i) := by
  induction n with
  | zero => simp [eventUnion]
  | succ n ih =>
      have hu := measureReal_union_add_inter (μ := μ)
        (s := eventUnion A (n+1)) (hA (n+1))
      rw [prefix_inter_eq A hchain n] at hu
      rw [prefix_succ A (n+1), Finset.sum_range_succ,
        Finset.sum_range_succ (f := fun i => μ.real (A i))]
      linarith

theorem measure_prefix_le (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    μ.real (eventUnion A (n+1)) ≤
      (∑ i ∈ Finset.range (n+1), μ.real (A i)) -
        ∑ i ∈ Finset.range n, μ.real (A i ∩ A (i+1)) := by
  have h := measure_prefix_add_adjacent_le μ A hA n
  linarith

/-- Constant marginal and adjacent-intersection probabilities give the grid formula. -/
theorem constant_grid_formula (hA : ∀ i, MeasurableSet (A i))
    (hchain : ∀ i j, i ≤ j → A i ∩ A (j+1) ⊆ A j)
    (p q : ℝ) (hp : ∀ i, μ.real (A i) = p)
    (hpq : ∀ i, μ.real (A i ∩ A (i+1)) = p*q) (n : ℕ) :
    μ.real (eventUnion A (n+1)) = p * (1 + n*(1-q)) := by
  have h := measure_prefix_add_adjacent_eq μ A hA hchain n
  simp only [hp,hpq,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  simp only [Nat.cast_add,Nat.cast_one] at h
  nlinarith

/-- Every failure of adjacent cancellation is witnessed by a skipped grid event. -/
theorem adjacent_error_bounds (n : ℕ) :
    0 ≤ μ.real (eventUnion A (n+1) ∩ A (n+1)) - μ.real (A n ∩ A (n+1)) ∧
      μ.real (eventUnion A (n+1) ∩ A (n+1)) - μ.real (A n ∩ A (n+1)) ≤
        ∑ i ∈ Finset.range n, μ.real ((A i ∩ A (n+1)) \ A n) := by
  have hlo : μ.real (A n ∩ A (n+1)) ≤
      μ.real (eventUnion A (n+1) ∩ A (n+1)) :=
    measureReal_mono (Set.inter_subset_inter_left _ (subset_prefix A n))
  have hs : eventUnion A (n+1) ∩ A (n+1) ⊆
      (A n ∩ A (n+1)) ∪ ⋃ i ∈ Finset.range n, ((A i ∩ A (n+1)) \ A n) := by
    rintro x ⟨hx,hnext⟩
    by_cases hn : x ∈ A n
    · exact Or.inl ⟨hn,hnext⟩
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hi,hxi⟩ := Set.mem_iUnion.mp hi
      have hin : i < n := by
        have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hne : i ≠ n := by rintro rfl; exact hn hxi
        exact lt_of_le_of_ne hle hne
      exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
        ⟨Finset.mem_range.mpr hin,⟨⟨hxi,hnext⟩,hn⟩⟩⟩)
  have h₁ := measureReal_mono (μ := μ) hs
  have h₂ := measureReal_union_le (μ := μ) (A n ∩ A (n+1))
    (⋃ i ∈ Finset.range n, ((A i ∩ A (n+1)) \ A n))
  have h₃ := measureReal_biUnion_finset_le (μ := μ) (Finset.range n)
    (fun i => (A i ∩ A (n+1)) \ A n)
  constructor <;> linarith

section Limits

open Filter
open scoped Topology

variable {X : Type*} (ν : X → Measure Ω) [∀ x, IsFiniteMeasure (ν x)]
    (E : X → ℕ → Set Ω) {l : Filter X}

/-- Pointwise interval structure is unnecessary: it suffices that every hole vanishes
in probability. This applies to geometrically perturbed grids before taking their limit. -/
theorem tendsto_prefix_of_vanishing_holes
    (hE : ∀ x i, MeasurableSet (E x i)) (p q : ℕ → ℝ) (n : ℕ)
    (hp : ∀ i, i ≤ n → Tendsto (fun x => (ν x).real (E x i)) l (𝓝 (p i)))
    (hq : ∀ i, i < n → Tendsto (fun x => (ν x).real (E x i ∩ E x (i+1))) l (𝓝 (q i)))
    (hhole : ∀ i j, i < j → j < n → Tendsto
      (fun x => (ν x).real ((E x i ∩ E x (j+1)) \ E x j)) l (𝓝 0)) :
    Tendsto (fun x => (ν x).real (eventUnion (E x) (n+1))) l
      (𝓝 ((∑ i ∈ Finset.range (n+1), p i) - ∑ i ∈ Finset.range n, q i)) := by
  revert hp hq hhole
  induction n with
  | zero =>
      intro hp _ _
      simpa [eventUnion] using hp 0 (Nat.zero_le _)
  | succ n ih =>
      intro hp hq hhole
      have hprev := ih
        (fun i hi => hp i (Nat.le.step hi))
        (fun i hi => hq i (Nat.lt_succ_of_lt hi))
        (fun i j hij hj => hhole i j hij (Nat.lt_succ_of_lt hj))
      have hsum : Tendsto
          (fun x => ∑ i ∈ Finset.range n,
            (ν x).real ((E x i ∩ E x (n+1)) \ E x n)) l (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.range n)
          (fun i hi => hhole i n (Finset.mem_range.mp hi) (Nat.lt_succ_self n))
      have herr : Tendsto (fun x =>
          (ν x).real (eventUnion (E x) (n+1) ∩ E x (n+1)) -
            (ν x).real (E x n ∩ E x (n+1))) l (𝓝 0) :=
        squeeze_zero (fun x => (adjacent_error_bounds (ν x) (E x) n).1)
          (fun x => (adjacent_error_bounds (ν x) (E x) n).2) hsum
      have hlim := ((hprev.add (hp (n+1) le_rfl)).sub (hq n (Nat.lt_succ_self n))).sub herr
      convert hlim using 1
      · ext x
        rw [prefix_succ (E x) (n+1)]
        have hu := measureReal_union_add_inter (μ := ν x)
          (s := eventUnion (E x) (n+1)) (hE x (n+1))
        linarith
      · congr 1
        rw [Finset.sum_range_succ, Finset.sum_range_succ (f := q)]
        ring

/-- Equal limits for an endpoint intersection and the corresponding triple
intersection imply disappearance of the intervening hole. -/
theorem tendsto_hole_of_same_intersection_limit
    (hE : ∀ x i, MeasurableSet (E x i)) (i j : ℕ) (v : ℝ)
    (hpair : Tendsto (fun x => (ν x).real (E x i ∩ E x (j+1))) l (𝓝 v))
    (htriple : Tendsto (fun x =>
      (ν x).real ((E x i ∩ E x (j+1)) ∩ E x j)) l (𝓝 v)) :
    Tendsto (fun x => (ν x).real ((E x i ∩ E x (j+1)) \ E x j)) l (𝓝 0) := by
  have h := hpair.sub htriple
  simp only [sub_self] at h
  convert h using 1
  ext x
  have he := measureReal_sdiff_add_inter (μ := ν x)
    (s := E x i ∩ E x (j+1)) (hE x j)
  linarith

theorem tendsto_constant_grid_of_vanishing_holes
    (hE : ∀ x i, MeasurableSet (E x i)) (p q : ℝ) (n : ℕ)
    (hp : ∀ i, i ≤ n → Tendsto (fun x => (ν x).real (E x i)) l (𝓝 p))
    (hpq : ∀ i, i < n → Tendsto
      (fun x => (ν x).real (E x i ∩ E x (i+1))) l (𝓝 (p*q)))
    (hhole : ∀ i j, i < j → j < n → Tendsto
      (fun x => (ν x).real ((E x i ∩ E x (j+1)) \ E x j)) l (𝓝 0)) :
    Tendsto (fun x => (ν x).real (eventUnion (E x) (n+1))) l
      (𝓝 (p * (1+n*(1-q)))) := by
  have h := tendsto_prefix_of_vanishing_holes ν E hE (fun _ => p) (fun _ => p*q)
    n hp hpq hhole
  convert h using 1
  congr 1
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

end Limits

end MO334845Grid


namespace MO334845GridProbability

open OMA.S_mo_334845 MO334845RayGeometry Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

def height (m i : ℕ) : ℝ := -1+2*(i:ℝ)/(m:ℝ)

def gridRay (d : ℝ≥0) (t : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (α ρ : ℝ) (m : ℕ) (r : ℝ) (i : ℕ) : Set Orchard :=
  {ω | RayClear ω (r • R (!₂[α*(t/((d:ℝ)*r^2)),α*height m i] : Plane)) (r*ρ)}

lemma measurable_gridRay (d : ℝ≥0) (t : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (α ρ : ℝ) (m : ℕ) (r : ℝ) (i : ℕ) :
    MeasurableSet (gridRay d t R α ρ m r i) := measurableSet_rayClear _ _

lemma height_le_height {m i j : ℕ} (hm : 0 < m) (hij : i ≤ j) :
    height m i ≤ height m j := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hijR : (i:ℝ) ≤ j := by exact_mod_cast hij
  unfold height
  have hh : 2*(i:ℝ)/(m:ℝ) ≤ 2*(j:ℝ)/(m:ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hmR.le
  linarith

lemma height_bounds {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    -1 ≤ height m i ∧ height m i ≤ 1 := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hiR : (i:ℝ) ≤ m := by exact_mod_cast hi
  unfold height
  constructor
  · have hh : 0 ≤ 2*(i:ℝ)/(m:ℝ) := by positivity
    linarith
  · have hh := (div_le_iff₀ hmR).mpr (show 2*(i:ℝ) ≤ 2*m by linarith)
    linarith

section Fixed

variable (d : ℝ≥0) (hd : 0 < d) (t : ℝ) (ht : 0 < t)
    (R : Plane ≃ₗᵢ[ℝ] Plane) (c e : ℝ)
    (hR : ∀ z, R z = MO334845BlockingRectangle.rotate c e z)
    (hc : 0 < c) (he : 0 < e)

include hd ht hR hc he

theorem tendsto_grid_intersection (α ρ : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hρ : 0 < ρ) (m : ℕ) (hm : 0 < m) (s : Finset ℕ) (l u : ℕ)
    (hl : l ∈ s) (hu : u ∈ s) (hs : ∀ i ∈ s, l ≤ i ∧ i ≤ u) (hum : u ≤ m)
    (hwidth : α*(height m u-height m l) ≤ 2*ρ) :
    Tendsto (fun r : ℝ => (orchardLaw d).real {ω | ∀ i ∈ s,
      ω ∈ gridRay d t R α ρ m r i}) (𝓝[>]0)
      (𝓝 (Real.exp (-t*(2*ρ*α+α^2*((u:ℝ)-(l:ℝ))/(m:ℝ))))) := by
  have hlu := (hs l hl).2
  have hh := tendsto_scaled_finite_rays s (height m) d hd t ht α ρ c e
    (height m l) (height m u) R hR
    (mem_image_of_mem _ hl) (mem_image_of_mem _ hu)
    (fun i hi => ⟨height_le_height hm (hs i hi).1,height_le_height hm (hs i hi).2⟩)
    (height_bounds hm (hlu.trans hum)).1 (height_bounds hm hum).2
    hα hα1 hρ hc he hwidth
  have hval : Real.exp (-t*(2*ρ*α+α^2*((u:ℝ)-(l:ℝ))/(m:ℝ))) =
      Real.exp (-t*(2*ρ*α+(height m u-height m l)*α^2/2)) := by
    congr 1
    unfold height
    ring
  rw [hval]
  exact hh

theorem tendsto_grid_singleton (α ρ : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hρ : 0 < ρ) (m : ℕ) (hm : 0 < m) (i : ℕ) (hi : i ≤ m) :
    Tendsto (fun r : ℝ => (orchardLaw d).real (gridRay d t R α ρ m r i))
      (𝓝[>]0) (𝓝 (Real.exp (-t*(2*ρ*α)))) := by
  simpa using tendsto_grid_intersection d hd t ht R c e hR hc he α ρ hα hα1 hρ
    m hm {i} i i (by simp) (by simp) (by simp) hi (by simp; positivity)

theorem tendsto_grid_pair (α ρ : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hρ : 0 < ρ) (m : ℕ) (hm : 0 < m) (i j : ℕ) (hij : i ≤ j) (hjm : j ≤ m)
    (hwidth : α*(height m j-height m i) ≤ 2*ρ) :
    Tendsto (fun r : ℝ => (orchardLaw d).real
      (gridRay d t R α ρ m r i ∩ gridRay d t R α ρ m r j))
      (𝓝[>]0) (𝓝 (Real.exp (-t*(2*ρ*α+α^2*((j:ℝ)-(i:ℝ))/(m:ℝ))))) := by
  simpa [Set.ext_iff] using tendsto_grid_intersection d hd t ht R c e hR hc he
    α ρ hα hα1 hρ m hm {i,j} i j (by simp) (by simp)
    (by intro k hk; simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact ⟨by omega,by omega⟩) hjm hwidth

theorem tendsto_grid_triple (α ρ : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hρ : 0 < ρ) (m : ℕ) (hm : 0 < m) (i j k : ℕ)
    (hij : i ≤ j) (hjk : j ≤ k) (hkm : k ≤ m)
    (hwidth : α*(height m k-height m i) ≤ 2*ρ) :
    Tendsto (fun r : ℝ => (orchardLaw d).real
      ((gridRay d t R α ρ m r i ∩ gridRay d t R α ρ m r k) ∩
        gridRay d t R α ρ m r j))
      (𝓝[>]0) (𝓝 (Real.exp (-t*(2*ρ*α+α^2*((k:ℝ)-(i:ℝ))/(m:ℝ))))) := by
  have hh := tendsto_grid_intersection d hd t ht R c e hR hc he
    α ρ hα hα1 hρ m hm {i,j,k} i k (by simp) (by simp)
    (by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact ⟨by omega,by omega⟩) hkm hwidth
  simpa only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq,
    Set.mem_ofPred_eq,← and_assoc,and_right_comm,Set.ofPred_and,Set.ofPred_mem_eq,
    Set.inter_right_comm] using hh

def fullGridProbability (m : ℕ) (r : ℝ) : ℝ :=
  (orchardLaw d).real (MO334845Grid.eventUnion (gridRay d t R 1 1 m r) (m+1))

theorem tendsto_fullGridProbability (m : ℕ) (hm : 0 < m) :
    Tendsto (fullGridProbability d t R m) (𝓝[>]0)
      (𝓝 (Real.exp (-2*t)*(1+(m:ℝ)*(1-Real.exp (-t/(m:ℝ)))))) := by
  have hw (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
      (1:ℝ)*(height m j-height m i) ≤ 2*1 := by
    have hb := height_bounds hm hi
    have hb' := height_bounds hm hj
    linarith
  apply MO334845Grid.tendsto_constant_grid_of_vanishing_holes
    (fun _ : ℝ => orchardLaw d) (gridRay d t R 1 1 m)
    (fun r i => measurable_gridRay d t R 1 1 m r i)
    (Real.exp (-2*t)) (Real.exp (-t/(m:ℝ))) m
  · intro i hi
    simpa [mul_comm] using tendsto_grid_singleton d hd t ht R c e hR hc he 1 1
      (by norm_num) le_rfl (by norm_num) m hm i hi
  · intro i hi
    have hh := tendsto_grid_pair d hd t ht R c e hR hc he 1 1
      (by norm_num) le_rfl (by norm_num) m hm i (i+1) (by omega) (by omega)
      (hw i (i+1) (by omega) (by omega))
    have hval : Real.exp (-2*t)*Real.exp (-t/(m:ℝ)) =
        Real.exp (-t*(2*1*1+1^2*(((i+1:ℕ):ℝ)-(i:ℝ))/(m:ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hval]
    exact hh
  · intro i j hij hjm
    apply MO334845Grid.tendsto_hole_of_same_intersection_limit
      (fun _ : ℝ => orchardLaw d) (gridRay d t R 1 1 m)
      (fun r k => measurable_gridRay d t R 1 1 m r k) i j
      (Real.exp (-t*(2*1*1+1^2*(((j+1:ℕ):ℝ)-(i:ℝ))/(m:ℝ))))
    · exact tendsto_grid_pair d hd t ht R c e hR hc he 1 1
        (by norm_num) le_rfl (by norm_num) m hm i (j+1) (by omega) (by omega)
        (hw i (j+1) (by omega) (by omega))
    · exact tendsto_grid_triple d hd t ht R c e hR hc he 1 1
        (by norm_num) le_rfl (by norm_num) m hm i j (j+1) hij.le (by omega) (by omega)
        (hw i (j+1) (by omega) (by omega))

def shortGridUpper (m : ℕ) (r : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (m+1), (orchardLaw d).real
    (gridRay d t R (1-1/(m:ℝ)) (1-2/(m:ℝ)) m r i)) -
  ∑ i ∈ Finset.range m, (orchardLaw d).real
    (gridRay d t R (1-1/(m:ℝ)) (1-2/(m:ℝ)) m r i ∩
      gridRay d t R (1-1/(m:ℝ)) (1-2/(m:ℝ)) m r (i+1))

theorem tendsto_shortGridUpper (m : ℕ) (hm : 3 ≤ m) :
    Tendsto (shortGridUpper d t R m) (𝓝[>]0)
      (𝓝 (Real.exp (-2*(1-1/(m:ℝ))*(1-2/(m:ℝ))*t)*
        (1+(m:ℝ)*(1-Real.exp (-((1-1/(m:ℝ))^2*t/(m:ℝ))))))) := by
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  let α : ℝ := 1-1/(m:ℝ)
  let ρ : ℝ := 1-2/(m:ℝ)
  have hα : 0 < α := by
    dsimp [α]
    have hh := (div_lt_one hm0).mpr (show (1:ℝ) < m by linarith)
    linarith
  have hα1 : α ≤ 1 := by
    dsimp [α]
    have hh : (0:ℝ) ≤ 1/(m:ℝ) := by positivity
    linarith
  have hρ : 0 < ρ := by
    dsimp [ρ]
    have hh := (div_lt_one hm0).mpr (show (2:ℝ) < m by linarith)
    linarith
  have hw (i : ℕ) : α*(height m (i+1)-height m i) ≤ 2*ρ := by
    have heq : height m (i+1)-height m i = 2/(m:ℝ) := by
      dsimp [height]
      push_cast
      ring
    rw [heq]
    have hh := mul_le_mul_of_nonneg_right hα1 (by positivity : (0:ℝ) ≤ 2/(m:ℝ))
    have hthree : (3:ℝ)/(m:ℝ) ≤ 1 := (div_le_one hm0).mpr hmR
    dsimp [ρ]
    simp only [div_eq_mul_inv] at hh hthree ⊢
    linarith
  let p := Real.exp (-t*(2*ρ*α))
  let q := Real.exp (-(α^2*t/(m:ℝ)))
  have hp (i : ℕ) (hi : i ∈ Finset.range (m+1)) :
      Tendsto (fun r : ℝ => (orchardLaw d).real (gridRay d t R α ρ m r i))
        (𝓝[>]0) (𝓝 p) :=
    tendsto_grid_singleton d hd t ht R c e hR hc he α ρ hα hα1 hρ m (by omega)
      i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hpq (i : ℕ) (hi : i ∈ Finset.range m) :
      Tendsto (fun r : ℝ => (orchardLaw d).real
        (gridRay d t R α ρ m r i ∩ gridRay d t R α ρ m r (i+1)))
        (𝓝[>]0) (𝓝 (p*q)) := by
    have hh := tendsto_grid_pair d hd t ht R c e hR hc he α ρ hα hα1 hρ m (by omega)
      i (i+1) (by omega) (Nat.succ_le_iff.mpr (Finset.mem_range.mp hi)) (hw i)
    have hval : p*q = Real.exp (-t*(2*ρ*α+α^2*(((i+1:ℕ):ℝ)-(i:ℝ))/(m:ℝ))) := by
      dsimp [p,q]
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hval]
    exact hh
  have hh := (tendsto_finsetSum (Finset.range (m+1)) hp).sub
    (tendsto_finsetSum (Finset.range m) hpq)
  have heq : p = Real.exp (-2*(1-1/(m:ℝ))*(1-2/(m:ℝ))*t) := by
    dsimp [p,α,ρ]
    congr 1
    ring
  have hval : (∑ _i ∈ Finset.range (m+1), p) - (∑ _i ∈ Finset.range m, p*q) =
      Real.exp (-2*(1-1/(m:ℝ))*(1-2/(m:ℝ))*t)*
        (1+(m:ℝ)*(1-Real.exp (-((1-1/(m:ℝ))^2*t/(m:ℝ))))) := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [heq]
    dsimp [q,α]
    ring
  rw [hval] at hh
  exact hh

end Fixed
end
end MO334845GridProbability


namespace MO334845GridConclusion

open Filter Set MeasureTheory OMA.S_mo_334845 MO334845Measurable
open scoped Topology ENNReal NNReal

noncomputable def gridLower (t : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-2*t) * (1+(m:ℝ)*(1-Real.exp (-t/(m:ℝ))))

noncomputable def gridUpper (t : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-2*(1-1/(m:ℝ))*(1-2/(m:ℝ))*t) *
    (1+(m:ℝ)*(1-Real.exp (-((1-1/(m:ℝ))^2*t)/(m:ℝ))))

/-- Version with a varying numerator, needed for the truncated grid. -/
theorem tendsto_scaled_exp_difference {f : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : Tendsto f atTop (𝓝 t)) :
    Tendsto (fun m : ℕ => (m:ℝ)*(1-Real.exp (-f m/(m:ℝ)))) atTop (𝓝 t) := by
  have hder : HasDerivAt (fun x : ℝ => 1-Real.exp (-x)) 1 0 := by
    simpa using ((hasDerivAt_neg (0:ℝ)).exp.const_sub 1)
  have hpos : ∀ᶠ m : ℕ in atTop, 0 < f m := (tendsto_order.mp hf).1 0 ht
  have hzero : Tendsto (fun m : ℕ => f m/(m:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hf.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hu : Tendsto (fun m : ℕ => f m/(m:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hzero,?_⟩
    filter_upwards [hpos,eventually_ge_atTop (1:ℕ)] with m hm hmn
    exact div_pos hm (by exact_mod_cast (show 0 < m by omega))
  have hratio : Tendsto (fun m : ℕ =>
      (1-Real.exp (-(f m/(m:ℝ))))/(f m/(m:ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
      hder.tendsto_slope_zero_right.comp hu
  have hresult : Tendsto (fun m : ℕ =>
      ((1-Real.exp (-(f m/(m:ℝ))))/(f m/(m:ℝ)))*f m) atTop (𝓝 t) := by
    simpa using hratio.mul hf
  apply hresult.congr'
  filter_upwards [hpos,eventually_ge_atTop (1:ℕ)] with m hm hmn
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [neg_div]
  field_simp [hm0,hm.ne']

theorem tendsto_gridLower (t : ℝ) (ht : 0 < t) :
    Tendsto (gridLower t) atTop (𝓝 ((1+t)*Real.exp (-2*t))) := by
  unfold gridLower
  have h := ((tendsto_const_nhds (x := (1:ℝ))).add
    (tendsto_scaled_exp_difference ht (tendsto_const_nhds (x := t)))).const_mul
      (Real.exp (-2*t))
  simpa only [mul_comm] using h

theorem tendsto_gridUpper (t : ℝ) (ht : 0 < t) :
    Tendsto (gridUpper t) atTop (𝓝 ((1+t)*Real.exp (-2*t))) := by
  unfold gridUpper
  have hi := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hα : Tendsto (fun m : ℕ => 1-1/(m:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hi
  have hρ : Tendsto (fun m : ℕ => 1-2/(m:ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1:ℝ))).sub (hi.const_mul 2)
  have hf : Tendsto (fun m : ℕ => (1-1/(m:ℝ))^2*t) atTop (𝓝 t) := by
    simpa using (hα.pow 2).mul_const t
  have hcoef : Tendsto (fun m : ℕ => -2*(1-1/(m:ℝ))*(1-2/(m:ℝ))*t)
      atTop (𝓝 (-2*t)) := by
    simpa using ((hα.const_mul (-2)).mul hρ).mul_const t
  have he := (Real.continuous_exp.tendsto (-2*t)).comp hcoef
  have hh := he.mul ((tendsto_const_nhds (x := (1:ℝ))).add (tendsto_scaled_exp_difference ht hf))
  simpa only [Function.comp_apply,mul_comm] using hh

/-- The two successive limits are handled directly by order neighbourhoods. -/
theorem tendsto_of_grid_sandwich {X : Type*} (l : Filter X) (P : X → ℝ)
    (L U : ℕ → X → ℝ) (t : ℝ) (ht : 0 < t)
    (hL : ∀ m : ℕ, 3 ≤ m → Tendsto (L m) l (𝓝 (gridLower t m)))
    (hU : ∀ m : ℕ, 3 ≤ m → Tendsto (U m) l (𝓝 (gridUpper t m)))
    (hb : ∀ m : ℕ, 3 ≤ m → ∀ᶠ x in l, L m x ≤ P x ∧ P x ≤ U m x) :
    Tendsto P l (𝓝 ((1+t)*Real.exp (-2*t))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he := (tendsto_order.mp (tendsto_gridLower t ht)).1 a ha
    obtain ⟨m,ham,hm⟩ := (he.and (eventually_ge_atTop (3:ℕ))).exists
    filter_upwards [(tendsto_order.mp (hL m hm)).1 a ham,hb m hm] with x hx hbx
    exact hx.trans_le hbx.1
  · intro b hb'
    have he := (tendsto_order.mp (tendsto_gridUpper t ht)).2 b hb'
    obtain ⟨m,hmb,hm⟩ := (he.and (eventually_ge_atTop (3:ℕ))).exists
    filter_upwards [(tendsto_order.mp (hU m hm)).2 b hmb,hb m hm] with x hx hbx
    exact hbx.2.trans_lt hx

/-- Directional convergence of the actual insertion probability gives H2's angular limit. -/
theorem angularAverage_limit_of_directional (d : ℝ≥0) (t : ℝ)
    (hdir : ∀ θ ∈ Ioo 0 (Real.pi/2), Tendsto (fun r : ℝ =>
      insertionProbability (orchardLaw d)
        (!₂[(t/((d:ℝ)*r))*Real.cos θ,(t/((d:ℝ)*r))*Real.sin θ] : Plane) r)
      (𝓝[>] 0) (𝓝 ((1+t)*Real.exp (-2*t)))) :
    Tendsto (fun r : ℝ => angularAverage (orchardLaw d) d r t)
      (𝓝[>] 0) (𝓝 (t*(1+t)*Real.exp (-2*t))) := by
  let P := fun (r θ : ℝ) => insertionProbability (orchardLaw d)
    (!₂[(t/((d:ℝ)*r))*Real.cos θ,(t/((d:ℝ)*r))*Real.sin θ] : Plane) r
  have hm (r : ℝ) : AEStronglyMeasurable (P r) (volume.restrict (Ioo 0 (Real.pi/2))) := by
    have hh : Measurable (fun θ : ℝ =>
        ((!₂[(t/((d:ℝ)*r))*Real.cos θ,(t/((d:ℝ)*r))*Real.sin θ] : Plane),r)) := by fun_prop
    exact ((measurable_insertionProbability (orchardLaw d)).comp hh).aestronglyMeasurable
  have hb (r θ : ℝ) : ‖P r θ‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ P r θ from measureReal_nonneg)]
    exact measureReal_le_one
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioo 0 (Real.pi/2))) (fun _ : ℝ => (1:ℝ))
    (Eventually.of_forall hm)
    (Eventually.of_forall fun r => ae_of_all _ (hb r))
    (integrableOn_const (C := (1:ℝ)) (by simp [Real.volume_Ioo]))
    ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun θ hθ => hdir θ hθ)
  have hc : (∫ _θ : ℝ in Ioo 0 (Real.pi/2), (1+t)*Real.exp (-2*t)) =
      (Real.pi/2)*((1+t)*Real.exp (-2*t)) := by
    rw [setIntegral_const,Real.volume_real_Ioo_of_le (by positivity)]
    simp
  rw [hc] at hi
  have hh := hi.const_mul ((2/Real.pi)*t)
  have he : ((2/Real.pi)*t)*((Real.pi/2)*((1+t)*Real.exp (-2*t))) =
      t*(1+t)*Real.exp (-2*t) := by field_simp
  rw [he] at hh
  exact hh

/-- Exact H2 target, conditional only on the finite-grid estimates still supplied
by the geometric and probabilistic modules. -/
theorem H2_of_grid_bounds
    (hgrid : ∀ (d : ℝ≥0), 0 < d → ∀ t : ℝ, 0 < t →
      ∀ θ ∈ Ioo 0 (Real.pi/2), ∃ L U : ℕ → ℝ → ℝ,
        (∀ m : ℕ, 3 ≤ m → Tendsto (L m) (𝓝[>] 0) (𝓝 (gridLower t m))) ∧
        (∀ m : ℕ, 3 ≤ m → Tendsto (U m) (𝓝[>] 0) (𝓝 (gridUpper t m))) ∧
        ∀ m : ℕ, 3 ≤ m → ∀ᶠ r : ℝ in 𝓝[>] 0,
          L m r ≤ insertionProbability (orchardLaw d)
            (!₂[(t/((d:ℝ)*r))*Real.cos θ,(t/((d:ℝ)*r))*Real.sin θ] : Plane) r ∧
          insertionProbability (orchardLaw d)
            (!₂[(t/((d:ℝ)*r))*Real.cos θ,(t/((d:ℝ)*r))*Real.sin θ] : Plane) r ≤ U m r) :
    OMA.R_mo_334845_R1.H2 := by
  intro d hd F t ht
  apply angularAverage_limit_of_directional d t
  intro θ hθ
  obtain ⟨L,U,hL,hU,hb⟩ := hgrid d hd t ht θ hθ
  exact tendsto_of_grid_sandwich (𝓝[>] 0) _ L U t ht hL hU hb

end MO334845GridConclusion

namespace MO334845PhysicalGrid

open OMA.S_mo_334845 MO334845Measurable MO334845RayGeometry
  MO334845GridProbability Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

def polarRotation (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  MO334845BlockingRectangle.rotation (Real.cos θ) (Real.sin θ)
    (by nlinarith [Real.sin_sq_add_cos_sq θ])

lemma polarRotation_axis (θ s : ℝ) :
    polarRotation θ (!₂[s,0] : Plane) = !₂[s*Real.cos θ,s*Real.sin θ] := by
  ext i
  fin_cases i <;> simp [polarRotation,MO334845BlockingRectangle.rotation,
    MO334845BlockingRectangle.rotate,mul_comm]

lemma full_endpoint (d : ℝ≥0) (hd : (d:ℝ) ≠ 0) (t r : ℝ) (hr : r ≠ 0)
    (R : Plane ≃ₗᵢ[ℝ] Plane) (m j : ℕ) :
    R (gridEnd (t/((d:ℝ)*r)) r m j) =
      r • R (!₂[1*(t/((d:ℝ)*r^2)),1*height m j] : Plane) := by
  rw [← map_smul]
  congr 1
  ext i
  fin_cases i <;> simp [gridEnd,gridHeight,height]
  · field_simp [hd,hr]
  · ring

lemma short_endpoint (d : ℝ≥0) (hd : (d:ℝ) ≠ 0) (t r : ℝ) (hr : r ≠ 0)
    (R : Plane ≃ₗᵢ[ℝ] Plane) (m j : ℕ) :
    R (shortGridEnd (t/((d:ℝ)*r)) r m j) =
      r • R (!₂[(1-1/(m:ℝ))*(t/((d:ℝ)*r^2)),
        (1-1/(m:ℝ))*height m j] : Plane) := by
  rw [← map_smul]
  congr 1
  ext i
  fin_cases i <;> simp [shortGridEnd,gridHeight,height]
  · field_simp [hd,hr]
  · ring

lemma eventually_geometry_scale (d : ℝ≥0) (hd : 0 < d)
    (t : ℝ) (ht : 0 < t) (m : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ ((m:ℝ)+1)*r ≤ t/((d:ℝ)*r) := by
  have hz : Tendsto (fun r : ℝ => (((m:ℝ)+1)*(d:ℝ))*r^2)
      (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 (0:ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hi.pow 2).const_mul (((m:ℝ)+1)*(d:ℝ))
  have he := (tendsto_order.mp hz).2 t ht
  filter_upwards [self_mem_nhdsWithin,he] with r hr hsmall
  refine ⟨hr,?_⟩
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  apply (le_div_iff₀ (mul_pos hdR hr)).mpr
  nlinarith

theorem physical_grid_bounds (d : ℝ≥0) (hd : 0 < d) (t θ : ℝ) (ht : 0 < t)
    (m : ℕ) (hm : 3 ≤ m) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      fullGridProbability d t (polarRotation θ) m r ≤
        insertionProbability (orchardLaw d)
          (!₂[(t/((d:ℝ)*r))*Real.cos θ,(t/((d:ℝ)*r))*Real.sin θ] : Plane) r ∧
      insertionProbability (orchardLaw d)
          (!₂[(t/((d:ℝ)*r))*Real.cos θ,(t/((d:ℝ)*r))*Real.sin θ] : Plane) r ≤
        shortGridUpper d t (polarRotation θ) m r := by
  filter_upwards [eventually_geometry_scale d hd t ht m] with r hr
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hfar : r < t/((d:ℝ)*r) := by nlinarith [hr.1,hr.2]
  have hfull := grid_event_subset_visible (polarRotation θ) hr.1 hfar
    (show 0 < m by omega)
  have hshort := visible_subset_short_grid_event (polarRotation θ) hr.1 hm hr.2
  have hfull' : MO334845Grid.eventUnion (gridRay d t (polarRotation θ) 1 1 m r) (m+1) ⊆
      {ω | InsertionVisible ω
        (!₂[(t/((d:ℝ)*r))*Real.cos θ,(t/((d:ℝ)*r))*Real.sin θ] : Plane) r} := by
    simpa only [MO334845Grid.eventUnion,gridRay,
      full_endpoint d hdR.ne' t r hr.1.ne',polarRotation_axis,mul_one] using hfull
  have hshort' : {ω | InsertionVisible ω
        (!₂[(t/((d:ℝ)*r))*Real.cos θ,(t/((d:ℝ)*r))*Real.sin θ] : Plane) r} ⊆
      MO334845Grid.eventUnion
        (gridRay d t (polarRotation θ) (1-1/(m:ℝ)) (1-2/(m:ℝ)) m r) (m+1) := by
    simpa only [MO334845Grid.eventUnion,gridRay,
      short_endpoint d hdR.ne' t r hr.1.ne',polarRotation_axis] using hshort
  constructor
  · exact measureReal_mono hfull'
  · exact (measureReal_mono hshort').trans
      (MO334845Grid.measure_prefix_le (orchardLaw d) _
        (fun i => measurable_gridRay d t (polarRotation θ) _ _ m r i) m)

end
end MO334845PhysicalGrid

namespace MO334845GridConclusion

open OMA.S_mo_334845 MO334845GridProbability MO334845PhysicalGrid
  Set Filter Topology
open scoped NNReal

theorem H2_complete : OMA.R_mo_334845_R1.H2 := by
  apply H2_of_grid_bounds
  intro d hd t ht θ hθ
  let R := polarRotation θ
  have hR : ∀ z, R z = MO334845BlockingRectangle.rotate (Real.cos θ) (Real.sin θ) z :=
    fun _ => rfl
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  refine ⟨fullGridProbability d t R,shortGridUpper d t R,?_,?_,?_⟩
  · intro m hm
    exact tendsto_fullGridProbability d hd t ht R _ _ hR hc hs m (by omega)
  · intro m hm
    simpa only [gridUpper,neg_div] using
      tendsto_shortGridUpper d hd t ht R _ _ hR hc hs m hm
  · intro m hm
    exact physical_grid_bounds d hd t θ ht m hm

theorem orchard_main : type_of% @OMA.S_mo_334845.main :=
  OMA.R_mo_334845_R1.main MO334845H1Private.solution H2_complete

end MO334845GridConclusion


theorem OMA.solution : type_of% @OMA.S_mo_334845.main :=
  MO334845GridConclusion.orchard_main

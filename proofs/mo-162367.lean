import OMAStatements.S_mo_162367

/- Crux. In every universe u there exist a compact Hausdorff complex two-manifold X
   of type Type u with a Borel measurable structure, a finite positive smooth volume
   measure Ω, a trivializing cover U, and an ample holomorphic line bundle L on U.
   For every natural m the space of global sections of L^m is finite dimensional.
   There also exist three global sections A, B, C of L, one frame r of U, and an
   affine parametrization φ : ℂ × ℂ → X continuous at (0,0) such that, for every
   z : ℂ × ℂ, φ z belongs to U.domain r and the values of A, B, C in frame r
   at φ z are z.1, z.2, 1, respectively. The intended data are the product of
   two projective lines with L = O(1,1) and its standard affine chart. -/

open OMA.S_mo_162367 MeasureTheory Filter Set
open scoped BigOperators ContDiff ENNReal Manifold Topology

universe u

namespace OMA
namespace MO162367

private structure CounterexampleData where
  X : Type u
  [top : TopologicalSpace X]
  [hausdorff : T2Space X]
  [compact : CompactSpace X]
  [charts : ChartedSpace (Fin 2 → ℂ) X]
  [manifold : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ∞ X]
  [measurable : MeasurableSpace X]
  [borel : BorelSpace X]
  Ω : Measure X
  hΩ : IsVolumeFormMeasure (d := 2) Ω
  finiteVolume : Ω Set.univ < ⊤
  U : TrivializingCover X
  L : HolomorphicLineBundle (d := 2) U
  ample : IsAmple L
  finiteSections : ∀ m : ℕ, Module.Finite ℂ
    (globalSections (d := 2) U (fun a b x => L.transition a b x ^ m))
  A : globalSections (d := 2) U L.transition
  B : globalSections (d := 2) U L.transition
  C : globalSections (d := 2) U L.transition
  frame : X
  affine : ℂ × ℂ → X
  continuousAffine : ContinuousAt affine (0, 0)
  memFrame : ∀ z, affine z ∈ U.domain frame
  coordA : ∀ z, A.val frame (affine z) = z.1
  coordB : ∀ z, B.val frame (affine z) = z.2
  coordC : ∀ z, C.val frame (affine z) = 1

noncomputable section

private def sphereSwap (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim ((0 : ℂ) : OnePoint ℂ)
    (fun z => if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ))

private theorem sphereSwap_infty : sphereSwap OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) :=
  rfl

private theorem sphereSwap_coe (z : ℂ) : sphereSwap (z : OnePoint ℂ) =
    if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ) :=
  rfl

private theorem sphereSwap_involutive : Function.Involutive sphereSwap := by
  intro x
  cases x using OnePoint.rec with
  | infty => simp [sphereSwap_infty, sphereSwap_coe]
  | coe z =>
    by_cases hz : z = 0
    · simp [sphereSwap_coe, sphereSwap_infty, hz]
    · simp [sphereSwap_coe, hz]

private theorem continuous_sphereSwap : Continuous sphereSwap := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x using OnePoint.rec with
  | infty =>
    apply OnePoint.continuousAt_infty'.2
    rw [sphereSwap_infty, coclosedCompact_eq_cocompact]
    have h : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (cocompact ℂ)
        (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact OnePoint.continuous_coe.continuousAt.tendsto.comp tendsto_inv₀_cobounded
    refine h.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    simp [sphereSwap_coe, show z ≠ 0 from hz]
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    by_cases hz : z = 0
    · subst z
      rw [← continuousWithinAt_compl_self]
      have h : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] (0 : ℂ))
          (𝓝 (OnePoint.infty : OnePoint ℂ)) :=
        OnePoint.tendsto_coe_infty.comp (by
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
          exact tendsto_inv₀_nhdsNE_zero)
      change Tendsto (sphereSwap ∘ ((↑) : ℂ → OnePoint ℂ)) _
        (𝓝 (sphereSwap ((0 : ℂ) : OnePoint ℂ)))
      rw [sphereSwap_coe, if_pos rfl]
      refine h.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)] with w hw
      simp [Function.comp_apply, sphereSwap_coe, show w ≠ 0 from hw]
    · refine (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)).congr ?_
      filter_upwards [eventually_ne_nhds hz] with w hw
      simp [Function.comp_apply, sphereSwap_coe, hw]

private def sphereSwapHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toEquiv := sphereSwap_involutive.toPerm
  continuous_toFun := continuous_sphereSwap
  continuous_invFun := continuous_sphereSwap

private abbrev Sphere := ULift.{u} (OnePoint ℂ)
private abbrev Surface := Fin 2 → Sphere.{u}
private abbrev Pattern := Fin 2 → Bool

private def sphereEmbedding : OpenPartialHomeomorph ℂ (OnePoint ℂ) :=
  OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph (↑)

private def sphereParam (b : Bool) : OpenPartialHomeomorph ℂ Sphere.{u} :=
  (if b then sphereEmbedding.trans sphereSwapHomeomorph.toOpenPartialHomeomorph
    else sphereEmbedding).trans Homeomorph.ulift.symm.toOpenPartialHomeomorph

private theorem sphereParam_source (b : Bool) :
    (sphereParam.{u} b).source = univ := by
  cases b <;> simp [sphereParam, sphereEmbedding]

private theorem sphereParam_false (z : ℂ) :
    sphereParam.{u} false z = ULift.up (z : OnePoint ℂ) := rfl

private theorem sphereParam_true (z : ℂ) :
    sphereParam.{u} true z = ULift.up (sphereSwap (z : OnePoint ℂ)) := rfl

private theorem sphereParam_target (b : Bool) :
    (sphereParam.{u} b).target = range (sphereParam.{u} b) := by
  rw [← (sphereParam b).image_source_eq_target, sphereParam_source, image_univ]

private theorem sphereParam_flip (b : Bool) {z : ℂ} (hz : z ≠ 0) :
    sphereParam.{u} (!b) z⁻¹ = sphereParam.{u} b z := by
  cases b <;> simp [sphereParam_false, sphereParam_true, sphereSwap_coe, hz]

private theorem sphereParam_zero_ne (b : Bool) (z : ℂ) :
    sphereParam.{u} b 0 ≠ sphereParam.{u} (!b) z := by
  cases b <;> by_cases hz : z = 0 <;>
    simp [sphereParam_false, sphereParam_true, sphereSwap_coe, hz, eq_comm]

private theorem sphereParam_mem (b c : Bool) (z : ℂ) :
    sphereParam.{u} b z ∈ (sphereParam.{u} c).target ↔ b = c ∨ z ≠ 0 := by
  rw [sphereParam_target]
  by_cases h : b = c
  · subst c
    simp
  have hc : c = !b := by cases b <;> cases c <;> simp_all
  subst c
  simp only [h, false_or, mem_range]
  constructor
  · rintro ⟨w, hw⟩ rfl
    exact sphereParam_zero_ne b w hw.symm
  · intro hz
    exact ⟨z⁻¹, sphereParam_flip b hz⟩

private theorem sphereParam_inv (b c : Bool) (z : ℂ)
    (hz : sphereParam.{u} b z ∈ (sphereParam.{u} c).target) :
    (sphereParam.{u} c).symm (sphereParam.{u} b z) = if b = c then z else z⁻¹ := by
  have inv (w : ℂ) : (sphereParam.{u} c).symm (sphereParam.{u} c w) = w :=
    (sphereParam c).left_inv (by rw [sphereParam_source]; trivial)
  by_cases h : b = c
  · subst b
    simpa using inv z
  · have hc : c = !b := by cases b <;> cases c <;> simp_all
    have hn := ((sphereParam_mem b c z).mp hz).resolve_left h
    exact (if_neg h).symm ▸ by simpa only [hc, sphereParam_flip b hn] using inv z⁻¹

private def spherePattern (x : Sphere.{u}) : Bool := by
  classical
  exact if x.down = OnePoint.infty then true else false

private def patternAt (x : Surface.{u}) : Pattern :=
  fun i => spherePattern (x i)

private theorem sphereParam_covers (x : Sphere.{u}) :
    x ∈ (sphereParam.{u} (spherePattern x)).target := by
  rw [sphereParam_target]
  rcases x with ⟨x⟩
  cases x using OnePoint.rec with
  | infty =>
    exact ⟨0, by simp [spherePattern, sphereParam_true, sphereSwap_coe]⟩
  | coe z =>
    exact ⟨z, by simp [spherePattern, sphereParam_false]⟩

private def surfaceParam (b : Pattern) :
    OpenPartialHomeomorph (Fin 2 → ℂ) Surface.{u} :=
  OpenPartialHomeomorph.pi (fun i => sphereParam (b i))

private def surfaceChart (b : Pattern) :
    OpenPartialHomeomorph Surface.{u} (Fin 2 → ℂ) :=
  (surfaceParam b).symm

private theorem surfaceParam_source (b : Pattern) :
    (surfaceParam.{u} b).source = univ := by
  ext z
  change (∀ i : Fin 2, i ∈ (univ : Set (Fin 2)) → z i ∈ (sphereParam.{u} (b i)).source) ↔ _
  simp [sphereParam_source]

private theorem surfaceChart_mem (b : Pattern) (x : Surface.{u}) :
    x ∈ (surfaceChart b).source ↔ ∀ i, x i ∈ (sphereParam (b i)).target := by
  change (∀ i : Fin 2, i ∈ (univ : Set (Fin 2)) → x i ∈ (sphereParam.{u} (b i)).target) ↔ _
  simp

private instance surfaceCharts : ChartedSpace (Fin 2 → ℂ) Surface.{u} where
  atlas := range surfaceChart
  chartAt x := surfaceChart (patternAt x)
  mem_chart_source x := (surfaceChart_mem _ x).2 fun i => sphereParam_covers (x i)
  chart_mem_atlas x := mem_range_self (patternAt x)

private theorem surfaceChart_change (b c : Pattern) (z : Fin 2 → ℂ)
    (hz : surfaceParam b z ∈ (surfaceChart.{u} c).source) (i : Fin 2) :
    surfaceChart.{u} c (surfaceParam b z) i =
      if b i = c i then z i else (z i)⁻¹ :=
  sphereParam_inv (b i) (c i) (z i) ((surfaceChart_mem _ _).1 hz i)

private theorem surfaceChart_change_ne (b c : Pattern) (z : Fin 2 → ℂ)
    (hz : surfaceParam b z ∈ (surfaceChart.{u} c).source) (i : Fin 2)
    (h : b i ≠ c i) : z i ≠ 0 :=
  ((sphereParam_mem (b i) (c i) (z i)).1 ((surfaceChart_mem _ _).1 hz i)).resolve_left h

private instance surfaceManifold : IsManifold 𝓘(ℂ, Fin 2 → ℂ) ∞ Surface.{u} := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, preimage_id, range_id, inter_univ]
  apply contDiffOn_pi.2
  intro i
  have hmem (z : Fin 2 → ℂ) (hz : z ∈ ((surfaceChart.{u} b).symm ≫ₕ surfaceChart c).source) :
      surfaceParam b z ∈ (surfaceChart.{u} c).source := hz.2
  by_cases h : b i = c i
  · refine (contDiff_apply ℂ ℂ i).contDiffOn.congr ?_
    intro z hz
    exact (surfaceChart_change b c z (hmem z hz) i).trans (if_pos h)
  · refine ((contDiff_apply ℂ ℂ i).contDiffOn.inv
      (fun z hz => surfaceChart_change_ne b c z (hmem z hz) i h)).congr ?_
    intro z hz
    exact (surfaceChart_change b c z (hmem z hz) i).trans (if_neg h)

private theorem surfaceParam_mem (a b : Pattern) (z : Fin 2 → ℂ) :
    surfaceParam a z ∈ (surfaceChart.{u} b).source ↔
      ∀ i, a i = b i ∨ z i ≠ 0 := by
  rw [surfaceChart_mem]
  exact forall_congr' (fun i => sphereParam_mem (a i) (b i) (z i))

private theorem surfaceParam_rightInv {b : Pattern} {x : Surface.{u}}
    (hx : x ∈ (surfaceChart b).source) :
    surfaceParam b (surfaceChart b x) = x :=
  (surfaceParam b).right_inv hx

private theorem surfaceParam_leftInv (b : Pattern) (z : Fin 2 → ℂ) :
    surfaceChart.{u} b (surfaceParam b z) = z :=
  (surfaceParam b).left_inv (by rw [surfaceParam_source]; trivial)

private theorem surfaceChart_change_at {a b : Pattern} {x : Surface.{u}}
    (ha : x ∈ (surfaceChart a).source) (hb : x ∈ (surfaceChart b).source) (i : Fin 2) :
    surfaceChart b x i = if a i = b i then surfaceChart a x i else (surfaceChart a x i)⁻¹ := by
  have hr := surfaceParam_rightInv ha
  have hc := surfaceChart_change a b (surfaceChart a x) (hr.symm ▸ hb) i
  rwa [hr] at hc

private def factor (a b : Bool) (z : ℂ) : ℂ := if a = b then 1 else z

private def homogeneous (a b : Pattern) (z : Fin 2 → ℂ) : ℂ :=
  ∏ i, factor (a i) (b i) (z i)

private theorem homogeneous_self (a : Pattern) (z : Fin 2 → ℂ) : homogeneous a a z = 1 := by
  simp [homogeneous, factor]

private theorem homogeneous_ne_iff (a b : Pattern) (z : Fin 2 → ℂ) :
    homogeneous a b z ≠ 0 ↔ ∀ i, a i = b i ∨ z i ≠ 0 := by
  rw [homogeneous, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' (fun i => by by_cases h : a i = b i <;> simp [factor, h])

private theorem homogeneous_chart_ne {a b : Pattern} {x : Surface.{u}}
    (ha : x ∈ (surfaceChart a).source) :
    homogeneous a b (surfaceChart a x) ≠ 0 ↔ x ∈ (surfaceChart b).source := by
  rw [homogeneous_ne_iff, ← surfaceParam_mem a b, surfaceParam_rightInv ha]

private theorem homogeneous_change {a b : Pattern} {x : Surface.{u}}
    (ha : x ∈ (surfaceChart a).source) (hb : x ∈ (surfaceChart b).source) (c : Pattern) :
    homogeneous a c (surfaceChart a x) =
      homogeneous a b (surfaceChart a x) * homogeneous b c (surfaceChart b x) := by
  rw [homogeneous, homogeneous, homogeneous, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h := surfaceChart_change_at ha hb i
  have hn := (homogeneous_ne_iff a b (surfaceChart a x)).1
    ((homogeneous_chart_ne ha).2 hb) i
  cases ha' : a i <;> cases hb' : b i <;> cases hc' : c i <;>
    simp_all [factor]

private theorem differentiable_homogeneous (a b : Pattern) :
    Differentiable ℂ (homogeneous a b) := by
  have hf (i : Fin 2) : Differentiable ℂ
      (fun z : Fin 2 → ℂ => factor (a i) (b i) (z i)) := by
    by_cases h : a i = b i
    · simpa only [factor, if_pos h] using
        (differentiable_const (c := (1 : ℂ)) : Differentiable ℂ (fun _ : Fin 2 → ℂ => (1 : ℂ)))
    · simpa only [factor, if_neg h] using
        (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) i)
  have he : homogeneous a b =
      (fun z => factor (a 0) (b 0) (z 0)) * (fun z => factor (a 1) (b 1) (z 1)) := by
    funext z
    simp only [homogeneous, Fin.prod_univ_two, Pi.mul_apply]
  rw [he]
  exact (hf 0).mul (hf 1)

private theorem mdifferentiable_homogeneous_chart (a b : Pattern) :
    MDifferentiableOn 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ)
      (fun x : Surface.{u} => homogeneous a b (surfaceChart a x)) (surfaceChart a).source :=
  (differentiable_homogeneous a b).mdifferentiable.comp_mdifferentiableOn
    (mdifferentiableOn_atlas (mem_range_self a))

private def surfaceCover : TrivializingCover Surface.{u} where
  domain x := (surfaceChart (patternAt x)).source
  isOpen_domain x := (surfaceChart (patternAt x)).open_source
  mem_domain x := mem_chart_source (Fin 2 → ℂ) x

private def surfaceLine : HolomorphicLineBundle (d := 2) surfaceCover.{u} where
  transition a b x := homogeneous (patternAt a) (patternAt b) (surfaceChart (patternAt a) x)
  holomorphic _a _b := (mdifferentiable_homogeneous_chart _ _).mono inter_subset_left
  identity _a _x _ := homogeneous_self _ _
  cocycle _a _b c _x ha hb _ := (homogeneous_change ha hb (patternAt c)).symm

private def homogeneousSection (b : Pattern) :
    globalSections (d := 2) surfaceCover.{u} surfaceLine.transition := by
  classical
  refine ⟨fun a x => if x ∈ surfaceCover.domain a then
    homogeneous (patternAt a) b (surfaceChart (patternAt a) x) else 0, ?_, ?_, ?_⟩
  · intro a
    exact (mdifferentiable_homogeneous_chart _ _).congr (fun x hx => if_pos hx)
  · intro a x hx
    exact if_neg hx
  · intro a c x ha hc
    simpa only [if_pos ha, if_pos hc, surfaceLine] using homogeneous_change ha hc b

private theorem homogeneousSection_value (b : Pattern) {a x : Surface.{u}}
    (hx : x ∈ surfaceCover.domain a) :
    (homogeneousSection b).val a x =
      homogeneous (patternAt a) b (surfaceChart (patternAt a) x) := if_pos hx

private def affinePattern : Pattern := fun _ => false
private def coordinatePattern (a : Pattern) (i : Fin 2) : Pattern :=
  Function.update a i (!(a i))

private theorem homogeneous_coordinate (a : Pattern) (z : Fin 2 → ℂ) (i : Fin 2) :
    homogeneous a (coordinatePattern a i) z = z i := by
  fin_cases i <;> simp [homogeneous, coordinatePattern, factor, Fin.prod_univ_two,
    Function.update, Fin.isValue]

private def affineFrame : Surface.{u} := surfaceParam affinePattern 0

private theorem patternAt_affineFrame : patternAt (affineFrame : Surface.{u}) = affinePattern := by
  funext i
  change spherePattern (sphereParam false ((0 : Fin 2 → ℂ) i)) = false
  simp [spherePattern, sphereParam_false]

private def affineSurface (z : ℂ × ℂ) : Surface.{u} :=
  surfaceParam affinePattern ![z.1, z.2]

private theorem surfaceParam_continuous (b : Pattern) : Continuous (surfaceParam.{u} b) :=
  continuousOn_univ.mp (surfaceParam_source b ▸ (surfaceParam b).continuousOn)

private theorem affineSurface_continuous : Continuous (affineSurface : ℂ × ℂ → Surface.{u}) := by
  refine (surfaceParam_continuous affinePattern).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private theorem affineSurface_mem (z : ℂ × ℂ) :
    affineSurface.{u} z ∈ surfaceCover.domain affineFrame := by
  change affineSurface.{u} z ∈ (surfaceChart (patternAt affineFrame)).source
  rw [patternAt_affineFrame]
  exact (surfaceParam_mem _ _ _).2 fun _ => Or.inl rfl

private def patternIndex : Pattern ≃ Fin (Fintype.card Pattern) := Fintype.equivFin _

private def ampleSection (j : Fin (Fintype.card Pattern)) :
    globalSections (d := 2) surfaceCover.{u} (fun a b x => surfaceLine.transition a b x ^ 1) :=
  ⟨(homogeneousSection (patternIndex.symm j)).val,
    by simpa only [pow_one] using (homogeneousSection (patternIndex.symm j)).property⟩

private theorem ampleSection_value (b : Pattern) {a x : Surface.{u}}
    (hx : x ∈ surfaceCover.domain a) :
    (ampleSection (patternIndex b)).val a x =
      homogeneous (patternAt a) b (surfaceChart (patternAt a) x) := by
  change (homogeneousSection (patternIndex.symm (patternIndex b))).val a x = _
  rw [Equiv.symm_apply_apply, homogeneousSection_value b hx]

private theorem chart_ne_of_ample {a x : Surface.{u}} {b : Pattern}
    (ha : x ∈ surfaceCover.domain a) (h : (ampleSection (patternIndex b)).val a x ≠ 0) :
    x ∈ (surfaceChart b).source :=
  (homogeneous_chart_ne ha).1 (ampleSection_value b ha ▸ h)

private theorem ampleSection_normalize {a x : Surface.{u}} {b : Pattern}
    (ha : x ∈ surfaceCover.domain a) (hb : x ∈ (surfaceChart b).source)
    (c : Pattern) :
    (ampleSection (patternIndex c)).val a x / (ampleSection (patternIndex b)).val a x =
      homogeneous b c (surfaceChart b x) := by
  rw [ampleSection_value c ha, ampleSection_value b ha, homogeneous_change ha hb c]
  exact mul_div_cancel_left₀ _ ((homogeneous_chart_ne ha).2 hb)

private theorem surfaceAmple : IsAmple (d := 2) surfaceLine.{u} := by
  refine ⟨1, Nat.one_pos, Fintype.card Pattern, ampleSection, ?_, ?_, ?_⟩
  · intro x
    refine ⟨patternIndex (patternAt x), ?_⟩
    rw [ampleSection_value _ (surfaceCover.mem_domain x), homogeneous_self]
    exact one_ne_zero
  · intro x y h
    let b := patternAt x
    have hx := surfaceCover.mem_domain x
    have hy := surfaceCover.mem_domain y
    have hbx : (ampleSection (patternIndex b)).val x x = 1 :=
      (ampleSection_value b hx).trans (homogeneous_self _ _)
    have hby : (ampleSection (patternIndex b)).val y y ≠ 0 := by
      intro hz
      have h' := h (patternIndex b) (patternIndex (patternAt y))
      rw [hbx, ampleSection_value _ hy, homogeneous_self, hz, mul_zero, one_mul] at h'
      exact one_ne_zero h'
    have hyb := chart_ne_of_ample hy hby
    apply (surfaceChart b).injOn hx hyb
    funext i
    have h' := h (patternIndex (coordinatePattern b i)) (patternIndex b)
    rw [hbx, one_mul] at h'
    have hx' := ampleSection_normalize hx hx (coordinatePattern b i)
    have hy' := ampleSection_normalize hy hyb (coordinatePattern b i)
    rw [hbx, div_one, homogeneous_coordinate] at hx'
    rw [homogeneous_coordinate, ← h', mul_div_cancel_right₀ _ hby] at hy'
    exact hx'.symm.trans hy'
  · intro x j hj
    let b := patternIndex.symm j
    have hbj : patternIndex b = j := patternIndex.apply_symm_apply j
    rw [← hbj] at hj ⊢
    have hx := surfaceCover.mem_domain x
    have hb := chart_ne_of_ample hx hj
    let f (y : Surface.{u}) (j' : Fin (Fintype.card Pattern)) :=
      (ampleSection j').val x y / (ampleSection (patternIndex b)).val x y
    let G (z : Fin 2 → ℂ) (j' : Fin (Fintype.card Pattern)) :=
      homogeneous b (patternIndex.symm j') z
    have hEq : f =ᶠ[𝓝 x] G ∘ surfaceChart b := by
      filter_upwards [(surfaceCover.isOpen_domain x).mem_nhds hx,
        (surfaceChart b).open_source.mem_nhds hb] with y hy hby
      funext j'
      have he := ampleSection_normalize hy hby (patternIndex.symm j')
      rw [Equiv.apply_symm_apply] at he
      exact he
    have hG : Differentiable ℂ G :=
      differentiable_pi.2 fun j' => differentiable_homogeneous _ _
    have hc : MDifferentiableAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) (surfaceChart b) x :=
      mdifferentiableAt_atlas (mem_range_self b) hb
    have hf : MDifferentiableAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin (Fintype.card Pattern) → ℂ) f x :=
      (hG.mdifferentiable.mdifferentiableAt.comp x hc).congr_of_eventuallyEq hEq
    let P : (Fin (Fintype.card Pattern) → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (patternIndex (coordinatePattern b i))
    have hP : (P ∘ f) =ᶠ[𝓝 x] surfaceChart b := by
      filter_upwards [hEq] with y hy
      funext i
      change f y (patternIndex (coordinatePattern b i)) = surfaceChart b y i
      rw [hy]
      change homogeneous b (patternIndex.symm (patternIndex (coordinatePattern b i)))
        (surfaceChart b y) = surfaceChart b y i
      rw [Equiv.symm_apply_apply, homogeneous_coordinate]
    have hderiv : P.comp (mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin (Fintype.card Pattern) → ℂ) f x) =
        mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) (surfaceChart b) x := by
      rw [← hP.mfderiv_eq]
      exact ((P.hasFDerivAt (x := f x)).hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv.symm
    intro z w hzw
    apply (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ, Fin 2 → ℂ)) (mem_range_self b)).mfderiv_injective hb
    rw [← hderiv]
    exact congrArg P hzw

private theorem polynomial_of_inverted_chart (m : ℕ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Continuous g)
    (hfg : ∀ z : ℂ, z ≠ 0 → f z = z ^ m * g z⁻¹) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ m ∧ ∀ z, p.eval z = f z := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  have hzero (n : ℕ) (hn : m < n) : iteratedDeriv n f 0 = 0 := by
    have hlim : Tendsto (fun R : ℝ => ((n.factorial : ℝ) * C) / R ^ (n - m)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hn))
    have hbound : ∀ᶠ R : ℝ in atTop,
        ‖iteratedDeriv n f 0‖ ≤ ((n.factorial : ℝ) * C) / R ^ (n - m) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hpos : 0 < R := zero_lt_one.trans_le hR
      have hest := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hpos
        hf.diffContOnCl (C := R ^ m * C) (c := 0) (fun z hz => by
          have hnorm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
          have hne : z ≠ 0 := by
            intro he
            exact hpos.ne' (by simpa [he] using hnorm.symm)
          have hinv : z⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_inv, hnorm]
            exact inv_le_one_of_one_le₀ hR
          rw [hfg z hne, norm_mul, norm_pow, hnorm]
          exact mul_le_mul_of_nonneg_left (hC _ hinv) (pow_nonneg hpos.le _))
      refine hest.trans_eq ?_
      have hpow : R ^ n = R ^ m * R ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_of_le hn.le]
      rw [hpow]
      field_simp
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hbound)
  let c (n : ℕ) := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  refine ⟨∑ n ∈ Finset.range (m + 1), Polynomial.monomial n (c n), ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun n hn => ?_)
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  · intro z
    have hz : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
      simp [Metric.mem_ball, dist_zero_right]
    have ht := Complex.taylorSeries_eq_on_ball' hz hf.differentiableOn
    rw [sub_zero] at ht
    rw [Polynomial.eval_finsetSum, ← ht]
    simp only [Polynomial.eval_monomial]
    symm
    exact tsum_eq_sum (fun n hn => by
      rw [hzero n (Nat.lt_of_succ_le (Nat.le_of_not_lt (fun h => hn (Finset.mem_range.mpr h)))),
        mul_zero, zero_mul])

private def frameAt (a : Pattern) : Surface.{u} := surfaceParam a 0

private theorem patternAt_frameAt (a : Pattern) : patternAt (frameAt.{u} a) = a := by
  funext i
  change spherePattern (sphereParam (a i) 0) = a i
  cases h : a i <;> simp [spherePattern, sphereParam_false, sphereParam_true, sphereSwap_coe]

private abbrev PowerSections (m : ℕ) :=
  globalSections (d := 2) surfaceCover.{u} (fun a b x => surfaceLine.transition a b x ^ m)

private def chartValue {m : ℕ} (t : PowerSections.{u} m) (a : Pattern) (z : Fin 2 → ℂ) : ℂ :=
  t.val (frameAt a) (surfaceParam a z)

private theorem differentiable_chartValue {m : ℕ} (t : PowerSections.{u} m) (a : Pattern) :
    Differentiable ℂ (chartValue t a) := by
  have ht := t.property.1 (frameAt a)
  have ha : (surfaceChart.{u} a).target = univ := surfaceParam_source a
  have hm := ht.comp (mdifferentiableOn_atlas_symm (I := 𝓘(ℂ, Fin 2 → ℂ)) (mem_range_self a))
    (fun z hz => by
      change surfaceParam a z ∈ (surfaceChart (patternAt (frameAt.{u} a))).source
      rw [patternAt_frameAt]
      exact (surfaceParam a).map_source hz)
  exact differentiableOn_univ.mp (ha ▸ hm.differentiableOn)

private theorem chartValue_flip {m : ℕ} (t : PowerSections.{u} m) (a : Pattern)
    (i : Fin 2) (z : Fin 2 → ℂ) (hz : z i ≠ 0) :
    chartValue t a z = (z i) ^ m *
      chartValue t (coordinatePattern a i) (Function.update z i (z i)⁻¹) := by
  let b := coordinatePattern a i
  have ha : surfaceParam a z ∈ surfaceCover.domain (frameAt.{u} a) := by
    change surfaceParam a z ∈ (surfaceChart (patternAt (frameAt.{u} a))).source
    rw [patternAt_frameAt]
    exact (surfaceParam a).map_source (by simp [surfaceParam_source])
  have hb : surfaceParam a z ∈ (surfaceChart.{u} b).source := by
    apply (surfaceParam_mem _ _ _).2
    intro j
    by_cases h : j = i
    · subst j
      exact Or.inr hz
    · exact Or.inl (Function.update_of_ne h _ _).symm
  have hc : surfaceParam b (Function.update z i (z i)⁻¹) = surfaceParam.{u} a z := by
    funext j
    by_cases h : j = i
    · subst j
      change sphereParam (b i) (Function.update z i (z i)⁻¹ i) = sphereParam (a i) (z i)
      simpa only [b, coordinatePattern, Function.update_self] using sphereParam_flip (a i) hz
    · change sphereParam (b j) (Function.update z i (z i)⁻¹ j) = sphereParam (a j) (z j)
      simp [b, coordinatePattern, Function.update_of_ne h]
  have hr := t.property.2.2 (frameAt a) (frameAt b) (surfaceParam a z) ha
    (show surfaceParam a z ∈ surfaceCover.domain (frameAt.{u} b) by
      change surfaceParam a z ∈ (surfaceChart (patternAt (frameAt.{u} b))).source
      rwa [patternAt_frameAt])
  change _ = (z i) ^ m * t.val (frameAt b) (surfaceParam b _)
  rw [hc]
  simpa only [chartValue, surfaceLine, patternAt_frameAt, surfaceParam_leftInv,
    b, homogeneous_coordinate] using hr

private theorem coordinate_differentiable (z : Fin 2 → ℂ) (i : Fin 2) :
    Differentiable ℂ (Function.update z i) := by
  apply differentiable_pi.2
  intro j
  by_cases h : j = i
  · subst j
    have he : (fun x => Function.update z i x i) = (fun x : ℂ => x) := by
      funext x
      exact Function.update_self i x z
    rw [he]
    exact fun x => hasFDerivAt_id x |>.differentiableAt
  · simpa only [Function.update_of_ne h] using
      (differentiable_const (c := z j) : Differentiable ℂ (fun _ : ℂ => z j))

private def gridPoint {m : ℕ} (j : Fin (m + 1)) : ℂ := (j.val.succ : ℂ)

private theorem gridPoint_ne {m : ℕ} (j : Fin (m + 1)) : gridPoint j ≠ 0 := by
  unfold gridPoint
  exact_mod_cast Nat.succ_ne_zero j.val

private theorem chartValue_grid {m : ℕ} (t : PowerSections.{u} m) (a : Pattern)
    (z : Fin 2 → ℂ) (i : Fin 2)
    (h : ∀ j : Fin (m + 1), chartValue t a (Function.update z i (gridPoint j)) = 0) :
    chartValue t a z = 0 := by
  let f (w : ℂ) := chartValue t a (Function.update z i w)
  let g (w : ℂ) := chartValue t (coordinatePattern a i) (Function.update z i w)
  have hc := coordinate_differentiable z i
  have hf : Differentiable ℂ f := (differentiable_chartValue t a).comp hc
  have hg : Continuous g := ((differentiable_chartValue t _).comp hc).continuous
  obtain ⟨p, hp, he⟩ := polynomial_of_inverted_chart m hf hg (fun w hw => by
    have h' := chartValue_flip t a i (Function.update z i w) (by simpa using hw)
    simpa only [f, g, Function.update_self, Function.update_idem] using h')
  have hh : Function.Injective (gridPoint (m := m)) :=
    fun j k h' => Fin.ext (Nat.succ_injective (Nat.cast_injective h'))
  have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hh
    (fun j => (he _).trans (h j)) (by simpa using Nat.lt_succ_of_le hp)
  simpa [f, hzero] using (he (z i)).symm

private theorem chartValue_eq_zero {m : ℕ} (t : PowerSections.{u} m) (a : Pattern)
    (h : ∀ j k : Fin (m + 1), chartValue t a ![gridPoint j, gridPoint k] = 0)
    (z : Fin 2 → ℂ) : chartValue t a z = 0 := by
  apply chartValue_grid t a z 1
  intro k
  apply chartValue_grid t a _ 0
  intro j
  convert h j k using 2
  funext i
  fin_cases i <;> simp [Function.update, Fin.isValue]

private def gridEval (m : ℕ) :
    PowerSections.{u} m →ₗ[ℂ] (Fin (m + 1) × Fin (m + 1) → ℂ) where
  toFun t jk := chartValue t affinePattern ![gridPoint jk.1, gridPoint jk.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem frameAt_mem {a : Pattern} {x : Surface.{u}} (hx : x ∈ (surfaceChart a).source) :
    x ∈ surfaceCover.domain (frameAt a) := by
  change x ∈ (surfaceChart (patternAt (frameAt.{u} a))).source
  rwa [patternAt_frameAt]

private theorem surfaceFiniteSections (m : ℕ) : Module.Finite ℂ (PowerSections.{u} m) := by
  apply Module.Finite.of_injective (gridEval m)
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro t ht
  have hz := chartValue_eq_zero t affinePattern
    (fun j k => congrFun (LinearMap.mem_ker.mp ht) (j, k))
  have hzero (a : Pattern) : ∀ z, chartValue t a z = 0 := by
    apply chartValue_eq_zero
    intro j k
    let w : Fin 2 → ℂ := ![gridPoint j, gridPoint k]
    let x := surfaceParam.{u} a w
    have ha : x ∈ (surfaceChart a).source :=
      (surfaceParam a).map_source (by simp [surfaceParam_source, w])
    have hb : x ∈ (surfaceChart affinePattern).source := by
      apply (surfaceParam_mem _ _ _).2
      intro i
      apply Or.inr
      fin_cases i
      · exact gridPoint_ne j
      · exact gridPoint_ne k
    have hbzero : t.val (frameAt affinePattern) x = 0 := by
      have he := hz (surfaceChart affinePattern x)
      rwa [chartValue, surfaceParam_rightInv hb] at he
    have he := t.property.2.2 (frameAt a) (frameAt affinePattern) x (frameAt_mem ha) (frameAt_mem hb)
    simpa only [hbzero, mul_zero, chartValue, w, x] using he
  apply Subtype.ext
  funext a x
  change t.val a x = 0
  by_cases hx : x ∈ surfaceCover.domain a
  · have hz' := hzero (patternAt a) (surfaceChart (patternAt a) x)
    rw [chartValue, surfaceParam_rightInv hx] at hz'
    rw [t.property.2.2 a (frameAt (patternAt a)) x hx (frameAt_mem hx), hz', mul_zero]
  · exact t.property.2.1 a x hx

private instance sphereSecondCountable : SecondCountableTopology Sphere.{u} := by
  let (b : Bool) : SecondCountableTopology (sphereParam.{u} b).target :=
    (sphereParam b).toHomeomorphSourceTarget.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun b => (sphereParam.{u} b).open_target)
  exact eq_univ_iff_forall.mpr fun x => mem_iUnion.2 ⟨spherePattern x, sphereParam_covers x⟩

private instance sphereMeasurable : MeasurableSpace Sphere.{u} := borel _

private instance sphereBorel : BorelSpace Sphere.{u} := ⟨rfl⟩

private def rho (z : ℂ) : ℝ := ((1 + Complex.normSq z) ^ 2)⁻¹

private theorem rho_pos (z : ℂ) : 0 < rho z := by
  unfold rho
  have := Complex.normSq_nonneg z
  positivity

private theorem rho_le_one (z : ℂ) : rho z ≤ 1 := by
  apply inv_le_one_of_one_le₀
  have h : 1 ≤ 1 + Complex.normSq z := le_add_of_nonneg_right (Complex.normSq_nonneg z)
  exact one_le_pow₀ h

private theorem contDiff_rho : ContDiff ℝ ∞ rho := by
  have hn : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z) := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact ((contDiff_const.add hn).pow 2).inv (fun z => by
    have := Complex.normSq_nonneg z
    positivity)

private def rhoENN (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (rho z)

private theorem rhoENN_measurable : Measurable rhoENN := contDiff_rho.continuous.measurable.ennreal_ofReal

private def planeMeasure : Measure ℂ := (volume : Measure ℂ).withDensity rhoENN

private def invDerivative (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ

private theorem invDerivative_hasDeriv {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt Inv.inv (invDerivative z) z :=
  (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ

private theorem invDerivative_abs (z : ℂ) : |(invDerivative z).det| = (Complex.normSq z ^ 2)⁻¹ := by
  simp [invDerivative, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_apply]

private theorem rho_change {z : ℂ} (hz : z ≠ 0) :
    |(invDerivative z).det| * rho z⁻¹ = rho z := by
  rw [invDerivative_abs]
  simp only [rho, Complex.normSq_inv]
  have h : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have h₁ : 0 < 1 + Complex.normSq z := by positivity
  have h₂ : 0 < 1 + (Complex.normSq z)⁻¹ := by positivity
  field_simp
  ring

private theorem inv_lintegral (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂planeMeasure = ∫⁻ z, f z⁻¹ ∂planeMeasure := by
  let S : Set ℂ := {0}ᶜ
  have hs : MeasurableSet S := (measurableSet_singleton _).compl
  have hIm : (Inv.inv : ℂ → ℂ) '' S = S := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact inv_ne_zero (show w ≠ 0 from hw)
    · intro hz
      exact ⟨z⁻¹, inv_ne_zero (show z ≠ 0 from hz), inv_inv z⟩
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure ℂ) hs
    (fun z hz => (invDerivative_hasDeriv (show z ≠ 0 from hz)).hasFDerivWithinAt)
    inv_injective.injOn (fun z => rhoENN z * f z)
  rw [hIm] at hcov
  have hfi : Measurable (fun z : ℂ => f z⁻¹) := hf.comp measurable_inv
  simp only [planeMeasure, lintegral_withDensity_eq_lintegral_mul _ rhoENN_measurable hf,
    lintegral_withDensity_eq_lintegral_mul _ rhoENN_measurable hfi]
  rw [← restrict_compl_singleton (μ := (volume : Measure ℂ)) (0 : ℂ)]
  refine hcov.trans ?_
  apply setLIntegral_congr_fun hs
  intro z hz
  simp only [← mul_assoc, rhoENN]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), rho_change (show z ≠ 0 from hz)]
  rfl

private theorem sphereParam_cont (b : Bool) : Continuous (sphereParam.{u} b) :=
  continuousOn_univ.mp (sphereParam_source b ▸ (sphereParam b).continuousOn)

private def sphereMeasure : Measure Sphere.{u} := Measure.map (sphereParam false) planeMeasure

private theorem sphereMeasure_chart (b : Bool) :
    sphereMeasure.{u} = Measure.map (sphereParam b) planeMeasure := by
  classical
  cases b
  · rfl
  ext s hs
  have hfalse := (sphereParam_cont.{u} false).measurable
  have htrue := (sphereParam_cont.{u} true).measurable
  rw [sphereMeasure, Measure.map_apply hfalse hs, Measure.map_apply htrue hs]
  have h := inv_lintegral (fun z : ℂ => ((sphereParam.{u} true) ⁻¹' s).indicator
    (fun _ => (1 : ℝ≥0∞)) z) (measurable_const.indicator (htrue hs))
  rw [lintegral_indicator (htrue hs), lintegral_one, Measure.restrict_apply_univ] at h
  refine Eq.trans ?_ h.symm
  rw [← Measure.restrict_apply_univ (s := sphereParam.{u} false ⁻¹' s), ← lintegral_one,
    ← lintegral_indicator (hfalse hs)]
  apply lintegral_congr_ae
  have ha : ∀ᵐ z ∂planeMeasure, z ≠ 0 := by
    apply (withDensity_absolutelyContinuous (volume : Measure ℂ) rhoENN).ae_le
    exact ae_iff.2 (by simp)
  filter_upwards [ha] with z hz
  change (if sphereParam.{u} false z ∈ s then (1 : ℝ≥0∞) else 0) =
    if sphereParam.{u} true z⁻¹ ∈ s then 1 else 0
  rw [show sphereParam.{u} true z⁻¹ = sphereParam.{u} false z from sphereParam_flip false hz]

private theorem sphereMeasure_restrict_chart (b : Bool) :
    sphereMeasure.{u}.restrict (sphereParam b).target = sphereMeasure.{u} := by
  have hp : sphereParam.{u} b ⁻¹' (sphereParam b).target = univ := by
    rw [sphereParam_target]
    exact preimage_range _
  rw [sphereMeasure_chart b, Measure.restrict_map (sphereParam_cont b).measurable
    (sphereParam b).open_target.measurableSet, hp, Measure.restrict_univ]

private theorem sphereMeasure_push_chart (b : Bool) :
    Measure.map (sphereParam.{u} b).symm (sphereMeasure.restrict (sphereParam b).target) =
      planeMeasure := by
  have hmeas : AEMeasurable (sphereParam.{u} b).symm (sphereMeasure.restrict (sphereParam b).target) :=
    (sphereParam b).continuousOn_symm.aemeasurable (sphereParam b).open_target.measurableSet
  rw [sphereMeasure_restrict_chart b, sphereMeasure_chart b] at hmeas ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hmeas (sphereParam_cont b).measurable.aemeasurable]
  have he : ((sphereParam.{u} b).symm ∘ sphereParam b) = id := by
    funext z
    exact (sphereParam b).left_inv (by simp [sphereParam_source])
  rw [he, Measure.map_id]

private theorem sphereMeasure_small (b : Bool) :
    sphereMeasure.{u} (sphereParam b '' Metric.closedBall 0 1) < ⊤ := by
  let K : Set ℂ := Metric.closedBall 0 1
  have hc : IsCompact K := isCompact_closedBall _ _
  have hinj : Function.Injective (sphereParam.{u} b) := by
    intro z w h
    exact (sphereParam b).injOn (by simp [sphereParam_source]) (by simp [sphereParam_source]) h
  change sphereMeasure.{u} (sphereParam b '' K) < ⊤
  rw [sphereMeasure_chart b, Measure.map_apply (sphereParam_cont b).measurable
    (hc.image (sphereParam_cont b)).isClosed.measurableSet, hinj.preimage_image,
    planeMeasure, withDensity_apply _ hc.isClosed.measurableSet]
  calc
    _ ≤ ∫⁻ _ in K, (1 : ℝ≥0∞) ∂volume :=
      lintegral_mono fun z => (ENNReal.ofReal_le_ofReal (rho_le_one z)).trans_eq ENNReal.ofReal_one
    _ = (volume : Measure ℂ) K := by rw [lintegral_one, Measure.restrict_apply_univ]
    _ < ⊤ := hc.measure_lt_top

private instance sphereMeasure_finite : IsFiniteMeasure (sphereMeasure.{u}) := by
  let K : Set ℂ := Metric.closedBall 0 1
  have hw (b : Bool) (z : ℂ) :
      sphereParam.{u} b z ∈ (sphereParam false '' K) ∪ (sphereParam true '' K) := by
    by_cases h : ‖z‖ ≤ 1
    · have hzK : z ∈ K := by simpa [K, Metric.mem_closedBall, dist_zero_right] using h
      cases b
      · exact Or.inl ⟨z, hzK, rfl⟩
      · exact Or.inr ⟨z, hzK, rfl⟩
    · have hz₀ : z ≠ 0 := by
        intro hz
        simp [hz] at h
      have hzK : z⁻¹ ∈ K := by
        change z⁻¹ ∈ Metric.closedBall (0 : ℂ) 1
        rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_not_ge h)
      have hf := sphereParam_flip b hz₀
      cases b
      · exact Or.inr ⟨z⁻¹, hzK, hf⟩
      · exact Or.inl ⟨z⁻¹, hzK, hf⟩
  have hu : (univ : Set Sphere.{u}) = (sphereParam false '' K) ∪ (sphereParam true '' K) := by
    symm
    apply eq_univ_iff_forall.mpr
    intro x
    have hb := sphereParam_covers x
    rw [sphereParam_target] at hb
    obtain ⟨z, hz⟩ := hb
    exact hz ▸ hw _ _
  refine ⟨?_⟩
  rw [hu]
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨sphereMeasure_small false, sphereMeasure_small true⟩)

private instance planeMeasure_finite : IsFiniteMeasure planeMeasure := by
  let : IsFiniteMeasure (Measure.map (sphereParam.{0} false) planeMeasure) := sphereMeasure_finite
  exact Measure.isFiniteMeasure_of_map (sphereParam_cont.{0} false).measurable.aemeasurable

private def surfaceMeasure : Measure Surface.{u} := Measure.pi (fun _ : Fin 2 => sphereMeasure)

private def surfaceRho (z : Fin 2 → ℂ) : ℝ := rho (z 0) * rho (z 1)

private theorem planeMeasure_pi :
    Measure.pi (fun _ : Fin 2 => planeMeasure) =
      (volume : Measure (Fin 2 → ℂ)).withDensity (fun z => ENNReal.ofReal (surfaceRho z)) := by
  let e : (Fin 2 → ℂ) ≃ᵐ ℂ × ℂ := MeasurableEquiv.finTwoArrow
  have hv : (volume : Measure (Fin 2 → ℂ)).map e = (volume : Measure ℂ).prod volume :=
    (measurePreserving_finTwoArrow (volume : Measure ℂ)).map_eq
  have hp : (Measure.pi (fun _ : Fin 2 => planeMeasure)).map e = planeMeasure.prod planeMeasure :=
    (measurePreserving_finTwoArrow planeMeasure).map_eq
  apply e.measurableEmbedding.map_injective
  rw [hp, planeMeasure, prod_withDensity rhoENN_measurable rhoENN_measurable]
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ hs,
    withDensity_apply _ (e.measurable hs)]
  let f (w : ℂ × ℂ) := rhoENN w.1 * rhoENN w.2
  have hf : Measurable f :=
    (rhoENN_measurable.comp measurable_fst).mul (rhoENN_measurable.comp measurable_snd)
  have he : (fun z : Fin 2 → ℂ => ENNReal.ofReal (surfaceRho z)) = f ∘ e := by
    funext z
    exact ENNReal.ofReal_mul (rho_pos _).le
  rw [he]
  change (∫⁻ w in s, f w ∂(volume : Measure ℂ).prod volume) =
    ∫⁻ z in e ⁻¹' s, f (e z) ∂volume
  rw [← lintegral_map hf e.measurable, ← Measure.restrict_map e.measurable hs, hv]

private theorem surfaceMeasure_chart (b : Pattern) :
    Measure.map (surfaceChart.{u} b) (surfaceMeasure.restrict (surfaceChart b).source) =
      (volume : Measure (Fin 2 → ℂ)).withDensity (fun z => ENNReal.ofReal (surfaceRho z)) := by
  have hs : (surfaceChart.{u} b).source = univ.pi (fun i => (sphereParam (b i)).target) := by
    ext x
    simpa only [mem_univ_pi] using surfaceChart_mem b x
  rw [surfaceMeasure, hs, Measure.restrict_pi_pi]
  have hmap (i : Fin 2) : (sphereMeasure.{u}.restrict (sphereParam (b i)).target).map
      (sphereParam (b i)).symm = planeMeasure := sphereMeasure_push_chart (b i)
  let (i : Fin 2) : SigmaFinite ((sphereMeasure.{u}.restrict (sphereParam (b i)).target).map
      (sphereParam (b i)).symm) := hmap i ▸ inferInstanceAs (SigmaFinite planeMeasure)
  have he := Measure.pi_map_pi (f := fun i : Fin 2 => (sphereParam.{u} (b i)).symm)
    (μ := fun i => sphereMeasure.{u}.restrict (sphereParam (b i)).target)
    (fun i => (sphereParam (b i)).continuousOn_symm.aemeasurable
      (sphereParam (b i)).open_target.measurableSet)
  change Measure.map (fun (x : Surface.{u}) i => (sphereParam (b i)).symm (x i)) _ = _
  rw [he]
  simpa only [hmap] using planeMeasure_pi

private theorem surfaceMeasure_volume : IsVolumeFormMeasure (d := 2) surfaceMeasure.{u} := by
  intro x
  let b := patternAt x
  change ∃ ρ, ContDiffOn ℝ ∞ ρ (surfaceChart b).target ∧
    (∀ z ∈ (surfaceChart b).target, 0 < ρ z) ∧ _
  refine ⟨surfaceRho, ?_, fun z _ => mul_pos (rho_pos _) (rho_pos _), ?_⟩
  · exact ((contDiff_rho.comp (contDiff_apply ℝ ℂ 0)).mul
      (contDiff_rho.comp (contDiff_apply ℝ ℂ 1))).contDiffOn
  change Measure.map (surfaceChart b) (surfaceMeasure.restrict (surfaceChart b).source) =
    ((volume : Measure (Fin 2 → ℂ)).restrict (surfaceChart b).target).withDensity _
  rw [show (surfaceChart.{u} b).target = univ from surfaceParam_source b, Measure.restrict_univ]
  exact surfaceMeasure_chart b

private noncomputable def modelData : CounterexampleData.{u} where
  X := Surface.{u}
  top := inferInstance
  hausdorff := inferInstance
  compact := inferInstance
  charts := surfaceCharts
  manifold := surfaceManifold
  measurable := inferInstance
  borel := inferInstance
  Ω := surfaceMeasure
  hΩ := surfaceMeasure_volume
  finiteVolume := by
    change (Measure.pi (fun _ : Fin 2 => sphereMeasure.{u})) Set.univ < ⊤
    exact measure_lt_top _ _
  U := surfaceCover
  L := surfaceLine
  ample := surfaceAmple
  finiteSections := surfaceFiniteSections
  A := homogeneousSection (coordinatePattern affinePattern 0)
  B := homogeneousSection (coordinatePattern affinePattern 1)
  C := homogeneousSection affinePattern
  frame := affineFrame
  affine := affineSurface
  continuousAffine := affineSurface_continuous.continuousAt
  memFrame := affineSurface_mem
  coordA z := by
    rw [homogeneousSection_value _ (affineSurface_mem z), patternAt_affineFrame,
      affineSurface, surfaceParam_leftInv, homogeneous_coordinate]
    rfl
  coordB z := by
    rw [homogeneousSection_value _ (affineSurface_mem z), patternAt_affineFrame,
      affineSurface, surfaceParam_leftInv, homogeneous_coordinate]
    rfl
  coordC z := by
    rw [homogeneousSection_value _ (affineSurface_mem z), patternAt_affineFrame, homogeneous_self]


end

section Sections

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {U : TrivializingCover X} {g h : X → X → X → ℂ}

private def mulSection (f : globalSections (d := d) U g)
    (s : globalSections (d := d) U h) :
    globalSections (d := d) U (fun a b x => g a b x * h a b x) :=
  ⟨fun a x => f.val a x * s.val a x, by
  obtain ⟨hf, hf₀, hf₁⟩ := f.property
  obtain ⟨hs, hs₀, hs₁⟩ := s.property
  refine ⟨fun a => (hf a).mul (hs a), ?_, ?_⟩
  · intro a x hx
    simp only [hf₀ a x hx, zero_mul]
  · intro a b x ha hb
    simp only [hf₁ a b x ha hb, hs₁ a b x ha hb]
    ring⟩

private noncomputable def powSection (f : globalSections (d := d) U g) (m : ℕ) :
    globalSections (d := d) U (fun a b x => g a b x ^ m) := by
  classical
  refine ⟨fun a x => if x ∈ U.domain a then f.val a x ^ m else 0, ?_, ?_, ?_⟩
  · intro a
    exact ((f.property.1 a).pow m).congr (fun x hx => if_pos hx)
  · intro a x hx
    exact if_neg hx
  · intro a b x ha hb
    simp only [if_pos ha, if_pos hb, f.property.2.2 a b x ha hb, mul_pow]

private def squareBundle (L : HolomorphicLineBundle (d := d) U) :
    HolomorphicLineBundle (d := d) U where
  transition a b x := L.transition a b x * L.transition a b x
  holomorphic a b := (L.holomorphic a b).mul (L.holomorphic a b)
  identity a x hx := by rw [L.identity a x hx, one_mul]
  cocycle a b c x ha hb hc := by
    rw [← L.cocycle a b c x ha hb hc]
    ring

private def evalSection (a x : X) : globalSections (d := d) U g →ₗ[ℂ] ℂ where
  toFun f := f.val a x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem continuousAt_section (f : globalSections (d := d) U g) {a x : X}
    (hx : x ∈ U.domain a) : ContinuousAt (f.val a) x := by
  exact (f.property.1 a).continuousOn.continuousAt ((U.isOpen_domain a).mem_nhds hx)

end Sections

private theorem value_at_zero {f : ℂ → ℂ} {c : ℂ} (hf : ContinuousAt f 0)
    (h : ∀ z : ℂ, z ≠ 0 → f z = c) : f 0 = c := by
  exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℂ))
    (hf.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono (fun z hz => h z (by simpa using hz)))

private theorem cross_term {f g : ℂ × ℂ → ℂ}
    (hf : ContinuousAt f (0, 0)) (hg : ContinuousAt g (0, 0))
    (h : ∀ z : ℂ × ℂ, z.1 * z.2 = f z * z.1 ^ 2 + g z * z.2 ^ 2) : False := by
  have haxis₁ : Continuous (fun z : ℂ => (z, (0 : ℂ))) :=
    continuous_id.prodMk continuous_const
  have haxis₂ : Continuous (fun z : ℂ => ((0 : ℂ), z)) :=
    continuous_const.prodMk continuous_id
  have hdiag : Continuous (fun z : ℂ => (z, z)) := continuous_id.prodMk continuous_id
  have hf₀ : f (0, 0) = 0 :=
    value_at_zero (hf.comp_of_eq haxis₁.continuousAt rfl) (fun z hz => by
      have hz' : z ^ 2 ≠ 0 := pow_ne_zero _ hz
      have h' : 0 = f (z, 0) * z ^ 2 := by simpa using h (z, 0)
      exact (mul_eq_zero.mp h'.symm).resolve_right hz')
  have hg₀ : g (0, 0) = 0 :=
    value_at_zero (hg.comp_of_eq haxis₂.continuousAt rfl) (fun z hz => by
      have hz' : z ^ 2 ≠ 0 := pow_ne_zero _ hz
      have h' : 0 = g (0, z) * z ^ 2 := by simpa using h (0, z)
      exact (mul_eq_zero.mp h'.symm).resolve_right hz')
  have hone : f (0, 0) + g (0, 0) = 1 :=
    value_at_zero ((hf.add hg).comp_of_eq hdiag.continuousAt rfl) (fun z hz => by
      have h' : z ^ 2 = f (z, z) * z ^ 2 + g (z, z) * z ^ 2 := by
        simpa [pow_two] using h (z, z)
      have h'' : 1 * z ^ 2 = (f (z, z) + g (z, z)) * z ^ 2 := by
        simpa only [one_mul, add_mul] using h'
      exact (mul_right_cancel₀ (pow_ne_zero 2 hz) h'').symm)
  simp [hf₀, hg₀] at hone

private theorem sum_normSq_bound {p : ℕ} (a b : Fin p → ℂ) :
    Complex.normSq (∑ i, a i * b i) ≤
      (∑ i, Complex.normSq (a i)) * ∑ i, Complex.normSq (b i) := by
  simp only [Complex.normSq_eq_norm_sq]
  calc
    _ ≤ (∑ i, ‖a i‖ * ‖b i‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ _
      simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset (Fin p)) (fun i => a i * b i)
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem weighted_bound {p : ℕ} (a b : Fin p → ℂ) (A B : ℂ) :
    ENNReal.ofReal (Complex.normSq ((∑ i, a i * b i) * (A * B))) /
      (ENNReal.ofReal (∑ i, Complex.normSq (b i)) *
        ENNReal.ofReal (∑ j : Fin 2, Complex.normSq (![A * A, B * B] j))) ≤
      ENNReal.ofReal (∑ i, Complex.normSq (a i)) := by
  apply ENNReal.div_le_of_le_mul
  have hs : 0 ≤ ∑ i, Complex.normSq (b i) :=
    Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have ha : 0 ≤ ∑ i, Complex.normSq (a i) :=
    Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have hA := Complex.normSq_nonneg A
  have hB := Complex.normSq_nonneg B
  have hmul : Complex.normSq A * Complex.normSq B ≤
      Complex.normSq A * Complex.normSq A + Complex.normSq B * Complex.normSq B := by
    nlinarith [sq_nonneg (Complex.normSq A - Complex.normSq B), mul_nonneg hA hB]
  have h := sum_normSq_bound a b
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_mul]
  rw [← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_mul ha]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [mul_assoc] using mul_le_mul h hmul (mul_nonneg hA hB) (mul_nonneg ha hs))

end MO162367
end OMA

open OMA.MO162367 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162367.main) := by
  intro h
  let D := modelData
  let := D.top
  have := D.hausdorff
  have := D.compact
  let := D.charts
  have := D.manifold
  let := D.measurable
  have := D.borel
  let E := squareBundle D.L
  let s : Fin 2 → globalSections (d := 2) D.U E.transition :=
    ![mulSection D.A D.A, mulSection D.B D.B]
  have hs : LinearIndependent ℂ s := by
    rw [linearIndependent_fin2]
    constructor
    · intro heq
      have he := congrArg (evalSection D.frame (D.affine (0, 1))) heq
      change D.B.val D.frame (D.affine (0, 1)) * D.B.val D.frame (D.affine (0, 1)) = 0 at he
      simp [D.coordB] at he
    · intro a heq
      have he := congrArg (evalSection D.frame (D.affine (1, 0))) heq
      change a * (D.B.val D.frame (D.affine (1, 0)) * D.B.val D.frame (D.affine (1, 0))) =
        D.A.val D.frame (D.affine (1, 0)) * D.A.val D.frame (D.affine (1, 0)) at he
      simp [D.coordA, D.coordB] at he
  obtain ⟨m, hm⟩ := h 2 D.X D.Ω D.hΩ D.U D.L E D.ample 2 (by decide) s hs
  have := D.finiteSections m
  let e := Module.finBasis ℂ
    (globalSections (d := 2) D.U (fun a b x => D.L.transition a b x ^ m))
  let c := powSection D.C m
  let t := mulSection c (mulSection D.A D.B)
  let a := fun i => e.repr c i
  have hc (x : D.X) : (∑ i, a i * (e i).val x x) = c.val x x := by
    have he := congrArg (evalSection x x) (e.sum_repr c)
    simpa only [map_sum, map_smul, smul_eq_mul, evalSection, LinearMap.coe_mk,
      AddHom.coe_mk, a] using he
  have hbound (x : D.X) :
      ENNReal.ofReal (Complex.normSq (t.val x x)) /
          (ENNReal.ofReal (∑ i, Complex.normSq ((e i).val x x)) *
           ENNReal.ofReal (∑ j, Complex.normSq ((s j).val x x))) ≤
        ENNReal.ofReal (∑ i, Complex.normSq (a i)) := by
    change ENNReal.ofReal (Complex.normSq (c.val x x * (D.A.val x x * D.B.val x x))) / _ ≤ _
    rw [← hc x]
    exact weighted_bound a (fun i => (e i).val x x) (D.A.val x x) (D.B.val x x)
  have hint : (∫⁻ x, ENNReal.ofReal (Complex.normSq (t.val x x)) /
          (ENNReal.ofReal (∑ i, Complex.normSq ((e i).val x x)) *
           ENNReal.ofReal (∑ j, Complex.normSq ((s j).val x x))) ∂D.Ω) < ⊤ := by
    refine (lintegral_mono hbound).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top D.finiteVolume
  obtain ⟨coeff, hcoeff⟩ := hm m le_rfl _ e t hint
  let F := fun j (z : ℂ × ℂ) => ∑ i, coeff i j * (e i).val D.frame (D.affine z)
  have hF (j : Fin 2) : ContinuousAt (F j) (0, 0) := by
    apply tendsto_finsetSum
    intro i _
    exact continuousAt_const.mul
      ((continuousAt_section (e i) (D.memFrame (0, 0))).comp D.continuousAffine)
  apply cross_term (hF 0) (hF 1)
  intro z
  have hz := hcoeff D.frame (D.affine z)
  have hC : c.val D.frame (D.affine z) = 1 := by
    simp [c, powSection, D.memFrame z, D.coordC]
  change c.val D.frame (D.affine z) *
    (D.A.val D.frame (D.affine z) * D.B.val D.frame (D.affine z)) = _ at hz
  rw [hC, one_mul, D.coordA, D.coordB] at hz
  rw [hz]
  have hs₀ : (s 0).val D.frame (D.affine z) = z.1 ^ 2 := by
    change D.A.val D.frame (D.affine z) * D.A.val D.frame (D.affine z) = _
    rw [D.coordA, pow_two]
  have hs₁ : (s 1).val D.frame (D.affine z) = z.2 ^ 2 := by
    change D.B.val D.frame (D.affine z) * D.B.val D.frame (D.affine z) = _
    rw [D.coordB, pow_two]
  simp only [Fin.sum_univ_two, hs₀, hs₁, Finset.sum_add_distrib, F, Finset.sum_mul]

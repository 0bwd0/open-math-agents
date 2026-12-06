import OMAReductions.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1

open MeasureTheory
open scoped BigOperators ENNReal
open OMA.S_wp_hilbert_s_third_problem_for_non_euclidean_geometries

noncomputable section

namespace HilbertThirdR1H1

lemma form_symm (g : Geometry) (x y : X4) : form g x y = form g y x := by
  cases g <;> simp [form, mul_comm]

def formLinear (g : Geometry) (x : X4) : X4 →ₗ[ℝ] ℝ where
  toFun y := form g x y
  map_add' y z := by
    cases g <;> simp [form, Fin.sum_univ_three] <;> ring
  map_smul' c y := by
    cases g <;> simp [form, Fin.sum_univ_three] <;> ring

lemma form_sum_right (g : Geometry) (x : X4) {ι : Type*} (s : Finset ι) (f : ι → X4) :
    form g x (∑ i ∈ s, f i) = ∑ i ∈ s, form g x (f i) :=
  map_sum (formLinear g x) f s

lemma form_smul_right (g : Geometry) (x : X4) (c : ℝ) (y : X4) :
    form g x (c • y) = c * form g x y :=
  (formLinear g x).map_smul c y

lemma tetra_coord_unique {g : Geometry} (T : Tetrahedron g) {a : Fin 4 → ℝ} {x : X4}
    (hx : ∑ j, a j • T.vertex j = x) (i : Fin 4) :
    a i = -form g (T.normal i) x := by
  have h := congrArg (form g (T.normal i)) hx
  rw [form_sum_right] at h
  simp only [form_smul_right, T.normal_pair, mul_ite, mul_neg, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
  linarith

lemma tetra_coord_rep {g : Geometry} (T : Tetrahedron g) (x : X4) :
    ∑ i, (-form g (T.normal i) x) • T.vertex i = x := by
  let b := basisOfLinearIndependentOfCardEqFinrank T.independent (by simp [X4])
  have hb : ∑ j, b.repr x j • T.vertex j = x := by
    simpa [b] using b.sum_repr x
  have huniq : ∀ i, b.repr x i = -form g (T.normal i) x :=
    tetra_coord_unique T hb
  simpa [huniq] using hb

lemma mem_closedTetrahedron_iff {g : Geometry} (T : Tetrahedron g) (x : X4) :
    x ∈ closedTetrahedron T ↔ InModel g x ∧ ∀ i, form g (T.normal i) x ≤ 0 := by
  constructor
  · rintro ⟨hm, a, ha, rfl⟩
    refine ⟨hm, fun i => ?_⟩
    have h := tetra_coord_unique T (a := a) rfl i
    linarith [ha i]
  · rintro ⟨hm, hn⟩
    refine ⟨hm, fun i => -form g (T.normal i) x, fun i => by linarith [hn i], tetra_coord_rep T x⟩

lemma mem_openTetrahedron_iff {g : Geometry} (T : Tetrahedron g) (x : X4) :
    x ∈ openTetrahedron T ↔ InModel g x ∧ ∀ i, form g (T.normal i) x < 0 := by
  constructor
  · rintro ⟨hm, a, ha, rfl⟩
    refine ⟨hm, fun i => ?_⟩
    have h := tetra_coord_unique T (a := a) rfl i
    linarith [ha i]
  · rintro ⟨hm, hn⟩
    refine ⟨hm, fun i => -form g (T.normal i) x, fun i => by linarith [hn i], tetra_coord_rep T x⟩

lemma mem_closed_not_open_exists_zero {g : Geometry} (T : Tetrahedron g) {x : X4}
    (hc : x ∈ closedTetrahedron T) (ho : x ∉ openTetrahedron T) :
    ∃ i : Fin 4, form g (T.normal i) x = 0 := by
  rw [mem_closedTetrahedron_iff] at hc
  rw [mem_openTetrahedron_iff] at ho
  by_contra! hne
  exact ho ⟨hc.1, fun i => lt_of_le_of_ne (hc.2 i) (hne i)⟩

def sphLiftPos (u : X3) : X4 := coordLift (Real.sqrt (1 - radiusSq u)) u
def sphLiftNeg (u : X3) : X4 := coordLift (-Real.sqrt (1 - radiusSq u)) u
def hypLift (u : X3) : X4 := coordLift (Real.sqrt (1 + radiusSq u)) u

def pullSphPos (S : Set X4) : Set X3 := {u | radiusSq u < 1 ∧ sphLiftPos u ∈ S}
def pullSphNeg (S : Set X4) : Set X3 := {u | radiusSq u < 1 ∧ sphLiftNeg u ∈ S}
def pullHyp (S : Set X4) : Set X3 := {u | hypLift u ∈ S}

lemma radiusSq_nonneg (u : X3) : 0 ≤ radiusSq u :=
  Finset.sum_nonneg fun j _ => sq_nonneg (u j)

lemma continuous_radiusSq : Continuous radiusSq := by
  unfold radiusSq
  fun_prop

lemma continuous_coordLift {f : X3 → ℝ} (hf : Continuous f) :
    Continuous (fun u => coordLift (f u) u) := by
  rw [continuous_pi_iff]
  intro i
  refine Fin.cases ?_ ?_ i
  · simpa [coordLift] using hf
  · intro j
    simpa [coordLift] using continuous_apply j

lemma continuous_sphLiftPos : Continuous sphLiftPos :=
  continuous_coordLift (Real.continuous_sqrt.comp (continuous_const.sub continuous_radiusSq))

lemma continuous_sphLiftNeg : Continuous sphLiftNeg :=
  continuous_coordLift (Real.continuous_sqrt.comp (continuous_const.sub continuous_radiusSq)).neg

lemma continuous_hypLift : Continuous hypLift :=
  continuous_coordLift (Real.continuous_sqrt.comp (continuous_const.add continuous_radiusSq))

lemma continuous_form_right (g : Geometry) (n : X4) : Continuous (fun x => form g n x) := by
  cases g <;> simp only [form] <;> fun_prop

lemma inModel_sphLiftPos {u : X3} (hu : radiusSq u < 1) : InModel .spherical (sphLiftPos u) := by
  have hsub : 0 ≤ 1 - radiusSq u := by linarith
  simp only [InModel, form, sphLiftPos, coordLift, Fin.cons_zero, Fin.cons_succ]
  rw [Real.mul_self_sqrt hsub]
  simp only [radiusSq, sq]
  ring

lemma inModel_sphLiftNeg {u : X3} (hu : radiusSq u < 1) : InModel .spherical (sphLiftNeg u) := by
  have hsub : 0 ≤ 1 - radiusSq u := by linarith
  simp only [InModel, form, sphLiftNeg, coordLift, Fin.cons_zero, Fin.cons_succ, neg_mul_neg]
  rw [Real.mul_self_sqrt hsub]
  simp only [radiusSq, sq]
  ring

lemma inModel_hypLift (u : X3) : InModel .hyperbolic (hypLift u) := by
  have hpos : 0 < 1 + radiusSq u := by linarith [radiusSq_nonneg u]
  simp only [InModel, form, hypLift, coordLift, Fin.cons_zero, Fin.cons_succ]
  refine ⟨?_, Real.sqrt_pos.mpr hpos⟩
  rw [Real.mul_self_sqrt hpos.le]
  simp only [radiusSq, sq]
  ring

lemma measurableSet_pullSphPos (T : Tetrahedron .spherical) :
    MeasurableSet (pullSphPos (closedTetrahedron T)) := by
  have h_eq : pullSphPos (closedTetrahedron T) =
      {u | radiusSq u < 1} ∩ ⋂ i : Fin 4, {u | form .spherical (T.normal i) (sphLiftPos u) ≤ 0} := by
    ext u
    simp only [pullSphPos, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      mem_closedTetrahedron_iff]
    exact ⟨fun ⟨hu, _, hn⟩ => ⟨hu, hn⟩, fun ⟨hu, hn⟩ => ⟨hu, inModel_sphLiftPos hu, hn⟩⟩
  rw [h_eq]
  refine (isOpen_lt continuous_radiusSq continuous_const).measurableSet.inter ?_
  refine MeasurableSet.iInter fun i => ?_
  exact (isClosed_le ((continuous_form_right .spherical (T.normal i)).comp continuous_sphLiftPos)
    continuous_const).measurableSet

lemma measurableSet_pullSphNeg (T : Tetrahedron .spherical) :
    MeasurableSet (pullSphNeg (closedTetrahedron T)) := by
  have h_eq : pullSphNeg (closedTetrahedron T) =
      {u | radiusSq u < 1} ∩ ⋂ i : Fin 4, {u | form .spherical (T.normal i) (sphLiftNeg u) ≤ 0} := by
    ext u
    simp only [pullSphNeg, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      mem_closedTetrahedron_iff]
    exact ⟨fun ⟨hu, _, hn⟩ => ⟨hu, hn⟩, fun ⟨hu, hn⟩ => ⟨hu, inModel_sphLiftNeg hu, hn⟩⟩
  rw [h_eq]
  refine (isOpen_lt continuous_radiusSq continuous_const).measurableSet.inter ?_
  refine MeasurableSet.iInter fun i => ?_
  exact (isClosed_le ((continuous_form_right .spherical (T.normal i)).comp continuous_sphLiftNeg)
    continuous_const).measurableSet

lemma measurableSet_pullHyp (T : Tetrahedron .hyperbolic) :
    MeasurableSet (pullHyp (closedTetrahedron T)) := by
  have h_eq : pullHyp (closedTetrahedron T) =
      ⋂ i : Fin 4, {u | form .hyperbolic (T.normal i) (hypLift u) ≤ 0} := by
    ext u
    simp only [pullHyp, Set.mem_ofPred_eq, Set.mem_iInter, mem_closedTetrahedron_iff]
    exact ⟨fun ⟨_, hn⟩ => hn, fun hn => ⟨inModel_hypLift u, hn⟩⟩
  rw [h_eq]
  refine MeasurableSet.iInter fun i => ?_
  exact (isClosed_le ((continuous_form_right .hyperbolic (T.normal i)).comp continuous_hypLift)
    continuous_const).measurableSet

lemma volume_quad_roots_eq_zero {A B C : ℝ} (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    volume {t : ℝ | A * t ^ 2 + B * t + C = 0} = 0 := by
  rcases ne_or_eq A 0 with hA | hA
  · let d := B ^ 2 - 4 * A * C
    let r₁ := (Real.sqrt d - B) / (2 * A)
    let r₂ := (-Real.sqrt d - B) / (2 * A)
    have hsub : {t : ℝ | A * t ^ 2 + B * t + C = 0} ⊆ {r₁} ∪ {r₂} := by
      intro t ht
      simp only [Set.mem_ofPred_eq] at ht
      have hsq : (2 * A * t + B) ^ 2 = d := by
        dsimp [d]; linear_combination 4 * A * ht
      have hd : 0 ≤ d := by rw [← hsq]; positivity
      have hsq2 : (2 * A * t + B) ^ 2 = (Real.sqrt d) ^ 2 := by rw [hsq, Real.sq_sqrt hd]
      have h2A : 2 * A ≠ 0 := mul_ne_zero two_ne_zero hA
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with h1 | h2
      · left
        simp only [Set.mem_singleton_iff, r₁]
        rw [eq_div_iff h2A]
        linarith
      · right
        simp only [Set.mem_singleton_iff, r₂]
        rw [eq_div_iff h2A]
        linarith
    exact measure_mono_null hsub (measure_union_null Real.volume_singleton Real.volume_singleton)
  · rcases ne_or_eq B 0 with hB | hB
    · have hsub : {t : ℝ | A * t ^ 2 + B * t + C = 0} ⊆ {-C / B} := by
        intro t ht
        simp only [Set.mem_ofPred_eq, hA, zero_mul, zero_add] at ht
        simp only [Set.mem_singleton_iff]
        rw [eq_div_iff hB]
        linarith
      exact measure_mono_null hsub Real.volume_singleton
    · have hC : C ≠ 0 := by tauto
      have hemp : {t : ℝ | A * t ^ 2 + B * t + C = 0} = ∅ := by
        ext t
        simp [hA, hB, hC]
      simp [hemp]

lemma volume_quad_fiber_eq_zero {S : Set X3} (hs : MeasurableSet S) (k : Fin 3)
    (hfib : ∀ v : Fin 2 → ℝ, ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
      ∀ t : ℝ, k.insertNth t v ∈ S → A * t ^ 2 + B * t + C = 0) :
    volume S = 0 := by
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ X3 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm _
  rw [← he.measure_preimage hs.nullMeasurableSet]
  rw [Measure.prod_apply_symm (e.measurable hs)]
  have hzero : ∀ v : Fin 2 → ℝ, volume ((fun t : ℝ => (t, v)) ⁻¹' (e ⁻¹' S)) = 0 := by
    intro v
    rcases hfib v with ⟨A, B, C, hABC, himp⟩
    refine measure_mono_null (fun t ht => ?_) (volume_quad_roots_eq_zero hABC)
    apply himp t
    simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using ht
  simp [hzero]

lemma sph_quad_coeffs {a₀ a₁ a₂ a₃ v₀ v₁ : ℝ} (ha₁ : a₁ ≠ 0) :
    ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
      ∀ t : ℝ, t ^ 2 + v₀ ^ 2 + v₁ ^ 2 < 1 →
        a₀ * Real.sqrt (1 - (t ^ 2 + v₀ ^ 2 + v₁ ^ 2)) + (a₁ * t + a₂ * v₀ + a₃ * v₁) = 0 →
        A * t ^ 2 + B * t + C = 0 := by
  refine ⟨a₁ ^ 2 + a₀ ^ 2, 2 * a₁ * (a₂ * v₀ + a₃ * v₁),
    (a₂ * v₀ + a₃ * v₁) ^ 2 - a₀ ^ 2 * (1 - v₀ ^ 2 - v₁ ^ 2),
    Or.inl (ne_of_gt (by have := sq_pos_of_ne_zero ha₁; positivity)), fun t hlt heq => ?_⟩
  have h1 : a₁ * t + a₂ * v₀ + a₃ * v₁ = -(a₀ * Real.sqrt (1 - (t ^ 2 + v₀ ^ 2 + v₁ ^ 2))) := by
    linarith
  have hsq : (a₁ * t + a₂ * v₀ + a₃ * v₁) ^ 2 = a₀ ^ 2 * (1 - (t ^ 2 + v₀ ^ 2 + v₁ ^ 2)) := by
    rw [h1, neg_sq, mul_pow, Real.sq_sqrt (by linarith)]
  linear_combination hsq

lemma hyp_quad_coeffs {a₀ a₁ a₂ a₃ v₀ v₁ : ℝ} (ha₁ : a₁ ≠ 0) :
    ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
      ∀ t : ℝ,
        -(a₀ * Real.sqrt (1 + (t ^ 2 + v₀ ^ 2 + v₁ ^ 2))) + (a₁ * t + a₂ * v₀ + a₃ * v₁) = 0 →
        A * t ^ 2 + B * t + C = 0 := by
  refine ⟨a₁ ^ 2 - a₀ ^ 2, 2 * a₁ * (a₂ * v₀ + a₃ * v₁),
    (a₂ * v₀ + a₃ * v₁) ^ 2 - a₀ ^ 2 * (1 + v₀ ^ 2 + v₁ ^ 2), ?_, fun t heq => ?_⟩
  · by_contra! hall
    rcases hall with ⟨hA, hB, hC⟩
    have ha₀2 : 0 < a₀ ^ 2 := by
      have := sq_pos_of_ne_zero ha₁
      linarith
    have hlin : a₂ * v₀ + a₃ * v₁ = 0 := by
      have h2a₁ : 2 * a₁ ≠ 0 := mul_ne_zero two_ne_zero ha₁
      exact (mul_eq_zero.mp hB).resolve_left h2a₁
    rw [hlin] at hC
    nlinarith [sq_nonneg v₀, sq_nonneg v₁]
  · have h1 : a₁ * t + a₂ * v₀ + a₃ * v₁ = a₀ * Real.sqrt (1 + (t ^ 2 + v₀ ^ 2 + v₁ ^ 2)) := by
      linarith
    have hsq : (a₁ * t + a₂ * v₀ + a₃ * v₁) ^ 2 = a₀ ^ 2 * (1 + (t ^ 2 + v₀ ^ 2 + v₁ ^ 2)) := by
      rw [h1, mul_pow, Real.sq_sqrt (by positivity)]
    linear_combination hsq

lemma insertNth0_eval (t : ℝ) (v : Fin 2 → ℝ) :
    let u : X3 := Fin.insertNth (α := fun _ => ℝ) 0 t v
    u 0 = t ∧ u 1 = v 0 ∧ u 2 = v 1 := ⟨rfl, rfl, rfl⟩

lemma insertNth1_eval (t : ℝ) (v : Fin 2 → ℝ) :
    let u : X3 := Fin.insertNth (α := fun _ => ℝ) 1 t v
    u 0 = v 0 ∧ u 1 = t ∧ u 2 = v 1 := ⟨rfl, rfl, rfl⟩

lemma insertNth2_eval (t : ℝ) (v : Fin 2 → ℝ) :
    let u : X3 := Fin.insertNth (α := fun _ => ℝ) 2 t v
    u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = t := ⟨rfl, rfl, rfl⟩

lemma volume_hyperplane_sphPos {n : X4} (hn : 0 < form .spherical n n) :
    volume {u : X3 | radiusSq u < 1 ∧ form .spherical n (sphLiftPos u) = 0} = 0 := by
  have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  by_cases hspatial : ∀ k : Fin 3, n k.succ = 0
  · have hn0 : n 0 ≠ 0 := by
      intro h0
      simp only [form, Fin.sum_univ_three, h0, hspatial 0, hspatial 1, hspatial 2] at hn
      linarith
    have hemp : {u : X3 | radiusSq u < 1 ∧ form .spherical n (sphLiftPos u) = 0} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hu
      simp only [form, sphLiftPos, coordLift, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_three,
        hspatial 0, hspatial 1, hspatial 2, zero_mul, add_zero]
      exact mul_ne_zero hn0 (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))
    simp [hemp]
  · obtain ⟨k, hk⟩ : ∃ k : Fin 3, n k.succ ≠ 0 := by
      by_contra! hall
      exact hspatial hall
    have hs : MeasurableSet {u : X3 | radiusSq u < 1 ∧ form .spherical n (sphLiftPos u) = 0} :=
      (isOpen_lt continuous_radiusSq continuous_const).measurableSet.inter
        (isClosed_eq ((continuous_form_right .spherical n).comp continuous_sphLiftPos)
          continuous_const).measurableSet
    apply volume_quad_fiber_eq_zero hs k
    intro v
    fin_cases k
    · change n 1 ≠ 0 at hk
      rcases sph_quad_coeffs (v₀ := v 0) (v₁ := v 1) (a₀ := n 0) (a₂ := n 2) (a₃ := n 3) hk with
        ⟨A, B, C, hABC, himp⟩
      refine ⟨A, B, C, hABC, fun t ht => himp t ?_ ?_⟩
      · rcases insertNth0_eval t v with ⟨h0, h1, h2⟩
        have h := ht.1
        change radiusSq (Fin.insertNth (α := fun _ => ℝ) 0 t v) < 1 at h
        simp only [radiusSq, Fin.sum_univ_three, h0, h1, h2] at h
        linarith
      · rcases insertNth0_eval t v with ⟨h0, h1, h2⟩
        have h := ht.2
        change form .spherical n (sphLiftPos (Fin.insertNth (α := fun _ => ℝ) 0 t v)) = 0 at h
        simp only [form, sphLiftPos, coordLift, radiusSq, Fin.sum_univ_three,
          Fin.cons_zero, Fin.cons_succ, hs0, hs1, hs2, h0, h1, h2] at h
        linarith
    · change n 2 ≠ 0 at hk
      rcases sph_quad_coeffs (v₀ := v 0) (v₁ := v 1) (a₀ := n 0) (a₂ := n 1) (a₃ := n 3) hk with
        ⟨A, B, C, hABC, himp⟩
      refine ⟨A, B, C, hABC, fun t ht => himp t ?_ ?_⟩
      · rcases insertNth1_eval t v with ⟨h0, h1, h2⟩
        have h := ht.1
        change radiusSq (Fin.insertNth (α := fun _ => ℝ) 1 t v) < 1 at h
        simp only [radiusSq, Fin.sum_univ_three, h0, h1, h2] at h
        linarith
      · rcases insertNth1_eval t v with ⟨h0, h1, h2⟩
        have h := ht.2
        change form .spherical n (sphLiftPos (Fin.insertNth (α := fun _ => ℝ) 1 t v)) = 0 at h
        simp only [form, sphLiftPos, coordLift, radiusSq, Fin.sum_univ_three,
          Fin.cons_zero, Fin.cons_succ, hs0, hs1, hs2, h0, h1, h2] at h
        have hr : 1 - (v 0 ^ 2 + t ^ 2 + v 1 ^ 2) = 1 - (t ^ 2 + v 0 ^ 2 + v 1 ^ 2) := by ring
        rw [hr] at h
        linarith
    · change n 3 ≠ 0 at hk
      rcases sph_quad_coeffs (v₀ := v 0) (v₁ := v 1) (a₀ := n 0) (a₂ := n 1) (a₃ := n 2) hk with
        ⟨A, B, C, hABC, himp⟩
      refine ⟨A, B, C, hABC, fun t ht => himp t ?_ ?_⟩
      · rcases insertNth2_eval t v with ⟨h0, h1, h2⟩
        have h := ht.1
        change radiusSq (Fin.insertNth (α := fun _ => ℝ) 2 t v) < 1 at h
        simp only [radiusSq, Fin.sum_univ_three, h0, h1, h2] at h
        linarith
      · rcases insertNth2_eval t v with ⟨h0, h1, h2⟩
        have h := ht.2
        change form .spherical n (sphLiftPos (Fin.insertNth (α := fun _ => ℝ) 2 t v)) = 0 at h
        simp only [form, sphLiftPos, coordLift, radiusSq, Fin.sum_univ_three,
          Fin.cons_zero, Fin.cons_succ, hs0, hs1, hs2, h0, h1, h2] at h
        have hr : 1 - (v 0 ^ 2 + v 1 ^ 2 + t ^ 2) = 1 - (t ^ 2 + v 0 ^ 2 + v 1 ^ 2) := by ring
        rw [hr] at h
        linarith

lemma volume_hyperplane_sphNeg {n : X4} (hn : 0 < form .spherical n n) :
    volume {u : X3 | radiusSq u < 1 ∧ form .spherical n (sphLiftNeg u) = 0} = 0 := by
  let n' : X4 := coordLift (-n 0) (fun j => n j.succ)
  have hn' : 0 < form .spherical n' n' := by
    simpa [n', form, coordLift] using hn
  have heq : {u : X3 | radiusSq u < 1 ∧ form .spherical n (sphLiftNeg u) = 0} =
      {u : X3 | radiusSq u < 1 ∧ form .spherical n' (sphLiftPos u) = 0} := by
    ext u
    simp only [Set.mem_ofPred_eq, n', form, sphLiftNeg, sphLiftPos, coordLift,
      Fin.cons_zero, Fin.cons_succ]
    ring_nf
  rw [heq]
  exact volume_hyperplane_sphPos hn'

lemma volume_hyperplane_hyp {n : X4} (hn : 0 < form .hyperbolic n n) :
    volume {u : X3 | form .hyperbolic n (hypLift u) = 0} = 0 := by
  have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, n k.succ ≠ 0 := by
    by_contra! hall
    simp only [form, Fin.sum_univ_three, hall 0, hall 1, hall 2, zero_mul, add_zero] at hn
    nlinarith [sq_nonneg (n 0)]
  have hs : MeasurableSet {u : X3 | form .hyperbolic n (hypLift u) = 0} :=
    (isClosed_eq ((continuous_form_right .hyperbolic n).comp continuous_hypLift)
      continuous_const).measurableSet
  apply volume_quad_fiber_eq_zero hs k
  intro v
  fin_cases k
  · change n 1 ≠ 0 at hk
    rcases hyp_quad_coeffs (v₀ := v 0) (v₁ := v 1) (a₀ := n 0) (a₂ := n 2) (a₃ := n 3) hk with
      ⟨A, B, C, hABC, himp⟩
    refine ⟨A, B, C, hABC, fun t ht => himp t ?_⟩
    rcases insertNth0_eval t v with ⟨h0, h1, h2⟩
    change form .hyperbolic n (hypLift (Fin.insertNth (α := fun _ => ℝ) 0 t v)) = 0 at ht
    simp only [form, hypLift, coordLift, radiusSq, Fin.sum_univ_three,
      Fin.cons_zero, Fin.cons_succ, hs0, hs1, hs2, h0, h1, h2] at ht
    linarith
  · change n 2 ≠ 0 at hk
    rcases hyp_quad_coeffs (v₀ := v 0) (v₁ := v 1) (a₀ := n 0) (a₂ := n 1) (a₃ := n 3) hk with
      ⟨A, B, C, hABC, himp⟩
    refine ⟨A, B, C, hABC, fun t ht => himp t ?_⟩
    rcases insertNth1_eval t v with ⟨h0, h1, h2⟩
    change form .hyperbolic n (hypLift (Fin.insertNth (α := fun _ => ℝ) 1 t v)) = 0 at ht
    simp only [form, hypLift, coordLift, radiusSq, Fin.sum_univ_three,
      Fin.cons_zero, Fin.cons_succ, hs0, hs1, hs2, h0, h1, h2] at ht
    have hr : 1 + (v 0 ^ 2 + t ^ 2 + v 1 ^ 2) = 1 + (t ^ 2 + v 0 ^ 2 + v 1 ^ 2) := by ring
    rw [hr] at ht
    linarith
  · change n 3 ≠ 0 at hk
    rcases hyp_quad_coeffs (v₀ := v 0) (v₁ := v 1) (a₀ := n 0) (a₂ := n 1) (a₃ := n 2) hk with
      ⟨A, B, C, hABC, himp⟩
    refine ⟨A, B, C, hABC, fun t ht => himp t ?_⟩
    rcases insertNth2_eval t v with ⟨h0, h1, h2⟩
    change form .hyperbolic n (hypLift (Fin.insertNth (α := fun _ => ℝ) 2 t v)) = 0 at ht
    simp only [form, hypLift, coordLift, radiusSq, Fin.sum_univ_three,
      Fin.cons_zero, Fin.cons_succ, hs0, hs1, hs2, h0, h1, h2] at ht
    have hr : 1 + (v 0 ^ 2 + v 1 ^ 2 + t ^ 2) = 1 + (t ^ 2 + v 0 ^ 2 + v 1 ^ 2) := by ring
    rw [hr] at ht
    linarith

lemma aedisjoint_pullSphPos (P : Polyhedron .spherical) {i j : Fin P.count} (hij : i ≠ j) :
    AEDisjoint volume (pullSphPos (closedTetrahedron (P.piece i)))
      (pullSphPos (closedTetrahedron (P.piece j))) := by
  change volume (pullSphPos (closedTetrahedron (P.piece i)) ∩
    pullSphPos (closedTetrahedron (P.piece j))) = 0
  have hsub : pullSphPos (closedTetrahedron (P.piece i)) ∩
      pullSphPos (closedTetrahedron (P.piece j)) ⊆
      (⋃ m : Fin 4, {u | radiusSq u < 1 ∧ form .spherical ((P.piece i).normal m) (sphLiftPos u) = 0}) ∪
      (⋃ m : Fin 4, {u | radiusSq u < 1 ∧ form .spherical ((P.piece j).normal m) (sphLiftPos u) = 0}) := by
    rintro u ⟨⟨hu, hi⟩, ⟨_, hj⟩⟩
    by_cases hio : sphLiftPos u ∈ openTetrahedron (P.piece i)
    · have hjo : sphLiftPos u ∉ openTetrahedron (P.piece j) :=
        Set.disjoint_left.mp (P.disjoint_interior hij) hio
      rcases mem_closed_not_open_exists_zero (P.piece j) hj hjo with ⟨m, hm⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨m, hu, hm⟩)
    · rcases mem_closed_not_open_exists_zero (P.piece i) hi hio with ⟨m, hm⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨m, hu, hm⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact measure_iUnion_null fun m => volume_hyperplane_sphPos ((P.piece i).normal_pos m)
  · exact measure_iUnion_null fun m => volume_hyperplane_sphPos ((P.piece j).normal_pos m)

lemma aedisjoint_pullSphNeg (P : Polyhedron .spherical) {i j : Fin P.count} (hij : i ≠ j) :
    AEDisjoint volume (pullSphNeg (closedTetrahedron (P.piece i)))
      (pullSphNeg (closedTetrahedron (P.piece j))) := by
  change volume (pullSphNeg (closedTetrahedron (P.piece i)) ∩
    pullSphNeg (closedTetrahedron (P.piece j))) = 0
  have hsub : pullSphNeg (closedTetrahedron (P.piece i)) ∩
      pullSphNeg (closedTetrahedron (P.piece j)) ⊆
      (⋃ m : Fin 4, {u | radiusSq u < 1 ∧ form .spherical ((P.piece i).normal m) (sphLiftNeg u) = 0}) ∪
      (⋃ m : Fin 4, {u | radiusSq u < 1 ∧ form .spherical ((P.piece j).normal m) (sphLiftNeg u) = 0}) := by
    rintro u ⟨⟨hu, hi⟩, ⟨_, hj⟩⟩
    by_cases hio : sphLiftNeg u ∈ openTetrahedron (P.piece i)
    · have hjo : sphLiftNeg u ∉ openTetrahedron (P.piece j) :=
        Set.disjoint_left.mp (P.disjoint_interior hij) hio
      rcases mem_closed_not_open_exists_zero (P.piece j) hj hjo with ⟨m, hm⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨m, hu, hm⟩)
    · rcases mem_closed_not_open_exists_zero (P.piece i) hi hio with ⟨m, hm⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨m, hu, hm⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact measure_iUnion_null fun m => volume_hyperplane_sphNeg ((P.piece i).normal_pos m)
  · exact measure_iUnion_null fun m => volume_hyperplane_sphNeg ((P.piece j).normal_pos m)

lemma aedisjoint_pullHyp (P : Polyhedron .hyperbolic) {i j : Fin P.count} (hij : i ≠ j) :
    AEDisjoint volume (pullHyp (closedTetrahedron (P.piece i)))
      (pullHyp (closedTetrahedron (P.piece j))) := by
  change volume (pullHyp (closedTetrahedron (P.piece i)) ∩
    pullHyp (closedTetrahedron (P.piece j))) = 0
  have hsub : pullHyp (closedTetrahedron (P.piece i)) ∩
      pullHyp (closedTetrahedron (P.piece j)) ⊆
      (⋃ m : Fin 4, {u | form .hyperbolic ((P.piece i).normal m) (hypLift u) = 0}) ∪
      (⋃ m : Fin 4, {u | form .hyperbolic ((P.piece j).normal m) (hypLift u) = 0}) := by
    rintro u ⟨hi, hj⟩
    by_cases hio : hypLift u ∈ openTetrahedron (P.piece i)
    · have hjo : hypLift u ∉ openTetrahedron (P.piece j) :=
        Set.disjoint_left.mp (P.disjoint_interior hij) hio
      rcases mem_closed_not_open_exists_zero (P.piece j) hj hjo with ⟨m, hm⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩)
    · rcases mem_closed_not_open_exists_zero (P.piece i) hi hio with ⟨m, hm⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨m, hm⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact measure_iUnion_null fun m => volume_hyperplane_hyp ((P.piece i).normal_pos m)
  · exact measure_iUnion_null fun m => volume_hyperplane_hyp ((P.piece j).normal_pos m)

lemma neg_form_hyp_ge_one {x y : X4} (hx : InModel .hyperbolic x) (hy : InModel .hyperbolic y) :
    1 ≤ -form .hyperbolic x y := by
  rcases hx with ⟨hxx, hx0⟩
  rcases hy with ⟨hyy, hy0⟩
  have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  simp only [form, Fin.sum_univ_three, hs0, hs1, hs2] at hxx hyy ⊢
  have hx1 : 1 ≤ x 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hy1 : 1 ≤ y 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have hlag : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤ (x 0 * y 0 - 1) ^ 2 := by
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1),
      sq_nonneg (x 1 * y 3 - x 3 * y 1), sq_nonneg (x 2 * y 3 - x 3 * y 2)]
  have hnonneg : 0 ≤ x 0 * y 0 - 1 := by nlinarith
  nlinarith

lemma closedTetrahedron_hyp_x0_le (T : Tetrahedron .hyperbolic) {x : X4}
    (hx : x ∈ closedTetrahedron T) : x 0 ≤ ∑ i, T.vertex i 0 := by
  rcases hx with ⟨hm, a, ha, rfl⟩
  have hexp : form .hyperbolic (∑ i, a i • T.vertex i) (∑ j, a j • T.vertex j) =
      ∑ i, ∑ j, a i * a j * form .hyperbolic (T.vertex i) (T.vertex j) := by
    rw [form_symm, form_sum_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [form_smul_right, form_symm, form_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [form_smul_right]
    ring
  have h1 : ∑ i, ∑ j, a i * a j * (-form .hyperbolic (T.vertex i) (T.vertex j)) = 1 := by
    have h := hm.1
    have hneg : ∑ i, ∑ j, a i * a j * (-form .hyperbolic (T.vertex i) (T.vertex j)) =
        -(∑ i, ∑ j, a i * a j * form .hyperbolic (T.vertex i) (T.vertex j)) := by
      simp [← Finset.sum_neg_distrib]
    linarith
  have hsq : (∑ i, a i) ^ 2 ≤ 1 := by
    calc
      (∑ i, a i) ^ 2 = ∑ i, ∑ j, a i * a j * 1 := by
        simp only [sq, Fintype.sum_mul_sum, mul_one]
      _ ≤ ∑ i, ∑ j, a i * a j * (-form .hyperbolic (T.vertex i) (T.vertex j)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left
          (neg_form_hyp_ge_one (T.vertex_mem i) (T.vertex_mem j)) (mul_nonneg (ha i) (ha j))
      _ = 1 := h1
  have hsum_nonneg : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  have hsum_le : ∑ i, a i ≤ 1 := by nlinarith
  have hai_le : ∀ i, a i ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)).trans hsum_le
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hv0 : 0 ≤ T.vertex i 0 := (T.vertex_mem i).2.le
  nlinarith [hai_le i]

lemma integrableOn_pullHyp (T : Tetrahedron .hyperbolic) :
    IntegrableOn (fun u : X3 => (Real.sqrt (1 + radiusSq u))⁻¹)
      (pullHyp (closedTetrahedron T)) volume := by
  let M : ℝ := ∑ i, T.vertex i 0
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => (T.vertex_mem i).2.le
  have hsub : pullHyp (closedTetrahedron T) ⊆ Metric.closedBall (0 : X3) M := by
    intro u hu
    have hx0 : Real.sqrt (1 + radiusSq u) ≤ M := by
      simpa [hypLift, coordLift, M] using closedTetrahedron_hyp_x0_le T hu
    have hrad : radiusSq u ≤ M ^ 2 := by
      have hpos : 0 ≤ 1 + radiusSq u := by linarith [radiusSq_nonneg u]
      have hsq : (Real.sqrt (1 + radiusSq u)) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hx0 2
      rw [Real.sq_sqrt hpos] at hsq
      linarith
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM]
    intro j
    have hj : u j ^ 2 ≤ M ^ 2 :=
      (Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ j)).trans hrad
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hcont : Continuous (fun u : X3 => (Real.sqrt (1 + radiusSq u))⁻¹) := by
    refine Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.add continuous_radiusSq)) ?_
    intro u
    exact ne_of_gt (Real.sqrt_pos.mpr (by linarith [radiusSq_nonneg u]))
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : X3) M)).mono_set hsub

lemma lintegral_Ioo_inv_sqrt_sq_sub_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Set.Ioo (-a) a, ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹) ≤ 4 := by
  have hpos_half : ∫⁻ t in Set.Ioo 0 a, ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹) ≤ 2 := by
    have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) a,
        ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹) ≤
          ENNReal.ofReal ((Real.sqrt a)⁻¹) * ENNReal.ofReal ((a - t) ^ (-(1 / 2 : ℝ))) := by
      intro t ht
      have hat : 0 < a - t := sub_pos.mpr ht.2
      have hprod : a * (a - t) ≤ a ^ 2 - t ^ 2 := by nlinarith [ht.1]
      have hsqrt_le : Real.sqrt a * Real.sqrt (a - t) ≤ Real.sqrt (a ^ 2 - t ^ 2) := by
        rw [← Real.sqrt_mul ha.le]
        exact Real.sqrt_le_sqrt hprod
      have hinv_le : (Real.sqrt (a ^ 2 - t ^ 2))⁻¹ ≤ (Real.sqrt a)⁻¹ * (Real.sqrt (a - t))⁻¹ := by
        rw [← mul_inv]
        exact inv_anti₀ (mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hat)) hsqrt_le
      have hrpow : (Real.sqrt (a - t))⁻¹ = (a - t) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hat.le]
      rw [← ENNReal.ofReal_mul (by positivity), ← hrpow]
      exact ENNReal.ofReal_le_ofReal hinv_le
    have hint_s : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 a :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hint_t : IntegrableOn (fun t : ℝ => (a - t) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 a) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
      simpa using (hint_s.comp_sub_left a).symm
    have hval : ∫ t in Set.Ioo 0 a, (a - t) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt a := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le]
      rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) a]
      simp only [sub_self, sub_zero]
      rw [integral_rpow (Or.inl (by norm_num))]
      have hexp : (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
      ring
    have hm_ofReal : Measurable (fun t : ℝ => ENNReal.ofReal ((a - t) ^ (-(1 / 2 : ℝ)))) := by
      fun_prop
    have hae_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 a)] fun t : ℝ => (a - t) ^ (-(1 / 2 : ℝ)) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        Real.rpow_nonneg (sub_pos.mpr ht.2).le _
    calc
      ∫⁻ t in Set.Ioo 0 a, ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹)
        ≤ ∫⁻ t in Set.Ioo 0 a,
            ENNReal.ofReal ((Real.sqrt a)⁻¹) * ENNReal.ofReal ((a - t) ^ (-(1 / 2 : ℝ))) :=
          setLIntegral_mono' measurableSet_Ioo hbound
      _ = ENNReal.ofReal ((Real.sqrt a)⁻¹) *
            ∫⁻ t in Set.Ioo 0 a, ENNReal.ofReal ((a - t) ^ (-(1 / 2 : ℝ))) := by
          rw [lintegral_const_mul _ hm_ofReal]
      _ = ENNReal.ofReal ((Real.sqrt a)⁻¹) *
            ENNReal.ofReal (∫ t in Set.Ioo 0 a, (a - t) ^ (-(1 / 2 : ℝ))) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_t hae_nonneg]
      _ = ENNReal.ofReal ((Real.sqrt a)⁻¹ * (2 * Real.sqrt a)) := by
          rw [hval, ← ENNReal.ofReal_mul (by positivity)]
      _ = 2 := by
          have hsa : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
          have h2 : (Real.sqrt a)⁻¹ * (2 * Real.sqrt a) = 2 := by field_simp [hsa]
          rw [h2]
          norm_num
  have hneg_half : ∫⁻ t in Set.Ioo (-a) 0, ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹) ≤ 2 := by
    let negE := MeasurableEquiv.neg ℝ
    have hmp : MeasurePreserving negE volume volume := Measure.measurePreserving_neg volume
    have heq : ∫⁻ t in Set.Ioo (-a) 0, ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹) =
        ∫⁻ s in Set.Ioo 0 a, ENNReal.ofReal ((Real.sqrt (a ^ 2 - s ^ 2))⁻¹) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      rw [← hmp.lintegral_comp_emb negE.measurableEmbedding]
      congr 1
      ext s
      by_cases hs : s ∈ Set.Ioo 0 a
      · have hns : -s ∈ Set.Ioo (-a) 0 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        simp [negE, Set.indicator_of_mem hs, Set.indicator_of_mem hns]
      · have hns : -s ∉ Set.Ioo (-a) 0 := by
          intro h
          exact hs ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [negE, Set.indicator_of_notMem hs, Set.indicator_of_notMem hns]
    exact heq.le.trans hpos_half
  have hcov : Set.Ioo (-a) a ⊆ (Set.Ioo (-a) 0 ∪ {0}) ∪ Set.Ioo 0 a := by
    intro t ht
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨ht.1, hlt⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨hgt, ht.2⟩
  have hzero : ∫⁻ t in ({0} : Set ℝ), ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹) = 0 := by
    simp [Measure.restrict_singleton]
  calc
    ∫⁻ t in Set.Ioo (-a) a, ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹)
      ≤ ∫⁻ t in (Set.Ioo (-a) 0 ∪ {0}) ∪ Set.Ioo 0 a,
          ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹) := lintegral_mono_set hcov
    _ ≤ (∫⁻ t in Set.Ioo (-a) 0 ∪ {0}, ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹)) +
          ∫⁻ t in Set.Ioo 0 a, ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹) :=
        lintegral_union_le _ _ _
    _ ≤ ((∫⁻ t in Set.Ioo (-a) 0, ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹)) +
          ∫⁻ t in ({0} : Set ℝ), ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹)) +
          ∫⁻ t in Set.Ioo 0 a, ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹) := by
        gcongr
        exact lintegral_union_le _ _ _
    _ ≤ (2 + 0) + 2 := by
        rw [hzero]
        gcongr
    _ = 4 := by norm_num

lemma integrableOn_unitBall_sph :
    IntegrableOn (fun u : X3 => (Real.sqrt (1 - radiusSq u))⁻¹) {u : X3 | radiusSq u < 1} volume := by
  let B : Set X3 := {u | radiusSq u < 1}
  let f : X3 → ℝ := fun u => (Real.sqrt (1 - radiusSq u))⁻¹
  have hB : MeasurableSet B := (isOpen_lt continuous_radiusSq continuous_const).measurableSet
  have hf_meas : Measurable f := by
    unfold f radiusSq
    fun_prop
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  change ∫⁻ u in B, ‖f u‖ₑ ∂volume < ⊤
  have henorm : ∀ u : X3, ‖f u‖ₑ = ENNReal.ofReal (f u) := fun u =>
    Real.enorm_eq_ofReal (by dsimp [f]; positivity)
  simp_rw [henorm]
  rw [← lintegral_indicator hB]
  let g : X3 → ℝ≥0∞ := B.indicator (fun u => ENNReal.ofReal (f u))
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp hf_meas).indicator hB
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ X3 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _
  have he_rad : ∀ (t : ℝ) (v : Fin 2 → ℝ), radiusSq (e (t, v)) = t ^ 2 + (v 0 ^ 2 + v 1 ^ 2) := by
    intro t v
    have h0 : e (t, v) 0 = t := rfl
    have h1 : e (t, v) 1 = v 0 := rfl
    have h2 : e (t, v) 2 = v 1 := rfl
    simp only [radiusSq, Fin.sum_univ_three, h0, h1, h2]
    ring
  let K : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 => Set.Icc (-1 : ℝ) 1
  have hK_meas : MeasurableSet K := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hK_fin : volume K < ⊤ :=
    (isCompact_univ_pi fun _ : Fin 2 => isCompact_Icc).measure_lt_top
  have hinner : ∀ v : Fin 2 → ℝ,
      ∫⁻ t : ℝ, g (e (t, v)) ∂volume ≤ K.indicator (fun _ => (4 : ℝ≥0∞)) v := by
    intro v
    by_cases hρ : v 0 ^ 2 + v 1 ^ 2 < 1
    · have hvK : v ∈ K := by
        intro j _
        fin_cases j
        · change v 0 ∈ Set.Icc (-1) 1
          exact ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
                 by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩
        · change v 1 ∈ Set.Icc (-1) 1
          exact ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
                 by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩
      rw [Set.indicator_of_mem hvK]
      let a := Real.sqrt (1 - (v 0 ^ 2 + v 1 ^ 2))
      have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
      have ha2 : a ^ 2 = 1 - (v 0 ^ 2 + v 1 ^ 2) := Real.sq_sqrt (by linarith)
      have hfun : (fun t : ℝ => g (e (t, v))) =
          (Set.Ioo (-a) a).indicator
            (fun t => ENNReal.ofReal ((Real.sqrt (a ^ 2 - t ^ 2))⁻¹)) := by
        ext t
        have hmem : e (t, v) ∈ B ↔ t ∈ Set.Ioo (-a) a := by
          simp only [B, Set.mem_ofPred_eq, he_rad, Set.mem_Ioo]
          constructor
          · intro hlt
            have hsq : t ^ 2 < a ^ 2 := by linarith
            exact ⟨by nlinarith, by nlinarith⟩
          · rintro ⟨ht1, ht2⟩
            have hsq : t ^ 2 < a ^ 2 := by nlinarith
            linarith
        by_cases ht : t ∈ Set.Ioo (-a) a
        · rw [Set.indicator_of_mem ht]
          simp only [g, Set.indicator_of_mem (hmem.mpr ht), f, he_rad]
          have hsub : 1 - (t ^ 2 + (v 0 ^ 2 + v 1 ^ 2)) = a ^ 2 - t ^ 2 := by linarith
          rw [hsub]
        · rw [Set.indicator_of_notMem ht]
          simp only [g, Set.indicator_of_notMem (mt hmem.mp ht)]
      rw [hfun, lintegral_indicator measurableSet_Ioo]
      exact lintegral_Ioo_inv_sqrt_sq_sub_le ha
    · have hzero : ∀ t : ℝ, g (e (t, v)) = 0 := by
        intro t
        have hnot : e (t, v) ∉ B := by
          simp only [B, Set.mem_ofPred_eq, he_rad]
          nlinarith [sq_nonneg t]
        simp [g, Set.indicator_of_notMem hnot]
      simp [hzero]
  calc
    ∫⁻ u : X3, g u ∂volume
      = ∫⁻ p : ℝ × (Fin 2 → ℝ), g (e p) ∂volume.prod volume := by
        rw [← he.lintegral_comp_emb e.measurableEmbedding]
    _ = ∫⁻ v : Fin 2 → ℝ, ∫⁻ t : ℝ, g (e (t, v)) ∂volume ∂volume :=
        lintegral_prod_symm _ (hg.comp e.measurable).aemeasurable
    _ ≤ ∫⁻ v : Fin 2 → ℝ, K.indicator (fun _ => (4 : ℝ≥0∞)) v ∂volume :=
        lintegral_mono hinner
    _ = 4 * volume K := by
        rw [lintegral_indicator hK_meas, setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top (by norm_num) hK_fin

lemma integrableOn_pullSphPos (S : Set X4) :
    IntegrableOn (fun u : X3 => (Real.sqrt (1 - radiusSq u))⁻¹) (pullSphPos S) volume :=
  integrableOn_unitBall_sph.mono_set fun _ hu => hu.1

lemma integrableOn_pullSphNeg (S : Set X4) :
    IntegrableOn (fun u : X3 => (Real.sqrt (1 - radiusSq u))⁻¹) (pullSphNeg S) volume :=
  integrableOn_unitBall_sph.mono_set fun _ hu => hu.1

lemma integral_biUnion_finset₀ {X : Type*} [MeasurableSpace X] {μ : Measure X} {ι : Type*}
    [DecidableEq ι] (t : Finset ι) {s : ι → Set X} {f : X → ℝ}
    (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hd : Set.Pairwise (↑t) (Function.onFun (AEDisjoint μ) s))
    (hf : ∀ i ∈ t, IntegrableOn f (s i) μ) :
    ∫ x in ⋃ i ∈ t, s i, f x ∂μ = ∑ i ∈ t, ∫ x in s i, f x ∂μ := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat IH =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert] at hs hf hd ⊢
    have hdisj : AEDisjoint μ (s a) (⋃ i ∈ t, s i) := by
      change μ (s a ∩ ⋃ i ∈ t, s i) = 0
      rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi =>
        (hd.2 i hi (ne_of_mem_of_not_mem hi hat).symm).1
    rw [setIntegral_union₀ hdisj (Finset.measurableSet_biUnion t hs.2).nullMeasurableSet
      hf.1 (integrableOn_finset_iUnion.2 hf.2)]
    rw [Finset.sum_insert hat, IH hs.2 hd.1 hf.2]

end HilbertThirdR1H1

end

theorem OMA.solution : OMA.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1.H1 := by
  intro g P
  cases g with
  | spherical =>
    simp only [geometricVolume]
    change (∫ u in HilbertThirdR1H1.pullSphPos (region P), (Real.sqrt (1 - radiusSq u))⁻¹) +
        (∫ u in HilbertThirdR1H1.pullSphNeg (region P), (Real.sqrt (1 - radiusSq u))⁻¹) =
      ∑ i, ((∫ u in HilbertThirdR1H1.pullSphPos (closedTetrahedron (P.piece i)),
          (Real.sqrt (1 - radiusSq u))⁻¹) +
        (∫ u in HilbertThirdR1H1.pullSphNeg (closedTetrahedron (P.piece i)),
          (Real.sqrt (1 - radiusSq u))⁻¹))
    have hpos_eq : HilbertThirdR1H1.pullSphPos (region P) =
        ⋃ i ∈ (Finset.univ : Finset (Fin P.count)),
          HilbertThirdR1H1.pullSphPos (closedTetrahedron (P.piece i)) := by
      ext u
      simp [HilbertThirdR1H1.pullSphPos, region]
    have hneg_eq : HilbertThirdR1H1.pullSphNeg (region P) =
        ⋃ i ∈ (Finset.univ : Finset (Fin P.count)),
          HilbertThirdR1H1.pullSphNeg (closedTetrahedron (P.piece i)) := by
      ext u
      simp [HilbertThirdR1H1.pullSphNeg, region]
    rw [hpos_eq, hneg_eq, Finset.sum_add_distrib]
    congr 1
    · exact HilbertThirdR1H1.integral_biUnion_finset₀ Finset.univ
        (fun i _ => HilbertThirdR1H1.measurableSet_pullSphPos (P.piece i))
        (fun i _ j _ hij => HilbertThirdR1H1.aedisjoint_pullSphPos P hij)
        (fun i _ => HilbertThirdR1H1.integrableOn_pullSphPos _)
    · exact HilbertThirdR1H1.integral_biUnion_finset₀ Finset.univ
        (fun i _ => HilbertThirdR1H1.measurableSet_pullSphNeg (P.piece i))
        (fun i _ j _ hij => HilbertThirdR1H1.aedisjoint_pullSphNeg P hij)
        (fun i _ => HilbertThirdR1H1.integrableOn_pullSphNeg _)
  | hyperbolic =>
    simp only [geometricVolume]
    change (∫ u in HilbertThirdR1H1.pullHyp (region P), (Real.sqrt (1 + radiusSq u))⁻¹) =
      ∑ i, ∫ u in HilbertThirdR1H1.pullHyp (closedTetrahedron (P.piece i)),
        (Real.sqrt (1 + radiusSq u))⁻¹
    have hhyp_eq : HilbertThirdR1H1.pullHyp (region P) =
        ⋃ i ∈ (Finset.univ : Finset (Fin P.count)),
          HilbertThirdR1H1.pullHyp (closedTetrahedron (P.piece i)) := by
      ext u
      simp [HilbertThirdR1H1.pullHyp, region]
    rw [hhyp_eq]
    exact HilbertThirdR1H1.integral_biUnion_finset₀ Finset.univ
      (fun i _ => HilbertThirdR1H1.measurableSet_pullHyp (P.piece i))
      (fun i _ j _ hij => HilbertThirdR1H1.aedisjoint_pullHyp P hij)
      (fun i _ => HilbertThirdR1H1.integrableOn_pullHyp (P.piece i))

import OMAStatements.S_mo_373754

open Set Metric
open scoped BigOperators

namespace OMA.Prism373754

open OMA.S_mo_373754

private abbrev Labels := Fin 3 × Fin 2
private abbrev P3 := Point 3

private theorem vec3_two {R : Type*} (a b c : R) :
    (![a, b, c] : Fin 3 → R) 2 = c := rfl

private def baseX : Fin 3 → ℝ := ![0, 1, 0]
private def baseY : Fin 3 → ℝ := ![0, 0, 1]
private def layer : Fin 2 → ℝ := ![0, 1]

private noncomputable def shift (t : unitInterval) : ℝ := (t : ℝ) / 2

private noncomputable def height (t : unitInterval) : ℝ :=
  Real.sqrt (1 - shift t ^ 2)

private theorem shift_bounds (t : unitInterval) : 0 ≤ shift t ∧ shift t ≤ 1 / 2 := by
  have ht : (t : ℝ) ∈ Icc 0 1 := t.property
  exact ⟨by unfold shift; linarith [ht.1], by unfold shift; linarith [ht.2]⟩

private theorem height_pos (t : unitInterval) : 0 < height t := by
  apply Real.sqrt_pos.2
  obtain ⟨hlt, hgt⟩ := shift_bounds t
  nlinarith

private theorem height_sq (t : unitInterval) : height t ^ 2 = 1 - shift t ^ 2 :=
  Real.sq_sqrt (le_of_lt (Real.sqrt_pos.1 (height_pos t)))

private noncomputable def vertex (t : unitInterval) (v : Labels) : P3 :=
  WithLp.toLp 2 ![baseX v.1 + layer v.2 * shift t, baseY v.1, layer v.2 * height t]

private theorem vertex_continuous (v : Labels) :
    Continuous (fun t : unitInterval => vertex t v) := by
  have hs : Continuous shift := continuous_subtype_val.div_const _
  have hh : Continuous height :=
    Real.continuous_sqrt.comp (continuous_const.sub (hs.pow 2))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.add (continuous_const.mul hs)
  · exact continuous_const
  · exact continuous_const.mul hh

private theorem shift_zero : shift 0 = 0 := by simp [shift]
private theorem shift_one : shift 1 = 1 / 2 := by simp [shift]
private theorem height_zero : height 0 = 1 := by simp [height, shift_zero]

private theorem dot_vertex (a : Fin 3 → ℝ) (t : unitInterval) (v : Labels) :
    dot a (vertex t v) = a 0 * baseX v.1 + a 1 * baseY v.1 +
      (a 0 * shift t + a 2 * height t) * layer v.2 := by
  simp [dot, vertex, Fin.sum_univ_three]
  ring

private theorem same_faces (t : unitInterval) (A : Set Labels) :
    face (vertex t) A ↔ face (vertex 0) A := by
  constructor
  · rintro ⟨a, c, hUpper, hEq⟩
    let b : Fin 3 → ℝ := ![a 0, a 1, a 0 * shift t + a 2 * height t]
    have hb (v : Labels) : dot b (vertex 0 v) = dot a (vertex t v) := by
      simp [dot_vertex, b, vec3_two, shift_zero, height_zero]
    exact ⟨b, c, fun v => hb v ▸ hUpper v,
      fun v => (hEq v).trans (by rw [hb])⟩
  · rintro ⟨a, c, hUpper, hEq⟩
    let b : Fin 3 → ℝ := ![a 0, a 1, (a 2 - a 0 * shift t) / height t]
    have hb (v : Labels) : dot b (vertex t v) = dot a (vertex 0 v) := by
      simp only [dot_vertex, b, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two,
        div_mul_cancel₀ _ (height_pos t).ne', shift_zero, height_zero, mul_zero, zero_add, mul_one]
      ring
    exact ⟨b, c, fun v => hb v ▸ hUpper v,
      fun v => (hEq v).trans (by rw [hb])⟩

private def singletonNormal (v : Labels) : Fin 3 → ℝ :=
  ![(![-1, 1, 0] : Fin 3 → ℝ) v.1, (![-1, 0, 1] : Fin 3 → ℝ) v.1,
    (![-1, 1] : Fin 2 → ℝ) v.2]

private theorem singleton_face (v : Labels) : face (vertex 0) {v} := by
  refine ⟨singletonNormal v, dot (singletonNormal v) (vertex 0 v), ?_, ?_⟩
  · rintro ⟨i, j⟩
    rcases v with ⟨i', j'⟩
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
      norm_num [dot_vertex, singletonNormal, baseX, baseY, layer, vec3_two, shift_zero, height_zero]
  · rintro ⟨i, j⟩
    rcases v with ⟨i', j'⟩
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
      norm_num [dot_vertex, singletonNormal, baseX, baseY, layer, vec3_two, shift_zero, height_zero, Prod.mk.injEq]

private theorem vertices_distinct (t : unitInterval) :
    Function.Injective (vertex t) ∧ ∀ v, face (vertex t) {v} := by
  have hs (v : Labels) := (same_faces t {v}).2 (singleton_face v)
  refine ⟨?_, hs⟩
  intro v w he
  obtain ⟨a, c, _, h⟩ := hs w
  exact (h v).2 (he.symm ▸ (h w).1 (mem_singleton w))

private theorem edge_same_coordinate (v w : Labels) (h : face (vertex 0) {v, w}) :
    v.1 = w.1 ∨ v.2 = w.2 := by
  by_contra! hne
  obtain ⟨a, c, hUpper, hEq⟩ := h
  have hv := (hEq v).1 (by simp)
  have hw := (hEq w).1 (by simp)
  let r : Labels := (v.1, w.2)
  let s : Labels := (w.1, v.2)
  have hAdd : dot a (vertex 0 r) + dot a (vertex 0 s) =
      dot a (vertex 0 v) + dot a (vertex 0 w) := by
    simp only [dot_vertex, r, s]
    ring
  have hr : r ∈ ({v, w} : Set Labels) :=
    (hEq r).2 (by linarith [hUpper r, hUpper s])
  rcases hr with hrv | hrw
  · exact hne.2 (congrArg Prod.snd hrv).symm
  · have hrw' : r = w := mem_singleton_iff.mp hrw
    have hCoord : r.1 = w.1 := congrArg Prod.fst hrw'
    exact hne.1 hCoord

private theorem square_distance (t : unitInterval) (v w : Labels) :
    dist (vertex t v) (vertex t w) ^ 2 =
      (baseX v.1 - baseX w.1 + (layer v.2 - layer w.2) * shift t) ^ 2 +
      (baseY v.1 - baseY w.1) ^ 2 + ((layer v.2 - layer w.2) * height t) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs, vertex, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, vec3_two]
  ring

private theorem edge_length (t : unitInterval) (v w : Labels)
    (h : face (vertex 0) {v, w}) :
    dist (vertex t v) (vertex t w) = dist (vertex 0 v) (vertex 0 w) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).1
  rw [square_distance, square_distance, shift_zero, height_zero]
  rcases edge_same_coordinate v w h with hBase | hLayer
  · simp only [hBase, sub_self, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, mul_pow, height_sq, mul_zero, mul_one]
    ring
  · simp [hLayer]

private theorem origin_is_vertex : vertex 0 (0, 0) = (0 : P3) := by
  ext i
  fin_cases i <;> norm_num [vertex, baseX, baseY, layer, vec3_two, shift_zero, height_zero]

private def basisLabel : Fin 3 → Labels := ![(1, 0), (2, 0), (0, 1)]

private theorem basis_is_vertex (i : Fin 3) :
    vertex 0 (basisLabel i) = PiLp.basisFun 2 ℝ (Fin 3) i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [vertex, basisLabel, baseX, baseY, layer, vec3_two, shift_zero, height_zero,
      PiLp.single_apply]

private theorem full_dimension : affineSpan ℝ (range (vertex 0)) = ⊤ := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
    ℝ P3 P3 (range_nonempty _)]
  have hZero : (0 : P3) ∈ range (vertex 0) := ⟨(0, 0), origin_is_vertex⟩
  have hDir (i : Fin 3) : PiLp.basisFun 2 ℝ (Fin 3) i ∈
      vectorSpan ℝ (range (vertex 0)) := by
    simpa using vsub_mem_vectorSpan ℝ (show PiLp.basisFun 2 ℝ (Fin 3) i ∈
      range (vertex 0) from ⟨basisLabel i, basis_is_vertex i⟩) hZero
  exact top_unique ((PiLp.basisFun 2 ℝ (Fin 3)).span_eq ▸
    Submodule.span_le.2 (Set.range_subset_iff.2 hDir))

private theorem prism_xy_bounds (x : P3) (hx : x ∈ polytope (vertex 0)) :
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  let K : Set P3 := {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1}
  have hConvex : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 at hx
    change 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1 at hy
    change 0 ≤ a * x 0 + b * y 0 ∧ 0 ≤ a * x 1 + b * y 1 ∧
      (a * x 0 + b * y 0) + (a * x 1 + b * y 1) ≤ 1
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
    have hx' := mul_le_mul_of_nonneg_left hx.2.2 ha
    have hy' := mul_le_mul_of_nonneg_left hy.2.2 hb
    nlinarith only [hx', hy', hab]
  have hSubset : range (vertex 0) ⊆ K := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change 0 ≤ baseX i + layer j * shift 0 ∧ 0 ≤ baseY i ∧
      (baseX i + layer j * shift 0) + baseY i ≤ 1
    fin_cases i <;> norm_num [baseX, baseY, vec3_two, shift_zero]
  exact convexHull_min hSubset hConvex hx

private theorem zonotope_reflection {d : ℕ} {P : Set (Point d)} (h : zonotope P) :
    ∃ c : Point d, ∀ x ∈ P, c - x ∈ P := by
  obtain ⟨m, c, direction, rfl⟩ := h
  refine ⟨c + c, ?_⟩
  rintro x ⟨a, ha, rfl⟩
  refine ⟨fun i => -a i, fun i => by simpa only [abs_neg] using ha i, ?_⟩
  simp only [neg_smul, Finset.sum_neg_distrib]
  abel

private theorem prism_nonZonotope : ¬ zonotope (polytope (vertex 0)) := by
  intro h
  obtain ⟨c, hc⟩ := zonotope_reflection h
  have hVert (v : Labels) : vertex 0 v ∈ polytope (vertex 0) :=
    subset_convexHull ℝ _ (Set.mem_range_self v)
  have h0 := prism_xy_bounds _ (hc _ (hVert (0, 0)))
  have h1 := prism_xy_bounds _ (hc _ (hVert (1, 0)))
  have h2 := prism_xy_bounds _ (hc _ (hVert (2, 0)))
  change 0 ≤ c 0 - (baseX 0 + layer 0 * shift 0) ∧ 0 ≤ c 1 - baseY 0 ∧
    (c 0 - (baseX 0 + layer 0 * shift 0)) + (c 1 - baseY 0) ≤ 1 at h0
  change 0 ≤ c 0 - (baseX 1 + layer 0 * shift 0) ∧ 0 ≤ c 1 - baseY 1 ∧
    (c 0 - (baseX 1 + layer 0 * shift 0)) + (c 1 - baseY 1) ≤ 1 at h1
  change 0 ≤ c 0 - (baseX 2 + layer 0 * shift 0) ∧ 0 ≤ c 1 - baseY 2 ∧
    (c 0 - (baseX 2 + layer 0 * shift 0)) + (c 1 - baseY 2) ≤ 1 at h2
  norm_num [baseX, baseY, layer, vec3_two, shift_zero] at h0 h1 h2
  linarith [h0.2.2, h1.1, h2.2.1]

private theorem initial_diameter_le : diam (polytope (vertex 0)) ≤ Real.sqrt 3 := by
  rw [polytope, convexHull_diam]
  refine diam_le_of_forall_dist_le (Real.sqrt_nonneg _) ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨i', j'⟩, rfl⟩
  apply (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1
  rw [square_distance, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), shift_zero, height_zero]
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
    norm_num [baseX, baseY, layer, vec3_two]

private theorem final_diameter_gt : Real.sqrt 3 < diam (polytope (vertex 1)) := by
  rw [polytope, convexHull_diam]
  have hSq : dist (vertex 1 (1, 1)) (vertex 1 (2, 0)) ^ 2 = 4 := by
    rw [square_distance]
    norm_num [baseX, baseY, layer, vec3_two, shift_one]
    have hh := height_sq (1 : unitInterval)
    rw [shift_one] at hh
    linarith
  have hd : Real.sqrt 3 < dist (vertex 1 (1, 1)) (vertex 1 (2, 0)) := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) dist_nonneg).1
    rw [hSq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  exact hd.trans_le (dist_le_diam_of_mem (Set.finite_range _).isBounded
    (Set.mem_range_self _) (Set.mem_range_self _))

end OMA.Prism373754

open OMA.S_mo_373754 OMA.Prism373754

theorem OMA.solution : type_of% @OMA.S_mo_373754.main := by
  refine ⟨3, Labels, vertex, le_rfl, inferInstance, full_dimension, vertex_continuous,
    vertices_distinct, same_faces, fun t v w _ h => edge_length t v w h, prism_nonZonotope, ?_⟩
  intro e he
  have hD := e.diam_image (polytope (vertex 0))
  rw [he] at hD
  exact (not_lt_of_ge (hD ▸ initial_diameter_le)) final_diameter_gt

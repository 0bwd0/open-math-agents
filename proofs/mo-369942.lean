import OMAStatements.S_mo_369942
import Mathlib
open MeasureTheory Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_369942.main := by
  classical
  intro n hn U ho hne a ha ha' u B K hK hb hk
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume.restrict U
  have cl {s : Set E} (hs : ∀ᵐ z ∂μ, z ∈ s) : U ⊆ closure s := by
    intro x hx
    apply Metric.mem_closure_iff.mpr
    intro r hr
    have hp : 0 < μ (Metric.ball x r) := by
      dsimp [μ]; rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
      exact (Metric.isOpen_ball.inter ho).measure_pos volume ⟨x, Metric.mem_ball_self hr, hx⟩
    have hi := measure_inter_conull (s := Metric.ball x r) (ae_iff.mp hs)
    obtain ⟨z, hz, hz'⟩ := nonempty_of_measure_ne_zero (hi.trans_ne hp.ne')
    exact ⟨z, hz', Metric.mem_ball'.mp hz⟩
  let R := fun x y : E => |u x - u y| ≤ K * dist x y ^ a
  let G : Set E := {x | x ∈ U ∧ |u x| ≤ B ∧ ∀ᵐ z ∂μ, R x z}
  have hg : ∀ᵐ x ∂μ, x ∈ G := (ae_restrict_mem ho.measurableSet).and (hb.and (Measure.ae_ae_of_ae_prod hk))
  have hh {x y : E} (hx : x ∈ G) (hy : y ∈ G) : R x y := by
    let s : Set E := {z | |u x - u y| ≤ K * dist x z ^ a + K * dist y z ^ a}
    have hc : IsClosed s := by
      apply isClosed_le continuous_const
      exact (continuous_const.mul ((Real.continuous_rpow_const ha.le).comp (continuous_const.dist continuous_id))).add (continuous_const.mul ((Real.continuous_rpow_const ha.le).comp (continuous_const.dist continuous_id)))
    have hs : ∀ᵐ z ∂μ, z ∈ s := by
      filter_upwards [hx.2.2, hy.2.2] with z h1 h2
      exact (abs_sub_le (u x) (u z) (u y)).trans (add_le_add h1 (by simpa only [abs_sub_comm (u z) (u y)] using h2))
    have h := hc.closure_eq ▸ cl hs hy.1
    change |u x - u y| ≤ K * dist x y ^ a + K * dist y y ^ a at h
    rw [dist_self y, Real.zero_rpow ha.ne', mul_zero, add_zero] at h
    exact h
  let D : Set U := Subtype.val ⁻¹' G
  have hd : Dense D := by
    intro x
    apply closure_subtype.mpr
    have he : Subtype.val '' D = G := by
      ext z
      exact ⟨fun ⟨w, hw, he⟩ => he ▸ hw, fun hz => ⟨⟨z, hz.1⟩, hz, rfl⟩⟩
    rw [he]; exact cl hg x.property
  let f : D → ℝ := fun x => u x.val.val
  have huc : UniformContinuous f := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    have hc : Continuous (fun t : ℝ => K * t ^ a) := continuous_const.mul (Real.continuous_rpow_const ha.le)
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, fun {x y} hxy => ?_⟩
    have ht := @h (dist x y) (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hxy)
    simp only [Real.zero_rpow ha.ne', mul_zero, Real.dist_eq, sub_zero] at ht
    exact (hh x.property y.property).trans_lt ((le_abs_self _).trans_lt ht)
  let g := hd.extend f
  have cg : Continuous g := (hd.uniformContinuous_extend huc).continuous
  have eg (x : D) : g x.val = f x := hd.extend_eq huc.continuous x
  have bnd (x : U) : |g x| ≤ B := hd.denseRange_val.induction_on x (isClosed_le cg.abs continuous_const) (fun w => by rw [eg]; exact w.property.2.1)
  have pair (x y : U) : |g x - g y| ≤ K * dist x y ^ a := by
    apply hd.denseRange_val.induction_on₂ (p := fun x y => |g x - g y| ≤ K * dist x y ^ a) _ _ x y
    · exact isClosed_le ((cg.comp continuous_fst).sub (cg.comp continuous_snd)).abs (continuous_const.mul ((Real.continuous_rpow_const ha.le).comp (continuous_fst.dist continuous_snd)))
    · intro w z; rw [eg, eg]; exact hh w.property z.property
  let v := fun x : E => if h : x ∈ U then g ⟨x,h⟩ else 0
  refine ⟨v, ?_, fun x hx => by simpa [v,hx] using bnd ⟨x,hx⟩, ?_⟩
  · filter_upwards [hg] with x hx
    simpa [v,hx.1,f] using (eg ⟨⟨x,hx.1⟩,hx⟩).symm
  · intro x hx y hy
    simp only [v, dif_pos hx, dif_pos hy]
    exact pair ⟨x,hx⟩ ⟨y,hy⟩

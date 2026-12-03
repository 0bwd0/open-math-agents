import OMAStatements.S_mo_390972

open Filter TopologicalSpace Topology OMA.S_mo_390972

theorem OMA.solution : type_of% @OMA.S_mo_390972.main := by
  intro X _
  let m : EMetricSpace C(X, Prop) :=
    { edist := fun f g => Metric.hausdorffEDist {x : X | ¬ f x} {x : X | ¬ g x}
      edist_self := fun _ => Metric.hausdorffEDist_self
      edist_comm := fun _ _ => Metric.hausdorffEDist_comm
      edist_triangle := fun _ _ _ => Metric.hausdorffEDist_triangle
      eq_of_edist_eq_zero := fun {f g} h => by
        have hf : IsClosed {x : X | ¬ f x} :=
          (isOpen_iff_continuous_mem.mpr f.continuous).isClosed_compl
        have hg : IsClosed {x : X | ¬ g x} :=
          (isOpen_iff_continuous_mem.mpr g.continuous).isClosed_compl
        rw [Metric.hausdorffEDist_zero_iff_closure_eq_closure, hf.closure_eq, hg.closure_eq] at h
        ext x
        exact not_iff_not.mp (Set.ext_iff.mp h x) }
  refine ⟨m.toUniformSpace.toTopologicalSpace, fun K L => ?_⟩
  rw [@EMetric.tendsto_nhds _ _ m.toPseudoEMetricSpace, ENNReal.tendsto_nhds_zero]
  have heq : ∀ n, @edist _ m.toEDist (complementIndicator (K n)) (complementIndicator L) =
      Metric.hausdorffEDist (K n : Set X) (L : Set X) := fun n => by
    change Metric.hausdorffEDist {x : X | ¬ (x ∉ (K n : Set X))} {x : X | ¬ (x ∉ (L : Set X))} = _
    simp only [not_not, Set.ofPred_mem_eq]
  simp_rw [heq]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ hn => hn.le, fun h ε hε => ?_⟩
  obtain ⟨δ, hδ0, hδε⟩ := exists_between hε
  exact (h δ hδ0).mono fun _ hn => hn.trans_lt hδε

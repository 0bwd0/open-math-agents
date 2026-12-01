import OMAStatements.S_mo_230854
import Mathlib
open Set Topology
open scoped Pointwise BoundedContinuousFunction

theorem OMA.solution : type_of% @OMA.S_mo_230854.main := by
  classical
  intro G A _ _ _ _ _ _ _ H hH _ ε hε K hK
  refine ⟨ε / 2, by positivity, K, hK, Subtype.val ⁻¹' (K⁻¹ * K), ?_, ?_⟩
  · exact hH.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.inv.mul hK)
  intro f hf happrox
  let p : G → G ⧸ H := QuotientGroup.mk
  have hp : Continuous p := continuous_quot_mk
  let C (q : G ⧸ H) : Set A := {v | ∀ x ∈ K, p x = q → ‖v - f x‖ ≤ ε}
  have hc (q) : Convex ℝ (C q) := by
    have he : C q = ⋂ x ∈ K, ⋂ (_ : p x = q), Metric.closedBall (f x) ε := by
      ext v
      simp [C, dist_eq_norm, Metric.mem_closedBall]
    rw [he]
    apply convex_iInter
    intro x
    apply convex_iInter
    intro hx
    apply convex_iInter
    intro hpq
    exact convex_closedBall (f x) ε
  have hl (q : G ⧸ H) : ∃ v, ∀ᶠ r in 𝓝 q, v ∈ C r := by
    obtain ⟨v,hv⟩ : ∃ v : A, ∀ x ∈ K, p x = q → ‖v - f x‖ < ε := by
      by_cases h : ∃ y ∈ K, p y = q
      · obtain ⟨y, hy, hyq⟩ := h
        refine ⟨f y, fun x hx hxq => ?_⟩
        have hm : x⁻¹ * y ∈ H := QuotientGroup.eq.mp (hxq.trans hyq.symm)
        have he := happrox x hx ⟨_, hm⟩ (Set.mul_mem_mul (Set.inv_mem_inv.mpr hx) hy)
        simp at he
        linarith
      · exact ⟨0, fun x hx hxq => (h ⟨x,hx,hxq⟩).elim⟩
    let B := K ∩ {x | ε ≤ ‖v - f x‖}
    have hB : IsCompact B := hK.inter_right (isClosed_le continuous_const (continuous_const.sub f.continuous).norm)
    have hn : q ∉ p '' B := by
      rintro ⟨x, ⟨hx,hbad⟩,hxq⟩
      exact (not_le_of_gt (hv x hx hxq)) hbad
    refine ⟨v, Filter.eventually_of_mem ((hB.image hp).isClosed.isOpen_compl.mem_nhds hn) ?_⟩
    intro r hr x hx hxr
    by_contra! h
    exact hr ⟨x, ⟨hx,h.le⟩,hxr⟩
  obtain ⟨F,hmem⟩ := exists_continuous_forall_mem_convex_of_local_const hc hl
  let b := BoundedContinuousFunction.mkOfCompact F
  refine ⟨b.compContinuous ⟨p,hp⟩, ?_, ?_⟩
  · intro g h
    change F (p (g * h)) = F (p g)
    congr 1
    exact QuotientGroup.eq.mpr (by simp)
  · intro g hg
    exact hmem (p g) g hg rfl

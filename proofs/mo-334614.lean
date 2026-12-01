import OMAStatements.S_mo_334614
import Mathlib

open Set Topology Metric

namespace OMA.P_mo_334614

variable {X : Type*} [TopologicalSpace X]

/-- Each nearby interior point can be linked to each nearby boundary point by a
preconnected set away from the boundary whose closure contains both points. -/
def LocalAccess (K : Set X) : Prop :=
  ∀ x ∈ frontier K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U ∩ interior K, ∀ z ∈ U ∩ frontier K, ∃ C : Set X,
      IsPreconnected C ∧ Disjoint C (frontier K) ∧ y ∈ closure C ∧ z ∈ closure C

theorem regular_of_localAccess {K : Set X} (hK : IsClosed K) (hc : IsPreconnected K)
    (hne : (interior K).Nonempty) (access : LocalAccess K) :
    K = closure (interior K) := by
  apply Subset.antisymm _ (closure_minimal interior_subset hK)
  intro w hw
  by_contra hw'
  let A := closure (interior K)
  let B := K \ A
  have hBF : B ⊆ frontier K := fun _ hb => ⟨subset_closure hb.1,
    fun hi => hb.2 (subset_closure hi)⟩
  obtain ⟨v, hv⟩ := hne
  obtain ⟨x, _, hxA, hxB⟩ := isPreconnected_closed_iff.1 hc A (closure B)
    isClosed_closure isClosed_closure (fun p hp => by
      by_cases ha : p ∈ A
      · exact Or.inl ha
      · exact Or.inr (subset_closure (show p ∈ B from ⟨hp, ha⟩)))
    ⟨v, interior_subset hv, subset_closure hv⟩ ⟨w, hw, subset_closure ⟨hw, hw'⟩⟩
  obtain ⟨U, hU, hxU, link⟩ := access x (closure_minimal hBF isClosed_frontier hxB)
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hxA U hU hxU
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1 hxB U hU hxU
  obtain ⟨C, hC, hCF, hyC, hzC⟩ := link y ⟨hyU,hy⟩ z ⟨hzU,hBF hz⟩
  have hcover : C ⊆ interior K ∪ Kᶜ := by
    intro p hp
    by_cases hk : p ∈ K
    · exact Or.inl (by
        by_contra hi
        exact Set.disjoint_left.1 hCF hp ⟨subset_closure hk,hi⟩)
    · exact Or.inr hk
  rcases hC.subset_or_subset isOpen_interior hK.isOpen_compl
      (Set.disjoint_left.2 fun _ hi hn => hn (interior_subset hi)) hcover with h | h
  · exact hz.2 (closure_mono h hzC)
  · exact (show y ∈ (interior K)ᶜ by simpa only [closure_compl] using closure_mono h hyC) hy

set_option maxHeartbeats 350000 in
/-- In a flat chart a straight open segment runs from an interior point toward any
point on the slice, meeting the slice only at the latter endpoint. -/
theorem access_of_slice_charts {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (charts : ∀ x ∈ frontier K,
      ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (k : ℕ), x ∈ e.source ∧ e '' (e.source ∩ frontier K) =
          e.target ∩ {v : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, k ≤ (i : ℕ) → v i = 0}) :
    LocalAccess K := by
  intro x hx
  obtain ⟨e, k, hxs, himg⟩ := charts x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hxs)
  let V : Set (EuclideanSpace ℝ (Fin n)) := ball (e x) r
  let U : Set (EuclideanSpace ℝ (Fin n)) := e.source ∩ (e ⁻¹' V)
  have hVo : IsOpen V := isOpen_ball
  have hUo : IsOpen U := e.isOpen_inter_preimage (s := V) hVo
  have hVx : e x ∈ V := Metric.mem_ball_self hr
  have hUx : x ∈ U := ⟨hxs, hVx⟩
  refine ⟨U, hUo, hUx, ?_⟩
  rintro y ⟨⟨hys, hyb⟩, hy⟩ z ⟨⟨hzs, hzb⟩, hz⟩
  have slice {v} (hv : v ∈ e.source) :
      v ∈ frontier K ↔ ∀ i : Fin n, k ≤ (i : ℕ) → e v i = 0 := by
    constructor
    · intro h
      have hm : e v ∈ e '' (e.source ∩ frontier K) := ⟨v, ⟨hv, h⟩, rfl⟩
      rw [himg] at hm
      exact hm.2
    · intro h
      have hm : e v ∈ e '' (e.source ∩ frontier K) := by
        rw [himg]
        exact ⟨e.map_source hv,h⟩
      obtain ⟨u, hu, he⟩ := hm
      have huv : u = v := e.injOn hu.1 hv he
      simpa only [← huv] using hu.2
  have hny : ¬ ∀ i : Fin n, k ≤ (i : ℕ) → e y i = 0 :=
    fun hyp => ((slice hys).2 hyp).2 hy
  push Not at hny
  obtain ⟨i, hi, hyi⟩ := hny
  let S := openSegment ℝ (e y) (e z)
  have hballS : S ⊆ ball (e x) r := (convex_ball (e x) r).openSegment_subset hyb hzb
  have ht : S ⊆ e.target := hballS.trans hball
  have endpoint {v} (hvs : v ∈ e.source) (hv : e v ∈ closure S) :
      v ∈ closure (e.symm '' S) := by
    have hpoint := ((e.continuousOn_symm (e v) (e.map_source hvs)).mono ht).mem_closure_image hv
    simpa only [e.left_inv hvs] using hpoint
  have hConn : IsPreconnected S := (convex_openSegment (𝕜 := ℝ) (e y) (e z)).isPreconnected
  have hseg : segment ℝ (e y) (e z) ⊆ closure S := segment_subset_closure_openSegment
  refine ⟨e.symm '' S, hConn.image e.symm (e.continuousOn_symm.mono ht),
    Set.disjoint_left.2 ?_, endpoint hys (hseg (left_mem_segment ℝ _ _)),
    endpoint hzs (hseg (right_mem_segment ℝ _ _))⟩
  rintro _ ⟨u, hu, rfl⟩ hfront
  have hui := (slice (e.map_target (ht hu))).1 hfront i hi
  rw [e.right_inv (ht hu)] at hui
  rcases hu with ⟨a,b,ha,_,_,rfl⟩
  have hzi := (slice hzs).1 hz i hi
  simp [PiLp.add_apply, PiLp.smul_apply, hzi, ha.ne', hyi] at hui

end OMA.P_mo_334614

theorem OMA.solution : type_of% @OMA.S_mo_334614.main := by
  intro n K _ hK hc hne charts
  exact OMA.P_mo_334614.regular_of_localAccess hK hc.isPreconnected hne
    (OMA.P_mo_334614.access_of_slice_charts charts)

import OMAStatements.S_mo_177853
import Mathlib

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_177853.main := by
  classical
  intro E _ _ _ C hanti hne hclosed _ hcover
  choose x hx using hne
  let U := (Ultrafilter.of (atTop : Filter ℕ)).map x
  have hmem (n : ℕ) : C n ∈ U := by
    change x ⁻¹' C n ∈ Ultrafilter.of (atTop : Filter ℕ)
    apply Ultrafilter.of_le
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hanti hm (hx m)
  have hc : Cauchy (U : Filter E) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨n, s, hs⟩ := hcover (ε / 2) (by linarith)
    have hu : (⋃ a ∈ (↑s : Set E), Metric.ball a (ε / 2)) ∈ U := mem_of_superset (hmem n) hs
    obtain ⟨a, _, ha⟩ := Ultrafilter.finite_biUnion_mem_iff s.finite_toSet |>.mp hu
    refine ⟨Metric.ball a (ε / 2), ha, ?_⟩
    intro b hb c hc'
    have h1 := Metric.mem_ball.mp hb
    have h2 := Metric.mem_ball.mp hc'
    calc
      dist b c ≤ dist b a + dist c a := dist_triangle_right _ _ _
      _ < ε := by linarith
  obtain ⟨p, hp⟩ := CompleteSpace.complete hc
  refine ⟨p, mem_iInter.mpr fun n => ?_⟩
  exact (hclosed n).mem_of_tendsto (show Tendsto id (U : Filter E) (𝓝 p) from hp) (hmem n)

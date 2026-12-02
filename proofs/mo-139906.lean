import OMAStatements.S_mo_139906
import Mathlib

def OMA.P3G : SimpleGraph (Fin 3) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => by omega⟩

theorem OMA.p3_aux (u v : ℂ) (c : ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : u + v = (c : ℂ) * u) :
    v = u ∨ v = -u := by
  have hv' : v = ((c - 1 : ℝ) : ℂ) * u := by push_cast; linear_combination h
  have hn : |c - 1| = 1 := by
    have := congrArg norm hv'
    rw [norm_mul, hu, hv, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  rcases abs_eq (zero_le_one) |>.mp hn with h1 | h1
  · left; rw [hv', h1]; simp
  · right; rw [hv', h1]; simp

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_139906.main := by
  refine ⟨3, OMA.P3G, ?_, ?_, ?_⟩
  · have r01 : OMA.P3G.Reachable 0 1 := SimpleGraph.Adj.reachable (by simp [OMA.P3G])
    have r12 : OMA.P3G.Reachable 1 2 := SimpleGraph.Adj.reachable (by simp [OMA.P3G])
    have key : ∀ i : Fin 3, OMA.P3G.Reachable 1 i := by
      intro i; fin_cases i
      · exact r01.symm
      · exact SimpleGraph.Reachable.refl _
      · exact r12
    exact SimpleGraph.Connected.mk (fun i j => (key i).symm.trans (key j))
  · intro h
    have : OMA.P3G.Adj 0 2 := by rw [h]; simp
    simp [OMA.P3G] at this
  · intro z a hz _ heq
    have n0 : OMA.P3G.neighborFinset 0 = {1} := by
      ext j; rw [SimpleGraph.mem_neighborFinset]; fin_cases j <;> simp [OMA.P3G]
    have n2 : OMA.P3G.neighborFinset 2 = {1} := by
      ext j; rw [SimpleGraph.mem_neighborFinset]; fin_cases j <;> simp [OMA.P3G]
    have e0 := heq 0
    have e2 := heq 2
    rw [n0, Finset.sum_singleton] at e0
    rw [n2, Finset.sum_singleton] at e2
    have h0 := OMA.p3_aux _ _ _ (hz 0) (hz 1) e0
    have h2 := OMA.p3_aux _ _ _ (hz 2) (hz 1) e2
    refine ⟨z 1, ?_⟩
    intro i; fin_cases i
    · rcases h0 with h | h
      · left; simp [h]
      · right; simp [h]
    · left; rfl
    · rcases h2 with h | h
      · left; simp [h]
      · right; simp [h]

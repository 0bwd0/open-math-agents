import OMAStatements.S_mo_347176
import Mathlib

open OMA.S_mo_347176 in
lemma OMA.S347176_top (S : Submodule ℝ (EuclideanSpace ℝ (Fin 6)))
    (h : ∀ w : EuclideanSpace ℝ (Fin 6), (∀ g ∈ S, inner ℝ g w = (0:ℝ)) → w = 0) : S = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro w hw
  exact h w (fun g hg => Submodule.inner_right_of_mem_orthogonal hg hw)

lemma OMA.S347176_inner (a0 a1 a2 a3 a4 a5 : ℝ) (w : EuclideanSpace ℝ (Fin 6)) :
    inner ℝ (!₂[a0,a1,a2,a3,a4,a5] : EuclideanSpace ℝ (Fin 6)) w =
      a0 * w 0 + a1 * w 1 + a2 * w 2 + a3 * w 3 + a4 * w 4 + a5 * w 5 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_347176.main := by
  let u1 : EuclideanSpace ℝ (Fin 6) := !₂[1,0,2,0,3,0]
  let u2 : EuclideanSpace ℝ (Fin 6) := !₂[0,1,0,2,0,3]
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 6)) := Submodule.span ℝ (Set.range ![u1, u2])
  have hu1 : u1 ∈ K := Submodule.subset_span ⟨0, rfl⟩
  have hu2 : u2 ∈ K := Submodule.subset_span ⟨1, rfl⟩
  have hli : LinearIndependent ℝ ![u1, u2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 0) hst
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 1) hst
    simp [u1, u2] at h0 h1
    exact ⟨h0, h1⟩
  have hK : Module.finrank ℝ K = 2 := by
    rw [finrank_span_eq_card hli]; simp
  refine ⟨fun _ => 0, fun _ => 0, Kᗮ, differentiable_const _, differentiable_const _, ?_, ?_, ?_⟩
  · have := Submodule.finrank_add_finrank_orthogonal K
    rw [hK, finrank_euclideanSpace_fin] at this
    omega
  · intro i j hij
    rw [Submodule.orthogonal_orthogonal]
    apply OMA.S347176_top
    intro w hw
    have g1 : inner ℝ u1 w = (0:ℝ) := hw _ (Submodule.mem_sup_right hu1)
    have g2 : inner ℝ u2 w = (0:ℝ) := hw _ (Submodule.mem_sup_right hu2)
    have hi : ∀ g ∈ OMA.S_mo_347176.planes i, inner ℝ g w = (0:ℝ) := fun g hg =>
      hw _ (Submodule.mem_sup_left (Submodule.mem_sup_left hg))
    have hj : ∀ g ∈ OMA.S_mo_347176.planes j, inner ℝ g w = (0:ℝ) := fun g hg =>
      hw _ (Submodule.mem_sup_left (Submodule.mem_sup_right hg))
    simp only [u1, u2, OMA.S347176_inner] at g1 g2
    fin_cases i <;> fin_cases j <;> simp at hij <;>
    · have a := hi _ (Submodule.subset_span (Set.mem_insert _ _))
      have b := hi _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      have c := hj _ (Submodule.subset_span (Set.mem_insert _ _))
      have d := hj _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      simp only [OMA.S347176_inner] at a b c d
      ext k
      fin_cases k <;> simp <;> linarith
  · intro z; dsimp only; intro hz
    have := Submodule.inner_right_of_mem_orthogonal hu1 hz
    simp only [u1, OMA.S347176_inner] at this
    simp at this
    norm_num at this

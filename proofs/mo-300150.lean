import OMAStatements.S_mo_300150
import Mathlib
open scoped BigOperators
open OMA.S_mo_300150

theorem OMA.solution : type_of% @OMA.S_mo_300150.main := by
  classical
  intro E _ _ n p hp x i ties
  let v := fun k => p k - x
  let G := fun k l => inner ℝ (v k) (v l)
  let S := fun (c : Fin n → ℝ) => ∑ k, c k • v k
  let K := Submodule.span ℝ (Set.range v)
  letI : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hv (k) : v k ∈ K := Submodule.subset_span ⟨k, rfl⟩
  have repr {z : E} (hz : z ∈ K) : ∃ c, z = S c := by
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    exact ⟨c,hc.symm⟩
  have dot (c) (j) : inner ℝ (S c) (v j) = ∑ k, c k * G k j := by simp [S,G,sum_inner,inner_smul_left]
  have quad (c) : ‖S c‖^2 = ∑ k, ∑ l, c k * c l * G k l := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [S,G,sum_inner,real_inner_smul_left,inner_sum,real_inner_smul_right,mul_assoc]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    rw [real_inner_comm (v l) (v k)]
  have faceTest (z : E) : x + z ∈ face p i ties ↔
      (∀ j, G i i - 2 * inner ℝ z (v i) ≤ G j j - 2 * inner ℝ z (v j)) ∧
      ∀ j ∈ ties, G i i - 2 * inner ℝ z (v i) = G j j - 2 * inner ℝ z (v j) := by
    have eqn (j) : dist (x+z) (p j)^2 = ‖z‖^2 + (G j j - 2 * inner ℝ z (v j)) := by
      rw [dist_eq_norm, show x+z-p j = z-v j by dsimp [v]; abel, norm_sub_sq_real]
      simp only [G, real_inner_self_eq_norm_sq]; ring
    have cmp (a b : Fin n) : dist (x+z) (p a) ≤ dist (x+z) (p b) ↔ G a a - 2 * inner ℝ z (v a) ≤ G b b - 2 * inner ℝ z (v b) := by
      rw [← sq_le_sq₀ dist_nonneg dist_nonneg,eqn,eqn,add_le_add_iff_left]
    change ((∀ j, _ ≤ _) ∧ ∀ j ∈ ties, _ = _) ↔ _
    simp only [le_antisymm_iff,cmp]
  have test (r) : (∃ y ∈ face p i ties, dist x y ≤ r) ↔ feasible G i ties r := by
    constructor
    · rintro ⟨y,hy,hr⟩
      let z := y-x
      have hxy : x+z=y := by dsimp [z]; abel
      have hf := (faceTest z).mp (hxy.symm ▸ hy)
      let w := K.orthogonalProjectionOnto z
      obtain ⟨c,hc⟩ := repr w.property
      have orth (u : E) (hu : u ∈ K) : inner ℝ u z = inner ℝ u (w : E) := by
        have hh := K.sub_starProjection_mem_orthogonal z u hu
        rw [inner_sub_right,sub_eq_zero] at hh
        exact hh
      have hd (j) : inner ℝ z (v j) = ∑ k, c k * G k j := by
        rw [real_inner_comm (v j) z,orth _ (hv j),real_inner_comm (w : E) (v j),hc,dot]
      simp only [hd] at hf
      have hn : ‖S c‖ ≤ ‖z‖ := by
        rw [← hc, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
        have ht := norm_sub_sq_real (w : E) z
        rw [orth _ w.property,real_inner_self_eq_norm_sq] at ht
        nlinarith [sq_nonneg ‖(w : E)-z‖]
      have hzr : ‖z‖ ≤ r := by simpa only [z,← dist_eq_norm,dist_comm y x] using hr
      have hr0 : 0 ≤ r := dist_nonneg.trans hr
      exact ⟨hr0,c,by rw [← quad]; exact (sq_le_sq₀ (norm_nonneg _) hr0).mpr (hn.trans hzr),hf⟩
    · rintro ⟨hr,c,hq,ha,hb⟩
      refine ⟨x+S c,(faceTest _).mpr ?_,?_⟩
      · simpa only [dot] using And.intro ha hb
      · rw [← quad] at hq
        rw [dist_eq_norm,show x-(x+S c) = -(S c) by abel,norm_neg]
        exact (sq_le_sq₀ (norm_nonneg _) hr).mp hq
  refine ⟨test,?_⟩
  change Metric.infDist x (face p i ties) = sInf {r | feasible G i ties r}
  by_cases h : (face p i ties).Nonempty
  · have hb : BddBelow {r | feasible G i ties r} := ⟨0,fun r hr => hr.1⟩
    apply le_antisymm
    · apply le_csInf
      · obtain ⟨y,hy⟩ := h; exact ⟨_,(test _).mp ⟨y,hy,le_rfl⟩⟩
      · intro r hr; obtain ⟨y,hy,hle⟩ := (test r).mpr hr; exact (Metric.infDist_le_dist_of_mem hy).trans hle
    · rw [Metric.infDist_eq_iInf]; haveI := h.to_subtype
      exact le_ciInf fun y => csInf_le hb ((test _).mp ⟨y,y.property,le_rfl⟩)
  · have hem := Set.not_nonempty_iff_eq_empty.mp h
    have he : {r | feasible G i ties r} = ∅ := by ext r; simp [← test,hem]
    simp [he,hem]

import OMAStatements.S_mo_410198
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410198.main := by
  let f : (ℝ × ℝ × ℝ) → (ℝ × ℝ) := fun ⟨x,y,z⟩ => (x+y,x*y*(1-z))
  refine ⟨f, ?_, ?_, 1, zero_lt_one, ?_⟩
  · intro x y z a b t
    refine ⟨?_, ?_, ?_⟩ <;> apply Prod.ext <;> dsimp [f] <;> ring
  · have hr : Set.range f = Set.univ := by
      rw [Set.range_eq_univ]
      intro ⟨u,v⟩
      obtain ⟨a,ha,hb⟩ : ∃ a : ℝ, a ≠ 0 ∧ u-a ≠ 0 := by
        by_cases h : u = 1
        · exact ⟨2, by norm_num, by norm_num [h]⟩
        · exact ⟨1, one_ne_zero, sub_ne_zero.mpr h⟩
      refine ⟨(a,u-a,1-v/(a*(u-a))), ?_⟩
      apply Prod.ext <;> dsimp [f]
      · ring
      · field_simp [ha,hb] <;> ring
    simp [hr]
  · rintro ⟨ε,hε,hs⟩
    have h0 : f 0 = (0,0) := by norm_num [f]
    have ht : (0,ε/2) ∈ Metric.ball (f 0) ε := by
      rw [h0, Metric.mem_ball, dist_prod_same_left, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε/2)]
      linarith
    obtain ⟨⟨x,y,z⟩,hp,he⟩ := hs ht
    have hx : x+y = 0 := congrArg Prod.fst he
    have hv : x*y*(1-z) = ε/2 := congrArg Prod.snd he
    have hz : |z| < 1 := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq] at hp
      have hle : dist z 0 ≤ max (dist x 0) (max (dist y 0) (dist z 0)) :=
        le_max_of_le_right (le_max_of_le_right le_rfl)
      have hlt : dist z 0 < 1 := lt_of_le_of_lt hle hp
      simpa [Real.dist_eq] using hlt
    have hxy : y = -x := by linarith
    rw [hxy] at hv
    have hz' := abs_lt.mp hz
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-z by linarith [hz'.2])]

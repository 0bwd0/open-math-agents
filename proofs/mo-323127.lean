import OMAStatements.S_mo_323127
import Mathlib

noncomputable def OMA.sp234_law : OMA.S_mo_323127.Parameter → PMF ℝ
  | .coin => PMF.uniformOfFinset ({1, 2} : Finset ℝ) (Finset.insert_nonempty _ _)
  | .add p q => (OMA.sp234_law p).bind (fun x => (OMA.sp234_law q).map (fun y => x + y))
  | .mul p q => (OMA.sp234_law p).bind (fun x => (OMA.sp234_law q).map (fun y => x * y))

theorem OMA.sp234_prop (p : OMA.S_mo_323127.Parameter) :
    (OMA.sp234_law p).support.Finite ∧ (∀ x ∈ (OMA.sp234_law p).support, 0 < x) ∧
      ∃ x y : ℝ, x ∈ (OMA.sp234_law p).support ∧ y ∈ (OMA.sp234_law p).support ∧ x ≠ y := by
  induction p with
  | coin =>
    refine ⟨?_, ?_, 1, 2, ?_, ?_, by norm_num⟩
    · rw [OMA.sp234_law, PMF.support_uniformOfFinset]; exact Finset.finite_toSet _
    · intro x hx
      rw [OMA.sp234_law, PMF.mem_support_uniformOfFinset_iff] at hx
      simp at hx; rcases hx with h | h <;> rw [h] <;> norm_num
    · rw [OMA.sp234_law, PMF.mem_support_uniformOfFinset_iff]; simp
    · rw [OMA.sp234_law, PMF.mem_support_uniformOfFinset_iff]; simp
  | add p q hp hq =>
    obtain ⟨hpf, hpp, x1, x2, hx1, hx2, hne⟩ := hp
    obtain ⟨hqf, hqp, y, -, hy, -, -⟩ := hq
    have hs : (OMA.sp234_law (.add p q)).support =
        ⋃ x ∈ (OMA.sp234_law p).support, (fun y => x + y) '' (OMA.sp234_law q).support := by
      rw [OMA.sp234_law, PMF.support_bind]
      simp only [PMF.support_map]
    rw [hs]
    refine ⟨hpf.biUnion (fun x _ => hqf.image _), ?_, x1 + y, x2 + y, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Set.mem_iUnion, Set.mem_image] at hz
      obtain ⟨x, hx, w, hw, rfl⟩ := hz
      linarith [hpp x hx, hqp w hw]
    · exact Set.mem_biUnion hx1 ⟨y, hy, rfl⟩
    · exact Set.mem_biUnion hx2 ⟨y, hy, rfl⟩
    · intro h; exact hne (by linarith)
  | mul p q hp hq =>
    obtain ⟨hpf, hpp, x1, x2, hx1, hx2, hne⟩ := hp
    obtain ⟨hqf, hqp, y, -, hy, -, -⟩ := hq
    have hs : (OMA.sp234_law (.mul p q)).support =
        ⋃ x ∈ (OMA.sp234_law p).support, (fun y => x * y) '' (OMA.sp234_law q).support := by
      rw [OMA.sp234_law, PMF.support_bind]
      simp only [PMF.support_map]
    rw [hs]
    refine ⟨hpf.biUnion (fun x _ => hqf.image _), ?_, x1 * y, x2 * y, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Set.mem_iUnion, Set.mem_image] at hz
      obtain ⟨x, hx, w, hw, rfl⟩ := hz
      exact mul_pos (hpp x hx) (hqp w hw)
    · exact Set.mem_biUnion hx1 ⟨y, hy, rfl⟩
    · exact Set.mem_biUnion hx2 ⟨y, hy, rfl⟩
    · intro h; exact hne (mul_right_cancel₀ (hqp y hy).ne' h)

theorem OMA.solution : type_of% @OMA.S_mo_323127.main := by
  refine ⟨OMA.sp234_law, fun p => ?_, fun p q => ?_, fun p q => ?_⟩
  · obtain ⟨h1, -, h3⟩ := OMA.sp234_prop p
    exact ⟨h1, h3⟩
  · rw [OMA.sp234_law]
  · rw [OMA.sp234_law]

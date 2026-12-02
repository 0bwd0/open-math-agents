import OMAStatements.S_mo_227865
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227865.main := by
  refine ⟨fun a b h => dense_addSubgroupClosure_pair_iff.mpr h, ?_⟩
  intro n S
  set H := AddSubgroup.closure
    ((fun v : Fin n → ℚ => fun i => (v i : ℝ)) '' (S : Set (Fin n → ℚ))) with hH
  set D : ℕ := ∏ v ∈ S, ∏ i, (v i).den with hD
  have hDpos : 0 < D := Finset.prod_pos (fun v _ => Finset.prod_pos (fun i _ => (v i).den_pos))
  have hdvd : ∀ v ∈ S, ∀ i, (v i).den ∣ D := by
    intro v hv i
    exact (Finset.dvd_prod_of_mem (fun i => (v i).den) (Finset.mem_univ i)).trans
      (Finset.dvd_prod_of_mem (fun v => ∏ i, (v i).den) hv)
  have hint : ∀ w ∈ H, ∀ i, ∃ z : ℤ, (D : ℝ) * w i = z := by
    intro w hw
    induction hw using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      intro i
      obtain ⟨k, hk⟩ := hdvd v hv i
      refine ⟨(k : ℤ) * (v i).num, ?_⟩
      have h1 : ((v i).num : ℚ) = (v i) * (v i).den := by
        rw [Rat.mul_den_eq_num]
      have h2 : ((D : ℚ)) * v i = ((k : ℤ) * (v i).num : ℤ) := by
        push_cast
        rw [h1, hk]; push_cast; ring
      have h3 := congrArg (fun q : ℚ => (q : ℝ)) h2
      push_cast at h3 ⊢
      exact h3
    | zero => intro i; exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro i
      obtain ⟨z1, h1⟩ := hx i
      obtain ⟨z2, h2⟩ := hy i
      exact ⟨z1 + z2, by simp only [Pi.add_apply]; push_cast; rw [mul_add, h1, h2]⟩
    | neg x _ hx =>
      intro i
      obtain ⟨z1, h1⟩ := hx i
      exact ⟨-z1, by simp only [Pi.neg_apply]; push_cast; rw [mul_neg, h1]⟩
  apply discreteTopology_of_isOpen_singleton_zero
  rw [isOpen_induced_iff]
  refine ⟨Metric.ball 0 (1 / D), Metric.isOpen_ball, ?_⟩
  ext ⟨w, hw⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
  constructor
  · intro hlt
    apply Subtype.ext
    funext i
    obtain ⟨z, hz⟩ := hint w hw i
    have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
    have hle : ‖w i‖ ≤ ‖w‖ := norm_le_pi_norm w i
    have habs : |(z : ℝ)| < 1 := by
      rw [← hz, abs_mul, abs_of_pos hDr]
      rw [Real.norm_eq_abs] at hle
      have : |w i| < 1 / D := lt_of_le_of_lt hle hlt
      rw [lt_div_iff₀ hDr] at this
      linarith
    have hz0 : z = 0 := by
      have : |z| < 1 := by exact_mod_cast habs
      exact Int.abs_lt_one_iff.mp this
    subst hz0
    simp only [Int.cast_zero, mul_eq_zero] at hz
    rcases hz with h | h
    · exact absurd h hDr.ne'
    · simpa using h
  · intro h0
    have : w = 0 := congrArg Subtype.val h0
    subst this
    simp only [norm_zero]
    positivity

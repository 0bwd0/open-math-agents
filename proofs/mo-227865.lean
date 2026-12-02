import OMAStatements.S_mo_227865

namespace OMA.X_mo_227865

theorem part2 (n : ℕ) (S : Finset (Fin n → ℚ)) :
    DiscreteTopology (AddSubgroup.closure
      ((fun v : Fin n → ℚ => fun i => (v i : ℝ)) '' (S : Set (Fin n → ℚ)))) := by
  set H := AddSubgroup.closure ((fun v : Fin n → ℚ => fun i => (v i : ℝ)) '' (S : Set (Fin n → ℚ)))
  set D : ℕ := ∏ s ∈ S, ∏ i, (s i).den with hD
  have hDpos : 0 < D := Finset.prod_pos fun s _ => Finset.prod_pos fun i _ => (s i).den_pos
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
  have key : ∀ v ∈ H, ∀ i, ∃ z : ℤ, (D : ℝ) * v i = z := by
    intro v hv
    induction hv using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      intro i
      have hdvd : (s i).den ∣ D := by
        rw [hD]
        exact (Finset.dvd_prod_of_mem (fun i => (s i).den) (Finset.mem_univ i)).trans
          (Finset.dvd_prod_of_mem (fun s => ∏ i, (s i).den) hs)
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c * (s i).num, ?_⟩
      simp only
      rw [hc]
      push_cast
      have hden : ((s i).den : ℝ) ≠ 0 := by exact_mod_cast (s i).den_nz
      have : ((s i : ℚ) : ℝ) = ((s i).num : ℝ) / ((s i).den : ℝ) := by
        rw [← Rat.cast_natCast, ← Rat.cast_intCast, ← Rat.cast_div, Rat.num_div_den]
      rw [this]
      field_simp
    | zero => intro i; exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro i
      obtain ⟨a, ha⟩ := hx i
      obtain ⟨b, hb⟩ := hy i
      exact ⟨a + b, by simp only [Pi.add_apply]; push_cast; rw [← ha, ← hb]; ring⟩
    | neg x _ hx =>
      intro i
      obtain ⟨a, ha⟩ := hx i
      exact ⟨-a, by simp only [Pi.neg_apply]; push_cast; rw [← ha]; ring⟩
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have hset : ({0} : Set H) = Subtype.val ⁻¹' Metric.ball (0 : Fin n → ℝ) (1 / D) := by
    ext ⟨v, hv⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h
      have : v = 0 := congrArg Subtype.val h
      rw [this, norm_zero]; positivity
    · intro h
      apply Subtype.ext
      funext i
      obtain ⟨z, hz⟩ := key v hv i
      have hi : |v i| < 1 / D := by
        have := norm_le_pi_norm v i
        rw [Real.norm_eq_abs] at this
        linarith
      have hz1 : |(z : ℝ)| < 1 := by
        rw [← hz, abs_mul, abs_of_pos hDr]
        rw [lt_div_iff₀ hDr] at hi
        linarith
      have hz0 : z = 0 := by
        have : |z| < 1 := by exact_mod_cast hz1
        have := abs_lt.mp this
        omega
      rw [hz0, Int.cast_zero] at hz
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h hDr.ne'
      · exact h
  rw [hset]
  exact isOpen_induced Metric.isOpen_ball

end OMA.X_mo_227865

open OMA.X_mo_227865 in
theorem OMA.solution : type_of% @OMA.S_mo_227865.main :=
  ⟨fun a b h => dense_addSubgroupClosure_pair_iff.mpr h, part2⟩

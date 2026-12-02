import OMAStatements.S_mo_282749
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282749.main) := by
  intro h
  have hlow : ∀ u : ℝ, -2 < Real.arctan u := fun u => by
    have h1 := Real.neg_pi_div_two_lt_arctan u
    have h2 := Real.pi_le_four
    linarith
  have h2lt : Real.arctan 2 < Real.pi / 2 := Real.arctan_lt_pi_div_two 2
  have h1eq : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  obtain ⟨θ, hθ, -⟩ := h 1 one_pos
    (fun x y => Real.arctan (x 0) + Real.arctan (y 0) + 4)
    (fun x y => by have := hlow (x 0); have := hlow (y 0); linarith)
    (fun hc => by
      have := (hc 0).2 (Set.mem_univ (0 : Fin 1 → ℝ)) (Set.mem_univ (fun _ => (2 : ℝ)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp at this
      norm_num at this
      linarith)
    (fun hc => by
      have := (hc 0).2 (Set.mem_univ (0 : Fin 1 → ℝ)) (Set.mem_univ (fun _ => (2 : ℝ)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp at this
      norm_num at this
      linarith)
    (fun y => by
      have h0 : Differentiable ℝ (fun x : Fin 1 → ℝ => x 0) := differentiable_apply 0
      exact ((Real.differentiable_arctan.comp h0).add_const _).add_const _)
    (fun _ => 1) (fun t : ℕ => 1 / ((t : ℝ) + 1)) (fun _ => one_pos) (fun t => by positivity)
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    (0, 0)
  have h0 := congrFun hθ 0
  have hd : HasDerivAt (fun t : ℝ => Real.arctan ((θ + Pi.single (0 : Fin 1) t : Fin 1 → ℝ) 0) + Real.arctan (θ 0) + 4)
      (1 / (1 + (θ 0 + 0) ^ 2) * 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => θ 0 + t) 1 0 := (hasDerivAt_id 0).const_add _
    have h2 := (h1.arctan.add_const (Real.arctan (θ 0))).add_const 4
    simpa using h2
  have h3 : deriv (fun t : ℝ => Real.arctan ((θ + Pi.single (0 : Fin 1) t : Fin 1 → ℝ) 0) + Real.arctan (θ 0) + 4) 0
      = 0 := h0
  rw [hd.deriv] at h3
  have : (0 : ℝ) < 1 / (1 + (θ 0 + 0) ^ 2) * 1 := by positivity
  linarith

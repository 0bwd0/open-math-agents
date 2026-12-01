import OMAReductions.R_Mandelbrot_MLC_general_exponent_R1
-- Credit: @Oceanswave

/-!
For `n = 0`, every iterate `(z ↦ z^0 + c)^[k] 0` with `k ≥ 1` equals `1 + c`, so `multibrotSet 0`
equals `Set.univ` and is locally connected as an open subset of `ℂ`. For `n = 1`,
`(z ↦ z^1 + c)^[k] 0 = k * c`, which diverges to infinity whenever `c ≠ 0`, so `multibrotSet 1` is
a subsingleton and hence discrete and locally connected.
-/

theorem OMA.solution : OMA.R_Mandelbrot_MLC_general_exponent_R1.H1 := by
  intro n hn
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · have h0 : Mandelbrot.multibrotSet 0 = Set.univ := by
      ext c
      simp only [Mandelbrot.multibrotSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h
      rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop_atTop] at h
      obtain ⟨N, hN⟩ := h (‖(1 : ℂ) + c‖ + 1)
      have hval := hN (N + 1) (Nat.le_succ N)
      simp only [Function.iterate_succ_apply', pow_zero] at hval
      linarith
    exact (show IsOpen (Mandelbrot.multibrotSet 0) by rw [h0]; exact isOpen_univ).locallyConnectedSpace
  · have hiter : ∀ (c : ℂ) (k : ℕ), (fun z : ℂ => z ^ 1 + c)^[k] 0 = (k : ℂ) * c := by
      intro c k
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih, pow_one, Nat.cast_succ]; ring
    have h1 : ∀ c ∈ Mandelbrot.multibrotSet 1, c = 0 := by
      intro c hc
      simp only [Mandelbrot.multibrotSet, Set.mem_ofPred_eq,
        ← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop_atTop, hiter] at hc
      by_contra hne
      apply hc
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt (b / ‖c‖)
      refine ⟨N, fun k hk => ?_⟩
      rw [norm_mul, Complex.norm_natCast]
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hne
      have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      exact ((div_lt_iff₀ hcpos).mp hN).le.trans (mul_le_mul_of_nonneg_right hNk hcpos.le)
    have : Subsingleton (Mandelbrot.multibrotSet 1) :=
      ⟨fun a b => Subtype.ext ((h1 a.1 a.2).trans (h1 b.1 b.2).symm)⟩
    infer_instance

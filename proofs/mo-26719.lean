import OMAStatements.S_mo_26719
import Mathlib

lemma OMA.S26719_nm (z : ℂ) (h : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  rw [show z.re * z.re + z.im * z.im = 1 by nlinarith]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_26719.main := by
  set c : ℝ := Real.sqrt 3 with hc
  have hc2 : c ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let ω : ℂ := ⟨1/2, c/2⟩
  let u : ℝ → ℂ := fun t => ⟨t, Real.sqrt (1 - t ^ 2)⟩
  let f : ℝ → (Fin 3 → ℂ) := fun t => ![2, 2 + u t, 2 + u t * ω]
  refine ⟨![0, 2, 2], ![2, 1, 1], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · norm_num
  · simp
  · refine Set.infinite_of_injOn_mapsTo (s := Set.Icc (-1:ℝ) 1) (f := f) ?_ ?_ (Set.Icc_infinite (by norm_num))
    · intro x _ y _ hxy
      have := congrArg (fun a => (a 1).re) hxy
      simpa [f, u] using this
    · intro t ht
      have hs : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
      set s := Real.sqrt (1 - t ^ 2)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · simp [f]
        · simp only [f, Metric.mem_sphere, Complex.dist_eq]
          apply OMA.S26719_nm; simp [u]; linarith
        · simp only [f, Metric.mem_sphere, Complex.dist_eq]
          apply OMA.S26719_nm; simp [u, ω]; linear_combination (1/4 + c^2/4) * hs + (1/4) * hc2
      · simp only [f, Complex.dist_eq]
        apply OMA.S26719_nm; simp [u]; linarith
      · simp only [f, Complex.dist_eq]
        apply OMA.S26719_nm; simp [u, ω]; ring_nf; linear_combination (1/4 + c^2/4) * hs + (1/4) * hc2
      · simp only [f, Complex.dist_eq]
        apply OMA.S26719_nm; simp [u, ω]; ring_nf; linear_combination (1/4 + c^2/4) * hs + (1/4) * hc2

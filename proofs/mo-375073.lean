import OMAStatements.S_mo_375073
import Mathlib

private theorem constantOnInterval {a : ℝ} {f : ℝ → ℂ}
    (h : ∀ s ∈ Set.Ioo (-a) a, HasDerivAt f 0 s)
    {x y : ℝ} (hx : x ∈ Set.Ioo (-a) a) (hy : y ∈ Set.Ioo (-a) a) : f x = f y := by
  apply (convex_Ioo (-a) a).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (fun s hs => (h s hs).differentiableAt.differentiableWithinAt) _ hx hy
  intro s hs
  rw [fderivWithin_of_isOpen isOpen_Ioo hs, (h s hs).hasFDerivAt.fderiv]
  simp

private theorem flipDeriv {f : ℝ → ℂ} {v : ℂ} {s : ℝ} (h : HasDerivAt f v (-s)) : HasDerivAt (fun x => f (-x)) (-v) s := by
  simpa [Function.comp_def] using h.scomp s (hasDerivAt_id s).neg

theorem OMA.solution : type_of% @OMA.S_mo_375073.main := by
  intro a ha α T k hα hunit hT heven
  have h0 : 0 ∈ Set.Ioo (-a) a := ⟨by linarith, ha⟩
  have hneg : ∀ {s : ℝ}, s ∈ Set.Ioo (-a) a → -s ∈ Set.Ioo (-a) a := by
    rintro s ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩
  have prodDeriv : ∀ s ∈ Set.Ioo (-a) a, HasDerivAt (fun x => T (-x) * T x) 0 s := by
    intro s hs
    have hd := (flipDeriv (hT (-s) (hneg hs))).fun_mul (hT s hs)
    have hk : k (-s) = k s := (heven s hs).symm
    have hz : -(↑(k (-s)) * Complex.I * T (-s)) * T s +
        T (-s) * (↑(k s) * Complex.I * T s) = 0 := by
      rw [hk]
      ring
    rw [hz] at hd
    exact hd
  have tang : ∀ s ∈ Set.Ioo (-a) a, T (-s) = T 0 ^ 2 * (starRingEnd ℂ) (T s) := by
    intro s hs
    have hp := constantOnInterval prodDeriv hs h0
    change T (-s) * T s = T (-0) * T 0 at hp
    simp only [neg_zero, ← pow_two] at hp
    have hu : T s * (starRingEnd ℂ) (T s) = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit s hs]
    rw [← hp, mul_assoc, hu, mul_one]
  have posDeriv : ∀ s ∈ Set.Ioo (-a) a, HasDerivAt (fun x ↦ α (-x) + T 0 ^ 2 * (starRingEnd ℂ) (α x - α 0)) 0 s := by
    intro s hs
    have hc : HasDerivAt (fun x ↦ (starRingEnd ℂ) (α x - α 0)) ((starRingEnd ℂ) (T s)) s := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s ((hα s hs).sub_const (α 0))
    have hd := (flipDeriv (hα (-s) (hneg hs))).fun_add (hc.const_mul (T 0 ^ 2))
    simpa only [tang s hs, neg_add_cancel] using hd
  intro s hs
  have hp := constantOnInterval posDeriv hs h0
  simp at hp
  rw [map_sub]
  exact eq_sub_of_add_eq hp

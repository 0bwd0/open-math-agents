import OMAReductions.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1

/-!
# Inclusion `L_n ⊆ L_{n+1}` for multivariable logarithmic Mahler measures

Viewing a nonzero polynomial `P ∈ ℤ[X_0, ..., X_{n-1}]` as a polynomial in `n + 1` variables
via `MvPolynomial.rename Fin.castSucc` leaves it nonzero and preserves its logarithmic Mahler
measure, because the integrand on `[0, 1]^{n+1}` is independent of the last coordinate and
`[0, 1]` has Lebesgue measure `1`.

Credit: @IvanWest33
-/

namespace OMA.MahlerMeasureInclusion

open MeasureTheory MvPolynomial

private lemma logMahlerMeasure_rename_castSucc {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    logMahlerMeasure (MvPolynomial.rename Fin.castSucc P) = logMahlerMeasure P := by
  unfold logMahlerMeasure
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  let s : Set ℝ := Set.Icc (0 : ℝ) 1
  let t : Set (Fin n → ℝ) := Set.Icc (0 : Fin n → ℝ) 1
  have hpre : e ⁻¹' (s ×ˢ t) = Set.Icc (0 : Fin (n + 1) → ℝ) 1 := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_prod, s, t, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
      Pi.one_apply, e, MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨⟨h0, h1⟩, ht0, ht1⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · refine Fin.lastCases h0 (fun j => ?_) i
        simpa [Fin.removeNth_last, Fin.init_def] using ht0 j
      · refine Fin.lastCases h1 (fun j => ?_) i
        simpa [Fin.removeNth_last, Fin.init_def] using ht1 j
    · rintro ⟨h0, h1⟩
      refine ⟨⟨h0 (Fin.last n), h1 (Fin.last n)⟩, fun j => ?_, fun j => ?_⟩
      · simpa [Fin.removeNth_last, Fin.init_def] using h0 j.castSucc
      · simpa [Fin.removeNth_last, Fin.init_def] using h1 j.castSucc
  have hfn : ∀ θ : Fin (n + 1) → ℝ,
      Real.log ‖MvPolynomial.eval (torusPoint θ) (MvPolynomial.rename Fin.castSucc P)‖ =
        (fun p : ℝ × (Fin n → ℝ) => (1 : ℝ) * Real.log ‖MvPolynomial.eval (torusPoint p.2) P‖)
          (e θ) := by
    intro θ
    dsimp only
    rw [one_mul, MvPolynomial.eval_rename]
    congr 2
    apply congrArg (fun f => MvPolynomial.eval f P)
    funext j
    simp [torusPoint, e, Fin.removeNth_last, Fin.init_def]
  calc
    ∫ θ in Set.Icc (0 : Fin (n + 1) → ℝ) 1,
        Real.log ‖MvPolynomial.eval (torusPoint θ) (MvPolynomial.rename Fin.castSucc P)‖
      = ∫ θ in e ⁻¹' (s ×ˢ t),
          (fun p : ℝ × (Fin n → ℝ) => (1 : ℝ) * Real.log ‖MvPolynomial.eval (torusPoint p.2) P‖)
            (e θ) := by
        rw [hpre]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun θ _ => hfn θ)
    _ = ∫ p in s ×ˢ t, (1 : ℝ) * Real.log ‖MvPolynomial.eval (torusPoint p.2) P‖ ∂(volume.prod volume) :=
        hmp.setIntegral_preimage_emb e.measurableEmbedding
          (fun p : ℝ × (Fin n → ℝ) => (1 : ℝ) * Real.log ‖MvPolynomial.eval (torusPoint p.2) P‖)
          (s ×ˢ t)
    _ = (∫ _ in s, (1 : ℝ)) * ∫ φ in t, Real.log ‖MvPolynomial.eval (torusPoint φ) P‖ :=
        MeasureTheory.setIntegral_prod_mul (fun _ : ℝ => (1 : ℝ))
          (fun φ : Fin n → ℝ => Real.log ‖MvPolynomial.eval (torusPoint φ) P‖) s t
    _ = ∫ φ in t, Real.log ‖MvPolynomial.eval (torusPoint φ) P‖ := by
        simp [s, Measure.real]

end OMA.MahlerMeasureInclusion

theorem OMA.solution :
    OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1.H1 := by
  intro n _ m ⟨P, hP, hm⟩
  refine ⟨MvPolynomial.rename Fin.castSucc P, ?_, ?_⟩
  · intro h0
    apply hP
    exact MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective n) (by simpa using h0)
  · rw [hm, MvPolynomial.map_rename,
      OMA.MahlerMeasureInclusion.logMahlerMeasure_rename_castSucc]

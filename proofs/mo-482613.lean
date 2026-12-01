import OMAStatements.S_mo_482613
import Mathlib
open MeasureTheory FourierTransform SchwartzMap
open scoped FourierTransform
open OMA.S_mo_482613

private lemma splitChar (a b : ℝ) (v t : ℂ) : Real.fourierChar (-(a+b)) • (v*t) = (Real.fourierChar (-a) • v) * (Real.fourierChar (-b) • t) := by
  rw [neg_add, AddChar.map_add_eq_mul]
  simp only [Circle.smul_def, Circle.coe_mul, smul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_482613.main := by
  let b : ContDiffBump (-2 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let g : ℝ → ℂ := fun x => (b x : ℂ)
  have hg : HasCompactSupport g := b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  let G := hg.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let H := 𝓕⁻ G
  have hinv : 𝓕 H = G := fourier_fourierInv_eq G
  have gz : ∀ x : ℝ, 0 ≤ x → G x = 0 := by
    intro x hx
    change (b x : ℂ) = 0
    rw [b.zero_of_le_dist]; simp
    change 1 ≤ dist x (-2)
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have gn : G (-2) ≠ 0 := by
    change (b (-2) : ℂ) ≠ 0
    have hx : (-2 : ℝ) ∈ Metric.closedBall (-2 : ℝ) b.rIn := by
      simp [le_of_lt b.rIn_pos]
    rw [b.one_of_mem_closedBall hx]
    norm_num
  have hn : ∃ y, H y ≠ 0 := by
    by_contra! h
    have hh : H = 0 := by ext y; simp [h]
    rw [hh] at hinv
    simp at hinv
    apply gn
    rw [← hinv]; rfl
  obtain ⟨y, hy⟩ := hn
  refine ⟨fun p => G p.1 * H p.2, (G.continuous.comp continuous_fst).mul (H.continuous.comp continuous_snd), ?_, ⟨(-2,y), mul_ne_zero gn hy⟩, ?_⟩
  · exact G.integrable.mul_prod H.integrable
  · intro p hp hq
    refine ⟨by simp [gz _ hp], ?_⟩
    let A := fun x : ℝ => Real.fourierChar (-(x*p.1)) • G x
    let B := fun x : ℝ => Real.fourierChar (-(x*p.2)) • H x
    have he : (𝓕 H) p.2 = G p.2 := congrArg (fun s : SchwartzMap ℝ ℂ => s p.2) hinv
    rw [SchwartzMap.fourier_coe, Real.fourier_eq] at he
    have hB : (∫ x, B x) = 0 := by simpa only [B, Real.inner_apply, gz _ hq] using he
    calc
      _ = ∫ z : ℝ × ℝ, A z.1 * B z.2 := by unfold planeFT; simp only [A, B, splitChar]
      _ = (∫ x, A x) * ∫ x, B x := integral_prod_mul A B
      _ = 0 := by rw [hB, mul_zero]

import OMAStatements.S_arxiv_2103_15204
import Mathlib

namespace OMA.S_arxiv_2103_15204

private noncomputable def coth (T : ℝ) : ℝ := Real.cosh T / Real.sinh T

private noncomputable def Phi (T : ℝ) : ℝ := T ^ 2 / (2 * (T * coth T - 1))

private lemma one_lt_coth {T : ℝ} (hT : 0 < T) : 1 < coth T := by
  dsimp only [coth]
  have hsh : 0 < Real.sinh T := Real.sinh_pos_iff.mpr hT
  rw [one_lt_div hsh]
  have hexp : 0 < Real.exp (-T) := Real.exp_pos _
  have hdiff : Real.cosh T - Real.sinh T = Real.exp (-T) := Real.cosh_sub_sinh T
  linarith

private lemma pos_of_deriv_pos_on_Ioi {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f' t)
    (h0 : f 0 = 0) : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t := by
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun t ht => by
      have ht' : t ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ici] using ht
      rw [(hderiv t ht').deriv]
      exact hpos t ht'
  intro t ht
  have ht0 : 0 < t := ht
  rw [← h0]
  exact hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt ht0 : t ∈ Set.Ici 0) ht0

private lemma one_lt_mul_coth {T : ℝ} (hT : 0 < T) : 1 < T * coth T := by
  have hsh : 0 < Real.sinh T := Real.sinh_pos_iff.mpr hT
  dsimp only [coth]
  rw [mul_div_assoc', one_lt_div hsh]
  let f : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hf : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t := by
    refine pos_of_deriv_pos_on_Ioi (f' := fun t => t * Real.sinh t) ?_ ?_ ?_ (by simp [f])
    · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    · intro t _
      have hd := ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub (Real.hasDerivAt_sinh t)
      have heq : 1 * Real.cosh t + t * Real.sinh t - Real.cosh t = t * Real.sinh t := by ring
      rwa [heq] at hd
    · intro t ht
      have ht0 : 0 < t := ht
      exact mul_pos ht0 (Real.sinh_pos_iff.mpr ht0)
  have := hf T hT
  dsimp only [f] at this
  linarith

private lemma numerator_pos {T : ℝ} (hT : 0 < T) :
    0 < T * Real.cosh T * Real.sinh T - 2 * Real.sinh T ^ 2 + T ^ 2 := by
  let g3 : ℝ → ℝ := fun t => 4 * t * Real.cosh (2 * t) - 2 * Real.sinh (2 * t)
  let g2 : ℝ → ℝ := fun t => 2 * t * Real.sinh (2 * t) - 2 * Real.cosh (2 * t) + 2
  let g1 : ℝ → ℝ := fun t => t * Real.cosh (2 * t) - (3 / 2 : ℝ) * Real.sinh (2 * t) + 2 * t
  let g0 : ℝ → ℝ := fun t => (t / 2) * Real.sinh (2 * t) - Real.cosh (2 * t) + 1 + t ^ 2
  have h2t : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 2 * x) 2 t := fun t => by
    simpa using (hasDerivAt_id t).const_mul 2
  have hsh2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.sinh (2 * x)) (2 * Real.cosh (2 * t)) t :=
    fun t => by
      have h := (Real.hasDerivAt_sinh (2 * t)).comp t (h2t t)
      have heq : Real.cosh (2 * t) * 2 = 2 * Real.cosh (2 * t) := by ring
      rwa [heq] at h
  have hch2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.cosh (2 * x)) (2 * Real.sinh (2 * t)) t :=
    fun t => by
      have h := (Real.hasDerivAt_cosh (2 * t)).comp t (h2t t)
      have heq : Real.sinh (2 * t) * 2 = 2 * Real.sinh (2 * t) := by ring
      rwa [heq] at h
  have hg3 : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < g3 t := by
    refine pos_of_deriv_pos_on_Ioi (f' := fun t => 8 * t * Real.sinh (2 * t)) ?_ ?_ ?_ (by simp [g3])
    · exact (((continuous_const.mul continuous_id).mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).sub
        (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id)))).continuousOn
    · intro t _
      have hd := (((hasDerivAt_id t).const_mul 4).fun_mul (hch2 t)).fun_sub ((hsh2 t).const_mul 2)
      have heq : 4 * 1 * Real.cosh (2 * t) + 4 * t * (2 * Real.sinh (2 * t)) -
          2 * (2 * Real.cosh (2 * t)) = 8 * t * Real.sinh (2 * t) := by ring
      rwa [heq] at hd
    · intro t ht
      have ht0 : 0 < t := ht
      have hsh : 0 < Real.sinh (2 * t) := Real.sinh_pos_iff.mpr (by linarith)
      positivity
  have hg2 : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < g2 t := by
    refine pos_of_deriv_pos_on_Ioi (f' := g3) ?_ ?_ hg3 (by simp [g2])
    · exact ((((continuous_const.mul continuous_id).mul
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).sub
        (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))).add
        continuous_const).continuousOn
    · intro t _
      have hd := ((((hasDerivAt_id t).const_mul 2).fun_mul (hsh2 t)).fun_sub
        ((hch2 t).const_mul 2)).add_const 2
      have heq : 2 * 1 * Real.sinh (2 * t) + 2 * t * (2 * Real.cosh (2 * t)) -
          2 * (2 * Real.sinh (2 * t)) = g3 t := by dsimp only [g3]; ring
      rwa [heq] at hd
  have hg1 : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < g1 t := by
    refine pos_of_deriv_pos_on_Ioi (f' := g2) ?_ ?_ hg2 (by simp [g1])
    · exact (((continuous_id.mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).sub
        (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id)))).add
        (continuous_const.mul continuous_id)).continuousOn
    · intro t _
      have hd := (((hasDerivAt_id t).fun_mul (hch2 t)).fun_sub
        ((hsh2 t).const_mul (3 / 2 : ℝ))).fun_add ((hasDerivAt_id t).const_mul 2)
      have heq : 1 * Real.cosh (2 * t) + t * (2 * Real.sinh (2 * t)) -
          3 / 2 * (2 * Real.cosh (2 * t)) + 2 * 1 = g2 t := by dsimp only [g2]; ring
      rwa [heq] at hd
  have hg0 : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < g0 t := by
    refine pos_of_deriv_pos_on_Ioi (f' := g1) ?_ ?_ hg1 (by simp [g0])
    · exact (((((continuous_id.div_const 2).mul
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).sub
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).add
        continuous_const).add (continuous_pow 2)).continuousOn
    · intro t _
      have hd := (((((hasDerivAt_id t).div_const 2).fun_mul (hsh2 t)).fun_sub (hch2 t)).add_const 1).fun_add
        (hasDerivAt_pow 2 t)
      have heq : 1 / 2 * Real.sinh (2 * t) + t / 2 * (2 * Real.cosh (2 * t)) -
          2 * Real.sinh (2 * t) + (2 : ℕ) * t ^ (2 - 1) = g1 t := by
        dsimp only [g1]; norm_num; ring
      rwa [heq] at hd
  have hval := hg0 T hT
  have heq : g0 T = T * Real.cosh T * Real.sinh T - 2 * Real.sinh T ^ 2 + T ^ 2 := by
    dsimp only [g0]
    have hs := Real.sinh_two_mul T
    have hc := Real.cosh_two_mul T
    have hcs := Real.cosh_sq_sub_sinh_sq T
    rw [hs, hc]
    nlinarith
  rwa [heq] at hval

private lemma strictMonoOn_Phi : StrictMonoOn Phi (Set.Ioi 0) := by
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt Phi
        (t * (t * Real.cosh t * Real.sinh t - 2 * Real.sinh t ^ 2 + t ^ 2) /
          (2 * (t * coth t - 1) ^ 2 * Real.sinh t ^ 2)) t := by
    intro t ht
    have hsh : Real.sinh t ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr ht)
    have hden : 2 * (t * coth t - 1) ≠ 0 := by linarith [one_lt_mul_coth ht]
    have hdcoth : HasDerivAt coth (-1 / Real.sinh t ^ 2) t := by
      have hd := (Real.hasDerivAt_cosh t).div (Real.hasDerivAt_sinh t) hsh
      have hcs := Real.cosh_sq_sub_sinh_sq t
      have heq : (Real.sinh t * Real.sinh t - Real.cosh t * Real.cosh t) / Real.sinh t ^ 2 =
          -1 / Real.sinh t ^ 2 := by
        field_simp [hsh]
        nlinarith
      rwa [heq] at hd
    have hd_den : HasDerivAt (fun x => 2 * (x * coth x - 1))
        (2 * (coth t + t * (-1 / Real.sinh t ^ 2))) t := by
      have hd := (((hasDerivAt_id t).fun_mul hdcoth).sub_const 1).const_mul 2
      have heq : 2 * (1 * coth t + t * (-1 / Real.sinh t ^ 2)) =
          2 * (coth t + t * (-1 / Real.sinh t ^ 2)) := by ring
      rwa [heq] at hd
    have hdPhi := (hasDerivAt_pow 2 t).div hd_den hden
    have heq : (((2 : ℕ) * t ^ (2 - 1)) * (2 * (t * coth t - 1)) -
        t ^ 2 * (2 * (coth t + t * (-1 / Real.sinh t ^ 2)))) / (2 * (t * coth t - 1)) ^ 2 =
        t * (t * Real.cosh t * Real.sinh t - 2 * Real.sinh t ^ 2 + t ^ 2) /
          (2 * (t * coth t - 1) ^ 2 * Real.sinh t ^ 2) := by
      have htc : t * coth t - 1 ≠ 0 := by linarith [one_lt_mul_coth ht]
      dsimp only [coth] at hden htc ⊢
      norm_num
      field_simp [hsh, htc]
      ring
    rwa [heq] at hdPhi
  have hcont : ContinuousOn Phi (Set.Ioi 0) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun t ht => ?_
  have ht' : t ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using ht
  rw [(hderiv t ht').deriv]
  have hnum : 0 < t * (t * Real.cosh t * Real.sinh t - 2 * Real.sinh t ^ 2 + t ^ 2) :=
    mul_pos ht' (numerator_pos ht')
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht'
  have htc : 0 < t * coth t - 1 := sub_pos.mpr (one_lt_mul_coth ht')
  positivity

private lemma Phi_two_lt_two : Phi 2 < 2 := by
  dsimp only [Phi]
  have hc : 1 < coth 2 := one_lt_coth (by norm_num)
  have hden : 0 < 2 * (2 * coth 2 - 1) := by linarith
  rw [div_lt_iff₀ hden]
  linarith

private lemma lt_Phi_two_mul {lam : ℝ} (hlam : 0 < lam) : lam < Phi (2 * lam) := by
  dsimp only [Phi]
  have h2lam : 0 < 2 * lam := by linarith
  have hden : 0 < 2 * (2 * lam * coth (2 * lam) - 1) := by linarith [one_lt_mul_coth h2lam]
  rw [lt_div_iff₀ hden]
  have hsh : 0 < Real.sinh (2 * lam) := Real.sinh_pos_iff.mpr h2lam
  have hcoth_sub : coth (2 * lam) - 1 = 2 / (Real.exp (4 * lam) - 1) := by
    dsimp only [coth]
    rw [Real.cosh_eq, Real.sinh_eq]
    have he1 : Real.exp (-(2 * lam)) = (Real.exp (2 * lam))⁻¹ := Real.exp_neg _
    have he2 : Real.exp (4 * lam) = Real.exp (2 * lam) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hepos : 0 < Real.exp (2 * lam) := Real.exp_pos _
    have hgt1 : 1 < Real.exp (2 * lam) := Real.one_lt_exp_iff.mpr h2lam
    rw [he1, he2]
    have h1 : Real.exp (2 * lam) - (Real.exp (2 * lam))⁻¹ ≠ 0 := by
      have : (Real.exp (2 * lam))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
      linarith
    have h2 : Real.exp (2 * lam) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [ne_of_gt hepos, h1, h2]
    ring
  have hexp : 4 * lam + 1 < Real.exp (4 * lam) := by
    have h := Real.add_one_lt_exp (ne_of_gt (by linarith : (0 : ℝ) < 4 * lam))
    linarith
  have hlt : 2 * lam * (coth (2 * lam) - 1) < 1 := by
    rw [hcoth_sub]
    have hd : 0 < Real.exp (4 * lam) - 1 := by linarith
    rw [mul_div_assoc', div_lt_one hd]
    linarith
  nlinarith

private lemma eq_iff_Phi_eq {q T : ℝ} (hq : 0 < q) (hT : 0 < T) :
    (T = (1 + q) ^ 2 / (2 * q) * (Real.cosh T / Real.sinh T +
      √((Real.cosh T / Real.sinh T) ^ 2 - 4 * q / (1 + q) ^ 2))) ↔
    Phi T = (1 + q) ^ 2 / (2 * q) := by
  set lam : ℝ := (1 + q) ^ 2 / (2 * q)
  have hlam2 : 2 ≤ lam := by
    dsimp only [lam]
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (1 - q)]
  have hlam0 : 0 < lam := by linarith
  have h4q : 4 * q / (1 + q) ^ 2 = 2 / lam := by
    dsimp only [lam]
    have h1q : 1 + q ≠ 0 := by linarith
    field_simp [ne_of_gt hq, h1q]
    ring
  have hc1 : 1 < coth T := one_lt_coth hT
  have hrad : 0 < coth T ^ 2 - 2 / lam := by
    have h2lam : 2 / lam ≤ 1 := (div_le_one hlam0).mpr hlam2
    nlinarith
  have htc : 0 < T * coth T - 1 := sub_pos.mpr (one_lt_mul_coth hT)
  change (T = lam * (coth T + √(coth T ^ 2 - 4 * q / (1 + q) ^ 2))) ↔ Phi T = lam
  rw [h4q]
  constructor
  · intro heq
    have hsub : T / lam - coth T = √(coth T ^ 2 - 2 / lam) := by
      have : T / lam = coth T + √(coth T ^ 2 - 2 / lam) :=
        (div_eq_iff (ne_of_gt hlam0)).mpr (by linarith)
      linarith
    have hsq : (T / lam - coth T) ^ 2 = coth T ^ 2 - 2 / lam := by
      rw [hsub, Real.sq_sqrt (le_of_lt hrad)]
    have hmul : T ^ 2 = 2 * lam * (T * coth T - 1) := by
      have h1 := congrArg (· * lam ^ 2) hsq
      field_simp [ne_of_gt hlam0] at h1
      linarith
    dsimp only [Phi]
    rw [div_eq_iff (by linarith)]
    linarith
  · intro hPhi
    have hgt2 : 2 < T := by
      have hlt : Phi 2 < Phi T := by linarith [Phi_two_lt_two]
      by_contra hle
      have hTle : T ≤ 2 := le_of_not_gt hle
      rcases lt_or_eq_of_le hTle with hlt2 | rfl
      · exact not_lt_of_gt hlt (strictMonoOn_Phi hT (by norm_num) hlt2)
      · exact lt_irrefl _ hlt
    have hmul : T ^ 2 = 2 * lam * (T * coth T - 1) := by
      dsimp only [Phi] at hPhi
      have := (div_eq_iff (by linarith)).mp hPhi
      linarith
    have hsub_pos : 0 < T / lam - coth T := by
      have h1 : T / lam = 2 * coth T - 2 / T := by
        field_simp [ne_of_gt hlam0, ne_of_gt hT]
        linarith
      rw [h1]
      have h2 : 2 / T < coth T := by
        rw [div_lt_iff₀ hT]
        nlinarith
      linarith
    have hsq : (T / lam - coth T) ^ 2 = coth T ^ 2 - 2 / lam := by
      field_simp [ne_of_gt hlam0]
      linarith
    have hsqrt : T / lam - coth T = √(coth T ^ 2 - 2 / lam) := by
      rw [← hsq, Real.sqrt_sq (le_of_lt hsub_pos)]
    have hdiv : T / lam = coth T + √(coth T ^ 2 - 2 / lam) := by linarith
    have hmul2 := (div_eq_iff (ne_of_gt hlam0)).mp hdiv
    linarith

theorem solution_aux : type_of% @OMA.S_arxiv_2103_15204.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    set lam : ℝ := (1 + q) ^ 2 / (2 * q)
    have hlam2 : 2 ≤ lam := by
      dsimp only [lam]
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (1 - q)]
    have hlam0 : 0 < lam := by linarith
    have hcont : ContinuousOn Phi (Set.Icc 2 (2 * lam)) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have hsh : Real.sinh t ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr ht0)
      have hden : 2 * (t * coth t - 1) ≠ 0 := by linarith [one_lt_mul_coth ht0]
      have hc : ContinuousAt coth t := Real.continuous_cosh.continuousAt.div Real.continuous_sinh.continuousAt hsh
      have hcd : ContinuousAt (fun x => 2 * (x * coth x - 1)) t :=
        continuousAt_const.mul ((continuousAt_id.mul hc).sub continuousAt_const)
      exact ((continuous_pow 2).continuousAt.div hcd hden).continuousWithinAt
    have hmem : lam ∈ Set.Icc (Phi 2) (Phi (2 * lam)) :=
      ⟨le_of_lt (lt_of_lt_of_le Phi_two_lt_two hlam2), le_of_lt (lt_Phi_two_mul hlam0)⟩
    obtain ⟨T, hTIcc, hTPhi⟩ := intermediate_value_Icc (by linarith : (2 : ℝ) ≤ 2 * lam) hcont hmem
    have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hTIcc.1
    exact ⟨T, hT0, (eq_iff_Phi_eq hq hT0).mpr hTPhi⟩
  · intro q1 q2 T1 T2 hq1 hq12 hT1 hT2 h1 h2
    have hq2 : 0 < q2 := lt_trans hq1 hq12
    have hP1 : Phi T1 = (1 + q1) ^ 2 / (2 * q1) := (eq_iff_Phi_eq hq1 hT1).mp h1
    have hP2 : Phi T2 = (1 + q2) ^ 2 / (2 * q2) := (eq_iff_Phi_eq hq2 hT2).mp h2
    have hdiff : (1 + q2) ^ 2 / (2 * q2) - (1 + q1) ^ 2 / (2 * q1) =
        (q2 - q1) * (q1 * q2 - 1) / (2 * q1 * q2) := by
      field_simp [ne_of_gt hq1, ne_of_gt hq2]
      ring
    constructor
    · intro hq21
      have hlt : Phi T2 < Phi T1 := by
        rw [hP1, hP2]
        have hq12_prod : q1 * q2 < 1 := by nlinarith
        have hnum : (q2 - q1) * (q1 * q2 - 1) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hq12) (sub_neg.mpr hq12_prod)
        have hden : 0 < 2 * q1 * q2 := by positivity
        have : (1 + q2) ^ 2 / (2 * q2) - (1 + q1) ^ 2 / (2 * q1) < 0 := by
          rw [hdiff]; exact div_neg_of_neg_of_pos hnum hden
        linarith
      exact (strictMonoOn_Phi.lt_iff_lt hT2 hT1).mp hlt
    · intro hq11
      have hlt : Phi T1 < Phi T2 := by
        rw [hP1, hP2]
        have hq12_prod : 1 < q1 * q2 := by nlinarith
        have hnum : 0 < (q2 - q1) * (q1 * q2 - 1) :=
          mul_pos (sub_pos.mpr hq12) (sub_pos.mpr hq12_prod)
        have hden : 0 < 2 * q1 * q2 := by positivity
        have : 0 < (1 + q2) ^ 2 / (2 * q2) - (1 + q1) ^ 2 / (2 * q1) := by
          rw [hdiff]; exact div_pos hnum hden
        linarith
      exact (strictMonoOn_Phi.lt_iff_lt hT1 hT2).mp hlt
  · intro q T hq hT heq
    set lam : ℝ := (1 + q) ^ 2 / (2 * q)
    have hlam2 : 2 ≤ lam := by
      dsimp only [lam]
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (1 - q)]
    have hlam0 : 0 < lam := by linarith
    have hc1 : 1 < coth T := one_lt_coth hT
    have hPhi : Phi T = lam := (eq_iff_Phi_eq hq hT).mp heq
    have hb1 : lam < lam * coth T := lt_mul_of_one_lt_right hlam0 hc1
    have hb2 : lam * coth T < T := by
      have hrad : 0 < coth T ^ 2 - 4 * q / (1 + q) ^ 2 := by
        have h4q : 4 * q / (1 + q) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith [sq_nonneg (1 - q)]
        nlinarith
      have hsq : 0 < √(coth T ^ 2 - 4 * q / (1 + q) ^ 2) := Real.sqrt_pos.mpr hrad
      change T = lam * (coth T + √(coth T ^ 2 - 4 * q / (1 + q) ^ 2)) at heq
      nlinarith
    have hb3 : T < (1 + q) ^ 2 / q := by
      have h2lam : (1 + q) ^ 2 / q = 2 * lam := by
        dsimp only [lam]; field_simp [ne_of_gt hq]
      rw [h2lam]
      have hlt : Phi T < Phi (2 * lam) := by
        rw [hPhi]; exact lt_Phi_two_mul hlam0
      have h2lam_pos : (2 * lam) ∈ Set.Ioi (0 : ℝ) := by show 0 < 2 * lam; linarith
      exact (strictMonoOn_Phi.lt_iff_lt hT h2lam_pos).mp hlt
    have hb4 : q + 1 / q < T := by
      have hqeq : q + 1 / q = 2 * lam - 2 := by
        dsimp only [lam]; field_simp [ne_of_gt hq]; ring
      rw [hqeq]
      have hmul : T ^ 2 = 2 * lam * (T * coth T - 1) := by
        dsimp only [Phi] at hPhi
        have htc : 0 < T * coth T - 1 := sub_pos.mpr (one_lt_mul_coth hT)
        have := (div_eq_iff (by linarith)).mp hPhi
        linarith
      have hgt : 2 * lam * (T - 1) < T ^ 2 := by nlinarith
      nlinarith
    exact ⟨hb1, hb2, hb3, hb4⟩

end OMA.S_arxiv_2103_15204

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15204.main := OMA.S_arxiv_2103_15204.solution_aux

import OMAStatements.S_arxiv_2403_03782

namespace StiefelRadius

open Real Set

/-- Strict decrease of the root equation on the second quadrant. -/
theorem rootEquation_strictAntiOn :
    StrictAntiOn (fun x : ℝ => sin x + x * cos x) (Icc (π / 2) π) := by
  intro y hy x hx hyx
  obtain ⟨hy₁, hy₂⟩ := hy
  obtain ⟨hx₁, hx₂⟩ := hx
  have hypos : 0 < y := by linarith [pi_pos]
  have hs : sin x < sin y := by
    rw [← sin_pi_sub x, ← sin_pi_sub y]
    apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [pi_pos]
  have hc : cos x < cos y := cos_lt_cos_of_nonneg_of_le_pi hypos.le hx₂ hyx
  have hcx : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hx₁ (by linarith [pi_pos])
  have h₁ := mul_le_mul_of_nonpos_right hyx.le hcx
  have h₂ := mul_lt_mul_of_pos_left hc hypos
  dsimp
  linarith

/-- The first nonzero root of the canonical Stiefel conjugacy equation. -/
theorem exists_first_root :
    ∃ x : ℝ, π / 2 < x ∧ x < 2 * π / 3 ∧ sin x + x * cos x = 0 ∧
      (∀ y : ℝ, 0 < y → y < x → -1 < y * cos y / sin y) ∧
      sqrt 2 * x < π := by
  let f (z : ℝ) := sin z + z * cos z
  have h₁ : 0 < f (π / 2) := by simp [f]
  have h₂ : f (2 * π / 3) < 0 := by
    have hcos : cos (2 * π / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    dsimp [f]
    rw [hcos]
    linarith [sin_le_one (2 * π / 3), pi_gt_three]
  have hcont : Continuous f := continuous_sin.add (continuous_id.mul continuous_cos)
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc'
    (show π / 2 ≤ 2 * π / 3 by linarith [pi_pos]) hcont.continuousOn ⟨h₂.le, h₁.le⟩
  obtain ⟨hxl, hxu⟩ := hx
  have hxlo : π / 2 < x := hxl.lt_of_ne (by
    intro h; rw [← h] at hx0; linarith)
  have hxhi : x < 2 * π / 3 := hxu.lt_of_ne (by
    intro h; rw [h] at hx0; linarith)
  have hxpi : x < π := by linarith [pi_pos]
  refine ⟨x, hxlo, hxhi, hx0, ?_, ?_⟩
  · intro y hy hyx
    have hsy := sin_pos_of_pos_of_lt_pi hy (hyx.trans hxpi)
    apply (lt_div_iff₀ hsy).2
    by_cases hyhalf : y ≤ π / 2
    · have hcy := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hyhalf
      linarith [mul_nonneg hy.le hcy]
    · have hlt := rootEquation_strictAntiOn
          (show y ∈ Icc (π / 2) π from ⟨le_of_not_ge hyhalf, (hyx.trans hxpi).le⟩)
          (show x ∈ Icc (π / 2) π from ⟨hxlo.le, hxpi.le⟩) hyx
      change f x < sin y + y * cos y at hlt
      linarith
  · have hs : sqrt 2 < 3 / 2 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
        Real.sqrt_nonneg 2]
    have hxpos : 0 < x := by linarith [pi_pos]
    linarith [mul_lt_mul_of_pos_right hs hxpos]

/-- A simple certified numerical lower bound on the scalar root. -/
theorem two_lt_first_root {x : ℝ} (hlo : π / 2 ≤ x) (hhi : x ≤ π)
    (hroot : sin x + x * cos x = 0) : 2 < x := by
  let z : ℝ := 2 - π / 2
  have hz : 0 ≤ z := by dsimp [z]; linarith [pi_lt_four]
  have hz' : z ≤ 43 / 100 := by dsimp [z]; linarith [pi_gt_d2]
  have hsq := mul_self_le_mul_self hz hz'
  have hpos : 0 < sin (2 : ℝ) + 2 * cos 2 := by
    have h2 : z + π / 2 = 2 := by dsimp [z]; ring
    have hs := sin_add_pi_div_two z
    have hc := cos_add_pi_div_two z
    rw [h2] at hs hc
    rw [hs, hc]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := z), Real.sin_le hz]
  by_contra! hx
  have h := rootEquation_strictAntiOn.antitoneOn
    (show x ∈ Icc (π / 2) π from ⟨hlo, hhi⟩)
    (show (2 : ℝ) ∈ Icc (π / 2) π from
      ⟨by linarith [pi_lt_four], by linarith [pi_gt_three]⟩) hx
  change sin 2 + 2 * cos 2 ≤ sin x + x * cos x at h
  linarith

end StiefelRadius

namespace StiefelVertical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Squared norm of the antisymmetric tensor `y ⊗ x - x ⊗ y`. -/
theorem alternating_tensor_norm (x y : ι → ℝ) :
    ∑ i, ∑ j, (y i * x j - y j * x i) ^ 2 =
      2 * ((∑ i, x i ^ 2) * (∑ i, y i ^ 2) - (∑ i, x i * y i) ^ 2) := by
  calc
    _ = ∑ i, ∑ j, (y i ^ 2 * x j ^ 2 + x i ^ 2 * y j ^ 2 -
        2 * (x i * y i) * (x j * y j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
      ring

private theorem skew_pairing (C : Matrix ι ι ℝ) (hC : C.transpose = -C) (x y : ι → ℝ) :
    ∑ i, ∑ j, C i j * (y i * x j - y j * x i) =
      2 * ∑ i, y i * (∑ j, C i j * x j) := by
  have hentry (i j : ι) : C j i = -C i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hC
  have hswap : (∑ i, ∑ j, C i j * (y j * x i)) = -(∑ i, ∑ j, C i j * (y i * x j)) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hentry i j]
    ring
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hswap, sub_neg_eq_add, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The operator norm squared of a real skew-symmetric matrix is at most half
its squared Frobenius norm. The formulation includes the zero vector. -/
theorem skew_mulVec_sq_le (C : Matrix ι ι ℝ) (hC : C.transpose = -C) (x : ι → ℝ) :
    (∑ i, (∑ j, C i j * x j) ^ 2) ≤ (∑ i, ∑ j, C i j ^ 2) / 2 * (∑ j, x j ^ 2) := by
  classical
  let y := fun i => ∑ j, C i j * x j
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => C p.1 p.2) (fun p => y p.1 * x p.2 - y p.2 * x p.1)
  simp only [Fintype.sum_prod_type] at hc
  rw [skew_pairing C hC x y, alternating_tensor_norm x y] at hc
  change (2 * ∑ i, y i * y i) ^ 2 ≤ _ at hc
  simp_rw [← sq] at hc
  have hCnorm : 0 ≤ ∑ i, ∑ j, C i j ^ 2 := by positivity
  have hdet : 2 * ((∑ i, x i ^ 2) * (∑ i, y i ^ 2) - (∑ i, x i * y i) ^ 2) ≤
      2 * ((∑ i, x i ^ 2) * (∑ i, y i ^ 2)) := by nlinarith [sq_nonneg (∑ i, x i * y i)]
  have hle := hc.trans (mul_le_mul_of_nonneg_left hdet hCnorm)
  change (∑ i, y i ^ 2) ≤ _
  have hY : 0 ≤ ∑ i, y i ^ 2 := by positivity
  rcases hY.eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  · by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_right hbad hpos
    nlinarith

/-- Columnwise application to an arbitrary possibly rectangular matrix `B`. -/
theorem skew_mul_frobenius_sq_le (C : Matrix ι ι ℝ) (hC : C.transpose = -C)
    (B : Matrix ι κ ℝ) :
    (∑ i, ∑ j, (C * B) i j ^ 2) ≤ (∑ i, ∑ j, C i j ^ 2) / 2 * (∑ i, ∑ j, B i j ^ 2) := by
  calc
    _ = ∑ j, ∑ i, (C * B) i j ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, (∑ i, ∑ l, C i l ^ 2) / 2 * (∑ i, B i j ^ 2) := by
      exact Finset.sum_le_sum fun j _ => skew_mulVec_sq_le C hC (fun i => B i j)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm (f := fun j i => B i j ^ 2)]

end StiefelVertical

namespace OMA.R_arxiv_2403_03782_R1

open OMA.S_arxiv_2403_03782

/-- In the range before half a shortest loop, global collisions inside a ball
force a singularity in the ball (Klingenberg and the canonical loop bound). -/
def H1 : Prop :=
  ∀ p k : ℕ, 2 ≤ p → 2 ≤ k → ∀ r : ℝ, 0 < r → r < Real.pi →
    (∀ v ∈ tangentBall p k r, ¬ singular v) →
    Set.InjOn stiefelExp (tangentBall p k r)

/-- The vertical kernel criterion for the inverse group-exponential derivative.
The weights are the squared lengths of orthogonal spectral projections of a
unit vertical kernel vector; frequencies are divided by √2. -/
def H2 : Prop :=
  ∀ p k : ℕ, 2 ≤ p → 2 ≤ k → ∀ v : TangentCoords p k,
    isTangent v → speed v < Real.pi → singular v →
    0 < speed v ∧ ∃ (C : Matrix (Fin k) (Fin k) ℝ) (d : ℕ) (w a : Fin d → ℝ),
      C.transpose = -C ∧ (∑ i, ∑ j, C i j ^ 2) = 2 ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, a i ∈ Set.Icc 0 1) ∧
      (2 * speed v ^ 2) * (∑ i, w i * a i ^ 2) = (∑ i, ∑ j, (C * v.2) i j ^ 2) ∧
      ∑ i, w i * (let z := speed v / Real.sqrt 2 * a i
                   if z = 0 then 1 else z * Real.cot z) = 0

/-- A four-dimensional block geodesic supplies a singular tangent at the root
in each admissible dimension. The source already supplies the matching upper bound. -/
def H3 : Prop :=
  ∀ p k : ℕ, 2 ≤ p → 2 ≤ k → ∀ x : ℝ, Real.pi / 2 < x → x < Real.pi →
    Real.sin x + x * Real.cos x = 0 →
    ∃ v : TangentCoords p k, isTangent v ∧ speed v = Real.sqrt 2 * x ∧ singular v

/-- Sharp scalar positivity for the vertical spectral measure. Its proof is
included as a separate checked step in this batch. -/
def H4 : Prop :=
  ∀ (d : ℕ) (w a : Fin d → ℝ) (y : ℝ), 0 < y → y < Real.pi →
    -1 < y * Real.cot y → (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    (∀ i, a i ∈ Set.Icc 0 1) → ∑ i, w i * a i ^ 2 ≤ 1 / 2 →
    0 < ∑ i, w i * (let z := y * a i
                     if z = 0 then 1 else z * Real.cot z)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2403_03782.main := by
  intro hGlobal hSpectral hEndpoint hPositive
  obtain ⟨x, hxlo, hxhi, hxroot, hbefore, hxT⟩ := StiefelRadius.exists_first_root
  have hxπ : x < Real.pi := by linarith [Real.pi_pos]
  have hxpos : 0 < x := by linarith [Real.pi_pos]
  have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
  let T := Real.sqrt 2 * x
  have hT : 0 < T := mul_pos hsq hxpos
  refine ⟨x, hxlo, hxπ, hxroot, ?_⟩
  intro p k hp hk
  have hRegular : ∀ v ∈ tangentBall p k T, ¬ singular v := by
    intro v hv hSing
    obtain ⟨htan, ht⟩ := hv
    obtain ⟨hvp, C, d, w, a, hC, hCnorm, hw, hw1, ha, hmoment, hzero⟩ :=
      hSpectral p k hp hk v htan (ht.trans hxT) hSing
    have hB := StiefelVertical.skew_mul_frobenius_sq_le C hC v.2
    rw [hCnorm] at hB
    have hA : 0 ≤ ∑ i, ∑ j, (v.1 i j) ^ 2 := by positivity
    have hBn : 0 ≤ ∑ i, ∑ j, (v.2 i j) ^ 2 := by positivity
    have hspeed : speed v ^ 2 = (∑ i, ∑ j, (v.1 i j) ^ 2) / 2 + ∑ i, ∑ j, (v.2 i j) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have ham : ∑ i, w i * a i ^ 2 ≤ 1 / 2 := by
      apply (le_of_mul_le_mul_left (a := 2 * speed v ^ 2) _ (by positivity))
      rw [hmoment]
      nlinarith
    let y := speed v / Real.sqrt 2
    have hy : 0 < y := div_pos hvp hsq
    have hyx : y < x := (div_lt_iff₀ hsq).2 (by simpa [T, mul_comm] using ht)
    have hcot : -1 < y * Real.cot y := by
      simpa [Real.cot_eq_cos_div_sin, mul_div_assoc] using hbefore y hy hyx
    have h := hPositive d w a y hy (hyx.trans hxπ) hcot hw hw1 ha ham
    exact (ne_of_gt h) hzero
  have hInj := hGlobal p k hp hk T hT hxT hRegular
  obtain ⟨v, hvt, hvT, hvSing⟩ := hEndpoint p k hp hk x hxlo hxπ hxroot
  let radii : Set ℝ := {r | 0 ≤ r ∧ Set.InjOn stiefelExp (tangentBall p k r) ∧
    ∀ u ∈ tangentBall p k r, ¬ singular u}
  have hmem : T ∈ radii := ⟨hT.le, hInj, hRegular⟩
  have hub (r : ℝ) (hr : r ∈ radii) : r ≤ T := by
    by_contra! h
    exact hr.2.2 v ⟨hvt, hvT.trans_lt h⟩ hvSing
  change sSup radii = T
  exact le_antisymm (csSup_le ⟨T, hmem⟩ hub)
    (le_csSup (show BddAbove radii from ⟨T, fun r hr => hub r hr⟩) hmem)

end OMA.R_arxiv_2403_03782_R1

import OMAReductions.R_arxiv_2403_03782_R1

/-!
# Spectral certificate for singular directions of the canonical Stiefel exponential

A singular frame differential supplies a nonzero vertical vector for the
left-translated group differential. We normalize its squared Frobenius norm
to two and diagonalize the real skew infinitesimal generator after
complexification. Unitary congruence transforms its adjoint action into
coordinate multipliers indexed by pairs of rotation frequencies. The
squared coordinates of the vertical vector give the required probability
weights. Orthogonality to the horizontal variation gives their cotangent
moment, while the vertical commutator block gives their second moment.
-/

section

namespace StiefelH2Dexp
open NormedSpace

section Algebra
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [NormedAlgebra ℚ B] [CompleteSpace B]

omit [NormedAlgebra ℚ B] in
private theorem exp_zero_deriv (S : B) :
    HasDerivAt (fun s : ℝ => exp (s • S)) S 0 := by
  simpa using hasDerivAt_exp_smul_const S (0 : ℝ)

omit [NormedAlgebra ℝ B] in
private theorem exp_conjugation (S X : B) :
    exp (exp S * X * exp (-S)) = exp S * exp X * exp (-S) := by
  let u : Bˣ := ⟨exp S, exp (-S),
    by rw [← exp_add_of_commute (Commute.refl S).neg_right]; simp,
    by rw [← exp_add_of_commute (Commute.refl S).neg_left]; simp⟩
  exact exp_units_conj u X

theorem hasDerivAt_exp_conjugate_direction (S X U : B) (h : Commute X U) :
    HasDerivAt (fun t : ℝ => exp (X + t • (U + (S*X-X*S))))
      (S * exp X + exp X * U - exp X * S) 0 := by
  let c (t : ℝ) := exp (t • S) * (X + t • U) * exp (t • (-S))
  have hc : HasDerivAt c (U + (S*X-X*S)) 0 := by
    have d := ((exp_zero_deriv S).mul ((hasDerivAt_const 0 X).add
      ((hasDerivAt_id (0:ℝ)).smul_const U))).mul (exp_zero_deriv (-S))
    convert d using 1
    · rfl
    · simp [Pi.mul_apply, Pi.add_apply, sub_eq_add_neg, add_comm, add_assoc]
  have hc0 : c 0 = X := by simp [c]
  have he := (exp_analytic (𝕂:=ℝ) X).differentiableAt.hasFDerivAt
  have hdc := he.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have hd : HasDerivAt (exp ∘ c) (S * exp X + exp X * U - exp X * S) 0 := by
    have d := (((exp_zero_deriv S).mul (hasDerivAt_const (0:ℝ) (exp X))).mul
      (exp_zero_deriv U)).mul (exp_zero_deriv (-S))
    convert d using 1
    · ext t
      change exp (exp (t • S) * (X + t • U) * exp (t • -S)) =
        exp (t • S) * exp X * exp (t • U) * exp (t • -S)
      rw [smul_neg, exp_conjugation, exp_add_of_commute (h.smul_right t)]
      simp only [mul_assoc]
    · simp [Pi.mul_apply, sub_eq_add_neg]
  have heq := hdc.unique hd
  have line : HasDerivAt (fun t : ℝ => X + t • (U + (S*X-X*S))) (U + (S*X-X*S)) 0 := by
    convert (hasDerivAt_const (0:ℝ) X).add
      ((hasDerivAt_id (0:ℝ)).smul_const (U + (S*X-X*S))) using 1 <;> first | rfl | simp
  rw [← heq]
  exact he.comp_hasDerivAt_of_eq 0 line (by simp)

end Algebra
end StiefelH2Dexp

end

section

namespace StiefelDifferential
open NormedSpace

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [NormedAlgebra ℚ B] [CompleteSpace B]

/-- The divided difference of the exponential on a commutator eigendirection. -/
theorem derivative_exp_eigen (A V : B) (z : ℂ) (hz : z ≠ 0)
    (hv : A*V - V*A = z • V) :
    HasDerivAt (fun t : ℝ => exp (A + t • V))
      (exp A * (((1 - Complex.exp (-z)) / z) • V)) 0 := by
  let S : B := -(z⁻¹ • V)
  have he : S*A - A*S = V := by
    dsimp [S]
    rw [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
    calc
      _ = z⁻¹ • (A*V - V*A) := by rw [smul_sub]; abel
      _ = V := by rw [hv, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have h := StiefelH2Dexp.hasDerivAt_exp_conjugate_direction S A 0 (Commute.zero_right _)
  rw [he, zero_add, mul_zero, add_zero] at h
  have hs : SemiconjBy V A (A + algebraMap ℂ B (-z)) := by
    change V * A = (A + algebraMap ℂ B (-z)) * V
    rw [add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, neg_smul]
    abel_nf at hv ⊢
    rw [← hv]
    abel
  have hd := hs.exp_right.eq
  rw [exp_add_of_commute (Algebra.commutes (-z) A).symm,
      ← algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc] at hd
  convert h using 1
  dsimp [S]
  rw [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, hd, smul_smul, mul_smul_comm]
  rw [div_eq_mul_inv, sub_mul, one_mul, sub_smul]
  rw [mul_comm (Complex.exp (-z)) z⁻¹]
  abel

/-- The removable value of the divided difference at zero. -/
theorem derivative_exp_commute (A V : B) (hAV : Commute A V) :
    HasDerivAt (fun t : ℝ => exp (A + t • V)) (exp A * V) 0 := by
  simpa using StiefelH2Dexp.hasDerivAt_exp_conjugate_direction 0 A V hAV


/-- The quotient multiplier has no poles before the ambient first conjugate time. -/
theorem exp_two_I_ne_one {x : ℝ} (hx : x ≠ 0) (hπ : |x| < Real.pi) :
    Complex.exp (2 * Complex.I * (x : ℂ)) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have he := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.mul_re] at he
  have hxp := abs_lt.mp hπ
  have hn0 : n ≠ 0 := by
    intro hn0
    subst n
    simp at he
    exact hx (by linarith)
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · have hneg' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right hneg' Real.pi_pos.le]
  · have hpos' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [mul_le_mul_of_nonneg_right hpos' Real.pi_pos.le]

/-- Exact even and odd parts of the inverse differential on a real frequency 2x. -/
theorem inverse_multiplier {x : ℝ} (hx : x ≠ 0) (hπ : |x| < Real.pi) :
    (2 * Complex.I * (x : ℂ)) / (1 - Complex.exp (-(2 * Complex.I * x))) =
      ((x * Real.cot x : ℝ) : ℂ) + Complex.I * x := by
  have he := exp_two_I_ne_one (x := -x) (neg_ne_zero.mpr hx) (by simpa using hπ)
  have hd : (1 : ℂ) - Complex.exp (2 * Complex.I * ↑(-x : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm he)
  have hc := Complex.cot_eq_exp_ratio (-(x : ℂ))
  have hneg (z : ℂ) : (-z).cot = -z.cot := by simp [Complex.cot_eq_cos_div_sin, div_neg]
  rw [hneg, ← Complex.ofReal_cot] at hc
  simp only [Complex.ofReal_neg] at hd
  rw [Complex.ofReal_mul]
  rw [show -(2 * Complex.I * (x : ℂ)) = 2 * Complex.I * -(x : ℂ) by ring]
  have hcot : ((Real.cot x : ℝ) : ℂ) =
      -((Complex.exp (2 * Complex.I * -(x : ℂ)) + 1) /
        (Complex.I * (1 - Complex.exp (2 * Complex.I * -(x : ℂ))))) := by
    linear_combination -hc
  rw [hcot]
  generalize heq : Complex.exp (2 * Complex.I * -(x : ℂ)) = E at hd ⊢
  field_simp [hd, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  ring

end StiefelDifferential

end

section

namespace StiefelCoordinates
open NormedSpace Matrix
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℂ

noncomputable def g (z : ℂ) : ℂ :=
  if z = 0 then 1 else (1 - Complex.exp (-z)) / z

noncomputable def leftDiff (A X : Mat ι) :=
  exp (-A) * (fderiv ℝ (exp : Mat ι → Mat ι) A) X

theorem leftDiff_eigen (A V : Mat ι) (z : ℂ) (hv : A*V - V*A = z • V) :
    leftDiff A V = g z • V := by
  have hl : HasDerivAt (fun t : ℝ => A + t • V) V 0 := by
    convert (hasDerivAt_const (0:ℝ) A).add ((hasDerivAt_id (0:ℝ)).smul_const V) using 1 <;> first | rfl | simp
  have he := (exp_analytic (𝕂:=ℝ) A).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hd : HasDerivAt (fun t : ℝ => exp (A + t • V)) (exp A * (g z • V)) 0 := by
    by_cases hz : z = 0
    · subst z
      have hc : Commute A V := sub_eq_zero.mp (by simpa using hv)
      simp [g]
      convert! StiefelDifferential.derivative_exp_commute A V hc using 1
    · simp only [g, if_neg hz]
      convert! StiefelDifferential.derivative_exp_eigen A V z hz hv using 1
  have hval := he.unique hd
  unfold leftDiff
  calc
    _ = exp (-A) * (exp A * (g z • V)) := by
      apply congrArg (fun m : Mat ι => exp (-A) * m)
      convert! hval using 1
    _ = _ := by rw [← mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left,
      neg_add_cancel, exp_zero, one_mul]

theorem g_ne_zero {x : ℝ} (hπ : |x| < Real.pi) :
    g (2 * Complex.I * (x : ℂ)) ≠ 0 := by
  by_cases hx : x = 0
  · simp [hx, g]
  have hz : (2 * Complex.I * (x : ℂ)) ≠ 0 := by simpa using hx
  rw [g, if_neg hz]
  apply div_ne_zero _ hz
  apply sub_ne_zero.mpr
  have hneg := StiefelDifferential.exp_two_I_ne_one (x := -x) (neg_ne_zero.mpr hx) (by simpa using hπ)
  simpa using hneg.symm

theorem inv_g_real_frequency {x : ℝ} (hπ : |x| < Real.pi) :
    (g (2 * Complex.I * (x : ℂ)))⁻¹ =
      ((if |x| = 0 then 1 else |x| * Real.cot |x| : ℝ) : ℂ) + Complex.I * x := by
  by_cases hx : x = 0
  · simp [hx,g]
  have hz : (2 * Complex.I * (x : ℂ)) ≠ 0 := by simpa using hx
  rw [g, if_neg hz, inv_div, if_neg (abs_ne_zero.mpr hx), StiefelDifferential.inverse_multiplier hx hπ]
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    simp [Real.cot_eq_cos_div_sin, div_neg]

private theorem diag_single (e : ι → ℂ) (i j : ι) (v : ℂ) :
    diagonal e * single i j v + single i j v * diagonal e = (e i + e j) • single i j v := by
  ext a b
  simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul, single_apply]
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h
    ring
  · ring

theorem transformed_leftDiff (A M P Q : Mat ι) (e : ι → ℂ)
    (hPQ : P*Q=1) (hQP : Q*P=1) (hA : A.transpose = -A)
    (he : Q*A = diagonal e*Q) (i j : ι) :
    (Q * leftDiff A M * Q.transpose) i j =
      g (e i + e j) * (Q * M * Q.transpose) i j := by
  let Y := Q*M*Q.transpose
  let B (i j : ι) := single i j (Y i j)
  let lift (W : Mat ι) := P*W*P.transpose
  have hQPt : P.transpose*Q.transpose=1 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQP
  have hPQt : Q.transpose*P.transpose=1 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hPQ
  have hAP : A*P=P*diagonal e := by
    calc
      _ = (P*Q)*A*P := by rw [hPQ,one_mul]
      _ = P*(Q*A)*P := by simp only [mul_assoc]
      _ = _ := by rw [he]; simp [mul_assoc,hQP]
  have hPtA : P.transpose*A = -(diagonal e * P.transpose) := by
    have h := congrArg Matrix.transpose hAP
    simpa [Matrix.transpose_mul, hA] using congrArg Neg.neg h
  have hEig (a b : ι) : A*lift (B a b) - lift (B a b)*A =
      (e a+e b) • lift (B a b) := by
    change A*(P*B a b*P.transpose) - (P*B a b*P.transpose)*A = _
    calc
      _ = ((A*P)*B a b)*P.transpose - P*(B a b)*(P.transpose*A) := by simp only [mul_assoc]
      _ = P*(diagonal e*B a b + B a b*diagonal e)*P.transpose := by
        rw [hAP,hPtA]; simp [Matrix.mul_add, Matrix.add_mul, mul_assoc]
      _ = _ := by rw [diag_single]; simp only [lift,B, Matrix.mul_smul, Matrix.smul_mul]
  have hdecomp : M = ∑ a, ∑ b, lift (B a b) := by
    calc
      M = lift Y := by simp [lift,Y,mul_assoc,← Matrix.mul_assoc P Q,hPQ,hPQt]
      _ = _ := by rw [Matrix.matrix_eq_sum_single Y]; simp only [lift, Matrix.mul_sum, Matrix.sum_mul]; rfl
  have hlinear : leftDiff A M = ∑ a, ∑ b, g (e a+e b) • lift (B a b) := by
    rw [hdecomp]
    simp only [leftDiff, map_sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => leftDiff_eigen A _ _ (hEig a b)
  have hundo (W : Mat ι) : Q*lift W*Q.transpose = W := by
    simp [lift, mul_assoc, ← Matrix.mul_assoc Q P, hQP, hQPt]
  rw [hlinear]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,hundo,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp [B, Matrix.single_apply, Y, ite_and]

end StiefelCoordinates

end

section

namespace StiefelKernel

open Matrix OMA.S_arxiv_2403_03782 NormedSpace
open scoped Matrix.Norms.Frobenius

variable {p k : ℕ}
abbrev Ambient (p k : ℕ) := Matrix (Fin p ⊕ Fin k) (Fin p ⊕ Fin k) ℝ

def lift (w : TangentCoords p k) : Ambient p k :=
  fromBlocks w.1 (-w.2.transpose) w.2 0

def vertical (C : Matrix (Fin k) (Fin k) ℝ) : Ambient p k :=
  fromBlocks 0 0 0 C

theorem lift_skew {v : TangentCoords p k} (hv : isTangent v) :
    (lift v).transpose = -lift v := by
  change v.1.transpose = -v.1 at hv
  simp [lift, fromBlocks_transpose, hv, fromBlocks_neg]

theorem lift_line (v w : TangentCoords p k) (s : ℝ) :
    lift (v + s • w) = lift v + s • lift w := by
  ext (i | i) (j | j) <;> simp [lift, add_comm]

theorem lift_injective : Function.Injective (@lift p k) := by
  intro v w h
  apply Prod.ext
  · exact congrArg Matrix.toBlocks₁₁ h
  · exact congrArg Matrix.toBlocks₂₁ h

theorem frame_column (Z : Ambient p k) (i : Fin p ⊕ Fin k) (j : Fin p) :
    (Z * standardFrame p k) i j = Z i (.inl j) := by
  classical
  simp [Matrix.mul_apply, standardFrame]

theorem skew_annihilates_frame_iff (Z : Ambient p k) (hZ : Z.transpose = -Z) :
    Z * standardFrame p k = 0 ↔
    ∃ C : Matrix (Fin k) (Fin k) ℝ, C.transpose = -C ∧ Z = vertical C := by
  constructor
  · intro he
    have hcol (i) (j) : Z i (.inl j) = 0 := by
      simpa [frame_column] using congrArg (fun M : Frame p k => M i j) he
    have hsym (i j) : Z j i = - Z i j := congrArg (fun M : Ambient p k => M i j) hZ
    refine ⟨Z.toBlocks₂₂, ?_, ?_⟩
    · ext i j
      exact hsym (.inr i) (.inr j)
    · ext (i|i) (j|j)
      · exact hcol (.inl i) j
      · simpa [vertical, hcol (.inr j) i] using hsym (.inr j) (.inl i)
      · exact hcol (.inr i) j
      · rfl
  · rintro ⟨C, _, rfl⟩
    ext (i|i) j <;> simp [frame_column, vertical]

private noncomputable def frameMap (p k : ℕ) : Ambient p k →L[ℝ] Frame p k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => Z * standardFrame p k
      map_add' := fun X Y => Matrix.add_mul X Y _
      map_smul' := fun t X => Matrix.smul_mul t X _ }

private noncomputable def transpMap (p k : ℕ) : Ambient p k →L[ℝ] Ambient p k :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem exp_orthogonal (X : Ambient p k) (hX : X.transpose = -X) :
    (exp X).transpose * exp X = 1 := by
  rw [← Matrix.exp_transpose, hX, ← Matrix.exp_add_of_commute (-X) X (Commute.refl X).neg_left]
  simp

noncomputable def leftDexp (X H : Ambient p k) : Ambient p k :=
  (exp X).transpose * (fderiv ℝ exp X) H

private theorem exp_line_derivative (X H : Ambient p k) :
    HasDerivAt (fun t : ℝ => exp (X + t • H)) ((fderiv ℝ exp X) H) 0 := by
  have hline : HasDerivAt (fun t : ℝ => X + t • H) H 0 := by
    have general {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
        HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
      convert (hasDerivAt_const (0:ℝ) a).add ((hasDerivAt_id (0:ℝ)).smul_const b)
        using 1 <;> first | rfl | simp
    exact general X H
  exact (exp_analytic (𝕂:=ℝ) X).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)

theorem leftDexp_skew (X H : Ambient p k) (hX : X.transpose = -X) (hH : H.transpose = -H) :
    (leftDexp X H).transpose = -leftDexp X H := by
  let G (t : ℝ) := exp (X + t • H)
  let D := (fderiv ℝ exp X) H
  have hd : HasDerivAt G D 0 := exp_line_derivative X H
  have tr := (transpMap p k).hasFDerivAt.comp_hasDerivAt 0 hd
  have htr : HasDerivAt (fun t => (G t).transpose) D.transpose 0 := tr
  have hp := htr.mul hd
  have heq : (fun t : ℝ => (G t).transpose * G t) = fun _ => 1 := by
    ext1 t
    exact exp_orthogonal _ (by simp [Matrix.transpose_add, hX, hH, smul_neg, add_comm])
  have hone : HasDerivAt (fun t : ℝ => (G t).transpose * G t) 0 0 :=
    heq ▸ hasDerivAt_const 0 _
  have hsum := hp.unique hone
  have hg0 : G 0 = exp X := by simp [G]
  change D.transpose * G 0 + (G 0).transpose * D = 0 at hsum
  rw [hg0] at hsum
  simpa [leftDexp, D] using eq_neg_of_add_eq_zero_left hsum

/-- Singularity of the exact source exponential produces a nonzero horizontal
direction whose left-translated group derivative is a vertical skew block.
Only injectivity at zero of the ambient derivative on skew directions is assumed. -/
theorem singular_vertical_certificate (v : TangentCoords p k) (hv : isTangent v)
    (hsing : singular v)
    (hinj : ∀ H : Ambient p k, H.transpose = -H →
      (fderiv ℝ exp (lift v)) H = 0 → H = 0) :
    ∃ (w : TangentCoords p k) (C : Matrix (Fin k) (Fin k) ℝ),
      isTangent w ∧ w ≠ 0 ∧ C.transpose = -C ∧ C ≠ 0 ∧
      leftDexp (lift v) (lift w) = vertical C := by
  obtain ⟨w, hw, hwn, hd⟩ := hsing
  let X := lift v
  let H := lift w
  let D := (fderiv ℝ exp X) H
  have hX : X.transpose = -X := lift_skew hv
  have hH : H.transpose = -H := lift_skew hw
  have he := (frameMap p k).hasFDerivAt.comp_hasDerivAt 0 (exp_line_derivative X H)
  change HasDerivAt (fun t : ℝ => exp (X + t • H) * standardFrame p k)
    (D * standardFrame p k) 0 at he
  have hproject : HasDerivAt (fun t : ℝ => stiefelExp (v + t • w))
      (D * standardFrame p k) 0 := by
    have hfun : (fun t : ℝ => stiefelExp (v + t • w)) =
        (fun t : ℝ => exp (X + t • H) * standardFrame p k) := by
      funext t
      change exp (lift (v + t • w)) * standardFrame p k = exp (X + t • H) * standardFrame p k
      rw [lift_line]
    rw [hfun]
    exact he
  have hD : D * standardFrame p k = 0 := hproject.unique hd
  have hframe : leftDexp X H * standardFrame p k = 0 := by
    change ((exp X).transpose * D) * standardFrame p k = 0
    rw [Matrix.mul_assoc, hD, Matrix.mul_zero]
  obtain ⟨C,hC,hV⟩ := (skew_annihilates_frame_iff _ (leftDexp_skew _ _ hX hH)).1 hframe
  refine ⟨w,C,hw,hwn,hC,?_,hV⟩
  intro heC
  have hleft : (exp X).transpose * D = 0 := by
    simpa [heC, vertical, leftDexp, D] using hV
  have horth : exp X * (exp X).transpose = 1 := by
    rw [← Matrix.exp_transpose, hX,
      ← Matrix.exp_add_of_commute X (-X) (Commute.refl X).neg_right]
    simp
  have hz : D = 0 := by
    have z := congrArg (fun M : Ambient p k => exp X * M) hleft
    simpa only [← Matrix.mul_assoc, horth, Matrix.one_mul, Matrix.mul_zero] using z
  apply hwn
  apply lift_injective
  change H = lift (0 : TangentCoords p k)
  simpa [lift] using hinj H hH hz

private theorem matrix_zero_of_sum_squares_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : (∑ i, ∑ j, A i j ^ 2) = 0) : A = 0 := by
  have hrow (i : Fin m) := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg (A a b)))).1 hA i (Finset.mem_univ i)
  ext i j
  have hval := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => sq_nonneg (A i a))).1 (hrow i) j (Finset.mem_univ j)
  simpa using hval

theorem speed_eq_zero_iff (v : TangentCoords p k) : speed v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h₁ : (0:ℝ) ≤ ∑ i, ∑ j, v.1 i j ^ 2 := by positivity
    have h₂ : (0:ℝ) ≤ ∑ i, ∑ j, v.2 i j ^ 2 := by positivity
    have he : 0 ≤ (∑ i, ∑ j, v.1 i j ^ 2) / 2 + ∑ i, ∑ j, v.2 i j ^ 2 := by linarith
    have hz := (Real.sqrt_eq_zero he).1 h
    exact Prod.ext (matrix_zero_of_sum_squares_eq_zero _ (by linarith))
      (matrix_zero_of_sum_squares_eq_zero _ (by linarith))
  · rintro rfl
    simp [speed]

/-- The exact Stiefel differential has no kernel at the origin. -/
theorem not_singular_zero (p k : ℕ) : ¬ singular (0 : TangentCoords p k) := by
  intro h
  have h0 : lift (0 : TangentCoords p k) = 0 := by simp [lift]
  have hf : fderiv ℝ exp (0 : Ambient p k) = 1 :=
    (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Ambient p k)).fderiv
  have hinj (H : Ambient p k) (_ : H.transpose = -H)
      (hh : (fderiv ℝ exp (lift (0 : TangentCoords p k))) H = 0) : H = 0 := by
    simpa [h0, hf] using hh
  obtain ⟨w, C, _, _, _, hc, hw⟩ := singular_vertical_certificate 0
    (by simp [isTangent]) h hinj
  have he : lift w = vertical C := by simpa [leftDexp, h0, hf] using hw
  exact hc (congrArg Matrix.toBlocks₂₂ he).symm

theorem singular_speed_pos (v : TangentCoords p k) (hs : singular v) : 0 < speed v := by
  apply lt_of_le_of_ne (Real.sqrt_nonneg _)
  intro h
  obtain rfl := (speed_eq_zero_iff v).1 h.symm
  exact not_singular_zero p k hs

theorem lift_smul (r : ℝ) (v : TangentCoords p k) : lift (r • v) = r • lift v := by
  simpa [lift] using lift_line (0 : TangentCoords p k) v r

/-- The normalized vertical block has canonical squared norm one. Scaling
preserves both the differential equation and tangency of the witness. -/
theorem singular_normalized_certificate (v : TangentCoords p k) (hv : isTangent v)
    (hsing : singular v)
    (hinj : ∀ H : Ambient p k, H.transpose = -H →
      (fderiv ℝ exp (lift v)) H = 0 → H = 0) :
    0 < speed v ∧
    ∃ (w : TangentCoords p k) (C : Matrix (Fin k) (Fin k) ℝ),
      isTangent w ∧ w ≠ 0 ∧ C.transpose = -C ∧ (∑ i, ∑ j, C i j ^ 2) = 2 ∧
      leftDexp (lift v) (lift w) = vertical C := by
  obtain ⟨w,C,hw,hnw,hsk,hC,he⟩ := singular_vertical_certificate v hv hsing hinj
  let N := ∑ i, ∑ j, C i j ^ 2
  have hN : 0 < N := lt_of_le_of_ne (by dsimp [N]; positivity)
    (fun hz => hC (matrix_zero_of_sum_squares_eq_zero _ hz.symm))
  let r := Real.sqrt (2 / N)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrsq : r ^ 2 * N = 2 := by
    rw [show r ^ 2 = 2 / N from Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hN.ne'
  refine ⟨singular_speed_pos v hsing, r • w, r • C, ?_, ?_, ?_, ?_, ?_⟩
  · change (r • w.1).transpose = -(r • w.1)
    change w.1.transpose = -w.1 at hw
    simp [Matrix.transpose_smul,hw]
  · exact smul_ne_zero hr.ne' hnw
  · simp [Matrix.transpose_smul,hsk]
  · simpa only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum] using hrsq
  · rw [lift_smul]
    change (exp (lift v)).transpose * (fderiv ℝ exp (lift v)) (r • lift w) = _
    rw [map_smul, Matrix.mul_smul]
    change r • leftDexp (lift v) (lift w) = _
    rw [he]
    simp [vertical, Matrix.fromBlocks_smul]

/-- The horizontal-vertical pairing vanishes before any spectral theory. -/
theorem lift_vertical_pairing (w : TangentCoords p k) (C : Matrix (Fin k) (Fin k) ℝ) :
    (∑ i, ∑ j, lift w i j * vertical C i j) / 2 = 0 := by
  simp [Fintype.sum_sum_type, lift, vertical]

end StiefelKernel

end

section

/-! Frequencies of the induced action of a skew matrix on alternating tensors. -/

open scoped BigOperators Matrix

namespace StiefelSupport

variable {ι β κ : Type*}

/-- The alternating tensor as a skew matrix. Transpose is bilinear, not Hermitian. -/
def wedge (u v : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec u v - Matrix.vecMulVec v u

theorem wedge_transpose (u v : ι → ℂ) : (wedge u v).transpose = -wedge u v := by
  ext i j
  simp [wedge, Matrix.vecMulVec, mul_comm]

/-- `ad A` on the alternating square is the sum of the two actions on its factors. -/
theorem commutator_wedge [Fintype ι] (A : Matrix ι ι ℂ) (hA : A.transpose = -A)
    (u v : ι → ℂ) : A * wedge u v - wedge u v * A = wedge (A *ᵥ u) v + wedge u (A *ᵥ v) := by
  have hrow (x : ι → ℂ) : x ᵥ* A = -(A *ᵥ x) := by
    rw [← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec]
  simp only [wedge, mul_sub, sub_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    hrow, Matrix.vecMulVec_neg]
  abel

theorem commutator_wedge_eigenvectors [Fintype ι] (A : Matrix ι ι ℂ) (hA : A.transpose = -A)
    (u v : ι → ℂ) (a b : ℂ) (hu : A *ᵥ u = a • u) (hv : A *ᵥ v = b • v) :
    A * wedge u v - wedge u v * A = (a + b) • wedge u v := by
  rw [commutator_wedge A hA, hu, hv]
  simp only [wedge, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_sub, add_smul]
  abel

/-- An eigenbasis of a real skew matrix has two directions per rotation plane,
with opposite signed frequencies, and any number of independent zero axes. -/
abbrev Direction (β κ : Type*) := (β × Bool) ⊕ κ

def signedFrequency (freq : β → ℝ) : Direction β κ → ℝ
  | .inl (j, true) => freq j
  | .inl (j, false) => -freq j
  | .inr _ => 0

private theorem pair_energy [Fintype β] (freq : β → ℝ) (h : ∑ i, freq i ^ 2 = 1)
    {i j : β} (hne : i ≠ j) : freq i ^ 2 + freq j ^ 2 ≤ 1 := by
  classical
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := {i,j}) (t := Finset.univ)
    (f := fun a => freq a ^ 2) (Finset.subset_univ _) (fun a _ _ => sq_nonneg (freq a))
  simpa [hne, h] using hle

private theorem single_energy [Fintype β] (freq : β → ℝ) (h : ∑ i, freq i ^ 2 = 1)
    (i : β) : freq i ^ 2 ≤ 1 := by
  simpa [h] using Finset.single_le_sum (s := Finset.univ) (f := fun a => freq a ^ 2)
    (fun a _ => sq_nonneg (freq a)) (Finset.mem_univ i)

/-- Distinct complex directions from one plane cancel; those from different
planes consume the sum of two different terms in the unit energy budget. -/
theorem distinct_frequency_sum_sq_le_two [Fintype β] (freq : β → ℝ)
    (h : ∑ i, freq i ^ 2 = 1) (i j : Direction β κ) (hne : i ≠ j) :
    (signedFrequency freq i + signedFrequency freq j) ^ 2 ≤ 2 := by
  rcases i with ⟨i, si⟩ | i <;> rcases j with ⟨j, sj⟩ | j
  · by_cases hij : i = j
    · subst j
      cases si <;> cases sj <;> simp_all [signedFrequency]
    · have hpair := pair_energy freq h hij
      cases si <;> cases sj <;> simp only [signedFrequency] <;>
        nlinarith [sq_nonneg (freq i + freq j), sq_nonneg (freq i - freq j)]
  · have hi := single_energy freq h i
    cases si <;> simp only [signedFrequency] <;> nlinarith
  · have hj := single_energy freq h j
    cases sj <;> simp only [signedFrequency] <;> nlinarith
  · norm_num [signedFrequency]

theorem distinct_frequency_sum_abs_le_sqrt_two [Fintype β] (freq : β → ℝ)
    (h : ∑ i, freq i ^ 2 = 1) (i j : Direction β κ) (hne : i ≠ j) :
    |signedFrequency freq i + signedFrequency freq j| ≤ Real.sqrt 2 := by
  exact (Real.le_sqrt (abs_nonneg _) (by norm_num)).2
    (by simpa [sq_abs] using distinct_frequency_sum_sq_le_two freq h i j hne)

/-- In arbitrary complex eigen-coordinates for `A`, every eigenvalue of its
commutator action on skew matrices is the sum of two *distinct* coordinate
eigenvalues. This direction also covers eigenvectors that are not simple wedges. -/
theorem commutator_eigenvalue_is_pair {ν : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] (A W : Matrix ι ι ℂ)
    (hA : A.transpose = -A) (hW : W.transpose = -W) (hW0 : W ≠ 0)
    (Q : Matrix ν ι ℂ) (P : Matrix ι ν ℂ) (hPQ : P * Q = 1)
    (e : ν → ℂ) (hQ : Q * A = Matrix.diagonal e * Q)
    (μ : ℂ) (heigen : A * W - W * A = μ • W) :
    ∃ i j : ν, i ≠ j ∧ μ = e i + e j := by
  let X := Q * W * Q.transpose
  have hQT : Q.transpose * P.transpose = 1 := by
    rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  have hrecover : P * X * P.transpose = W := by
    calc
      _ = ((P * Q) * W) * (Q.transpose * P.transpose) := by simp [X, Matrix.mul_assoc]
      _ = W := by rw [hPQ, hQT, one_mul, mul_one]
  have hX0 : X ≠ 0 := by
    intro hzero
    exact hW0 (by simpa [hzero] using hrecover.symm)
  have hX : X.transpose = -X := by simp [X, Matrix.transpose_mul, hW, Matrix.mul_assoc]
  have hQt : Q.transpose * Matrix.diagonal e = -(A * Q.transpose) := by
    simpa only [Matrix.transpose_mul, hA, Matrix.neg_mul, Matrix.diagonal_transpose] using
      (congrArg Matrix.transpose hQ).symm
  have hleft : Matrix.diagonal e * X = Q * (A * W) * Q.transpose := by
    calc
      _ = ((Matrix.diagonal e * Q) * W) * Q.transpose := by simp [X, Matrix.mul_assoc]
      _ = _ := by rw [← hQ]; simp [Matrix.mul_assoc]
  have hright : X * Matrix.diagonal e = -(Q * (W * A) * Q.transpose) := by
    calc
      _ = Q * (W * (Q.transpose * Matrix.diagonal e)) := by simp [X, Matrix.mul_assoc]
      _ = _ := by rw [hQt]; simp [Matrix.mul_assoc]
  have hdiag : Matrix.diagonal e * X + X * Matrix.diagonal e = μ • X := by
    rw [hleft, hright, ← sub_eq_add_neg, ← Matrix.sub_mul, ← Matrix.mul_sub, heigen]
    simp only [X, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact hX0 (by ext i j; exact h i j)
  have hd : i ≠ j := by
    rintro rfl
    have hh := congrArg (fun M : Matrix ν ν ℂ => M i i) hX
    change X i i = -X i i at hh
    apply hij
    linear_combination (1 / 2 : ℂ) * hh
  refine ⟨i, j, hd, ?_⟩
  have hh := congrArg (fun M : Matrix ν ν ℂ => M i j) hdiag
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul] at hh
  have hprod : (μ - (e i + e j)) * X i j = 0 := by linear_combination -hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hij)

/-- In signed rotation coordinates for a unit skew matrix, every frequency of
its commutator action on the whole space of skew matrices is bounded by `√2`. -/
theorem commutator_frequency_bound [Fintype ι] [Fintype β] [Fintype κ]
    [DecidableEq ι] [DecidableEq β] [DecidableEq κ]
    (A W : Matrix ι ι ℂ) (hA : A.transpose = -A) (hW : W.transpose = -W) (hW0 : W ≠ 0)
    (freq : β → ℝ) (hunit : ∑ j, freq j ^ 2 = 1)
    (Q : Matrix (Direction β κ) ι ℂ) (P : Matrix ι (Direction β κ) ℂ) (hPQ : P * Q = 1)
    (hQ : Q * A = (Matrix.diagonal fun d => (signedFrequency freq d : ℂ) * Complex.I) * Q)
    (μ : ℝ) (heigen : A * W - W * A = ((μ : ℂ) * Complex.I) • W) :
    |μ| ≤ Real.sqrt 2 := by
  obtain ⟨i, j, hij, heq⟩ := commutator_eigenvalue_is_pair A W hA hW hW0 Q P hPQ _ hQ _ heigen
  have hm : μ = signedFrequency freq i + signedFrequency freq j := by
    simpa using congrArg Complex.im heq
  rw [hm]
  exact distinct_frequency_sum_abs_le_sqrt_two freq hunit i j hij

/-- Equality of the positive and negative half-energies, together with total
energy two, bounds the sum of any distinct pair of real eigenvalues. -/
private theorem pair_bound_of_balanced_energy [Fintype ι] (e : ι → ℝ)
    (hbal : (∑ k, (max (e k) 0) ^ 2) = ∑ k, (max (-e k) 0) ^ 2)
    (htot : ∑ k, e k ^ 2 = 2) {i j : ι} (hne : i ≠ j) : |e i + e j| ≤ Real.sqrt 2 := by
  have hsplit : (∑ k, (max (e k) 0) ^ 2) + (∑ k, (max (-e k) 0) ^ 2) = 2 := by
    rw [← Finset.sum_add_distrib, ← htot]
    apply Finset.sum_congr rfl
    intro k _
    rcases le_total (e k) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  have hpart (f : ι → ℝ) (h : ∑ k, (max (f k) 0) ^ 2 = 1) : f i + f j ≤ Real.sqrt 2 := by
    have hp := pair_energy (fun k => max (f k) 0) h hne
    have hsum : f i + f j ≤ max (f i) 0 + max (f j) 0 := add_le_add (le_max_left ..) (le_max_left ..)
    refine hsum.trans ((Real.le_sqrt (by positivity) (by norm_num)).2 ?_)
    nlinarith [sq_nonneg (max (f i) 0 - max (f j) 0)]
  apply abs_le.mpr
  refine ⟨?_, hpart e (by linarith)⟩
  have h := hpart (fun k => -e k) (by simpa using (show (∑ k, (max (-e k) 0) ^ 2) = 1 by linarith))
  linarith

private theorem diagonal_roots [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    (Matrix.diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private theorem similar_charpoly [Fintype ι] [DecidableEq ι]
    (P D Q : Matrix ι ι ℂ) (hQP : Q * P = 1) : (P * D * Q).charpoly = D.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, one_mul]

theorem diagonal_balanced [Fintype ι] [DecidableEq ι]
    (H P Q : Matrix ι ι ℂ) (hH : H.transpose = -H) (hQP : Q * P = 1) (e : ι → ℝ)
    (hD : H = P * Matrix.diagonal (fun k => (e k : ℂ)) * Q) :
    (∑ k, (max (e k) 0) ^ 2) = ∑ k, (max (-e k) 0) ^ 2 := by
  let D := Matrix.diagonal fun k => (e k : ℂ)
  have hneg : H.charpoly = (-H).charpoly := by rw [← hH, Matrix.charpoly_transpose]
  have hchar : D.charpoly = (-D).charpoly := by
    calc
      D.charpoly = H.charpoly := by rw [hD, similar_charpoly P D Q hQP]
      _ = (-H).charpoly := hneg
      _ = (P * (-D) * Q).charpoly := by rw [hD, Matrix.mul_neg, Matrix.neg_mul]
      _ = _ := similar_charpoly P (-D) Q hQP
  have hroots := congrArg Polynomial.roots hchar
  change (Matrix.diagonal fun k => (e k : ℂ)).charpoly.roots =
    (-(Matrix.diagonal fun k => (e k : ℂ))).charpoly.roots at hroots
  rw [Matrix.diagonal_neg, diagonal_roots, diagonal_roots] at hroots
  have h := congrArg (fun m : Multiset ℂ => (m.map (fun z => max z.re 0 ^ 2)).sum) hroots
  simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, Complex.neg_re,
    Finset.sum] using h

theorem diagonal_energy [Fintype ι] [DecidableEq ι]
    (H P Q : Matrix ι ι ℂ) (hQP : Q * P = 1) (e : ι → ℝ)
    (hD : H = P * Matrix.diagonal (fun k => (e k : ℂ)) * Q) (ht : (H * H).trace = 2) :
    ∑ k, e k ^ 2 = 2 := by
  let D := Matrix.diagonal fun k => (e k : ℂ)
  have hsq : H * H = P * (D * D) * Q := by
    rw [hD]
    change (P * D * Q) * (P * D * Q) = _
    calc
      _ = P * D * (Q * P) * D * Q := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hQP, mul_one]; simp [Matrix.mul_assoc]
  have htrace : (D * D).trace = 2 := by
    rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, one_mul] at ht
    exact ht
  have h : (∑ k, (e k : ℂ) ^ 2) = 2 := by
    simpa [D, Matrix.diagonal_mul_diagonal, sq] using htrace
  exact_mod_cast h

/-- Applying the Hermitian spectral theorem removes the need to supply a
rotation decomposition. For a Hermitian *and* transpose-skew matrix, the
eigenvalue multiset is invariant under negation, even with repeated roots. -/
theorem hermitian_skew_commutator_support [Fintype ι] [DecidableEq ι]
    (H W : Matrix ι ι ℂ) (hherm : H.IsHermitian) (hsk : H.transpose = -H)
    (ht : (H * H).trace = 2) (hW : W.transpose = -W) (hW0 : W ≠ 0)
    (μ : ℂ) (heigen : H * W - W * H = μ • W) :
    μ.im = 0 ∧ |μ.re| ≤ Real.sqrt 2 := by
  let P : Matrix ι ι ℂ := hherm.eigenvectorUnitary
  let Q : Matrix ι ι ℂ := (star hherm.eigenvectorUnitary : unitary (Matrix ι ι ℂ))
  let e := hherm.eigenvalues
  let D := Matrix.diagonal fun k => (e k : ℂ)
  have hPQ : P * Q = 1 := Unitary.coe_mul_star_self _
  have hQP : Q * P = 1 := Unitary.coe_star_mul_self _
  have hD : H = P * D * Q := hherm.spectral_theorem
  have hQ : Q * H = D * Q := by rw [hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, one_mul]
  obtain ⟨i, j, hij, hμ⟩ := commutator_eigenvalue_is_pair H W hsk hW hW0 Q P hPQ
    (fun k => (e k : ℂ)) hQ μ heigen
  rw [hμ]
  refine ⟨by simp, ?_⟩
  simp only [Complex.add_re, Complex.ofReal_re]
  exact pair_bound_of_balanced_energy e (diagonal_balanced H P Q hsk hQP e hD)
    (diagonal_energy H P Q hQP e hD ht) hij

/-- Complexification is entrywise. -/
def complexify (A : Matrix ι ι ℝ) : Matrix ι ι ℂ := A.map Complex.ofReal

theorem real_unit_twist [Fintype ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) (hnorm : (∑ i, ∑ j, A i j ^ 2) / 2 = 1) :
    let H := Complex.I • complexify A
    H.IsHermitian ∧ H.transpose = -H ∧ (H * H).trace = 2 := by
  let H := Complex.I • complexify A
  have hentry (i j : ι) : A j i = -A i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hA
  have hHerm : H.IsHermitian := by
    apply Matrix.IsHermitian.ext_iff.mpr
    intro i j
    simp [H, complexify, hentry i j, mul_comm]
  have hsk : H.transpose = -H := by
    ext i j
    simp [H, complexify, hentry i j]
  have htrace : (H * H).trace = 2 := by
    have hreal : (∑ i, ∑ j, A i j ^ 2) = 2 := by linarith
    calc
      _ = ∑ i, ∑ j, (A i j : ℂ) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [H, complexify, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hentry i j,
          Complex.ofReal_neg]
        linear_combination -(A i j : ℂ)^2 * Complex.I_sq
      _ = _ := by exact_mod_cast hreal
  exact ⟨hHerm, hsk, htrace⟩

/-- A unitary diagonalizer and the required two-direction energy bound in one basis. -/
theorem unit_skew_diagonalization [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) (hnorm : (∑ i, ∑ j, A i j ^ 2) / 2 = 1) :
    ∃ (P : unitary (Matrix ι ι ℂ)) (e : ι → ℝ),
      (star (P : Matrix ι ι ℂ)) * complexify A =
        (Matrix.diagonal fun i => (e i : ℂ) * Complex.I) * (star (P : Matrix ι ι ℂ)) ∧
      ∀ i j, i ≠ j → |e i + e j| ≤ Real.sqrt 2 := by
  let H := Complex.I • complexify A
  obtain ⟨hHerm, hsk, ht⟩ := real_unit_twist A hA hnorm
  let U := hHerm.eigenvectorUnitary
  let P : Matrix ι ι ℂ := U
  let Q := star P
  let d := hHerm.eigenvalues
  let D := Matrix.diagonal fun i => (d i : ℂ)
  have hQP : Q * P = 1 := Unitary.coe_star_mul_self U
  have hD : H = P * D * Q := hHerm.spectral_theorem
  have hQ : Q * H = D * Q := by rw [hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, one_mul]
  refine ⟨U, fun i => -d i, ?_, ?_⟩
  · have hAc : complexify A = (-Complex.I) • H := by simp [H, smul_smul]
    have hdiag : (-Complex.I) • D = Matrix.diagonal (fun i => ((-d i : ℝ) : ℂ) * Complex.I) := by
      rw [show D = Matrix.diagonal (fun i => (d i : ℂ)) from rfl, ← Matrix.diagonal_smul]
      congr 1
      funext i
      simp [mul_comm]
    change Q * complexify A = _ * Q
    rw [hAc, Matrix.mul_smul, hQ, ← Matrix.smul_mul, hdiag]
  · intro i j hij
    have h := pair_bound_of_balanced_energy d (diagonal_balanced H P Q hsk hQP d hD)
      (diagonal_energy H P Q hQP d hD ht) hij
    simpa only [← neg_add, abs_neg] using h

/-- The frequency bound from a real unit skew matrix alone. No diagonalizing
basis, sign pairing, or prior bound on adjoint frequencies is an assumption. -/
theorem real_skew_commutator_eigenvalue_support [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) (hnorm : (∑ i, ∑ j, A i j ^ 2) / 2 = 1)
    (W : Matrix ι ι ℂ) (hW : W.transpose = -W) (hW0 : W ≠ 0)
    (μ : ℂ) (heigen : complexify A * W - W * complexify A = μ • W) :
    μ.re = 0 ∧ |μ.im| ≤ Real.sqrt 2 := by
  let H := Complex.I • complexify A
  obtain ⟨hHerm, hsk, htrace⟩ := real_unit_twist A hA hnorm
  have hcomm : H * W - W * H = (Complex.I * μ) • W := by
    dsimp only [H]
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, heigen, smul_smul]
  simpa using hermitian_skew_commutator_support H W hHerm hsk htrace hW hW0 (Complex.I * μ) hcomm

/-- The same estimate for a frequency parameter already written on the imaginary axis. -/
theorem real_skew_commutator_frequency_bound [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) (hnorm : (∑ i, ∑ j, A i j ^ 2) / 2 = 1)
    (W : Matrix ι ι ℂ) (hW : W.transpose = -W) (hW0 : W ≠ 0)
    (μ : ℝ) (heigen : complexify A * W - W * complexify A = ((μ : ℂ) * Complex.I) • W) :
    |μ| ≤ Real.sqrt 2 := by
  simpa using (real_skew_commutator_eigenvalue_support A hA hnorm W hW hW0 _ heigen).2

end StiefelSupport

end

section

namespace StiefelAssembly
open Matrix NormedSpace StiefelKernel StiefelSupport OMA.S_arxiv_2403_03782
open scoped Matrix.Norms.Frobenius

variable {p k : ℕ}

theorem lift_energy (v : TangentCoords p k) :
    (∑ i, ∑ j, lift v i j ^ 2) = 2 * speed v ^ 2 := by
  have hn : 0 ≤ (∑ i, ∑ j, v.1 i j ^ 2) / 2 + ∑ i, ∑ j, v.2 i j ^ 2 := by positivity
  rw [speed, Real.sq_sqrt hn]
  simp [Fintype.sum_sum_type, lift, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun (i : Fin p) (j : Fin k) => v.2 j i ^ 2)]
  ring

theorem scaled_diagonalization (v : TangentCoords p k) (hv : isTangent v)
    (ht : 0 < speed v) :
    ∃ (P : Matrix.unitaryGroup (Fin p ⊕ Fin k) ℂ) (a : (Fin p ⊕ Fin k) → ℝ),
      (star (P : Matrix _ _ ℂ)) * complexify (lift v) =
      (diagonal fun i => ((speed v * a i : ℝ) : ℂ) * Complex.I) *
        (star (P : Matrix _ _ ℂ)) ∧
      ∀ i j, i ≠ j → |a i + a j| ≤ Real.sqrt 2 := by
  let X := lift v
  let t := speed v
  let U := t⁻¹ • X
  have hX : X.transpose = -X := lift_skew hv
  have hU : U.transpose = -U := by simp [U, Matrix.transpose_smul, hX]
  have hu : (∑ i, ∑ j, U i j ^ 2) / 2 = 1 := by
    simp only [U, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, X, lift_energy]
    dsimp only [t]
    field_simp [ht.ne']
  obtain ⟨P,a,hd,ha⟩ := unit_skew_diagonalization U hU hu
  refine ⟨P,a,?_,ha⟩
  have hXU : X = t • U := by simp [U, smul_smul, ht.ne', t]
  have hCX : complexify X = (t : ℂ) • complexify U := by
    conv_lhs => rw [hXU]
    ext i j
    simp [complexify]
  have hds : (t : ℂ) • (diagonal fun i => (a i : ℂ) * Complex.I) =
      diagonal fun i => ((t * a i : ℝ) : ℂ) * Complex.I := by
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    simp [mul_assoc]
  change star (P : Matrix _ _ ℂ) * complexify X = _
  rw [hCX, Matrix.mul_smul, hd, ← Matrix.smul_mul, hds]

end StiefelAssembly

end

section

/-! Parseval weights and their first multiplier and second frequency moments. -/

open scoped BigOperators InnerProductSpace Matrix ComplexConjugate

namespace StiefelMeasure

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Normalized squared coordinates in any finite index set. -/
noncomputable def weight (v : ι → ℂ) (energy : ℝ) (i : ι) : ℝ := ‖v i‖ ^ 2 / energy

private theorem real_pairing (v a : ℂ) : (conj v * (a * v)).re = ‖v‖ ^ 2 * a.re := by
  rw [show conj v * (a * v) = (Complex.normSq v : ℂ) * a by
    rw [Complex.normSq_eq_conj_mul_self]; ring]
  rw [Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]

/-- The finite coordinate identities before invoking any specific orthonormal basis. -/
theorem coordinate_measure (v w jv : ι → ℂ) (freq : ι → ℝ) (m : ι → ℂ)
    (energy jenergy : ℝ) (henergy : 0 < energy)
    (hnorm : ∑ i, ‖v i‖ ^ 2 = energy) (hjnorm : ∑ i, ‖jv i‖ ^ 2 = jenergy)
    (horth : (∑ i, conj (v i) * w i).re = 0)
    (hJ : ∀ i, jv i = ((freq i : ℂ) * Complex.I) * v i)
    (hW : ∀ i, w i = m i * v i) :
    (∀ i, 0 ≤ weight v energy i) ∧ (∑ i, weight v energy i) = 1 ∧
      (∑ i, weight v energy i * (m i).re) = 0 ∧
      (∑ i, weight v energy i * freq i ^ 2) = jenergy / energy := by
  have hreal : ∑ i, ‖v i‖ ^ 2 * (m i).re = 0 := by
    simpa only [Complex.re_sum, hW, real_pairing] using horth
  have hmoment : ∑ i, ‖v i‖ ^ 2 * freq i ^ 2 = jenergy := by
    rw [← hjnorm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hJ i]
    simp [Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have normalized (f : ι → ℝ) : (∑ i, weight v energy i * f i) =
      (∑ i, ‖v i‖ ^ 2 * f i) / energy := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by unfold weight; ring
  refine ⟨fun i => div_nonneg (sq_nonneg _) henergy.le, ?_, ?_, ?_⟩
  · simp only [weight, ← Finset.sum_div, hnorm, div_self henergy.ne']
  · rw [normalized, hreal, zero_div]
  · rw [normalized, hmoment]

/-- The coordinate of an operator diagonal on `b`, obtained by expanding the vector in `b`. -/
theorem basis_diagonal_coordinate (b : OrthonormalBasis ι ℂ E) (J : E →ₗ[ℂ] E)
    (e : ι → ℂ) (he : ∀ i, J (b i) = e i • b i) (v : E) (j : ι) :
    b.repr (J v) j = e j * b.repr v j := by
  rw [b.repr_apply_apply]
  have hj : J v = ∑ i, (e i * b.repr v i) • b i := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, he, smul_smul, mul_comm]
  rw [hj, b.orthonormal.inner_right_fintype]

/-- Spectral weights of a nonzero vector. Only the real part of the orthogonality
condition is needed. The imaginary part of the multiplier may be arbitrary. -/
theorem orthonormal_spectral_measure (b : OrthonormalBasis ι ℂ E) (J : E →ₗ[ℂ] E)
    (V W : E) (freq : ι → ℝ) (m : ι → ℂ) (hV : V ≠ 0)
    (horth : (⟪V, W⟫_ℂ).re = 0)
    (hJ : ∀ i, J (b i) = ((freq i : ℂ) * Complex.I) • b i)
    (hW : ∀ i, b.repr W i = m i * b.repr V i) :
    (∀ i, 0 ≤ weight (b.repr V) (‖V‖ ^ 2) i) ∧
      (∑ i, weight (b.repr V) (‖V‖ ^ 2) i) = 1 ∧
      (∑ i, weight (b.repr V) (‖V‖ ^ 2) i * (m i).re) = 0 ∧
      (∑ i, weight (b.repr V) (‖V‖ ^ 2) i * freq i ^ 2) = ‖J V‖ ^ 2 / ‖V‖ ^ 2 := by
  have parseval (X : E) : ∑ i, ‖b.repr X i‖ ^ 2 = ‖X‖ ^ 2 := by
    simp only [b.repr_apply_apply, b.sum_sq_norm_inner_right]
  have hoverlap : ∑ i, conj (b.repr V i) * b.repr W i = ⟪V, W⟫_ℂ := by
    simpa only [b.repr_apply_apply, inner_conj_symm] using b.sum_inner_mul_inner V W
  exact coordinate_measure (b.repr V) (b.repr W) (b.repr (J V)) freq m _ _
    (sq_pos_of_pos (norm_pos_iff.mpr hV)) (parseval _) (parseval _)
    (by rw [hoverlap, horth]) (basis_diagonal_coordinate b J _ hJ V) hW

/-- The complex Frobenius pairing is conjugate-linear in its left variable. -/
noncomputable def frobeniusInner (X Y : Matrix ι ι ℂ) : ℂ := (X.conjTranspose * Y).trace

noncomputable def frobeniusSq (X : Matrix ι ι ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖ ^ 2

theorem frobeniusInner_eq_sum (X Y : Matrix ι ι ℂ) :
    frobeniusInner X Y = ∑ i, ∑ j, conj (X i j) * Y i j := by
  unfold frobeniusInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

theorem frobeniusInner_self_re (X : Matrix ι ι ℂ) : (frobeniusInner X X).re = frobeniusSq X := by
  rw [frobeniusInner_eq_sum]
  simp only [Complex.re_sum, frobeniusSq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simpa using real_pairing (X i j) 1

/-- The left and right matrices may be different; their required one-sided
unitarity identities suffice for the Frobenius pairing. -/
theorem sandwich_frobeniusInner [DecidableEq ι] (L R X Y : Matrix ι ι ℂ)
    (hL : L.conjTranspose * L = 1) (hR : R * R.conjTranspose = 1) :
    frobeniusInner (L * X * R) (L * Y * R) = frobeniusInner X Y := by
  unfold frobeniusInner
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    _ = (R.conjTranspose * (X.conjTranspose * (L.conjTranspose * L) * Y) * R).trace := by
      simp [Matrix.mul_assoc]
    _ = _ := by rw [hL, mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR, one_mul]

theorem sandwich_frobeniusSq [DecidableEq ι] (L R X : Matrix ι ι ℂ)
    (hL : L.conjTranspose * L = 1) (hR : R * R.conjTranspose = 1) :
    frobeniusSq (L * X * R) = frobeniusSq X := by
  simpa only [frobeniusInner_self_re] using congrArg Complex.re (sandwich_frobeniusInner L R X X hL hR)

noncomputable def matrixWeight (L R V : Matrix ι ι ℂ) (ij : ι × ι) : ℝ :=
  weight (fun p : ι × ι => (L * V * R) p.1 p.2) (frobeniusSq V) ij

/-- Coordinate measure for an arbitrary unitary matrix congruence, with no
eigenbasis construction on the matrix space. `JV` is the supplied generator
applied to `V`; the two entry identities identify the required multipliers. -/
theorem matrix_spectral_measure [DecidableEq ι] (L R V W JV : Matrix ι ι ℂ)
    (freq : ι → ι → ℝ) (m : ι → ι → ℂ)
    (hL : L.conjTranspose * L = 1) (hR : R * R.conjTranspose = 1)
    (hV : 0 < frobeniusSq V) (horth : (frobeniusInner V W).re = 0)
    (hJ : ∀ i j, (L * JV * R) i j = ((freq i j : ℂ) * Complex.I) * (L * V * R) i j)
    (hW : ∀ i j, (L * W * R) i j = m i j * (L * V * R) i j) :
    (∀ q, 0 ≤ matrixWeight L R V q) ∧ (∑ q, matrixWeight L R V q) = 1 ∧
      (∑ q, matrixWeight L R V q * (m q.1 q.2).re) = 0 ∧
      (∑ q, matrixWeight L R V q * freq q.1 q.2 ^ 2) = frobeniusSq JV / frobeniusSq V := by
  let c (M : Matrix ι ι ℂ) (p : ι × ι) := (L * M * R) p.1 p.2
  have norm_coord (M : Matrix ι ι ℂ) : (∑ p, ‖c M p‖ ^ 2) = frobeniusSq M := by
    rw [Fintype.sum_prod_type]
    exact sandwich_frobeniusSq L R M hL hR
  have hoverlap : (∑ p, conj (c V p) * c W p).re = 0 := by
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ j, conj ((L * V * R) i j) * ((L * W * R) i j)).re = 0
    rwa [← frobeniusInner_eq_sum, sandwich_frobeniusInner L R V W hL hR]
  exact coordinate_measure (c V) (c W) (c JV) (fun p => freq p.1 p.2)
    (fun p => m p.1 p.2) _ _ hV (norm_coord V) (norm_coord JV) hoverlap
    (fun p => hJ p.1 p.2) (fun p => hW p.1 p.2)

/-- The concrete left/right pair for the congruence `Uᴴ X conj U`. -/
theorem congruence_unitary_identities [DecidableEq ι] (U : unitary (Matrix ι ι ℂ)) :
    let Q := star (U : Matrix ι ι ℂ)
    Q.conjTranspose * Q = 1 ∧ Q.transpose * Q.transpose.conjTranspose = 1 := by
  let Q := star (U : Matrix ι ι ℂ)
  have hL : Q.conjTranspose * Q = 1 := by
    change star (star (U : Matrix ι ι ℂ)) * star (U : Matrix ι ι ℂ) = 1
    rw [star_star]
    exact Unitary.coe_mul_star_self U
  refine ⟨hL, ?_⟩
  change Q.transpose * Q.transpose.conjTranspose = 1
  have hc : Q.transpose.conjTranspose = Q.conjTranspose.transpose := by ext i j; rfl
  rw [hc, ← Matrix.transpose_mul, hL, Matrix.transpose_one]

@[simp] theorem frobeniusSq_ofReal (A : Matrix ι ι ℝ) :
    frobeniusSq (A.map Complex.ofReal) = ∑ i, ∑ j, A i j ^ 2 := by
  simp [frobeniusSq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem frobeniusInner_ofReal_re (A B : Matrix ι ι ℝ) :
    (frobeniusInner (A.map Complex.ofReal) (B.map Complex.ofReal)).re =
      ∑ i, ∑ j, A i j * B i j := by
  simp [frobeniusInner_eq_sum, Complex.re_sum]

theorem frobeniusSq_pos_of_ne_zero (A : Matrix ι ι ℂ) (hA : A ≠ 0) : 0 < frobeniusSq A := by
  classical
  obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hA (by ext i j; exact h i j)
  have hrow : 0 < ∑ k, ‖A i k‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hij)⟩
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    ⟨i, Finset.mem_univ _, hrow⟩

/-- Alternating matrices remain alternating under congruence; in particular
diagonal entries have zero weight, including when the matching frequencies are large. -/
theorem congruence_skew_diag_zero (Q V : Matrix ι ι ℂ) (hV : V.transpose = -V) (i : ι) :
    (Q * V * Q.transpose) i i = 0 := by
  have h : (Q * V * Q.transpose).transpose = -(Q * V * Q.transpose) := by
    simp [Matrix.transpose_mul, hV, Matrix.mul_assoc]
  have hi := congrArg (fun M : Matrix ι ι ℂ => M i i) h
  change (Q * V * Q.transpose) i i = -(Q * V * Q.transpose) i i at hi
  linear_combination (1 / 2 : ℂ) * hi

/-- The diagonal generator in congruence coordinates acts on *every* entry by
the sum of its two eigenvalues. No skewness of the input `V` is needed here. -/
theorem congruence_commutator_entry [DecidableEq ι] (A Q V : Matrix ι ι ℂ)
    (d : ι → ℂ) (hA : A.transpose = -A) (hQ : Q * A = Matrix.diagonal d * Q) (i j : ι) :
    (Q * (A * V - V * A) * Q.transpose) i j =
      (d i + d j) * (Q * V * Q.transpose) i j := by
  let X := Q * V * Q.transpose
  let D := Matrix.diagonal d
  have ht : Q.transpose * D = -(A * Q.transpose) := by
    simpa only [D, Matrix.transpose_mul, hA, Matrix.neg_mul, Matrix.diagonal_transpose] using
      (congrArg Matrix.transpose hQ).symm
  have hleft : D * X = Q * (A * V) * Q.transpose := by
    calc
      _ = ((D * Q) * V) * Q.transpose := by simp [X, Matrix.mul_assoc]
      _ = _ := by rw [show D * Q = Q * A from hQ.symm]; simp [Matrix.mul_assoc]
  have hright : X * D = -(Q * (V * A) * Q.transpose) := by
    calc
      _ = Q * (V * (Q.transpose * D)) := by simp [X, Matrix.mul_assoc]
      _ = _ := by rw [ht]; simp [Matrix.mul_assoc]
  have hmat : Q * (A * V - V * A) * Q.transpose = D * X + X * D := by
    rw [hleft, hright, ← sub_eq_add_neg, Matrix.mul_sub, Matrix.sub_mul]
  rw [hmat]
  simp only [D, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change d i * X i j + X i j * d j = (d i + d j) * X i j
  ring

end StiefelMeasure

end

section

namespace StiefelRealComplex
open Matrix StiefelSupport NormedSpace
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entrywise extension from real to complex matrices, as a continuous real-linear map. -/
noncomputable def ofRealCLM : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℂ :=
  (Complex.ofRealAm.toLinearMap.mapMatrix).toContinuousLinearMap

omit [DecidableEq ι] in
theorem ofRealCLM_apply (A : Matrix ι ι ℝ) : ofRealCLM A = complexify A := rfl

theorem complexify_exp (A : Matrix ι ι ℝ) : complexify (exp A) = exp (complexify A) := by
  let f : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  have hf : Continuous f := ofRealCLM.continuous
  exact NormedSpace.map_exp f hf A

theorem complexify_fderiv_exp (X H : Matrix ι ι ℝ) :
    complexify ((fderiv ℝ exp X) H) = (fderiv ℝ exp (complexify X)) (complexify H) := by
  let L : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℂ := ofRealCLM
  have h₁ := L.hasFDerivAt.comp X (exp_analytic (𝕂 := ℝ) X).differentiableAt.hasFDerivAt
  have h₂ := (exp_analytic (𝕂 := ℝ) (L X)).differentiableAt.hasFDerivAt.comp X L.hasFDerivAt
  have heq : (L ∘ exp) = (exp ∘ L) := funext complexify_exp
  have h₃ := h₁.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq.symm)
  exact congrArg (fun M : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℂ => M H) (h₃.unique h₂)

omit [Fintype ι] [DecidableEq ι] in
theorem complexify_injective : Function.Injective (@complexify ι) := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congrArg (fun M : Matrix ι ι ℂ => M i j) h)

theorem real_fderiv_injective_of_complex (X : Matrix ι ι ℝ)
    (hinj : ∀ H : Matrix ι ι ℂ, H.transpose = -H →
      (fderiv ℝ exp (complexify X)) H = 0 → H = 0)
    (H : Matrix ι ι ℝ) (hH : H.transpose = -H) (h : (fderiv ℝ exp X) H = 0) : H = 0 := by
  apply complexify_injective
  have hsk : (complexify H).transpose = -complexify H := by
    ext i j
    have hij := congrArg (fun M : Matrix ι ι ℝ => M i j) hH
    change H j i = -H i j at hij
    simp [complexify, hij]
  have hz : (fderiv ℝ exp (complexify X)) (complexify H) = 0 := by
    rw [← complexify_fderiv_exp, h]
    ext i j
    simp [complexify]
  simpa [complexify] using hinj (complexify H) hsk hz

theorem complexify_leftDexp {p k : ℕ} (X H : StiefelKernel.Ambient p k)
    (hX : X.transpose = -X) :
    complexify (StiefelKernel.leftDexp X H) =
      exp (-complexify X) * (fderiv ℝ exp (complexify X)) (complexify H) := by
  have hmul (A B : StiefelKernel.Ambient p k) :
      complexify (A * B) = complexify A * complexify B :=
    map_mul (Complex.ofRealHom.mapMatrix (m := Fin p ⊕ Fin k)) A B
  have hneg : complexify (-X) = -complexify X := by ext i j; simp [complexify]
  rw [StiefelKernel.leftDexp, hmul, ← Matrix.exp_transpose, hX, complexify_exp, hneg,
    complexify_fderiv_exp]

end StiefelRealComplex

end

section

namespace StiefelRealComplex

open Matrix OMA.S_arxiv_2403_03782 StiefelKernel StiefelSupport StiefelMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem complexify_mul (A B : Matrix ι ι ℝ) :
    complexify (A * B) = complexify A * complexify B :=
  map_mul (Complex.ofRealHom.mapMatrix (m := ι)) A B

omit [Fintype ι] [DecidableEq ι] in
theorem complexify_sub (A B : Matrix ι ι ℝ) :
    complexify (A - B) = complexify A - complexify B := by
  ext i j
  simp [complexify]

omit [Fintype ι] [DecidableEq ι] in
theorem complexify_smul (r : ℝ) (A : Matrix ι ι ℝ) :
    complexify (r • A) = r • complexify A := by
  ext i j
  simp [complexify, Complex.real_smul]

omit [DecidableEq ι] in
theorem complexify_frobeniusSq (A : Matrix ι ι ℝ) :
    frobeniusSq (complexify A) = ∑ i, ∑ j, A i j ^ 2 := by
  simp [frobeniusSq, complexify, Complex.norm_real, Real.norm_eq_abs]

theorem vertical_frobeniusSq {p k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) :
    frobeniusSq (complexify (vertical (p := p) C)) = ∑ i, ∑ j, C i j ^ 2 := by
  rw [complexify_frobeniusSq]
  simp [vertical, Fintype.sum_sum_type]

theorem vertical_lift_orthogonal {p k : ℕ} (w : TangentCoords p k) (C : Matrix (Fin k) (Fin k) ℝ) :
    frobeniusInner (complexify (vertical C)) (complexify (lift w)) = 0 := by
  simp [frobeniusInner_eq_sum, complexify, Fintype.sum_sum_type, vertical, lift]

theorem commutator_frobeniusSq {p k : ℕ} (v : TangentCoords p k)
    (C : Matrix (Fin k) (Fin k) ℝ) (hC : C.transpose = -C) :
    frobeniusSq (complexify (lift v) * complexify (vertical C) -
      complexify (vertical C) * complexify (lift v)) = 2 * ∑ i, ∑ j, (C * v.2) i j ^ 2 := by
  rw [← complexify_mul, ← complexify_mul, ← complexify_sub, complexify_frobeniusSq]
  have hcomm : lift v * vertical C - vertical C * lift v =
      Matrix.fromBlocks 0 (C * v.2).transpose (-(C * v.2)) 0 := by
    simp [lift, vertical, Matrix.fromBlocks_multiply, sub_eq_add_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.transpose_mul, hC]
  rw [hcomm]
  simp [Fintype.sum_sum_type, -Matrix.transpose_mul, Matrix.transpose_apply]
  rw [Finset.sum_comm (f := fun i j => (C * v.2) j i ^ 2)]
  ring

end StiefelRealComplex

end

section

namespace StiefelPack

theorem pack {ι : Type*} [Fintype ι] (t J : ℝ) (e : ι → ℝ) (w : ι × ι → ℝ)
    (ht : 0 < t) (hpair : ∀ i j, i ≠ j → |e i + e j| ≤ Real.sqrt 2)
    (hw : ∀ q, 0 ≤ w q) (hm : ∑ q, w q = 1) (hd : ∀ i, w (i,i) = 0)
    (hJ : ∑ q, w q * (t * (e q.1 + e q.2)) ^ 2 = J)
    (hz : ∑ q, w q * (let z := |t * (e q.1 + e q.2)| / 2
                       if z = 0 then 1 else z * Real.cot z) = 0) :
    ∃ (d : ℕ) (v a : Fin d → ℝ),
      (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧ (∀ i, a i ∈ Set.Icc 0 1) ∧
      (2 * t ^ 2) * (∑ i, v i * a i ^ 2) = J ∧
      ∑ i, v i * (let z := t / Real.sqrt 2 * a i
                  if z = 0 then 1 else z * Real.cot z) = 0 := by
  classical
  let u (q : ι × ι) : ℝ := if q.1 = q.2 then 0 else |e q.1 + e q.2| / Real.sqrt 2
  have hS : 0 < Real.sqrt 2 := by positivity
  have hSS : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hu (q : ι × ι) : u q ∈ Set.Icc 0 1 := by
    dsimp [u]
    split_ifs with h
    · norm_num
    · exact ⟨div_nonneg (abs_nonneg _) hS.le, (div_le_one hS).2 (hpair _ _ h)⟩
  have jeq : (2*t^2) * (∑ q, w q * u q ^ 2) = J := by
    rw [← hJ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ _
    by_cases h : i = j
    · subst j; simp [hd]
    · simp only [u, if_neg h, div_pow, sq_abs, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      ring
  have zeq : ∑ q, w q * (let z := t / Real.sqrt 2 * u q
                          if z=0 then 1 else z * Real.cot z) = 0 := by
    apply Eq.trans _ hz
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ _
    by_cases h : i = j
    · subst j; simp [hd]
    · have harg : t / Real.sqrt 2 * u (i,j) = |t * (e i + e j)| / 2 := by
        simp only [u, if_neg h, abs_mul, abs_of_pos ht]
        field_simp [hS.ne']
        rw [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
        ring
      rw [harg]
  let E := (Fintype.equivFin (ι × ι)).symm
  refine ⟨_, fun i => w (E i), fun i => u (E i), fun i => hw (E i), ?_,
    fun i => hu (E i), ?_, ?_⟩
  · exact (E.sum_comp w).trans hm
  · rw [← jeq]
    exact congrArg ((2*t^2) * ·) (E.sum_comp (fun q => w q * u q^2))
  · exact (E.sum_comp (fun q => w q * (let z := t / Real.sqrt 2 * u q
                                        if z=0 then 1 else z * Real.cot z))).trans zeq

end StiefelPack

end

section

namespace StiefelAssembly

open NormedSpace Matrix OMA.S_arxiv_2403_03782
open StiefelKernel StiefelCoordinates StiefelSupport StiefelRealComplex StiefelMeasure
open scoped Matrix.Norms.Frobenius

variable {p k : ℕ}

theorem complexify_skew {ι : Type*} (X : Matrix ι ι ℝ) (hx : X.transpose = -X) :
    (complexify X).transpose = -complexify X := by
  ext i j
  have h := congrArg (fun M : Matrix ι ι ℝ => M i j) hx
  change X j i = -X i j at h
  simp [complexify, h]

theorem argument_scaled (t a b : ℝ) :
    (((t * a : ℝ) : ℂ) * Complex.I + ((t * b : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * ((t * (a+b)/2 : ℝ) : ℂ) := by push_cast; ring

theorem half_frequency_lt_pi {t r : ℝ} (ht : 0 < t) (hπ : t < Real.pi)
    (hr : |r| ≤ Real.sqrt 2) : |t * r / 2| < Real.pi := by
  rw [abs_div, abs_mul, abs_of_pos ht, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have h := mul_lt_mul_of_pos_left (lt_of_le_of_lt hr hs) ht
  linarith

/-- On the skew algebra the actual Fréchet derivative of the group exponential
has zero kernel before canonical speed π. The test includes repeated frequencies. -/
theorem group_exp_skew_injective_at (v : TangentCoords p k) (hv : isTangent v)
    (ht : 0 < speed v) (hπ : speed v < Real.pi) :
    ∀ H : Ambient p k, H.transpose = -H → (fderiv ℝ exp (lift v)) H = 0 → H = 0 := by
  obtain ⟨P,a,hd,ha⟩ := scaled_diagonalization v hv ht
  let X := complexify (lift v)
  let Q := star (P : Mat (Fin p ⊕ Fin k))
  let e (i : Fin p ⊕ Fin k) := ((speed v * a i : ℝ) : ℂ) * Complex.I
  have hX : X.transpose = -X := complexify_skew (lift v) (lift_skew hv)
  have hPQ : (P : Mat _) * Q = 1 := Unitary.coe_mul_star_self P
  have hQP : Q * (P : Mat _) = 1 := Unitary.coe_star_mul_self P
  have hPQt : Q.transpose * (P : Mat _).transpose = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hPQ
  apply real_fderiv_injective_of_complex
  intro M hM hzero
  have hLD : leftDiff X M = 0 := by simp [leftDiff, X, hzero]
  have htrans : Q * M * Q.transpose = 0 := by
    ext i j
    by_cases hij : i = j
    · subst j
      exact congruence_skew_diag_zero Q M hM i
    · have he := transformed_leftDiff X M (P : Mat _) Q e hPQ hQP hX hd i j
      have hg : g (e i + e j) ≠ 0 := by
        dsimp only [e]
        rw [argument_scaled]
        exact g_ne_zero (half_frequency_lt_pi ht hπ (ha i j hij))
      have hprod : g (e i + e j) * (Q * M * Q.transpose) i j = 0 := by
        rw [← he, hLD]
        simp
      exact (mul_eq_zero.mp hprod).resolve_left hg
  have h := congrArg (fun N : Mat _ => (P : Mat _) * N * (P : Mat _).transpose) htrans
  simpa [Matrix.mul_assoc, ← Matrix.mul_assoc (P : Mat _) Q, hPQ, hPQt] using h

noncomputable def evenFactor (s : ℝ) : ℝ :=
  if |s| / 2 = 0 then 1 else (|s| / 2) * Real.cot (|s| / 2)

noncomputable def inverseFactor (s : ℝ) : ℂ :=
  (evenFactor s : ℂ) + Complex.I * ((s / 2 : ℝ) : ℂ)

@[simp] theorem inverseFactor_re (s : ℝ) : (inverseFactor s).re = evenFactor s := by
  simp [inverseFactor, Complex.mul_re]

private theorem relative_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q V W : Mat ι) (a : ι → ℝ) (t : ℝ)
    (ht : 0 < t) (hπ : t < Real.pi) (ha : ∀ i j, i ≠ j → |a i + a j| ≤ Real.sqrt 2)
    (hV : V.transpose = -V) (hW : W.transpose = -W)
    (h : ∀ i j, (Q * V * Q.transpose) i j =
      g ((((t * a i : ℝ) : ℂ) * Complex.I) + ((t * a j : ℝ) : ℂ) * Complex.I) *
        (Q * W * Q.transpose) i j) (i j : ι) :
    (Q * W * Q.transpose) i j =
      inverseFactor (t * (a i + a j)) * (Q * V * Q.transpose) i j := by
  by_cases hij : i = j
  · subst j
    simp [congruence_skew_diag_zero Q V hV, congruence_skew_diag_zero Q W hW]
  · let s := t * (a i + a j)
    have harg : |s / 2| < Real.pi := half_frequency_lt_pi ht hπ (ha i j hij)
    have hcoord := h i j
    rw [argument_scaled] at hcoord
    have inv : inverseFactor s = (g (2 * Complex.I * ((s/2 : ℝ) : ℂ)))⁻¹ := by
      simpa [inverseFactor, evenFactor, abs_div] using (inv_g_real_frequency harg).symm
    change (Q * W * Q.transpose) i j = inverseFactor s * _
    rw [inv, hcoord]
    exact (inv_mul_cancel_left₀ (g_ne_zero harg) _).symm

/-- The normalized matrix certificate yields the two spectral identities in the
actual eigenbasis, indexed by ordered pairs of frame-or-complement coordinates. -/
theorem spectral_data (v : TangentCoords p k) (hv : isTangent v) (hπ : speed v < Real.pi)
    (hs : singular v) :
    ∃ (C : Matrix (Fin k) (Fin k) ℝ) (a : (Fin p ⊕ Fin k) → ℝ)
        (w : (Fin p ⊕ Fin k) × (Fin p ⊕ Fin k) → ℝ),
      C.transpose = -C ∧ (∑ i, ∑ j, C i j ^ 2) = 2 ∧
      (∀ i j, i ≠ j → |a i + a j| ≤ Real.sqrt 2) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, w (i,i) = 0) ∧
      (∑ q, w q * (speed v * (a q.1+a q.2)) ^ 2) = (∑ i, ∑ j, (C*v.2) i j ^ 2) ∧
      (∑ q, w q * evenFactor (speed v * (a q.1+a q.2))) = 0 := by
  have ht := singular_speed_pos v hs
  obtain ⟨_, u,C,hu,_,hC,hN,hvertical⟩ :=
    singular_normalized_certificate v hv hs (group_exp_skew_injective_at v hv ht hπ)
  obtain ⟨P,a,hd,ha⟩ := scaled_diagonalization v hv ht
  let X := complexify (lift v)
  let W := complexify (lift u)
  let V := complexify (vertical (p := p) C)
  let Q := star (P : Mat (Fin p ⊕ Fin k))
  let e (i : Fin p ⊕ Fin k) := ((speed v * a i : ℝ) : ℂ) * Complex.I
  let f (i j : Fin p ⊕ Fin k) := speed v * (a i + a j)
  have hX : X.transpose = -X := complexify_skew (lift v) (lift_skew hv)
  have hW : W.transpose = -W := complexify_skew (lift u) (lift_skew hu)
  have hV : V.transpose = -V := complexify_skew _ (by
    simp [vertical, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hC])
  have hD : leftDiff X W = V := by
    have h := complexify_leftDexp (lift v) (lift u) (lift_skew hv)
    rw [hvertical] at h
    exact h.symm
  have hnorm : frobeniusSq V = 2 := (vertical_frobeniusSq C).trans hN
  have horth : (frobeniusInner V W).re = 0 := by
    rw [show frobeniusInner V W = 0 from vertical_lift_orthogonal u C, Complex.zero_re]
  have hPQ : (P : Mat _) * Q = 1 := Unitary.coe_mul_star_self P
  have hQP : Q * (P : Mat _) = 1 := Unitary.coe_star_mul_self P
  have hentry i j : (Q*V*Q.transpose) i j = g (e i+e j) * (Q*W*Q.transpose) i j := by
    rw [← hD]
    exact transformed_leftDiff X W (P : Mat _) Q e hPQ hQP hX hd i j
  have hwcoord := relative_coordinate Q V W a (speed v) ht hπ ha hV hW hentry
  have hj i j : (Q * (X*V - V*X) * Q.transpose) i j = ((f i j : ℂ) * Complex.I) *
      (Q * V * Q.transpose) i j := by
    rw [congruence_commutator_entry X Q V e hX hd]
    dsimp only [f,e]
    push_cast
    ring
  obtain ⟨hunit₁,hunit₂⟩ := congruence_unitary_identities P
  obtain ⟨hnon,hm,hzero,hsecond⟩ := matrix_spectral_measure Q Q.transpose V W (X*V-V*X) f
    (fun i j => inverseFactor (f i j)) hunit₁ hunit₂ (by rw [hnorm]; norm_num)
    horth hj hwcoord
  refine ⟨C,a,matrixWeight Q Q.transpose V,hC,hN,ha,hnon,hm,?_,?_,?_⟩
  · intro i
    simp [matrixWeight,weight,congruence_skew_diag_zero Q V hV]
  · rw [hnorm, show frobeniusSq (X*V-V*X) = 2 * ∑ i, ∑ j, (C*v.2) i j ^ 2 from
      commutator_frobeniusSq v C hC] at hsecond
    simpa [f] using hsecond
  · simpa only [inverseFactor_re, f] using hzero

theorem canonical_H2 : OMA.R_arxiv_2403_03782_R1.H2 := by
  intro p k _ _ v hv hπ hs
  have ht := singular_speed_pos v hs
  obtain ⟨C,a,w,hC,hn,hpair,hw,hm,hd,hJ,h0⟩ := spectral_data v hv hπ hs
  obtain ⟨d,weights,freq,hweights,hmass,hsupp,hmoment,hcot⟩ :=
    StiefelPack.pack (speed v) (∑ i, ∑ j, (C*v.2) i j ^ 2) a w ht hpair hw hm hd hJ h0
  exact ⟨ht,C,d,weights,freq,hC,hn,hweights,hmass,hsupp,hmoment,hcot⟩

end StiefelAssembly

end

theorem OMA.solution : OMA.R_arxiv_2403_03782_R1.H2 := StiefelAssembly.canonical_H2

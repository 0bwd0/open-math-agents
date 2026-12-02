import OMAReductions.R_mo_136061_R1_H2_R1_H3_R1_H2_R1
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Reflection at cutoffs 75 through 80 from the certified real contact system.

Credit: @Midvoy
-/

section

/-! Geometric realization of finite support polynomials for MO 136061. -/

open Set MeasureTheory

namespace MO136061.Geometry

noncomputable section

/-- Projection onto the unit normal at angle `t`. -/
def proj (p : ℝ × ℝ) (t : ℝ) : ℝ := p.1 * Real.cos t + p.2 * Real.sin t

/-- Envelope of the support lines with offsets `h` and derivative `g`. -/
def envelope (h g : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (h t * Real.cos t - g t * Real.sin t, h t * Real.sin t + g t * Real.cos t)

theorem proj_envelope (h g : ℝ → ℝ) (t s : ℝ) :
    proj (envelope h g s) t = h s * Real.cos (t-s) + g s * Real.sin (t-s) := by
  simp only [proj, envelope, Real.cos_sub, Real.sin_sub]
  ring

theorem envelope_fst_deriv {h g r : ℝ → ℝ} (t : ℝ)
    (dh : HasDerivAt h (g t) t) (dg : HasDerivAt g (r t-h t) t) :
    HasDerivAt (fun s => (envelope h g s).1) (-(r t) * Real.sin t) t := by
  convert (dh.mul (Real.hasDerivAt_cos t)).sub (dg.mul (Real.hasDerivAt_sin t)) using 1 <;>
    first | rfl | ring

theorem envelope_snd_deriv {h g r : ℝ → ℝ} (t : ℝ)
    (dh : HasDerivAt h (g t) t) (dg : HasDerivAt g (r t-h t) t) :
    HasDerivAt (fun s => (envelope h g s).2) (r t * Real.cos t) t := by
  convert (dh.mul (Real.hasDerivAt_sin t)).add (dg.mul (Real.hasDerivAt_cos t)) using 1 <;>
    first | rfl | ring

theorem envelope_proj_deriv {h g r : ℝ → ℝ} (s t : ℝ)
    (dh : HasDerivAt h (g s) s) (dg : HasDerivAt g (r s-h s) s) :
    HasDerivAt (fun u => proj (envelope h g u) t) (r s * Real.sin (t-s)) s := by
  convert ((envelope_fst_deriv s dh dg).mul_const (Real.cos t)).add
    ((envelope_snd_deriv s dh dg).mul_const (Real.sin t)) using 1 <;>
    first | rfl | (rw [Real.sin_sub]; ring)

/-- A nonnegative curvature radius places every point of the envelope
in every support half-plane, including at angles of zero curvature. -/
theorem envelope_support_le {h g r : ℝ → ℝ}
    (dh : ∀ t, HasDerivAt h (g t) t) (dg : ∀ t, HasDerivAt g (r t-h t) t)
    (hr : ∀ t, 0 ≤ r t) (ph : Function.Periodic h (2*Real.pi))
    (pg : Function.Periodic g (2*Real.pi)) (s t : ℝ) :
    proj (envelope h g s) t ≤ h t := by
  let f := fun u => proj (envelope h g u) t
  have df (u : ℝ) : HasDerivAt f (r u * Real.sin (t-u)) u :=
    envelope_proj_deriv u t (dh u) (dg u)
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun u => (df u).continuousAt)
  have inc : MonotoneOn f (Icc (t-Real.pi) t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
      (fun u _ => (df u).differentiableAt.differentiableWithinAt)
    intro u hu
    have z := interior_subset hu
    rw [(df u).deriv]
    exact mul_nonneg (hr u) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [z.2]) (by linarith [z.1]))
  have dec : AntitoneOn f (Icc t (t+Real.pi)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
      (fun u _ => (df u).differentiableAt.differentiableWithinAt)
    intro u hu
    have z := interior_subset hu
    rw [(df u).deriv, show t-u = -(u-t) by ring, Real.sin_neg]
    exact mul_nonpos_of_nonneg_of_nonpos (hr u) (neg_nonpos.mpr
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [z.1]) (by linarith [z.2])))
  have per : Function.Periodic f (2*Real.pi) := by
    intro u
    simp only [f, proj, envelope, ph u, pg u, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hp : (0 : ℝ) < 2*Real.pi := by positivity
  let u := toIcoMod hp (t-Real.pi) s
  have hu := toIcoMod_mem_Ico hp (t-Real.pi) s
  change t-Real.pi ≤ u ∧ u < t-Real.pi + 2*Real.pi at hu
  have shift : f s = f u := by
    have he := (per.zsmul (toIcoDiv hp (t-Real.pi) s)) u
    rw [show u + toIcoDiv hp (t-Real.pi) s • (2*Real.pi) = s from
      toIcoMod_add_toIcoDiv_zsmul ..] at he
    exact he
  have top : f t = h t := by simp [f, proj_envelope]
  change f s ≤ h t
  rw [shift, ← top]
  rcases le_total u t with le | le
  · exact inc ⟨hu.1, le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ le
  · exact dec ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨le, by linarith [hu.2]⟩ le

/-- Intersection of all the half-planes with support values `h`. -/
def supportBody (h : ℝ → ℝ) : Set (ℝ × ℝ) := {p | ∀ t, proj p t ≤ h t}

theorem supportBody_convex (h : ℝ → ℝ) : Convex ℝ (supportBody h) := by
  intro p hp q hq a b ha hb hab t
  change (a*p.1+b*q.1)*Real.cos t + (a*p.2+b*q.2)*Real.sin t ≤ h t
  calc
    _ = a*proj p t + b*proj q t := by unfold proj; ring
    _ ≤ a*h t + b*h t := add_le_add (mul_le_mul_of_nonneg_left (hp t) ha)
      (mul_le_mul_of_nonneg_left (hq t) hb)
    _ = h t := by rw [← add_mul, hab, one_mul]

theorem supportBody_compact (h : ℝ → ℝ) : IsCompact (supportBody h) := by
  have closed : IsClosed (supportBody h) := by
    rw [show supportBody h = ⋂ t : ℝ, {p : ℝ × ℝ | proj p t ≤ h t} by
      ext; simp [supportBody]]
    exact isClosed_iInter fun _ => isClosed_le
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))
      continuous_const
  apply (isCompact_Icc (α := ℝ × ℝ)
    (a := (-h Real.pi, -h (-(Real.pi/2)))) (b := (h 0, h (Real.pi/2)))).of_isClosed_subset closed
  intro p hp
  have a := hp Real.pi
  have b := hp (-(Real.pi/2))
  have c := hp 0
  have d := hp (Real.pi/2)
  simp [proj] at a b c d
  exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨c,d⟩⟩

theorem supportBody_support {h g r : ℝ → ℝ}
    (dh : ∀ t, HasDerivAt h (g t) t) (dg : ∀ t, HasDerivAt g (r t-h t) t)
    (hr : ∀ t, 0 ≤ r t) (ph : Function.Periodic h (2*Real.pi))
    (pg : Function.Periodic g (2*Real.pi)) (t : ℝ) :
    OMA.S_mo_136061.supportAt (supportBody h) 0 t = h t := by
  let f := fun p : ℝ × ℝ => proj p t
  have greatest : IsGreatest (f '' supportBody h) (h t) := by
    refine ⟨⟨envelope h g t, envelope_support_le dh dg hr ph pg t, ?_⟩, ?_⟩
    · simp [f, proj_envelope]
    · rintro _ ⟨p,hp,rfl⟩
      exact hp t
  simpa [OMA.S_mo_136061.supportAt, f, proj] using greatest.csSup_eq

private theorem interior_of_chords {h : ℝ → ℝ} {w : ℝ} (hw : 0 < w)
    (p q : ℝ × ℝ) (hp : p ∈ supportBody h) (hq : q ∈ supportBody h)
    (hleft : (p.1-w, p.2) ∈ supportBody h) (hbot : (q.1, q.2-w) ∈ supportBody h) :
    (interior (supportBody h)).Nonempty := by
  let x := (p.1+q.1)/2
  let y := (p.2+q.2)/2
  let U := Ioo (x-w/2) x ×ˢ Ioo (y-w/2) y
  have sub : U ⊆ supportBody h := by
    rintro ⟨s,t⟩ ⟨hs,ht⟩ u
    change (p.1+q.1)/2-w/2 < s ∧ s < (p.1+q.1)/2 at hs
    change (p.2+q.2)/2-w/2 < t ∧ t < (p.2+q.2)/2 at ht
    have horiz : (2*s-q.1)*Real.cos u + p.2*Real.sin u ≤ h u := by
      rcases le_total 0 (Real.cos u) with hc | hc
      · exact (add_le_add (mul_le_mul_of_nonneg_right (by linarith [hs.2] :
          2*s-q.1 ≤ p.1) hc) (le_refl (p.2*Real.sin u))).trans (hp u)
      · exact (add_le_add (mul_le_mul_of_nonpos_right (by linarith [hs.1] :
          p.1-w ≤ 2*s-q.1) hc) (le_refl (p.2*Real.sin u))).trans (hleft u)
    have vert : q.1*Real.cos u + (2*t-p.2)*Real.sin u ≤ h u := by
      rcases le_total 0 (Real.sin u) with hc | hc
      · exact (add_le_add (le_refl (q.1*Real.cos u)) (mul_le_mul_of_nonneg_right (by linarith [ht.2] :
          2*t-p.2 ≤ q.2) hc)).trans (hq u)
      · exact (add_le_add (le_refl (q.1*Real.cos u)) (mul_le_mul_of_nonpos_right (by linarith [ht.1] :
          q.2-w ≤ 2*t-p.2) hc)).trans (hbot u)
    change s*Real.cos u + t*Real.sin u ≤ h u
    linarith only [horiz, vert]
  have inside : U ⊆ interior (supportBody h) := interior_maximal sub (isOpen_Ioo.prod isOpen_Ioo)
  exact ⟨(x-w/4,y-w/4), inside ⟨⟨by dsimp; linarith, by dsimp; linarith⟩,
    ⟨by dsimp; linarith, by dsimp; linarith⟩⟩⟩

def wave (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), (a j * Real.cos ((j : ℝ)*t) + b j * Real.sin ((j : ℝ)*t))

def slope (N : ℕ) (a b : ℕ → ℝ) : ℝ → ℝ :=
  wave N (fun j => j*b j) (fun j => -(j : ℝ)*a j)

def radius (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), (1-(j : ℝ)^2) *
    (a j * Real.cos ((j : ℝ)*t) + b j * Real.sin ((j : ℝ)*t))

theorem wave_deriv (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (wave N a b) (slope N a b t) t := by
  unfold wave slope
  apply HasDerivAt.fun_sum
  intro j _
  have mult := (hasDerivAt_id t).const_mul (j : ℝ)
  convert (((Real.hasDerivAt_cos _).comp t mult).const_mul (a j)).add
    (((Real.hasDerivAt_sin _).comp t mult).const_mul (b j)) using 1 <;>
    first | rfl | (dsimp; ring)

theorem slope_deriv (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (slope N a b) (radius N a b t - wave N a b t) t := by
  have eq : radius N a b t - wave N a b t =
      slope N (fun j => j*b j) (fun j => -(j : ℝ)*a j) t := by
    simp only [radius, slope, wave, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq]
  exact wave_deriv N _ _ t

theorem wave_width {N : ℕ} {a b : ℕ → ℝ} {w : ℝ} (ha : a 0=w/2)
    (he : ∀ j ≤ N, 0 < j → Even j → a j=0 ∧ b j=0) (t : ℝ) :
    wave N a b t + wave N a b (t+Real.pi) = w := by
  unfold wave
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ Finset.range (N+1), if j=0 then w else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_add (j : ℝ) t Real.pi, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
      by_cases h0 : j = 0
      · subst j; simp [ha]
      by_cases hEven : Even j
      · obtain ⟨z,z'⟩ := he j (by simpa using hj) (Nat.pos_of_ne_zero h0) hEven
        simp [z,z',h0]
      · have odd := Nat.not_even_iff_odd.mp hEven
        simp [h0, odd.neg_one_pow]; ring
    _ = w := by simp

/-- Every centered coefficient vector allowed by the curvature constraint
is realized by a compact convex body with interior and the specified width. -/
theorem realize {N : ℕ} {w : ℝ} (hw : 0<w) (a b : ℕ → ℝ) (ha : a 0=w/2)
    (he : ∀ j ≤ N, 0 < j → Even j → a j=0 ∧ b j=0)
    (hr : ∀ t, 0 ≤ radius N a b t) :
    OMA.S_mo_136061.Admissible w N (supportBody (wave N a b)) ∧
    ∀ t, OMA.S_mo_136061.supportAt (supportBody (wave N a b)) 0 t = wave N a b t := by
  let h := wave N a b
  let g := slope N a b
  have width : ∀ t, h t+h (t+Real.pi)=w := wave_width ha he
  have gw : ∀ t, g t+g (t+Real.pi)=0 := by
    apply wave_width (w := 0) (a := fun j => j*b j) (b := fun j => -(j : ℝ)*a j)
    · simp
    · intro j hj pos even
      obtain ⟨z,z'⟩ := he j hj pos even
      simp [z,z']
  have period {f : ℝ → ℝ} {c : ℝ} (hf : ∀ t, f t+f (t+Real.pi)=c) :
      Function.Periodic f (2*Real.pi) := by
    intro t
    rw [show t+2*Real.pi = t+Real.pi+Real.pi by ring]
    linarith only [hf t, hf (t+Real.pi)]
  have mem (t : ℝ) : envelope h g t ∈ supportBody h :=
    envelope_support_le (wave_deriv N a b) (slope_deriv N a b) hr (period width) (period gw) t
  have sup (t : ℝ) := supportBody_support (wave_deriv N a b) (slope_deriv N a b)
    hr (period width) (period gw) t
  have opposite (t : ℝ) : envelope h g (t+Real.pi) =
      ((envelope h g t).1-w*Real.cos t, (envelope h g t).2-w*Real.sin t) := by
    have wh : h (t+Real.pi)=w-h t := by linarith only [width t]
    have wg : g (t+Real.pi)= -g t := by linarith only [gw t]
    ext <;> simp [envelope, Real.cos_add, Real.sin_add, wh, wg] <;> ring
  have left := mem (0+Real.pi)
  have bot := mem (Real.pi/2+Real.pi)
  rw [opposite] at left bot
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    mul_one, mul_zero, sub_zero] at left bot
  exact ⟨⟨supportBody_compact h, supportBody_convex h,
    interior_of_chords hw _ _ (mem 0) (mem (Real.pi/2)) left bot,
    fun t => by rw [sup, sup]; exact width t,
    ⟨a,b,sup⟩⟩,sup⟩

end
end MO136061.Geometry

end

section

/-! The area of a compact convex body with a twice differentiable finite support expansion. -/

open Set MeasureTheory
open OMA.S_mo_136061 MO136061.Geometry

namespace MO136061.Area

noncomputable section

private theorem support_max {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hn : K.Nonempty)
    (o : ℝ × ℝ) (t : ℝ) :
    ∃ p ∈ K, proj (p-o) t = supportAt K o t ∧ ∀ q ∈ K, proj (q-o) t ≤ supportAt K o t := by
  let f := fun p : ℝ × ℝ => proj (p-o) t
  have cont : Continuous f := ((continuous_fst.sub continuous_const).mul continuous_const).add
    ((continuous_snd.sub continuous_const).mul continuous_const)
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn hn cont.continuousOn
  have hg : IsGreatest (f '' K) (f p) := by
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact isMaxOn_iff.mp hm q hq
  change ∃ p ∈ K, f p = sSup (f '' K) ∧ ∀ q ∈ K, f q ≤ sSup (f '' K)
  rw [hg.csSup_eq]
  exact ⟨p,hp,rfl,isMaxOn_iff.mp hm⟩

/-- The differentiable support data recover an actual supporting point of K. -/
theorem envelope_mem {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hn : K.Nonempty)
    {h g : ℝ → ℝ} (o : ℝ × ℝ) (repr : ∀ t, supportAt K o t=h t)
    (dh : ∀ t, HasDerivAt h (g t) t) (t : ℝ) : o+envelope h g t ∈ K := by
  obtain ⟨p,hp,ht,_⟩ := support_max hc hn o t
  rw [repr] at ht
  let a := p.1-o.1
  let b := p.2-o.2
  let f := fun s => h s - (a*Real.cos s+b*Real.sin s)
  have hmin : IsLocalMin f t := Filter.Eventually.of_forall fun s => by
    obtain ⟨_,_,_,bound⟩ := support_max hc hn o s
    have le := bound p hp
    rw [repr] at le
    change a*Real.cos s+b*Real.sin s ≤ h s at le
    change a*Real.cos t+b*Real.sin t = h t at ht
    dsimp only [f]
    linarith
  have slope := hmin.hasDerivAt_eq_zero
    ((dh t).sub (((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)))
  change a*Real.cos t+b*Real.sin t=h t at ht
  have dg : a*(-Real.sin t)+b*Real.cos t=g t := by linarith
  have same : o+envelope h g t = p := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, envelope, ←ht, ←dg] <;> dsimp [a,b]
    · linear_combination (p.1-o.1)*(Real.sin_sq_add_cos_sq t)
    · linear_combination (p.2-o.2)*(Real.sin_sq_add_cos_sq t)
  rwa [same]

private def fiber (K : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := Prod.mk x ⁻¹' K

private theorem fiber_compact {K : Set (ℝ × ℝ)} (hc : IsCompact K) (x : ℝ) :
    IsCompact (fiber K x) := by
  have eq : fiber K x = Prod.snd '' (K ∩ {p : ℝ × ℝ | p.1=x}) := by
    ext y
    constructor
    · intro h; exact ⟨(x,y),⟨h,rfl⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨hp,rfl⟩,rfl⟩
      exact hp
  rw [eq]
  exact (hc.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

private theorem fiber_interval {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hv : Convex ℝ K)
    {x : ℝ} (hn : (fiber K x).Nonempty) :
    fiber K x = Icc (sInf (fiber K x)) (sSup (fiber K x)) := by
  have compact := fiber_compact hc x
  have cv : Convex ℝ (fiber K x) := by
    intro p hp q hq a b ha hb hab
    have z := hv hp hq ha hb hab
    change (a*x+b*x,a*p+b*q) ∈ K at z
    rwa [← add_mul, hab, one_mul] at z
  exact Set.Subset.antisymm (fun _ hy => ⟨csInf_le compact.bddBelow hy, le_csSup compact.bddAbove hy⟩)
    (cv.ordConnected.out (compact.sInf_mem hn) (compact.sSup_mem hn))

private theorem area_of_sections {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (hv : Convex ℝ K) {s : Set ℝ} (hs : MeasurableSet s)
    (nonempty : ∀ x, (fiber K x).Nonempty ↔ x ∈ s)
    (hi : IntegrableOn (fun x => sSup (fiber K x)) s)
    (lo : IntegrableOn (fun x => sInf (fiber K x)) s) :
    volume K = ENNReal.ofReal ((∫ x in s, sSup (fiber K x)) - ∫ x in s, sInf (fiber K x)) := by
  rw [← integral_sub hi lo, ofReal_integral_eq_lintegral_ofReal
    (f := fun x => sSup (fiber K x) - sInf (fiber K x)) (hi.sub lo)
    ((ae_restrict_mem hs).mono fun x hx => sub_nonneg.mpr (csInf_le_csSup
      ((nonempty x).2 hx) (fiber_compact hc x).bddBelow (fiber_compact hc x).bddAbove))]
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hc.measurableSet, ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  change volume (fiber K x) = _
  by_cases hx : x ∈ s
  · rw [fiber_interval hc hv ((nonempty x).2 hx), Real.volume_Icc, indicator_of_mem hx]
  · have empty : fiber K x = ∅ := not_nonempty_iff_eq_empty.mp (fun h => hx ((nonempty x).1 h))
    rw [empty, measure_empty, indicator_of_notMem hx]

/-- Slice K vertically along its two normal-angle arcs. Vanishing horizontal
speed causes no difficulty in the monotone change-of-variables theorem. -/
private theorem area_of_arcs {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (hv : Convex ℝ K) (X Y V : ℝ → ℝ) (dX : ∀ t, HasDerivAt X (V t) t)
    (cV : Continuous V) (cY : Continuous Y) (period : X (2*Real.pi) = X 0)
    (dec : AntitoneOn X (Icc 0 Real.pi)) (inc : MonotoneOn X (Icc Real.pi (2*Real.pi)))
    (full : ∀ x, (fiber K x).Nonempty ↔ x ∈ Icc (X Real.pi) (X 0))
    (upper : ∀ t ∈ Icc 0 Real.pi, -V t * sSup (fiber K (X t)) = -V t * Y t)
    (lower : ∀ t ∈ Icc Real.pi (2*Real.pi), V t * sInf (fiber K (X t)) = V t * Y t) :
    volume K = ENNReal.ofReal (-(∫ t in 0..2*Real.pi, V t * Y t)) := by
  let s := Icc (X Real.pi) (X 0)
  have h0 := Real.pi_pos.le
  have h2 : Real.pi ≤ 2*Real.pi := by linarith [Real.pi_pos]
  have cX := continuous_iff_continuousAt.mpr fun t => (dX t).continuousAt
  have img1 : X '' Icc 0 Real.pi = s := cX.continuousOn.image_Icc_of_antitoneOn h0 dec
  have img2 : X '' Icc Real.pi (2*Real.pi) = s := by
    rw [cX.continuousOn.image_Icc_of_monotoneOn h2 inc, period]
  have high : IntegrableOn (fun x => sSup (fiber K x)) s := by
    rw [←img1, integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Icc
      (fun t _ => (dX t).hasDerivWithinAt) dec]
    exact (integrableOn_congr_fun upper measurableSet_Icc).2
      ((cV.neg.mul cY).continuousOn.integrableOn_Icc)
  have low : IntegrableOn (fun x => sInf (fiber K x)) s := by
    rw [←img2, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Icc
      (fun t _ => (dX t).hasDerivWithinAt) inc]
    exact (integrableOn_congr_fun lower measurableSet_Icc).2
      ((cV.mul cY).continuousOn.integrableOn_Icc)
  have itop : (∫ x in s, sSup (fiber K x)) = -(∫ t in 0..Real.pi, V t * Y t) := by
    rw [← img1, integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Icc
      (fun t _ => (dX t).hasDerivWithinAt) dec]
    change (∫ t in Icc 0 Real.pi, -V t * sSup (fiber K (X t))) = _
    rw [setIntegral_congr_fun measurableSet_Icc upper]
    simp only [neg_mul, integral_neg, intervalIntegral.integral_of_le h0, integral_Icc_eq_integral_Ioc]
  have ibot : (∫ x in s, sInf (fiber K x)) = ∫ t in Real.pi..2*Real.pi, V t * Y t := by
    rw [← img2, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Icc
      (fun t _ => (dX t).hasDerivWithinAt) inc]
    change (∫ t in Icc Real.pi (2*Real.pi), V t * sInf (fiber K (X t))) = _
    rw [setIntegral_congr_fun measurableSet_Icc lower, intervalIntegral.integral_of_le h2,
      integral_Icc_eq_integral_Ioc]
  rw [area_of_sections hc hv measurableSet_Icc full high low, itop, ibot,
    ← intervalIntegral.integral_add_adjacent_intervals (f := fun t => V t*Y t)
      (a := 0) (b := Real.pi) (c := 2*Real.pi) ((cV.mul cY).intervalIntegrable _ _)
      ((cV.mul cY).intervalIntegrable _ _)]
  congr 1
  ring

/-- The ordinary planar Lebesgue area from the support function and the
radius of curvature. No strict curvature hypothesis is needed. -/
theorem volume_support_integral {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hv : Convex ℝ K)
    (hn : K.Nonempty) (o : ℝ × ℝ) {h g r : ℝ → ℝ}
    (repr : ∀ t, supportAt K o t=h t) (dh : ∀ t, HasDerivAt h (g t) t)
    (dg : ∀ t, HasDerivAt g (r t-h t) t) (cr : Continuous r) (hr : ∀ t, 0 ≤ r t)
    (ph : h (2*Real.pi)=h 0) (pg : g (2*Real.pi)=g 0) :
    volume K = ENNReal.ofReal ((∫ t in 0..2*Real.pi, h t*r t)/2) := by
  let P := fun t => o + envelope h g t
  let X := fun t => (P t).1
  let Y := fun t => (P t).2
  let V := fun t => -(r t)*Real.sin t
  let W := fun t => r t*Real.cos t
  have dx (t : ℝ) : HasDerivAt X (V t) t := (envelope_fst_deriv t (dh t) (dg t)).const_add o.1
  have dy (t : ℝ) : HasDerivAt Y (W t) t := (envelope_snd_deriv t (dh t) (dg t)).const_add o.2
  have cx : Continuous X := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  have cy : Continuous Y := continuous_iff_continuousAt.mpr fun t => (dy t).continuousAt
  have ch : Continuous h := continuous_iff_continuousAt.mpr fun t => (dh t).continuousAt
  have cv : Continuous V := cr.neg.mul Real.continuous_sin
  have ends : P (2*Real.pi)=P 0 := by simp [P, envelope, ph, pg]
  have px : X (2*Real.pi)=X 0 := congrArg Prod.fst ends
  have py : Y (2*Real.pi)=Y 0 := congrArg Prod.snd ends
  have mem (t : ℝ) : (X t,Y t) ∈ K := envelope_mem hc hn o repr dh t
  have bound (t : ℝ) (p : ℝ × ℝ) (hp : p ∈ K) : proj (p-o) t ≤ h t := by
    obtain ⟨_,_,_,le⟩ := support_max hc hn o t
    rw [← repr]
    exact le p hp
  have hit (t : ℝ) : proj (P t-o) t = h t := by simp [P,proj_envelope]
  have side (t y : ℝ) (hy : y ∈ fiber K (X t)) : (y-Y t)*Real.sin t ≤ 0 := by
    have le := bound t (X t,y) hy
    have eq := hit t
    change (X t-o.1)*Real.cos t+(y-o.2)*Real.sin t ≤ h t at le
    change (X t-o.1)*Real.cos t+(Y t-o.2)*Real.sin t = h t at eq
    linarith only [le,eq]
  have negsin {t : ℝ} (ht : t ∈ Icc Real.pi (2*Real.pi)) : Real.sin t ≤ 0 := by
    rw [← Real.sin_sub_two_pi t]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])
  have dec : AntitoneOn X (Icc 0 Real.pi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cx.continuousOn
      (fun t _ => (dx t).differentiableAt.differentiableWithinAt)
    intro t ht
    have z := interior_subset ht
    rw [(dx t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr t))
      (Real.sin_nonneg_of_nonneg_of_le_pi z.1 z.2)
  have inc : MonotoneOn X (Icc Real.pi (2*Real.pi)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cx.continuousOn
      (fun t _ => (dx t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(dx t).deriv]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hr t)) (negsin (interior_subset ht))
  have full (x : ℝ) : (fiber K x).Nonempty ↔ x ∈ Icc (X Real.pi) (X 0) := by
    constructor
    · rintro ⟨y,hy⟩
      have l := bound Real.pi (x,y) hy
      have u := bound 0 (x,y) hy
      simp [proj] at l u
      simp only [X,P,envelope,Prod.fst_add,Real.cos_pi,Real.sin_pi,Real.cos_zero,Real.sin_zero,
        mul_neg_one,mul_zero,sub_zero,mul_one,mem_Icc]
      constructor <;> linarith
    · intro hx
      obtain ⟨t,_,rfl⟩ := intermediate_value_Icc' Real.pi_pos.le cx.continuousOn hx
      exact ⟨Y t,mem t⟩
  have high (t : ℝ) (ht : t ∈ Icc 0 Real.pi) :
      -V t*sSup (fiber K (X t)) = -V t*Y t := by
    rcases (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2).eq_or_lt with z | pos
    · simp [V,← z]
    · have maxY : IsGreatest (fiber K (X t)) (Y t) := by
        refine ⟨mem t,fun y hy => le_of_not_gt fun hlt => ?_⟩
        exact (not_lt_of_ge (side t y hy)) (mul_pos (sub_pos.mpr hlt) pos)
      rw [maxY.csSup_eq]
  have low (t : ℝ) (ht : t ∈ Icc Real.pi (2*Real.pi)) :
      V t*sInf (fiber K (X t)) = V t*Y t := by
    rcases (negsin ht).eq_or_lt with z | neg
    · simp [V,z]
    · have minY : IsLeast (fiber K (X t)) (Y t) := by
        refine ⟨mem t,fun y hy => le_of_not_gt fun hlt => ?_⟩
        exact (not_lt_of_ge (side t y hy)) (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) neg)
      rw [minY.csInf_eq]
  rw [area_of_arcs hc hv X Y V dx cv cy px dec inc full high low]
  have deriv_prod (t : ℝ) : HasDerivAt (fun s => (X s-o.1)*(Y s+o.2))
      (h t*r t + 2*(V t*Y t)) t := by
    convert ((dx t).sub_const o.1).mul ((dy t).add_const o.2) using 1 <;> first | rfl | skip
    have eq := hit t
    change (X t-o.1)*Real.cos t + (Y t-o.2)*Real.sin t=h t at eq
    dsimp [V,W]
    linear_combination -(r t)*eq
  have J := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2*Real.pi) (fun t _ => deriv_prod t)
    (((ch.mul cr).add (continuous_const.mul (cv.mul cy))).intervalIntegrable _ _)
  rw [px,py,sub_self,intervalIntegral.integral_add (f := fun t => h t*r t)
    (g := fun t => 2*(V t*Y t)) ((ch.mul cr).intervalIntegrable _ _)
    ((continuous_const.mul (cv.mul cy)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at J
  congr 1
  linarith

end
end MO136061.Area

end

section

/-! Exact Fourier evaluation of the support-area integral in MO 136061. -/

open Set MeasureTheory
open MO136061.Geometry

namespace MO136061.FourierEnergy
noncomputable section

private def mode (j : ℕ) (a b t : ℝ) := a*Real.cos (j*t)+b*Real.sin (j*t)
private def velocity (j : ℕ) (a b t : ℝ) := (j : ℝ)*(b*Real.cos (j*t)-a*Real.sin (j*t))

private theorem dm (j : ℕ) (a b t : ℝ) :
    HasDerivAt (mode j a b) (velocity j a b t) t := by
  have k := (hasDerivAt_id t).const_mul (j : ℝ)
  convert (((Real.hasDerivAt_cos _).comp t k).const_mul a).add
    (((Real.hasDerivAt_sin _).comp t k).const_mul b) using 1 <;>
    first | rfl | (dsimp [velocity]; ring)

private theorem dv (j : ℕ) (a b t : ℝ) :
    HasDerivAt (velocity j a b) (-((j : ℝ)^2)*mode j a b t) t := by
  have k := (hasDerivAt_id t).const_mul (j : ℝ)
  convert ((((Real.hasDerivAt_cos _).comp t k).const_mul b).sub
    (((Real.hasDerivAt_sin _).comp t k).const_mul a)).const_mul (j : ℝ) using 1 <;>
    first | rfl | (dsimp [mode]; ring)

private theorem sin_end (j : ℕ) : Real.sin (j*(2*Real.pi))=0 := by
  simpa only [zero_add,Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 j

private theorem cm (j : ℕ) (a b : ℝ) : Continuous (mode j a b) :=
  continuous_iff_continuousAt.mpr fun t => (dm j a b t).continuousAt

private theorem orthogonal {i j : ℕ} (ne : i ≠ j) (a b c d : ℝ) :
    (∫ t in 0..2*Real.pi, mode i a b t*mode j c d t)=0 := by
  let k := (i : ℝ)^2-(j : ℝ)^2
  have dk (t : ℝ) : HasDerivAt
      (fun t => mode i a b t*velocity j c d t - velocity i a b t*mode j c d t)
      (k*(mode i a b t*mode j c d t)) t := by
    convert ((dm i a b t).mul (dv j c d t)).sub ((dv i a b t).mul (dm j c d t)) using 1 <;>
      first | rfl | (dsimp only [k]; ring)
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=2*Real.pi)
    (fun t _ => dk t) ((continuous_const.mul ((cm i a b).mul (cm j c d))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at integ
  have eq : k*(∫ t in 0..2*Real.pi, mode i a b t*mode j c d t)=0 := by
    simpa only [mode,velocity,sin_end,Real.cos_nat_mul_two_pi,mul_zero,Real.cos_zero,
      Real.sin_zero,mul_one,add_zero,sub_zero,sub_self] using integ
  apply (mul_eq_zero.mp eq).resolve_left
  intro zero
  have heq : (i : ℝ)^2=(j : ℝ)^2 := sub_eq_zero.mp zero
  have he := (sq_eq_sq₀ (Nat.cast_nonneg i) (Nat.cast_nonneg j)).mp heq
  exact ne (by exact_mod_cast he)

private theorem squared_mode {j : ℕ} (nz : j ≠ 0) (a b : ℝ) :
    (∫ t in 0..2*Real.pi, mode j a b t*mode j a b t) = Real.pi*(a^2+b^2) := by
  have id' (t : ℝ) : HasDerivAt (fun t => mode j a b t*velocity j a b t)
      ((j : ℝ)^2*((a^2+b^2)-2*(mode j a b t*mode j a b t))) t := by
    convert (dm j a b t).mul (dv j a b t) using 1 <;> first | rfl | skip
    dsimp only [mode,velocity]
    linear_combination -((j : ℝ)^2*(a^2+b^2))*(Real.sin_sq_add_cos_sq ((j : ℝ)*t))
  have cont := (cm j a b).mul (cm j a b)
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=2*Real.pi)
    (fun t _ => id' t) ((continuous_const.mul (continuous_const.sub
      (continuous_const.mul cont))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (f := fun _ => a^2+b^2) (g := fun t => 2*(mode j a b t*mode j a b t))
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul cont).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul] at integ
  have eq : (j : ℝ)^2*((2*Real.pi)*(a^2+b^2)-2*(∫ t in 0..2*Real.pi,
      mode j a b t*mode j a b t))=0 := by
    simpa only [mode,velocity,sin_end,Real.cos_nat_mul_two_pi,mul_zero,Real.cos_zero,
      Real.sin_zero,mul_one,add_zero,sub_zero,sub_self,smul_eq_mul] using integ
  have pos : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nz
  have z := (mul_eq_zero.mp eq).resolve_left (pow_pos pos 2).ne'
  linarith

def energy (N : ℕ) (a b : ℕ → ℝ) := ∑ j ∈ Finset.range (N+1),
  ((j : ℝ)^2-1)*(a j^2+b j^2)

/-- Orthogonality converts the geometric area integral to the energy used in H1. -/
theorem support_integral (N : ℕ) (a b : ℕ → ℝ) (hb : b 0=0) :
    (∫ t in 0..2*Real.pi, wave N a b t * radius N a b t) =
        Real.pi * (a 0^2 - energy N a b) := by
  let m := fun j => mode j (a j) (b j)
  let s := Finset.range (N+1)
  let diag := fun (j : ℕ) => if j=0 then 2*Real.pi*a 0^2 else Real.pi*(a j^2+b j^2)
  have gram (i j : ℕ) : (∫ t in 0..2*Real.pi, m i t*m j t) = if i=j then diag j else 0 := by
    by_cases ij : i=j
    · subst i
      by_cases j0 : j=0
      · subst j; simp [m,mode,diag,intervalIntegral.integral_const,smul_eq_mul]; ring
      · simpa [m,diag,j0] using squared_mode j0 (a j) (b j)
    · simpa [ij,m] using orthogonal ij (a i) (b i) (a j) (b j)
  have column (j : ℕ) (hj : j ∈ s) :
      (∫ t in 0..2*Real.pi, wave N a b t*((1-(j : ℝ)^2)*m j t)) = (1-(j : ℝ)^2)*diag j := by
    calc
      _ = (1-(j : ℝ)^2)*(∫ t in 0..2*Real.pi, ∑ i ∈ s, m i t*m j t) := by
        rw [←intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        change (∑ i ∈ s, m i t)*(_*m j t)=_*(∑ i ∈ s, m i t*m j t)
        rw [←Finset.sum_mul]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum (f := fun i t => m i t*m j t) (fun i _ =>
          ((cm i (a i) (b i)).mul (cm j (a j) (b j))).intervalIntegrable _ _)]
        simp [gram,hj]
  have parts : (∫ t in 0..2*Real.pi, wave N a b t * radius N a b t) =
      ∑ j ∈ s, (1-(j : ℝ)^2)*diag j := by
    simp only [radius,Finset.mul_sum]
    change (∫ t in 0..2*Real.pi, ∑ j ∈ s, wave N a b t*((1-(j : ℝ)^2)*m j t)) = _
    rw [intervalIntegral.integral_finsetSum (f := fun (j : ℕ) t => wave N a b t*((1-(j : ℝ)^2)*m j t)) (fun j _ =>
      ((continuous_iff_continuousAt.mpr fun t => (wave_deriv N a b t).continuousAt).mul
        (continuous_const.mul (cm j (a j) (b j)))).intervalIntegrable _ _)]
    exact Finset.sum_congr rfl column
  rw [parts]
  calc
    _ = ∑ j ∈ s, Real.pi*((if j=0 then a 0^2 else 0)-((j : ℝ)^2-1)*(a j^2+b j^2)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j=0 <;> simp [diag,h,hb] <;> ring
    _ = _ := by simp [← Finset.mul_sum, Finset.sum_sub_distrib, s,energy]

/-- Parseval's identity for a trigonometric polynomial with zero constant term. -/
theorem parseval (N : ℕ) (a b : ℕ → ℝ) (ha : a 0=0) (hb : b 0=0) :
    (∫ t in 0..2*Real.pi, wave N a b t ^ 2) =
      Real.pi * ∑ j ∈ Finset.range (N+1), (a j^2+b j^2) := by
  let m := fun j => mode j (a j) (b j)
  let s := Finset.range (N+1)
  have gram (i j : ℕ) : (∫ t in 0..2*Real.pi, m i t*m j t) =
      if i=j then Real.pi*(a j^2+b j^2) else 0 := by
    by_cases eq : i=j
    · subst i
      by_cases zero : j=0
      · subst j; simp [m,mode,ha,hb]
      · simpa [m] using squared_mode zero (a j) (b j)
    · simpa [eq,m] using orthogonal eq (a i) (b i) (a j) (b j)
  have column (j : ℕ) (hj : j∈s) :
      (∫ t in 0..2*Real.pi, wave N a b t*m j t)=Real.pi*(a j^2+b j^2) := by
    simp only [wave,Finset.sum_mul]
    change (∫ t in 0..2*Real.pi, ∑ i ∈ s, m i t*m j t)=_
    rw [intervalIntegral.integral_finsetSum (f:=fun i t => m i t*m j t)
      (fun i _ => ((cm i _ _).mul (cm j _ _)).intervalIntegrable _ _)]
    simp [gram,hj]
  have expand (t : ℝ) : wave N a b t ^ 2 = ∑ j ∈ s, wave N a b t*m j t := by
    rw [←Finset.mul_sum,pow_two]; rfl
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (f:=fun (j:ℕ) t => wave N a b t * m j t)
    (fun j _ => ((continuous_iff_continuousAt.mpr fun t => (wave_deriv N a b t).continuousAt).mul
      (cm j _ _)).intervalIntegrable _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl column

end
end MO136061.FourierEnergy

end

section

/-! Discharge the geometric hypothesis of the MO 136061 reduction. -/

open Set MeasureTheory OMA.S_mo_136061
open MO136061.Geometry MO136061.Area MO136061.FourierEnergy

namespace MO136061
noncomputable section

private theorem wave_end (N : ℕ) (a b : ℕ → ℝ) : wave N a b (2*Real.pi)=wave N a b 0 := by
  have last (j : ℕ) : Real.sin (j*(2*Real.pi))=0 := by
    simpa only [zero_add,Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 j
  simp [wave,last,Real.cos_nat_mul_two_pi]

theorem area_energy {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (o : ℝ × ℝ) (N : ℕ) (a b : ℕ → ℝ) (repr : ∀ t, supportAt K o t=wave N a b t)
    (hb : b 0=0) (hr : ∀ t, 0≤radius N a b t) :
    volume K = ENNReal.ofReal (Real.pi/2*(a 0^2-energy N a b)) := by
  have cr : Continuous (radius N a b) := by unfold radius; fun_prop
  rw [volume_support_integral hc hv hn o repr (wave_deriv N a b) (slope_deriv N a b)
    cr hr (wave_end N a b) (wave_end N _ _), support_integral N a b hb]
  congr 1
  ring

theorem geometric_step : OMA.R_mo_136061_R1.H1 := by
  unfold OMA.R_mo_136061_R1.H1
  intro w N
  dsimp only
  intro _ K hw kad min o a b repr ha hb _ _ _ A B fab
  obtain ⟨hA,hB,_,_,evenAB,rAB⟩ := fab
  obtain ⟨feas,sup⟩ := realize hw A B hA evenAB rAB
  have vK := area_energy kad.1 kad.2.1 (kad.2.2.1.mono interior_subset) o N a b repr hb
    (OMA.R_mo_136061_R1.curvature_nonneg kad.1 (kad.2.2.1.mono interior_subset) N o a b repr)
  have vL := area_energy feas.1 feas.2.1 (feas.2.2.1.mono interior_subset) 0 N A B sup hB rAB
  have pos := Measure.measure_pos_of_nonempty_interior volume feas.2.2.1
  have vol := min _ feas
  rw [vK,vL] at vol
  rw [vL,ENNReal.ofReal_pos] at pos
  have le := (ENNReal.ofReal_le_ofReal_iff pos.le).mp vol
  rw [ha,hA] at le
  have base := le_of_mul_le_mul_left le (by positivity : 0 < Real.pi/2)
  change energy N A B ≤ energy N a b
  linarith

end
end MO136061

end

section

/-! Fourier normalization at arbitrary cutoff for MO 136061. -/

open MO136061.Geometry MO136061.FourierEnergy

namespace MO136061.Normalized
noncomputable section

def Centered (N : ℕ) (a b : ℕ → ℝ) : Prop :=
  a 0 = 0 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
    ∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0

def Ball (N : ℕ) (a b : ℕ → ℝ) : Prop :=
  Centered N a b ∧ ∀ t, |wave N a b t| ≤ 1

def Feasible (w : ℝ) (N : ℕ) (a b : ℕ → ℝ) : Prop :=
  a 0 = w/2 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
    (∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧ ∀ t, 0 ≤ radius N a b t

def weight (j : ℕ) : ℝ := 8 / ((j : ℝ)^2-1)

def score (N : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), weight j*(a j^2+b j^2)

def coeff (w : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j=0 then 0 else 2/w*(1-(j : ℝ)^2)*a j

def recover (w z : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j=0 then z else (w/2)/(1-(j : ℝ)^2)*a j

theorem radius_eq {w : ℝ} (hw : 0 < w) {N : ℕ} {a b : ℕ → ℝ}
    (ha : a 0=w/2) (t : ℝ) :
    radius N a b t = (w/2)*(1+wave N (coeff w a) (coeff w b) t) := by
  unfold radius wave
  rw [mul_add, Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range (N+1), ((if j=0 then w/2 else 0) +
        (w/2)*(coeff w a j*Real.cos (j*t)+coeff w b j*Real.sin (j*t))) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j=0
      · subst j; simp [coeff,ha]
      · simp only [coeff,h,if_false,zero_add]; field_simp [hw.ne']
    _ = _ := by simp [Finset.sum_add_distrib]

theorem coeff_centered (w : ℝ) {N : ℕ} {a b : ℕ → ℝ}
    (he : ∀ j ≤ N, 0 < j → Even j → a j=0 ∧ b j=0) :
    Centered N (coeff w a) (coeff w b) := by
  refine ⟨by simp [coeff],by simp [coeff],by simp [coeff],by simp [coeff],?_⟩
  intro j hj hp ho
  obtain ⟨x,y⟩ := he j hj hp ho
  simp [coeff,x,y]

theorem normalize {w : ℝ} (hw : 0 < w) {N : ℕ} {a b : ℕ → ℝ}
    (hf : Feasible w N a b) : Ball N (coeff w a) (coeff w b) := by
  obtain ⟨ha,_,_,_,he,hr⟩ := hf
  have hc := coeff_centered w he
  refine ⟨hc, fun t => (abs_le).mpr ?_⟩
  have lower (s : ℝ) : -1 ≤ wave N (coeff w a) (coeff w b) s := by
    have h := hr s
    rw [radius_eq hw ha] at h
    have z := nonneg_of_mul_nonneg_right h (by positivity : 0 < w/2)
    linarith
  have per := wave_width (w:=0) (by simpa using hc.1) hc.2.2.2.2 t
  exact ⟨lower t, by linarith [lower (t+Real.pi)]⟩

private theorem ne_weight {j : ℕ} (hj : 2 ≤ j) : 1-(j : ℝ)^2 ≠ 0 := by
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  nlinarith [sq_nonneg ((j:ℝ)-1)]

theorem coeff_recover {w : ℝ} (hw : 0 < w) (z : ℝ)
    {a : ℕ → ℝ} (h0 : a 0=0) (h1 : a 1=0) :
    coeff w (recover w z a) = a := by
  funext j
  rcases j with _ | _ | j
  · simp [coeff,h0]
  · simp [coeff,h1]
  · have h := ne_weight (j:=j+2) (by omega)
    simp only [coeff,recover,Nat.add_eq_zero_iff,reduceCtorEq,and_false,if_false]
    field_simp [hw.ne',h]

theorem realize_ball {w : ℝ} (hw : 0<w) {N : ℕ} {a b : ℕ → ℝ}
    (hf : Ball N a b) : Feasible w N (recover w (w/2) a) (recover w 0 b) := by
  obtain ⟨⟨a0,b0,a1,b1,he⟩,bound⟩ := hf
  have c0 : recover w (w/2) a 0=w/2 := by simp [recover]
  refine ⟨c0,by simp [recover],by simp [recover],by simp [recover],?_,?_⟩
  · intro j hj hp hje
    obtain ⟨x,y⟩ := he j hj hp hje
    simp [recover,hp.ne',x,y]
  · intro t
    rw [radius_eq hw c0, coeff_recover hw _ a0 a1,coeff_recover hw _ b0 b1]
    exact mul_nonneg (by positivity) (by linarith [(abs_le.mp (bound t)).1])

theorem energy_score {w : ℝ} (hw : 0<w) {N : ℕ} {a b : ℕ → ℝ}
    (ha : a 0=w/2) (hb : b 0=0) :
    energy N a b = -(w/2)^2 + (w^2/32)*score N (coeff w a) (coeff w b) := by
  unfold energy score
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range (N+1), ((if j=0 then -(w/2)^2 else 0) +
        w^2/32*(weight j*((coeff w a j)^2+(coeff w b j)^2))) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases j with _ | _ | j
      · simp [ha,hb,coeff]
      · simp [coeff,weight]
      · have h := ne_weight (j:=j+2) (by omega)
        have h' : ((j+2:ℕ):ℝ)^2-1 ≠ 0 := by intro e; apply h; linarith
        simp only [weight,coeff,Nat.add_eq_zero_iff,reduceCtorEq,and_false,if_false,zero_add]
        field_simp [hw.ne',h']
        <;> ring
    _ = _ := by simp [Finset.sum_add_distrib]

def Maximal (N : ℕ) (a b : ℕ → ℝ) : Prop :=
  ∀ c d, Ball N c d → score N c d ≤ score N a b

theorem maximal_normalized {w : ℝ} (hw : 0<w) {N : ℕ} {a b : ℕ → ℝ}
    (hf : Feasible w N a b)
    (hm : ∀ A B, Feasible w N A B → energy N A B ≤ energy N a b) :
    Maximal N (coeff w a) (coeff w b) := by
  intro c d hc
  have f := realize_ball hw hc
  have h := hm _ _ f
  rw [energy_score hw f.1 f.2.1,energy_score hw hf.1 hf.2.1,
    coeff_recover hw _ hc.1.1 hc.1.2.2.1,
    coeff_recover hw _ hc.1.2.1 hc.1.2.2.2.1] at h
  exact le_of_mul_le_mul_left (le_of_add_le_add_left h) (by positivity : 0<w^2/32)

def Phased (N : ℕ) (a b : ℕ → ℝ) : Prop :=
  ∃ φ : ℝ, ∀ j ∈ Finset.range (N+1), b j*Real.cos (j*φ)=a j*Real.sin (j*φ)

theorem restore_phase {w : ℝ} (hw : 0<w) {N : ℕ} {a b : ℕ → ℝ}
    (hf : Feasible w N a b) (hp : Phased N (coeff w a) (coeff w b)) : Phased N a b := by
  obtain ⟨φ,h⟩ := hp
  refine ⟨φ,fun j hj => ?_⟩
  rcases j with _ | _ | j
  · simp [hf.2.1]
  · simp [hf.2.2.1,hf.2.2.2.1]
  · have e := h (j+2) hj
    have hk := ne_weight (j:=j+2) (by omega)
    simp only [coeff,Nat.add_eq_zero_iff,reduceCtorEq,and_false,if_false,mul_assoc] at e
    exact mul_left_cancel₀ (div_ne_zero (by norm_num) hw.ne') e |> mul_left_cancel₀ hk

theorem phases_suffice (h : ∀ N, 5 ≤ N → ∀ a b, Ball N a b → Maximal N a b → Phased N a b) :
    OMA.R_mo_136061_R1.H2 := by
  intro w N
  dsimp only
  intro hn hw a b hf hm _
  exact restore_phase hw hf (h N hn _ _ (normalize hw hf) (maximal_normalized hw hf hm))

end
end MO136061.Normalized

end

section

/-! Rotations, the Parseval budget, and a lower bound for the optimal energy. -/

open MO136061.Geometry MO136061.FourierEnergy MO136061.Normalized MeasureTheory

namespace MO136061.FourierBall
noncomputable section

theorem budget {N : ℕ} {a b : ℕ → ℝ} (hf : Ball N a b) :
    ∑ j ∈ Finset.range (N+1), (a j^2+b j^2) ≤ 2 := by
  have cw := continuous_iff_continuousAt.mpr (fun t => (wave_deriv N a b t).continuousAt)
  have h := intervalIntegral.integral_mono (a:=0) (b:=2*Real.pi) (μ:=volume)
    (by positivity) ((cw.pow 2).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (g:=fun _ => (1:ℝ)) (fun t => by
      simpa using (sq_le_sq' (abs_le.mp (hf.2 t)).1 (abs_le.mp (hf.2 t)).2))
  change (∫ t in 0..2*Real.pi, wave N a b t ^ 2) ≤ (∫ _t : ℝ in 0..2*Real.pi, 1) at h
  rw [parseval N a b hf.1.1 hf.1.2.1,intervalIntegral.integral_const] at h
  simp only [sub_zero,smul_eq_mul,mul_one] at h
  rw [mul_comm 2 Real.pi] at h
  exact le_of_mul_le_mul_left h Real.pi_pos

def cosine (φ : ℝ) (a b : ℕ → ℝ) (j : ℕ) :=
  a j * Real.cos (j*φ) + b j * Real.sin (j*φ)

def sine (φ : ℝ) (a b : ℕ → ℝ) (j : ℕ) :=
  b j * Real.cos (j*φ) - a j * Real.sin (j*φ)

theorem rotate_wave (φ : ℝ) (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    wave N (cosine φ a b) (sine φ a b) t = wave N a b (φ+t) := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [cosine,sine,mul_add,Real.cos_add,Real.sin_add]
  ring

theorem rotate_sq (φ : ℝ) (a b : ℕ → ℝ) (j : ℕ) :
    cosine φ a b j^2+sine φ a b j^2=a j^2+b j^2 := by
  unfold cosine sine
  linear_combination ((a j)^2+(b j)^2)*(Real.sin_sq_add_cos_sq (j*φ))

theorem rotated_ball {N : ℕ} {a b : ℕ → ℝ} (hf : Ball N a b) (φ : ℝ) :
    Ball N (cosine φ a b) (sine φ a b) := by
  obtain ⟨⟨a0,b0,a1,b1,he⟩,bound⟩ := hf
  refine ⟨⟨by simp [cosine,a0,b0],by simp [sine,a0,b0],
    by simp [cosine,a1,b1],by simp [sine,a1,b1],?_⟩,?_⟩
  · intro j hj hp ho
    obtain ⟨x,y⟩ := he j hj hp ho
    simp [cosine,sine,x,y]
  · intro t
    rw [rotate_wave]
    exact bound _

theorem rotate_score (φ : ℝ) (N : ℕ) (a b : ℕ → ℝ) :
    score N (cosine φ a b) (sine φ a b)=score N a b := by
  simp only [score,rotate_sq]

theorem orient (a b : ℕ → ℝ) :
    ∃ φ, 0 ≤ cosine φ a b 3 ∧ sine φ a b 3=0 := by
  let z : ℂ := ⟨a 3,b 3⟩
  have hc : ‖z‖*Real.cos z.arg=a 3 := Complex.norm_mul_cos_arg z
  have hs : ‖z‖*Real.sin z.arg=b 3 := Complex.norm_mul_sin_arg z
  refine ⟨z.arg/3,?_,?_⟩
  · have e : cosine (z.arg/3) a b 3=‖z‖ := by
      simp only [cosine,Nat.cast_ofNat,show (3:ℝ)*(z.arg/3)=z.arg by ring]
      rw [←hc,←hs]
      linear_combination ‖z‖*(Real.sin_sq_add_cos_sq z.arg)
    rw [e]; positivity
  · simp only [sine,Nat.cast_ofNat,show (3:ℝ)*(z.arg/3)=z.arg by ring]
    rw [←hc,←hs]; ring

def third (j : ℕ) : ℝ := if j=3 then 1 else 0

theorem third_ball (N : ℕ) (hn : 3≤N) : Ball N third 0 := by
  refine ⟨⟨by simp [third],rfl,by simp [third],rfl,?_⟩,?_⟩
  · intro j _ _ hj
    have ne : j≠3 := by intro eq; subst j; exact (by decide : ¬ Even (3:ℕ)) hj
    simp [third,ne]
  · intro t
    have h3 : 3 ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
    have e : wave N third 0 t = Real.cos (3*t) := by
      unfold wave
      rw [Finset.sum_eq_single_of_mem 3 h3]
      · simp [third]
      · intro j _ ne; simp [third,ne]
    rw [e]
    exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

theorem score_ge_one {N : ℕ} (hn : 3 ≤ N) {a b : ℕ → ℝ} (h : Maximal N a b) :
    1 ≤ score N a b := by
  have e : score N third 0=1 := by
    unfold score
    rw [Finset.sum_eq_single_of_mem 3 (Finset.mem_range.mpr (by omega))]
    · norm_num [third,weight]
    · intro j _ ne; simp [third,ne]
  exact e ▸ h _ _ (third_ball N hn)

end
end MO136061.FourierBall

end

section

/-! Positive discrete sampling on a rotated regular polygon. -/

open Complex Finset
open scoped ComplexConjugate

namespace MO136061.Sampling
noncomputable section

private theorem conj_eq_inv {z : ℂ} (h : ‖z‖=1) : conj z = z⁻¹ := by
  rw [Complex.inv_def,←Complex.sq_norm,h]
  norm_num

private theorem orthogonal {m : ℕ} (hm : 0<m) {ζ α : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (ha : ‖α‖=1) {i j : ℕ} (hi : i<m) (hj : j<m) :
    (∑ k ∈ range m, conj ((α*ζ^k)^i) * (α*ζ^k)^j) =
      if i=j then (m:ℂ) else 0 := by
  have ht : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hα : α ≠ 0 := fun e => by simp [e] at ha
  have un (k : ℕ) : ‖α*ζ^k‖=1 := by simp [norm_mul,norm_pow,ha,hζ.norm'_eq_one hm.ne']
  by_cases e : i=j
  · subst j
    have one (k : ℕ) : conj ((α*ζ^k)^i)*(α*ζ^k)^i=1 := by
      rw [conj_eq_inv (by simp only [norm_pow,un,one_pow]),inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero hα (pow_ne_zero _ ht)))]
    simp only [one,if_true]
    simp
  · let b := ζ^j/ζ^i
    have ne : b ≠ 1 := fun e' => e ((hζ.pow_inj hj hi ((div_eq_one_iff_eq (pow_ne_zero _ ht)).mp e')).symm)
    have bm : b^m=1 := by
      rw [show b=ζ^j/ζ^i from rfl,div_pow,pow_right_comm ζ j m,pow_right_comm ζ i m,hζ.pow_eq_one]
      simp
    have orth : ∑ k ∈ range m, b^k=0 := by
      have k := geom_sum_mul b m
      rw [bm,sub_self] at k
      exact (mul_eq_zero.mp k).resolve_right (sub_ne_zero.mpr ne)
    have term (k : ℕ) : conj ((α*ζ^k)^i)*(α*ζ^k)^j=(α^j/α^i)*b^k := by
      rw [conj_eq_inv (by simp only [norm_pow,un,one_pow])]
      dsimp only [b]
      rw [div_pow,mul_pow,mul_pow,pow_right_comm ζ i k,pow_right_comm ζ j k]
      field_simp
    simp only [term,←Finset.mul_sum,orth,mul_zero,if_neg e]

def node (α ζ : ℂ) (k : ℕ) := α*ζ^k

private def kernel (m : ℕ) (z : ℂ) := (∑ i ∈ range m, z^i)/(m:ℂ)

private theorem reproduce {m : ℕ} (hm : 0<m) {ζ α : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (ha : ‖α‖=1) {j : ℕ} (hj : j<m) :
    (∑ k ∈ range m, conj (kernel m (node α ζ k)) * (node α ζ k)^j)=1 := by
  have nz : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [kernel,map_div₀,map_sum,map_natCast,div_mul_eq_mul_div,Finset.sum_mul,
    ←Finset.sum_div]
  rw [Finset.sum_comm]
  have e := Finset.sum_congr (s₁:=range m) rfl (fun i hi => orthogonal hm hζ ha (mem_range.mp hi) hj)
  change (∑ i ∈ range m, ∑ k ∈ range m, conj ((α*ζ^k)^i)*(α*ζ^k)^j)/(m:ℂ)=1
  rw [e]
  simp [hj,nz]

def mass (m : ℕ) (α ζ : ℂ) (k : ℕ) : ℝ := ‖kernel m (node α ζ k)‖^2

private theorem mass_cast (m : ℕ) (α ζ : ℂ) (k : ℕ) :
    (mass m α ζ k:ℂ) = conj (kernel m (node α ζ k)) * kernel m (node α ζ k) := by
  rw [mul_comm,Complex.mul_conj,←Complex.sq_norm]; rfl

theorem moment {m : ℕ} (hm : 0<m) {ζ α : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (ha : ‖α‖=1) {j : ℕ} (hj : j≤m) :
    (∑ k ∈ range m, (mass m α ζ k:ℂ)*(node α ζ k)^j) = 1+(j:ℂ)/(m:ℂ)*(α^m-1) := by
  have nz : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let z := node α ζ
  let H := fun k => kernel m (z k)
  have row {r : ℕ} (hr : r<m) : (∑ k ∈ range m, conj (H k)*(z k)^r)=1 := reproduce hm hζ ha hr
  have base : (∑ k ∈ range m, (mass m α ζ k:ℂ))=1 := by
    simp only [mass_cast]
    change (∑ k ∈ range m, conj (H k)*((∑ r ∈ range m, z k^r)/(m:ℂ)))=1
    simp only [mul_div_assoc',Finset.mul_sum,←Finset.sum_div]
    rw [Finset.sum_comm]
    have e := Finset.sum_congr (s₁:=range m) rfl (fun r hr => row (Finset.mem_range.mp hr))
    rw [e]
    simp [nz]
  have shift (k : ℕ) : H k*(z k-1)=(α^m-1)/(m:ℂ) := by
    change ((∑ r ∈ range m, z k^r)/(m:ℂ))*(z k-1)=_
    rw [div_mul_eq_mul_div,geom_sum_mul]
    simp [z,node,mul_pow,pow_right_comm ζ k m,hζ.pow_eq_one]
  induction j with
  | zero => simpa using base
  | succ r ih =>
    have hr : r<m := by omega
    have step (k : ℕ) :
        (mass m α ζ k:ℂ)*z k^(r+1) =
        (mass m α ζ k:ℂ)*z k^r + ((α^m-1)/(m:ℂ))*(conj (H k)*z k^r) := by
      rw [←shift k,mass_cast,pow_succ]
      change (conj (H k)*H k)*(z k^r*z k)=_*(z k^r)+_*_
      ring
    change (∑ k ∈ range m, (mass m α ζ k:ℂ)*z k^(r+1))=_
    simp_rw [step]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,row hr]
    have prev := ih hr.le
    change (∑ k ∈ range m, (mass m α ζ k:ℂ)*z k^r)=_ at prev
    rw [prev,Nat.cast_succ]
    ring

end
end MO136061.Sampling

end

section

/-! Degree-controlled spectral factors for nonnegative polynomials. -/

open Polynomial Set

namespace MO136061.SpectralFactor
noncomputable section

def quadratic (z : ℂ) : ℝ[X] := (X-C z.re)^2+C (z.im^2)

private theorem qdeg (z : ℂ) : (quadratic z).natDegree=2 := by
  unfold quadratic
  rw [natDegree_add_eq_left_of_degree_lt]
  · simp [natDegree_pow]
  · apply lt_of_le_of_lt degree_C_le
    simp [degree_pow,degree_X_sub_C]

private theorem qeval (z : ℂ) (x : ℝ) :
    (quadratic z).eval x = ‖(x:ℂ)-z‖^2 := by
  simp only [quadratic,eval_add,eval_sub,eval_pow,eval_X,eval_C,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

private theorem root_factor (p : ℝ[X]) (pos : ∀ x, 0 ≤ p.eval x) (deg : 0 < p.natDegree) :
    ∃ z : ℂ, quadratic z ∣ p := by
  by_cases root : ∃ x : ℝ, p.eval x=0
  · obtain ⟨a,ha⟩ := root
    have hm : IsLocalMin (fun x => p.eval x) a := Filter.Eventually.of_forall
      (fun x => by change p.eval a ≤ p.eval x; rw [ha]; exact pos x)
    have hd := hm.hasDerivAt_eq_zero (p.hasDerivAt a)
    obtain ⟨b,hb⟩ := (dvd_iff_isRoot.mpr ha : X-C a ∣ p)
    have hb0 : b.eval a=0 := by
      rw [hb,derivative_mul,derivative_X_sub_C] at hd
      simpa using hd
    obtain ⟨q,hq⟩ := (dvd_iff_isRoot.mpr hb0 : X-C a ∣ b)
    exact ⟨a,q,by rw [hb,hq]; simp [quadratic,pow_two,mul_assoc]⟩
  · obtain ⟨z,hr⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
      (show p.degree≠0 by intro h; exact deg.ne' (natDegree_eq_of_degree_eq_some (n:=0) h))
    have im : z.im ≠ 0 := by
      intro hz
      apply root
      refine ⟨z.re,?_⟩
      have eq : (z.re:ℂ)=z := Complex.ext (by simp) (by simp [hz])
      rw [←eq] at hr
      have he := aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) z.re p
      exact Complex.ofReal_eq_zero.mp (he.symm.trans hr)
    refine ⟨z,?_⟩
    have eq : quadratic z = X^2-C (2*z.re)*X+C (‖z‖^2) := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [quadratic,map_add,map_mul,map_pow,map_ofNat]
      ring
    rw [eq]
    exact p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hr im

/-- A polynomial nonnegative on the real line is the absolute square of
a complex polynomial on that line. The degree bound includes zero. -/
theorem nonnegative_factor (p : ℝ[X]) (pos : ∀ x, 0 ≤ p.eval x) :
    ∃ P : ℂ[X], 2*P.natDegree ≤ p.natDegree ∧
      ∀ x : ℝ, p.eval x=‖P.eval (x:ℂ)‖^2 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases zero : n=0
    · have e := eq_C_of_natDegree_eq_zero (hn.trans zero)
      have nonneg : 0 ≤ p.coeff 0 := by rw [coeff_zero_eq_eval_zero]; exact pos 0
      refine ⟨C (Real.sqrt (p.coeff 0) : ℂ),by simp,fun x => ?_⟩
      conv_lhs => rw [e,eval_C]
      rw [eval_C,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt nonneg]
    obtain ⟨z,q,eq⟩ := root_factor p pos (by omega)
    have pn : p≠0 := by intro h; rw [h,natDegree_zero] at hn; omega
    have zn : quadratic z ≠ 0 := by
      intro h; have e := qdeg z; rw [h,natDegree_zero] at e; contradiction
    have qn : q≠0 := by intro h; apply pn; simp [eq,h]
    have degrees : 2+q.natDegree=n := by
      simpa only [eq,natDegree_mul zn qn,qdeg] using hn
    have identity (x : ℝ) : p.eval x=‖(x:ℂ)-z‖^2*q.eval x := by rw [eq,eval_mul,qeval]
    have off (x : ℝ) (hx : x ≠ z.re) : 0 ≤ q.eval x := by
      have nz : (x:ℂ)-z ≠ 0 := fun h => hx (congrArg Complex.re (sub_eq_zero.mp h))
      exact nonneg_of_mul_nonneg_right ((identity x) ▸ pos x) (pow_pos (norm_pos_iff.mpr nz) 2)
    have nonnegative (x : ℝ) : 0 ≤ q.eval x := by
      by_cases ne : x ≠ z.re
      · exact off x ne
      · have e := not_ne_iff.mp ne
        apply ge_of_tendsto ((q.hasDerivAt x).continuousAt.continuousWithinAt (s:=Ioi x))
        apply Filter.mem_of_superset self_mem_nhdsWithin
        intro y hy
        exact off y (by rw [←e]; exact (show x<y from hy).ne')
    obtain ⟨Q,hQ,eQ⟩ := ih q.natDegree (by omega) q nonnegative rfl
    refine ⟨(X-C z)*Q,?_,fun x => ?_⟩
    · have h : ((X-C z)*Q).natDegree ≤ (X-C z).natDegree+Q.natDegree := natDegree_mul_le
      rw [natDegree_X_sub_C] at h
      omega
    · rw [identity,eQ,eval_mul,eval_sub,eval_X,eval_C,norm_mul,mul_pow]

end
end MO136061.SpectralFactor

end

section

/-! Scalar Fejér–Riesz factorization, with the exact Fourier degree bound. -/

open Polynomial Set Complex
open scoped ComplexConjugate

namespace MO136061.FejerRiesz
noncomputable section

private theorem eval_range {K : Type*} [CommSemiring K] (P : K[X]) (n : ℕ)
    (h : P.natDegree ≤ n) (x : K) :
    P.eval x = ∑ j ∈ Finset.range (n+1), P.coeff j * x^j := by
  conv_lhs => rw [P.as_sum_range' (n+1) (by omega)]
  simp only [eval_finsetSum,eval_monomial]

private def homog (n : ℕ) (P U D : ℂ[X]) :=
  ∑ j ∈ Finset.range (n+1), C (P.coeff j) * (U^j * D^(n-j))

private theorem homog_degree (n : ℕ) (P U D : ℂ[X]) (hu : U.natDegree ≤ 1) (hd : D.natDegree ≤ 1) :
    (homog n P U D).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le _ _).trans
  have deg := natDegree_mul_le_of_le (natDegree_pow_le_of_le j hu) (natDegree_pow_le_of_le (n-j) hd)
  have le : j≤n := by simpa using hj
  simpa only [Nat.mul_one,Nat.add_sub_of_le le] using deg

private theorem homog_eval (n : ℕ) (P U D : ℂ[X]) (hp : P.natDegree ≤ n)
    (x : ℂ) (hd : D.eval x ≠ 0) :
    (homog n P U D).eval x = D.eval x ^ n * P.eval (U.eval x / D.eval x) := by
  rw [eval_range P n hp,Finset.mul_sum]
  simp only [homog,eval_finsetSum,eval_mul,eval_C,eval_pow]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j≤n := by simpa using hj
  have power : D.eval x ^ n=D.eval x ^ (n-j)*D.eval x ^ j := by rw [←pow_add,Nat.sub_add_cancel le]
  rw [power,div_pow]
  field_simp

private def realPart (P : ℂ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (P.natDegree+1), monomial j (P.coeff j).re

private theorem realPart_degree (P : ℂ[X]) : (realPart P).natDegree ≤ P.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by simpa using hj)

private theorem realPart_eval (P : ℂ[X]) (x : ℝ) : (realPart P).eval x=(P.eval (x:ℂ)).re := by
  rw [eval_range P P.natDegree le_rfl,Complex.re_sum]
  simp only [realPart,eval_finsetSum,eval_monomial,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

private def U : ℂ[X] := 1+C I*X
private def D : ℂ[X] := 1-C I*X
private def V : ℂ[X] := C (1/(2*I))*(X-1)
private def E : ℂ[X] := C (1/2)*(X+1)

private theorem degU : U.natDegree ≤ 1 := by
  exact natDegree_add_le_of_le (m:=1) (n:=1) (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
private theorem degD : D.natDegree ≤ 1 := by
  exact natDegree_sub_le_of_le (m:=1) (n:=1) (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
private theorem degV : V.natDegree ≤ 1 := by
  apply (natDegree_C_mul_le _ _).trans
  exact natDegree_sub_le_of_le (m:=1) (n:=1) (by simp) (by simp)
private theorem degE : E.natDegree ≤ 1 := by
  apply (natDegree_C_mul_le _ _).trans
  exact natDegree_add_le_of_le (m:=1) (n:=1) (by simp) (by simp)

private theorem DN (x : ℝ) : D.eval (x:ℂ) ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp [D,Complex.mul_re] at e

private theorem conjugate (x : ℝ) : U.eval (x:ℂ)=conj (D.eval (x:ℂ)) := by
  simp [U,D]

private def circle (x : ℝ) := U.eval (x:ℂ)/D.eval (x:ℂ)

private theorem unit (x : ℝ) : ‖circle x‖=1 := by
  rw [circle,conjugate,norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr (DN x))]

private def cleared (P : ℂ[X]) (n : ℕ) := realPart (homog n P U D * U^n)

private theorem cleared_degree (P : ℂ[X]) (n : ℕ) : (cleared P n).natDegree ≤ 2*n := by
  apply (realPart_degree _).trans
  have h := natDegree_mul_le_of_le (homog_degree n P U D degU degD) (natDegree_pow_le_of_le n degU)
  simpa only [Nat.mul_one,two_mul] using h

private theorem cleared_eval (P : ℂ[X]) (n : ℕ) (hp : P.natDegree ≤ n) (x : ℝ) :
    (cleared P n).eval x = ‖D.eval (x:ℂ)‖^(2*n) * (P.eval (circle x)).re := by
  rw [cleared,realPart_eval,eval_mul,homog_eval n _ _ _ hp _ (DN x),eval_pow]
  change ((D.eval (x:ℂ)^n*P.eval (circle x)) * U.eval (x:ℂ)^n).re=_
  rw [mul_right_comm,←mul_pow,conjugate,Complex.mul_conj,←Complex.sq_norm,
    ← Complex.ofReal_pow,←pow_mul,Complex.re_ofReal_mul]

private theorem inverse_eval (x : ℝ) : E.eval (circle x)=1/D.eval (x:ℂ) ∧
    V.eval (circle x)= (x:ℂ)/D.eval (x:ℂ) := by
  have nz := DN x
  simp only [D,eval_sub,eval_one,eval_mul,eval_C,eval_X] at nz
  simp only [E,V,circle,U,D,eval_mul,eval_add,eval_sub,eval_C,eval_X,eval_one]
  constructor <;> field_simp [nz,Complex.I_ne_zero] <;> ring

private theorem surj {z : ℂ} (hz : ‖z‖=1) (hne : z ≠ -1) : ∃ x : ℝ, circle x=z := by
  have ss : z.re^2+z.im^2=1 := by
    have h := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at h
    nlinarith only [h]
  have h : 1+z.re≠0 := by
    intro eq
    have hr : z.re= -1 := by linarith
    have hi : z.im=0 := by rw [hr] at ss; apply sq_eq_zero_iff.mp; linarith
    apply hne
    exact Complex.ext (by simpa using hr) (by simpa using hi)
  let x := z.im/(1+z.re)
  refine ⟨x,(div_eq_iff (DN x)).mpr ?_⟩
  apply Complex.ext
  · simp [U,D,Complex.mul_re,Complex.mul_im]
    dsimp only [x]
    field_simp [h]
    linarith only [ss]
  · simp [U,D,Complex.mul_re,Complex.mul_im]
    dsimp only [x]
    field_simp [h]
    <;> ring

/-- A nonnegative real part on the unit circle has a polynomial spectral
factor of the same degree bound, including when it vanishes on the circle. -/
theorem factor (P : ℂ[X]) (n : ℕ) (hp : P.natDegree≤n)
    (nonnegative : ∀ z : ℂ, ‖z‖=1 → 0≤(P.eval z).re) :
    ∃ Q : ℂ[X], Q.natDegree ≤ n ∧ ∀ z : ℂ, ‖z‖=1 → (P.eval z).re=‖Q.eval z‖^2 := by
  have good (x : ℝ) : 0 ≤ (cleared P n).eval x := by
    rw [cleared_eval P n hp]
    exact mul_nonneg (by positivity) (nonnegative _ (unit x))
  obtain ⟨H,size,Hval⟩ := SpectralFactor.nonnegative_factor (cleared P n) good
  have hdeg : H.natDegree ≤ n := by have := cleared_degree P n; omega
  let Q := homog n H V E
  have equality (x : ℝ) : (P.eval (circle x)).re=‖Q.eval (circle x)‖^2 := by
    obtain ⟨de,nu⟩ := inverse_eval x
    have nz := DN x
    have quotient : V.eval (circle x)/E.eval (circle x)=(x:ℂ) := by
      rw [de,nu]; field_simp
    have val : Q.eval (circle x)=(1/D.eval (x:ℂ))^n * H.eval (x:ℂ) := by
      dsimp only [Q]
      rw [homog_eval n _ _ _ hdeg _ (by rw [de]; exact one_div_ne_zero nz),quotient,de]
    have identity := Hval x
    rw [cleared_eval P n hp] at identity
    rw [val,norm_mul,norm_pow,norm_div,norm_one,mul_pow,one_div,inv_pow,inv_pow,←pow_mul]
    rw [←identity,mul_comm n 2,inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))]
  have off {z : ℂ} (hz : ‖z‖=1) (hne : z≠-1) : (P.eval z).re=‖Q.eval z‖^2 := by
    obtain ⟨x,rfl⟩ := surj hz hne
    exact equality x
  refine ⟨Q,homog_degree n H V E degV degE,fun z hz => ?_⟩
  by_cases ne : z≠-1
  · exact off hz ne
  have he := not_ne_iff.mp ne
  rw [he]
  let g := fun t : ℝ => Complex.exp ((t:ℂ)*I)
  have agree : EqOn (fun t => (P.eval (g t)).re) (fun t => ‖Q.eval (g t)‖^2) (Ioo 0 Real.pi) := by
    intro t ht
    apply off (Complex.norm_exp_ofReal_mul_I t)
    intro eq
    have im := congrArg Complex.im eq
    simp [g,Complex.exp_mul_I] at im
    exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne' im
  have cg : Continuous g := by dsimp [g]; fun_prop
  have c := agree.closure (Complex.continuous_re.comp (P.continuous.comp cg))
    ((Q.continuous.comp cg).norm.pow 2)
  have mem : Real.pi ∈ closure (Ioo 0 Real.pi) := by
    rw [closure_Ioo Real.pi_pos.ne]; exact ⟨Real.pi_pos.le,le_rfl⟩
  simpa [g,Complex.exp_pi_mul_I] using c mem

def fourierPolynomial (n : ℕ) (a b : ℕ → ℝ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n+1), monomial j ((a j:ℂ)-(b j:ℂ)*I)

theorem fourier_degree (n : ℕ) (a b : ℕ → ℝ) : (fourierPolynomial n a b).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by simpa using hj)

theorem circle_value (y : ℝ) : Complex.exp ((y:ℂ)*I)=(Real.cos y:ℂ)+(Real.sin y:ℂ)*I := by
  rw [Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

theorem fourier_eval (n : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    ((fourierPolynomial n a b).eval (Complex.exp ((t:ℂ)*I))).re=Geometry.wave n a b t := by
    simp only [fourierPolynomial,eval_finsetSum,eval_monomial,Complex.re_sum,Geometry.wave]
    apply Finset.sum_congr rfl
    intro j _
    have pw : Complex.exp ((t:ℂ)*I)^j=Complex.exp (((j:ℝ)*t:ℝ)*I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [pw,circle_value]
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring

/-- The angular version used on the nonnegative error polynomial in the
comparison of the symmetric and unrestricted Fourier maximizers. -/
theorem trigonometric_factor (n : ℕ) (a b : ℕ → ℝ) (positive : ∀ t, 0 ≤ Geometry.wave n a b t) :
    ∃ Q : ℂ[X], Q.natDegree ≤ n ∧
      ∀ t : ℝ, Geometry.wave n a b t = ‖Q.eval (Complex.exp ((t:ℂ)*I))‖^2 := by
  have pos (z : ℂ) (hz : ‖z‖=1) : 0≤((fourierPolynomial n a b).eval z).re := by
    obtain ⟨t,rfl⟩ := (Complex.norm_eq_one_iff z).mp hz
    rw [fourier_eval]; exact positive t
  obtain ⟨Q,hq,h⟩ := factor _ n (fourier_degree n a b) pos
  exact ⟨Q,hq,fun t => (fourier_eval n a b t).symm.trans (h _ (Complex.norm_exp_ofReal_mul_I t))⟩

end
end MO136061.FejerRiesz

end

section

/-! The pointwise Bernstein–Szegő inequality for bounded real Fourier polynomials. -/

open Complex Polynomial Finset MO136061.Geometry MO136061.Sampling MO136061.FejerRiesz
open scoped ComplexConjugate

namespace MO136061.Bernstein
noncomputable section

private theorem phase_formula {n : ℕ} (hn : 0<n) (j : ℕ) {β : ℂ} (hb : ‖β‖=1) :
    (1+((n+j:ℕ):ℂ)/((2*n:ℕ):ℂ)*(β^2-1))/β =
      (β.re:ℂ)+((j:ℂ)/n)*β.im*I := by
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have nb : β ≠ 0 := fun e => by simp [e] at hb
  have e : (conj β)*β=1 := by
    rw [mul_comm,Complex.mul_conj,←Complex.sq_norm,hb]; norm_num
  have x : (β.re:ℂ)=(β+conj β)/2 := by rw [Complex.add_conj]; push_cast; ring
  have y : (β.im:ℂ)*I=(β-conj β)/2 := by
    have h := Complex.re_add_im β
    rw [x] at h
    linear_combination h
  push_cast
  rw [x,mul_assoc ((j:ℂ)/n),y]
  field_simp [nz,nb]
  linear_combination (j-n)*e

private theorem projected {n : ℕ} (hn : 0<n) (a b : ℕ → ℝ)
    (bound : ∀ t, |wave n a b t|≤1) (s : ℝ) :
    Real.cos s*(∑ j ∈ range (n+1), a j) +
      Real.sin s*((∑ j ∈ range (n+1), (j:ℝ)*b j)/n) ≤ 1 := by
  let m := 2*n
  let ζ := Complex.exp (2*Real.pi*I/m)
  let α := Complex.exp (((s/n:ℝ):ℂ)*I)
  let β := Complex.exp ((s:ℂ)*I)
  let z := node α ζ
  let w := mass m α ζ
  let c := fun j => (a j:ℂ)-(b j:ℂ)*I
  let P := fourierPolynomial n a b
  have hm : 0<m := by dsimp [m]; omega
  have prim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have ua : ‖α‖=1 := Complex.norm_exp_ofReal_mul_I _
  have ub : ‖β‖=1 := Complex.norm_exp_ofReal_mul_I _
  have nb : β≠0 := Complex.exp_ne_zero _
  have root : α^n=β := by
    dsimp only [α,β]
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp [show (n:ℂ)≠0 by exact_mod_cast hn.ne']
  have root2 : α^m=β^2 := by rw [←root,←pow_mul,Nat.mul_comm]
  have un (k : ℕ) : ‖z k‖=1 := by simp [z,node,norm_mul,norm_pow,ua,prim.norm'_eq_one hm.ne']
  have square (k : ℕ) : (z k^n/β)^2=1 := by
    rw [div_pow,←pow_mul,Nat.mul_comm n 2,←root2]
    change (α*ζ^k)^m/α^m=1
    rw [mul_pow,pow_right_comm ζ k m,prim.pow_eq_one,one_pow,mul_one,
      div_self (pow_ne_zero _ (Complex.exp_ne_zero _))]
  have point (k : ℕ) : ((z k^n/β)*P.eval (z k)).re ≤ 1 := by
    obtain ⟨t,ht⟩ := (Complex.norm_eq_one_iff _).mp (un k)
    have abs : |(P.eval (z k)).re| ≤ 1 := by rw [←ht,fourier_eval]; exact bound t
    rcases sq_eq_one_iff.mp (square k) with h | h <;> rw [h] <;>
      simp only [one_mul,neg_mul,Complex.neg_re] <;> linarith [(abs_le.mp abs).1,(abs_le.mp abs).2]
  have weights : ∑ k ∈ range m, w k=1 := by
    have e := moment hm prim ua (j:=0) (Nat.zero_le m)
    simpa [w,←Complex.ofReal_sum] using congrArg Complex.re e
  have le : ∑ k ∈ range m, w k*((z k^n/β)*P.eval (z k)).re ≤ 1 := by
    rw [←weights]
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_of_le_one_right (sq_nonneg _) (point k)
  have moment' (j : ℕ) (hj : j≤n) :
      (∑ k ∈ range m, (w k:ℂ)*(z k^(n+j)))/β=(β.re:ℂ)+((j:ℂ)/n)*β.im*I := by
    have h := moment hm prim ua (j:=n+j) (by dsimp [m]; omega)
    rw [root2] at h
    rw [show (∑ k ∈ range m, (w k:ℂ)*z k^(n+j))=_ from h]
    exact phase_formula hn j ub
  have expand (k : ℕ) : (w k:ℂ)*((z k^n/β)*P.eval (z k)) =
      ∑ j ∈ range (n+1), (c j/β)*((w k:ℂ)*z k^(n+j)) := by
    dsimp only [P,fourierPolynomial]
    simp only [eval_finsetSum,eval_monomial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]; dsimp only [c]; ring
  have ident : (∑ k ∈ range m, (w k:ℂ)*((z k^n/β)*P.eval (z k))) =
      ∑ j ∈ range (n+1), c j*((β.re:ℂ)+((j:ℂ)/n)*β.im*I) := by
    simp_rw [expand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [←Finset.mul_sum,←moment' j (by simpa using hj)]
    ring
  have realid := congrArg Complex.re ident
  simp only [Complex.re_sum,Complex.re_ofReal_mul] at realid
  have single (j : ℕ) : (c j*((β.re:ℂ)+((j:ℂ)/n)*β.im*I)).re =
      Real.cos s*a j+(Real.sin s/n)*((j:ℝ)*b j) := by
    have divc : (j:ℂ)/n=(((j:ℝ)/(n:ℝ):ℝ):ℂ) := by push_cast; rfl
    dsimp only [c]
    rw [divc]
    rw [show β=(Real.cos s:ℂ)+(Real.sin s:ℂ)*I from circle_value s]
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  simp_rw [single] at realid
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at realid
  rw [realid] at le
  convert le using 1 <;> ring

/-- A bounded trigonometric polynomial of degree at most n satisfies the sharp
pointwise estimate, including at points where the polynomial is ±1. -/
theorem pointwise {n : ℕ} (hn : 0<n) (a b : ℕ → ℝ) (h : ∀ t, |wave n a b t|≤1) (t : ℝ) :
    wave n a b t ^ 2 + (slope n a b t/n)^2 ≤ 1 := by
  let A := FourierBall.cosine t a b
  let B := FourierBall.sine t a b
  have rot (s : ℝ) : |wave n A B s|≤1 := by
    rw [show wave n A B s=wave n a b (t+s) from FourierBall.rotate_wave ..]
    exact h _
  have value : ∑ j ∈ range (n+1), A j=wave n a b t := rfl
  have velocity : ∑ j ∈ range (n+1), (j:ℝ)*B j=slope n a b t := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [B,FourierBall.sine]; ring
  let v : ℂ := ⟨wave n a b t,slope n a b t/n⟩
  have le := projected hn A B rot v.arg
  rw [value,velocity] at le
  change Real.cos v.arg*v.re+Real.sin v.arg*v.im≤1 at le
  rw [← Complex.norm_mul_cos_arg v,← Complex.norm_mul_sin_arg v] at le
  have id : Real.cos v.arg*(‖v‖*Real.cos v.arg)+Real.sin v.arg*(‖v‖*Real.sin v.arg)=‖v‖ := by
    linear_combination ‖v‖*(Real.sin_sq_add_cos_sq v.arg)
  rw [id] at le
  have sq : ‖v‖^2≤1 := by simpa using (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr le
  simpa only [Complex.sq_norm,Complex.normSq_apply,v,←pow_two] using sq

end
end MO136061.Bernstein

end

section

/-! Sixfold quadrature for exact Fourier contact bounds. -/

open Complex Finset
open MO136061.Geometry

namespace MO136061.Quadrature
noncomputable section

def shift (k : ℕ) : ℝ := k*(2*Real.pi/6)

def average (s : ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ k ∈ range 6, (f (s+shift k)+f (-s+shift k)))/12
  map_add' f g := by
    simp only [Pi.add_apply]
    rw [←add_div,←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←mul_add,←Finset.mul_sum]
    ring

theorem average_le {f : ℝ → ℝ} (s : ℝ) (h : ∀ t, f t ≤ 1) : average s f ≤ 1 := by
  have le : ∑ k ∈ range 6, (f (s+shift k)+f (-s+shift k)) ≤ ∑ _k ∈ range 6, (2:ℝ) :=
    Finset.sum_le_sum (fun k _ => by linarith only [h (s+shift k),h (-s+shift k)])
  change (∑ k ∈ range 6, (f (s+shift k)+f (-s+shift k)))/12 ≤ 1
  norm_num at le
  linarith

def cs (j : ℤ) (t : ℝ) := Real.cos (j*t)
def sn (j : ℤ) (t : ℝ) := Real.sin (j*t)
def moment (s : ℝ) (j : ℤ) := if (6:ℤ) ∣ j then Real.cos (j*s) else 0

private theorem character (s : ℝ) (j : ℤ) :
    ((∑ k ∈ range 6, (Complex.exp ((((j:ℝ)*(s+shift k):ℝ):ℂ)*I)+
      Complex.exp ((((j:ℝ)*(-s+shift k):ℝ):ℂ)*I)))/12) = (moment s j:ℂ) := by
  let ζ := Complex.exp (2*Real.pi*I/6)
  have prim : IsPrimitiveRoot ζ 6 := Complex.isPrimitiveRoot_exp _ (by decide)
  have power (v : ℝ) (k : ℕ) :
      Complex.exp ((((j:ℝ)*(v+shift k):ℝ):ℂ)*I) =
        Complex.exp ((((j:ℝ)*v:ℝ):ℂ)*I)*(ζ^j)^k := by
    dsimp only [ζ]
    rw [←Complex.exp_int_mul,←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1
    simp only [shift,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_div,
      Complex.ofReal_intCast,Complex.ofReal_natCast,Complex.ofReal_ofNat,ζ]
    ring
  simp_rw [power,←add_mul,←Finset.mul_sum]
  have pair : Complex.exp ((((j:ℝ)*s:ℝ):ℂ)*I)+Complex.exp ((((j:ℝ)*(-s):ℝ):ℂ)*I)=
      2*(Real.cos ((j:ℝ)*s):ℂ) := by
    rw [mul_neg,MO136061.FejerRiesz.circle_value,MO136061.FejerRiesz.circle_value,
      Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
    ring
  rw [pair]
  by_cases d : (6:ℤ) ∣ j
  · rw [(prim.zpow_eq_one_iff_dvd _).mpr d]; simp [moment,d]; ring
  · have ne : ζ^j ≠ 1 := fun h => d ((prim.zpow_eq_one_iff_dvd _).mp h)
    have eq : (ζ^j)^6=1 := by
      rw [←zpow_natCast ((ζ^j):ℂ) 6,←zpow_mul,mul_comm,zpow_mul, zpow_natCast,prim.pow_eq_one,one_zpow]
    have orth := geom_sum_mul (ζ^j) 6
    rw [eq,sub_self] at orth
    simp only [(mul_eq_zero.mp orth).resolve_right (sub_ne_zero.mpr ne),mul_zero,zero_div,
      moment,if_neg d,Complex.ofReal_zero]

theorem average_cos (s : ℝ) (j : ℤ) : average s (cs j)=moment s j := by
  have e := congrArg Complex.re (character s j)
  change (∑ k ∈ range 6, (cs j (s+shift k)+cs j (-s+shift k)))/12=_
  simpa only [show (12:ℂ)=((12:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.re_sum,
    Complex.add_re,MO136061.FejerRiesz.circle_value,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,cs] using e

theorem average_sin (s : ℝ) (j : ℤ) : average s (sn j)=0 := by
  have e := congrArg Complex.im (character s j)
  change (∑ k ∈ range 6, (sn j (s+shift k)+sn j (-s+shift k)))/12=_
  simpa only [show (12:ℂ)=((12:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,Complex.im_sum,
    Complex.add_im,MO136061.FejerRiesz.circle_value,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add,add_zero,sn] using e

theorem cos_cos (s : ℝ) (i j : ℤ) :
    average s (cs i * cs j)=(moment s (i-j)+moment s (i+j))/2 := by
  have id : cs i*cs j = (1/2:ℝ) • (cs (i-j)+cs (i+j)) := by
    funext t
    simp [cs,sub_mul,add_mul,Real.cos_sub,Real.cos_add]; ring
  rw [id,map_smul,map_add,average_cos,average_cos]; simp; ring

theorem sin_sin (s : ℝ) (i j : ℤ) :
    average s (sn i * sn j)=(moment s (i-j)-moment s (i+j))/2 := by
  have id : sn i*sn j = (1/2:ℝ) • (cs (i-j)-cs (i+j)) := by
    funext t
    simp [sn,cs,sub_mul,add_mul,Real.cos_sub,Real.cos_add]; ring
  rw [id,map_smul,map_sub,average_cos,average_cos]; simp; ring

theorem sin_cos (s : ℝ) (i j : ℤ) : average s (sn i * cs j)=0 := by
  have id : sn i*cs j=(1/2:ℝ) • (sn (i+j)+sn (i-j)) := by
    funext t
    simp [sn,cs,sub_mul,add_mul,Real.sin_sub,Real.sin_add]; ring
  rw [id,map_smul,map_add,average_sin,average_sin]; simp

theorem cos_sin (s : ℝ) (i j : ℤ) : average s (cs i * sn j)=0 := by rw [mul_comm,sin_cos]

end
end MO136061.Quadrature

end

section

/-! Contact quadratic forms for the Fourier score. -/

open Finset MO136061.Geometry MO136061.Quadrature

namespace MO136061.SampleGram
noncomputable section

def harmonic (i : ℕ) (a b : ℝ) : ℝ → ℝ := a • cs i + b • sn i

def velocity (i : ℕ) (a b : ℝ) : ℝ → ℝ := harmonic i (i*b) (-(i:ℝ)*a)

private theorem pair (s : ℝ) (i j : ℕ) (a b c d : ℝ) :
    average s (harmonic i a b * harmonic j c d)=
      ((a*c+b*d)*moment s ((i:ℤ)-j)+(a*c-b*d)*moment s ((i:ℤ)+j))/2 := by
  simp only [harmonic,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,
    cos_cos,cos_sin,sin_cos,sin_sin,smul_eq_mul]
  ring

def entry (s : ℝ) (n i j : ℕ) (a b c d : ℝ) : ℝ :=
  ((a*c+b*d)*(1+(i:ℝ)*j/(n:ℝ)^2)*moment s ((i:ℤ)-j)+
   (a*c-b*d)*(1-(i:ℝ)*j/(n:ℝ)^2)*moment s ((i:ℤ)+j))/2

private theorem paired (s : ℝ) (n i j : ℕ) (a b c d : ℝ) :
    average s (harmonic i a b * harmonic j c d)+
      (1/(n:ℝ)^2)*average s (velocity i a b * velocity j c d)=entry s n i j a b c d := by
  simp only [velocity,pair,entry]; ring

private theorem expanded (s : ℝ) (S : Finset ℕ) (f : ℕ → ℝ → ℝ) :
    average s ((∑ i ∈ S, f i)*(∑ j ∈ S, f j)) =
      ∑ i ∈ S, ∑ j ∈ S, average s (f i*f j) := by
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum]
  rw [Finset.sum_comm]

/-- A single inequality in the real coefficients, valid for the entire
uniform unit ball. The frequency set may omit zero coefficients. -/
theorem majorant (s : ℝ) {n : ℕ} (hn : 0<n) (a b : ℕ → ℝ) (S : Finset ℕ)
    (hw : wave n a b=∑ i ∈ S, harmonic i (a i) (b i))
    (hv : Geometry.slope n a b=∑ i ∈ S, velocity i (a i) (b i))
    (bound : ∀ t, |wave n a b t|≤1) :
    ∑ i ∈ S, ∑ j ∈ S, entry s n i j (a i) (b i) (a j) (b j) ≤ 1 := by
  let f := wave n a b
  let g := Geometry.slope n a b
  have point (t : ℝ) : (f*f+(1/(n:ℝ)^2) • (g*g)) t ≤ 1 := by
    have bnd := Bernstein.pointwise hn a b bound t
    change f t*f t+(1/(n:ℝ)^2)*(g t*g t)≤1
    convert bnd using 1 <;> dsimp [f,g] <;> ring
  have upper := average_le s point
  change average s (wave n a b*wave n a b +
    (1/(n:ℝ)^2) • (Geometry.slope n a b*Geometry.slope n a b))≤1 at upper
  rw [map_add,map_smul,hw,hv,expanded,expanded,smul_eq_mul,Finset.mul_sum] at upper
  simp only [Finset.mul_sum] at upper
  rw [←Finset.sum_add_distrib] at upper
  simp_rw [←Finset.sum_add_distrib,paired] at upper
  exact upper

end
end MO136061.SampleGram

end

section

/-! Rational interval certificates for real symmetric quadratic forms. -/

open Finset
namespace MO136061.IntervalForms

structure Box where
  lo : ℚ
  hi : ℚ
deriving DecidableEq, Repr

namespace Box

def Holds (b : Box) (x : ℝ) : Prop := (b.lo:ℝ) ≤ x ∧ x ≤ (b.hi:ℝ)
def point (a : ℚ) : Box := ⟨a,a⟩
def plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def sub (a b : Box) : Box := plus a (neg b)
def times (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def inv (a : Box) : Box := ⟨1/a.hi,1/a.lo⟩

theorem exact_point (a : ℚ) : Holds (point a) a := ⟨le_rfl,le_rfl⟩
theorem plus_holds {a b x y} (h : Holds a x) (k : Holds b y) : Holds (plus a b) (x+y) := by
  rcases h with ⟨h₁,h₂⟩; rcases k with ⟨k₁,k₂⟩
  simpa [Holds,plus] using And.intro (add_le_add h₁ k₁) (add_le_add h₂ k₂)
theorem neg_holds {a x} (h : Holds a x) : Holds (neg a) (-x) := by
  simpa [Holds,neg] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)
theorem sub_holds {a b x y} (h : Holds a x) (k : Holds b y) : Holds (sub a b) (x-y) := by
  simpa only [sub,sub_eq_add_neg] using plus_holds h (neg_holds k)

private theorem mul_fixed {a b x y : ℝ} (l : a≤x) (h : x≤b) :
    min (a*y) (b*y)≤x*y ∧ x*y≤max (a*y) (b*y) := by
  rcases le_total 0 y with pos|neg
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_right l pos),
      (mul_le_mul_of_nonneg_right h pos).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_right h neg),
      (mul_le_mul_of_nonpos_right l neg).trans (le_max_left ..)⟩

theorem times_holds {a b x y} (h : Holds a x) (k : Holds b y) : Holds (times a b) (x*y) := by
  obtain ⟨l,u⟩ := mul_fixed (y:=y) h.1 h.2
  have left := mul_fixed (y:=(a.lo:ℝ)) k.1 k.2
  have right := mul_fixed (y:=(a.hi:ℝ)) k.1 k.2
  simp only [mul_comm _ (a.lo:ℝ)] at left
  simp only [mul_comm _ (a.hi:ℝ)] at right
  unfold Holds times
  push_cast
  exact ⟨(min_le_min left.1 right.1).trans l,u.trans (max_le_max left.2 right.2)⟩

theorem inv_holds {a x} (h : Holds a x) (pos : 0<a.lo) : Holds (inv a) (1/x) := by
  have p : 0<(a.lo:ℝ) := by exact_mod_cast pos
  have xp := p.trans_le h.1
  simpa [Holds,inv] using And.intro (one_div_le_one_div_of_le xp h.2) (one_div_le_one_div_of_le p h.1)

def precision : ℕ := 10^60
def rounded (a : Box) : Box :=
  ⟨(⌊a.lo*precision⌋:ℚ)/precision,(⌈a.hi*precision⌉:ℚ)/precision⟩

theorem rounded_holds {a x} (h : Holds a x) : Holds (rounded a) x := by
  have p : (0:ℚ)<precision := by norm_num [precision]
  have l : (rounded a).lo≤a.lo := (div_le_iff₀ p).mpr (Int.floor_le _)
  have u : a.hi≤(rounded a).hi := (le_div_iff₀ p).mpr (Int.le_ceil _)
  exact ⟨(show ((rounded a).lo:ℝ)≤(a.lo:ℝ) by exact_mod_cast l).trans h.1,
    h.2.trans (by exact_mod_cast u)⟩

theorem inside {a : Box} {x : ℝ} {l u : ℚ} (h : Holds a x) (hl : l≤a.lo) (hu : a.hi≤u) :
    (l:ℝ)≤x ∧ x≤(u:ℝ) :=
  ⟨(show (l:ℝ)≤(a.lo:ℝ) by exact_mod_cast hl).trans h.1,h.2.trans (by exact_mod_cast hu)⟩

end Box

inductive Expr where
  | var (i : ℕ)
  | num (a : ℚ)
  | add (a b : Expr)
  | neg (a : Expr)
  | mul (a b : Expr)
  | pow (a : Expr) (n : ℕ)
deriving Inhabited

namespace Expr

instance (n : ℕ) : OfNat Expr n := ⟨num n⟩
instance : Add Expr := ⟨add⟩
instance : Neg Expr := ⟨neg⟩
instance : Sub Expr := ⟨fun a b => add a (neg b)⟩
instance : Mul Expr := ⟨mul⟩
instance : HPow Expr ℕ Expr := ⟨pow⟩

noncomputable def value (ρ : ℕ → ℝ) : Expr → ℝ
  | var i => ρ i
  | num a => a
  | add a b => value ρ a + value ρ b
  | neg a => -value ρ a
  | mul a b => value ρ a * value ρ b
  | pow a n => value ρ a ^ n

def powBox (a : Box) : ℕ → Box
  | 0 => Box.point 1
  | n+1 => (Box.times (powBox a n) a).rounded

def bound (ρ : ℕ → Box) : Expr → Box
  | var i => ρ i
  | num a => Box.point a
  | add a b => (bound ρ a).plus (bound ρ b)
  | neg a => (bound ρ a).neg
  | mul a b => ((bound ρ a).times (bound ρ b)).rounded
  | pow a n => powBox (bound ρ a) n

theorem pow_sound {a : Box} {x : ℝ} (hx : a.Holds x) (n : ℕ) : (powBox a n).Holds (x^n) := by
  induction n with
  | zero => simp [powBox,Box.point,Box.Holds]
  | succ n ih => exact (pow_succ x n).symm ▸ Box.rounded_holds (Box.times_holds ih hx)

theorem sound {ρ : ℕ → ℝ} {b : ℕ → Box} (h : ∀ i,(b i).Holds (ρ i)) (e : Expr) :
    (bound b e).Holds (value ρ e) := by
  induction e with
  | var i => exact h i
  | num a => exact Box.exact_point _
  | add _ _ a b => exact Box.plus_holds a b
  | neg _ a => exact Box.neg_holds a
  | mul _ _ a b => exact Box.rounded_holds (Box.times_holds a b)
  | pow _ n a => exact pow_sound a n

@[simp] theorem value_ofNat (ρ : ℕ → ℝ) (n : ℕ) : value ρ (OfNat.ofNat n : Expr) = (n:ℝ) := by
  change ((n:ℚ):ℝ)=_; norm_cast
@[simp] theorem value_add (ρ : ℕ → ℝ) (a b : Expr) : value ρ (a+b)=value ρ a+value ρ b := rfl
@[simp] theorem value_sub (ρ : ℕ → ℝ) (a b : Expr) : value ρ (a-b)=value ρ a-value ρ b := rfl
@[simp] theorem value_mul (ρ : ℕ → ℝ) (a b : Expr) : value ρ (a*b)=value ρ a*value ρ b := rfl
@[simp] theorem value_neg (ρ : ℕ → ℝ) (a : Expr) : value ρ (-a)= -value ρ a := rfl
@[simp] theorem value_pow (ρ : ℕ → ℝ) (a : Expr) (n : ℕ) : value ρ (a^n)=value ρ a^n := rfl
@[simp] theorem value_var (ρ : ℕ → ℝ) (i : ℕ) : value ρ (var i)=ρ i := rfl
@[simp] theorem value_num (ρ : ℕ → ℝ) (a : ℚ) : value ρ (num a)=(a:ℝ) := rfl

@[simp] theorem value_0 (ρ : ℕ → ℝ) : value ρ (0:Expr)=(0:ℝ) := by change ((0:ℚ):ℝ)=_; norm_num
@[simp] theorem value_1 (ρ : ℕ → ℝ) : value ρ (1:Expr)=(1:ℝ) := by change ((1:ℚ):ℝ)=_; norm_num
@[simp] theorem value_2 (ρ : ℕ → ℝ) : value ρ (2:Expr)=(2:ℝ) := by change ((2:ℚ):ℝ)=_; norm_num
@[simp] theorem value_3 (ρ : ℕ → ℝ) : value ρ (3:Expr)=(3:ℝ) := by change ((3:ℚ):ℝ)=_; norm_num
@[simp] theorem value_4 (ρ : ℕ → ℝ) : value ρ (4:Expr)=(4:ℝ) := by change ((4:ℚ):ℝ)=_; norm_num
@[simp] theorem value_5 (ρ : ℕ → ℝ) : value ρ (5:Expr)=(5:ℝ) := by change ((5:ℚ):ℝ)=_; norm_num
@[simp] theorem value_6 (ρ : ℕ → ℝ) : value ρ (6:Expr)=(6:ℝ) := by change ((6:ℚ):ℝ)=_; norm_num
@[simp] theorem value_7 (ρ : ℕ → ℝ) : value ρ (7:Expr)=(7:ℝ) := by change ((7:ℚ):ℝ)=_; norm_num
@[simp] theorem value_8 (ρ : ℕ → ℝ) : value ρ (8:Expr)=(8:ℝ) := by change ((8:ℚ):ℝ)=_; norm_num
@[simp] theorem value_9 (ρ : ℕ → ℝ) : value ρ (9:Expr)=(9:ℝ) := by change ((9:ℚ):ℝ)=_; norm_num
@[simp] theorem value_10 (ρ : ℕ → ℝ) : value ρ (10:Expr)=(10:ℝ) := by change ((10:ℚ):ℝ)=_; norm_num
@[simp] theorem value_12 (ρ : ℕ → ℝ) : value ρ (12:Expr)=(12:ℝ) := by change ((12:ℚ):ℝ)=_; norm_num
@[simp] theorem value_14 (ρ : ℕ → ℝ) : value ρ (14:Expr)=(14:ℝ) := by change ((14:ℚ):ℝ)=_; norm_num
@[simp] theorem value_16 (ρ : ℕ → ℝ) : value ρ (16:Expr)=(16:ℝ) := by change ((16:ℚ):ℝ)=_; norm_num
@[simp] theorem value_28 (ρ : ℕ → ℝ) : value ρ (28:Expr)=(28:ℝ) := by change ((28:ℚ):ℝ)=_; norm_num
@[simp] theorem value_40 (ρ : ℕ → ℝ) : value ρ (40:Expr)=(40:ℝ) := by change ((40:ℚ):ℝ)=_; norm_num
@[simp] theorem value_140 (ρ : ℕ → ℝ) : value ρ (140:Expr)=(140:ℝ) := by change ((140:ℚ):ℝ)=_; norm_num

end Expr
end MO136061.IntervalForms

end

section

/-! Verified secant enclosures for multivariate contact equations. -/

open Finset MO136061.IntervalForms MO136061.IntervalForms.Expr
namespace MO136061.Secant

abbrev Vec (n : ℕ) := Fin n → ℝ
noncomputable def extend {n : ℕ} (x : Vec n) (k : ℕ) := if h : k<n then x ⟨k,h⟩ else 0

def geometric (x y : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => x*geometric x y k+y^k

theorem powers (x y : ℝ) (k : ℕ) : x^k-y^k=geometric x y k*(x-y) := by
  induction k with
  | zero => simp [geometric]
  | succ k ih => simp only [pow_succ,geometric]; linear_combination x*ih

noncomputable def row {n : ℕ} (x y : Vec n) (j : Fin n) : Expr → ℝ
  | var k => if k=j.val then 1 else 0
  | num _ => 0
  | add a b => row x y j a+row x y j b
  | neg a => -row x y j a
  | mul a b => value (extend x) a*row x y j b+value (extend y) b*row x y j a
  | pow a k => geometric (value (extend x) a) (value (extend y) a) k*row x y j a

theorem expansion {n : ℕ} (x y : Vec n) (e : Expr) :
    value (extend x) e-value (extend y) e=∑ j : Fin n,row x y j e*(x j-y j) := by
  classical
  induction e with
  | var k =>
    simp only [value_var,row,ite_mul,one_mul,zero_mul]
    by_cases h : k<n
    · have test (j : Fin n) : (k=j.val) ↔ (j=⟨k,h⟩) := by simp [Fin.ext_iff,eq_comm]
      simp [test,extend,h]
    · have out (j : Fin n) : k≠j.val := by have := j.isLt; omega
      simp [extend,h,out]
  | num a => simp [row,value]
  | add a b ha hb =>
    simp only [value,row,add_mul,Finset.sum_add_distrib,←ha,←hb]; ring
  | neg a ha =>
    simp only [value,row,neg_mul,Finset.sum_neg_distrib,←ha]; ring
  | mul a b ha hb =>
    simp only [value,row,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum,←ha,←hb]; ring
  | pow a k ha =>
    simp only [value,row,mul_assoc,←Finset.mul_sum,←ha,powers]

def geoBox (a : Box) : ℕ → Box
  | 0 => Box.point 0
  | k+1 => ((a.times (geoBox a k)).rounded).plus (powBox a k)

theorem geo_sound {a : Box} {x y : ℝ} (hx : a.Holds x) (hy : a.Holds y) (k : ℕ) :
    (geoBox a k).Holds (geometric x y k) := by
  induction k with
  | zero => simp [geoBox,geometric,Box.Holds,Box.point]
  | succ k ih => exact Box.plus_holds (Box.rounded_holds (Box.times_holds hx ih)) (pow_sound hy _)

def derivBox (b : ℕ → Box) (j : ℕ) : Expr → Box
  | var i => Box.point (if i=j then 1 else 0)
  | num _ => Box.point 0
  | add a c => (derivBox b j a).plus (derivBox b j c)
  | neg a => (derivBox b j a).neg
  | mul a c => (((bound b a).times (derivBox b j c)).rounded).plus (((bound b c).times (derivBox b j a)).rounded)
  | pow a k => ((geoBox (bound b a) k).times (derivBox b j a)).rounded

theorem deriv_sound {n : ℕ} {x y : Vec n} {b : ℕ → Box}
    (hx : ∀ i,(b i).Holds (extend x i)) (hy : ∀ i,(b i).Holds (extend y i)) (j : Fin n) (e : Expr) :
    (derivBox b j e).Holds (row x y j e) := by
  induction e with
  | var i => by_cases h : i=j.val <;> simp [derivBox,row,Box.point,Box.Holds,h]
  | num a => simp [derivBox,row,Box.point,Box.Holds]
  | add a c p q => exact Box.plus_holds p q
  | neg a p => exact Box.neg_holds p
  | mul a c p q =>
    exact Box.plus_holds (Box.rounded_holds (Box.times_holds (sound hx a) q))
      (Box.rounded_holds (Box.times_holds (sound hy c) p))
  | pow a k p => exact Box.rounded_holds (Box.times_holds (geo_sound (sound hx a) (sound hy a) k) p)

def magnitude (a : Box) := max (-a.lo) a.hi
theorem abs_bound {a : Box} {x : ℝ} (h : a.Holds x) : |x|≤(magnitude a:ℝ) := by
  unfold magnitude; push_cast; rw [abs_le]
  exact ⟨by have l := h.1; have b := le_max_left (-(a.lo:ℝ)) (a.hi:ℝ); linarith only [l,b],h.2.trans (le_max_right ..)⟩

def rational (x : ℕ → ℚ) : Expr → ℚ
  | var i => x i
  | num a => a
  | add a b => rational x a+rational x b
  | neg a => -rational x a
  | mul a b => rational x a*rational x b
  | pow a n => rational x a^n

theorem rational_value (x : ℕ → ℚ) (e : Expr) :
    ((rational x e):ℝ)=value (fun k => (x k:ℝ)) e := by
  induction e <;> simp_all [rational,value]

end MO136061.Secant

end

section

/-! From rational bounds on a square polynomial system to an exact real zero in its box. -/

open Finset Set Metric MO136061.IntervalForms MO136061.IntervalForms.Expr MO136061.Secant
namespace MO136061.ValidatedRoot
noncomputable section

abbrev Mat (n : ℕ) (α : Type) := Fin n → Fin n → α

def centerQ {n : ℕ} (c : Fin n → ℚ) (k : ℕ) : ℚ := if h : k<n then c ⟨k,h⟩ else 0
def center {n : ℕ} (c : Fin n → ℚ) : Vec n := fun i => (c i:ℝ)
def cube {n : ℕ} (c : Fin n → ℚ) (r : ℚ) (k : ℕ) : Box :=
  if h : k<n then ⟨c ⟨k,h⟩-r,c ⟨k,h⟩+r⟩ else Box.point 0

theorem in_cube {n : ℕ} {c : Fin n → ℚ} {r : ℚ} {x : Vec n}
    (h : x∈closedBall (center c) (r:ℝ)) (k : ℕ) : (cube c r k).Holds (extend x k) := by
  by_cases k' : k<n
  · let i : Fin n := ⟨k,k'⟩
    have d := (dist_le_pi_dist x (center c) i).trans (mem_closedBall.mp h)
    change dist (x i) ((c i:ℚ):ℝ)≤(r:ℝ) at d
    rw [Real.dist_eq,abs_le] at d
    simp only [cube,dif_pos k',extend,Box.Holds,Rat.cast_sub,Rat.cast_add]
    change (c i:ℝ)-r≤x i ∧ x i≤(c i:ℝ)+r
    exact ⟨by linarith only [d.1],by linarith only [d.2]⟩
  · simp [cube,extend,k',Box.point,Box.Holds]

def bsum {n : ℕ} (b : Fin n → Box) : Box := ⟨∑ i,(b i).lo,∑ i,(b i).hi⟩
theorem bsum_holds {n : ℕ} {b : Fin n → Box} {x : Vec n} (h : ∀ i,(b i).Holds (x i)) :
    (bsum b).Holds (∑ i,x i) := by
  simp only [bsum,Box.Holds,Rat.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => (h i).1),Finset.sum_le_sum (fun i _ => (h i).2)⟩

def eye {n : ℕ} (i j : Fin n) : ℚ := if i=j then 1 else 0
theorem eye_real {n : ℕ} (i : Fin n) (x : Vec n) : ∑ j : Fin n, (eye i j:ℝ)*x j=x i := by
  simp [eye,apply_ite ((↑):ℚ → ℝ),ite_mul]

def values {n : ℕ} (f : Fin n → Expr) (x : Vec n) : Vec n := fun i => value (extend x) (f i)
def prod {n : ℕ} (P : Mat n ℚ) (x : Vec n) : Vec n := fun i => ∑ j,(P i j:ℝ)*x j
def iterate {n : ℕ} (f : Fin n → Expr) (P : Mat n ℚ) (x : Vec n) : Vec n := x-prod P (values f x)

def jacobian {n : ℕ} (f : Fin n → Expr) (b : ℕ → Box) (k j : Fin n) := derivBox b j (f k)

def defect {n : ℕ} (P : Mat n ℚ) (J : Mat n Box) (i j : Fin n) :=
  (Box.point (eye i j)).sub (bsum (fun k => ((Box.point (P i k)).times (J k j)).rounded))

def coeff {n : ℕ} (f : Fin n → Expr) (P : Mat n ℚ) (x y : Vec n) (i j : Fin n) : ℝ :=
  (eye i j:ℝ)-∑ k,(P i k:ℝ)*row x y j (f k)

theorem expansion {n : ℕ} (f : Fin n → Expr) (P : Mat n ℚ) (x y : Vec n) (i : Fin n) :
    iterate f P x i-iterate f P y i=∑ j,coeff f P x y i j*(x j-y j) := by
  unfold coeff; simp only [sub_mul,Finset.sum_sub_distrib]
  have id : ∑ j : Fin n,(∑ k,(P i k:ℝ)*row x y j (f k))*(x j-y j)=
      prod P (values f x) i-prod P (values f y) i := by
    simp only [Finset.sum_mul,mul_assoc]; rw [Finset.sum_comm]
    simp only [←Finset.mul_sum]
    simp_rw [←Secant.expansion x y]
    simp only [mul_sub,Finset.sum_sub_distrib,prod,values]
  rw [id]
  change x i-prod P (values f x) i-(y i-prod P (values f y) i)=
    (∑ j : Fin n,(eye i j:ℝ)*(x j-y j))-(prod P (values f x) i-prod P (values f y) i)
  rw [show (∑ j : Fin n,(eye i j:ℝ)*(x j-y j))=x i-y i from eye_real i (x-y)]
  ring

theorem coeff_holds {n : ℕ} {f : Fin n → Expr} {P : Mat n ℚ} {x y : Vec n} {b : ℕ → Box}
    (bx : ∀ k,(b k).Holds (extend x k)) (by' : ∀ k,(b k).Holds (extend y k)) (i j : Fin n) :
    (defect P (jacobian f b) i j).Holds (coeff f P x y i j) :=
  Box.sub_holds (Box.exact_point _) (bsum_holds (fun k =>
    Box.rounded_holds (Box.times_holds (Box.exact_point _) (deriv_sound bx by' j (f k)))))

theorem row_bound {n : ℕ} (m : Fin n → Box) (a v : Vec n) {D : ℝ}
    (p : 0≤D) (ab : ∀ j,(m j).Holds (a j)) (vb : ∀ j,|v j|≤D)
    (size : ∑ j,magnitude (m j)≤1/2) : |∑ j,a j*v j|≤D/2 := by
  have tri := Finset.abs_sum_le_sum_abs (fun j => a j*v j) (univ : Finset (Fin n))
  have part (j : Fin n) : |a j*v j|≤(magnitude (m j):ℝ)*D := by
    rw [abs_mul]; exact mul_le_mul (abs_bound (ab j)) (vb j) (abs_nonneg _) ((abs_nonneg _).trans (abs_bound (ab j)))
  have sm : (∑ j, (magnitude (m j):ℝ))≤1/2 := by
    have cast : ((∑ j,magnitude (m j):ℚ):ℝ)≤((1/2:ℚ):ℝ) := Rat.cast_le.mpr size
    push_cast at cast; exact cast
  have u := Finset.sum_le_sum (s:=univ) (fun j _ => part j)
  rw [←Finset.sum_mul] at u
  exact (tri.trans u).trans ((mul_le_mul_of_nonneg_right sm p).trans_eq (by ring))

def residual {n : ℕ} (f : Fin n → Expr) (P : Mat n ℚ) (c : Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ k,P i k*rational (centerQ c) (f k)

private theorem center_eval {n : ℕ} (c : Fin n → ℚ) (e : Expr) :
    ((rational (centerQ c) e):ℝ)=value (extend (center c)) e := by
  rw [rational_value]
  congr 1; funext j; by_cases h : j<n <;> simp [centerQ,extend,center,h]

theorem center_step {n : ℕ} (f : Fin n → Expr) (P : Mat n ℚ) (c : Fin n → ℚ) {r : ℚ}
    (r0 : 0≤r) (small : ∀ i,|residual f P c i|≤r/2) :
    dist (iterate f P (center c)) (center c)≤(r:ℝ)/2 := by
  apply (dist_pi_le_iff (by exact_mod_cast (show 0≤r/2 by linarith))).mpr
  intro i
  have h : |(residual f P c i:ℝ)|≤(r:ℝ)/2 := by exact_mod_cast small i
  rw [Real.dist_eq]
  change |center c i-prod P (values f (center c)) i-center c i|≤_
  rw [show center c i-prod P (values f (center c)) i-center c i= -prod P (values f (center c)) i by ring,abs_neg]
  convert h using 2
  simp only [prod,residual,values,Rat.cast_sum,Rat.cast_mul,center_eval]

theorem fixed {n : ℕ} (f : Fin n → Expr) (P : Mat n ℚ) (c : Fin n → ℚ) {r : ℚ}
    (r0 : 0≤r) (small : ∀ i,|residual f P c i|≤r/2)
    (slope : ∀ i,∑ j,magnitude (defect P (jacobian f (cube c r)) i j)≤1/2) :
    ∃ x ∈ closedBall (center c) (r:ℝ),prod P (values f x)=0 := by
  let S := closedBall (center c) (r:ℝ)
  let T := iterate f P
  have rr : 0≤(r:ℝ) := by exact_mod_cast r0
  have bc : center c∈S := mem_closedBall_self rr
  have lips (x : Vec n) (hx : x∈S) (y : Vec n) (hy : y∈S) : dist (T x) (T y)≤dist x y/2 := by
    apply (dist_pi_le_iff (by positivity)).mpr; intro i
    rw [Real.dist_eq,show T x i-T y i=_ from expansion f P x y i]
    exact row_bound _ _ _ dist_nonneg (coeff_holds (in_cube hx) (in_cube hy) i)
      (fun j => (Real.dist_eq ..) ▸ dist_le_pi_dist x y j) (slope i)
  have maps : MapsTo T S S := by
    intro x hx
    have near := lips x hx (center c) bc
    have init := center_step f P c r0 small
    change dist (T (center c)) (center c)≤(r:ℝ)/2 at init
    exact (dist_triangle _ (T (center c)) _).trans (by linarith only [near,init,mem_closedBall.mp hx])
  have contraction : ContractingWith (1/2) (maps.restrict T S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    change dist (T x.val) (T y.val)≤((1/2:NNReal):ℝ)*dist x.val y.val
    norm_num; linarith only [lips x x.property y y.property]
  obtain ⟨x,hx,hfix,_,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete maps contraction bc (by simp)
  refine ⟨x,hx,?_⟩
  funext i; have p := congrFun hfix.eq i
  change x i-prod P (values f x) i=x i at p
  change _=0; linarith only [p]

/-- A rational left inverse approximation certifies injectivity, without a determinant expansion. -/
theorem injective {n : ℕ} (P L : Mat n ℚ)
    (tight : ∀ i,∑ j : Fin n,|eye i j-∑ k,L i k*P k j|≤1/2)
    (x : Vec n) (zero : prod P x=0) : x=0 := by
  let A := fun i j => eye i j-∑ k,L i k*P k j
  have identity (i : Fin n) : ∑ j,(A i j:ℝ)*x j=x i := by
    simp only [A,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,sub_mul,Finset.sum_sub_distrib,eye_real]
    have e : (∑ j,(∑ k,(L i k:ℝ)*(P k j:ℝ))*x j)=prod L (prod P x) i := by
      unfold prod; simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]; rw [Finset.sum_comm]
    rw [e,zero]; simp [prod]
  have le : ‖x‖≤‖x‖/2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr; intro i
    rw [Real.norm_eq_abs,←identity i]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc ∑ j, |(A i j:ℝ)*x j| ≤ ∑ j, |(A i j:ℝ)| * ‖x‖ := by
          apply Finset.sum_le_sum; intro j _; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) (abs_nonneg _)
      _ ≤ ‖x‖/2 := by
        rw [←Finset.sum_mul]
        have t : (∑ j, |(A i j:ℝ)|)≤1/2 := by
          have cast : ((∑ j, |A i j|:ℚ):ℝ)≤((1/2:ℚ):ℝ) := Rat.cast_le.mpr (tight i)
          push_cast at cast; exact cast
        nlinarith only [mul_le_mul_of_nonneg_right t (norm_nonneg x)]
  exact norm_eq_zero.mp (by linarith only [le,norm_nonneg x])

theorem exists_root {n : ℕ} (f : Fin n → Expr) (P L : Mat n ℚ) (c : Fin n → ℚ) {r : ℚ}
    (r0 : 0≤r) (small : ∀ i,|residual f P c i|≤r/2)
    (slope : ∀ i,∑ j,magnitude (defect P (jacobian f (cube c r)) i j)≤1/2)
    (tight : ∀ i,∑ j : Fin n,|eye i j-∑ k,L i k*P k j|≤1/2) :
    ∃ x : Vec n, (∀ k,(cube c r k).Holds (extend x k)) ∧ ∀ i,value (extend x) (f i)=0 := by
  obtain ⟨x,hx,z⟩ := fixed f P c r0 small slope
  exact ⟨x,in_cube hx,fun i => congrFun (injective P L tight _ z) i⟩

end
end MO136061.ValidatedRoot

end

section

namespace MO136061.ContactSystem
def mult (i : ℕ) := 2*i+1
def wt (i : ℕ) : ℚ := 8/(9*(mult i:ℚ)^2-1)
end MO136061.ContactSystem

namespace MO136061.ResidualBudget
def w (j : ℕ) : ℚ := 8/((j:ℚ)^2-1)
end MO136061.ResidualBudget

namespace MO136061.CertifiedDeficit
def top : ℚ := 127324/100000
def bottom : ℚ := 127323/100000

theorem pi_bounds : (bottom:ℝ)≤4/Real.pi ∧ 4/Real.pi≤(top:ℝ) := by
  norm_num [bottom,top]; constructor
  · rw [le_div_iff₀ Real.pi_pos]; linarith only [Real.pi_lt_d6]
  · rw [div_le_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_d6]
end MO136061.CertifiedDeficit

end

section

/-! Polynomial equations for the symmetric Chebyshev contact profiles. -/

open Finset MO136061.IntervalForms MO136061.IntervalForms.Expr
namespace MO136061.ContactSystem

def addTerms (f : ℕ → Expr) : ℕ → Expr
  | 0 => 0
  | n+1 => addTerms f n+f n

theorem terms (ρ : ℕ → ℝ) (f : ℕ → Expr) (n : ℕ) :
    value ρ (addTerms f n)=∑ i ∈ range n,value ρ (f i) := by
  induction n with
  | zero => simp [addTerms]
  | succ n h => simp [addTerms,Finset.sum_range_succ,h]

/-- First-kind Chebyshev polynomial and its first derivative, using doubling. -/
def jet (x : Expr) (k : ℕ) : Expr × Expr :=
  if z : k=0 then (1,0) else if o : k=1 then (x,1) else
  let p := jet x (k/2)
  if k%2=0 then (2*p.1^2-1,4*p.1*p.2) else
    let q := jet x (k/2+1)
    (2*p.1*q.1-x,2*(p.2*q.1+p.1*q.2)-1)
termination_by k
decreasing_by all_goals omega

@[simp] theorem jet_0 (x : Expr) : jet x 0=(1,0) := by rw [jet]; rfl
@[simp] theorem jet_1 (x : Expr) : jet x 1=(x,1) := by rw [jet]; rfl
@[simp] theorem jet_2 (x : Expr) : jet x 2=(2*(jet x 1).1^2-1,4*(jet x 1).1*(jet x 1).2) := by rw [jet]; rfl
@[simp] theorem jet_3 (x : Expr) : jet x 3=(2*(jet x 1).1*(jet x 2).1-x,2*((jet x 1).2*(jet x 2).1+(jet x 1).1*(jet x 2).2)-1) := by rw [jet]; rfl
@[simp] theorem jet_4 (x : Expr) : jet x 4=(2*(jet x 2).1^2-1,4*(jet x 2).1*(jet x 2).2) := by rw [jet]; rfl
@[simp] theorem jet_5 (x : Expr) : jet x 5=(2*(jet x 2).1*(jet x 3).1-x,2*((jet x 2).2*(jet x 3).1+(jet x 2).1*(jet x 3).2)-1) := by rw [jet]; rfl
@[simp] theorem jet_6 (x : Expr) : jet x 6=(2*(jet x 3).1^2-1,4*(jet x 3).1*(jet x 3).2) := by rw [jet]; rfl
@[simp] theorem jet_7 (x : Expr) : jet x 7=(2*(jet x 3).1*(jet x 4).1-x,2*((jet x 3).2*(jet x 4).1+(jet x 3).1*(jet x 4).2)-1) := by rw [jet]; rfl
@[simp] theorem jet_8 (x : Expr) : jet x 8=(2*(jet x 4).1^2-1,4*(jet x 4).1*(jet x 4).2) := by rw [jet]; rfl
@[simp] theorem jet_9 (x : Expr) : jet x 9=(2*(jet x 4).1*(jet x 5).1-x,2*((jet x 4).2*(jet x 5).1+(jet x 4).1*(jet x 5).2)-1) := by rw [jet]; rfl

def interior (m : ℕ) := m/2
def count (m : ℕ) := (m+1)/2
def xvar (m i : ℕ) := var (m+i)
def mass (m i : ℕ) := var (m+interior m+i)
def node (m i : ℕ) := if i<m%2 then (1:Expr) else xvar m (i-m%2)
def profile (m : ℕ) (x : Expr) := addTerms (fun j => var j*(jet x (mult j)).1) m
def slope (m : ℕ) (x : Expr) := addTerms (fun j => var j*(jet x (mult j)).2) m

def equation (m i : ℕ) : Expr :=
  if i<count m then profile m (node m i)-1 else
  if i<m then slope m (xvar m (i-count m)) else
  let j := i-m
  num (wt j)*var j-addTerms (fun k => mass m k*(jet (node m k) (mult j)).1) (count m)

/-- Derivatives and values of the computed polynomial are interpreted at the same node. -/
theorem trig (ρ : ℕ → ℝ) (x : Expr) (t : ℝ) (h : value ρ x=Real.cos t) (k : ℕ) :
    value ρ (jet x k).1=Real.cos ((k:ℝ)*t) ∧
    value ρ (jet x k).2*Real.sin t=(k:ℝ)*Real.sin ((k:ℝ)*t) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases z : k=0
    · subst k; simp [jet]
    by_cases o : k=1
    · subst k; simp [jet,h]
    let l := k/2
    have lo : l<k := by dsimp [l]; omega
    obtain ⟨a,b⟩ := ih l lo
    by_cases even : k%2=0
    · have key : (k:ℝ)=2*(l:ℝ) := by exact_mod_cast (show k=2*l by dsimp [l]; omega)
      rw [jet, dif_neg z,dif_neg o,if_pos even]
      simp only [value_sub,value_mul,value_pow,value_2,value_1,value_4]
      change value ρ (jet x l).1=_ at a
      change 2*(value ρ (jet x l).1)^2-1=_ ∧ 4*value ρ (jet x l).1*value ρ (jet x l).2*Real.sin t=_
      rw [key,show 2*(l:ℝ)*t=2*((l:ℝ)*t) by ring,Real.cos_two_mul,Real.sin_two_mul,a]
      exact ⟨rfl,by linear_combination 4*Real.cos ((l:ℝ)*t)*b⟩
    · have next : l+1<k := by dsimp [l]; omega
      obtain ⟨c,d⟩ := ih (l+1) next
      have key : (k:ℝ)=2*(l:ℝ)+1 := by exact_mod_cast (show k=2*l+1 by dsimp [l]; omega)
      let u := (l:ℝ)*t
      let v := ((l+1:ℕ):ℝ)*t
      have uv : v-u=t := by dsimp [u,v]; push_cast; ring
      have sum : (k:ℝ)*t=u+v := by dsimp [u,v]; rw [key]; push_cast; ring
      change value ρ (jet x l).1=Real.cos u at a
      change value ρ (jet x l).2*Real.sin t=(l:ℝ)*Real.sin u at b
      change value ρ (jet x (l+1)).1=Real.cos v at c
      change value ρ (jet x (l+1)).2*Real.sin t=((l+1:ℕ):ℝ)*Real.sin v at d
      rw [jet,dif_neg z,dif_neg o,if_neg even]
      simp only [value_sub,value_mul,value_add,value_2,value_1]
      change 2*value ρ (jet x l).1*value ρ (jet x (l+1)).1-value ρ x=_ ∧
        (2*(value ρ (jet x l).2*value ρ (jet x (l+1)).1+value ρ (jet x l).1*value ρ (jet x (l+1)).2)-1)*Real.sin t=_
      rw [a,c,h,sum,←uv,Real.cos_sub,Real.cos_add,Real.sin_sub,Real.sin_add]
      rw [←uv,Real.sin_sub] at b d
      push_cast at d
      exact ⟨by ring,by rw [key]; linear_combination 2*Real.cos v*b+2*Real.cos u*d⟩

end MO136061.ContactSystem

end

section

/-! Outward-rounded Schur elimination for positive definite sampled forms. -/

open Finset
namespace MO136061.CertifiedGram
open IntervalForms

abbrev Table (α : Type) := ℕ → ℕ → α

def form (n : ℕ) (A : Table ℝ) (x : ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, A i j*x i*x j

noncomputable def schur (A : Table ℝ) (n i j : ℕ) := A i j-(A i n*A j n)/A n n

def step (B : Table Box) (n i j : ℕ) : Box :=
  ((B i j).sub (((B i n).times (B j n)).times (B n n).inv)).rounded

theorem step_holds {A : Table ℝ} {B : Table Box} {n : ℕ}
    (h : ∀ i<n+1,∀ j<n+1,(B i j).Holds (A i j)) (p : 0<(B n n).lo) {i j : ℕ} (hi : i<n) (hj : j<n) :
    (step B n i j).Holds (schur A n i j) := by
  have e := Box.times_holds (Box.times_holds (h i (by omega) n (by omega)) (h j (by omega) n (by omega)))
    (Box.inv_holds (h n (by omega) n (by omega)) p)
  simpa [schur,step,div_eq_mul_inv] using Box.rounded_holds (Box.sub_holds (h i (by omega) j (by omega)) e)

instance : Inhabited Box := ⟨Box.point 0⟩

def cache (n : ℕ) (f : Table Box) : Table Box :=
  let a := Array.ofFn (fun i : Fin n => Array.ofFn (fun j : Fin n => f i j))
  fun i j => (a[i]?.getD #[])[j]?.getD default

theorem cached {n i j : ℕ} (f : Table Box) (hi : i<n) (hj : j<n) : cache n f i j=f i j := by
  simp [cache,hi,hj]

def check : ℕ → Table Box → Bool
  | 0, _ => true
  | n+1, b => decide (0<(b n n).lo) && check n (cache n (step b n))

private theorem split (n : ℕ) (A : Table ℝ) (x : ℕ → ℝ) (p : 0<A n n)
    (sym : ∀ i<n+1,∀ j<n+1,A i j=A j i) :
    form (n+1) A x=form n (schur A n) x+
      A n n*(x n+(∑ i ∈ range n, A i n*x i)/A n n)^2 := by
  let S := ∑ i ∈ range n, A i n*x i
  have expand : form (n+1) A x=form n A x+2*x n*S+A n n*(x n)^2 := by
    unfold form; rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ (f:=fun j => A _ j*x _*x j)]
    rw [Finset.sum_add_distrib]
    have col : (∑ i ∈ range n, A i n*x i*x n)=S*x n := (Finset.sum_mul ..).symm
    have row : (∑ j ∈ range n, A n j*x n*x j)=S*x n := by
      dsimp [S]; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj; rw [sym n (by omega) j (Nat.lt_succ_of_lt (mem_range.mp hj))]
      ring
    rw [col,row]; ring
  have correction : form n (schur A n) x=form n A x-S*S/A n n := by
    simp only [form,schur,sub_mul,Finset.sum_sub_distrib]
    congr 1
    dsimp only [S]
    simp only [Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj; ring
  rw [expand,correction]; change _=form n A x-S*S/A n n+A n n*(x n+S/A n n)^2
  field_simp [p.ne']; ring

/-- Every accepted rational enclosure proves strict positivity, with the full equality case. -/
theorem sound (n : ℕ) (b : Table Box) (A : Table ℝ)
    (bounds : ∀ i<n,∀ j<n,(b i j).Holds (A i j))
    (sym : ∀ i<n,∀ j<n,A i j=A j i)
    (valid : check n b=true) (x : ℕ → ℝ) :
    0≤form n A x ∧ (form n A x=0 → ∀ i<n,x i=0) := by
  induction n generalizing b A with
  | zero => simp [form]
  | succ n ih =>
    obtain ⟨root,tail⟩ := Bool.and_eq_true_iff.mp valid
    have p : 0<(b n n).lo := of_decide_eq_true root
    have pa : 0<A n n := (show 0<((b n n).lo:ℝ) by exact_mod_cast p).trans_le (bounds n (by omega) n (by omega)).1
    have bh (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<n) : (cache n (step b n) i j).Holds (schur A n i j) := by
      rw [cached _ hi hj]; exact step_holds bounds p hi hj
    have sh (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<n) : schur A n i j=schur A n j i := by
      unfold schur; rw [sym i (by omega) j (by omega)]; ring
    obtain ⟨psd,kernel⟩ := ih _ _ bh sh tail
    rw [split n A x pa sym]
    refine ⟨add_nonneg psd (mul_nonneg pa.le (sq_nonneg _)),?_⟩
    intro eq
    have zero := (add_eq_zero_iff_of_nonneg psd (mul_nonneg pa.le (sq_nonneg _))).mp eq
    have z := kernel zero.1
    have sum : (∑ i ∈ range n,A i n*x i)=0 := Finset.sum_eq_zero (fun i hi => by rw [z i (mem_range.mp hi),mul_zero])
    rw [sum,zero_div,add_zero] at zero
    have last := sq_eq_zero_iff.mp ((mul_eq_zero.mp zero.2).resolve_left pa.ne')
    intro i hi
    rcases lt_or_ge i n with h|h
    · exact z i h
    · simpa [show i=n by omega] using last

end MO136061.CertifiedGram

end

section

/-! Rigidity from three angular contact estimates at cutoffs through eight. -/

open Set

namespace MO136061.ContactEstimate
noncomputable section

def mode (n a b t : ℝ) := a*Real.cos (n*t)+b*Real.sin (n*t)
def perp (n a b t : ℝ) := b*Real.cos (n*t)-a*Real.sin (n*t)

private theorem mode_deriv (n a b t : ℝ) :
    HasDerivAt (mode n a b) (n*perp n a b t) t := by
  have h := (hasDerivAt_id t).const_mul n
  convert (((Real.hasDerivAt_cos _).comp t h).const_mul a).add
    (((Real.hasDerivAt_sin _).comp t h).const_mul b) using 1 <;>
    first | rfl | (dsimp [perp]; ring)

private theorem perp_deriv (n a b t : ℝ) :
    HasDerivAt (perp n a b) (-n*mode n a b t) t := by
  have h := (hasDerivAt_id t).const_mul n
  convert (((Real.hasDerivAt_cos _).comp t h).const_mul b).sub
    (((Real.hasDerivAt_sin _).comp t h).const_mul a) using 1 <;>
    first | rfl | (dsimp [mode]; ring)

private theorem mode_sq (n a b t : ℝ) : (mode n a b t)^2 ≤ a^2+b^2 := by
  have id : (mode n a b t)^2+(perp n a b t)^2=a^2+b^2 := by
    unfold mode perp
    linear_combination (a^2+b^2)*(Real.sin_sq_add_cos_sq (n*t))
  linarith [sq_nonneg (perp n a b t)]

/-- A lower bound on the second derivative controls the loss from a supporting level. -/
theorem slope_budget {f g h : ℝ → ℝ} (df : ∀ x, HasDerivAt f (g x) x)
    (dg : ∀ x, HasDerivAt g (h x) x) (lower : ∀ x, -79≤h x) (bound : ∀ x, f x ≤ 1)
    (t : ℝ) : g t^2 ≤ 158*(1-f t) := by
  have inc : Monotone (fun x => g x+79*x) := by
    apply monotone_of_hasDerivAt_nonneg (f:=fun x => g x+79*x) (f':=fun x => h x+79)
    · intro x
      convert (dg x).add ((hasDerivAt_id x).const_mul 79) using 1 <;>
        first | rfl | ring
    · intro x; change 0≤h x+79; linarith [lower x]
  let F := fun x => f x-g t*(x-t)+(79/2)*(x-t)^2
  let G := fun x => (g x+79*x)-(g t+79*t)
  have derivF (x : ℝ) : HasDerivAt F (G x) x := by
    have k := (hasDerivAt_id x).sub_const t
    convert ((df x).sub (k.const_mul (g t))).add ((k.pow 2).const_mul (79/2)) using 1 <;>
      first | rfl | (dsimp [G]; ring)
  have continuousF := continuous_iff_continuousAt.mpr (fun x => (derivF x).continuousAt)
  have minimum (y : ℝ) : F t ≤ F y := by
    rcases le_total t y with le | le
    · have mono : MonotoneOn F (Ici t) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        continuousF.continuousOn (fun x _ => (derivF x).hasDerivWithinAt)
        (fun x hx => sub_nonneg.mpr (inc (show t ≤ x from interior_subset (s:=Ici t) hx)))
      exact mono (by simp) le le
    · have anti : AntitoneOn F (Iic t) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
        continuousF.continuousOn (fun x _ => (derivF x).hasDerivWithinAt)
        (fun x hx => sub_nonpos.mpr (inc (show x ≤ t from interior_subset (s:=Iic t) hx)))
      exact anti le (by simp) le
  have m := minimum (t+g t/79)
  dsimp only [F] at m
  linarith only [m,bound (t+g t/79)]

def poly (A u v r s t : ℝ) := mode 3 A 0 t+mode 5 u v t+mode 7 r s t
def speed (A u v r s t : ℝ) := 3*perp 3 A 0 t+5*perp 5 u v t+7*perp 7 r s t

theorem three_slope (A u v r s : ℝ) (sum : A^2+u^2+v^2+r^2+s^2 ≤ 2)
    (hf : ∀ t, poly A u v r s t ≤ 1) (t : ℝ) :
    (speed A u v r s t)^2 ≤ 158*(1-poly A u v r s t) := by
  apply slope_budget (h:=fun t => -(9*mode 3 A 0 t + 25*mode 5 u v t + 49*mode 7 r s t))
    (fun x => ((mode_deriv 3 A 0 x).add (mode_deriv 5 u v x)).add (mode_deriv 7 r s x)) ?_ ?_ hf t
  · intro x
    convert (((perp_deriv 3 A 0 x).const_mul 3).add ((perp_deriv 5 u v x).const_mul 5)).add
      ((perp_deriv 7 r s x).const_mul 7) using 1 <;> first | rfl | ring
  · intro x
    set p := mode 3 A 0 x
    set q := mode 5 u v x
    set z := mode 7 r s x
    have budget : p^2+q^2+z^2 ≤ 2 := by
      linarith [mode_sq 3 A 0 x,mode_sq 5 u v x,mode_sq 7 r s x]
    have cs : (9*p+25*q+49*z)^2 ≤ 3107*(p^2+q^2+z^2) := by
      nlinarith only [sq_nonneg (25*p-9*q),sq_nonneg (49*p-9*z),sq_nonneg (49*q-25*z)]
    nlinarith only [cs,budget,sq_nonneg (9*p+25*q+49*z-79)]

private theorem three_samples {A c e p q k : ℝ} (hs : k^2=3/4)
    (h0 : A+c≤1) (hp : A-c/2+k*e≤1) (hm : A-c/2-k*e≤1)
    (v0 : p^2≤158*(1-(A+c)))
    (vp : (-p/2+k*q)^2≤158*(1-(A-c/2+k*e)))
    (vm : (-p/2-k*q)^2≤158*(1-(A-c/2-k*e))) :
    0≤1-A ∧ c^2+e^2≤4*(1-A)^2 ∧ p^2+q^2≤316*(1-A) := by
  set x := 1-(A+c)
  set y := 1-(A-c/2+k*e)
  set z := 1-(A-c/2-k*e)
  have xy := mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hp)
  have xz := mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hm)
  have yz := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hm)
  have id1 : 4*(1-A)^2-(c^2+e^2)=4/3*(x*y+x*z+y*z) := by
    dsimp [x,y,z]; linear_combination (4/3*e^2)*hs
  have id2 : p^2+(-p/2+k*q)^2+(-p/2-k*q)^2=3/2*(p^2+q^2) := by
    linear_combination (2*q^2)*hs
  dsimp only [x,y,z] at v0 vp vm
  refine ⟨by linarith only [h0,hp,hm],?_,by linarith only [id2,v0,vp,vm]⟩
  dsimp only [x,y,z] at id1
  linarith only [id1,xy,xz,yz]

private theorem rigidity {A u v r s : ℝ} (apos : 0 ≤ A) (sum : A^2+u^2+v^2+r^2+s^2≤2)
    (maximum : 1 ≤ A^2+(u^2+v^2)/3+(r^2+s^2)/6)
    (dpos : 0≤1-A) (cs : (u+r)^2+(s-v)^2 ≤ 4*(1-A)^2)
    (ds : (5*v+7*s)^2+(5*u-7*r)^2 ≤ 316*(1-A)) :
    u=0 ∧ v=0 ∧ r=0 ∧ s=0 := by
  have large : 7/10 ≤ A := by
    by_contra! lt
    linarith only [sum,maximum,sq_nonneg r,sq_nonneg s,
      mul_pos (sub_pos.mpr lt) (by linarith : 0<7/10+A)]
  let E := (u^2+v^2)/3+(r^2+s^2)/6
  let C := (u+r)^2+(s-v)^2
  let D := (5*v+7*s)^2+(5*u-7*r)^2
  have bound : 288*E ≤ 89*C+(19/16)*D := by
    dsimp only [E,C,D]
    linarith only [sq_nonneg (16*(u+r)-(5*u-7*r)),sq_nonneg (16*(s-v)+(5*v+7*s))]
  have small : 288*E ≤ 356*(1-A)^2+(1501/4)*(1-A) := by
    change C ≤ _ at cs
    change D ≤ _ at ds
    linarith only [bound,cs,ds]
  have loss : 1-A=0 := by
    by_contra ne
    have pos := lt_of_le_of_ne dpos (Ne.symm ne)
    have prod := mul_pos pos (show 0<803/4-644*(1-A) by linarith only [large])
    dsimp only [E] at small
    linarith only [prod,small,maximum]
  rw [loss] at small
  dsimp [E] at small
  have vanish (x : ℝ) (hx : x^2 ≤ 0) : x=0 := sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _))
  exact ⟨vanish u (by linarith only [small,sq_nonneg v,sq_nonneg r,sq_nonneg s]),
    vanish v (by linarith only [small,sq_nonneg u,sq_nonneg r,sq_nonneg s]),
    vanish r (by linarith only [small,sq_nonneg u,sq_nonneg v,sq_nonneg s]),
    vanish s (by linarith only [small,sq_nonneg u,sq_nonneg v,sq_nonneg r])⟩

/-- At an extremizer of a polynomial with frequencies 3, 5 and 7, only
the third frequency survives. The three contact directions are 0 and ±2π/3. -/
theorem three_frequency_rigidity {A u v r s : ℝ} (ha : 0 ≤ A)
    (sum : A^2+u^2+v^2+r^2+s^2 ≤ 2)
    (maximum : 1 ≤ A^2+(u^2+v^2)/3+(r^2+s^2)/6)
    (hf : ∀ t, poly A u v r s t ≤ 1) : u=0 ∧ v=0 ∧ r=0 ∧ s=0 := by
  let x := 2*Real.pi/3
  let k := Real.sin x
  have c1 : Real.cos x = -1/2 := by
    rw [show x=Real.pi-Real.pi/3 by dsimp [x]; ring,Real.cos_pi_sub,Real.cos_pi_div_three]
    ring
  have hc : Real.cos x ^ 2=1/4 := by rw [c1]; norm_num
  have hs : k^2=3/4 := by dsimp [k]; linarith only [Real.sin_sq_add_cos_sq x,hc]
  have t3 : 3*x=2*Real.pi := by dsimp [x]; ring
  have t5 : 5*x= -x+2*Real.pi+2*Real.pi := by dsimp [x]; ring
  have t7 : 7*x=x+2*Real.pi+2*Real.pi := by dsimp [x]; ring
  have sampling :
      poly A u v r s 0=A+(u+r) ∧
      poly A u v r s x=A-(u+r)/2+k*(s-v) ∧
      poly A u v r s (-x)=A-(u+r)/2-k*(s-v) ∧
      speed A u v r s 0=5*v+7*s ∧
      speed A u v r s x= -(5*v+7*s)/2+k*(5*u-7*r) ∧
      speed A u v r s (-x)= -(5*v+7*s)/2-k*(5*u-7*r) := by
    simp only [poly,speed,mode,perp,mul_zero,Real.sin_zero,Real.cos_zero,mul_neg,Real.sin_neg,
      Real.cos_neg,t3,t5,t7,Real.cos_add_two_pi,Real.sin_add_two_pi,Real.cos_two_pi,
      Real.sin_two_pi,c1,k]
    exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩
  obtain ⟨f0,fp,fm,v0,vp,vm⟩ := sampling
  have a0 := hf 0
  have ap := hf x
  have am := hf (-x)
  have b0 := three_slope A u v r s sum hf 0
  have bp := three_slope A u v r s sum hf x
  have bm := three_slope A u v r s sum hf (-x)
  rw [f0] at a0 b0
  rw [fp] at ap bp
  rw [fm] at am bm
  rw [v0] at b0
  rw [vp] at bp
  rw [vm] at bm
  obtain ⟨d,c,e⟩ := three_samples hs a0 ap am b0 bp bm
  exact rigidity ha sum maximum d c e

end
end MO136061.ContactEstimate

end

section

/-! Unconditional reflection symmetry of every area minimizer through cutoff eight. -/

open MO136061.Geometry MO136061.FourierEnergy MO136061.Normalized
open MO136061.FourierBall MO136061.ContactEstimate OMA.S_mo_136061 MeasureTheory

namespace MO136061.SmallDegrees
noncomputable section

def pad (N : ℕ) (a : ℕ → ℝ) (j : ℕ) : ℝ := if j≤N then a j else 0

private theorem sum_pad {N M : ℕ} (le : N≤M) (a b : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ) (zero : ∀ j, F j 0 0=0) :
    ∑ j ∈ Finset.range (M+1), F j (pad N a j) (pad N b j) =
      ∑ j ∈ Finset.range (N+1), F j (a j) (b j) := by
  have sub : Finset.range (N+1) ⊆ Finset.range (M+1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset sub (f:=fun j => F j (pad N a j) (pad N b j)) (by
    intro j _ hn
    have h : ¬j≤N := by simpa using hn
    simp [pad,h,zero])]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j≤N := by simpa using hj
  simp [pad,h]

theorem padded_ball {N M : ℕ} (le : N≤M) {a b : ℕ → ℝ} (h : Ball N a b) :
    Ball M (pad N a) (pad N b) := by
  obtain ⟨⟨a0,b0,a1,b1,even⟩,hf⟩ := h
  refine ⟨⟨by simp [pad,a0],by simp [pad,b0],by simp [pad,a1],by simp [pad,b1],?_⟩,?_⟩
  · intro j _ hp he
    by_cases hj : j≤N
    · obtain ⟨ha,hb⟩ := even j hj hp he
      simp [pad,hj,ha,hb]
    · simp [pad,hj]
  · intro t
    have eq := sum_pad le a b (fun j c d => c*Real.cos (j*t)+d*Real.sin (j*t))
      (fun _ => by simp)
    simpa only [wave,eq] using hf t

theorem padded_score {N M : ℕ} (le : N≤M) (a b : ℕ → ℝ) :
    score M (pad N a) (pad N b)=score N a b :=
  sum_pad le a b (fun j c d => weight j*(c^2+d^2)) (fun _ => by simp)

private theorem sin_coeffs_zero {a b : ℕ → ℝ} (h : Ball 8 a b)
    (ha : 0 ≤ a 3) (hb : b 3=0) (hm : 1≤score 8 a b) : ∀ j≤8, b j=0 := by
  have even := h.1.2.2.2.2
  obtain ⟨a2,b2⟩ := even 2 (by decide) (by decide) (by decide)
  obtain ⟨a4,b4⟩ := even 4 (by decide) (by decide) (by decide)
  obtain ⟨a6,b6⟩ := even 6 (by decide) (by decide) (by decide)
  obtain ⟨a8,b8⟩ := even 8 (by decide) (by decide) (by decide)
  have a0 := h.1.1
  have b0 := h.1.2.1
  have a1 := h.1.2.2.1
  have b1 := h.1.2.2.2.1
  have H := budget h
  norm_num [Finset.sum_range_succ,a0,b0,a1,b1,a2,b2,a4,b4,a6,b6,a8,b8,hb] at H
  norm_num [score,weight,Finset.sum_range_succ,a0,b0,a1,b1,a2,b2,a4,b4,a6,b6,a8,b8,hb] at hm
  have bound (t : ℝ) : poly (a 3) (a 5) (b 5) (a 7) (b 7) t ≤ 1 := by
    have z := (abs_le.mp (h.2 t)).2
    simpa [wave,Finset.sum_range_succ,a0,b0,a1,b1,a2,b2,a4,b4,a6,b6,a8,b8,hb,poly,ContactEstimate.mode] using z
  obtain ⟨_,b5,_,b7⟩ := three_frequency_rigidity ha (by linarith only [H])
    (by linarith only [hm]) bound
  intro j hj
  interval_cases j <;> assumption

theorem small_phase {N : ℕ} (hn : 3≤N) (cut : N≤8) {a b : ℕ → ℝ}
    (hf : Ball N a b) (hm : Maximal N a b) : Phased N a b := by
  obtain ⟨φ,ha,hb⟩ := orient a b
  have rot := rotated_ball hf φ
  have p := padded_ball cut rot
  have scoreBound : 1≤score 8 (pad N (cosine φ a b)) (pad N (sine φ a b)) := by
    rw [padded_score cut,rotate_score]
    exact score_ge_one hn hm
  have az : 0≤pad N (cosine φ a b) 3 := by simpa [pad,hn] using ha
  have bz : pad N (sine φ a b) 3=0 := by simpa [pad,hn] using hb
  have van := sin_coeffs_zero p az bz scoreBound
  refine ⟨φ,fun j hj => ?_⟩
  have jle : j≤N := by simpa using hj
  have z := van j (jle.trans cut)
  simpa only [pad,if_pos jle,sine,sub_eq_zero] using z

theorem symmetry_of_phases {N : ℕ} {o : ℝ × ℝ} {K : Set (ℝ × ℝ)} {a b : ℕ → ℝ}
    (hr : ∀ t, supportAt K o t=wave N a b t) (h : Phased N a b) :
    ∃ (φ : ℝ) (c : ℕ → ℝ), ∀ t, supportAt K o (φ+t)=
      ∑ j ∈ Finset.range (N+1), c j*Real.cos (j*t) := by
  obtain ⟨φ,hp⟩ := h
  refine ⟨φ,cosine φ a b,fun t => ?_⟩
  rw [hr,←rotate_wave]
  apply Finset.sum_congr rfl
  intro j hj
  simp [sine,hp j hj]

theorem symmetry_from_normalized {w : ℝ} {N : ℕ}
    (phases : 5≤N → ∀ a b, Ball N a b → Maximal N a b → Phased N a b) {K : Set (ℝ × ℝ)}
    (hw : 0<w) (hK : Admissible w N K) (min : ∀ L, Admissible w N L → volume K ≤ volume L) :
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ t, supportAt K o (φ+t)=
      ∑ j ∈ Finset.range (N+1), c j*Real.cos (j*t) := by
  by_cases low : N≤4
  · exact OMA.R_mo_136061_R1.symmetry_of_degree_le_four low hK
  have hn : 5≤N := by omega
  obtain ⟨o,a,b,repr,a0,b0,a1,b1,even⟩ := OMA.R_mo_136061_R1.centeredSupport hK
  have curv := OMA.R_mo_136061_R1.curvature_nonneg hK.1
    (hK.2.2.1.mono interior_subset) N o a b repr
  have hf : Feasible w N a b := ⟨a0,b0,a1,b1,even,curv⟩
  have hm := geometric_step w N hn K hw hK min o a b repr a0 b0 a1 b1 even
  exact ⟨o,symmetry_of_phases repr (restore_phase hw hf
    (phases hn _ _ (normalize hw hf) (maximal_normalized hw hf hm)))⟩

/-- Reflection symmetry of every geometric area minimizer at each cutoff N ≤ 8. -/
theorem symmetry_through_eight {w : ℝ} {N : ℕ} (cut : N≤8) {K : Set (ℝ × ℝ)}
    (hw : 0<w) (hK : Admissible w N K) (min : ∀ L, Admissible w N L → volume K ≤ volume L) :
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ t, supportAt K o (φ+t)=
      ∑ j ∈ Finset.range (N+1), c j*Real.cos (j*t) := by
  exact symmetry_from_normalized (fun hn _ _ hf hm => small_phase (by omega) cut hf hm) hw hK min

end
end MO136061.SmallDegrees

end

section

/-! Sampled Fourier forms in the odd modes and removal of a known kernel direction. -/

open Finset MO136061.Normalized MO136061.Geometry MO136061.Quadrature MO136061.CertifiedGram
namespace MO136061.FiniteContact
noncomputable section

def freq (i : ℕ) := 2*i+3
def modes (k : ℕ) := (range k).image freq
theorem injective : Function.Injective freq := by intro i j eq; unfold freq at eq; omega

theorem sparse {G : Type*} [AddCommMonoid G] {k : ℕ} {a b : ℕ → ℝ} (h : Centered (2*k+1) a b)
    (F : ℕ → ℝ → ℝ → G) (zero : ∀ j,F j 0 0=0) :
    (∑ j ∈ range (2*k+1+1), F j (a j) (b j))=∑ j ∈ modes k, F j (a j) (b j) := by
  symm; apply Finset.sum_subset
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := mem_range.mp hi; apply mem_range.mpr; unfold freq; omega
  intro j hj out
  have le := mem_range.mp hj
  by_cases z : j=0
  · subst j; rw [h.1,h.2.1,zero]
  by_cases one : j=1
  · subst j; rw [h.2.2.1,h.2.2.2.1,zero]
  have even : Even j := by
    rw [Nat.even_iff]; by_contra hn
    apply out
    exact mem_image.mpr ⟨(j-3)/2,mem_range.mpr (by omega),by unfold freq; omega⟩
  obtain ⟨a',b'⟩ := h.2.2.2.2 j (by omega) (by omega) even
  rw [a',b',zero]

theorem indexed {G : Type*} [AddCommMonoid G] (k : ℕ) (f : ℕ → G) :
    ∑ j ∈ modes k, f j=∑ i ∈ range k,f (freq i) :=
  Finset.sum_image (fun _ _ _ _ eq => injective eq)

def block (s : ℝ) (n : ℕ) (sign : ℝ) (i j : ℕ) :=
  ((1+(i:ℝ)*j/(n:ℝ)^2)*moment s ((i:ℤ)-j)+
   sign*(1-(i:ℝ)*j/(n:ℝ)^2)*moment s ((i:ℤ)+j))/2

theorem sampled {k : ℕ} {a b : ℕ → ℝ} (h : Ball (2*k+1) a b) (s : ℝ) :
    form k (fun i j => block s (2*k+1) 1 (freq i) (freq j)) (a ∘ freq)+
    form k (fun i j => block s (2*k+1) (-1) (freq i) (freq j)) (b ∘ freq)≤1 := by
  let n := 2*k+1
  have w : wave n a b=∑ j ∈ modes k, SampleGram.harmonic j (a j) (b j) := by
    funext t; simp only [Finset.sum_apply,SampleGram.harmonic,cs,sn,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Int.cast_natCast,wave]
    exact sparse h.1 (fun j p q => p*Real.cos (j*t)+q*Real.sin (j*t)) (fun _ => by simp)
  have v : Geometry.slope n a b=∑ j ∈ modes k, SampleGram.velocity j (a j) (b j) := by
    funext t; simp only [Finset.sum_apply,SampleGram.velocity,SampleGram.harmonic,cs,sn,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,Int.cast_natCast,Geometry.slope]
    exact sparse h.1 (fun j p q => (j:ℝ)*q*Real.cos (j*t)+(-(j:ℝ))*p*Real.sin (j*t)) (fun _ => by simp)
  have bnd := SampleGram.majorant s (by dsimp [n]; omega : 0<n) a b (modes k) w v h.2
  simp_rw [indexed] at bnd
  unfold form
  rw [←Finset.sum_add_distrib]
  simp_rw [←Finset.sum_add_distrib]
  apply le_trans _ bnd
  apply le_of_eq
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  simp only [Function.comp_apply,block,SampleGram.entry,n]; ring

theorem energy {k : ℕ} {a b : ℕ → ℝ} (h : Centered (2*k+1) a b) :
    score (2*k+1) a b = ∑ i ∈ range k,weight (freq i)*(a (freq i)^2+b (freq i)^2) :=
  (sparse h (fun j p q => weight j*(p^2+q^2)) (fun _ => by simp)).trans (indexed ..)

theorem mixed (k : ℕ) {A B C : Table ℝ} {h z d : ℝ} (x : ℕ → ℝ)
    (ident : ∀ i<k,∀ j<k,C i j=h*A i j+z*B i j-(if i=j then d*weight (freq i) else 0)) :
    form k C x=h*form k A x+z*form k B x-d*(∑ i ∈ range k,weight (freq i)*x i^2) := by
  classical
  simp only [form,Finset.mul_sum]
  rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i hi
  rw [←Finset.sum_add_distrib]
  have diag : d*(weight (freq i)*x i^2)=∑ j ∈ range k,
      (if i=j then d*weight (freq i) else 0)*x i*x j := by simp [ite_mul,hi,pow_two]; ring
  rw [diag,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j hj
  rw [ident i (mem_range.mp hi) j (mem_range.mp hj)]; ring

theorem bilinear_kernel (n : ℕ) (A : Table ℝ) (x v : ℕ → ℝ) (c : ℝ)
    (sym : ∀ i<n,∀ j<n,A i j=A j i) (kill : ∀ i<n,∑ j ∈ range n,A i j*v j=0) :
    form n A (fun i => x i-c*v i)=form n A x := by
  let bil := fun (p q : ℕ → ℝ) => ∑ i ∈ range n, ∑ j ∈ range n,A i j*p i*q j
  have zero (p : ℕ → ℝ) : bil p v=0 := by
    apply Finset.sum_eq_zero; intro i hi
    rw [show (∑ j ∈ range n,A i j*p i*v j)=p i*∑ j ∈ range n,A i j*v j from by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring,kill i (mem_range.mp hi),mul_zero]
  have symm : bil v x=bil x v := by
    unfold bil; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    rw [sym j (mem_range.mp hj) i (mem_range.mp hi)]; ring
  have id : form n A (fun i => x i-c*v i)=form n A x-c*bil x v-c*bil v x+c^2*bil v v := by
    simp only [form,bil,Finset.mul_sum]
    simp_rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj; ring
  rw [id,symm,zero,zero]; ring

theorem drop_first (n : ℕ) (A : Table ℝ) (x : ℕ → ℝ) (h : x 0=0) :
    form (n+1) A x=form n (fun i j => A (i+1) (j+1)) (fun i => x (i+1)) := by
  unfold form; rw [Finset.sum_range_succ']
  simp only [h,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl; intro i hi
  rw [Finset.sum_range_succ']; simp [h]

theorem from_restricted {n : ℕ} (A B : Table ℝ) (v x y : ℕ → ℝ)
    (nonsing : v 0≠0) (orient : y 0=0)
    (sym : ∀ i<n+1,∀ j<n+1,A i j=A j i) (kill : ∀ i<n+1, ∑ j ∈ range (n+1),A i j*v j=0)
    (cpos : ∀ z,0≤form n (fun i j => A (i+1) (j+1)) z)
    (spos : 0≤form n (fun i j => B (i+1) (j+1)) (fun i => y (i+1)))
    (sdef : form n (fun i j => B (i+1) (j+1)) (fun i => y (i+1))=0 → ∀ i<n,y (i+1)=0)
    (upper : form (n+1) A x+form (n+1) B y≤0) : ∀ i<n+1,y i=0 := by
  let z := fun i => x i-(x 0/v 0)*v i
  have z0 : z 0=0 := by dsimp [z]; rw [div_mul_cancel₀ _ nonsing,sub_self]
  have replace := bilinear_kernel (n+1) A x v (x 0/v 0) sym kill
  change form (n+1) A z=_ at replace
  rw [←replace,drop_first _ _ _ z0,drop_first _ _ _ orient] at upper
  have eq := le_antisymm (by linarith only [upper,cpos (fun i => z (i+1))]) spos
  intro i hi; cases i with
  | zero => exact orient
  | succ i => exact sdef eq i (by omega)

end
end MO136061.FiniteContact

end

section

/-! Monic orthogonal polynomials of a strictly positive interval functional. -/

open Polynomial Set Finset

namespace MO136061.OrthogonalPolynomial
noncomputable section

def Positive (L : ℝ[X] →ₗ[ℝ] ℝ) : Prop :=
  ∀ p : ℝ[X], p≠0 → (∀ x∈Icc (0:ℝ) 1, 0≤p.eval x) → 0<L p

private def series {k : ℕ} (c : Fin k → ℝ) : ℝ[X] :=
  ∑ i : Fin k, c i • X^(i:ℕ)

private theorem coeff_series {k : ℕ} (c : Fin k → ℝ) (i : Fin k) :
    (series c).coeff i=c i := by
  simp only [series,finsetSum_coeff,coeff_smul,coeff_X_pow,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have ne : (i:ℕ)≠j := fun e => h (Fin.ext e.symm)
    simp [ne,ne.symm]
  · simp

private theorem series_deg {k : ℕ} (hk : 0<k) (c : Fin k → ℝ) : (series c).natDegree<k := by
  have h : (series c).natDegree ≤ k-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_smul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
  omega

private theorem moment_sum {k : ℕ} (L : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) (c : Fin k → ℝ) :
    L (p*series c)=∑ i : Fin k, c i*L (p*X^(i:ℕ)) := by
  simp only [series,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]

private def system (k : ℕ) (L : ℝ[X] →ₗ[ℝ] ℝ) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun c i := L (X^(i:ℕ)*series c)
  map_add' c d := by
    funext i; simp [moment_sum,add_mul,Finset.sum_add_distrib]
  map_smul' t c := by
    funext i; simp [moment_sum,mul_assoc,Finset.mul_sum]

/-- The positive Gram matrix is nonsingular, so there is a monic polynomial
orthogonal to every polynomial of strictly smaller degree. -/
theorem exists_monic (L : ℝ[X] →ₗ[ℝ] ℝ) (pos : Positive L) (k : ℕ) (hk : 0<k) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree=k ∧ ∀ q : ℝ[X], q.natDegree<k → L (p*q)=0 := by
  have injective : Function.Injective (system k L) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    have sq : L (series c*series c)=0 := by
      rw [moment_sum]
      apply Finset.sum_eq_zero
      intro i _
      have e : L (X^(i:ℕ)*series c)=0 := congrFun hc i
      rw [mul_comm (series c),e,mul_zero]
    have eq : series c=0 := by
      by_contra ne
      have gt := pos _ (mul_ne_zero ne ne) (fun x _ => by rw [eval_mul]; exact mul_self_nonneg _)
      linarith only [sq,gt]
    funext i
    have h := congrArg (fun p : ℝ[X] => p.coeff (i:ℕ)) eq
    simpa [coeff_series] using h
  obtain ⟨c,hc⟩ := (system k L).surjective_of_injective injective (fun i : Fin k => L (X^(i:ℕ)*X^k))
  let p : ℝ[X] := X^k-series c
  have sz := series_deg hk c
  have small : (series c).degree < (k:WithBot ℕ) :=
    (degree_le_natDegree).trans_lt (by exact_mod_cast sz)
  have basis (i : Fin k) : L (p*X^(i:ℕ))=0 := by
    have e : L (X^(i:ℕ)*series c)=L (X^(i:ℕ)*X^k) := congrFun hc i
    simp only [p,sub_mul,map_sub,sub_eq_zero]
    rw [mul_comm (X^k),mul_comm (series c),e]
  refine ⟨p,monic_X_pow_sub small,?_,?_⟩
  · change (X^k-series c).natDegree=k
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using sz),natDegree_X_pow]
  · intro q hq
    have eq : q=series (fun i : Fin k => q.coeff i) := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow' hq]
      simp only [series,smul_eq_C_mul]
      exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => C (q.coeff i)*X^i) k).symm
    rw [eq,moment_sum]
    simp [basis]

private theorem splits_real (p : ℝ[X]) (real : ∀ z : ℂ, aeval z p=0 → z.im=0) : p.Splits := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases zero : n=0
    · rw [eq_C_of_natDegree_eq_zero (hn.trans zero)]; exact Splits.C _
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
      (show p.degree≠0 by intro h; exact zero (hn.symm.trans (natDegree_eq_of_degree_eq_some (n:=0) h)))
    have ze : (z.re:ℂ)=z := Complex.ext (by simp) (by simp [real z hz])
    have root : p.eval z.re=0 := by
      rw [←ze] at hz
      exact Complex.ofReal_eq_zero.mp ((aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) z.re p).symm.trans hz)
    obtain ⟨q,eq⟩ := (dvd_iff_isRoot.mpr root : X-C z.re ∣ p)
    have nz : q≠0 := by intro e; simp [eq,e] at hn; omega
    have deg : 1+q.natDegree=n := by simpa only [eq,natDegree_mul (X_sub_C_ne_zero _) nz,natDegree_X_sub_C] using hn
    have sq := ih q.natDegree (by omega) q (fun w hw => real w (by rw [eq,map_mul,hw,mul_zero])) rfl
    rw [eq]
    exact (Splits.X_sub_C _).mul sq

private theorem no_factor {L : ℝ[X] →ₗ[ℝ] ℝ} (pos : Positive L) {p : ℝ[X]} (nz : p≠0)
    (orth : ∀ q : ℝ[X], q.natDegree<p.natDegree → L (p*q)=0)
    (g : ℝ[X]) (deg : 0<g.natDegree) (good : ∀ x∈Icc (0:ℝ) 1, 0≤g.eval x) : ¬g∣p := by
  rintro ⟨q,eq⟩
  have gn : g≠0 := by intro h; simp [h] at deg
  have qn : q≠0 := by intro h; exact nz (by simp [eq,h])
  have h := orth q (by rw [eq,natDegree_mul gn qn]; omega)
  have positive := pos (p*q) (mul_ne_zero nz qn) (fun x hx => by
    rw [eq,eval_mul,eval_mul,mul_assoc]; exact mul_nonneg (good x hx) (mul_self_nonneg _))
  linarith only [h,positive]

/-- Every orthogonal polynomial has exactly its degree many distinct roots,
all in the open interval. Non-real, repeated, and exterior roots would give
a lower-degree test polynomial with a strictly positive moment. -/
theorem roots {L : ℝ[X] →ₗ[ℝ] ℝ} (pos : Positive L) {p : ℝ[X]} (nz : p≠0)
    (orth : ∀ q : ℝ[X], q.natDegree<p.natDegree → L (p*q)=0) :
    p.Splits ∧ p.roots.Nodup ∧ ∀ x∈p.roots, x∈Ioo (0:ℝ) 1 := by
  classical
  have exclude := no_factor pos nz orth
  refine ⟨splits_real p ?_,?_,?_⟩
  · intro z hz
    by_contra im
    let g : ℝ[X] := X^2-C (2*z.re)*X+C (‖z‖^2)
    have square : g=(X-C z.re)^2+C (z.im^2) := by
      simp only [g,Complex.sq_norm,Complex.normSq_apply,map_add,map_mul,map_pow,map_ofNat]; ring
    apply exclude g _ _ (p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz im)
    · rw [square,natDegree_add_eq_left_of_degree_lt]
      · simp
      · exact degree_C_le.trans_lt (by simp [degree_pow,degree_X_sub_C])
    · intro x _; rw [square]; simp only [eval_add,eval_pow,eval_sub,eval_X,eval_C]; positivity
  · apply Multiset.nodup_iff_count_le_one.mpr
    intro x
    by_contra! gt
    rw [count_roots] at gt
    have two : 2≤p.rootMultiplicity x := by omega
    apply exclude ((X-C x)^2) (by simp) (fun t _ => by simp; positivity)
    exact (pow_dvd_pow (X-C x) two).trans (p.pow_rootMultiplicity_dvd x)
  · intro x hx
    have div : X-C x∣p := dvd_iff_isRoot.mpr ((mem_roots nz).mp hx)
    constructor
    · by_contra! out
      apply exclude (X-C x) (by simp) _ div
      intro t ht; simp; linarith only [ht.1,out]
    · by_contra! out
      apply exclude (-(X-C x)) (by rw [natDegree_neg,natDegree_X_sub_C]; decide) _ (neg_dvd.mpr div)
      intro t ht; simp; linarith only [ht.2,out]

end
end MO136061.OrthogonalPolynomial

end

section

/-! Positive Gauss and right Gauss–Radau rules with their sharp exactness degrees. -/

open Polynomial Set Finset MO136061.OrthogonalPolynomial

namespace MO136061.GaussianQuadrature
noncomputable section

private theorem rule (L : ℝ[X] →ₗ[ℝ] ℝ) (pos : Positive L) (s : Finset ℝ) (sn : s.Nonempty)
    (p : ℝ[X]) (monic : p.Monic) (size : p.natDegree=s.card) (roots : ∀ x∈s, p.eval x=0)
    (k : ℕ) (hk : 0<k) (orth : ∀ q : ℝ[X], q.natDegree<k → L (p*q)=0)
    (enough : 2*(s.card-1)<s.card+k) :
    ∃ weights : ℝ → ℝ, (∀ x∈s, 0<weights x) ∧ ∀ q : ℝ[X], q.natDegree<s.card+k →
      L q=∑ x ∈ s, weights x*q.eval x := by
  classical
  let basis := Lagrange.basis s id
  let weights := fun x => L (basis x)
  have inj : InjOn (id : ℝ → ℝ) (s:Set ℝ) := Function.injective_id.injOn
  have po : p ≠ 1 := by
    intro h
    rw [h,natDegree_one] at size
    exact (Finset.card_pos.mpr sn).ne' size.symm
  have formula (q : ℝ[X]) (hq : q.natDegree<s.card+k) : L q=∑ x ∈ s, weights x*q.eval x := by
    let r := q %ₘ p
    have qd : (q /ₘ p).natDegree<k := by rw [natDegree_divByMonic _ monic,size]; omega
    have eq := modByMonic_add_div q p
    change r+p*(q /ₘ p)=q at eq
    have lr : L r=L q := by rw [←eq,map_add,orth _ qd,add_zero]
    have rd : r.degree < (s.card:WithBot ℕ) := by
      apply degree_le_natDegree.trans_lt
      rw [←size]
      exact_mod_cast natDegree_modByMonic_lt q monic po
    have vals (x : ℝ) (hx : x∈s) : r.eval x=q.eval x := by
      conv_rhs => rw [←eq,eval_add,eval_mul,roots x hx,zero_mul,add_zero]
    have repr := Lagrange.eq_interpolate_of_eval_eq (fun x => q.eval x) inj rd vals
    rw [←lr,repr,Lagrange.interpolate_apply,map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [←smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
  refine ⟨weights,?_,formula⟩
  intro x hx
  have ne : basis x ≠ 0 := Lagrange.basis_ne_zero inj hx
  have lpos := pos ((basis x)^2) (pow_ne_zero _ ne) (fun y _ => by rw [eval_pow]; positivity)
  have pd : ((basis x)^2).natDegree<s.card+k := by
    simp only [basis,natDegree_pow,Lagrange.natDegree_basis inj hx]; exact enough
  rw [formula _ pd,Finset.sum_eq_single_of_mem x hx] at lpos
  · have ex : (basis x).eval x=1 := Lagrange.eval_basis_self inj hx
    simpa only [eval_pow,ex,one_pow,mul_one] using lpos
  · intro y hy hne
    have ey : (basis x).eval y=0 := Lagrange.eval_basis_of_ne (v:=id) hne.symm hy
    simp [eval_pow,ey]

/-- k strictly interior nodes with positive weights integrate every
polynomial of degree at most 2k−1 exactly. -/
theorem gauss (L : ℝ[X] →ₗ[ℝ] ℝ) (pos : Positive L) (k : ℕ) (hk : 0<k) :
    ∃ (s : Finset ℝ) (weights : ℝ → ℝ), s.card=k ∧ (∀ x∈s, x∈Ioo (0:ℝ) 1) ∧
      (∀ x∈s, 0<weights x) ∧ ∀ q : ℝ[X], q.natDegree<2*k → L q=∑ x ∈ s, weights x*q.eval x := by
  classical
  obtain ⟨p,mono,sz,orth⟩ := exists_monic L pos k hk
  obtain ⟨split,nodup,inside⟩ := roots pos mono.ne_zero (fun q hq => orth q (sz ▸ hq))
  let s := p.roots.toFinset
  have card : s.card=k := by
    rw [show s=p.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup nodup,
      ←split.natDegree_eq_card_roots,sz]
  have atnode (x : ℝ) (hx : x∈s) : p.eval x=0 := (mem_roots mono.ne_zero).mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨w,wp,exactness⟩ := rule L pos s (Finset.card_pos.mp (card ▸ hk)) p mono
    (sz.trans card.symm) atnode k hk orth (by omega)
  exact ⟨s,w,card,fun x hx => inside x (Multiset.mem_toFinset.mp hx),wp,fun q hq => exactness q (by omega)⟩

private def reweight (L : ℝ[X] →ₗ[ℝ] ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := L ((1-X)*p)
  map_add' p q := by rw [mul_add,map_add]
  map_smul' c p := by rw [mul_smul_comm,map_smul]; rfl

/-- The right Gauss–Radau rule has k strictly interior nodes and node 1.
Its positive weights integrate polynomials of degree at most 2k exactly. -/
theorem radau (L : ℝ[X] →ₗ[ℝ] ℝ) (pos : Positive L) (k : ℕ) (hk : 0<k) :
    ∃ (s : Finset ℝ) (weights : ℝ → ℝ), s.card=k ∧ (∀ x∈s, x∈Ioo (0:ℝ) 1) ∧
      (∀ x∈insert 1 s, 0<weights x) ∧ ∀ q : ℝ[X], q.natDegree≤2*k →
        L q=∑ x ∈ insert 1 s, weights x*q.eval x := by
  classical
  have positive : Positive (reweight L) := by
    intro p pn pp
    have ne : (1:ℝ[X])-X ≠ 0 := by
      intro e; apply X_sub_C_ne_zero (1:ℝ); rw [map_one,sub_eq_zero]; exact (sub_eq_zero.mp e).symm
    apply pos _ (mul_ne_zero ne pn)
    intro x hx
    rw [eval_mul,eval_sub,eval_one,eval_X]
    exact mul_nonneg (sub_nonneg.mpr hx.2) (pp x hx)
  obtain ⟨p,mono,sz,orth⟩ := exists_monic (reweight L) positive k hk
  obtain ⟨split,nodup,inside⟩ := roots positive mono.ne_zero (fun q hq => orth q (sz ▸ hq))
  let s := p.roots.toFinset
  have card : s.card=k := by
    rw [show s=p.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup nodup,
      ←split.natDegree_eq_card_roots,sz]
  have interior (x : ℝ) (hx : x∈s) := inside x (Multiset.mem_toFinset.mp hx)
  have out : 1∉s := fun h => (lt_irrefl 1) (interior 1 h).2
  let t := insert 1 s
  have tc : t.card=k+1 := by simp [t,out,card]
  let r : ℝ[X] := (X-C 1)*p
  have monic : r.Monic := (monic_X_sub_C _).mul mono
  have degree : r.natDegree=t.card := by
    change ((X-C (1:ℝ))*p).natDegree=_
    rw [natDegree_mul (X_sub_C_ne_zero _) mono.ne_zero,natDegree_X_sub_C,sz,tc,Nat.add_comm]
  have vanish (x : ℝ) (hx : x∈t) : r.eval x=0 := by
    rcases Finset.mem_insert.mp hx with eq|mem
    · simp [r,eq]
    · have e := (mem_roots mono.ne_zero).mp (Multiset.mem_toFinset.mp mem)
      simp [r,IsRoot.def.mp e]
  have orth' (q : ℝ[X]) (hq : q.natDegree<k) : L (r*q)=0 := by
    have e := orth q hq
    change L ((1-X)*(p*q))=0 at e
    rw [show r*q= -((1-X)*(p*q)) by dsimp [r]; simp only [map_one]; ring,map_neg,e,neg_zero]
  obtain ⟨w,wp,E⟩ := rule L pos t (Finset.insert_nonempty _ _) r monic degree vanish k hk orth' (by omega)
  exact ⟨s,w,card,interior,wp,fun q hq => E q (by omega)⟩

end
end MO136061.GaussianQuadrature

end

section

/-! The three-node interpolation and exact quotient in the global contact estimate. -/

open Polynomial Complex Finset
open scoped ComplexConjugate

namespace MO136061.ContactFactor
noncomputable section

def modulus : ℂ[X] := X^3-1

private theorem monic_mod : modulus.Monic := by
  simpa [modulus] using monic_X_pow_sub_C (1:ℂ) (n:=3) (by decide)
private theorem degree_mod : modulus.natDegree=3 := by
  simpa [modulus] using (natDegree_X_pow_sub_C (r:=(1:ℂ)) (n:=3))
private theorem not_one : modulus ≠ 1 := by
  intro e; have h := degree_mod; rw [e,natDegree_one] at h; contradiction

/-- Interpolate on the three cube roots by taking a polynomial remainder.
The quotient retains the precise bandwidth after the three forced zeros. -/
theorem divide {m : ℕ} (F P : ℂ[X]) (hf : F.natDegree≤m) (hp : P.natDegree≤3*m+2)
    (one : F.eval 1=1) :
    ∃ L B : ℂ[X], L.natDegree≤2 ∧ B.natDegree≤3*m-1 ∧
      P = F.comp (X^3)*L+modulus*B ∧
      ∀ z : ℂ, z^3=1 → P.eval z=L.eval z := by
  let L := P %ₘ modulus
  have small : L.natDegree ≤ 2 := by
    have le := natDegree_modByMonic_lt P monic_mod not_one
    rw [degree_mod] at le
    exact Nat.le_of_lt_succ le
  have fd : X-C (1:ℂ) ∣ F-1 := dvd_iff_isRoot.mpr (by simpa using sub_eq_zero.mpr one)
  obtain ⟨G,hg⟩ := fd
  have fdiv := congrArg (fun f : ℂ[X] => f.comp (X^3)) hg
  change (F-1).comp (X^3) = ((X-C 1)*G).comp (X^3) at fdiv
  simp only [sub_comp,mul_comp,one_comp,X_comp,C_comp,map_one] at fdiv
  let B := P /ₘ modulus-G.comp (X^3)*L
  have identity : P=F.comp (X^3)*L+modulus*B := by
    have e := modByMonic_add_div P modulus
    change L+modulus*(P /ₘ modulus)=P at e
    change F.comp (X^3)-1=modulus*G.comp (X^3) at fdiv
    dsimp only [B]
    linear_combination -e - L*fdiv
  have degree : B.natDegree ≤ 3*m-1 := by
    by_cases zero : B=0
    · simp [zero]
    have hmod : modulus ≠ 0 := monic_mod.ne_zero
    have eq : modulus*B=P-F.comp (X^3)*L := by rw [identity]; ring
    have Fdeg : (F.comp (X^3)).natDegree ≤ 3*m :=
      natDegree_comp_le.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 3 hf)
    have pdeg := (P.natDegree_sub_le (F.comp (X^3)*L)).trans
      (max_le hp (natDegree_mul_le_of_le Fdeg small))
    rw [←eq,natDegree_mul hmod zero,degree_mod] at pdeg
    omega
  refine ⟨L,B,small,degree,identity,?_⟩
  intro z hz
  rw [identity,eval_add,eval_mul,eval_mul,eval_comp,eval_pow,eval_X,hz,one]
  simp [modulus,hz]

private lemma form_of_degree_two (L : ℂ[X]) (h : L.natDegree ≤ 2) (z : ℂ) :
    L.eval z=L.coeff 0+L.coeff 1*z+L.coeff 2*z^2 := by
  conv_lhs => rw [L.as_sum_range' 3 (by omega)]
  simp [eval_finsetSum,Finset.sum_range_succ,eval_monomial]

private theorem unit_product {z : ℂ} (h : ‖z‖=1) : conj z*z=1 := by
  rw [mul_comm,Complex.mul_conj,←Complex.sq_norm,h]; norm_num

private theorem character3 {ζ : ℂ} (h : IsPrimitiveRoot ζ 3) (k : ℕ) :
    (∑ j ∈ range 3, (ζ^j)^k) = if 3 ∣ k then (3:ℂ) else 0 := by
  simp only [pow_right_comm ζ _ k]
  by_cases dvd : 3 ∣ k
  · rw [(h.pow_eq_one_iff_dvd _).mpr dvd]; simp [dvd]
  · have nz := mt (h.pow_eq_one_iff_dvd k).mp dvd
    have u : (ζ^k)^3=1 := by rw [pow_right_comm,h.pow_eq_one,one_pow]
    have gs := geom_sum_mul (ζ^k) 3
    rw [u,sub_self] at gs
    simpa [dvd] using (mul_eq_zero.mp gs).resolve_right (sub_ne_zero.mpr nz)

private theorem at_cubes (p q r w : ℂ) (hw : w^3=1) :
    (‖p+q*w+r*w^2‖^2:ℂ) =
      (‖p‖^2:ℂ)+(‖q‖^2:ℂ)+(‖r‖^2:ℂ) +
      (q*conj p+r*conj q+p*conj r)*w+
      (p*conj q+q*conj r+r*conj p)*w^2 := by
  have un := Complex.norm_eq_one_of_pow_eq_one hw (by decide)
  have cw : conj w=w^2 := by
    apply mul_right_cancel₀ (show w≠0 by intro e; simp [e] at hw)
    rw [unit_product un,←pow_succ,hw]
  have norms (v : ℂ) : (‖v‖^2:ℂ)=v*conj v := by rw [Complex.mul_conj,←Complex.sq_norm,Complex.ofReal_pow]
  simp only [norms,map_add,map_mul,map_pow,cw]
  linear_combination (p*conj r*w+q*conj q+q*conj r*w^2+r*conj q*w+
    r*conj r*w^3+r*conj r)*hw

/-- Discrete Parseval and the off-diagonal correlation at the three nodes. -/
theorem node_coefficients (L : ℂ[X]) (deg : L.natDegree≤2) (M : ℝ)
    (values : ∀ z : ℂ, z^3=1 → ‖L.eval z‖^2=M) :
    ‖L.coeff 0‖^2+‖L.coeff 1‖^2+‖L.coeff 2‖^2=M ∧
    L.coeff 1*conj (L.coeff 0)+L.coeff 2*conj (L.coeff 1)+L.coeff 0*conj (L.coeff 2)=0 := by
  let ζ := Complex.exp (2*Real.pi*I/3)
  have root : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let p := L.coeff 0
  let q := L.coeff 1
  let r := L.coeff 2
  let A : ℂ := (‖p‖^2:ℂ)+(‖q‖^2:ℂ)+(‖r‖^2:ℂ)-(M:ℂ)
  let B := q*conj p+r*conj q+p*conj r
  let C := p*conj q+q*conj r+r*conj p
  have row (k : ℕ) : A+B*ζ^k+C*(ζ^k)^2=0 := by
    have u : (ζ^k)^3=1 := by rw [pow_right_comm,root.pow_eq_one,one_pow]
    have e := values _ u
    rw [form_of_degree_two L deg] at e
    have f := at_cubes p q r (ζ^k) u
    dsimp only [A,B,C]
    change ‖p+q*ζ^k+r*(ζ^k)^2‖^2=M at e
    have he : (‖p+q*ζ^k+r*(ζ^k)^2‖:ℂ)^2=(M:ℂ) := by exact_mod_cast e
    linear_combination he - f
  have sum1 : ∑ j ∈ range 3, ζ^j=0 := by simpa using character3 root 1
  have sum2 : ∑ j ∈ range 3, (ζ^j)^2=0 := by simpa using character3 root 2
  have az : A=0 := by
    have e := Finset.sum_congr (s₁:=range 3) rfl (fun k _ => row k)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,sum1,sum2] at e
    simpa [three_nsmul] using e
  have bz : B=0 := by
    have rows (k : ℕ) : A*(ζ^k)^2+B+C*ζ^k=0 := by
      have u : (ζ^k)^3=1 := by rw [pow_right_comm,root.pow_eq_one,one_pow]
      linear_combination (ζ^k)^2*row k - (B+C*ζ^k)*u
    have e := Finset.sum_congr (s₁:=range 3) rfl (fun k _ => rows k)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,sum1,sum2] at e
    simpa [three_nsmul] using e
  refine ⟨?_,bz⟩
  apply Complex.ofReal_injective
  push_cast
  exact sub_eq_zero.mp az

/-- The squared modulus of the quadratic interpolant differs from its
common nodal value by sin(3t) times a first harmonic. -/
theorem first_harmonic (L : ℂ[X]) (deg : L.natDegree≤2) (M : ℝ)
    (values : ∀ z : ℂ, z^3=1 → ‖L.eval z‖^2=M) :
    ∃ a b : ℝ, ∀ t : ℝ, ‖L.eval ((Complex.exp ((t:ℂ)*I))^2)‖^2-M =
      Real.sin (3*t)*(a*Real.cos t+b*Real.sin t) := by
  obtain ⟨norms,cor⟩ := node_coefficients L deg M values
  let p := L.coeff 0
  let q := L.coeff 1
  let r := L.coeff 2
  let c := r*conj p
  change ‖p‖^2+‖q‖^2+‖r‖^2=M at norms
  change q*conj p+r*conj q+p*conj r=0 at cor
  have cc := congrArg conj cor
  simp only [map_add,map_mul,Complex.conj_conj,map_zero] at cc
  refine ⟨-4*c.im,-4*c.re,fun t => ?_⟩
  let w := Complex.exp ((t:ℂ)*I)
  have un : ‖w‖=1 := Complex.norm_exp_ofReal_mul_I _
  have nz : w≠0 := Complex.exp_ne_zero _
  have inv : conj w = w⁻¹ := by rw [Complex.inv_def,←Complex.sq_norm,un]; norm_num
  have reduced :
      (p+q*w^2+r*w^4)*(conj p+conj q*(conj w)^2+conj r*(conj w)^4)-
        (p*conj p+q*conj q+r*conj r) -
        (w^3-(conj w)^3)*(c*w-conj c*conj w) =
      w^2*(q*conj p+r*conj q+p*conj r)+(conj w)^2*(conj q*p+conj r*q+conj p*r) := by
    rw [inv]; simp only [c,map_mul,Complex.conj_conj,inv_pow]
    field_simp
    <;> ring
  rw [cor,cc] at reduced
  simp only [mul_zero,add_zero,sub_eq_zero] at reduced
  have normC (v : ℂ) : ((‖v‖^2:ℝ):ℂ)=v*conj v := by rw [Complex.mul_conj,←Complex.sq_norm]
  have imag (v : ℂ) : v-conj v=2*(v.im:ℂ)*I := by
    apply Complex.ext <;> simp [Complex.mul_im,Complex.mul_re] <;> ring
  have cub : w^3=Complex.exp (((3*t:ℝ):ℂ)*I) := by
    dsimp only [w]; rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring
  have angle : (w^3).im=Real.sin (3*t) := by
    rw [cub,FejerRiesz.circle_value]; simp only [Complex.add_im,Complex.mul_im,
      Complex.I_im,Complex.I_re,Complex.ofReal_re,Complex.ofReal_im,mul_one,mul_zero,zero_add,add_zero]
  have ci : (c*w).im = c.re*Real.sin t+c.im*Real.cos t := by
    dsimp only [w]; rw [FejerRiesz.circle_value]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,zero_add,add_zero]
  apply Complex.ofReal_injective
  change (((‖L.eval (w^2)‖^2-M:ℝ):ℂ))=_
  rw [form_of_degree_two L deg,←norms,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_add,
    normC,normC,normC,normC]
  change (p+q*w^2+r*(w^2)^2)*conj (p+q*w^2+r*(w^2)^2)-(p*conj p+q*conj q+r*conj r)=_
  rw [←pow_mul]
  norm_num only [Nat.reduceMul]
  simp only [map_add,map_mul,map_pow]
  rw [reduced,←map_pow,imag,←map_mul,imag,angle,ci]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
  linear_combination (4*(Real.sin (3*t):ℂ)*(c.re*Real.sin t+c.im*Real.cos t))*Complex.I_sq

end
end MO136061.ContactFactor

end

section

/-! Fejér–Riesz decomposition of the comparison error at arbitrary cutoff. -/

open Polynomial Complex Set MO136061.Geometry MO136061.ContactFactor
open scoped ComplexConjugate

namespace MO136061.GlobalFactor
noncomputable section

def phase (t : ℝ) := Complex.exp ((t:ℂ)*I)
def band (d : ℕ) (P : ℂ[X]) (t : ℝ) := P.eval ((phase t)^2)/(phase t)^d

private theorem phase_norm (t : ℝ) : ‖phase t‖=1 := Complex.norm_exp_ofReal_mul_I _
private theorem phase_ne (t : ℝ) : phase t≠0 := Complex.exp_ne_zero _
private theorem phase_pow (t : ℝ) (n : ℕ) : phase t ^ n=phase (n*t) := by
  unfold phase
  rw [←Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem phase_sine (t : ℝ) :
    (phase t)^6-1=2*I*(Real.sin (3*t):ℂ)*(phase t)^3 := by
  let w := phase t
  have u : conj (w^3)*w^3=1 := by
    rw [mul_comm,Complex.mul_conj,←Complex.sq_norm,norm_pow,phase_norm]; norm_num
  have im : w^3-conj (w^3)=2*I*(Real.sin (3*t):ℂ) := by
    dsimp only [w]
    rw [phase_pow]
    norm_num only [Nat.cast_ofNat]
    rw [phase,FejerRiesz.circle_value]
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  change w^6-1=2*I*(Real.sin (3*t):ℂ)*w^3
  rw [←im,sub_mul,u]; ring

private theorem norm_band (d : ℕ) (P : ℂ[X]) (t : ℝ) :
    ‖band d P t‖=‖P.eval (phase t^2)‖ := by simp [band,norm_div,norm_pow,phase_norm]

private theorem band_cont (d : ℕ) (P : ℂ[X]) : Continuous (band d P) := by
  have hc : Continuous phase := by unfold phase; fun_prop
  exact (P.continuous.comp (hc.pow 2)).div (hc.pow d) (fun t => pow_ne_zero _ (phase_ne t))

theorem cancel_sine {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (eq : ∀ t, Real.sin (3*t)*f t=Real.sin (3*t)*g t) : ∀ t, f t=g t := by
  intro t
  by_cases z : Real.sin (3*t)=0
  · have c : Real.cos (3*t)≠0 := by
      intro e; have q := Real.sin_sq_add_cos_sq (3*t); rw [z,e] at q; norm_num at q
    have same : EqOn f g (Ioo t (t+Real.pi/3)) := by
      intro y hy
      apply mul_left_cancel₀ _ (eq y)
      rw [show 3*y=3*t+3*(y-t) by ring,Real.sin_add,z,zero_mul,zero_add]
      exact mul_ne_zero c (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hy.1])
        (by linarith only [hy.2])).ne'
    apply same.closure cf cg
    rw [closure_Ioo (by linarith [Real.pi_pos] : t≠t+Real.pi/3)]
    exact ⟨le_rfl,by linarith [Real.pi_pos]⟩
  · exact mul_left_cancel₀ z (eq t)

/-- If a nonnegative error polynomial is written in the doubled angle,
its difference v has the exact contact decomposition with a quadratic L,
a degree-at-most 3m−1 quotient B, and a real first harmonic. -/
theorem decompose {m : ℕ} (hm : 1≤m) (F : ℂ[X]) (hf : F.natDegree≤m) (one : F.eval 1=1)
    (f v : ℝ → ℝ) (cf : Continuous f) (cv : Continuous v) (M : ℝ) (a b : ℕ → ℝ)
    (frame : ∀ t, (f t:ℂ)=F.eval (phase t^6)/(phase t)^(3*m))
    (fourier : ∀ t, wave (3*m+2) a b (2*t)=Real.sin (3*t)*v t+M*(f t)^2)
    (pos : ∀ t, 0≤Real.sin (3*t)*v t+M*(f t)^2) :
    ∃ (L B : ℂ[X]) (a₁ b₁ : ℝ), L.natDegree≤2 ∧ B.natDegree≤3*m-1 ∧
      ‖L.coeff 0‖^2+‖L.coeff 1‖^2+‖L.coeff 2‖^2=M ∧
      ∀ t : ℝ, v t=Real.sin (3*t)*‖band (3*m-1) B t‖^2+
        2*f t*(conj (band 2 L t)*band (3*m-1) B t).re+
        f t^2*(a₁*Real.cos t+b₁*Real.sin t) := by
  have nonneg (t : ℝ) : 0≤wave (3*m+2) a b t := by
    have h := fourier (t/2); rw [show 2*(t/2)=t by ring] at h
    rw [h]; exact pos _
  obtain ⟨P,hp,pr⟩ := FejerRiesz.trigonometric_factor _ a b nonneg
  have intensity (t : ℝ) : Real.sin (3*t)*v t+M*f t^2=‖band (3*m+2) P t‖^2 := by
    rw [←fourier,pr,norm_band,phase_pow]; rfl
  obtain ⟨L,Q,ld,qd,fac,inter⟩ := divide F P hf hp one
  have nodes (z : ℂ) (hz : z^3=1) : ‖L.eval z‖^2=M := by
    obtain ⟨t,ht⟩ := (Complex.norm_eq_one_iff z).mp (Complex.norm_eq_one_of_pow_eq_one hz (by decide))
    let s := t/2
    have grid : phase s ^ 2=z := by rw [phase_pow,show ((2:ℕ):ℝ)*s=t by dsimp [s]; ring]; exact ht
    have vanish : phase s ^ 6=1 := by rw [show (6:ℕ)=2*3 by decide,pow_mul,grid,hz]
    have trig := phase_sine s
    rw [vanish,sub_self] at trig
    have sz : Real.sin (3*s)=0 := by
      have zc := (mul_eq_zero.mp trig.symm).resolve_right (pow_ne_zero _ (phase_ne s))
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp zc).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero))
    have fe := congrArg norm (frame s)
    simp only [vanish,one,norm_div,norm_one,norm_pow,phase_norm,one_pow,div_one,Complex.norm_real,
      Real.norm_eq_abs] at fe
    have fs : f s^2=1 := by rw [←sq_abs,fe]; norm_num
    have val := intensity s
    rw [sz,zero_mul,zero_add,fs,mul_one,norm_band,grid,inter z hz] at val
    exact val.symm
  let B := C (2*I)*Q
  have bd : B.natDegree≤3*m-1 := (natDegree_C_mul_le _ _).trans qd
  obtain ⟨a₁,b₁,harm⟩ := first_harmonic L ld M nodes
  have decomposition (t : ℝ) : band (3*m+2) P t=(f t:ℂ)*band 2 L t+
      (Real.sin (3*t):ℂ)*band (3*m-1) B t := by
    let w := phase t
    let d := 3*m-1
    have d3 : 3*m+2=d+3 := by dsimp only [d]; omega
    have d1 : 3*m=d+1 := by dsimp only [d]; omega
    have id := congrArg (Polynomial.eval (w^2)) fac
    simp only [eval_add,eval_mul,eval_comp,eval_pow,eval_X,modulus,eval_sub,eval_one,←pow_mul,
      Nat.reduceMul] at id
    dsimp only [band,B]
    rw [frame,d3,d1,pow_add,pow_add,pow_one]
    change P.eval (w^2)/(w^d*w^3)= F.eval (w^6)/(w^d*w)*(L.eval (w^2)/w^2)+
      (Real.sin (3*t):ℂ)*((C (2*I)*Q).eval (w^2)/w^d)
    rw [id,eval_mul,eval_C,show w^6-1=2*I*(Real.sin (3*t):ℂ)*w^3 from phase_sine t]
    field_simp [show w≠0 from phase_ne t]
    <;> ring
  refine ⟨L,B,a₁,b₁,ld,bd,(node_coefficients L ld M nodes).1,?_⟩
  apply cancel_sine cv
  · have hcL := band_cont 2 L
    have hcB := band_cont (3*m-1) B
    fun_prop
  · intro t
    let X := Real.sin (3*t)
    let l := band 2 L t
    let u := band (3*m-1) B t
    have expansion : ‖(f t:ℂ)*l+(X:ℂ)*u‖^2=(f t)^2*‖l‖^2+
        2*f t*X*(conj l*u).re+X^2*‖u‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
        Complex.ofReal_re,Complex.ofReal_im]
      ring
    have e := intensity t
    rw [decomposition,expansion] at e
    have rem : ‖l‖^2-M = X*(a₁*Real.cos t+b₁*Real.sin t) := by
      dsimp only [l,X]; rw [norm_band]; exact harm t
    change X*v t=X*(X*‖u‖^2+2*f t*(conj l*u).re+f t^2*(a₁*Real.cos t+b₁*Real.sin t))
    change X*v t+M*f t^2=_ at e
    linear_combination e + (f t)^2*rem

end
end MO136061.GlobalFactor

end

section

/-! The orbit-averaged contact norm is a low-degree polynomial in sin²(3t). -/

open Polynomial Complex Finset Set MO136061.GlobalFactor MO136061.Quadrature
open scoped ComplexConjugate

namespace MO136061.OrbitNorm
noncomputable section

private def filterPoly (k : ℤ) : ℝ[X] :=
  if 3∣k then (Chebyshev.T ℝ (k/3)).comp (1-C 2*X) else 0

private theorem filter_eval (t : ℝ) (k : ℤ) :
    (filterPoly k).eval (Real.sin (3*t)^2) = moment t (2*k) := by
  by_cases dvd : 3∣k
  · obtain ⟨r,hr⟩ := dvd
    have d1 : (3:ℤ)∣k := ⟨r,hr⟩
    have d2 : (6:ℤ)∣2*k := ⟨r,by omega⟩
    have angle : 1-2*(Real.sin (3*t))^2=Real.cos (6*t) := by
      rw [show 6*t=2*(3*t) by ring,Real.cos_two_mul]; linarith only [Real.sin_sq_add_cos_sq (3*t)]
    simp only [filterPoly,if_pos d1,moment,if_pos d2,eval_comp,eval_sub,eval_one,eval_mul,eval_C,
      eval_X,angle,Chebyshev.T_real_cos]
    congr 1
    rw [hr]; simp; ring
  · have no : ¬(6:ℤ)∣2*k := by omega
    simp [filterPoly,moment,dvd,no]

private theorem filter_degree (d i j : ℕ) (hi : i≤d) (hj : j≤d) :
    (filterPoly ((i:ℤ)-j)).natDegree ≤ d/3 := by
  unfold filterPoly
  split_ifs with dvd
  · have h : (1-C (2:ℝ)*X).natDegree≤1 := natDegree_sub_le_of_le (m:=1) (n:=1)
      (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
    have le := natDegree_comp_le (p:=Chebyshev.T ℝ (((i:ℤ)-j)/3)) (q:=1-C 2*X)
    apply le.trans
    rw [Chebyshev.natDegree_T]
    refine (Nat.mul_le_mul_left _ h).trans ?_
    rw [Nat.mul_one]
    obtain ⟨r,hr⟩ := dvd
    have dd : ((i:ℤ)-j)/3=r := by omega
    rw [dd]
    cases r with
    | ofNat l =>
      change l≤d/3
      change (i:ℤ)-j=3*(l:ℤ) at hr
      omega
    | negSucc l =>
      change l+1≤d/3
      rw [Int.negSucc_eq] at hr
      push_cast at hr
      omega
  · simp

private theorem orbit (s : ℝ) (k : ℤ) (c : ℂ) :
    average s (fun t => (c*Complex.exp ((((2*k:ℤ):ℝ)*t:ℝ)*I)).re)=
      c.re*moment s (2*k) := by
  have e : (fun t : ℝ => (c*Complex.exp ((((2*k:ℤ):ℝ)*t:ℝ)*I)).re) =
      c.re • cs (2*k) - c.im • sn (2*k) := by
    funext t
    rw [FejerRiesz.circle_value]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,
      sub_zero,zero_add,add_zero,cs,sn]
  rw [e,map_sub,map_smul,map_smul,average_cos,average_sin]; simp

theorem cross (t : ℝ) (i j : ℕ) (a b : ℂ) :
    (a*(phase t ^ 2)^i)*conj (b*(phase t ^ 2)^j) =
    (a*conj b)*Complex.exp ((((2*((i:ℤ)-j):ℤ):ℝ)*t:ℝ)*I) := by
  simp only [phase,map_mul,map_pow,←Complex.exp_conj]
  rw [←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_nat_mul]
  rw [mul_mul_mul_comm,←Complex.exp_add]
  congr 2
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast; ring

/-- In particular d = 3m−1 gives degree ≤ m−1, exactly the degree of
algebraic quadrature needed to integrate the squared contact quotient. -/
theorem polynomial (d : ℕ) (P : ℂ[X]) (hp : P.natDegree≤d) :
    ∃ R : ℝ[X], R.natDegree ≤ d/3 ∧
      ∀ s : ℝ, average s (fun t => ‖band d P t‖^2) = R.eval (Real.sin (3*s)^2) := by
  let a := P.coeff
  let S := range (d+1)
  let R : ℝ[X] := ∑ i ∈ S, ∑ j ∈ S, C (a i*conj (a j)).re * filterPoly ((i:ℤ)-j)
  have deg : R.natDegree≤d/3 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (filter_degree d i j (by simpa [S] using hi) (by simpa [S] using hj))
  have evalP (t : ℝ) : P.eval (phase t^2)=∑ i ∈ S, a i*(phase t^2)^i := by
    conv_lhs => rw [P.as_sum_range' (d+1) (by omega)]
    simp only [eval_finsetSum,eval_monomial,S,a]
  let term := fun (i j : ℕ) (t : ℝ) =>
    ((a i*conj (a j))*Complex.exp ((((2*((i:ℤ)-j):ℤ):ℝ)*t:ℝ)*I)).re
  have series : (fun t => ‖band d P t‖^2) = ∑ i ∈ S, ∑ j ∈ S, term i j := by
    funext t
    have h : ‖band d P t‖=‖P.eval (phase t^2)‖ := by
      simp [band,norm_div,norm_pow,phase,Complex.norm_exp_ofReal_mul_I]
    rw [h,Complex.sq_norm]
    have nrm (v : ℂ) : Complex.normSq v=(v*conj v).re := by rw [Complex.mul_conj,Complex.ofReal_re]
    rw [nrm,evalP,map_sum]
    simp only [Finset.sum_mul,Finset.mul_sum,Complex.re_sum,Finset.sum_apply,term]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [cross]
  refine ⟨R,deg,fun s => ?_⟩
  rw [series]
  simp only [map_sum,R,eval_finsetSum,eval_mul,eval_C,filter_eval,term,orbit]

end
end MO136061.OrbitNorm

end

section

/-! The exact positive quadrature of the contact-quotient norm. -/

open Set Finset Polynomial MeasureTheory MO136061.Quadrature MO136061.GlobalFactor

namespace MO136061.WeightedRule
noncomputable section

def y (t : ℝ) := Real.sin (3*t)^2
def density (τ : ℝ[X]) (t : ℝ) := y t*τ.eval (y t)

theorem cy : Continuous y := by unfold y; fun_prop
private theorem cd (τ : ℝ[X]) : Continuous (density τ) := cy.mul (τ.continuous.comp cy)
theorem yr (t : ℝ) : y t∈Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,by simpa [y] using sq_le_sq' (Real.neg_one_le_sin (3*t)) (Real.sin_le_one (3*t))⟩

def functional (τ : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := (∫ t in 0..2*Real.pi, density τ t*p.eval (y t))/Real.pi
  map_add' p q := by
    simp only [eval_add,mul_add]
    rw [intervalIntegral.integral_add (f:=fun t => density τ t*p.eval (y t))
      (g:=fun t => density τ t*q.eval (y t)) (((cd τ).mul (p.continuous.comp cy)).intervalIntegrable _ _)
      (((cd τ).mul (q.continuous.comp cy)).intervalIntegrable _ _),add_div]
  map_smul' c p := by
    simp only [eval_smul,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (density τ _) c]
    rw [intervalIntegral.integral_const_mul]; ring

def liftNode (x : ℝ) := Real.arcsin (Real.sqrt x)/3

theorem lift_eval {x : ℝ} (hx : x∈Icc (0:ℝ) 1) : y (liftNode x)=x := by
  rw [y,liftNode,show 3*(Real.arcsin (Real.sqrt x)/3)=Real.arcsin (Real.sqrt x) by ring,
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg x]) (by simpa using Real.sqrt_le_sqrt hx.2),
    Real.sq_sqrt hx.1]

theorem positive {τ : ℝ[X]} (ht : ∀ x∈Icc (0:ℝ) 1, 0<τ.eval x) :
    OrthogonalPolynomial.Positive (functional τ) := by
  intro p pn pp
  have exists_pos : ∃ x∈Ioo (0:ℝ) 1, 0<p.eval x := by
    by_contra! h
    apply pn
    apply p.eq_zero_of_infinite_isRoot
    apply (Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).mono
    intro x hx
    exact le_antisymm (h x hx) (pp x (Ioo_subset_Icc_self hx))
  obtain ⟨x,hx,px⟩ := exists_pos
  have fx : liftNode x∈Icc (0:ℝ) (2*Real.pi) := by
    unfold liftNode
    have pos := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hx.1)
    exact ⟨by linarith,by linarith [Real.arcsin_le_pi_div_two (Real.sqrt x),Real.pi_pos]⟩
  have lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun _ => (0:ℝ)) (g:=fun t => density τ t*p.eval (y t)) (by positivity : (0:ℝ)<2*Real.pi)
    continuous_const.continuousOn (((cd τ).mul (p.continuous.comp cy)).continuousOn)
    (fun t _ => mul_nonneg (mul_nonneg (yr t).1 (ht _ (yr t)).le) (pp _ (yr t)))
    ⟨liftNode x,fx,by
      dsimp only [density]
      rw [lift_eval (Ioo_subset_Icc_self hx)]
      exact mul_pos (mul_pos hx.1 (ht _ (Ioo_subset_Icc_self hx))) px⟩
  exact div_pos (by simpa using lt) Real.pi_pos

theorem yd (t : ℝ) (k : ℕ) : y (t+shift k)=y t := by
  have e : 3*(t+shift k)=3*t+k*Real.pi := by unfold shift; ring
  rw [y,y,e,Real.sin_add_nat_mul_pi,mul_pow,←pow_mul,pow_mul' (-1:ℝ),neg_one_sq,one_pow,one_mul]

theorem yneg (t : ℝ) : y (-t)=y t := by simp [y]

theorem integral_average_of_invariant (w f : ℝ → ℝ) (cw : Continuous w) (cf : Continuous f)
    (den : ∀ t k, w (t+shift k)=w t) (neg : ∀ t, w (-t)=w t)
    (per : Function.Periodic f (2*Real.pi)) :
    (∫ t in 0..2*Real.pi, w t*average t f) = ∫ t in 0..2*Real.pi, w t*f t := by
  let g := fun t => w t*f t
  have cg : Continuous g := cw.mul cf
  have gp : Function.Periodic g (2*Real.pi) := by
    intro t
    have h := den t 6
    rw [show shift 6=2*Real.pi by unfold shift; norm_num; ring] at h
    exact congrArg₂ (·*·) h (per t)
  let J := ∫ t in 0..2*Real.pi, g t
  have plus (d : ℝ) : (∫ t in 0..2*Real.pi, g (t+d))=J := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*Real.pi),gp.intervalIntegral_add_eq d 0,zero_add]
  have minus (d : ℝ) : (∫ t in 0..2*Real.pi, g (-t+d))=J := by
    simp only [neg_add_eq_sub,intervalIntegral.integral_comp_sub_left,sub_zero]
    convert gp.intervalIntegral_add_eq (d-2*Real.pi) 0 using 2 <;> ring
  have pair (k : ℕ) :
      (∫ t in 0..2*Real.pi, g (t+shift k)+g (-t+shift k))=J+J := by
    rw [intervalIntegral.integral_add (f:=fun t => g (t+shift k)) (g:=fun t => g (-t+shift k))
      ((cg.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
      ((cg.comp (continuous_neg.add continuous_const)).intervalIntegrable _ _),plus,minus]
  have each (t : ℝ) : w t*average t f =
      (1/12)*(∑ k ∈ range 6, (g (t+shift k)+g (-t+shift k))) := by
    change w t*((∑ k ∈ range 6, (f (t+shift k)+f (-t+shift k)))/12)=_
    simp only [g,den,neg,←mul_add,←Finset.mul_sum]
    ring
  simp_rw [each]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f:=fun (k:ℕ) t => g (t+shift k)+g (-t+shift k))
      (fun _ _ => ((cg.comp (continuous_id.add continuous_const)).add
        (cg.comp (continuous_neg.add continuous_const))).intervalIntegrable _ _)]
  simp only [pair,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change (1/12)*((6:ℝ)*(J+J))=J
  ring

theorem integral_average (τ : ℝ[X]) (f : ℝ → ℝ) (cf : Continuous f) (per : Function.Periodic f (2*Real.pi)) :
    (∫ t in 0..2*Real.pi, density τ t*average t f) =
      ∫ t in 0..2*Real.pi, density τ t*f t :=
  integral_average_of_invariant _ _ (cd τ) cf (by simp only [density,yd,implies_true])
    (by simp only [density,yneg,implies_true]) per

theorem continuous_band (d : ℕ) (P : ℂ[X]) : Continuous (band d P) := by
  have c : Continuous phase := by unfold phase; fun_prop
  exact (P.continuous.comp (c.pow 2)).div (c.pow d) (fun t => pow_ne_zero _ (Complex.exp_ne_zero _))

theorem per_band (d : ℕ) (P : ℂ[X]) : Function.Periodic (band d P) (2*Real.pi) := by
  intro t
  have p : phase (t+2*Real.pi)=phase t := by
    unfold phase; rw [Complex.ofReal_add,add_mul,Complex.exp_add]
    simp [Complex.exp_two_pi_mul_I]
  simp only [band,p]

/-- Any positive quadrature rule exact up to degree m−1 integrates the
weighted squared quotient norm on the full angular orbits. -/
theorem quotient_norm {m : ℕ} (hm : 1≤m) (τ : ℝ[X]) (s : Finset ℝ) (w : ℝ → ℝ)
    (inside : ∀ x∈s, x∈Icc (0:ℝ) 1)
    (rule : ∀ p : ℝ[X], p.natDegree≤m-1 → functional τ p=∑ x ∈ s, w x*p.eval x)
    (B : ℂ[X]) (size : B.natDegree≤3*m-1) :
    (∫ t in 0..2*Real.pi, density τ t*‖band (3*m-1) B t‖^2)/Real.pi =
      ∑ x ∈ s, w x*average (liftNode x) (fun t => ‖band (3*m-1) B t‖^2) := by
  obtain ⟨R,deg,repr⟩ := OrbitNorm.polynomial _ B size
  let f := fun t => ‖band (3*m-1) B t‖^2
  have eq := integral_average τ f ((continuous_band _ _).norm.pow 2)
    (fun t => by dsimp only [f]; rw [per_band])
  rw [←eq]
  simp only [f] at *
  simp_rw [repr]
  change functional τ R=_
  rw [rule R (by omega)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [show Real.sin (3*liftNode x)^2=x from lift_eval (inside x hx)]

/-- The same positive rule integrates all polynomial test functions and
all squared contact quotients at this cutoff. Its nodes avoid zero. -/
theorem exists_rule {m : ℕ} (hm : 2≤m) {τ : ℝ[X]}
    (ht : ∀ x∈Icc (0:ℝ) 1, 0<τ.eval x) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), (∀ x∈s, x∈Ioc (0:ℝ) 1) ∧ (∀ x∈s, 0<w x) ∧
      (∀ p : ℝ[X], p.natDegree≤m-1 → functional τ p=∑ x ∈ s, w x*p.eval x) ∧
      ∀ B : ℂ[X], B.natDegree≤3*m-1 →
        (∫ t in 0..2*Real.pi, density τ t*‖band (3*m-1) B t‖^2)/Real.pi =
          ∑ x ∈ s, w x*average (liftNode x) (fun t => ‖band (3*m-1) B t‖^2) := by
  have k : 0<m/2 := by omega
  have proc (s : Finset ℝ) (w : ℝ → ℝ) (inside : ∀ x∈s, x∈Ioc (0:ℝ) 1) (wp : ∀ x∈s, 0<w x)
      (rule : ∀ p : ℝ[X], p.natDegree≤m-1 → functional τ p=∑ x ∈ s, w x*p.eval x) :=
    And.intro inside (And.intro wp (And.intro rule (quotient_norm (by omega : 1≤m) τ s w
      (fun x hx => Ioc_subset_Icc_self (inside x hx)) rule)))
  by_cases parity : m%2=0
  · obtain ⟨s,w,_,inside,wp,rule⟩ := GaussianQuadrature.gauss _ (positive ht) (m/2) k
    exact ⟨s,w,proc s w (fun x hx => Ioo_subset_Ioc_self (inside x hx)) wp (fun p hp => rule p (by omega))⟩
  · obtain ⟨s,w,_,inside,wp,rule⟩ := GaussianQuadrature.radau _ (positive ht) (m/2) k
    refine ⟨insert 1 s,w,proc _ _ ?_ wp (fun p hp => rule p (by omega))⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact ⟨zero_lt_one,le_rfl⟩
    · exact Ioo_subset_Ioc_self (inside x h)

end
end MO136061.WeightedRule

end

section

/-! Symmetric maximizers and the first energy comparison at every Fourier cutoff. -/

open Set Finset MO136061.Geometry MO136061.Normalized MO136061.FourierBall

namespace MO136061.SymmetricOptimizer
noncomputable section

def select (N : ℕ) (b : ℕ → ℝ) (j : ℕ) := if j≤N ∧ 3∣j then b j else 0

private theorem mask (N : ℕ) (b : ℕ → ℝ) : select N (select N b)=select N b := by
  funext j
  by_cases h : j≤N ∧ 3∣j <;> simp [select,h]

private theorem rotation_filter (j : ℕ) :
    1+2*Real.cos ((j:ℝ)*(2*Real.pi/3))=if 3∣j then 3 else 0 := by
  have split : (j:ℝ)*(2*Real.pi/3) =
      ((j%3:ℕ):ℝ)*(2*Real.pi/3)+((j/3:ℕ):ℝ)*(2*Real.pi) := by
    have h : ((j%3:ℕ):ℝ)+3*((j/3:ℕ):ℝ)=(j:ℝ) := by exact_mod_cast Nat.mod_add_div j 3
    linear_combination (2*Real.pi/3)*h.symm
  have cos1 : Real.cos (2*Real.pi/3)= -1/2 := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]; ring
  have cos2 : Real.cos (2*(2*Real.pi/3))= -1/2 := by rw [Real.cos_two_mul,cos1]; norm_num
  rw [split,Real.cos_add_nat_mul_two_pi]
  by_cases dvd : 3∣j
  · simp [dvd,Nat.mod_eq_zero_of_dvd dvd]; norm_num
  · have ne := mt Nat.dvd_of_mod_eq_zero dvd
    have h : j%3=1 ∨ j%3=2 := by omega
    rcases h with h|h <;> norm_num [h,dvd,cos1,cos2]

private theorem projected_wave (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    wave N 0 (select N b) t =
    (wave N a b t+wave N a b (t+2*Real.pi/3)+wave N a b (t-2*Real.pi/3)-
      (wave N a b (-t)+wave N a b (-t+2*Real.pi/3)+wave N a b (-t-2*Real.pi/3)))/6 := by
  unfold wave
  simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j≤N := by simpa using hj
  simp only [Pi.zero_apply,zero_mul,zero_add,select,le,true_and,mul_add,mul_sub,mul_neg,
    Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub,Real.cos_neg,Real.sin_neg]
  have h := rotation_filter j
  by_cases d : 3∣j
  · rw [if_pos d] at h ⊢
    linear_combination -(b j*Real.sin (j*t)/3)*h
  · rw [if_neg d] at h ⊢
    linear_combination -(b j*Real.sin (j*t)/3)*h

theorem project {N : ℕ} {a b : ℕ → ℝ} (ball : Ball N a b) : Ball N 0 (select N b) := by
  obtain ⟨⟨_,b0,_,b1,even⟩,bound⟩ := ball
  refine ⟨⟨rfl,by simp [select,b0],rfl,by simp [select,b1],?_⟩,?_⟩
  · intro j hj hp he
    simp [select,(even j hj hp he).2]
  · intro t
    rw [projected_wave N a b]
    have bounds (x : ℝ) := abs_le.mp (bound x)
    apply abs_le.mpr
    constructor <;> linarith only [(bounds t).1,(bounds t).2,(bounds (t+2*Real.pi/3)).1,
      (bounds (t+2*Real.pi/3)).2,(bounds (t-2*Real.pi/3)).1,(bounds (t-2*Real.pi/3)).2,
      (bounds (-t)).1,(bounds (-t)).2,(bounds (-t+2*Real.pi/3)).1,(bounds (-t+2*Real.pi/3)).2,
      (bounds (-t-2*Real.pi/3)).1,(bounds (-t-2*Real.pi/3)).2]

private theorem coord {N : ℕ} {a b : ℕ → ℝ} (h : Ball N a b) (j : ℕ) :
    |select N b j|≤2 := by
  by_cases H : j≤N ∧ 3∣j
  · rw [select,if_pos H]
    have single := Finset.single_le_sum (f:=fun i => a i^2+b i^2)
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : j<N+1))
    have le := single.trans (budget h)
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)).mp (by
      rw [sq_abs]; linarith only [le,sq_nonneg (a j)])
  · simp [select,H]

private theorem cont_select (N j : ℕ) : Continuous (fun b : ℕ → ℝ => select N b j) := by
  by_cases h : j≤N ∧ 3∣j <;> simp [select,h,continuous_apply] <;> exact continuous_const

private theorem cont_wave (N : ℕ) (t : ℝ) :
    Continuous (fun b : ℕ → ℝ => wave N 0 (select N b) t) := by
  unfold wave
  apply continuous_finsetSum
  intro j _
  exact continuous_const.add ((cont_select N j).mul continuous_const)

private theorem cont_score (N : ℕ) : Continuous (fun b : ℕ → ℝ => score N 0 (select N b)) := by
  unfold score
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (continuous_const.add ((cont_select N j).pow 2))

/-- A single symmetric optimizer dominates the symmetric projections of
all admissible Fourier vectors, at any cutoff. -/
theorem exists_maximizer (N : ℕ) :
    ∃ u : ℕ → ℝ, select N u=u ∧ Ball N 0 u ∧
      ∀ a b, Ball N a b → score N 0 (select N b)≤score N 0 u := by
  let box : Set (ℕ → ℝ) := Icc (fun _ => -2) (fun _ => 2)
  let domain : Set (ℕ → ℝ) := box ∩ ⋂ t : ℝ, {b | |wave N 0 (select N b) t|≤1}
  let centered : Set (ℕ → ℝ) := {b | b 0=0} ∩ ⋂ j : ℕ, ⋂ (_ : Even j), {b | b j=0}
  have closed : IsClosed centered := isClosed_eq (continuous_apply _) continuous_const |>.inter
    (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (continuous_apply j) continuous_const)
  have comp : IsCompact (domain∩centered) := (isCompact_Icc.inter_right
    (isClosed_iInter fun t => isClosed_le (cont_wave N t).abs continuous_const)).inter_right closed
  have zero : select N (0:ℕ → ℝ)=0 := by funext j; simp [select]
  have mem0 : (0:ℕ → ℝ)∈domain∩centered := by
    refine ⟨⟨⟨fun i => by norm_num, fun i => by norm_num⟩,mem_iInter.mpr (fun t => ?_)⟩,
      rfl,mem_iInter.mpr (fun j => mem_iInter.mpr (fun _ => rfl))⟩
    change |wave N 0 (select N 0) t| ≤ 1
    simp [zero,wave]
  obtain ⟨b,bmem,max⟩ := comp.exists_isMaxOn ⟨_,mem0⟩ (cont_score N).continuousOn
  have bz : b 0=0 := bmem.2.1
  have actual : Ball N 0 (select N b) := by
    refine ⟨⟨rfl,by simp [select,bz],rfl,by norm_num [select],?_⟩,?_⟩
    · intro j hj _ he
      have e : b j=0 := mem_iInter.mp (mem_iInter.mp bmem.2.2 j) he
      simp [select,e]
    · intro t
      exact mem_iInter.mp bmem.1.2 t
  refine ⟨select N b,mask N b,actual,fun a d h => ?_⟩
  have pd := project h
  have mp : select N d ∈ domain∩centered := by
    refine ⟨⟨⟨fun j => (abs_le.mp (coord h j)).1,fun j => (abs_le.mp (coord h j)).2⟩,
      mem_iInter.mpr (fun t => ?_)⟩,pd.1.2.1,mem_iInter.mpr (fun j => mem_iInter.mpr (fun he => ?_))⟩
    · change |wave N 0 (select N (select N d)) t|≤1
      rw [mask]; exact pd.2 t
    · change select N d j=0
      by_cases le : j≤N
      · by_cases z : j=0
        · subst j; exact pd.1.2.1
        · exact (pd.1.2.2.2.2 j le (Nat.pos_of_ne_zero z) he).2
      · simp [select,le]
  have m := (isMaxOn_iff.mp max) _ mp
  simpa only [mask] using m

def loss (N : ℕ) (u b : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (N+1), weight j*(u j*(u j-b j))

theorem exists_oriented (N : ℕ) :
    ∃ u : ℕ → ℝ, 0≤u 3 ∧ select N u=u ∧ Ball N 0 u ∧
      ∀ a b, Ball N a b → score N 0 (select N b)≤score N 0 u := by
  obtain ⟨u,sym,fu,max⟩ := exists_maximizer N
  by_cases nonneg : 0≤u 3
  · exact ⟨u,nonneg,sym,fu,max⟩
  have sel : select N (-u) = -u := by
    funext j
    have eq := congrFun sym j
    by_cases p : j≤N ∧ 3∣j <;> simp [select,p] at eq ⊢ <;> simp [eq.symm]
  have wave_neg (t : ℝ) : wave N 0 (-u) t= -wave N 0 u t := by
    simp [wave,Finset.sum_neg_distrib]
  have b : Ball N 0 (-u) :=
    ⟨⟨rfl,by simp [fu.1.2.1],rfl,by simp [fu.1.2.2.2.1],fun j hj hp he =>
      ⟨rfl,by simp [(fu.1.2.2.2.2 j hj hp he).2]⟩⟩,fun t => by rw [wave_neg,abs_neg]; exact fu.2 t⟩
  have seq : score N 0 (-u)=score N 0 u := by simp [score]
  exact ⟨-u,by simpa using (le_of_lt (lt_of_not_ge nonneg)),sel,b,fun a d h => seq ▸ max a d h⟩

theorem nonneg_score {N : ℕ} {a b : ℕ → ℝ} (ha : a 0=0) (hb : b 0=0) :
    0≤score N a b := by
  apply Finset.sum_nonneg
  intro j _
  by_cases z : j=0
  · subst j; simp [ha,hb]
  have le : (1:ℝ)≤j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
  have w : 0≤weight j := div_nonneg (by norm_num) (by nlinarith [sq_nonneg ((j:ℝ)-1)])
  exact mul_nonneg w (by positivity)

theorem polarization (N : ℕ) (u a b : ℕ → ℝ) :
    score N a b+2*loss N u b=score N 0 u+score N a (u-b) := by
  unfold score loss
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.sub_apply,Pi.zero_apply]; ring

private theorem loss_select {N : ℕ} {u : ℕ → ℝ} (hu : select N u=u) (b : ℕ → ℝ) :
    loss N u (select N b)=loss N u b := by
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j≤N ∧ 3∣j
  · simp [select,h]
  · have zero : u j=0 := by simpa [select,h] using (congrFun hu j).symm
    simp [zero]

/-- Energy maximality and symmetric projection give both inequalities
for the contact loss used in the global comparison. -/
theorem compare {N : ℕ} {u a b : ℕ → ℝ} (su : select N u=u) (fu : Ball N 0 u)
    (mu : ∀ A B, Ball N A B → score N 0 (select N B)≤score N 0 u)
    (fq : Ball N a b) (mq : Maximal N a b) :
    0≤loss N u b ∧ 2*loss N u b≤score N a (u-b) := by
  have h := polarization N u 0 (select N b)
  rw [loss_select su] at h
  have p := project fq
  have nz : (u-select N b) 0=0 := by simp [fu.1.2.1,p.1.2.1]
  have po := nonneg_score (N:=N) (a:=0) rfl nz
  exact ⟨by linarith only [po,h,mu a b fq],by linarith only [polarization N u a b,mq _ _ fu]⟩

theorem symmetric_phase {N : ℕ} {u : ℕ → ℝ} (s : select N u=u) (fu : Ball N 0 u) :
    Phased N 0 u := by
  refine ⟨Real.pi/6,fun j hj => ?_⟩
  have le : j≤N := by simpa using hj
  by_cases z : j=0
  · subst j; simp [fu.1.2.1]
  by_cases even : Even j
  · simp [(fu.1.2.2.2.2 j le (Nat.pos_of_ne_zero z) even).2]
  by_cases dvd : 3∣j
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, j=6*k+3 := by
      obtain ⟨r,hr⟩ := dvd
      have ho := Nat.not_even_iff_odd.mp even
      obtain ⟨l,hl⟩ := ho
      exact ⟨r/2,by omega⟩
    have angle : (j:ℝ)*(Real.pi/6)=Real.pi/2+(k:ℝ)*Real.pi := by rw [hk]; push_cast; ring
    simp [angle,Real.cos_add_nat_mul_pi]
  · have zero : u j=0 := by simpa [select,dvd] using (congrFun s j).symm
    simp [zero]

end
end MO136061.SymmetricOptimizer

end

section

/-! Angular pairing with the potential and exact contact-norm identity. -/

open Polynomial Set Finset MeasureTheory MO136061.Geometry MO136061.WeightedRule
open MO136061.Quadrature MO136061.GlobalFactor MO136061.Normalized MO136061.SymmetricOptimizer

namespace MO136061.ContactMoment
noncomputable section

private def cosPoly (k : ℕ) : ℝ[X] := (Chebyshev.T ℝ k).comp (1-C 2*X)

private theorem cosPoly_eval (k : ℕ) (s : ℝ) :
    (cosPoly k).eval (Real.sin s^2)=Real.cos ((k:ℝ)*(2*s)) := by
  have angle : 1-2*Real.sin s^2=Real.cos (2*s) := by
    rw [Real.cos_two_mul]; linarith only [Real.sin_sq_add_cos_sq s]
  simp [cosPoly,angle,Chebyshev.T_real_cos]

private theorem cosPoly_degree (k : ℕ) : (cosPoly k).natDegree≤k := by
  have h : (1-C (2:ℝ)*X).natDegree≤1 := natDegree_sub_le_of_le (m:=1) (n:=1)
    (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  apply natDegree_comp_le.trans
  rw [Chebyshev.natDegree_T]
  simpa using Nat.mul_le_mul_left k h

def sineQuot : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => sineQuot k+C 2*cosPoly (k+1)

theorem sineQuot_step (k : ℕ) (s : ℝ) :
    (sineQuot (k+1)).eval (Real.sin s^2)=(sineQuot k).eval (Real.sin s^2)+2*Real.cos (((k+1:ℕ):ℝ)*(2*s)) := by
  simp only [sineQuot,eval_add,eval_mul,eval_C,cosPoly_eval]

theorem sineQuot_eval (k : ℕ) (s : ℝ) :
    Real.sin s*(sineQuot k).eval (Real.sin s^2)=Real.sin ((2*(k:ℝ)+1)*s) := by
  induction k with
  | zero => simp [sineQuot]
  | succ k ih =>
    simp only [sineQuot,eval_add,eval_mul,eval_C,cosPoly_eval,mul_add,ih,Nat.cast_succ]
    have plus : (2*(k:ℝ)+2*1+1)*s=((k:ℝ)+1)*(2*s)+s := by ring
    have minus : (2*(k:ℝ)+1)*s=((k:ℝ)+1)*(2*s)-s := by ring
    rw [plus,minus,Real.sin_add,Real.sin_sub]; ring

theorem sineQuot_degree (k : ℕ) : (sineQuot k).natDegree≤k := by
  induction k with
  | zero => simp [sineQuot]
  | succ k ih =>
    simpa only [sineQuot,max_self] using natDegree_add_le_of_le (m:=k+1) (n:=k+1) (Nat.le_succ_of_le ih)
      ((natDegree_C_mul_le (2:ℝ) _).trans (cosPoly_degree (k+1)))

theorem sineQuot_exact_degree (k : ℕ) : (sineQuot k).degree=k := by
  cases k with
  | zero => simp [sineQuot]
  | succ k =>
    have xdeg : (1-C (2:ℝ)*X).natDegree=1 := by
      have h := natDegree_C_mul_X (2:ℝ) (by norm_num)
      rw [natDegree_sub_eq_right_of_natDegree_lt (by simp [h] : (1:ℝ[X]).natDegree<(C (2:ℝ)*X).natDegree),h]
    have deg : (C 2*cosPoly (k+1)).natDegree=k+1 := by
      rw [natDegree_C_mul (by norm_num : (2:ℝ)≠0),cosPoly,natDegree_comp,Chebyshev.natDegree_T,xdeg]
      simp only [Nat.mul_one]; rfl
    have h : (sineQuot (k+1)).natDegree=k+1 := by
      rw [sineQuot,natDegree_add_eq_right_of_natDegree_lt (by rw [deg]; exact Nat.lt_succ_of_le (sineQuot_degree k)),deg]
    have ne : sineQuot (k+1)≠0 := by intro z; rw [z,natDegree_zero] at h; omega
    rw [degree_eq_natDegree ne,h]

theorem sineQuot_bound (k : ℕ) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |(sineQuot k).eval x|≤2*(k:ℝ)+1 := by
  have yx : Real.sin (3*liftNode x)^2=x := lift_eval hx
  induction k with
  | zero => simp [sineQuot]
  | succ k ih =>
    rw [sineQuot,eval_add,eval_mul,eval_C]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),←yx,cosPoly_eval,yx]
    have hc := abs_le.mpr ⟨Real.neg_one_le_cos ((↑(k+1:ℕ):ℝ)*(2*(3*liftNode x))),Real.cos_le_one _⟩
    push_cast; push_cast at hc; linarith only [ih,hc]

def modeQuot (j : ℕ) : ℝ[X] := if j%6=3 then sineQuot (j/6) else 0

private theorem mode_average (t : ℝ) (j : ℕ) :
    average t (sn 3*sn (j:ℤ))=y t*(modeQuot j).eval (y t) := by
  rw [sin_sin]
  by_cases h : j%6=3
  · have dm : (6:ℤ)∣3-(j:ℤ) := by omega
    have dp : (6:ℤ)∣3+(j:ℤ) := by omega
    simp only [moment,if_pos dm,if_pos dp,modeQuot,if_pos h,Int.cast_sub,Int.cast_add,
      Int.cast_ofNat,Int.cast_natCast,sub_mul,add_mul,Real.cos_sub,Real.cos_add]
    have idx : j=6*(j/6)+3 := by omega
    have ja : (j:ℝ)*t=(2*((j/6:ℕ):ℝ)+1)*(3*t) := by
      have hh := congrArg (Nat.cast (R:=ℝ)) idx
      push_cast at hh; linear_combination t*hh
    rw [ja,←sineQuot_eval]; unfold y; ring
  · have dm : ¬(6:ℤ)∣3-(j:ℤ) := by omega
    have dp : ¬(6:ℤ)∣3+(j:ℤ) := by omega
    simp [moment,dm,dp,modeQuot,h]

def polynomial (N : ℕ) (b : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (N+1), C (b j)*modeQuot j

theorem degree {N m : ℕ} (cut : N≤6*m+2) (b : ℕ → ℝ) :
    (polynomial N b).natDegree≤m-1 := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have le : j≤N := by simpa using hj
  apply (natDegree_C_mul_le _ _).trans
  by_cases h : j%6=3
  · rw [modeQuot,if_pos h]; exact (sineQuot_degree _).trans (by omega)
  · simp [modeQuot,h]

theorem average_pair (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    average t (sn 3*wave N a b)=y t*(polynomial N b).eval (y t) := by
  have expand : sn 3*wave N a b=∑ j ∈ range (N+1),
      (a j • (sn 3*cs (j:ℤ))+b j • (sn 3*sn (j:ℤ))) := by
    funext s
    simp only [Pi.mul_apply,wave,Finset.mul_sum,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,cs,sn,Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro j _; ring
  rw [expand,map_sum]
  simp only [map_add,map_smul,sin_cos,mode_average,smul_eq_mul,mul_zero,zero_add,polynomial,
    eval_finsetSum,eval_mul,eval_C,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _; ring

theorem supported {N : ℕ} {u : ℕ → ℝ} (sym : select N u=u) (hu : Normalized.Ball N 0 u) :
    ∀ j≤N, j%6≠3 → u j=0 := by
  intro j le h
  by_cases dvd : 3∣j
  · by_cases z : j=0
    · subst j; exact hu.1.2.1
    · exact (hu.1.2.2.2.2 j le (Nat.pos_of_ne_zero z) (by rw [Nat.even_iff]; omega)).2
  · simpa [select,dvd] using (congrFun sym j).symm

theorem sine_wave {N : ℕ} {u : ℕ → ℝ} (support : ∀ j≤N, j%6≠3 → u j=0) (t : ℝ) :
    wave N 0 u t=Real.sin (3*t)*(polynomial N u).eval (y t) := by
  simp only [wave,Pi.zero_apply,zero_mul,zero_add,polynomial,eval_finsetSum,eval_mul,eval_C,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j≤N := by simpa using hj
  by_cases h : j%6=3
  · have h' : (j:ℝ)*t=(2*((j/6:ℕ):ℝ)+1)*(3*t) := by
      have e : j=6*(j/6)+3 := by omega
      have z := congrArg (Nat.cast (R:=ℝ)) e
      push_cast at z; linear_combination t*z
    rw [modeQuot,if_pos h,h',←sineQuot_eval]; unfold y; ring
  · simp [support j le h,modeQuot,h]

private theorem wave_cont (N : ℕ) (a b : ℕ → ℝ) : Continuous (wave N a b) :=
  continuous_iff_continuousAt.mpr (fun t => (wave_deriv N a b t).continuousAt)

private theorem wave_per (N : ℕ) (a b : ℕ → ℝ) : Function.Periodic (wave N a b) (2*Real.pi) := by
  intro t; simp only [wave,mul_add,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]

theorem pairing (N : ℕ) (a b : ℕ → ℝ) (τ : ℝ[X]) :
    (∫ t in 0..2*Real.pi, τ.eval (y t)*(Real.sin (3*t)*wave N a b t))/Real.pi =
      functional τ (polynomial N b) := by
  let f := sn 3*wave N a b
  have scont : Continuous (sn 3) := by unfold sn; fun_prop
  have sper : Function.Periodic (sn 3) (2*Real.pi) := by
    intro t
    change Real.sin (3*(t+2*Real.pi))=Real.sin (3*t)
    rw [mul_add]; exact Real.sin_add_nat_mul_two_pi (3*t) 3
  have e := integral_average_of_invariant (fun t => τ.eval (y t)) f
    (τ.continuous.comp cy) (scont.mul (wave_cont N a b))
    (fun t k => congrArg τ.eval (yd t k)) (fun t => congrArg τ.eval (yneg t)) (sper.mul (wave_per N a b))
  change (∫ t in 0..2*Real.pi, τ.eval (y t)*f t)/Real.pi=_
  rw [←e]
  change (∫ t in 0..2*Real.pi, τ.eval (y t)*average t (sn 3*wave N a b))/Real.pi=_
  simp_rw [average_pair]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _; unfold density; ring

theorem polarized_integral (N : ℕ) (a b c d : ℕ → ℝ)
    (ha : a 0=0) (hb : b 0=0) (hc : c 0=0) (hd : d 0=0) :
    (∫ t in 0..2*Real.pi, wave N a b t*wave N c d t) =
      Real.pi*(∑ j ∈ range (N+1), (a j*c j+b j*d j)) := by
  let f := wave N a b
  let g := wave N c d
  have sum_eq (t : ℝ) : wave N (a+c) (b+d) t=f t+g t := by
    simp only [wave,f,g,Pi.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _; ring
  have h := FourierEnergy.parseval N (a+c) (b+d) (by simp [ha,hc]) (by simp [hb,hd])
  simp_rw [sum_eq,show ∀ t, (f t+g t)^2=f t^2+g t^2+2*(f t*g t) by intro t; ring] at h
  have cf : Continuous f := wave_cont _ _ _
  have cg : Continuous g := wave_cont _ _ _
  rw [intervalIntegral.integral_add (f:=fun t => f t^2+g t^2) (g:=fun t => 2*(f t*g t))
        (((cf.pow 2).add (cg.pow 2)).intervalIntegrable _ _)
        ((continuous_const.mul (cf.mul cg)).intervalIntegrable _ _),
      intervalIntegral.integral_add (f:=fun t => f t^2) (g:=fun t => g t^2)
        ((cf.pow 2).intervalIntegrable _ _) ((cg.pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,FourierEnergy.parseval N a b ha hb,FourierEnergy.parseval N c d hc hd] at h
  have sum : (∑ j ∈ range (N+1), ((a+c) j^2+(b+d) j^2)) =
      (∑ j ∈ range (N+1), (a j^2+b j^2))+(∑ j ∈ range (N+1), (c j^2+d j^2))+
      2*(∑ j ∈ range (N+1), (a j*c j+b j*d j)) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _; simp only [Pi.add_apply]; ring
  rw [sum] at h
  change (∫ t in 0..2*Real.pi, f t*g t)=_
  linarith only [h]

def potential (N : ℕ) (u : ℕ → ℝ) := polynomial N (fun j => weight j*u j)

/-- Exact polynomial pairing for the first variation, including competitors
with arbitrary nonsymmetric Fourier coefficients. -/
theorem loss_pair {N : ℕ} {u : ℕ → ℝ} (sym : select N u=u) (fu : Ball N 0 u)
    (a b : ℕ → ℝ) (fz : a 0=0) (sz : b 0=0) :
    loss N u b = functional (potential N u) (polynomial N (u-b)) := by
  let C := fun j => weight j*u j
  have tr : ∀ t, wave N 0 C t=Real.sin (3*t)*(potential N u).eval (y t) :=
    sine_wave (fun j hj hr => by simp [C,supported sym fu j hj hr])
  have h := polarized_integral N 0 C (-a) (u-b) rfl (by simp [C,fu.1.2.1]) (by simp [fz]) (by simp [fu.1.2.1,sz])
  change (∫ t in 0..2*Real.pi, wave N 0 C t*wave N (-a) (u-b) t)=_ at h
  have e : (∑ j ∈ range (N+1), ((0:ℕ → ℝ) j*(-a) j+C j*(u-b) j))=loss N u b := by
    apply Finset.sum_congr rfl
    intro j _; simp [C,mul_assoc]
  rw [e] at h
  rw [←pairing N (-a) (u-b)]
  apply (eq_div_iff Real.pi_ne_zero).mpr
  rw [mul_comm,←h]
  apply intervalIntegral.integral_congr
  intro t _; dsimp only; rw [tr]; ring

/-- Exact identity (4). Orthogonality is only needed for the first
variation. The full, possibly asymmetric polynomial enters the contact
equations at each angle above each node. -/
theorem contact_norm {m N : ℕ} (hm : 1≤m) (cut : N≤6*m+2) {u : ℕ → ℝ}
    (sym : select N u=u) (fu : Ball N 0 u) (a b : ℕ → ℝ) (ha : a 0=0) (hb : b 0=0)
    (s : Finset ℝ) (w : ℝ → ℝ) (inside : ∀ x∈s, x∈Ioc (0:ℝ) 1)
    (rule : ∀ p : ℝ[X], p.natDegree≤m-1 →
      functional (potential N u) p=∑ x ∈ s, w x*p.eval x)
    (B : ℂ[X]) (size : B.natDegree≤3*m-1)
    (contacts : ∀ t, y t ∈ s →
      wave N (-a) (u-b) t = Real.sin (3*t)*‖band (3*m-1) B t‖^2) :
    (∫ t in 0..2*Real.pi, density (potential N u) t*‖band (3*m-1) B t‖^2)/Real.pi=loss N u b := by
  rw [quotient_norm hm _ s w (fun x hx => Ioc_subset_Icc_self (inside x hx)) rule B size,
    loss_pair sym fu a b ha hb,rule _ (degree cut _)]
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  let t := liftNode x
  let v := wave N (-a) (u-b)
  let h := fun z => ‖band (3*m-1) B z‖^2
  have yt : y t=x := lift_eval (Ioc_subset_Icc_self (inside x hx))
  have local_eq (z : ℝ) (hz : y z=x) : (sn 3*v) z=x*h z := by
    change Real.sin (3*z)*wave N (-a) (u-b) z=x*h z
    rw [contacts z (hz ▸ hx)]
    change Real.sin (3*z)*(Real.sin (3*z)*h z)=x*h z
    rw [←mul_assoc,←pow_two,←hz]; rfl
  have eq : average t (sn 3*v)=x*average t h := by
    change (∑ k ∈ range 6, ((sn 3*v) (t+shift k)+(sn 3*v) (-t+shift k)))/12 =
      x*((∑ k ∈ range 6, (h (t+shift k)+h (-t+shift k)))/12)
    simp only [local_eq _ ((yd _ _).trans yt),local_eq _ ((yd _ _).trans ((yneg t).trans yt)),
      ←mul_add,←Finset.mul_sum]
    ring
  change average t h=_
  apply mul_left_cancel₀ (inside x hx).1.ne'
  rw [←eq,average_pair,yt]

theorem norm_bound {τ : ℝ[X]} {d c : ℝ} (positive : 0<c)
    (lower : ∀ x∈Icc (0:ℝ) 1, c≤τ.eval x) (k : ℕ) (B : ℂ[X])
    (exactness : (∫ t in 0..2*Real.pi, density τ t*‖band k B t‖^2)/Real.pi=d) :
    (∫ t in 0..2*Real.pi, y t*‖band k B t‖^2)/Real.pi ≤ d/c := by
  let h := fun t => ‖band k B t‖^2
  have hc : Continuous h := (continuous_band k B).norm.pow 2
  have cmp := intervalIntegral.integral_mono_on (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi)
    (f:=fun t => c*(y t*h t)) (g:=fun t => density τ t*h t)
    ((continuous_const.mul (cy.mul hc)).intervalIntegrable _ _)
    ((cy.mul (τ.continuous.comp cy) |>.mul hc).intervalIntegrable _ _)
    (fun t _ => by
      dsimp only [density]
      rw [mul_left_comm c,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (lower _ (yr t))
        (show 0≤h t from sq_nonneg _)) (yr t).1)
  rw [intervalIntegral.integral_const_mul] at cmp
  apply (le_div_iff₀ positive).mpr
  rw [←exactness,div_mul_eq_mul_div,mul_comm]
  exact div_le_div_of_nonneg_right cmp Real.pi_pos.le

end
end MO136061.ContactMoment

end

section

/-! A polynomial minorant of the inverse square root at positive nodes.
The change of variables v=tan²(t) puts the Stieltjes integral on a compact
interval. Repeated nodes produce the Hermite interpolant. -/

open Set Polynomial MeasureTheory

namespace MO136061.Stieltjes
noncomputable section

def mean (f : ℝ → ℝ) : ℝ := (2/Real.pi)*(∫ t in 0..Real.pi/2, f t)
def den (x t : ℝ) := x*Real.cos t^2+Real.sin t^2
def scale (r t : ℝ) := Real.cos t^2+Real.sin t^2/r
def remainder (f : ℝ → ℝ) (x : ℝ) := mean (fun t => f t/den x t)
def factor (r : ℝ) : ℝ[X] := 1-C (1/r)*X
def nodes : List ℝ → ℝ[X]
  | [] => 1
  | r::rs => factor r*nodes rs
def kernel : List ℝ → ℝ → ℝ
  | [], _ => 1
  | r::rs, t => (Real.cos t^2/scale r t)*kernel rs t
def interpolant : List ℝ → (ℝ → ℝ) → ℝ[X]
  | [], _ => 0
  | r::rs, f => C (mean (fun t => f t/(r*scale r t)))+
      factor r*interpolant rs (fun t => f t*(Real.cos t^2/scale r t))

private theorem den_pos {x : ℝ} (hx : 0<x) (t : ℝ) : 0<den x t := by
  by_cases z : Real.cos t=0
  · have tr := Real.sin_sq_add_cos_sq t
    simp [den,z] at tr ⊢
    rcases tr with h|h <;> norm_num [h]
  · exact add_pos_of_pos_of_nonneg (mul_pos hx (sq_pos_of_ne_zero z)) (sq_nonneg _)

private theorem scale_pos {r : ℝ} (hr : 0<r) (t : ℝ) : 0<scale r t := by
  have e : scale r t=den r t/r := by unfold scale den; field_simp
  rw [e]; exact div_pos (den_pos hr t) hr

private theorem cscale (r : ℝ) : Continuous (scale r) := by unfold scale; fun_prop
private theorem cden (x : ℝ) : Continuous (den x) := by unfold den; fun_prop

theorem kernel_cont (rs : List ℝ) (p : ∀ r∈rs, 0<r) : Continuous (kernel rs) := by
  induction rs with
  | nil => exact continuous_const
  | cons r rs ih =>
    have hr := p r (by simp)
    exact (((Real.continuous_cos.pow 2).div (cscale r) (fun t => (scale_pos hr t).ne')).mul
      (ih (fun x hx => p x (List.mem_cons_of_mem _ hx))))

theorem kernel_bounds (rs : List ℝ) (p : ∀ r∈rs, 0<r) (t : ℝ) :
    0≤kernel rs t ∧ kernel rs t≤1 := by
  induction rs with
  | nil => simp [kernel]
  | cons r rs ih =>
    have hr := p r (by simp)
    have bs := ih (fun x hx => p x (List.mem_cons_of_mem _ hx))
    have lo := div_nonneg (sq_nonneg (Real.cos t)) (scale_pos hr t).le
    have hi : Real.cos t^2/scale r t≤1 := by
      apply (div_le_one (scale_pos hr t)).mpr
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hr.le)
    exact ⟨mul_nonneg lo bs.1,mul_le_one₀ hi bs.1 bs.2⟩

theorem degree (rs : List ℝ) (f : ℝ → ℝ) :
    (interpolant rs f).natDegree≤rs.length-1 := by
  induction rs generalizing f with
  | nil => simp [interpolant]
  | cons r rs ih =>
    cases rs with
    | nil => simp [interpolant]
    | cons a rs =>
      have fd : (factor r).natDegree≤1 := natDegree_sub_le_of_le (m:=1) (n:=1)
        (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
      change (C _+factor r*interpolant (a::rs) _).natDegree≤rs.length+1
      apply (natDegree_add_le _ _).trans
      apply max_le (by simp)
      apply (natDegree_mul_le).trans
      have h := ih (fun t => f t*(Real.cos t^2/scale r t))
      simp only [List.length_cons,Nat.add_sub_cancel] at h
      exact (Nat.add_le_add fd h).trans (by omega)

private theorem mean_mono {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (h : ∀ t, f t≤g t) :
    mean f≤mean g := by
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono (by positivity : (0:ℝ)≤Real.pi/2)
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _) h) (by positivity)

private theorem rec_integral (f : ℝ → ℝ) (cf : Continuous f) {r x : ℝ} (hr : 0<r) (hx : 0<x) :
    remainder f x=mean (fun t => f t/(r*scale r t))+
      (factor r).eval x*remainder (fun t => f t*(Real.cos t^2/scale r t)) x := by
  let a := fun t => f t/(r*scale r t)
  let b := fun t => (f t*(Real.cos t^2/scale r t))/den x t
  have ca : Continuous a := cf.div (continuous_const.mul (cscale r)) (fun t => (mul_pos hr (scale_pos hr t)).ne')
  have cb : Continuous b := (cf.mul ((Real.continuous_cos.pow 2).div (cscale r) (fun t =>
    (scale_pos hr t).ne'))).div (cden x) (fun t => (den_pos hx t).ne')
  have eq (t : ℝ) : f t/den x t = a t+(factor r).eval x*b t := by
    dsimp only [a,b]
    simp only [factor,eval_sub,eval_one,eval_mul,eval_C,eval_X]
    field_simp [hr.ne',(scale_pos hr t).ne',(den_pos hx t).ne']
    unfold den scale
    field_simp
    <;> ring
  unfold remainder mean
  simp_rw [eq]
  rw [intervalIntegral.integral_add (f:=a) (g:=fun t => (factor r).eval x*b t)
    (ca.intervalIntegrable _ _) ((continuous_const.mul cb).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  change _=(2/Real.pi)*(∫ t in 0..Real.pi/2, a t)+_*((2/Real.pi)*(∫ t in 0..Real.pi/2, b t))
  ring

theorem representation (rs : List ℝ) (p : ∀ r∈rs, 0<r) (f : ℝ → ℝ) (cf : Continuous f)
    {x : ℝ} (hx : 0<x) : remainder f x=(interpolant rs f).eval x+
      (nodes rs).eval x*remainder (fun t => f t*kernel rs t) x := by
  induction rs generalizing f with
  | nil => simp [interpolant,nodes,kernel]
  | cons r rs ih =>
    have hr := p r (by simp)
    let g := fun t => f t*(Real.cos t^2/scale r t)
    have cg : Continuous g := cf.mul ((Real.continuous_cos.pow 2).div (cscale r) (fun t => (scale_pos hr t).ne'))
    have step := ih (fun y hy => p y (List.mem_cons_of_mem _ hy)) g cg
    have e := rec_integral f cf hr hx
    change remainder f x=_+(factor r).eval x*remainder g x at e
    rw [e,step]
    simp only [interpolant,nodes,kernel,eval_add,eval_C,eval_mul,g,mul_assoc]
    ring

private theorem base_integral {a : ℝ} (ha : 0<a) :
    (∫ t in 0..Real.pi/2, a/den (a^2) t)=Real.pi/2 := by
  let s := Real.sin
  let c := Real.cos
  let F := fun t => Real.arctan ((s t-a*c t)/(s t+a*c t))
  have der (t : ℝ) (ht : t∈uIcc 0 (Real.pi/2)) : HasDerivAt F (a/den (a^2) t) t := by
    rw [uIcc_of_le (by positivity : (0:ℝ)≤Real.pi/2)] at ht
    have ps : 0≤s t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
    have pc : 0≤c t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩
    have tr : s t^2+c t^2=1 := Real.sin_sq_add_cos_sq t
    have add : 0<s t+a*c t := by
      by_cases z : c t=0
      · rw [z,mul_zero,add_zero]; rw [z] at tr; nlinarith
      · exact add_pos_of_nonneg_of_pos ps (mul_pos ha (lt_of_le_of_ne pc (Ne.symm z)))
    have ds : HasDerivAt s (c t) t := Real.hasDerivAt_sin _
    have dc : HasDerivAt (fun z => a*c z) (a*(-s t)) t := (Real.hasDerivAt_cos _).const_mul a
    have d := (Real.hasDerivAt_arctan _).comp t (((ds.sub dc).div (ds.add dc) add.ne'))
    have eq : a/den (a^2) t = (1/(1+((s t-a*c t)/(s t+a*c t))^2))*
        (((c t-a*(-s t))*(s t+a*c t)-(s t-a*c t)*(c t+a*(-s t)))/(s t+a*c t)^2) := by
      field_simp [(den_pos (sq_pos_of_pos ha) t).ne',add.ne']
      change a*(_+_)=(a^2*c t^2+s t^2)*_
      linear_combination -2*a*(a^2*c t^2+s t^2)*tr
    rw [eq]; exact d
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt der
    ((continuous_const.div (cden (a^2)) (fun t => (den_pos (sq_pos_of_pos ha) t).ne')).intervalIntegrable _ _)
  simp [F,s,c,ha.ne',Real.arctan_one,Real.arctan_neg] at h
  linarith only [h]

theorem normalized {x : ℝ} (hx : 0<x) :
    Real.sqrt x*remainder (fun _ => 1) x=1 := by
  have ha := Real.sqrt_pos.mpr hx
  have h := base_integral ha
  rw [Real.sq_sqrt hx.le] at h
  simp only [remainder,mean]
  rw [mul_left_comm,←intervalIntegral.integral_const_mul]
  simp_rw [mul_one_div]
  rw [h]; field_simp

/-- The interpolant and its normalized nonnegative remainder, with no
restriction on the number of nodes or their multiplicities. -/
theorem error_formula (rs : List ℝ) (p : ∀ r∈rs, 0<r) {x : ℝ} (hx : 0<x) :
    1-Real.sqrt x*(interpolant rs (fun _ => 1)).eval x =
      (nodes rs).eval x*(Real.sqrt x*remainder (kernel rs) x) ∧
      0≤Real.sqrt x*remainder (kernel rs) x ∧ Real.sqrt x*remainder (kernel rs) x≤1 := by
  have h := representation rs p (fun _ => 1) continuous_const hx
  simp only [one_mul] at h
  have one := normalized hx
  have cg : Continuous (fun t => kernel rs t/den x t) := (kernel_cont rs p).div (cden x) (fun t => (den_pos hx t).ne')
  have c1 : Continuous (fun t => 1/den x t) := continuous_const.div (cden x) (fun t => (den_pos hx t).ne')
  have lo := mean_mono (f:=fun _ => 0) continuous_const cg (fun t => div_nonneg (kernel_bounds rs p t).1 (den_pos hx t).le)
  have hi := mean_mono cg c1 (fun t => div_le_div_of_nonneg_right (kernel_bounds rs p t).2 (den_pos hx t).le)
  have z : mean (fun _ => 0)=0 := by simp [mean]
  rw [z] at lo
  refine ⟨?_,mul_nonneg (Real.sqrt_nonneg _) lo,?_⟩
  · linear_combination Real.sqrt x*h + one.symm
  · rw [←one]; exact mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)

theorem feasible (rs : List ℝ) (p : ∀ r∈rs, 0<r) (bw : ∀ y∈Icc (0:ℝ) 1, (nodes rs).eval y∈Icc (0:ℝ) 2)
    (z : ℝ) (hz : |z|≤1) : |z*(interpolant rs (fun _ => 1)).eval (z^2)|≤1 := by
  by_cases zero : z=0
  · simp [zero]
  have pos := sq_pos_of_ne_zero zero
  obtain ⟨eq',lo,hi⟩ := error_formula rs p pos
  rw [Real.sqrt_sq_eq_abs] at eq' lo hi
  have bound := bw (z^2) ⟨pos.le,by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg z) hz 2⟩
  have low := mul_nonneg bound.1 lo
  have high := mul_le_mul bound.2 hi lo (by norm_num : (0:ℝ)≤2)
  rw [abs_mul,←abs_abs z,←abs_mul]
  exact abs_le.mpr ⟨by linarith only [eq',high],by linarith only [eq',low]⟩

end
end MO136061.Stieltjes

end

section

/-! The reference interpolation nodes and a feasible polynomial saturating their orbits. -/

open Set Polynomial Real MO136061.Stieltjes

namespace MO136061.ReferenceKernel
noncomputable section

def angles (m k : ℕ) : ℝ := ((k:ℝ)+1)*Real.pi/((m:ℝ)+1)
def rs (m : ℕ) : List ℝ := ((Chebyshev.U ℝ m).roots.toList).map (fun c => 1-c^2)
def H (m : ℕ) := interpolant (rs m) (fun _ => 1)

private theorem angles_inside {k m : ℕ} (h : k<m) :
    angles m k∈Ioo (0:ℝ) Real.pi := by
  refine ⟨by unfold angles; positivity,?_⟩
  unfold angles; apply (div_lt_iff₀ (by positivity : 0<(m:ℝ)+1)).mpr
  have le : (k:ℝ)<m := by exact_mod_cast h
  nlinarith only [mul_pos (sub_pos.mpr le) Real.pi_pos]

private theorem members (m : ℕ) {c : ℝ} :
    c∈(Chebyshev.U ℝ m).roots.toList ↔ ∃ k<m, Real.cos (angles m k)=c := by
  simp [Multiset.mem_toList,Chebyshev.roots_U_real,angles]

theorem positive (m : ℕ) : ∀ r∈rs m, 0<r := by
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  obtain ⟨k,hk,rfl⟩ := (members m).mp hc
  have h := angles_inside hk
  have p := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  nlinarith only [sq_pos_of_pos p,Real.sin_sq_add_cos_sq (angles m k)]

private theorem split (m : ℕ) : (Chebyshev.U ℝ m).Splits := by
  apply splits_iff_card_roots.mpr
  rw [Chebyshev.roots_U_real,Chebyshev.natDegree_U_natCast,←Finset.card_def,
    Finset.card_image_of_injOn,Finset.card_range]
  exact (Finset.range m).nodup_map_iff_injOn.mp (Chebyshev.roots_U_real_nodup m)

theorem length (m : ℕ) : (rs m).length=m := by
  simp [rs,←(split m).natDegree_eq_card_roots,Chebyshev.natDegree_U_natCast]

private def prod (roots : List ℝ) (z : ℝ) := (roots.map (fun q => z-q)).prod

private theorem products (roots : List ℝ) (a : ℝ) (hn : ∀ q∈roots, 1-q^2≠0) :
    prod roots 1*prod roots (-1)*(nodes (roots.map (fun q => 1-q^2))).eval (1-a^2)=
      prod roots a*prod roots (-a) := by
  induction roots with
  | nil => simp [prod,nodes]
  | cons q qs ih =>
    have odd := hn q (by simp)
    have ind := ih (fun z hz => hn z (List.mem_cons_of_mem _ hz))
    have single : (1-q)*(-1-q)*(Stieltjes.factor (1-q^2)).eval (1-a^2)=(a-q)*(-a-q) := by
      simp only [Stieltjes.factor,eval_sub,eval_mul,eval_C,eval_X,eval_one]
      field_simp [odd]
      <;> ring
    simp only [List.map_cons,nodes,eval_mul,prod,List.prod_cons]
    dsimp only [prod] at ind
    linear_combination (1-q)*(-1-q)*(Stieltjes.factor (1-q^2)).eval (1-a^2)*ind +
      (qs.map (fun z => a-z)).prod*(qs.map (fun z => -a-z)).prod*single

private theorem eval_prod (m : ℕ) (a : ℝ) :
    (Chebyshev.U ℝ m).eval a=(Chebyshev.U ℝ m).leadingCoeff*prod (Chebyshev.U ℝ m).roots.toList a := by
  rw [(split m).eval_eq_prod_roots]
  congr 1
  conv_lhs => rw [←Multiset.coe_toList (Chebyshev.U ℝ m).roots]
  rfl

theorem nodal_identity (m : ℕ) (a : ℝ) :
    (((m:ℝ)+1)^2)*(nodes (rs m)).eval (1-a^2)=(Chebyshev.U ℝ m).eval a^2 := by
  let U := Chebyshev.U ℝ m
  let c := U.leadingCoeff
  let r := U.roots.toList
  have h := products r a (fun q hq => (positive m _ (List.mem_map.mpr ⟨q,hq,rfl⟩)).ne')
  change prod r 1*prod r (-1)*(nodes (rs m)).eval (1-a^2)=prod r a*prod r (-a) at h
  have eq : U.eval 1*U.eval (-1)*(nodes (rs m)).eval (1-a^2)=U.eval a*U.eval (-a) := by
    change (Chebyshev.U ℝ m).eval 1*(Chebyshev.U ℝ m).eval (-1)*_= (Chebyshev.U ℝ m).eval a*(Chebyshev.U ℝ m).eval (-a)
    simp_rw [eval_prod]
    change c*prod r 1*(c*prod r (-1))*_=c*prod r a*(c*prod r (-a))
    linear_combination c^2*h
  dsimp only [U] at eq
  rw [Chebyshev.U_eval_neg,Chebyshev.U_eval_neg,Chebyshev.U_eval_one,Int.cast_natCast] at eq
  generalize sdef : ((Int.negOnePow (m:ℤ):ℤ):ℝ)=s at eq
  have nz : s≠0 := by rw [←sdef,Int.cast_negOnePow_natCast]; exact pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ nz
  linear_combination eq

private theorem sin_bound (n : ℕ) (t : ℝ) : |Real.sin ((n:ℝ)*t)|≤n*|Real.sin t| := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have a := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos t,Real.cos_le_one t⟩)
      (abs_nonneg (Real.sin ((n:ℝ)*t)))
    have b := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_cos ((n:ℝ)*t),Real.cos_le_one _⟩)
      (abs_nonneg (Real.sin t))
    linarith only [a,b,ih]

private theorem U_bound (m : ℕ) {a : ℝ} (lo : -1≤a) (hi : a≤1) :
    |(Chebyshev.U ℝ m).eval a|≤(m:ℝ)+1 := by
  let t := Real.arccos a
  have eq : Real.cos t=a := Real.cos_arccos lo hi
  have h := Chebyshev.U_real_cos t (m:ℤ)
  rw [eq,Int.cast_natCast] at h
  by_cases nz : Real.sin t=0
  · have tr := Real.sin_sq_add_cos_sq t
    rw [nz,eq] at tr
    have alt : a=1 ∨ a= -1 := by
      have fac : (a-1)*(a+1)=0 := by nlinarith only [tr]
      rcases mul_eq_zero.mp fac with h|h <;> first | exact Or.inl (by linarith only [h]) | exact Or.inr (by linarith only [h])
    rcases alt with rfl|rfl <;> simp [Chebyshev.U_eval_one,Chebyshev.U_eval_neg_one,abs_mul,
      Int.cast_negOnePow_natCast,abs_pow,abs_of_nonneg (by positivity : 0≤(m:ℝ)+1)]
  · have e := sin_bound (m+1) t
    rw [Nat.cast_succ,←h,abs_mul] at e
    exact le_of_mul_le_mul_right e (abs_pos.mpr nz)

theorem nodal_bounds (m : ℕ) {y : ℝ} (hy : y∈Icc (0:ℝ) 1) :
    (nodes (rs m)).eval y∈Icc (0:ℝ) 1 := by
  let a := Real.sqrt (1-y)
  have ha : a^2=1-y := Real.sq_sqrt (sub_nonneg.mpr hy.2)
  have pos : 0<((m:ℝ)+1)^2 := by positivity
  have h := nodal_identity m a
  rw [show 1-a^2=y by linarith only [ha]] at h
  have le := U_bound m (a:=a) (by linarith only [Real.sqrt_nonneg (1-y)]) (by
    have : 0≤a := Real.sqrt_nonneg _
    nlinarith only [ha,hy.1,this,sq_nonneg (a-1)])
  refine ⟨nonneg_of_mul_nonneg_right (h.trans_ge (sq_nonneg _) |>.ge) pos,?_⟩
  apply le_of_mul_le_mul_left (a:=((m:ℝ)+1)^2) _ pos
  rw [h,mul_one,←sq_abs ((Chebyshev.U ℝ m).eval a)]
  exact pow_le_pow_left₀ (abs_nonneg _) le 2

theorem degree_H (m : ℕ) : (H m).natDegree≤m-1 := by
  simpa only [H,length] using Stieltjes.degree (rs m) (fun _ => 1)

theorem feasible (m : ℕ) (z : ℝ) (hz : |z|≤1) : |z*(H m).eval (z^2)|≤1 :=
  Stieltjes.feasible (rs m) (positive m)
    (fun _ hy => ⟨(nodal_bounds m hy).1,(nodal_bounds m hy).2.trans (by norm_num)⟩) z hz

private theorem zero_at (r : List ℝ) (p : ∀ a∈r, 0<a) {x : ℝ} (hx : x∈r) :
    (nodes r).eval x=0 := by
  induction r with
  | nil => contradiction
  | cons a r ih =>
    rcases List.mem_cons.mp hx with h|h
    · subst x; simp [nodes,Stieltjes.factor,ne_of_gt (p a (by simp))]
    · simp only [nodes,eval_mul,ih (fun y hy => p y (List.mem_cons_of_mem _ hy)) h,mul_zero]

theorem contact {m k : ℕ} (hk : k<m) :
    Real.sin (angles m k)*(H m).eval (Real.sin (angles m k)^2)=1 := by
  let t := angles m k
  have tr := Real.sin_sq_add_cos_sq t
  have cm : Real.cos t∈(Chebyshev.U ℝ m).roots.toList := (members m).mpr ⟨k,hk,rfl⟩
  have mem : Real.sin t^2∈rs m := List.mem_map.mpr ⟨_,cm,by linarith only [tr]⟩
  have pos := Real.sin_pos_of_pos_of_lt_pi (angles_inside hk).1 (angles_inside hk).2
  have h := (error_formula (rs m) (positive m) (sq_pos_of_pos pos)).1
  rw [Real.sqrt_sq pos.le,zero_at _ (positive m) mem,zero_mul] at h
  change Real.sin t*(interpolant (rs m) _).eval (Real.sin t^2)=1
  linarith only [h]

end
end MO136061.ReferenceKernel

end

section

/-! Identification of xP(x²) with the exact symmetric Fourier subspace. -/

open Finset Set Polynomial MO136061.Geometry MO136061.Normalized MO136061.ContactMoment

namespace MO136061.SineSpace
noncomputable section

def signal (m : ℕ) (c : ℕ → ℝ) (t : ℝ) := ∑ k ∈ range m, c k*Real.sin ((2*(k:ℝ)+1)*t)
def lift (m : ℕ) (c : ℕ → ℝ) (j : ℕ) := if j%6=3 ∧ j/6<m then c (j/6) else 0

theorem indices {m N : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2) :
    (range (N+1)).filter (fun j => j%6=3)=(range m).image (fun k => 6*k+3) := by
  ext j; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨h,e⟩; exact ⟨j/6,by omega,by omega⟩
  · rintro ⟨k,h,rfl⟩; exact ⟨by omega,by omega⟩

theorem reduce_sum {R : Type*} [AddCommMonoid R] {m N : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2)
    (f : ℕ → R) (h : ∀ j≤N, j%6≠3 → f j=0) :
    (∑ j ∈ range (N+1), f j)=∑ k ∈ range m, f (6*k+3) := by
  classical
  have restriction : (∑ j ∈ (range (N+1)).filter (fun j => j%6=3), f j) = ∑ j ∈ range (N+1), f j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases z : j%6=3 <;> simp [z,h j (by simpa using hj)]
  rw [←restriction,indices lo hi,Finset.sum_image (by intro a _ b _ e; dsimp at e; omega)]
private def seq : Polynomial.Sequence ℝ := ⟨sineQuot,sineQuot_exact_degree⟩
private def synthesis (m : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ[X] where
  toFun c := ∑ k ∈ range m, c k • sineQuot k
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum,smul_smul]

theorem expand {m : ℕ} (p : ℝ[X]) (h : p.natDegree<m) :
    ∃ c : ℕ → ℝ, ∀ t, signal m c t=Real.sin t*p.eval (Real.sin t^2) := by
  have hp : p∈degreeLT ℝ m := mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast h))
  rw [←seq.span_degreeLT (fun _ _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (seq.ne_zero _)))] at hp
  have incl : Submodule.span ℝ (seq '' Set.Iio m)≤LinearMap.range (synthesis m) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    refine ⟨fun i => if i=k then 1 else 0,?_⟩
    change (∑ i ∈ range m, (if i=k then (1:ℝ) else 0) • sineQuot i)=sineQuot k
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · simp
    · intro i _ ni; simp [ni]
  obtain ⟨c,ce⟩ := incl hp
  change (∑ k ∈ range m, c k • sineQuot k)=p at ce
  refine ⟨c,fun t => ?_⟩
  rw [←ce,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_smul,smul_eq_mul,mul_left_comm,sineQuot_eval]

theorem lift_wave {m N : ℕ} (hm : 1≤m) (hn : 6*m-3≤N) (c : ℕ → ℝ) (t : ℝ) :
    wave N 0 (lift m c) t=signal m c (3*t) := by
  let src := (range (N+1)).filter (fun j => j%6=3 ∧ j/6<m)
  have image : src=(range m).image (fun k => 6*k+3) := by
    ext j
    simp only [src,Finset.mem_filter,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨_,h,k⟩; exact ⟨j/6,k,by omega⟩
    · rintro ⟨k,h,rfl⟩; exact ⟨by omega,by omega,by omega⟩
  have eq : wave N 0 (lift m c) t=∑ j ∈ src, c (j/6)*Real.sin (j*t) := by
    simp only [wave,Pi.zero_apply,zero_mul,zero_add,src,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _; by_cases h : j%6=3 ∧ j/6<m <;> simp [lift,h]
  rw [eq,image,Finset.sum_image (by intro a _ b _ e; dsimp at e; omega)]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (6*k+3)/6=k by omega]
  congr 2; push_cast; ring

theorem lift_selected (m N : ℕ) (hn : 6*m-3≤N) (c : ℕ → ℝ) :
    SymmetricOptimizer.select N (lift m c)=lift m c := by
  funext j
  by_cases h : j%6=3 ∧ j/6<m
  · have S : j≤N ∧ 3∣j := ⟨by omega,by omega⟩
    simp [SymmetricOptimizer.select,S]
  · simp [lift,h,SymmetricOptimizer.select]

theorem lift_ball {m N : ℕ} (hm : 1≤m) (hn : 6*m-3≤N) (c : ℕ → ℝ)
    (bounded : ∀ t, |signal m c t|≤1) : Ball N 0 (lift m c) := by
  refine ⟨⟨rfl,by simp [lift],rfl,by simp [lift],?_⟩,?_⟩
  · intro j _ _ even
    have ne : j%6≠3 := by obtain ⟨k,hk⟩ := even; omega
    simp [lift,ne]
  · intro t; rw [lift_wave hm hn]; exact bounded _

/-- A feasible Fourier comparator whose contacts saturate all the
nonzero half-grid angles, for every positive m. -/
theorem reference (m : ℕ) (hm : 1≤m) :
    ∃ c : ℕ → ℝ, (∀ t, |signal m c t|≤1) ∧
      (∀ k<m, signal m c (ReferenceKernel.angles m k)=1) ∧
      ∀ N, 6*m-3≤N → Ball N 0 (lift m c) ∧ SymmetricOptimizer.select N (lift m c)=lift m c := by
  obtain ⟨c,ce⟩ := expand (m:=m) (ReferenceKernel.H m) ((ReferenceKernel.degree_H m).trans_lt (by omega))
  have bounded (t : ℝ) : |signal m c t|≤1 := by
    rw [ce]; exact ReferenceKernel.feasible m _ (abs_le.mpr ⟨Real.neg_one_le_sin t,Real.sin_le_one t⟩)
  exact ⟨c,bounded,fun k hk => (ce _).trans (ReferenceKernel.contact hk),
    fun N hn => ⟨lift_ball hm hn c bounded,lift_selected m N hn c⟩⟩

end
end MO136061.SineSpace

end

section

/-! The exact contact equations give a kernel direction of the full-space sampled form. -/

open Finset MO136061.IntervalForms MO136061.IntervalForms.Expr MO136061.Normalized MO136061.Geometry
open MO136061.FiniteContact MO136061.Quadrature MO136061.SineSpace MO136061.CertifiedGram
namespace MO136061.ContactRows
noncomputable section

def point (m : ℕ) (ρ : ℕ → ℝ) (k : ℕ) := value ρ (ContactSystem.node m k)
def mass (m : ℕ) (ρ : ℕ → ℝ) (k : ℕ) := value ρ (ContactSystem.mass m k)
def angle (m : ℕ) (ρ : ℕ → ℝ) (k : ℕ) := Real.arccos (point m ρ k)/3
def degree (j : ℕ) := 6*j+3
def atoms (m : ℕ) := range (ContactSystem.count m)

theorem cos_point {m : ℕ} {ρ : ℕ → ℝ} {k : ℕ} (b : |point m ρ k|≤1) :
    Real.cos (3*angle m ρ k)=point m ρ k := by
  rw [show 3*angle m ρ k=Real.arccos (point m ρ k) by unfold angle; ring]
  exact Real.cos_arccos (abs_le.mp b).1 (abs_le.mp b).2

theorem scale (j : ℕ) (a : ℝ) : (ContactSystem.mult j:ℝ)*(3*a)=(degree j:ℝ)*a := by
  unfold degree ContactSystem.mult; push_cast; ring

structure Rule (m : ℕ) (ρ : ℕ → ℝ) : Prop where
  values : ∀ k∈atoms m,∑ j ∈ range m,ρ j*Real.cos ((degree j:ℝ)*angle m ρ k)=1
  slopes : ∀ k∈atoms m,∑ j ∈ range m,ρ j*((degree j:ℝ)*Real.sin ((degree j:ℝ)*angle m ρ k))=0
  weights : ∀ j<m,weight (degree j)*ρ j=
    ∑ k ∈ atoms m,mass m ρ k*Real.cos ((degree j:ℝ)*angle m ρ k)

theorem of_equations {m : ℕ} {ρ : ℕ → ℝ} (bounds : ∀ k∈atoms m,|point m ρ k|≤1)
    (eq : ∀ i : Fin (2*m),value ρ (ContactSystem.equation m i)=0) : Rule m ρ := by
  open ContactSystem in
  have lim : ContactSystem.count m≤m := by unfold ContactSystem.count; omega
  have first (k : ℕ) (hk : k∈atoms m) (j : ℕ) :
      value ρ (ContactSystem.jet (ContactSystem.node m k) (ContactSystem.mult j)).1=
        Real.cos ((degree j:ℝ)*angle m ρ k) := by
    rw [←scale]; exact (ContactSystem.trig ρ _ _ (cos_point (bounds k hk)).symm _).1
  have second (k : ℕ) (hk : k∈atoms m) (j : ℕ) :
      3*value ρ (ContactSystem.jet (ContactSystem.node m k) (ContactSystem.mult j)).2*Real.sin (3*angle m ρ k)=
        (degree j:ℝ)*Real.sin ((degree j:ℝ)*angle m ρ k) := by
    have h := (ContactSystem.trig ρ _ _ (cos_point (bounds k hk)).symm (ContactSystem.mult j)).2
    rw [scale] at h
    have p : (degree j:ℝ)=3*(ContactSystem.mult j:ℝ) := by unfold degree ContactSystem.mult; push_cast; ring
    linear_combination 3*h - Real.sin ((degree j:ℝ)*angle m ρ k)*p
  constructor
  · intro k hk
    have h : k<ContactSystem.count m := mem_range.mp hk
    have root := eq ⟨k,by omega⟩
    simp only [ContactSystem.equation,if_pos h,value_sub,value_1,ContactSystem.profile,ContactSystem.terms,
      value_mul,value_var,first k hk] at root
    linarith only [root]
  · intro k hk
    have h : k<ContactSystem.count m := mem_range.mp hk
    by_cases endpt : k<m%2
    · have p : point m ρ k=1 := by simp [point,ContactSystem.node,endpt]
      simp [angle,p]
    have index : ContactSystem.count m+(k-m%2)<m := by unfold ContactSystem.count at *; omega
    have ge : ¬ContactSystem.count m+(k-m%2)<ContactSystem.count m := by omega
    have root := eq ⟨ContactSystem.count m+(k-m%2),by omega⟩
    have mnode : ContactSystem.node m k=ContactSystem.xvar m (k-m%2) := by simp [ContactSystem.node,endpt]
    simp only [ContactSystem.equation,if_neg ge,if_pos index,Nat.add_sub_cancel_left,←mnode,
      ContactSystem.slope,ContactSystem.terms,value_mul,value_var] at root
    have id : (∑ j ∈ range m,ρ j*((degree j:ℝ)*Real.sin ((degree j:ℝ)*angle m ρ k)))=
        (3*Real.sin (3*angle m ρ k)) * ∑ j ∈ range m,
          ρ j*value ρ (ContactSystem.jet (ContactSystem.node m k) (ContactSystem.mult j)).2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [←second k hk j]; ring
    rw [id,root,mul_zero]
  · intro j hj
    have hi : ¬(m+j)<ContactSystem.count m := by omega
    have root := eq ⟨m+j,by omega⟩
    simp only [ContactSystem.equation,if_neg hi,if_neg (show ¬m+j<m by omega),Nat.add_sub_cancel_left,
      value_sub,value_mul,value_num,value_var,ContactSystem.terms] at root
    have id : (ContactSystem.wt j:ℝ)=weight (degree j) := by
      unfold ContactSystem.wt weight degree ContactSystem.mult; push_cast; ring
    rw [id] at root
    rw [sub_eq_zero] at root
    rw [root]; apply Finset.sum_congr rfl; intro k hk
    exact congrArg (mass m ρ k*·) (first k hk j)

theorem lift_mode {m j : ℕ} (h : j<m) (ρ : ℕ → ℝ) : lift m ρ (degree j)=ρ j := by
  simp [lift,degree,show (6*j+3)%6=3 by omega,show (6*j+3)/6=j by omega,h]

theorem indexed_lift {k m : ℕ} (lo : 6*m-3≤2*k+1) (ρ : ℕ → ℝ)
    (f : ℕ → ℝ → ℝ) (zero : ∀ j,f j 0=0) :
    (∑ i ∈ range k,f (freq i) (lift m ρ (freq i)))=∑ j ∈ range m,f (degree j) (ρ j) := by
  let src := (range m).image (fun j => 3*j)
  have sub : src⊆range k := by
    intro i hi; obtain ⟨j,h,rfl⟩ := mem_image.mp hi
    have := mem_range.mp h; exact mem_range.mpr (by omega)
  rw [←Finset.sum_subset sub (f:=fun i => f (freq i) (lift m ρ (freq i))) (by
    intro i _ out
    have diff : ¬(freq i%6=3 ∧ freq i/6<m) := by
      rintro ⟨a,b⟩; apply out
      exact mem_image.mpr ⟨freq i/6,mem_range.mpr b,by unfold freq at *; omega⟩
    rw [lift,if_neg diff,zero])]
  dsimp [src]; rw [Finset.sum_image (by intro a _ b _ e; dsimp at e; omega)]
  apply Finset.sum_congr rfl; intro j hj
  rw [show freq (3*j)=degree j by unfold freq degree; omega,lift_mode (mem_range.mp hj)]

theorem feasible {N m : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2) (ρ : ℕ → ℝ)
    (b : ∀ t, |∑ j ∈ range m,ρ j*Real.cos ((ContactSystem.mult j:ℝ)*t)|≤1) : Ball N (lift m ρ) 0 := by
  refine ⟨⟨by simp [lift],rfl,by simp [lift],rfl,?_⟩,?_⟩
  · intro j _ _ even
    have out : j%6≠3 := by obtain ⟨k,hk⟩ := even; omega
    simp [lift,out]
  · intro t; simp only [wave,Pi.zero_apply,zero_mul,add_zero]
    rw [SineSpace.reduce_sum lo hi _ (fun j _ hn => by simp [lift,hn])]
    apply (abs_le.mpr (abs_le.mp (b (3*t)))).trans_eq' ?_
    congr 1; apply Finset.sum_congr rfl; intro j hj
    rw [←show degree j=6*j+3 from rfl,lift_mode (mem_range.mp hj),scale]

theorem sharp {N m : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2) {ρ : ℕ → ℝ} (rule : Rule m ρ) :
    score N (lift m ρ) 0=∑ k ∈ atoms m,mass m ρ k := by
  simp only [score,Pi.zero_apply,zero_pow (by decide : 2≠0),add_zero]
  rw [SineSpace.reduce_sum lo hi _ (fun j _ hn => by simp [lift,hn])]
  calc ∑ j ∈ range m, weight (6*j+3)*lift m ρ (6*j+3)^2 =
      ∑ j ∈ range m,∑ k ∈ atoms m,mass m ρ k*(ρ j*Real.cos ((degree j:ℝ)*angle m ρ k)) := by
        apply Finset.sum_congr rfl; intro j hj
        change weight (degree j)*lift m ρ (degree j)^2=_
        rw [lift_mode (mem_range.mp hj),pow_two,←mul_assoc,rule.weights j (mem_range.mp hj),Finset.sum_mul]
        apply Finset.sum_congr rfl; intro l _; ring
    _ = _ := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k hk
      rw [←Finset.mul_sum,rule.values k hk,mul_one]

def sampleBlock (m n : ℕ) (ρ : ℕ → ℝ) (s : Bool) (i j : ℕ) :=
  (∑ k ∈ atoms m,mass m ρ k*block (angle m ρ k) n (if s then 1 else -1) (freq i) (freq j))-
    (if i=j then weight (freq i) else 0)

private theorem sym_moment (t : ℝ) (u v : ℤ) : moment t (u-v)=moment t (v-u) := by
  have rev (k : ℤ) : moment t (-k)=moment t k := by simp only [moment,dvd_neg,Int.cast_neg,neg_mul,Real.cos_neg]
  rw [show v-u= -(u-v) by ring,rev]

theorem symmetric (m n : ℕ) (ρ : ℕ → ℝ) (s : Bool) (i j : ℕ) :
    sampleBlock m n ρ s i j=sampleBlock m n ρ s j i := by
  unfold sampleBlock
  have e (k : ℕ) : block (angle m ρ k) n (if s then 1 else -1) (freq i) (freq j)=
      block (angle m ρ k) n (if s then 1 else -1) (freq j) (freq i) := by
    unfold block; rw [sym_moment _ (freq i) (freq j),add_comm (freq i:ℤ) (freq j),mul_comm (freq i:ℝ) (freq j)]
  simp_rw [e]
  by_cases h : i=j
  · subst j; rfl
  · rw [if_neg h,if_neg (Ne.symm h)]

end
end MO136061.ContactRows

end

section

/-! A strict finite-dimensional contact certificate implies geometric reflection symmetry. -/

open Finset MO136061.Normalized MO136061.Geometry MO136061.SineSpace MO136061.FourierBall
open MO136061.ContactRows MO136061.FiniteContact MO136061.CertifiedGram MO136061.Quadrature
open MO136061.SmallDegrees
namespace MO136061.ContactOptimum
noncomputable section

theorem on_axis {m : ℕ} {ρ : ℕ → ℝ} (r : Rule m ρ) {l : ℕ} (hl : l∈atoms m) (n p : ℕ) :
    ∑ j ∈ range m,block (angle m ρ l) n 1 (degree p) (degree j)*ρ j=Real.cos ((degree p:ℝ)*angle m ρ l) := by
  let a := angle m ρ l
  let u := (degree p:ℝ)*a
  have each (j : ℕ) : block a n 1 (degree p) (degree j)*ρ j=
      Real.cos u*(ρ j*Real.cos ((degree j:ℝ)*a))+
      (((degree p:ℝ)/(n:ℝ)^2)*Real.sin u)*(ρ j*((degree j:ℝ)*Real.sin ((degree j:ℝ)*a))) := by
    have dif : (6:ℤ)∣(degree p:ℤ)-degree j := by unfold degree; push_cast; omega
    have sum : (6:ℤ)∣(degree p:ℤ)+degree j := by unfold degree; push_cast; omega
    simp only [block,moment,if_pos dif,if_pos sum,Int.cast_sub,Int.cast_add,Int.cast_natCast,
      sub_mul,add_mul,Real.cos_sub,Real.cos_add,u]; ring
  change (∑ j ∈ range m,block a n 1 (degree p) (degree j)*ρ j)=Real.cos u
  simp_rw [each]; rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,r.values l hl,r.slopes l hl]; ring

theorem off_axis (n i j : ℕ) (h : i%3≠0) (a : ℝ) : block a n 1 (freq i) (degree j)=0 := by
  have dif : ¬(6:ℤ)∣(freq i:ℤ)-degree j := by unfold freq degree; push_cast; omega
  have sum : ¬(6:ℤ)∣(freq i:ℤ)+degree j := by unfold freq degree; push_cast; omega
  simp [block,moment,dif,sum]

theorem kernel {k m : ℕ} (lo : 6*m-3≤2*k+1) (hi : 2*k+1≤6*m+2)
    {ρ : ℕ → ℝ} (r : Rule m ρ) {i : ℕ} (ii : i<k) :
    ∑ j ∈ range k,sampleBlock m (2*k+1) ρ true i j*lift m ρ (freq j)=0 := by
  let n := 2*k+1
  have id : (∑ j ∈ range k,sampleBlock m n ρ true i j*lift m ρ (freq j))=
      (∑ l ∈ atoms m,mass m ρ l * ∑ j ∈ range m,block (angle m ρ l) n 1 (freq i) (degree j)*ρ j)-
      weight (freq i)*lift m ρ (freq i) := by
    simp only [sampleBlock,if_true,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul]
    rw [Finset.sum_eq_single_of_mem i (mem_range.mpr ii) (f:=fun j =>
      if i=j then weight (freq i)*lift m ρ (freq j) else 0) (by intro j _ ne; simp [ne.symm])]
    simp only [if_true,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro l _
    congr 1
    exact indexed_lift lo ρ (fun j z => block (angle m ρ l) n 1 (freq i) j*z) (by simp)
  change (∑ j ∈ range k,sampleBlock m n ρ true i j*lift m ρ (freq j))=0
  rw [id]
  by_cases mul : i%3=0
  · let p := i/3
    have le : p<m := by dsimp [p]; omega
    have mode : freq i=degree p := by unfold freq degree; dsimp [p]; omega
    rw [mode,lift_mode le]
    have eq (l : ℕ) (hl : l∈atoms m) := on_axis r hl n p
    rw [Finset.sum_congr rfl (fun l hl => congrArg (mass m ρ l*·) (eq l hl)),r.weights p le,sub_self]
  · have none : freq i%6≠3 := by unfold freq; omega
    simp [off_axis n i _ mul,lift,none]

theorem form_block {m k : ℕ} (ρ : ℕ → ℝ) (s : Bool) (x : ℕ → ℝ) :
    form k (sampleBlock m (2*k+1) ρ s) x=
      (∑ l ∈ atoms m,mass m ρ l*form k (fun i j => block (angle m ρ l) (2*k+1) (if s then 1 else -1) (freq i) (freq j)) x)-
        ∑ i ∈ range k,weight (freq i)*x i^2 := by
  let F := fun l i j => block (angle m ρ l) (2*k+1) (if s then 1 else -1) (freq i) (freq j)
  let D := fun i j => if i=j then weight (freq i) else 0
  change (∑ i ∈ range k,∑ j ∈ range k,((∑ l ∈ atoms m,mass m ρ l*F l i j)-D i j)*x i*x j)=_
  simp only [sub_mul,Finset.sum_sub_distrib]
  have diag (i : ℕ) (hi : i∈range k) : (∑ j ∈ range k,D i j*x i*x j)=weight (freq i)*x i^2 := by simp [D,ite_mul,hi,pow_two,mul_assoc]
  rw [Finset.sum_congr rfl diag]
  congr 1
  simp only [form,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm (s:=atoms m) (t:=range k)]
  apply Finset.sum_congr rfl; intro i hi
  exact Finset.sum_comm

theorem upper {m k : ℕ} {ρ a b : ℕ → ℝ} (pos : ∀ l∈atoms m,0≤mass m ρ l) (ball : Ball (2*k+1) a b)
    (best : (∑ l ∈ atoms m,mass m ρ l)≤score (2*k+1) a b) :
    form k (sampleBlock m (2*k+1) ρ true) (a ∘ freq)+form k (sampleBlock m (2*k+1) ρ false) (b ∘ freq)≤0 := by
  have each (l : ℕ) (hl : l∈atoms m) := mul_le_mul_of_nonneg_left (sampled ball (angle m ρ l)) (pos l hl)
  have t := Finset.sum_le_sum each
  simp only [mul_add,mul_one,Finset.sum_add_distrib] at t
  have en := energy ball.1; simp_rw [mul_add] at en; rw [Finset.sum_add_distrib] at en
  rw [form_block,form_block]
  simp only [Bool.false_eq_true,if_false,if_true,Function.comp_apply]
  linarith only [t,best,en]

def Strict (m k : ℕ) (ρ : ℕ → ℝ) := ∀ (s : Bool) (x : ℕ → ℝ),
  0≤form k (fun i j => sampleBlock m (2*(k+1)+1) ρ s (i+1) (j+1)) x ∧
  (form k (fun i j => sampleBlock m (2*(k+1)+1) ρ s (i+1) (j+1)) x=0 → ∀ i<k,x i=0)

theorem analytic {m k : ℕ} (lo : 6*m-3≤2*(k+1)+1) (hi : 2*(k+1)+1≤6*m+2) {ρ a b : ℕ → ℝ}
    (rule : Rule m ρ) (nonzero : ρ 0≠0) (masspos : ∀ l∈atoms m,0≤mass m ρ l) (strict : Strict m k ρ)
    (ball : Ball (2*(k+1)+1) a b) (ori : b 3=0) (best : (∑ l ∈ atoms m,mass m ρ l)≤score (2*(k+1)+1) a b) :
    ∀ j≤2*(k+1)+1,b j=0 := by
  let n := 2*(k+1)+1
  have n0 : lift m ρ (freq 0)≠0 := by simpa [freq,lift,show 0<m by omega] using nonzero
  have z := from_restricted (n:=k) (sampleBlock m n ρ true) (sampleBlock m n ρ false) (lift m ρ ∘ freq) (a ∘ freq) (b ∘ freq)
    n0 ori (fun i _ j _ => symmetric ..) (fun _ hj => kernel lo hi rule hj) (fun x => (strict true x).1)
    (strict false (fun i => b (freq (i+1)))).1 (strict false (fun i => b (freq (i+1)))).2 (upper masspos ball best)
  intro j hj
  by_cases zero : j=0
  · simpa [zero] using ball.1.2.1
  by_cases one : j=1
  · simpa [one] using ball.1.2.2.2.1
  by_cases even : Even j
  · exact (ball.1.2.2.2.2 j hj (by omega) even).2
  rw [Nat.even_iff] at even
  have rep : freq ((j-3)/2)=j := by unfold freq; omega
  have result := z ((j-3)/2) (by omega)
  simpa only [Function.comp_apply,rep] using result

theorem phase {m k N : ℕ} (lo : 6*m-3≤2*(k+1)+1) (hi : 2*(k+1)+1≤6*m+2) (low : 6*m-3≤N) (high : N≤2*(k+1)+2)
    {ρ a b : ℕ → ℝ} (rule : Rule m ρ) (nonzero : ρ 0≠0) (masspos : ∀ l∈atoms m,0≤mass m ρ l)
    (feas : ∀ t,|∑ j ∈ range m,ρ j*Real.cos ((ContactSystem.mult j:ℝ)*t)|≤1)
    (strict : Strict m k ρ) (ball : Ball N a b) (maximal : Maximal N a b) : Phased N a b := by
  obtain ⟨φ,_,z⟩ := orient a b
  let n := 2*(k+1)+1
  let A := pad N (cosine φ a b)
  let B := pad N (sine φ a b)
  have big : Ball (n+1) A B := padded_ball high (rotated_ball ball φ)
  have even : Even (n+1) := ⟨k+2,by dsimp [n]; omega⟩
  obtain ⟨a0,b0⟩ := big.1.2.2.2.2 (n+1) le_rfl (by omega) even
  have w (t : ℝ) : wave (n+1) A B t=wave n A B t := by
    unfold wave; rw [Finset.sum_range_succ]; simp [a0,b0]
  have left : Ball n A B := ⟨⟨big.1.1,big.1.2.1,big.1.2.2.1,big.1.2.2.2.1,
    fun j h => big.1.2.2.2.2 j (by omega)⟩,fun t => w t ▸ big.2 t⟩
  have energy : score (n+1) A B=score n A B := by unfold score; rw [Finset.sum_range_succ]; simp [a0,b0]
  have exact_score : score (n+1) A B=score N a b := (padded_score high _ _).trans (rotate_score ..)
  have top : (∑ l ∈ atoms m,mass m ρ l)≤score N a b := by
    have endN : N≤6*m+2 := by omega
    rw [←sharp low endN rule]; exact maximal _ _ (feasible low endN ρ feas)
  rw [←exact_score,energy] at top
  have three : B 3=0 := by
    by_cases h : 3≤N
    · simp [B,pad,h,z]
    · simp [B,pad,h]
  have all := analytic lo hi rule nonzero masspos strict left three top
  refine ⟨φ,fun j hj => ?_⟩
  have le : j≤N := by simpa using hj
  have van : B j=0 := by
    by_cases h : j≤n
    · exact all j h
    · have id : j=n+1 := by dsimp [n] at *; omega
      simpa [id] using b0
  simpa [B,pad,le,sine,sub_eq_zero] using van

end
end MO136061.ContactOptimum

end

section

/-! The individual contact losses control the extra value term in the near-optimal matrix test. -/

open Finset
namespace MO136061.ContactDeficit
noncomputable section

def penalty (p : ℝ) := p^2/(1-2*p)

theorem variance {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (pos : ∀ i∈s,0<p i ∧ p i<1/2) (one : ∑ i ∈ s,p i=1) (upper : ∀ i∈s,q i≤1) :
    let x := ∑ i ∈ s,p i*q i
    ∑ i ∈ s,penalty (p i)*(q i-x)^2 ≤ (1+∑ i ∈ s,penalty (p i))*(1-x)^2 := by
  classical
  let x := ∑ i ∈ s,p i*q i
  let d := 1-x
  let z := fun i => 1-q i
  have zi (i : ι) (hi : i∈s) : 0≤z i := sub_nonneg.mpr (upper i hi)
  have mass : ∑ i ∈ s,p i*z i=d := by simp only [z,mul_sub,mul_one,Finset.sum_sub_distrib,one,d,x]
  have pz (i : ι) (hi : i∈s) : 0≤p i*z i := mul_nonneg (pos i hi).1.le (zi i hi)
  have coordinate (i : ι) (hi : i∈s) : p i*z i≤d := by rw [←mass]; exact Finset.single_le_sum pz hi
  have d0 : 0≤d := by rw [←mass]; exact Finset.sum_nonneg pz
  have term (i : ι) (hi : i∈s) : penalty (p i)*(q i-x)^2≤penalty (p i)*d^2+d*(p i*z i) := by
    obtain ⟨p0,pl⟩ := pos i hi
    have den : 0<1-2*p i := by linarith only [pl]
    change (p i^2/(1-2*p i))*(q i-x)^2≤(p i^2/(1-2*p i))*d^2+d*(p i*z i)
    have id : q i-x=d-z i := by dsimp only [d,z]; ring
    rw [id]
    apply le_of_mul_le_mul_left (a:=1-2*p i) _ den
    have e₁ : (1-2*p i)*(p i^2/(1-2*p i)*(d-z i)^2)=p i^2*(d-z i)^2 := by field_simp
    have e₂ : (1-2*p i)*(p i^2/(1-2*p i)*d^2+d*(p i*z i))=
        p i^2*d^2+(1-2*p i)*d*(p i*z i) := by field_simp
    rw [e₁,e₂]
    nlinarith only [mul_nonneg (pz i hi) (sub_nonneg.mpr (coordinate i hi))]
  have total := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,mass] at total
  change (∑ i ∈ s,penalty (p i)*(q i-x)^2)≤(1+∑ i ∈ s,penalty (p i))*d^2
  exact total.trans_eq (by ring)

/-- Given the matrix inequality, a sufficiently large projection forces the exact equality case. -/
theorem saturates {x xmin β γ M A V C : ℝ}
    (xminle : xmin≤x) (xle : x≤1) (βle : β<1) (βp : 0≤β) (γp : 0≤γ) (mp : 0≤M)
    (criterion : γ*M*(1-xmin)<(1-β)*(1+xmin))
    (maximal : 1≤x^2+A) (matrix : A≤β*V+γ*C)
    (bernstein : V≤1-x^2) (contacts : C≤M*(1-x)^2) : x=1 ∧ A≤0 := by
  have bound := matrix.trans (add_le_add (mul_le_mul_of_nonneg_left bernstein βp)
    (mul_le_mul_of_nonneg_left contacts γp))
  have crit : γ*M*(1-x)<(1-β)*(1+x) := by
    have g := mul_le_mul_of_nonneg_left (sub_le_sub_left xminle 1) (mul_nonneg γp mp)
    have b := mul_le_mul_of_nonneg_left (add_le_add_left xminle 1) (sub_nonneg.mpr βle.le)
    linarith only [g,b,criterion]
  have eq : x=1 := by
    by_contra z
    have str := mul_lt_mul_of_pos_right crit (sub_pos.mpr (lt_of_le_of_ne xle z))
    nlinarith only [str,maximal,bound]
  refine ⟨eq,?_⟩
  simpa only [eq,one_pow,sub_self,zero_pow (by decide : 2≠0),mul_zero,add_zero] using bound

end
end MO136061.ContactDeficit

end

section

/-! Averages on the positive contact angles and their real Fourier moments. -/

open Finset MO136061.Quadrature MO136061.FiniteContact MO136061.Geometry
namespace MO136061.PositiveOrbits
noncomputable section

def point (s : ℝ) (i : ℕ) := (if i%2=0 then s else -s)+2*shift (i/2)
def average (s : ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ i ∈ range 6, f (point s i))/6
  map_add' f g := by simp only [Pi.add_apply,Finset.sum_add_distrib]; ring
  map_smul' c f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←Finset.mul_sum]; ring

theorem double (s : ℝ) (f : ℝ → ℝ) (period : Function.Periodic f (2*Real.pi)) :
    average s f=Quadrature.average (s/2) (fun t => f (2*t)) := by
  change (∑ i ∈ range 6,f (point s i))/6=(∑ i ∈ range 6,(f (2*(s/2+shift i))+f (2*(-(s/2)+shift i))))/12
  have pair (x : ℝ) (i : ℕ) : f (x+2*shift (i+3))=f (x+2*shift i) := by
    rw [show x+2*shift (i+3)=x+2*shift i+2*Real.pi by unfold shift; push_cast; ring]; exact period _
  have a (i : ℕ) : 2*(s/2+shift i)=s+2*shift i := by ring
  have b (i : ℕ) : 2*(-(s/2)+shift i)= -s+2*shift i := by ring
  have c (i : ℕ) : point s (2*i)=s+2*shift i := by simp [point]
  have d (i : ℕ) : point s (2*i+1)= -s+2*shift i := by simp [point,show (2*i+1)%2=1 by omega,show (2*i+1)/2=i by omega]
  rw [Finset.sum_range_succ (n:=5),Finset.sum_range_succ (n:=4),Finset.sum_range_succ (n:=3)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,a,b]
  norm_num [point]
  rw [pair s 0,pair (-s) 0,pair s 1,pair (-s) 1,pair s 2,pair (-s) 2]; ring

def moment (s : ℝ) (j : ℤ) := if (3:ℤ)∣j then Real.cos ((j:ℝ)*s) else 0

theorem cosine (s : ℝ) (j : ℤ) : average s (cs j)=moment s j := by
  have per : Function.Periodic (cs j) (2*Real.pi) := by
    intro x; unfold cs; rw [mul_add,mul_comm (j:ℝ) (2*Real.pi),←zsmul_eq_mul',Real.cos_periodic.zsmul j]
  rw [double _ _ per]
  have eq : (fun t => cs j (2*t))=cs (2*j) := by funext t; unfold cs; push_cast; congr 1; ring
  rw [eq,average_cos]
  have test : (6:ℤ)∣2*j ↔ (3:ℤ)∣j := by omega
  simp only [Quadrature.moment,moment,test,Int.cast_mul,Int.cast_ofNat]
  split_ifs <;> first | rfl | (congr 1; ring)

theorem sine (s : ℝ) (j : ℤ) : average s (sn j)=0 := by
  have per : Function.Periodic (sn j) (2*Real.pi) := by
    intro x; unfold sn; rw [mul_add,mul_comm (j:ℝ) (2*Real.pi),←zsmul_eq_mul',Real.sin_periodic.zsmul j]
  rw [double _ _ per]
  have eq : (fun t => sn j (2*t))=sn (2*j) := by funext t; unfold sn; push_cast; congr 1; ring
  rw [eq,average_sin]

theorem cos_cos (s : ℝ) (i j : ℤ) :
    average s (cs i*cs j)=(moment s (i-j)+moment s (i+j))/2 := by
  have f : cs i*cs j=(1/2:ℝ) • (cs (i-j)+cs (i+j)) := by funext t; simp [cs,sub_mul,add_mul,Real.cos_sub,Real.cos_add];ring
  rw [f,map_smul,map_add,cosine,cosine]; simp; ring
theorem sin_sin (s : ℝ) (i j : ℤ) :
    average s (sn i*sn j)=(moment s (i-j)-moment s (i+j))/2 := by
  have f : sn i*sn j=(1/2:ℝ) • (cs (i-j)-cs (i+j)) := by funext t; simp [cs,sn,sub_mul,add_mul,Real.cos_sub,Real.cos_add];ring
  rw [f,map_smul,map_sub,cosine,cosine]; simp; ring
theorem sin_cos (s : ℝ) (i j : ℤ) : average s (sn i*cs j)=0 := by
  have f : sn i*cs j=(1/2:ℝ) • (sn (i+j)+sn (i-j)) := by funext t; simp [cs,sn,sub_mul,add_mul,Real.sin_sub,Real.sin_add];ring
  rw [f,map_smul,map_add,sine,sine]; simp

def signal (k : ℕ) (x y : ℕ → ℝ) := ∑ i ∈ range k,SampleGram.harmonic (freq i) (x i) (y i)

theorem trace (s : ℝ) (k : ℕ) (x y : ℕ → ℝ) :
    average s (signal k x y)=∑ i ∈ range k,moment s (freq i)*x i := by
  simp only [signal,SampleGram.harmonic,map_sum,map_add,map_smul,cosine,sine,smul_eq_mul,mul_zero,add_zero]; simp_rw [mul_comm]

private theorem harmonic (s : ℝ) (i j : ℕ) (p q u v : ℝ) :
    average s (SampleGram.harmonic (freq i) p q*SampleGram.harmonic (freq j) u v)=
      block s 0 1 (freq i) (freq j)*p*u+block s 0 (-1) (freq i) (freq j)*q*v := by
  have cross (i j : ℤ) : average s (cs i*sn j)=0 := by rw [mul_comm,sin_cos]
  have even (x : ℤ) (h : Even x) : moment s x=Quadrature.moment s x := by
    have d : (3:ℤ)∣x ↔ (6:ℤ)∣x := by obtain ⟨v,e⟩ := h; omega
    simp only [moment,Quadrature.moment,d]
  have a : Even ((freq i:ℤ)-freq j) := by exact ⟨(i:ℤ)-j,by unfold freq; push_cast; ring⟩
  have b : Even ((freq i:ℤ)+freq j) := by exact ⟨(i:ℤ)+j+3,by unfold freq; push_cast; ring⟩
  simp only [SampleGram.harmonic,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,
    cos_cos,sin_sin,sin_cos,cross,smul_eq_mul,even _ a,even _ b,block,Nat.cast_zero,zero_pow (by decide : 2≠0),div_zero]
  ring

theorem square (s : ℝ) (k : ℕ) (x y : ℕ → ℝ) :
    average s (signal k x y*signal k x y)=
    CertifiedGram.form k (fun i j => block s 0 1 (freq i) (freq j)) x+
    CertifiedGram.form k (fun i j => block s 0 (-1) (freq i) (freq j)) y := by
  unfold signal CertifiedGram.form
  rw [Finset.sum_mul]; simp only [Finset.mul_sum,map_sum,harmonic,Finset.sum_add_distrib]

theorem realizes {k : ℕ} {a b : ℕ → ℝ} (ball : Normalized.Ball (2*k+1) a b) :
    signal k (a ∘ freq) (b ∘ freq)=wave (2*k+1) a b := by
  funext t; unfold signal wave
  simp only [Finset.sum_apply,SampleGram.harmonic,cs,sn,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_natCast,Function.comp_apply]
  rw [FiniteContact.sparse ball.1 (fun j p q => p*Real.cos ((j:ℝ)*t)+q*Real.sin ((j:ℝ)*t)) (by simp),FiniteContact.indexed]

end
end MO136061.PositiveOrbits

end

section

/-! Finite Fourier projection estimates for the square-wave deficit. -/

open Set Finset MeasureTheory MO136061.Geometry MO136061.Quadrature MO136061.ContactMoment

namespace MO136061.FourierDeficit
noncomputable section

def mean (f : ℝ → ℝ) := (∫ t in 0..2*Real.pi, f t)/Real.pi
def cosine (f : ℝ → ℝ) (j : ℕ) := mean (fun t => f t*Real.cos (j*t))
def sine (f : ℝ → ℝ) (j : ℕ) := mean (fun t => f t*Real.sin (j*t))
def noConstant (a : ℕ → ℝ) (j : ℕ) := if j=0 then 0 else a j
def square (t : ℝ) : ℝ := if 0≤Real.sin (3*t) then 1 else -1
def deficit (q : ℝ → ℝ) := mean (fun t => |Real.sin (3*t)| * |square t-q t|)

theorem square_abs (t : ℝ) : |square t|=1 := by unfold square; split_ifs <;> norm_num
theorem square_meas : Measurable square := by
  unfold square
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const measurable_const

theorem bounded_integrable {f : ℝ → ℝ} (fm : Measurable f) {c : ℝ} (bound : ∀ t, |f t|≤c) :
    IntervalIntegrable f volume 0 (2*Real.pi) := by
  rw [intervalIntegrable_iff,uIoc_of_le (by positivity : (0:ℝ)≤2*Real.pi)]
  have ci : IntegrableOn (fun _ : ℝ => c) (Ioc 0 (2*Real.pi)) volume :=
    integrableOn_const (hs:=measure_Ioc_lt_top.ne)
  apply ci.mono' fm.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by simpa using bound t)

theorem continuous_wave (N : ℕ) (a b : ℕ → ℝ) : Continuous (wave N a b) :=
  continuous_iff_continuousAt.mpr fun t => (wave_deriv N a b t).continuousAt

theorem difference_bound {q : ℝ → ℝ} (qbound : ∀ t, |q t|≤1) (t : ℝ) : |square t-q t|≤2 := by
  calc
    _ ≤ |square t|+|q t| := abs_sub _ _
    _ ≤ _ := by rw [square_abs]; linarith only [qbound t]

theorem mean_wave (N : ℕ) {f : ℝ → ℝ} (fi : IntervalIntegrable f volume 0 (2*Real.pi))
    (a b : ℕ → ℝ) : mean (fun t => f t*wave N a b t) =
      ∑ j ∈ range (N+1), (a j*cosine f j+b j*sine f j) := by
  let c := fun (j : ℕ) (t : ℝ) => f t*Real.cos (j*t)
  let s := fun (j : ℕ) (t : ℝ) => f t*Real.sin (j*t)
  have ci (j : ℕ) : IntervalIntegrable (c j) volume 0 (2*Real.pi) := fi.mul_continuousOn (by fun_prop)
  have si (j : ℕ) : IntervalIntegrable (s j) volume 0 (2*Real.pi) := fi.mul_continuousOn (by fun_prop)
  have exp (t : ℝ) : f t*wave N a b t=∑ j ∈ range (N+1), (a j*c j t+b j*s j t) := by
    simp only [wave,Finset.mul_sum,c,s]
    apply Finset.sum_congr rfl; intro j _; ring
  unfold mean
  simp_rw [exp]
  rw [intervalIntegral.integral_finsetSum (f:=fun (j : ℕ) t => a j*c j t+b j*s j t)
    (fun j _ => ((ci j).const_mul _).add ((si j).const_mul _)),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_add (f:=fun t => a j*c j t) (g:=fun t => b j*s j t)
    ((ci j).const_mul _) ((si j).const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold cosine sine mean; dsimp only [c,s]; ring

theorem bessel (N : ℕ) {f : ℝ → ℝ} (fi : IntervalIntegrable f volume 0 (2*Real.pi))
    (fs : IntervalIntegrable (fun t => f t^2) volume 0 (2*Real.pi)) :
    (∑ j ∈ range (N+1), ((noConstant (cosine f) j)^2+(noConstant (sine f) j)^2))≤mean (fun t => f t^2) := by
  let a := noConstant (cosine f)
  let b := noConstant (sine f)
  let g := wave N a b
  let total := ∑ j ∈ range (N+1), (a j^2+b j^2)
  have cc := continuous_wave N a b
  have inner := mean_wave N fi a b
  have same : (∑ j ∈ range (N+1), (a j*cosine f j+b j*sine f j))=total := by
    apply Finset.sum_congr rfl
    intro j _; by_cases z : j=0 <;> simp [a,b,noConstant,z,pow_two]
  rw [same] at inner
  have pg := FourierEnergy.parseval N a b (by simp [a,noConstant]) (by simp [b,noConstant])
  change (∫ t in 0..2*Real.pi, g t^2)=Real.pi*total at pg
  have ig := (div_eq_iff Real.pi_ne_zero).mp inner
  have comp (t : ℝ) : 2*(f t*g t)≤f t^2+g t^2 := by nlinarith only [sq_nonneg (f t-g t)]
  have p := intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi)
    (f:=fun t => 2*(f t*g t)) (g:=fun t => f t^2+g t^2) ((fi.mul_continuousOn cc.continuousOn).const_mul 2)
    (fs.add ((cc.pow 2).intervalIntegrable _ _)) comp
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (f:=fun t => f t^2) (g:=fun t => g t^2)
    fs ((cc.pow 2).intervalIntegrable _ _),pg] at p
  change (∫ t in 0..2*Real.pi, f t*g t)=total*Real.pi at ig
  change total≤_/Real.pi
  apply (le_div_iff₀ Real.pi_pos).mpr
  linarith only [ig,p]

theorem square_budget (N : ℕ) {q : ℝ → ℝ} (cq : Continuous q) (bound : ∀ t, |q t|≤1) :
    let f := square-q
    (∑ j ∈ range (N+1), ((noConstant (cosine f) j)^2+(noConstant (sine f) j)^2))≤
      2*mean (fun t => |f t|) := by
  let f := square-q
  have fm : Measurable f := square_meas.sub cq.measurable
  have fb (t : ℝ) : |f t|≤2 := difference_bound bound t
  have fs (t : ℝ) : |f t^2|≤4 := by
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (fb t) 2).trans_eq (by norm_num)
  have i := bounded_integrable (fm.pow_const 2) fs
  have fab : Measurable (fun t => |f t|) := continuous_abs.measurable.comp fm
  have ab := bounded_integrable fab (fun t => (abs_abs _).le.trans (fb t))
  apply (bessel N (bounded_integrable fm fb) i).trans
  have cmp := intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi) i (ab.const_mul 2)
    (fun t => by rw [←sq_abs (f t),pow_two]; exact mul_le_mul_of_nonneg_right (fb t) (abs_nonneg _))
  rw [intervalIntegral.integral_const_mul] at cmp
  unfold mean; rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right cmp Real.pi_pos.le

end
end MO136061.FourierDeficit

end

section

/-! The sharp square-root budget for the Fourier error from the square wave. -/

open Set MeasureTheory MO136061.FourierDeficit

namespace MO136061.SquareMass
noncomputable section

theorem fold (g : ℝ → ℝ) (cg : Continuous g) :
    (∫ t in 0..2*Real.pi, g |Real.sin (3*t)|)=4*(∫ t in 0..Real.pi/2, g (Real.sin t)) := by
  let f := fun t => g |Real.sin t|
  have cf : Continuous f := cg.comp Real.continuous_sin.abs
  have per : Function.Periodic f Real.pi := by intro t; simp [f,Real.sin_add_pi]
  have periods := per.intervalIntegral_add_zsmul_eq 6 0 (cf.intervalIntegrable)
  norm_num only [zero_add,zsmul_eq_mul,Int.cast_ofNat] at periods
  have reflect : (∫ t in Real.pi/2..Real.pi, f t)=(∫ t in 0..Real.pi/2, f t) := by
    have eq (t : ℝ) : f (Real.pi-t)=f t := by simp [f]
    have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi/2) f Real.pi
    simp only [sub_zero,show Real.pi-Real.pi/2=Real.pi/2 by ring,eq] at h
    exact h.symm
  have halves := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 (Real.pi/2))
    (cf.intervalIntegrable (Real.pi/2) Real.pi)
  rw [reflect] at halves
  have first : (∫ t in 0..Real.pi/2, f t)=∫ t in 0..Real.pi/2, g (Real.sin t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by positivity)] at ht
    exact congrArg g (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])))
  change (∫ t in 0..2*Real.pi, f (3*t))=_
  rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (3:ℝ)≠0)]
  simp only [mul_zero,show 3*(2*Real.pi)=6*Real.pi by ring,smul_eq_mul,periods,←halves,first]
  ring

theorem sine_mass : mean (fun t => |Real.sin (3*t)|)=4/Real.pi := by
  have d : (∫ t in 0..Real.pi/2, Real.sin t)=1 := by simp [integral_sin]
  have h := fold (fun x => x) continuous_id
  simp only [d,mul_one] at h
  exact congrArg (·/Real.pi) h

private theorem tent {B T : ℝ} (bp : 0<B) (bt : B≤T) :
    (∫ t in 0..T, max (1-t/B) 0)=B/2 := by
  let f := fun t => max (1-t/B) 0
  have cf : Continuous f := by dsimp [f]; fun_prop
  have left : (∫ t in 0..B, f t)=B/2 := by
    have form : (∫ t in 0..B, f t)=∫ t in 0..B, (1-t/B) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le bp.le] at ht
      exact max_eq_left (sub_nonneg.mpr ((div_le_one bp).mpr ht.2))
    rw [form,intervalIntegral.integral_sub (f:=fun _ => (1:ℝ)) (g:=fun t => t/B)
      (continuous_const.intervalIntegrable _ _) ((continuous_id.div_const B).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_div,integral_id]
    simp only [smul_eq_mul,mul_one,sub_zero,zero_pow (by decide : 2≠0)]
    field_simp; ring
  have right : (∫ t in B..T, f t)=0 := by
    conv_rhs => rw [←intervalIntegral.integral_zero (a:=B) (b:=T) (E:=ℝ) (μ:=volume)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le bt] at ht
    exact max_eq_right (sub_nonpos.mpr ((one_le_div bp).mpr ht.1))
  rw [←intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 B) (cf.intervalIntegrable B T),left,right,add_zero]

theorem sublevel {h : ℝ} (hp : 0<h) (small : h≤1) :
    mean (fun t => max (1-|Real.sin (3*t)|/h) 0)≤h := by
  let B := h*(Real.pi/2)
  have bp : 0<B := mul_pos hp (by positivity)
  have bt : B≤Real.pi/2 := mul_le_of_le_one_left (by positivity) small
  have cmp := intervalIntegral.integral_mono_on (μ:=volume) (by positivity : (0:ℝ)≤Real.pi/2)
    (f:=fun t => max (1-Real.sin t/h) 0) (g:=fun t => max (1-t/B) 0)
    (((continuous_const.sub (Real.continuous_sin.div_const h)).max continuous_const).intervalIntegrable _ _)
    (((continuous_const.sub (continuous_id.div_const B)).max continuous_const).intervalIntegrable _ _)
    (fun t ht => by
      apply max_le_max_right _ (sub_le_sub_left _ _)
      have lo := div_le_div_of_nonneg_right (Real.mul_le_sin ht.1 ht.2) hp.le
      calc
        t/B = (2/Real.pi*t)/h := by dsimp [B]; field_simp
        _ ≤ _ := lo)
  rw [tent bp bt] at cmp
  unfold mean
  rw [fold (fun z => max (1-z/h) 0) ((continuous_const.sub (continuous_id.div_const h)).max continuous_const)]
  apply (div_le_iff₀ Real.pi_pos).mpr
  dsimp only [B] at cmp; linarith only [cmp]

theorem weighted_identity {q : ℝ → ℝ} (bound : ∀ t, |q t|≤1) (t : ℝ) :
    |Real.sin (3*t)| * |square t-q t|=|Real.sin (3*t)|-Real.sin (3*t)*q t := by
  unfold square
  by_cases p : 0≤Real.sin (3*t)
  · rw [if_pos p,abs_of_nonneg p,abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (bound t)).2)]; ring
  · rw [if_neg p,abs_of_neg (lt_of_not_ge p),abs_of_nonpos (by linarith only [(abs_le.mp (bound t)).1] : -1-q t≤0)]
    ring

theorem value {q : ℝ → ℝ} (cq : Continuous q) (bound : ∀ t, |q t|≤1) :
    deficit q=4/Real.pi-sine q 3 := by
  unfold deficit
  simp_rw [weighted_identity bound]
  unfold mean sine
  rw [intervalIntegral.integral_sub (f:=fun t => |Real.sin (3*t)|) (g:=fun t => Real.sin (3*t)*q t)
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs.intervalIntegrable _ _)
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul cq).intervalIntegrable _ _),sub_div]
  change mean (fun t => |Real.sin (3*t)|)-(_/Real.pi)=_
  rw [sine_mass]
  congr 2
  apply intervalIntegral.integral_congr
  intro t _; dsimp; ring

theorem square_root {q : ℝ → ℝ} (cq : Continuous q) (bound : ∀ t, |q t|≤1)
    (positive : 0<deficit q) (small : deficit q≤2) :
    mean (fun t => |square t-q t|)≤Real.sqrt (8*deficit q) := by
  let F := fun t => |square t-q t|
  let x := fun t => |Real.sin (3*t)|
  let h := Real.sqrt (deficit q/2)
  have hp : 0<h := Real.sqrt_pos.mpr (by linarith)
  have hs : h^2=deficit q/2 := Real.sq_sqrt (by linarith)
  have h1 : h≤1 := by nlinarith only [hs,small,hp,sq_nonneg (h-1)]
  let g := fun t => max (1-x t/h) 0
  have cx : Continuous x := (Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs
  have cg : Continuous g := (continuous_const.sub (cx.div_const h)).max continuous_const
  have fm : Measurable F := continuous_abs.measurable.comp (square_meas.sub cq.measurable)
  have fi := bounded_integrable fm (fun t => (abs_abs _).le.trans (difference_bound bound t))
  have fpos (t : ℝ) : 0≤F t := abs_nonneg _
  have each (t : ℝ) : F t≤(1/h)*(x t*F t)+2*g t := by
    have b := difference_bound bound t
    change F t≤2 at b
    let u := 1-x t/h
    have e : F t-(1/h)*(x t*F t) = u*F t := by dsimp [u]; ring
    change F t≤(1/h)*(x t*F t)+2*max u 0
    have m := mul_le_mul (le_max_left u 0) b (fpos t) (le_max_right u 0)
    linarith only [e,m]
  have xfi := fi.continuousOn_mul cx.continuousOn
  have p := intervalIntegral.integral_mono (μ:=volume) (f:=F) (g:=fun t => (1/h)*(x t*F t)+2*g t)
    (by positivity : (0:ℝ)≤2*Real.pi) fi
    ((xfi.const_mul (1/h)).add ((continuous_const.mul cg).intervalIntegrable _ _)) each
  rw [intervalIntegral.integral_add (f:=fun t => (1/h)*(x t*F t)) (g:=fun t => 2*g t)
    (xfi.const_mul (1/h)) ((continuous_const.mul cg).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at p
  have mass : mean F≤(1/h)*deficit q+2*mean g := by
    have v := div_le_div_of_nonneg_right p Real.pi_pos.le
    unfold mean deficit; unfold mean
    simpa only [add_div,mul_div_assoc] using v
  have gh : mean g≤h := sublevel hp h1
  have dh : (1/h)*deficit q=2*h := by field_simp; linarith only [hs]
  have sq : 8*deficit q=(4*h)^2 := by nlinarith only [hs]
  rw [sq,Real.sqrt_sq (by positivity)]
  change mean F≤4*h
  rw [dh] at mass; linarith only [mass,gh]

end
end MO136061.SquareMass

end

section

/-! Exact third coefficient and explicit loss for the reference comparator. -/

open Finset Set MeasureTheory Real MO136061.SineSpace MO136061.ReferenceKernel

namespace MO136061.ReferenceScore
noncomputable section

def grid (m k : ℕ) : ℝ := Real.pi/((m:ℝ)+1)*k
def halfstep (m : ℕ) : ℝ := Real.pi/(2*((m:ℝ)+1))

private theorem cos_moment (m i : ℕ) (hi : i<m+1) :
    (∑ k ∈ range (m+1), Real.cos (2*(i:ℝ)*grid m k))=if i=0 then (m:ℝ)+1 else 0 := by
  by_cases z : i=0
  · simp [z]
  rw [if_neg z]
  let a : ℝ := 2*i*Real.pi/((m:ℝ)+1)
  have den : (m:ℝ)+1≠0 := by positivity
  have ii : (i:ℝ)>0 := by exact_mod_cast Nat.pos_of_ne_zero z
  have lt : (i:ℝ)<(m:ℝ)+1 := by exact_mod_cast hi
  have one : a/2∈Ioo (0:ℝ) Real.pi := by
    dsimp [a]; refine ⟨by positivity,?_⟩
    field_simp; exact lt
  have integ := Real.sin_mul_sum_cos (m+1) a 0
  have arg : ((m+1:ℕ):ℝ)*a/2=i*Real.pi := by dsimp [a]; push_cast; field_simp
  rw [arg,Real.sin_nat_mul_pi,zero_mul] at integ
  have co (k : ℕ) : 2*(i:ℝ)*grid m k=a*k+0 := by unfold grid; dsimp [a]; ring
  simp_rw [co]
  exact (mul_eq_zero.mp integ).resolve_left (Real.sin_pos_of_pos_of_lt_pi one.1 one.2).ne'

private theorem inner (m i : ℕ) (hi : i<m) :
    (∑ k ∈ range (m+1), Real.sin ((2*(i:ℝ)+1)*grid m k)*Real.sin (grid m k))=
      if i=0 then ((m:ℝ)+1)/2 else 0 := by
  have e (t : ℝ) : 2*(Real.sin ((2*(i:ℝ)+1)*t)*Real.sin t)=
      Real.cos (2*(i:ℝ)*t)-Real.cos (2*((i+1:ℕ):ℝ)*t) := by
    rw [show 2*(i:ℝ)*t=(2*(i:ℝ)+1)*t-t by ring,
      show 2*((i+1:ℕ):ℝ)*t=(2*(i:ℝ)+1)*t+t by push_cast; ring,Real.cos_sub,Real.cos_add]
    ring
  have sum := Finset.sum_congr (s₁:=range (m+1)) rfl (fun k _ => e (grid m k))
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,cos_moment m i (by omega),cos_moment m (i+1) (by omega)] at sum
  by_cases z : i=0 <;> simp only [z,if_true,if_false,Nat.add_one_ne_zero,sub_zero] at sum ⊢ <;> linear_combination sum/2

theorem coefficient {m : ℕ} (hm : 1≤m) (c : ℕ → ℝ) :
    (∑ k ∈ range (m+1), signal m c (grid m k)*Real.sin (grid m k))=((m:ℝ)+1)*c 0/2 := by
  simp only [signal,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  have e (i : ℕ) (hi : i∈range m) := inner m i (Finset.mem_range.mp hi)
  rw [Finset.sum_eq_single_of_mem 0 (mem_range.mpr hm)]
  · rw [e 0 (mem_range.mpr hm),if_pos rfl]; ring
  · intro i hi ne; simp [e i hi,ne]

private theorem grid_sum (m : ℕ) :
    Real.sin (halfstep m)*(∑ k ∈ range (m+1), Real.sin (grid m k))=Real.cos (halfstep m) := by
  let a := Real.pi/((m:ℝ)+1)
  have h := Real.sin_mul_sum_sin (m+1) a 0
  have den : (m:ℝ)+1≠0 := by positivity
  have arg : ((m+1:ℕ):ℝ)*a/2=Real.pi/2 := by dsimp [a]; push_cast; field_simp
  have arg' : (((m+1:ℕ):ℝ)-1)*a/2+0=Real.pi/2-halfstep m := by dsimp [a,halfstep]; push_cast; field_simp; ring
  rw [arg,arg',Real.sin_pi_div_two,one_mul,Real.sin_pi_div_two_sub] at h
  simpa only [halfstep,a,grid,add_zero,div_div,mul_comm ((m:ℝ)+1) 2] using h

theorem sharp_comparator (m : ℕ) (hm : 1≤m) :
    ∃ c : ℕ → ℝ, (∀ t, |signal m c t|≤1) ∧
      (∀ N, 6*m-3≤N → Normalized.Ball N 0 (lift m c) ∧ SymmetricOptimizer.select N (lift m c)=lift m c) ∧
      ((m:ℝ)+1)*c 0*Real.sin (halfstep m)=2*Real.cos (halfstep m) := by
  obtain ⟨c,hc,nodes,admissible⟩ := reference m hm
  refine ⟨c,hc,admissible,?_⟩
  have pair (k : ℕ) (hk : k∈range (m+1)) :
      signal m c (grid m k)*Real.sin (grid m k)=Real.sin (grid m k) := by
    cases k with
    | zero => simp [grid]
    | succ k =>
      have eq : grid m (k+1)=angles m k := by unfold grid angles; push_cast; ring
      rw [eq,nodes k (by have := mem_range.mp hk; omega),one_mul]
  have h := coefficient hm c
  rw [Finset.sum_congr rfl pair] at h
  have z := grid_sum m
  rw [h] at z
  linarith only [z]

private theorem sine_minus {h : ℝ} (hh : 0≤h) :
    Real.sin h-h*Real.cos h≤h^3/3 := by
  let f := fun t : ℝ => Real.sin t-t*Real.cos t
  have deriv (t : ℝ) : HasDerivAt f (t*Real.sin t) t := by
    convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)) using 1 <;>
      first | rfl | (dsimp; ring)
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=h) (fun t _ => deriv t)
    ((continuous_id.mul Real.continuous_sin).intervalIntegrable _ _)
  have upper := intervalIntegral.integral_mono_on (μ:=volume) hh
    (f:=fun t => t*Real.sin t) (g:=fun t => t^2) ((continuous_id.mul Real.continuous_sin).intervalIntegrable _ _)
    ((continuous_id.pow 2).intervalIntegrable _ _) (fun t ht => by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (Real.sin_le ht.1) ht.1)
  rw [d] at upper
  have power : (∫ t in 0..h, t^2)=h^3/3 := by
    have dt (t : ℝ) : HasDerivAt (fun x : ℝ => x^3/3) (t^2) t := by
      simpa only [Nat.cast_ofNat,show (3-1:ℕ)=2 from rfl,
        show ∀ v : ℝ, 3*v/3=v by intro v; ring] using (hasDerivAt_pow 3 t).div_const 3
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=h) (fun t _ => dt t)
      ((continuous_id.pow 2).intervalIntegrable _ _)
  simpa [f,power] using upper

/-- For L=m+1≥19, the reference signal's deficit from 4/π is less than
1.05/L². The proof uses the exact finite grid, with no asymptotic limit. -/
theorem deficit {m : ℕ} (large : 19≤m+1) {A : ℝ}
    (exact_value : ((m:ℝ)+1)*A*Real.sin (halfstep m)=2*Real.cos (halfstep m)) :
    4/Real.pi-A<(105/100:ℝ)/((m:ℝ)+1)^2 := by
  let L := (m:ℝ)+1
  let h := halfstep m
  have L19 : (19:ℝ)≤L := by dsimp [L]; exact_mod_cast large
  have lp : 0<L := by linarith
  have hp : 0<h := by dsimp [h,halfstep]; positivity
  have eq : (2*L)*h=Real.pi := by dsimp [h,halfstep,L]; field_simp
  have hsmall : h<1/12 := by nlinarith only [eq,Real.pi_lt_d4,mul_nonneg (sub_nonneg.mpr L19) hp.le]
  have hb := Real.sin_ge_sub_cube hp.le
  have nz := sine_minus hp.le
  have rat : (719/720:ℝ)*h<Real.sin h := by
    nlinarith only [hp,hb,mul_pos hp (mul_pos (sub_pos.mpr hsmall) (show 0<1/12+h by linarith))]
  have hs : 0<Real.sin h := lt_trans (mul_pos (by norm_num) hp) rat
  have num : (4/Real.pi-A)*Real.sin h=(4/Real.pi)*(Real.sin h-h*Real.cos h) := by
    have q : A*Real.sin h=(2/L)*Real.cos h := by
      change L*A*Real.sin h=2*Real.cos h at exact_value
      field_simp [lp.ne']; linarith only [exact_value]
    rw [sub_mul,q,show (2:ℝ)/L=(4/Real.pi)*h by field_simp [lp.ne',Real.pi_ne_zero]; linarith only [eq]]
    ring
  have up : (4/Real.pi-A)*Real.sin h≤(4/Real.pi)*(h^3/3) := num.trans_le
    (mul_le_mul_of_nonneg_left nz (by positivity))
  have scalar : (4/Real.pi)*(h^3/3)<((105/100:ℝ)/L^2)*Real.sin h := by
    have aux : (4/Real.pi)*(h^3/3)=(Real.pi/(3*L^2))*h := by
      field_simp [Real.pi_ne_zero,lp.ne']; rw [←eq]; ring
    rw [aux]
    have q : Real.pi/3 < (105/100:ℝ)*(719/720) := by linarith only [Real.pi_lt_d4]
    have e : Real.pi/3*h<(105/100:ℝ)*Real.sin h := by
      linarith only [mul_lt_mul_of_pos_right q hp,mul_lt_mul_of_pos_left rat (by norm_num : (0:ℝ)<105/100)]
    have zd := div_lt_div_of_pos_right e (sq_pos_of_pos lp)
    calc
      _ = (Real.pi/3*h)/L^2 := by ring
      _ < ((105/100:ℝ)*Real.sin h)/L^2 := zd
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right (up.trans_lt scalar) hs.le

end
end MO136061.ReferenceScore

end

section

/-! Uniform positive potential and condition-number estimates at large cutoffs. -/

open Set Finset Polynomial MO136061.Normalized MO136061.SymmetricOptimizer MO136061.ContactMoment
open MO136061.FourierBall MO136061.SineSpace

namespace MO136061.PotentialBounds
noncomputable section

private theorem weight_at (k : ℕ) : weight (6*k+3)=8/(9*(2*(k:ℝ)+1)^2-1) := by
  unfold weight; push_cast; ring

private theorem tail_weight (k : ℕ) : 0≤weight (6*(k+1)+3) ∧ weight (6*(k+1)+3)≤1/10 ∧
    weight (6*(k+1)+3)*(2*((k:ℝ)+1)+1) ≤ (9/10)/(2*((k:ℝ)+1)+1) := by
  rw [weight_at]; push_cast
  let a := 2*((k:ℝ)+1)+1
  have h : 3≤a := by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have h2 : 9≤a^2 := by nlinarith only [h,sq_nonneg (a-3)]
  have p : 0<9*a^2-1 := by linarith only [h2]
  have az : 0<a := by linarith
  change 0≤8/(9*a^2-1) ∧ 8/(9*a^2-1)≤1/10 ∧ 8/(9*a^2-1)*a≤9/10/a
  refine ⟨by positivity,(div_le_iff₀ p).mpr (by linarith only [h2]),?_⟩
  field_simp; linarith only [h2]

private theorem sum_inv (n : ℕ) :
    (∑ k ∈ range n, (1/(2*((k:ℝ)+1)+1))^2)≤17/72 := by
  have sharp (v : ℕ) : (∑ k ∈ range (v+1), (1/(2*((k:ℝ)+1)+1))^2) ≤
      17/72-1/(4*((v:ℝ)+2)) := by
    induction v with
    | zero => norm_num
    | succ v ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have vk : 0≤(v:ℝ) := Nat.cast_nonneg _
      have tel : (1/(2*((v:ℝ)+1+1)+1))^2 ≤ 1/(4*((v:ℝ)+2))-1/(4*((v:ℝ)+1+2)) := by
        field_simp
        <;> nlinarith only [vk,sq_nonneg (v:ℝ)]
      linarith only [ih,tel]
  cases n with
  | zero => norm_num
  | succ v => exact (sharp v).trans (sub_le_self _ (by positivity))

theorem amplitude {m N : ℕ} (large : 19≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2) {u : ℕ → ℝ}
    (sym : select N u=u) (fu : Ball N 0 u)
    (mu : ∀ a b, Ball N a b → score N 0 (select N b)≤score N 0 u) :
    5/4≤|u 3| := by
  have hm : 1≤m := by omega
  obtain ⟨c,_,pr,value⟩ := ReferenceScore.sharp_comparator m hm
  obtain ⟨cb,sel⟩ := pr N lo
  have opt := mu _ _ cb
  rw [sel] at opt
  have delta := ReferenceScore.deficit large value
  have L : (19:ℝ)≤(m:ℝ)+1 := by exact_mod_cast large
  have DS : ((105/100:ℝ)/((m:ℝ)+1)^2)<3/1000 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith only [L,sq_nonneg ((m:ℝ)+1-19)]
  have inv : (1273/1000:ℝ)<4/Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_d4])
  have a : (127/100:ℝ)<c 0 := by linarith only [DS,inv,delta]
  have nonneg (j : ℕ) : 0≤weight j*((0:ℕ → ℝ) j^2+lift m c j^2) := by
    by_cases z : j=0
    · subst j; simp [lift]
    have le : 1≤(j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    exact mul_nonneg (div_nonneg (by norm_num) (by nlinarith [sq_nonneg ((j:ℝ)-1)])) (by positivity)
  have limb := Finset.single_le_sum (f:=fun j => weight j*((0:ℕ → ℝ) j^2+lift m c j^2))
    (fun j _ => nonneg j) (Finset.mem_range.mpr (by omega : 3<N+1))
  have bound : (c 0)^2≤score N 0 u := by
    apply le_trans _ opt
    change weight 3*((0:ℕ → ℝ) 3^2+lift m c 3^2)≤score N 0 (lift m c) at limb
    simpa only [show weight 3=1 by norm_num [weight],show lift m c 3=c 0 by simp [lift,show m≠0 by omega],
      Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add,one_mul] using limb
  have bd := budget fu
  simp only [Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add] at bd
  have spec := supported sym fu
  rw [reduce_sum lo hi _ (fun j hj hj' => by simp [spec j hj hj'])] at bd
  have se : score N 0 u=∑ k ∈ range m, weight (6*k+3)*u (6*k+3)^2 := by
    simp only [score,Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add]
    exact reduce_sum lo hi _ (fun j hj hj' => by simp [spec j hj hj'])
  rw [se] at bound
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [Finset.sum_range_succ'] at bd bound
  norm_num only [Nat.mul_zero,Nat.zero_add,weight] at bound
  norm_num only [Nat.mul_zero,Nat.zero_add] at bd
  have sum : (∑ k ∈ range n, weight (6*(k+1)+3)*u (6*(k+1)+3)^2)≤
      (1/10)*(∑ k ∈ range n, u (6*(k+1)+3)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (tail_weight k).2.1 (sq_nonneg _))
  by_contra! e
  have small := (sq_lt_sq₀ (abs_nonneg (u 3)) (by norm_num : (0:ℝ)≤5/4)).mpr e
  rw [sq_abs] at small
  have big := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤127/100) (by linarith only [a] : 0≤c 0)).mpr a
  change _+(1:ℝ)*u 3^2 ≥ c 0^2 at bound
  change c 0^2≤(∑ k ∈ range n, weight (6*(k+1)+3)*u (6*(k+1)+3)^2)+1*u 3^2 at bound
  linarith only [bd,bound,sum,small,big]

theorem potential_sum {m N : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2) (u : ℕ → ℝ) (x : ℝ) :
    (potential N u).eval x=∑ k ∈ range m, weight (6*k+3)*u (6*k+3)*(sineQuot k).eval x := by
  simp only [potential,polynomial,eval_finsetSum,eval_mul,eval_C]
  rw [reduce_sum lo hi _ (fun j _ ne => by simp [modeQuot,ne])]
  apply Finset.sum_congr rfl
  intro k _; simp only [modeQuot,show (6*k+3)%6=3 by omega,if_true,show (6*k+3)/6=k by omega]

theorem tail_sum {n N : ℕ} (lo : 6*(n+1)-3≤N) (hi : N≤6*(n+1)+2) {u : ℕ → ℝ}
    (sym : select N u=u) (fu : Ball N 0 u) (big : 5/4≤|u 3|) :
    (∑ k ∈ range n, |weight (6*(k+1)+3)*u (6*(k+1)+3)| * (2*((k:ℝ)+1)+1))<29/100 := by
  have bd := budget fu
  simp only [Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add] at bd
  rw [reduce_sum lo hi _ (fun j hj ne => by simp [supported sym fu j hj ne])] at bd
  rw [Finset.sum_range_succ'] at bd
  simp only [Nat.mul_zero,Nat.zero_add] at bd
  let v := fun k : ℕ => u (6*(k+1)+3)
  let t := fun k : ℕ => 1/(2*((k:ℝ)+1)+1)
  have sb : (∑ k ∈ range n, |v k|^2)≤7/16 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/4) big 2
    simp only [sq_abs] at hs ⊢
    change (∑ k ∈ range n, v k^2)+u 3^2≤2 at bd
    linarith only [hs,bd]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (range n) t (fun k => |v k|)
  have ss := mul_le_mul (sum_inv n) sb (Finset.sum_nonneg (fun k _ => sq_nonneg |v k|))
    (by norm_num : (0:ℝ)≤17/72)
  have last : (9/10:ℝ)*(∑ k ∈ range n, t k*|v k|)<29/100 := by
    change (∑ k ∈ range n, t k^2)*(∑ k ∈ range n, |v k|^2)≤_ at ss
    by_contra! H
    nlinarith only [cs,ss,H,sq_nonneg ((∑ k ∈ range n, t k*|v k|)-29/90)]
  apply lt_of_le_of_lt _ last
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have u0 := tail_weight k
  rw [abs_mul,abs_of_nonneg u0.1]
  dsimp only [t,v]
  calc
    _ = (weight (6*(k+1)+3)*(2*((k:ℝ)+1)+1))*|u (6*(k+1)+3)| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right u0.2.2 (abs_nonneg (u (6*(k+1)+3)))
    _ = _ := by ring

/-- The scalar potential deviates by less than 0.29 from its leading
coefficient, uniformly on the whole contact interval. -/
theorem oscillation {m N : ℕ} (hm : 1≤m) (lo : 6*m-3≤N) (hi : N≤6*m+2) {u : ℕ → ℝ}
    (sym : select N u=u) (fu : Ball N 0 u) (big : 5/4≤|u 3|) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |(potential N u).eval x-u 3|<29/100 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [potential_sum lo hi,Finset.sum_range_succ']
  simp only [Nat.mul_zero,Nat.zero_add,show sineQuot 0=1 from rfl,eval_one,
    show weight 3=1 by norm_num [weight],mul_one,one_mul,add_sub_cancel_right]
  apply lt_of_le_of_lt _ (tail_sum lo hi sym fu big)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_succ] using sineQuot_bound (k+1) hx) (abs_nonneg _)

theorem bounds {m N : ℕ} (large : 19≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2) {u : ℕ → ℝ}
    (sym : select N u=u) (fu : Ball N 0 u) (orient : 0≤u 3)
    (mu : ∀ a b, Ball N a b → score N 0 (select N b)≤score N 0 u) :
    (∀ x∈Icc (0:ℝ) 1, 96/100<(potential N u).eval x) ∧
      ∀ x∈Icc (0:ℝ) 1, ∀ y∈Icc (0:ℝ) 1, (potential N u).eval x < (161/100)*(potential N u).eval y := by
  have big := amplitude large lo hi sym fu mu
  have osc := fun x hx => abs_lt.mp (oscillation (by omega : 1≤m) lo hi sym fu big (x:=x) hx)
  rw [abs_of_nonneg orient] at big
  exact ⟨fun x hx => by linarith only [(osc x hx).1,big],
    fun x hx y hy => by linarith only [(osc x hx).2,(osc y hy).1,big]⟩

/-- Every high cutoff has an oriented symmetric optimizer with a strictly
positive potential and a single positive quadrature rule exact on both
polynomial tests and the full nonsymmetric contact quotient. -/
theorem optimizer_rule {N : ℕ} (high : 105≤N) :
    ∃ (u : ℕ → ℝ) (s : Finset ℝ) (w : ℝ → ℝ),
      select N u=u ∧ Ball N 0 u ∧
      (∀ a b, Ball N a b → score N 0 (select N b)≤score N 0 u) ∧
      (∀ x∈Icc (0:ℝ) 1, 96/100<(potential N u).eval x) ∧
      (∀ x∈s, x∈Ioc (0:ℝ) 1) ∧ (∀ x∈s, 0<w x) ∧
      (∀ p : ℝ[X], p.natDegree≤(N+3)/6-1 → WeightedRule.functional (potential N u) p=∑ x ∈ s, w x*p.eval x) ∧
      ∀ B : ℂ[X], B.natDegree≤3*((N+3)/6)-1 →
        (∫ t in 0..2*Real.pi, WeightedRule.density (potential N u) t*‖GlobalFactor.band (3*((N+3)/6)-1) B t‖^2)/Real.pi=
          ∑ x ∈ s, w x*Quadrature.average (WeightedRule.liftNode x) (fun t => ‖GlobalFactor.band (3*((N+3)/6)-1) B t‖^2) := by
  let m := (N+3)/6
  have large : 19≤m+1 := by dsimp [m]; omega
  obtain ⟨u,orient,sym,fu,mu⟩ := exists_oriented N
  have pos := (bounds large (by dsimp [m]; omega) (by dsimp [m]; omega) sym fu orient mu).1
  obtain ⟨s,w,inside,wp,rule,norm⟩ := WeightedRule.exists_rule (m:=m) (by omega)
    (τ:=potential N u) (fun x hx => lt_trans (by norm_num) (pos x hx))
  exact ⟨u,s,w,sym,fu,mu,pos,inside,wp,rule,norm⟩

end
end MO136061.PotentialBounds

end

section

/-! Exact coefficients and finite potentials of the square wave. -/

open Set Finset MeasureTheory MO136061.FourierDeficit MO136061.ContactMoment

namespace MO136061.SquareSpectrum
noncomputable section

def amplitude (k : ℕ) : ℝ := 4 / (Real.pi*(2*(k:ℝ)+1))
def coefficients (j : ℕ) : ℝ := if j%6=3 then amplitude (j/6) else 0

private theorem per : Function.Periodic square (2*Real.pi) := by
  intro t
  simp only [square,mul_add,show 3*(2*Real.pi)=(3:ℕ)*(2*Real.pi) by norm_num,
    Real.sin_add_nat_mul_two_pi]

private theorem shift (t : ℝ) : square (t+2*Real.pi/3)=square t := by
  simp only [square,mul_add,show 3*(2*Real.pi/3)=2*Real.pi by ring,Real.sin_add_two_pi]

private theorem reflect (t : ℝ) : square (Real.pi/3-t)=square t := by
  simp only [square,mul_sub,show 3*(Real.pi/3)=Real.pi by ring,Real.sin_pi_sub]

private theorem rotated (f : ℝ → ℝ) (hf : Function.Periodic f (2*Real.pi)) :
    mean (fun t => f (t+2*Real.pi/3))=mean f := by
  unfold mean
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*Real.pi),hf.intervalIntegral_add_eq _ 0,zero_add]

private theorem reflected (f : ℝ → ℝ) (hf : Function.Periodic f (2*Real.pi)) :
    mean (fun t => f (Real.pi/3-t))=mean f := by
  unfold mean
  rw [intervalIntegral.integral_comp_sub_left,sub_zero]
  congr 1
  convert hf.intervalIntegral_add_eq (Real.pi/3-2*Real.pi) 0 using 2 <;> ring

private theorem per_c (j : ℕ) : Function.Periodic (fun t => square t*Real.cos (j*t)) (2*Real.pi) := by
  intro t; simp only [per t,mul_add,Real.cos_add_nat_mul_two_pi]

private theorem per_s (j : ℕ) : Function.Periodic (fun t => square t*Real.sin (j*t)) (2*Real.pi) := by
  intro t; simp only [per t,mul_add,Real.sin_add_nat_mul_two_pi]

private theorem integ_c (j : ℕ) :
    IntervalIntegrable (fun t => square t*Real.cos (j*t)) volume 0 (2*Real.pi) :=
  (bounded_integrable square_meas (fun t => (square_abs t).le)).mul_continuousOn (by fun_prop)

private theorem integ_s (j : ℕ) :
    IntervalIntegrable (fun t => square t*Real.sin (j*t)) volume 0 (2*Real.pi) :=
  (bounded_integrable square_meas (fun t => (square_abs t).le)).mul_continuousOn (by fun_prop)

theorem linear {f g : ℝ → ℝ} (fi : IntervalIntegrable f volume 0 (2*Real.pi))
    (gi : IntervalIntegrable g volume 0 (2*Real.pi)) (a b : ℝ) :
    mean (fun t => a*f t+b*g t)=a*mean f+b*mean g := by
  unfold mean
  rw [intervalIntegral.integral_add (f:=fun t => a*f t) (g:=fun t => b*g t) (fi.const_mul _) (gi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

theorem off_three {j : ℕ} (nd : ¬3∣j) : cosine square j=0 ∧ sine square j=0 := by
  let d := (j:ℝ)*(2*Real.pi/3)
  let A := cosine square j
  let B := sine square j
  let c := Real.cos d
  let s := Real.sin d
  have C := rotated _ (per_c j)
  have S := rotated _ (per_s j)
  have ce (t : ℝ) : square (t+2*Real.pi/3)*Real.cos (j*(t+2*Real.pi/3))=
      c*(square t*Real.cos (j*t))+(-s)*(square t*Real.sin (j*t)) := by
    rw [shift,mul_add,Real.cos_add]; dsimp [c,s,d]; ring
  have se (t : ℝ) : square (t+2*Real.pi/3)*Real.sin (j*(t+2*Real.pi/3))=
      s*(square t*Real.cos (j*t))+c*(square t*Real.sin (j*t)) := by
    rw [shift,mul_add,Real.sin_add]; dsimp [c,s,d]; ring
  simp only [ce,linear (integ_c j) (integ_s j)] at C
  simp only [se,linear (integ_c j) (integ_s j)] at S
  change c*A+ -s*B=A at C; change s*A+c*B=B at S
  have split : d=((j%3:ℕ):ℝ)*(2*Real.pi/3)+((j/3:ℕ):ℝ)*(2*Real.pi) := by
    have h : ((j%3:ℕ):ℝ)+3*((j/3:ℕ):ℝ)=(j:ℝ) := by exact_mod_cast Nat.mod_add_div j 3
    dsimp [d]; linear_combination (2*Real.pi/3)*h.symm
  have c1 : Real.cos (2*Real.pi/3)= -(1/2) := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  have c2 : Real.cos (2*(2*Real.pi/3))= -(1/2) := by rw [Real.cos_two_mul,c1]; norm_num
  have eq : c= -(1/2) := by
    have nz := mt Nat.dvd_of_mod_eq_zero nd
    have cases : j%3=1 ∨ j%3=2 := by omega
    dsimp [c]; rw [split,Real.cos_add_nat_mul_two_pi]
    rcases cases with h|h <;> simp [h,c1,c2]
  have unit : s^2+c^2=1 := Real.sin_sq_add_cos_sq d
  have eqA : ((c-1)^2+s^2)*A=0 := by linear_combination (c-1)*C+s*S
  have eqB : ((c-1)^2+s^2)*B=0 := by linear_combination -s*C+(c-1)*S
  have pos : 0<(c-1)^2+s^2 := by rw [eq]; nlinarith only [sq_nonneg s]
  exact ⟨(mul_eq_zero.mp eqA).resolve_left pos.ne',(mul_eq_zero.mp eqB).resolve_left pos.ne'⟩

theorem cosine_odd (k : ℕ) : cosine square (6*k+3)=0 := by
  let j := 6*k+3
  have h := reflected _ (per_c j)
  have e (t : ℝ) : square (Real.pi/3-t)*Real.cos (j*(Real.pi/3-t))= -(square t*Real.cos (j*t)) := by
    rw [reflect,show (j:ℝ)*(Real.pi/3-t)=(Real.pi-(j:ℝ)*t)+(k:ℝ)*(2*Real.pi) by dsimp [j]; push_cast; ring,
      Real.cos_add_nat_mul_two_pi,Real.cos_pi_sub]; ring
  simp only [e] at h
  unfold mean at h; rw [intervalIntegral.integral_neg,neg_div] at h
  change -(cosine square j)=cosine square j at h
  change cosine square j=0; linarith only [h]

theorem sine_odd (k : ℕ) : sine square (6*k+3)=amplitude k := by
  let p := sineQuot k
  let g := fun z : ℝ => z*p.eval (z^2)
  have cg : Continuous g := continuous_id.mul (p.continuous.comp (continuous_id.pow 2))
  have ab (t : ℝ) : square t*Real.sin (3*t)=|Real.sin (3*t)| := by
    unfold square
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have eq (t : ℝ) : square t*Real.sin ((6*k+3:ℕ)*t)=g |Real.sin (3*t)| := by
    rw [show ((6*k+3:ℕ):ℝ)*t=(2*(k:ℝ)+1)*(3*t) by push_cast; ring,←sineQuot_eval,
      ←mul_assoc,ab]; simp [g,p]
  have form (t : ℝ) : g (Real.sin t)=Real.sin ((2*(k:ℝ)+1)*t) := sineQuot_eval k t
  let d := 2*(k:ℝ)+1
  have dp : 0<d := by dsimp [d]; positivity
  have ep : Real.cos (d*(Real.pi/2))=0 := by
    rw [show d*(Real.pi/2)=Real.pi/2+(k:ℝ)*Real.pi by dsimp [d]; ring,Real.cos_add_nat_mul_pi,Real.cos_pi_div_two,mul_zero]
  unfold sine mean
  simp_rw [eq]
  rw [SquareMass.fold g cg]
  simp_rw [form]
  change (4*(∫ t in 0..Real.pi/2, Real.sin (d*t)))/Real.pi=_
  rw [intervalIntegral.integral_comp_mul_left Real.sin dp.ne',mul_zero,integral_sin,Real.cos_zero,ep,sub_zero]
  simp only [smul_eq_mul,mul_one,amplitude]
  dsimp only [d]; rw [div_mul_eq_div_div]; ring

end
end MO136061.SquareSpectrum

end

section

/-! Sharp mode-by-mode caps for oriented Fourier errors. -/

open Finset MeasureTheory MO136061.Geometry MO136061.FourierDeficit MO136061.SquareSpectrum
open MO136061.Normalized

namespace MO136061.DeficitModes
noncomputable section

def cap (j : ℕ) : ℝ := ((j+1)/3 : ℕ)
def mass (f : ℝ → ℝ) := mean (fun t => |Real.sin (3*t)| * |f t|)

theorem square_coeff {j : ℕ} (odd : Odd j) :
    cosine square j=0 ∧ sine square j=coefficients j := by
  by_cases h : 3∣j
  · have mode : j%6=3 := by obtain ⟨l,hl⟩ := odd; omega
    have e : 6*(j/6)+3=j := by omega
    exact ⟨e ▸ cosine_odd (j/6),by rw [coefficients,if_pos mode,←sine_odd,e]⟩
  · have ne : j%6≠3 := by omega
    simpa only [coefficients,if_neg ne] using off_three h

def atom (j i : ℕ) : ℝ := if i=j then 1 else 0

theorem wave_coeff {N j : ℕ} (h : j≤N) (jp : 0<j) {a b : ℕ → ℝ} (a0 : a 0=0) (b0 : b 0=0) :
    cosine (wave N a b) j=a j ∧ sine (wave N a b) j=b j := by
  have az : atom j 0=0 := by simp [atom,jp.ne]
  have cj := ContactMoment.polarized_integral N a b (atom j) 0 a0 b0 az rfl
  have sj := ContactMoment.polarized_integral N a b 0 (atom j) a0 b0 rfl az
  have hj : j∈range (N+1) := mem_range.mpr (by omega)
  have cs (t : ℝ) : wave N (atom j) 0 t=Real.cos (j*t) := by classical simp [wave,atom,ite_mul,hj]
  have sn (t : ℝ) : wave N 0 (atom j) t=Real.sin (j*t) := by classical simp [wave,atom,ite_mul,hj]
  classical
  simp [cs,atom,mul_ite,hj] at cj
  simp [sn,atom,mul_ite,hj] at sj
  unfold cosine sine mean
  constructor <;> apply (div_eq_iff Real.pi_ne_zero).mpr <;> linarith only [cj,sj]

theorem difference {N j : ℕ} (hj : j≤N) (odd : Odd j) {a b : ℕ → ℝ} (ball : Ball N a b) :
    let f := square-wave N a b
    cosine f j= -a j ∧ sine f j=coefficients j-b j := by
  obtain ⟨c,s⟩ := square_coeff odd
  have jp : 0<j := by obtain ⟨k,hk⟩ := odd; omega
  obtain ⟨c',s'⟩ := wave_coeff hj jp ball.1.1 ball.1.2.1
  have qi := (continuous_wave N a b).intervalIntegrable (μ:=volume) 0 (2*Real.pi)
  have si := bounded_integrable square_meas (fun t => (square_abs t).le)
  have eq (g : ℝ → ℝ) (cg : Continuous g) :
      mean (fun t => (square t-wave N a b t)*g t)=mean (fun t => square t*g t)-mean (fun t => wave N a b t*g t) := by
    unfold mean; simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (f:=fun t => square t*g t) (g:=fun t => wave N a b t*g t)
      (si.mul_continuousOn cg.continuousOn) (qi.mul_continuousOn cg.continuousOn),sub_div]
  change mean (fun t => (square t-wave N a b t)*Real.cos (j*t)) = _ ∧
    mean (fun t => (square t-wave N a b t)*Real.sin (j*t)) = _
  rw [eq _ (by fun_prop),eq _ (by fun_prop)]
  change cosine square j-cosine (wave N a b) j=_ ∧ sine square j-sine (wave N a b) j=_
  simp [c,s,c',s']

private theorem drift (k : ℕ) (t p : ℝ) :
    |Real.cos (p+6*(k:ℝ)*t)-Real.cos p|≤2*k*|Real.sin (3*t)| := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v := p+6*(k:ℝ)*t
    have step : |Real.cos (v+6*t)-Real.cos v|≤2*|Real.sin (3*t)| := by
      rw [Real.cos_sub_cos,show (v+6*t-v)/2=3*t by ring]
      simp only [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have l := abs_le.mpr ⟨Real.neg_one_le_sin ((v+6*t+v)/2),Real.sin_le_one _⟩
      nlinarith only [mul_le_mul_of_nonneg_right l (abs_nonneg (Real.sin (3*t)))]
    have tri := abs_sub_le (Real.cos (v+6*t)) (Real.cos v) (Real.cos p)
    rw [show p+6*((k+1:ℕ):ℝ)*t=v+6*t by dsimp [v]; push_cast; ring,Nat.cast_succ]
    change |Real.cos v-Real.cos p|≤_ at ih
    linarith only [tri,step,ih]

private theorem linear_phase {f : ℝ → ℝ} (fi : IntervalIntegrable f volume 0 (2*Real.pi))
    (j : ℕ) (p : ℝ) :
    mean (fun t => f t*Real.cos ((j:ℝ)*t-p))=Real.cos p*cosine f j+Real.sin p*sine f j := by
  have eq (t : ℝ) : f t*Real.cos ((j:ℝ)*t-p)=Real.cos p*(f t*Real.cos (j*t))+Real.sin p*(f t*Real.sin (j*t)) := by
    rw [Real.cos_sub]; ring
  simp_rw [eq]
  exact linear (fi.mul_continuousOn (by fun_prop)) (fi.mul_continuousOn (by fun_prop)) _ _

private theorem dominate {f : ℝ → ℝ} (fi : IntervalIntegrable f volume 0 (2*Real.pi))
    (fai : IntervalIntegrable (fun t => |f t|) volume 0 (2*Real.pi))
    (g r : ℝ → ℝ) (cg : Continuous g) (cr : Continuous r) (c : ℝ)
    (zero : mean (fun t => f t*r t)=0) (bound : ∀ t, |g t-r t|≤c*|Real.sin (3*t)|) :
    mean (fun t => f t*g t)≤c*mass f := by
  let x := fun t : ℝ => |Real.sin (3*t)|
  have cx : Continuous x := (Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs
  have xi := fai.continuousOn_mul cx.continuousOn
  have gi := fi.mul_continuousOn cg.continuousOn
  have ri := fi.mul_continuousOn cr.continuousOn
  have cmp (t : ℝ) : f t*g t-f t*r t≤c*(x t*|f t|) := by
    rw [←mul_sub]
    calc
      _ ≤ |f t*(g t-r t)| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (bound t) (abs_nonneg _)).trans_eq (by dsimp [x]; ring)
  have e := intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi)
    (f:=fun t => f t*g t-f t*r t) (g:=fun t => c*(x t*|f t|)) (gi.sub ri) (xi.const_mul c) cmp
  rw [intervalIntegral.integral_sub (f:=fun t => f t*g t) (g:=fun t => f t*r t) gi ri,
    intervalIntegral.integral_const_mul] at e
  have v := div_le_div_of_nonneg_right e Real.pi_pos.le
  rw [sub_div,mul_div_assoc] at v
  change mean (fun t => f t*g t)-mean (fun t => f t*r t)≤c*mass f at v
  simpa only [zero,sub_zero] using v

theorem coordinate_cap {f : ℝ → ℝ} (fi : IntervalIntegrable f volume 0 (2*Real.pi))
    (fai : IntervalIntegrable (fun t => |f t|) volume 0 (2*Real.pi))
    (z1 : cosine f 1=0) (z2 : sine f 1=0) (z3 : cosine f 3=0) (j : ℕ) (odd : Odd j) :
    cosine f j^2+sine f j^2≤(cap j*mass f)^2 := by
  let z : ℂ := ⟨cosine f j,sine f j⟩
  let p := z.arg
  have a : ‖z‖*Real.cos p=cosine f j := Complex.norm_mul_cos_arg z
  have b : ‖z‖*Real.sin p=sine f j := Complex.norm_mul_sin_arg z
  have select := linear_phase fi j p
  have val : mean (fun t => f t*Real.cos ((j:ℝ)*t-p))=‖z‖ := by
    rw [select,←a,←b]
    linear_combination ‖z‖*(Real.sin_sq_add_cos_sq p)
  let g := fun t : ℝ => Real.cos ((j:ℝ)*t-p)
  have cg : Continuous g := by dsimp [g]; fun_prop
  have est : mean (fun t => f t*g t)≤cap j*mass f := by
    obtain ⟨k,hk⟩ := odd
    by_cases mode : j%6=3
    · let l := j/6
      have jv : j=6*l+3 := by dsimp [l]; omega
      have cv : cap j=2*(l:ℝ)+1 := by unfold cap; exact_mod_cast (show (j+1)/3=2*l+1 by omega)
      let r := fun t : ℝ => Real.cos p*Real.cos (3*t)
      apply dominate fi fai g r cg (by dsimp [r]; fun_prop)
      · have line (t : ℝ) : f t*r t=Real.cos p*(f t*Real.cos (3*t)) := by dsimp [r]; ring
        simp_rw [line]; unfold mean
        rw [intervalIntegral.integral_const_mul,mul_div_assoc]; change Real.cos p*cosine f 3=0; rw [z3,mul_zero]
      · intro t
        have eq : (j:ℝ)*t-p=(3*t-p)+6*(l:ℝ)*t := by rw [jv]; push_cast; ring
        have step := drift l t (3*t-p)
        have init : |Real.cos (3*t-p)-r t|≤|Real.sin (3*t)| := by
          rw [Real.cos_sub,show Real.cos (3*t)*Real.cos p+Real.sin (3*t)*Real.sin p-r t=Real.sin (3*t)*Real.sin p by dsimp [r]; ring,abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_sin p,Real.sin_le_one p⟩)
        have tri := abs_sub_le (Real.cos ((3*t-p)+6*(l:ℝ)*t)) (Real.cos (3*t-p)) (r t)
        dsimp only [g]; rw [eq,cv]; linarith only [step,init,tri]
    · let l := (j+1)/6
      have rep : j=6*l+1 ∨ j+1=6*l := by dsimp [l]; omega
      have cv : cap j=2*(l:ℝ) := by unfold cap; exact_mod_cast (show (j+1)/3=2*l by omega)
      let r0 : ℝ := if j=6*l+1 then 1 else -1
      have jm : (j:ℝ)=6*l+r0 := by
        rcases rep with h|h
        · rw [show r0=1 by simp [r0,h]]
          exact_mod_cast h
        · rw [show r0= -1 by simp [r0,show j≠6*l+1 by omega]]
          exact_mod_cast (show (j:ℤ)=6*(l:ℤ)+ -1 by omega)
      let r := fun t : ℝ => Real.cos (r0*t-p)
      apply dominate fi fai g r cg (by dsimp [r]; fun_prop)
      · have base (v : ℝ) : mean (fun t => f t*Real.cos (t-v))=0 := by
          simpa [z1,z2] using linear_phase fi 1 v
        by_cases test : j=6*l+1
        · simpa [r,r0,test] using base p
        · have rr (t : ℝ) : r t=Real.cos (t- -p) := by
            rw [show r t=Real.cos (-(t- -p)) by dsimp [r,r0]; rw [if_neg test]; congr 1; ring,Real.cos_neg]
          simp_rw [rr]; exact base (-p)
      · intro t
        have eq : (j:ℝ)*t-p=(r0*t-p)+6*(l:ℝ)*t := by rw [jm]; ring
        simpa only [g,r,eq,cv] using drift l t (r0*t-p)
  change mean (fun t => f t*Real.cos ((j:ℝ)*t-p))≤_ at est
  rw [val] at est
  have sq := pow_le_pow_left₀ (norm_nonneg z) est 2
  rw [Complex.sq_norm,Complex.normSq_apply] at sq
  simpa only [z,pow_two] using sq

end
end MO136061.DeficitModes

end

section

/-! Uniform bounds on the *finite* potential of the square wave.
This avoids a convergence or a truncation assumption at the cutoff. -/

open Finset Set Polynomial MO136061.SquareSpectrum MO136061.Normalized
open MO136061.ContactMoment MO136061.WeightedRule MO136061.Geometry

namespace MO136061.SquarePotential
noncomputable section

def term (k : ℕ) (y : ℝ) := weight (6*k+3)*(sineQuot k).eval y/(2*(k:ℝ)+1)
def ratio (m : ℕ) (y : ℝ) := (4/Real.pi)*∑ k ∈ range m, term k y

theorem wave_eq {m N : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2) (t : ℝ) :
    wave N 0 (fun j => weight j*coefficients j) t=Real.sin (3*t)*ratio m (y t) := by
  unfold wave
  simp only [Pi.zero_apply,zero_mul,zero_add]
  rw [SineSpace.reduce_sum lo hi _ (fun j _ h => by simp [coefficients,h])]
  unfold ratio
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [coefficients,show (6*k+3)%6=3 by omega,if_true,show (6*k+3)/6=k by omega,
    show ((6*k+3:ℕ):ℝ)*t=(2*(k:ℝ)+1)*(3*t) by push_cast; ring,←sineQuot_eval,amplitude,div_mul_eq_div_div,term,y]
  ring

private theorem angle {v : ℝ} (h : v∈Ioc (0:ℝ) 1) :
    ∃ t, 0<t ∧ t≤Real.pi/2 ∧ Real.sin t^2=v := by
  refine ⟨Real.arcsin (Real.sqrt v),Real.arcsin_pos.mpr (Real.sqrt_pos.mpr h.1),
    Real.arcsin_le_pi_div_two _,?_⟩
  rw [Real.sin_arcsin (by linarith only [Real.sqrt_nonneg v]) (by simpa using Real.sqrt_le_sqrt h.2),Real.sq_sqrt h.1.le]

private theorem lower_quot (k : ℕ) {v : ℝ} (hv : v∈Ioc (0:ℝ) 1) :
    -(2*(k:ℝ)+1)/2≤(sineQuot k).eval v := by
  obtain ⟨t,tp,th,rfl⟩ := angle hv
  let d := 2*(k:ℝ)+1
  have dp : 0<d := by dsimp [d]; positivity
  have sp := Real.sin_pos_of_pos_of_lt_pi tp (by linarith only [th,Real.pi_pos])
  have e := sineQuot_eval k t
  change Real.sin t*_ = Real.sin (d*t) at e
  apply le_of_mul_le_mul_left (a:=Real.sin t) _ sp
  rw [e]
  by_cases h : d*t≤Real.pi
  · exact (mul_nonpos_of_nonneg_of_nonpos sp.le (by dsimp [d] at dp; linarith only [dp])).trans
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos dp tp).le h)
  · have line := mul_le_mul_of_nonneg_left (Real.mul_le_sin tp.le th) dp.le
    have two : 2≤d*((2/Real.pi)*t) := by
      rw [show d*(2/Real.pi*t)=2*(d*t)/Real.pi by ring]
      exact (le_div_iff₀ Real.pi_pos).mpr (by linarith only [lt_of_not_ge h])
    have h2 := two.trans line
    change Real.sin t*(-d/2)≤_
    nlinarith only [h2,Real.neg_one_le_sin (d*t)]

private theorem third_quot {v : ℝ} (hv : v∈Ioc (0:ℝ) 1) : -1≤(sineQuot 1).eval v := by
  obtain ⟨t,tp,th,e⟩ := angle hv
  have sp := Real.sin_pos_of_pos_of_lt_pi tp (by linarith only [th,Real.pi_pos])
  have h := sineQuot_eval 1 t
  norm_num only [Nat.cast_one,show (2*(1:ℝ)+1)=3 by norm_num,Real.sin_three_mul,e] at h
  apply le_of_mul_le_mul_left (a:=Real.sin t) _ sp
  rw [h]
  nlinarith only [mul_nonneg sp.le (sub_nonneg.mpr (show Real.sin t^2≤1 by rw [e]; exact hv.2))]

private theorem tail_weight (k : ℕ) :
    0≤weight (6*(k+2)+3) ∧ weight (6*(k+2)+3) ≤
      (9/40)*(1/((k:ℝ)+2)-1/((k:ℝ)+3)) := by
  have hk := Nat.cast_nonneg (α:=ℝ) k
  unfold weight; push_cast
  have p : 0<(6*((k:ℝ)+2)+3)^2-1 := by nlinarith only [hk,sq_nonneg (k:ℝ)]
  refine ⟨div_nonneg (by norm_num) p.le,?_⟩
  field_simp
  <;> nlinarith only [hk,sq_nonneg (k:ℝ)]

private theorem weight_sum (n : ℕ) : (∑ k ∈ range n, weight (6*(k+2)+3))≤9/80 := by
  have aux (n : ℕ) : (∑ k ∈ range n, weight (6*(k+2)+3))≤(9/40)*(1/2-1/((n:ℝ)+2)) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have e : (n:ℝ)+1+2=n+3 := by ring
      rw [e]; linarith only [ih,(tail_weight n).2]
  linarith only [aux n,show 0≤1/((n:ℝ)+2) by positivity]

theorem bounds {m : ℕ} (hm : 2≤m) {v : ℝ} (hv : v∈Ioc (0:ℝ) 1) :
    115/100≤ratio m v ∧ ratio m v≤155/100 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm]
  unfold ratio
  have de : (∑ k ∈ range (n+2), term k v)=(∑ k ∈ range n, term (k+2) v)+term 1 v+term 0 v := by
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
  rw [de]
  have t0 : term 0 v=1 := by norm_num [term,weight,sineQuot]
  have t1 : term 1 v=(sineQuot 1).eval v/30 := by norm_num [term,weight]; ring
  rw [t0,t1]
  have tail (k : ℕ) : -(weight (6*(k+2)+3))/2≤term (k+2) v ∧ term (k+2) v≤weight (6*(k+2)+3) := by
    let d := 2*((k+2:ℕ):ℝ)+1
    let w := weight (6*(k+2)+3)
    have dp : 0<d := by dsimp [d]; positivity
    have wn : 0≤w := (tail_weight k).1
    have l := mul_le_mul_of_nonneg_left (lower_quot (k+2) hv) wn
    have u := mul_le_mul_of_nonneg_left (le_of_abs_le (sineQuot_bound (k+2) ⟨hv.1.le,hv.2⟩)) wn
    exact ⟨(le_div_iff₀ dp).mpr (by change -w/2*d≤w*_; linarith only [l]),
      (div_le_iff₀ dp).mpr u⟩
  have l := Finset.sum_le_sum (s:=range n) (fun k _ => (tail k).1)
  have u := Finset.sum_le_sum (s:=range n) (fun k _ => (tail k).2)
  rw [←Finset.sum_div,Finset.sum_neg_distrib] at l
  have u1 := le_of_abs_le (sineQuot_bound 1 ⟨hv.1.le,hv.2⟩)
  norm_num only [Nat.cast_one] at u1
  rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos,div_le_iff₀ Real.pi_pos]
  constructor <;> linarith only [l,u,weight_sum n,u1,third_quot hv,Real.pi_gt_d4,Real.pi_lt_d4]

end
end MO136061.SquarePotential

end

section

/-! Quantitative energy of the error, uniformly over all Fourier cutoffs. -/

open Finset MeasureTheory MO136061.Geometry MO136061.FourierDeficit
open MO136061.Normalized MO136061.SquareSpectrum MO136061.DeficitModes

namespace MO136061.DeficitEnergy
noncomputable section

def modes (N : ℕ) := (range (N+1)).filter (fun j => 3≤j ∧ Odd j)
def power (a b : ℕ → ℝ) (j : ℕ) := a j^2+(coefficients j-b j)^2

theorem full {N : ℕ} {a b : ℕ → ℝ} (ball : Ball N a b) :
    score N (-a) (coefficients-b) = ∑ j ∈ modes N, weight j*power a b j := by
  classical
  unfold score modes
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Pi.neg_apply,Pi.sub_apply,even_two.neg_pow,power]
  by_cases ok : 3≤j ∧ Odd j
  · rw [if_pos ok]
  rw [if_neg ok]
  have zero : a j=0 ∧ b j=0 ∧ coefficients j=0 := by
    by_cases jp : j=0
    · subst j; exact ⟨ball.1.1,ball.1.2.1,by norm_num [coefficients]⟩
    by_cases one : j=1
    · subst j; exact ⟨ball.1.2.2.1,ball.1.2.2.2.1,by norm_num [coefficients]⟩
    have e : Even j := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ok; omega
    obtain ⟨A,B⟩ := ball.1.2.2.2.2 j (by simpa using hj) (by omega) e
    refine ⟨A,B,?_⟩
    have nd : j%6≠3 := by rw [Nat.even_iff] at e; omega
    simp [coefficients,nd]
  simp [zero.1,zero.2.1,zero.2.2]

theorem estimates {N : ℕ} (hn : 3≤N) {a b : ℕ → ℝ} (ball : Ball N a b) (orient : a 3=0)
    (small : deficit (wave N a b)≤2) :
    let δ := deficit (wave N a b)
    (∀ j∈modes N, power a b j≤(cap j*δ)^2) ∧
    (∑ j ∈ modes N, power a b j)≤2*Real.sqrt (8*δ) := by
  let q := wave N a b
  let f := square-q
  let δ := deficit q
  have cq := continuous_wave N a b
  have fm : Measurable f := square_meas.sub cq.measurable
  have fb (t : ℝ) : |f t|≤2 := difference_bound ball.2 t
  have fa := continuous_abs.measurable.comp fm
  have fi := bounded_integrable fm fb
  have fai := bounded_integrable fa (fun t => (abs_abs _).le.trans (fb t))
  have z1 := difference (show 1≤N by omega) (by decide : Odd 1) ball
  have z3 := difference hn (by decide : Odd 3) ball
  have A : cosine f 1=0 := by simpa [ball.1.2.2.1] using z1.1
  have B : sine f 1=0 := by simpa [coefficients,ball.1.2.2.2.1] using z1.2
  have C : cosine f 3=0 := by simpa [orient] using z3.1
  have mf : DeficitModes.mass f=δ := rfl
  have caps (j : ℕ) (hj : j∈modes N) : power a b j≤(cap j*δ)^2 := by
    obtain ⟨mem,_,odd⟩ := mem_filter.mp hj
    obtain ⟨ac,bc⟩ := difference (by simpa using mem) odd ball
    have c := coordinate_cap fi fai A B C j odd
    change cosine f j= _ at ac; change sine f j= _ at bc
    simpa only [ac,bc,even_two.neg_pow,power,mf] using c
  refine ⟨caps,?_⟩
  have pos : 0≤δ := div_nonneg (intervalIntegral.integral_nonneg (by positivity)
    (fun t _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) Real.pi_pos.le
  by_cases zd : δ=0
  · have s := Finset.sum_le_sum (s:=modes N) (fun j hj => caps j hj)
    change (∑ j ∈ modes N, power a b j)≤2*Real.sqrt (8*δ)
    simpa only [zd,mul_zero,zero_pow (by decide : 2≠0),sum_const_zero,Real.sqrt_zero] using s
  have part : (∑ j ∈ modes N, power a b j)≤
      ∑ j ∈ range (N+1), (noConstant (cosine f) j^2+noConstant (sine f) j^2) := by
    have same (j : ℕ) (hj : j∈modes N) : power a b j=noConstant (cosine f) j^2+noConstant (sine f) j^2 := by
      obtain ⟨mem,le,odd⟩ := mem_filter.mp hj
      obtain ⟨ac,bc⟩ := difference (by simpa using mem) odd ball
      change cosine f j= _ at ac; change sine f j= _ at bc
      simp [power,noConstant,show j≠0 by omega,ac,bc]
    rw [Finset.sum_congr rfl same]
    exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  exact part.trans ((square_budget N cq ball.2).trans
    (mul_le_mul_of_nonneg_left (SquareMass.square_root cq ball.2 (lt_of_le_of_ne pos (Ne.symm zd)) small) (by norm_num)))

private theorem weights {j : ℕ} (h : 3≤j) : 0≤weight j ∧ weight j*cap j^2≤16/9 := by
  have hj : 3≤(j:ℝ) := by exact_mod_cast h
  have h2 : 9≤(j:ℝ)^2 := by nlinarith only [hj,sq_nonneg ((j:ℝ)-3)]
  have p : 0<(j:ℝ)^2-1 := by linarith only [h2]
  have c : 3*cap j≤(j:ℝ)+1 := by unfold cap; exact_mod_cast (show 3*((j+1)/3)≤j+1 by omega)
  have c0 : 0≤3*cap j := by unfold cap; positivity
  have sq := pow_le_pow_left₀ c0 c 2
  refine ⟨div_nonneg (by norm_num) p.le,?_⟩
  unfold weight; rw [div_mul_eq_mul_div,div_le_iff₀ p]
  nlinarith only [sq,mul_nonneg (sub_nonneg.mpr hj) (by linarith only [hj] : 0≤(j:ℝ)+1)]

private theorem low_count {N : ℕ} {x : ℝ} (p : 0<x) :
    (((modes N).filter (fun j : ℕ => (j:ℝ)≤5/x)).card:ℝ)≤5/(2*x) := by
  classical
  let T := 5/(2*x)
  have pos : 0≤T := by dsimp [T]; positivity
  have subset : (modes N).filter (fun j : ℕ => (j:ℝ)≤5/x) ⊆ (range ⌊T⌋₊).image (fun k => 2*k+3) := by
    intro j hj
    obtain ⟨M,cut⟩ := mem_filter.mp hj
    obtain ⟨_,le,odd⟩ := mem_filter.mp M
    obtain ⟨k,hk⟩ := odd
    have kv : 2*(k-1)+3=j := by omega
    refine mem_image.mpr ⟨k-1,mem_range.mpr ?_,kv⟩
    have cl : (j:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast hk
    have leT : (k:ℝ)≤T := by dsimp [T]; rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ p,cl] at cut; nlinarith only [cut,p]
    have nk := (Nat.le_floor_iff pos).mpr leT
    omega
  have card := (Finset.card_le_card subset).trans Finset.card_image_le
  rw [Finset.card_range] at card
  exact (show (((modes N).filter (fun j : ℕ => (j:ℝ)≤5/x)).card:ℝ)≤(⌊T⌋₊:ℝ) by exact_mod_cast card).trans (Nat.floor_le pos)

theorem bound {N : ℕ} (hn : 3≤N) {a b : ℕ → ℝ} (ball : Ball N a b) (orient : a 3=0)
    (small : deficit (wave N a b)≤85/1000) :
    score N (-a) (coefficients-b)≤(63/10)*deficit (wave N a b)*Real.sqrt (deficit (wave N a b)) := by
  classical
  let δ := deficit (wave N a b)
  have sm : δ≤85/1000 := small
  have pos : 0≤δ := div_nonneg (intervalIntegral.integral_nonneg (by positivity)
    (fun t _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) Real.pi_pos.le
  obtain ⟨caps,budget⟩ := estimates hn ball orient (by linarith only [small])
  rw [full ball]
  by_cases zd : δ=0
  · have zz : deficit (wave N a b)=0 := zd
    rw [zz]; simp only [mul_zero,Real.sqrt_zero]
    apply Finset.sum_nonpos
    intro j hj
    have c := caps j hj; rw [zz,mul_zero,zero_pow (by decide : 2≠0)] at c
    exact mul_nonpos_of_nonneg_of_nonpos (weights (mem_filter.mp hj).2.1).1 c
  let x := Real.sqrt δ
  have xp : 0<x := Real.sqrt_pos.mpr (lt_of_le_of_ne pos (Ne.symm zd))
  have sq : x^2=δ := Real.sq_sqrt pos
  let S := modes N
  let lower := S.filter (fun j : ℕ => (j:ℝ)≤5/x)
  let upper := S.filter (fun j : ℕ => ¬(j:ℝ)≤5/x)
  let f := fun j => weight j*power a b j
  have partition : (∑ j ∈ lower, f j)+(∑ j ∈ upper, f j)=∑ j ∈ S, f j := Finset.sum_filter_add_sum_filter_not _ _ _
  have low (j : ℕ) (hj : j∈lower) : f j≤(16/9)*δ^2 := by
    have M := (mem_filter.mp hj).1
    obtain ⟨wp,wc⟩ := weights (mem_filter.mp M).2.1
    have c := mul_le_mul_of_nonneg_left (caps j M) wp
    exact c.trans (by rw [mul_pow,←mul_assoc]; exact mul_le_mul_of_nonneg_right wc (sq_nonneg _))
  have ls := Finset.sum_le_sum low
  rw [Finset.sum_const,nsmul_eq_mul] at ls
  have cnt := mul_le_mul_of_nonneg_right (low_count (N:=N) xp) (by positivity : 0≤(16/9:ℝ)*δ^2)
  have l : (∑ j ∈ lower, f j)≤(40/9)*δ*x := by
    apply (ls.trans cnt).trans_eq
    rw [←sq]; field_simp; ring
  let K := (8:ℝ)*δ/(25-δ)
  have kp : 0≤K := div_nonneg (by positivity) (by linarith only [sm])
  have high (j : ℕ) (hj : j∈upper) : f j≤K*power a b j := by
    obtain ⟨M,out⟩ := mem_filter.mp hj
    have le : 3≤j := (mem_filter.mp M).2.1
    have jj : 3≤(j:ℝ) := by exact_mod_cast le
    have strict := (div_lt_iff₀ xp).mp (lt_of_not_ge out)
    have sq' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5) strict.le 2
    rw [mul_pow,sq] at sq'
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
    change 8/((j:ℝ)^2-1)≤8*δ/(25-δ)
    rw [div_le_div_iff₀ (by nlinarith only [jj,sq_nonneg ((j:ℝ)-3)]) (by linarith only [sm])]
    linarith only [sq']
  have us := Finset.sum_le_sum high
  rw [←Finset.mul_sum] at us
  have part : (∑ j ∈ upper, power a b j)≤∑ j ∈ modes N, power a b j :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have u := us.trans (mul_le_mul_of_nonneg_left (part.trans budget) kp)
  have root : Real.sqrt (8*δ)≤(283/100)*x := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤8)]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) xp.le
  have scalar : K≤(322/1000)*δ := by
    change 8*δ/(25-δ)≤_
    apply (div_le_iff₀ (by linarith only [sm])).mpr
    nlinarith only [mul_nonneg pos (sub_nonneg.mpr sm)]
  have fin := mul_le_mul scalar (mul_le_mul_of_nonneg_left root (by norm_num : (0:ℝ)≤2))
    (by positivity : 0≤2*Real.sqrt (8*δ)) (by positivity : 0≤(322/1000)*δ)
  change (∑ j ∈ S, f j)≤(63/10)*δ*x
  rw [←partition]
  nlinarith only [l,u,fin,mul_nonneg pos xp.le]

end
end MO136061.DeficitEnergy

end

section

/-! Quantitative distance of every competitive oriented polynomial from the square wave. -/

open Set Finset MeasureTheory MO136061.Geometry MO136061.FourierDeficit
open MO136061.Normalized MO136061.SquareSpectrum MO136061.SymmetricOptimizer

namespace MO136061.SquareCloseness
noncomputable section

private theorem point (q : ℝ → ℝ) (h : ∀ t, |q t|≤1) (t : ℝ) :
    Real.sin (3*t)*(square t-q t)=|Real.sin (3*t)| * |square t-q t| := by
  rw [SquareMass.weighted_identity h, mul_sub]
  unfold square; split_ifs with s
  · rw [abs_of_nonneg s,mul_one]
  · rw [abs_of_neg (lt_of_not_ge s),mul_neg_one]

theorem pairing {m N : ℕ} (hm : 2≤m) (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {a b : ℕ → ℝ} (ball : Ball N a b) :
    (115/100)*deficit (wave N a b)≤loss N coefficients b ∧
    loss N coefficients b≤(155/100)*deficit (wave N a b) := by
  let q := wave N a b
  let f := square-q
  let G := wave N 0 (fun j => weight j*coefficients j)
  let d := fun t : ℝ => |Real.sin (3*t)| * |f t|
  have cq := continuous_wave N a b
  have fm : Measurable f := square_meas.sub cq.measurable
  have fb (t : ℝ) : |f t|≤2 := difference_bound ball.2 t
  have fi := bounded_integrable fm fb
  have ai := bounded_integrable (continuous_abs.measurable.comp fm) (fun t => (abs_abs _).le.trans (fb t))
  have si : Continuous (fun t : ℝ => |Real.sin (3*t)|) := (Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs
  have di : IntervalIntegrable d volume 0 (2*Real.pi) := ai.continuousOn_mul si.continuousOn
  have prod := fi.mul_continuousOn (continuous_wave N 0 (fun j => weight j*coefficients j)).continuousOn
  have eq : mean (fun t => f t*G t)=loss N coefficients b := by
    rw [mean_wave N fi]; unfold loss
    apply Finset.sum_congr rfl
    intro j hj; simp only [Pi.zero_apply,zero_mul,zero_add]
    by_cases mode : j%6=3
    · have odd : Odd j := by rw [Nat.odd_iff]; omega
      have s := (DeficitModes.difference (by simpa using hj) odd ball).2
      change sine f j= _ at s
      rw [s]; ring
    · simp [coefficients,mode]
  have bounds (t : ℝ) : 115/100*d t≤f t*G t ∧ f t*G t≤155/100*d t := by
    have eq' : f t*G t=SquarePotential.ratio m (WeightedRule.y t)*d t := by
      dsimp only [G]; rw [SquarePotential.wave_eq lo hi]
      calc
        _ = SquarePotential.ratio m (WeightedRule.y t)*(Real.sin (3*t)*(square t-q t)) := by dsimp only [f,Pi.sub_apply]; ring
        _ = _ := by rw [point q ball.2]; rfl
    rw [eq']
    by_cases z : Real.sin (3*t)=0
    · simp [d,z]
    have yp : 0<WeightedRule.y t := sq_pos_of_ne_zero z
    obtain ⟨l,u⟩ := SquarePotential.bounds hm ⟨yp,(WeightedRule.yr t).2⟩
    have dn : 0≤d t := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    exact ⟨mul_le_mul_of_nonneg_right l dn,mul_le_mul_of_nonneg_right u dn⟩
  have l := intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi)
    (f:=fun t => (115/100)*d t) (g:=fun t => f t*G t) (di.const_mul _) prod (fun t => (bounds t).1)
  have u := intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi)
    (f:=fun t => f t*G t) (g:=fun t => (155/100)*d t) prod (di.const_mul _) (fun t => (bounds t).2)
  rw [intervalIntegral.integral_const_mul] at l u
  have left := div_le_div_of_nonneg_right l Real.pi_pos.le
  have right := div_le_div_of_nonneg_right u Real.pi_pos.le
  rw [mul_div_assoc] at left right
  rw [←eq]; exact ⟨left,right⟩

theorem score_bound {N : ℕ} (hn : 3≤N) {a b : ℕ → ℝ} (ball : Ball N a b) (orient : a 3=0) :
    3*score N a b≤2+2*b 3^2 := by
  let p := fun j => a j^2+b j^2
  have each (j : ℕ) (hj : j∈range (N+1)) :
      3*(weight j*p j)≤p j+(if j=3 then 2*b 3^2 else 0) := by
    by_cases three : j=3
    · subst j; norm_num [weight,p,orient]; linarith
    rw [if_neg three,add_zero]
    by_cases small : j<5
    · have zero : a j=0 ∧ b j=0 := by
        by_cases z : j=0
        · subst j; exact ⟨ball.1.1,ball.1.2.1⟩
        by_cases u : j=1
        · subst j; exact ⟨ball.1.2.2.1,ball.1.2.2.2.1⟩
        exact ball.1.2.2.2.2 j (by simpa using hj) (by omega) (by rw [Nat.even_iff]; omega)
      simp [p,zero.1,zero.2]
    have H : 5≤(j:ℝ) := by exact_mod_cast Nat.le_of_not_gt small
    have sq : 25≤(j:ℝ)^2 := by nlinarith only [H,sq_nonneg ((j:ℝ)-5)]
    have w : 3*weight j≤1 := by unfold weight; rw [←mul_div_assoc,div_le_iff₀ (by linarith only [sq])]; linarith only [sq]
    rw [←mul_assoc]
    exact mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) w
  have s := Finset.sum_le_sum each
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (mem_range.mpr (by omega : 3<N+1))] at s
  exact s.trans (add_le_add_left (FourierBall.budget ball) _)

private theorem bootstrap {δ L : ℝ} (dp : 0≤δ) (large : 19≤L) (small : δ≤85/1000)
    (ineq : (23/10-(63/10)*Real.sqrt δ)*δ ≤ (3255/1000)/L^2) : δ≤(185/100)/L^2 := by
  have lp : 0<L^2 := sq_pos_of_pos (by linarith only [large])
  have root := Real.sq_sqrt dp
  have rp := Real.sqrt_nonneg δ
  let D := δ*L^2
  have dp' : 0≤D := mul_nonneg dp lp.le
  have re := (le_div_iff₀ lp).mp ineq
  have re' : (23/10-(63/10)*Real.sqrt δ)*D≤3255/1000 := by dsimp only [D]; linarith only [re]
  have step (B r c : ℝ) (bh : δ≤B) (br : B≤r^2) (r0 : 0≤r) (c0 : 0<c)
      (num : 3255/1000≤c*(23/10-(63/10)*r)) (den : 0<23/10-(63/10)*r) : D≤c := by
    have x := (sq_le_sq₀ rp r0).mp (root.trans_le (bh.trans br))
    have mult := mul_le_mul_of_nonneg_right (show 23/10-(63/10)*r≤23/10-(63/10)*Real.sqrt δ by linarith only [x]) dp'
    exact le_of_mul_le_mul_left (by linarith only [mult,re',num] : (23/10-(63/10)*r)*D≤(23/10-(63/10)*r)*c) den
  have lift (c : ℝ) (hc : D≤c) : δ≤c/361 := by
    have sq : 361≤L^2 := by nlinarith only [large,sq_nonneg (L-19)]
    dsimp [D] at hc
    linarith only [hc,mul_le_mul_of_nonneg_left sq dp]
  have first := step _ (292/1000) (71/10) small (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have second := step _ (141/1000) (232/100) (lift _ first) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have third := step _ (81/1000) (185/100) (lift _ second) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (le_div_iff₀ lp).mpr third

/-- Every oriented polynomial at least as competitive as the reference
profile lies within the same explicit deficit at every cutoff N ≥ 105. -/
theorem competitive {m N : ℕ} (large : 19≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {a b : ℕ → ℝ} (ball : Ball N a b) (orient : a 3=0) (nonneg : 0≤b 3)
    {c : ℕ → ℝ} (reference : Ball N 0 (SineSpace.lift m c))
    (value : ((m:ℝ)+1)*c 0*Real.sin (ReferenceScore.halfstep m)=2*Real.cos (ReferenceScore.halfstep m))
    (comp : score N 0 (SineSpace.lift m c)≤score N a b) :
    deficit (wave N a b)≤(185/100)/((m:ℝ)+1)^2 := by
  let C := SineSpace.lift m c
  let L := (m:ℝ)+1
  let δ := deficit (wave N a b)
  have d0 : 0≤δ := div_nonneg (intervalIntegral.integral_nonneg (by positivity)
    (fun t _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) Real.pi_pos.le
  have hm : 2≤m := by omega
  have hn : 3≤N := by omega
  have L19 : (19:ℝ)≤L := by dsimp [L]; exact_mod_cast large
  have lp : 0<L^2 := sq_pos_of_pos (by linarith only [L19])
  have c3 : C 3=c 0 := by simp [C,SineSpace.lift,show 0<m by omega]
  have dc := ReferenceScore.deficit large value
  change 4/Real.pi-c 0<(105/100)/L^2 at dc
  have dref : deficit (wave N 0 C)=4/Real.pi-c 0 := by
    rw [SquareMass.value (continuous_wave _ _ _) reference.2,(DeficitModes.wave_coeff hn (by decide) reference.1.1 reference.1.2.1).2]
    change 4/Real.pi-C 3=_; rw [c3]
  have dw : δ=4/Real.pi-b 3 := by
    rw [show δ=4/Real.pi-sine (wave N a b) 3 from SquareMass.value (continuous_wave _ _ _) ball.2,
      (DeficitModes.wave_coeff hn (by decide) ball.1.1 ball.1.2.1).2]
  have dlim : (105/100)/L^2<(3/1000:ℝ) := by
    rw [div_lt_iff₀ lp]; nlinarith only [L19,sq_nonneg (L-19)]
  have cl : 127/100<c 0 := by
    have pi : (1273/1000:ℝ)<4/Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_d4])
    linarith only [pi,dc,dlim]
  have bound : c 0^2≤score N a b := by
    have nonneg' (j : ℕ) : 0≤weight j*((0:ℕ → ℝ) j^2+C j^2) := by
      by_cases z : j=0
      · subst j; simp [C,SineSpace.lift]
      have le : 1≤(j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
      exact mul_nonneg (div_nonneg (by norm_num) (by nlinarith only [le,sq_nonneg ((j:ℝ)-1)])) (by positivity)
    have h := Finset.single_le_sum (f:=fun j => weight j*((0:ℕ → ℝ) j^2+C j^2))
      (fun j _ => nonneg' j) (mem_range.mpr (by omega : 3<N+1))
    change weight 3*((0:ℕ → ℝ) 3^2+C 3^2)≤score N 0 C at h
    simpa only [Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add,c3,show weight 3=1 by norm_num [weight],one_mul] using h.trans comp
  have sb := score_bound hn ball orient
  have small : δ≤85/1000 := by
    have pi : 4/Real.pi<(1274/1000:ℝ) := (div_lt_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_gt_d4])
    have bc : (119/100:ℝ)≤b 3 := by
      have cr := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤127/100) cl.le 2
      apply (sq_le_sq₀ (by norm_num) nonneg).mp; linarith only [cr,sb,bound]
    linarith only [dw,bc,pi]
  have err := DeficitEnergy.bound hn ball orient small
  have p := pairing hm lo hi ball
  have r := pairing hm lo hi reference
  have e := polarization N coefficients a b
  have ref := polarization N coefficients 0 C
  have eq : score N (-a) (coefficients-b)=score N a (coefficients-b) := by simp [score]
  rw [eq] at err
  have ref_nonneg := nonneg_score (N:=N) (a:=(0:ℕ → ℝ)) (b:=coefficients-C) rfl
    (by simp [coefficients,C,SineSpace.lift])
  rw [dref] at r
  apply bootstrap d0 L19 small
  change (23/10-63/10*Real.sqrt δ)*δ≤3255/1000/L^2
  have rr : (155/100)*(4/Real.pi-c 0)≤(155/100)*((105/100)/L^2) := mul_le_mul_of_nonneg_left dc.le (by norm_num)
  have low : (115/100)*δ≤loss N coefficients b := p.1
  change _≤63/10*δ*Real.sqrt δ at err
  change score N 0 C≤_ at comp
  have cross : 2*loss N coefficients b-score N a (coefficients-b)≤2*loss N coefficients C := by
    linarith only [e,ref,ref_nonneg,comp]
  have r' : loss N coefficients C≤(155/100)*((105/100)/L^2) := r.2.trans rr
  calc
    _ ≤ 2*loss N coefficients b-score N a (coefficients-b) := by linarith only [low,err]
    _ ≤ 2*loss N coefficients C := cross
    _ ≤ 2*((155/100)*((105/100)/L^2)) := by linarith only [r']
    _ = _ := by ring

end
end MO136061.SquareCloseness

end

section

/-! Finite rational bounds on the square-wave deficit of every competitive polynomial. -/

open Finset MO136061.Normalized MO136061.SquareSpectrum MO136061.FourierDeficit MO136061.DeficitModes
open MO136061.Geometry MO136061.SymmetricOptimizer MO136061.DeficitEnergy
namespace MO136061.CertifiedDeficit
noncomputable section

def coefficient (m : ℕ) := ∑ i ∈ range m,ContactSystem.wt i/((ContactSystem.mult i:ℚ)^2)
def squareScore (m : ℕ) : ℚ := top^2*coefficient m
def caps (N : ℕ) (t : ℚ) := ∑ j ∈ modes N,max (ResidualBudget.w j-t) 0*((((j+1)/3:ℕ):ℚ))^2

theorem energy_bound {m N : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2) :
    score N 0 coefficients≤(squareScore m:ℝ) := by
  unfold score; simp only [Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add]
  rw [SineSpace.reduce_sum lo hi _ (fun j _ hn => by simp [coefficients,hn])]
  have id (k : ℕ) : weight (6*k+3)*coefficients (6*k+3)^2=
      (4/Real.pi)^2*((ContactSystem.wt k/((ContactSystem.mult k:ℚ)^2):ℚ):ℝ) := by
    simp only [coefficients,if_pos (show (6*k+3)%6=3 by omega),show (6*k+3)/6=k by omega,
      amplitude,weight,ContactSystem.wt,ContactSystem.mult]
    push_cast
    rw [show 6*(k:ℝ)+3=3*(2*(k:ℝ)+1) by ring,mul_pow,show (3:ℝ)^2=9 by norm_num]
    have h₁ : 0<2*(k:ℝ)+1 := by positivity
    have h₂ : 0<9*(2*(k:ℝ)+1)^2-1 := by nlinarith only [Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k:ℝ)]
    field_simp [Real.pi_ne_zero,h₁.ne',h₂.ne'] <;> ring
  simp_rw [id]; rw [←Finset.mul_sum]
  simp only [squareScore,coefficient,Rat.cast_mul,Rat.cast_pow,Rat.cast_sum]
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) pi_bounds.2 2)
  apply Finset.sum_nonneg; intro k _
  have t : 1≤(ContactSystem.mult k:ℚ) := by exact_mod_cast (show 1≤ContactSystem.mult k by unfold ContactSystem.mult; omega)
  have w : 0≤ContactSystem.wt k := by unfold ContactSystem.wt; exact div_nonneg (by norm_num) (by nlinarith only [t,sq_nonneg ((ContactSystem.mult k:ℚ)-1)])
  exact Rat.cast_nonneg.mpr (div_nonneg w (sq_nonneg (ContactSystem.mult k:ℚ)))

theorem delta_value {N : ℕ} (hn : 3≤N) {a b : ℕ → ℝ} (ball : Ball N a b) :
    deficit (wave N a b)=4/Real.pi-b 3 := by
  rw [SquareMass.value (continuous_wave _ _ _) ball.2,(DeficitModes.wave_coeff hn (by decide) ball.1.1 ball.1.2.1).2]

theorem initial {N : ℕ} (hn : 3≤N) {a b : ℕ → ℝ} (ball : Ball N a b) (oa : a 3=0) (ob : 0≤b 3)
    {J A : ℚ} (best : (J:ℝ)≤score N a b) (check : 2+2*(top-A)^2≤3*J) : deficit (wave N a b)≤(A:ℝ) := by
  have q := SquareCloseness.score_bound hn ball oa
  have cc : ((2+2*(top-A)^2:ℚ):ℝ)≤((3*J:ℚ):ℝ) := Rat.cast_le.mpr check
  push_cast at cc
  have bound : (top:ℝ)-A≤b 3 := by
    by_cases p : 0≤(top:ℝ)-A
    · apply (sq_le_sq₀ p ob).mp; linarith only [cc,q,best]
    · linarith only [not_le.mp p,ob]
  rw [delta_value hn ball]; linarith only [pi_bounds.2,bound]

theorem step {m N : ℕ} (hm : 2≤m) (lo : 6*m-3≤N) (hi : N≤6*m+2) {a b : ℕ → ℝ}
    (ball : Ball N a b) (oa : a 3=0) {J A B t h : ℚ} (best : (J:ℝ)≤score N a b)
    (prior : deficit (wave N a b)≤(A:ℝ)) (small : A≤2) (tp : 0≤t) (hp : 0≤h)
    (root : 32*A≤h^2) (check : squareScore m-J+t*h+caps N t*A^2≤(23/10)*B) :
    deficit (wave N a b)≤(B:ℝ) := by
  let δ := deficit (wave N a b)
  have d0 : 0≤δ := div_nonneg (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) Real.pi_pos.le
  have hn : 3≤N := by omega
  obtain ⟨point,budget⟩ := estimates hn ball oa (prior.trans (by exact_mod_cast small))
  have bound : 2*Real.sqrt (8*δ)≤(h:ℝ) := by
    have r : (32:ℝ)*A≤(h:ℝ)^2 := by exact_mod_cast root
    have z := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤8) d0)
    apply (sq_le_sq₀ (by positivity) (by exact_mod_cast hp)).mp
    nlinarith only [z,r,prior]
  have cmp (j : ℕ) (hj : j∈modes N) : weight j*power a b j≤
      (t:ℝ)*power a b j+((max (ResidualBudget.w j-t) 0*((((j+1)/3:ℕ):ℚ))^2:ℚ):ℝ)*(A:ℝ)^2 := by
    let w := max (weight j-(t:ℝ)) 0
    have p : 0≤power a b j := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have diff : weight j≤(t:ℝ)+w := by have := le_max_left (weight j-(t:ℝ)) 0; dsimp [w]; linarith
    have cap0 : 0≤cap j := Nat.cast_nonneg _
    have up := (point j hj).trans (pow_le_pow_left₀ (mul_nonneg cap0 d0) (mul_le_mul_of_nonneg_left prior cap0) 2)
    have r := (mul_le_mul_of_nonneg_right diff p).trans_eq (add_mul _ _ _)
    have z := r.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left up (le_max_right ..)))
    apply z.trans_eq; simp only [mul_pow,w,cap,ResidualBudget.w,weight]; push_cast; ring
  have c := Finset.sum_le_sum cmp
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul] at c
  have lim := (budget.trans bound)
  have ee : score N (-a) (coefficients-b)≤(t:ℝ)*h+(caps N t:ℝ)*(A:ℝ)^2 := by
    rw [DeficitEnergy.full ball]; apply c.trans
    apply add_le_add (mul_le_mul_of_nonneg_left lim (by exact_mod_cast tp)) 
    simp only [caps,Rat.cast_sum,le_refl]
  have eq : score N (-a) (coefficients-b)=score N a (coefficients-b) := by simp [score]
  rw [eq] at ee
  have cmp := polarization N coefficients a b
  have low := (SquareCloseness.pairing hm lo hi ball).1
  have sq := energy_bound lo hi
  have cfinal : ((squareScore m-J+t*h+caps N t*A^2:ℚ):ℝ)≤(((23/10)*B:ℚ):ℝ) := Rat.cast_le.mpr check
  push_cast at cfinal
  change 115/100*δ≤_ at low
  linarith only [ee,cmp,low,sq,best,cfinal]

end
end MO136061.CertifiedDeficit

end

section

/-! Projecting an aligned competitor onto the symmetric contact polynomial. -/

open Finset MO136061.Geometry MO136061.Normalized MO136061.FourierBall MO136061.FourierDeficit
open MO136061.DeficitModes MO136061.DeficitEnergy MO136061.ContactRows MO136061.SquareSpectrum
namespace MO136061.ProjectionBound
noncomputable section

def rotation := -Real.pi/6

theorem angle (k : ℕ) : Real.cos ((degree k:ℝ)*rotation)=0 ∧
    Real.sin ((degree k:ℝ)*rotation)= -((-1:ℝ)^k) := by
  have id : (degree k:ℝ)*rotation= -(Real.pi/2+(k:ℝ)*Real.pi) := by unfold degree rotation; push_cast; ring
  rw [id,Real.cos_neg,Real.sin_neg,Real.cos_add_nat_mul_pi,Real.sin_add_nat_mul_pi,
    Real.cos_pi_div_two,Real.sin_pi_div_two]; simp

theorem mode (a b : ℕ → ℝ) (k : ℕ) : FourierBall.cosine rotation a b (degree k)= -((-1:ℝ)^k)*b (degree k) ∧
    FourierBall.sine rotation a b (degree k)=((-1:ℝ)^k)*a (degree k) := by
  simp only [FourierBall.cosine,FourierBall.sine,(angle k).1,(angle k).2]; constructor <;> ring

def numerator (m : ℕ) (ρ a : ℕ → ℝ) := ∑ k ∈ range m,weight (degree k)*ρ k*a (degree k)
def pairing (m : ℕ) (ρ : ℕ → ℝ) := ∑ k ∈ range m,(ContactSystem.wt k:ℝ)*ρ k*((-1:ℝ)^k)/(ContactSystem.mult k:ℝ)
def slope (m : ℕ) (ρ : ℕ → ℝ) := ∑ k ∈ range m,(ContactSystem.wt k:ℝ)*|ρ k| * (ContactSystem.mult k:ℝ)

theorem bound {N m : ℕ} (lo : 6*m-3≤N) (hn : 3≤N) {ρ a b : ℕ → ℝ} (ball : Ball N a b) (ori : b 3=0)
    {D : ℝ} (d : deficit (wave N (FourierBall.cosine rotation a b) (FourierBall.sine rotation a b))≤D) (small : D≤2) :
    (4/Real.pi)*pairing m ρ-D*slope m ρ≤numerator m ρ a := by
  let A := FourierBall.cosine rotation a b
  let B := FourierBall.sine rotation a b
  have fb := rotated_ball ball rotation
  have a₃ : A 3=0 := by simpa [A,degree,ori] using (mode a b 0).1
  let δ := deficit (wave N A B)
  have pair := (DeficitEnergy.estimates hn fb a₃ (d.trans small)).1
  have pos : 0≤δ := div_nonneg (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) Real.pi_pos.le
  unfold pairing slope numerator
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro k hk
  have km := mem_range.mp hk
  have mem : degree k∈modes N := by
    apply mem_filter.mpr; unfold degree
    exact ⟨mem_range.mpr (by omega),by omega,⟨3*k+1,by omega⟩⟩
  let l := (ContactSystem.mult k:ℝ)
  have lp : 0<l := by dsimp [l,ContactSystem.mult]; positivity
  have same : cap (degree k)=l := by unfold cap; dsimp [l,ContactSystem.mult,degree]; exact_mod_cast (show (6*k+3+1)/3=2*k+1 by omega)
  have coeff : coefficients (degree k)=(4/Real.pi)/l := by
    simp [degree,coefficients,amplitude,l,ContactSystem.mult,show (6*k+3)/6=k by omega,show (6*k+3)%6=3 by omega]; rw [div_mul_eq_div_div]
  have up := pair (degree k) mem
  change A (degree k)^2+(coefficients (degree k)-B (degree k))^2≤(cap (degree k)*δ)^2 at up
  rw [same,coeff,show B (degree k)=((-1:ℝ)^k)*a (degree k) from (mode a b k).2] at up
  let u := (-1:ℝ)^k
  have sign : u^2=1 := by dsimp [u]; rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have e : |(4/Real.pi)/l-u*a (degree k)|≤l*D := by
    apply ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg lp.le pos)).mp ?_).trans (mul_le_mul_of_nonneg_left d lp.le)
    rw [sq_abs]; nlinarith only [up,sq_nonneg (A (degree k))]
  have diff : |u*((4/Real.pi)/l)-a (degree k)|≤l*D := by
    have id : u*((4/Real.pi)/l)-a (degree k)=u*((4/Real.pi)/l-u*a (degree k)) := by linear_combination (a (degree k))*sign
    have mag : |u|=1 := by simp [u]
    rw [id,abs_mul,mag,one_mul]; exact e
  have ww : (ContactSystem.wt k:ℝ)=weight (degree k) := by unfold ContactSystem.wt weight degree ContactSystem.mult; push_cast; ring
  have wpos : 0≤weight (degree k) := by
    have i : 3≤(degree k:ℝ) := by exact_mod_cast (show 3≤degree k by unfold degree; omega)
    exact div_nonneg (by norm_num) (by nlinarith only [i,sq_nonneg ((degree k:ℝ)-3)])
  have e := mul_le_mul_of_nonneg_left diff (abs_nonneg (ρ k))
  rw [←abs_mul] at e
  have final := mul_le_mul_of_nonneg_left ((le_abs_self _).trans e) wpos
  rw [ww]
  change 4/Real.pi*(weight (degree k)*ρ k*u/l)-D*(weight (degree k)*|ρ k| * l)≤_
  simp only [div_eq_mul_inv] at final ⊢
  linarith only [final]

end
end MO136061.ProjectionBound

end

section

/-! Linear and quadratic contact functionals for a near-optimal competitor. -/

open Finset MO136061.CertifiedGram MO136061.FiniteContact MO136061.ContactRows
open MO136061.Geometry MO136061.SineSpace MO136061.Normalized
namespace MO136061.ContactTables
noncomputable section

abbrev Vec := ℕ → ℝ
abbrev Mat := Table ℝ

def lin (k : ℕ) (t x : Vec) := ∑ i ∈ range k,t i*x i
def moment (m : ℕ) (ρ w : Vec) (i : ℕ) := ∑ l ∈ atoms m,w l*PositiveOrbits.moment (angle m ρ l) (freq i)
def kernel (m : ℕ) (ρ w : Vec) (n : ℕ) (s : Bool) (i j : ℕ) :=
  ∑ l ∈ atoms m,w l*block (angle m ρ l) n (if s then 1 else -1) (freq i) (freq j)
def sumWeight (m : ℕ) (w : Vec) := ∑ l ∈ atoms m,w l
def liftVec (m : ℕ) (ρ : Vec) := lift m ρ ∘ freq
def scalar (k : ℕ) (t : Vec) (x : Vec) := ∑ i ∈ range k,t i*x i^2
def diag (t : Vec) (i j : ℕ) := if i=j then t i else 0
def outer (x y : Vec) (i j : ℕ) := x i*y j

theorem form_lin (k : ℕ) (F : Mat) (x : Vec) : form k F x=lin k x (fun i => lin k (F i) x) := by
  simp [lin,form,Finset.mul_sum,mul_left_comm,mul_assoc]

theorem lin_add (k : ℕ) (a b x : Vec) : lin k (fun i => a i+b i) x=lin k a x+lin k b x := by
  simp [lin,add_mul,Finset.sum_add_distrib]
theorem lin_sub (k : ℕ) (a b x : Vec) : lin k (fun i => a i-b i) x=lin k a x-lin k b x := by
  simp [lin,sub_mul,Finset.sum_sub_distrib]
theorem lin_scale (k : ℕ) (c : ℝ) (a x : Vec) : lin k (fun i => c*a i) x=c*lin k a x := by
  simp [lin,Finset.mul_sum,mul_assoc]

theorem form_add (k : ℕ) (A B : Mat) (x : Vec) :
    form k (fun i j => A i j+B i j) x=form k A x+form k B x := by
  simp [form,add_mul,Finset.sum_add_distrib]
theorem form_sub (k : ℕ) (A B : Mat) (x : Vec) :
    form k (fun i j => A i j-B i j) x=form k A x-form k B x := by
  simp [form,sub_mul,Finset.sum_sub_distrib]
theorem form_scale (k : ℕ) (c : ℝ) (A : Mat) (x : Vec) :
    form k (fun i j => c*A i j) x=c*form k A x := by simp [form,Finset.mul_sum,mul_assoc]
theorem outer_lin (k : ℕ) (v w x : Vec) (i : ℕ) :
    lin k (outer v w i) x=v i*lin k w x := lin_scale .. 
theorem diag_lin {k i : ℕ} (h : i<k) (v x : Vec) : lin k (diag v i) x=v i*x i := by
  simp [lin,diag,ite_mul,mem_range.mpr h]
theorem form_diag (k : ℕ) (v x : Vec) : form k (diag v) x=scalar k v x := by
  unfold form scalar
  apply Finset.sum_congr rfl; intro i hi
  simp [diag,ite_mul,hi,pow_two,mul_assoc]
theorem form_outer (k : ℕ) (v w x : Vec) : form k (outer v w) x=lin k v x*lin k w x := by
  unfold form lin outer
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

theorem kernel_form (m k n : ℕ) (ρ w : Vec) (s : Bool) (x : Vec) :
    form k (kernel m ρ w n s) x=∑ l ∈ atoms m,w l*form k
      (fun i j => block (angle m ρ l) n (if s then 1 else -1) (freq i) (freq j)) x := by
  unfold form kernel
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm (s:=atoms m) (t:=range k)]
  apply Finset.sum_congr rfl; intro i hi; exact Finset.sum_comm

theorem linear_moment (m k : ℕ) (ρ w x y : Vec) : lin k (moment m ρ w) x=
    ∑ l ∈ atoms m,w l*PositiveOrbits.average (angle m ρ l) (PositiveOrbits.signal k x y) := by
  simp only [lin,moment,PositiveOrbits.trace,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem lift_value {m k : ℕ} (lo : 6*m-3≤2*k+1) {ρ : Vec} (r : Rule m ρ) (w : Vec) :
    lin k (moment m ρ w) (liftVec m ρ)=sumWeight m w := by
  rw [linear_moment (y:=0)]
  unfold sumWeight
  apply Finset.sum_congr rfl; intro l hl
  rw [PositiveOrbits.trace]
  have e := indexed_lift lo ρ (fun j z => PositiveOrbits.moment (angle m ρ l) (j:ℤ)*z) (by simp)
  change w l*(∑ i ∈ range k,PositiveOrbits.moment (angle m ρ l) (freq i)*(lift m ρ (freq i)))=w l
  rw [e]
  have d (j : ℕ) : (3:ℤ)∣(degree j:ℤ) := by unfold degree; push_cast; omega
  simp only [PositiveOrbits.moment,d,if_true,Int.cast_natCast]
  rw [Finset.sum_congr rfl (fun j _ => mul_comm _ (ρ j)),r.values l hl,mul_one]

theorem row {m k i : ℕ} (lo : 6*m-3≤2*k+1) {ρ : Vec} (r : Rule m ρ) (w : Vec) (n : ℕ) :
    lin k (kernel m ρ w n true i) (liftVec m ρ)=moment m ρ w i := by
  unfold lin kernel moment
  simp only [if_true,liftVec,Function.comp_apply,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]; simp only [←Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l hl
  congr 1
  rw [indexed_lift lo ρ (fun j z => block (angle m ρ l) n 1 (freq i) j*z) (by simp)]
  by_cases h : i%3=0
  · have e : freq i=degree (i/3) := by unfold freq degree; omega
    rw [e,ContactOptimum.on_axis r hl]
    simp [PositiveOrbits.moment,show (3:ℤ)∣(degree (i/3):ℤ) by unfold degree; push_cast; omega]
  · have d : ¬(3:ℤ)∣(freq i:ℤ) := by unfold freq; push_cast; omega
    simp [PositiveOrbits.moment,d,ContactOptimum.off_axis n i _ h]

theorem stationary {m k i : ℕ} (hi : 2*k+1≤6*m+2) (ii : i<k) {ρ : Vec} (r : Rule m ρ) {lam : ℝ} :
    moment m ρ (fun l => lam*mass m ρ l) i=lam*weight (freq i)*liftVec m ρ i := by
  unfold moment liftVec; simp only [Function.comp_apply,mul_assoc,←Finset.mul_sum]
  by_cases h : i%3=0
  · have e : freq i=degree (i/3) := by unfold freq degree; omega
    have p : i/3<m := by omega
    rw [e,lift_mode p]
    simp only [PositiveOrbits.moment,if_pos (show (3:ℤ)∣(degree (i/3):ℤ) by unfold degree; push_cast; omega),Int.cast_natCast,←r.weights (i/3) p,mul_assoc]
  · have d : ¬(3:ℤ)∣(freq i:ℤ) := by unfold freq; push_cast; omega
    simp [PositiveOrbits.moment,d,lift,show freq i%6≠3 by unfold freq; omega]

end
end MO136061.ContactTables

end

section

/-! Weighted first and second moments of the positive contact samples. -/

open Finset MO136061.ContactTables MO136061.ContactRows MO136061.CertifiedGram MO136061.FiniteContact
open MO136061.Geometry MO136061.Normalized
namespace MO136061.ContactVariance
noncomputable section

def extra (p : Vec) (l : ℕ) := 6*ContactDeficit.penalty (p l/6)
def values (m : ℕ) (ρ w : Vec) (f : ℝ → ℝ) := ∑ l ∈ atoms m,w l*PositiveOrbits.average (angle m ρ l) f

theorem product (m : ℕ) (ρ w : Vec) (f : ℝ → ℝ) :
    (∑ v ∈ (atoms m) ×ˢ range 6,(w v.1/6)*f (PositiveOrbits.point (angle m ρ v.1) v.2))=values m ρ w f := by
  rw [Finset.sum_product]
  unfold values
  apply Finset.sum_congr rfl; intro l _
  simp only [Prod.fst,Prod.snd]
  rw [←Finset.mul_sum]
  change (w l/6)*(∑ i ∈ range 6,_) = w l*((∑ i ∈ range 6,_)/6)
  ring

theorem constant (m : ℕ) (ρ w : Vec) (c : ℝ) :
    values m ρ w (fun _ => c)=c*sumWeight m w := by
  unfold values sumWeight
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _
  change w l*((∑ i ∈ range 6,c)/6)=c*w l
  simp; ring

theorem bound {m : ℕ} (ρ p : Vec) (f : ℝ → ℝ)
    (pos : ∀ l∈atoms m,0<p l ∧ p l<3) (one : sumWeight m p=1) (ball : ∀ t,f t≤1) :
    let x := values m ρ p f
    x≤1 ∧ values m ρ (extra p) (fun t => (f t-x)^2) ≤ (1+sumWeight m (extra p))*(1-x)^2 := by
  let Ω := (atoms m) ×ˢ range 6
  let w : ℕ × ℕ → ℝ := fun v => p v.1/6
  let q : ℕ × ℕ → ℝ := fun v => f (PositiveOrbits.point (angle m ρ v.1) v.2)
  let x := values m ρ p f
  have e : ∑ v ∈ Ω,w v*q v=x := product m ρ p f
  have norm : ∑ v ∈ Ω,w v=1 := by
    have t := product m ρ p (fun _ => 1)
    simp only [mul_one,constant,one,one_mul] at t; exact t
  have wp (v : ℕ × ℕ) (hv : v∈Ω) : 0<w v ∧ w v<1/2 := by
    obtain ⟨a,b⟩ := pos v.1 (mem_product.mp hv).1
    dsimp [w]; constructor <;> linarith
  have penalty (v : ℕ × ℕ) : ContactDeficit.penalty (w v)=extra p v.1/6 := by unfold w extra; ring
  have norm₂ : ∑ v ∈ Ω,ContactDeficit.penalty (w v)=sumWeight m (extra p) := by
    simp_rw [penalty]
    have t := product m ρ (extra p) (fun _ => 1)
    simp only [mul_one,constant,one_mul] at t; exact t
  have first : x≤1 := by
    rw [←e,←norm]
    exact Finset.sum_le_sum (fun v hv => (mul_le_mul_of_nonneg_left (ball _) (wp v hv).1.le).trans_eq (mul_one _))
  refine ⟨first,?_⟩
  have t := ContactDeficit.variance Ω w q wp norm (fun v _ => ball _)
  change (∑ v ∈ Ω,ContactDeficit.penalty (w v)*(q v-(∑ i ∈ Ω,w i*q i))^2)≤_ at t
  rw [e,norm₂] at t
  simp_rw [penalty] at t
  exact (product m ρ (extra p) (fun t => (f t-x)^2)).symm.le.trans t

theorem expand (m : ℕ) (ρ w : Vec) (f : ℝ → ℝ) (x : ℝ) :
    values m ρ w (fun t => (f t-x)^2)=values m ρ w (f*f)-2*x*values m ρ w f+x^2*sumWeight m w := by
  have e (l : ℕ) : PositiveOrbits.average (angle m ρ l) (fun t => (f t-x)^2)=
      PositiveOrbits.average (angle m ρ l) (f*f)-2*x*PositiveOrbits.average (angle m ρ l) f+x^2 := by
    let A := PositiveOrbits.average (angle m ρ l)
    have id : (fun t => (f t-x)^2)=f*f-(2*x) • f+(fun _ => x^2) := by funext t; simp; ring
    rw [id,map_add,map_sub,map_smul]
    change _+((∑ i ∈ range 6,x^2)/6)=_
    simp
  unfold values sumWeight
  simp_rw [e,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [Finset.mul_sum,Finset.mul_sum]
  congr 1
  · congr 1; apply Finset.sum_congr rfl; intro l _; ring
  · apply Finset.sum_congr rfl; intro l _; ring

theorem squares (m k : ℕ) (ρ w x y : Vec) :
    values m ρ w (PositiveOrbits.signal k x y*PositiveOrbits.signal k x y)=
      form k (kernel m ρ w 0 true) x+form k (kernel m ρ w 0 false) y := by
  simp only [values,PositiveOrbits.square,kernel_form,if_true,Bool.false_eq_true,if_false,mul_add,Finset.sum_add_distrib]

theorem bernstein {m k : ℕ} (ρ p : Vec) {a b : Vec} (pos : ∀ l∈atoms m,0≤p l)
    (one : sumWeight m p=1) (ball : Ball (2*k+1) a b) :
    form k (kernel m ρ p (2*k+1) true) (a ∘ freq)+form k (kernel m ρ p (2*k+1) false) (b ∘ freq)≤1 := by
  apply le_trans _ one.le
  rw [kernel_form,kernel_form,←Finset.sum_add_distrib]; unfold sumWeight
  apply Finset.sum_le_sum; intro l hl
  rw [←mul_add]
  exact (mul_le_mul_of_nonneg_left (sampled ball (angle m ρ l)) (pos l hl)).trans_eq (mul_one _)

end
end MO136061.ContactVariance

end

section

/-! The positive and negative frequency blocks for the nonlinear contact bound. -/

open Finset MO136061.ContactTables MO136061.ContactVariance MO136061.ContactRows MO136061.FiniteContact
open MO136061.CertifiedGram MO136061.Normalized MO136061.SineSpace MO136061.Geometry
namespace MO136061.AugmentedContact
noncomputable section

def correction (β γ Z : ℝ) (t c : Vec) (i j : ℕ) :=
  (1-β+γ*Z)*outer t t i j-γ*(outer t c i j+outer c t i j)

def matrix (m n : ℕ) (ρ p : Vec) (β γ lam : ℝ) (s : Bool) (i j : ℕ) :=
  β*kernel m ρ p n s i j+γ*kernel m ρ (extra p) 0 s i j-
    lam*diag (weight ∘ freq) i j+(if s then correction β γ (sumWeight m (extra p))
      (moment m ρ p) (moment m ρ (extra p)) i j else 0)

theorem correction_form (k : ℕ) (β γ Z : ℝ) (t c x : Vec) :
    form k (correction β γ Z t c) x=(1-β+γ*Z)*(lin k t x)^2-2*γ*(lin k t x)*(lin k c x) := by
  unfold correction
  rw [form_sub,form_scale,form_scale,form_add,form_outer,form_outer,form_outer]; ring

theorem correction_lin (k : ℕ) (β γ Z : ℝ) (t c x : Vec) (i : ℕ) :
    lin k (correction β γ Z t c i) x=(1-β+γ*Z)*t i*(lin k t x)-γ*(t i*lin k c x+c i*lin k t x) := by
  unfold correction
  rw [lin_sub,lin_scale,lin_scale,lin_add,outer_lin,outer_lin,outer_lin]; ring

theorem matrix_form (m n k : ℕ) (ρ p : Vec) (β γ lam : ℝ) (s : Bool) (x : Vec) :
    form k (matrix m n ρ p β γ lam s) x=
      β*form k (kernel m ρ p n s) x+γ*form k (kernel m ρ (extra p) 0 s) x-
      lam*scalar k (weight ∘ freq) x+(if s then (1-β+γ*sumWeight m (extra p))*(lin k (moment m ρ p) x)^2-
        2*γ*lin k (moment m ρ p) x*lin k (moment m ρ (extra p)) x else 0) := by
  unfold matrix; rw [form_add,form_sub,form_add,form_scale,form_scale,form_scale,form_diag]
  cases s with
  | false => simp [form]
  | true => simp only [if_true,correction_form]

theorem kill {m k : ℕ} (lo : 6*m-3≤2*k+1) (hi : 2*k+1≤6*m+2) {ρ : Vec} (r : Rule m ρ)
    (β γ lam : ℝ) (one : sumWeight m (fun l => lam*mass m ρ l)=1) {i : ℕ} (ii : i<k) :
    lin k (matrix m (2*k+1) ρ (fun l => lam*mass m ρ l) β γ lam true i) (liftVec m ρ)=0 := by
  let p := fun l => lam*mass m ρ l
  change lin k (matrix m (2*k+1) ρ p β γ lam true i) _=0
  unfold matrix; simp only [if_true]
  rw [lin_add,lin_sub,lin_add,lin_scale,lin_scale,lin_scale,diag_lin ii,correction_lin,
    row lo r,row lo r,lift_value lo r,lift_value lo r,one]
  have e : moment m ρ p i=lam*weight (freq i)*liftVec m ρ i := stationary hi ii r
  rw [e]; simp only [Function.comp_apply]; ring

theorem symmetric (m n : ℕ) (ρ p : Vec) (β γ lam : ℝ) (s : Bool) (i j : ℕ) :
    matrix m n ρ p β γ lam s i j=matrix m n ρ p β γ lam s j i := by
  have flip (s : ℝ) (u : ℤ) : Quadrature.moment s (-u)=Quadrature.moment s u := by
    simp only [Quadrature.moment,dvd_neg,Int.cast_neg,neg_mul,Real.cos_neg]
  have pair (d : ℕ) (w : Vec) : kernel m ρ w d s i j=kernel m ρ w d s j i := by
    unfold kernel
    apply Finset.sum_congr rfl; intro l _
    simp only [block]
    rw [show (freq j:ℤ)-freq i= -((freq i:ℤ)-freq j) by ring,flip,
      add_comm (freq j:ℤ) (freq i),mul_comm (freq j:ℝ) (freq i)]
  have d : diag (weight ∘ freq) i j=diag (weight ∘ freq) j i := by
    by_cases h : i=j
    · subst j; rfl
    · simp [ContactTables.diag,h,Ne.symm h]
  unfold matrix
  rw [pair n p,pair 0 (extra p),d]; cases s <;> simp only [if_true,if_false,Bool.false_eq_true,correction,outer] <;> ring

theorem total {m k : ℕ} (ρ p : Vec) (β γ lam : ℝ) {a b : Vec} (ball : Ball (2*k+1) a b) :
    let n := 2*k+1
    let x := a ∘ freq
    let y := b ∘ freq
    let f := PositiveOrbits.signal k x y
    let t := values m ρ p f
    let B := form k (kernel m ρ p n true) x+form k (kernel m ρ p n false) y
    form k (matrix m n ρ p β γ lam true) x+form k (matrix m n ρ p β γ lam false) y =
      β*B-lam*score n a b+(1-β)*t^2+γ*values m ρ (extra p) (fun z => (f z-t)^2) := by
  dsimp only
  let x := a ∘ freq
  let y := b ∘ freq
  let f := PositiveOrbits.signal k x y
  have id : score (2*k+1) a b=scalar k (weight ∘ freq) x+scalar k (weight ∘ freq) y := by
    rw [energy ball.1]; simp only [scalar,Function.comp_apply,x,y,mul_add,Finset.sum_add_distrib]
  have e (w : Vec) : lin k (moment m ρ w) x=values m ρ w f := linear_moment m k ρ w x y
  rw [matrix_form,matrix_form,id,ContactVariance.expand,squares]
  simp only [if_true,Bool.false_eq_true,if_false,add_zero]
  change _=_
  simp_rw [show (a ∘ freq)=x from rfl,show (b ∘ freq)=y from rfl,e]
  ring

def Strict (m k : ℕ) (ρ p : Vec) (β γ lam : ℝ) := ∀ (s : Bool) (x : Vec),
  0≤form k (fun i j => matrix m (2*(k+1)+1) ρ p β γ lam s (i+1) (j+1)) x ∧
  (form k (fun i j => matrix m (2*(k+1)+1) ρ p β γ lam s (i+1) (j+1)) x=0 → ∀ i<k,x i=0)

theorem nonnegative {k : ℕ} (A : Mat) (v x : Vec) (v0 : v 0≠0)
    (sym : ∀ i<k+1,∀ j<k+1,A i j=A j i) (ker : ∀ i<k+1,lin (k+1) (A i) v=0)
    (pos : ∀ z,0≤form k (fun i j => A (i+1) (j+1)) z) : 0≤form (k+1) A x := by
  let z := fun i => x i-(x 0/v 0)*v i
  have z0 : z 0=0 := by dsimp [z]; rw [div_mul_cancel₀ _ v0,sub_self]
  have e := bilinear_kernel (k+1) A x v (x 0/v 0) sym ker
  change form (k+1) A z=_ at e
  rw [←e,drop_first _ _ _ z0]; exact pos _

end
end MO136061.AugmentedContact

end

section

/-! Comparison at the full cutoff using the individual contact deficits. -/

open Finset MO136061.AugmentedContact MO136061.ContactTables MO136061.ContactVariance MO136061.ContactRows
open MO136061.SmallDegrees MO136061.FiniteContact MO136061.CertifiedGram MO136061.Normalized MO136061.Geometry MO136061.SineSpace MO136061.FourierBall
namespace MO136061.NearContact
noncomputable section

theorem projection_eq {k m : ℕ} (lo : 6*m-3≤2*k+1) (hi : 2*k+1≤6*m+2) {ρ : Vec} (rule : Rule m ρ)
    (lam : ℝ) (a b : Vec) :
    values m ρ (fun l => lam*mass m ρ l) (PositiveOrbits.signal k (a ∘ freq) (b ∘ freq))=
      lam*ProjectionBound.numerator m ρ a := by
  unfold values
  rw [←linear_moment]
  unfold lin
  have e (i : ℕ) (hi' : i∈range k) :
      moment m ρ (fun l => lam*mass m ρ l) i*(a ∘ freq) i=
        lam*(weight (freq i)*a (freq i)*lift m ρ (freq i)) := by
    rw [stationary hi (mem_range.mp hi') rule]; unfold liftVec; simp only [Function.comp_apply]; ring
  rw [Finset.sum_congr rfl e,←Finset.mul_sum,indexed_lift lo ρ (fun j z => weight j*a j*z) (by simp)]
  unfold ProjectionBound.numerator; congr 1; apply Finset.sum_congr rfl; intro j _; ring

theorem analytic {m k : ℕ} (lo : 6*m-3≤2*(k+1)+1) (hi : 2*(k+1)+1≤6*m+2) {ρ a b : Vec}
    (rule : Rule m ρ) (n0 : ρ 0≠0) {β γ lam xmin : ℝ} (βp : 0≤β) (βl : β<1) (γp : 0≤γ) (lp : 0≤lam)
    (one : sumWeight m (fun l => lam*mass m ρ l)=1)
    (pos : ∀ l∈atoms m,0<lam*mass m ρ l ∧ lam*mass m ρ l<3)
    (strict : AugmentedContact.Strict m k ρ (fun l => lam*mass m ρ l) β γ lam)
    (criterion : γ*(1+sumWeight m (extra (fun l => lam*mass m ρ l)))*(1-xmin)<(1-β)*(1+xmin))
    (ball : Ball (2*(k+1)+1) a b) (ori : b 3=0)
    (best : sumWeight m (mass m ρ)≤score (2*(k+1)+1) a b)
    (proj : xmin≤lam*ProjectionBound.numerator m ρ a) : ∀ j≤2*(k+1)+1,b j=0 := by
  let n := 2*(k+1)+1
  let x := a ∘ freq
  let y := b ∘ freq
  let p := fun l => lam*mass m ρ l
  let f := PositiveOrbits.signal (k+1) x y
  let t := values m ρ p f
  let M := 1+sumWeight m (extra p)
  let C := values m ρ (extra p) (fun z => (f z-t)^2)
  let B := form (k+1) (kernel m ρ p n true) x+form (k+1) (kernel m ρ p n false) y
  let F := matrix m n ρ p β γ lam
  let v := liftVec m ρ
  have v0 : v 0≠0 := by simpa [v,liftVec,freq,lift,show 0<m by omega] using n0
  have sym (i : ℕ) (_ : i<k+1) (j : ℕ) (_ : j<k+1) : F true i j=F true j i := AugmentedContact.symmetric ..
  have ker (i : ℕ) (h : i<k+1) : lin (k+1) (F true i) v=0 := kill lo hi rule β γ lam one h
  have sp := (strict false (fun i => y (i+1))).1
  have cp := nonnegative (F true) v x v0 sym ker (fun u => (strict true u).1)
  have sn : 0≤form (k+1) (F false) y := by rw [drop_first _ _ _ ori]; exact sp
  have eq : form (k+1) (F true) x+form (k+1) (F false) y=β*B-lam*score n a b+(1-β)*t^2+γ*C :=
    total ρ p β γ lam ball
  have hB : B≤1 := bernstein ρ p (fun l hl => (pos l hl).1.le) one ball
  have h := bound ρ p f pos one (fun z => (abs_le.mp (ball.2 z)).2.trans_eq' (by rw [show f=wave n a b from PositiveOrbits.realizes ball]))
  have hf : t≤1 ∧ C≤M*(1-t)^2 := h
  have tlo : xmin≤t := proj.trans_eq (projection_eq lo hi rule lam a b).symm
  have mt : 1≤lam*score n a b := by
    have e : sumWeight m p=lam*sumWeight m (mass m ρ) := by simp [p,sumWeight,Finset.mul_sum]
    rw [←one,e]; exact mul_le_mul_of_nonneg_left best lp
  have mp : 0≤M := by
    apply add_nonneg zero_le_one
    apply Finset.sum_nonneg; intro l hl; have h := pos l hl
    unfold extra ContactDeficit.penalty; change 0≤6*((p l/6)^2/(1-2*(p l/6)))
    apply mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) ?_); dsimp [p]; linarith only [h.2]
  have nonneg := add_nonneg cp sn
  rw [eq] at nonneg
  obtain ⟨sat,_⟩ := ContactDeficit.saturates (x:=t) (xmin:=xmin) (A:=lam*score n a b-t^2) (V:=B-t^2)
    tlo hf.1 βl βp γp mp criterion (by linarith only [mt]) (by linarith only [nonneg]) (by linarith only [hB]) hf.2
  have cz : C≤0 := by simpa [sat] using hf.2
  have top : form (k+1) (F true) x+form (k+1) (F false) y≤0 := by
    rw [eq,sat]; have u := mul_le_mul_of_nonneg_left hB βp
    have g := mul_nonpos_of_nonneg_of_nonpos γp cz
    linarith only [mt,u,g]
  have z := from_restricted (F true) (F false) v x y v0 ori sym ker
    (fun u => (strict true u).1) sp (strict false (fun i => y (i+1))).2 top
  intro j hj
  by_cases zero : j=0
  · simpa [zero] using ball.1.2.1
  by_cases one : j=1
  · simpa [one] using ball.1.2.2.2.1
  by_cases even : Even j
  · exact (ball.1.2.2.2.2 j hj (by omega) even).2
  rw [Nat.even_iff] at even
  have rep : freq ((j-3)/2)=j := by unfold freq; omega
  have result := z ((j-3)/2) (by omega)
  simpa only [y,Function.comp_apply,rep] using result

theorem phase_of_lower {m k N : ℕ} (lo : 6*m-3≤2*(k+1)+1) (hi : 2*(k+1)+1≤6*m+2) (low : 6*m-3≤N) (high : N≤2*(k+1)+2)
    {ρ a b : Vec} (rule : Rule m ρ) (nonzero : ρ 0≠0)
    (competitor : sumWeight m (mass m ρ)≤score N a b)
    {β γ lam xmin : ℝ} (βp : 0≤β) (βl : β<1) (γp : 0≤γ) (lp : 0≤lam)
    (one : sumWeight m (fun l => lam*mass m ρ l)=1) (pos : ∀ l∈atoms m,0<lam*mass m ρ l ∧ lam*mass m ρ l<3)
    (strict : AugmentedContact.Strict m k ρ (fun l => lam*mass m ρ l) β γ lam)
    (criterion : γ*(1+sumWeight m (extra (fun l => lam*mass m ρ l)))*(1-xmin)<(1-β)*(1+xmin))
    (projection : ∀ A B : Vec,Ball (2*(k+1)+1) A B → 0≤A 3 → B 3=0 →
      sumWeight m (mass m ρ)≤score (2*(k+1)+1) A B → xmin≤lam*ProjectionBound.numerator m ρ A)
    (ball : Ball N a b) (maximal : Maximal N a b) : Phased N a b := by
  obtain ⟨φ,oz,z⟩ := orient a b
  let n := 2*(k+1)+1
  let A := pad N (cosine φ a b)
  let B := pad N (sine φ a b)
  have big : Ball (n+1) A B := padded_ball high (rotated_ball ball φ)
  have even : Even (n+1) := ⟨k+2,by dsimp [n]; omega⟩
  obtain ⟨a0,b0⟩ := big.1.2.2.2.2 (n+1) le_rfl (by omega) even
  have w (t : ℝ) : wave (n+1) A B t=wave n A B t := by
    unfold wave; rw [Finset.sum_range_succ]; simp [a0,b0]
  have left : Ball n A B := ⟨⟨big.1.1,big.1.2.1,big.1.2.2.1,big.1.2.2.2.1,
    fun j h => big.1.2.2.2.2 j (by omega)⟩,fun t => w t ▸ big.2 t⟩
  have energy : score (n+1) A B=score n A B := by unfold score; rw [Finset.sum_range_succ]; simp [a0,b0]
  have exact_score : score (n+1) A B=score N a b := (padded_score high _ _).trans (rotate_score ..)
  have top : (∑ l ∈ atoms m,mass m ρ l)≤score N a b := competitor
  rw [←exact_score,energy] at top
  have three : B 3=0 := by
    by_cases h : 3≤N
    · simp [B,pad,h,z]
    · simp [B,pad,h]
  have ori : 0≤A 3 := by
    by_cases h : 3≤N
    · simpa [A,pad,h] using oz
    · simp [A,pad,h]
  have all := analytic lo hi rule nonzero βp βl γp lp one pos strict criterion left three top
    (projection A B left ori three top)
  refine ⟨φ,fun j hj => ?_⟩
  have le : j≤N := by simpa using hj
  have van : B j=0 := by
    by_cases h : j≤n
    · exact all j h
    · have id : j=n+1 := by dsimp [n] at *; omega
      simpa [id] using b0
  simpa [B,pad,le,sine,sub_eq_zero] using van

theorem phase {m k N : ℕ} (lo : 6*m-3≤2*(k+1)+1) (hi : 2*(k+1)+1≤6*m+2) (low : 6*m-3≤N) (high : N≤2*(k+1)+2)
    {ρ a b : Vec} (rule : Rule m ρ) (nonzero : ρ 0≠0)
    (feas : ∀ t,|∑ j ∈ range m,ρ j*Real.cos ((ContactSystem.mult j:ℝ)*t)|≤1)
    {β γ lam xmin : ℝ} (βp : 0≤β) (βl : β<1) (γp : 0≤γ) (lp : 0≤lam)
    (one : sumWeight m (fun l => lam*mass m ρ l)=1) (pos : ∀ l∈atoms m,0<lam*mass m ρ l ∧ lam*mass m ρ l<3)
    (strict : AugmentedContact.Strict m k ρ (fun l => lam*mass m ρ l) β γ lam)
    (criterion : γ*(1+sumWeight m (extra (fun l => lam*mass m ρ l)))*(1-xmin)<(1-β)*(1+xmin))
    (projection : ∀ A B : Vec,Ball (2*(k+1)+1) A B → 0≤A 3 → B 3=0 →
      sumWeight m (mass m ρ)≤score (2*(k+1)+1) A B → xmin≤lam*ProjectionBound.numerator m ρ A)
    (ball : Ball N a b) (maximal : Maximal N a b) : Phased N a b := by
  have endN : N≤6*m+2 := by omega
  have top : sumWeight m (mass m ρ)≤score N a b := by
    change (∑ l ∈ atoms m,mass m ρ l)≤_
    rw [←sharp low endN rule]
    exact maximal _ _ (feasible low endN ρ feas)
  exact phase_of_lower lo hi low high rule nonzero top βp βl γp lp one pos strict criterion projection ball maximal

end
end MO136061.NearContact

end

section

/-! Parseval and the evaluation bound for the parity-constrained angular bands. -/

open Polynomial Finset Complex MeasureTheory MO136061.GlobalFactor
open scoped ComplexConjugate

namespace MO136061.BandNorm
noncomputable section

def mass (f : ℝ → ℝ) := (∫ t in 0..2*Real.pi, f t)/(2*Real.pi)

private theorem norm_repr (k : ℕ) (P : ℂ[X]) (t : ℝ) :
    ‖band k P t‖=‖P.eval (phase t^2)‖ := by simp [band,norm_div,norm_pow,phase,Complex.norm_exp_ofReal_mul_I]

private theorem eval_repr (k : ℕ) (P : ℂ[X]) (hp : P.natDegree≤k) (z : ℂ) :
    P.eval z=∑ i ∈ range (k+1), P.coeff i*z^i := by
  conv_lhs => rw [P.as_sum_range' (k+1) (by omega)]
  simp only [eval_finsetSum,eval_monomial]

private def trig (q : ℤ) (b : ℂ) (t : ℝ) :=
  b.re*Real.cos (q*t)-b.im*Real.sin (q*t)

private theorem trig_cont (q : ℤ) (b : ℂ) : Continuous (trig q b) := by unfold trig; fun_prop

private theorem integrate (q : ℤ) (b : ℂ) :
    (∫ t in 0..2*Real.pi, trig q b t)=if q=0 then 2*Real.pi*b.re else 0 := by
  by_cases z : q=0
  · simp [z,trig,intervalIntegral.integral_const,smul_eq_mul]
  rw [if_neg z]
  let f := fun t : ℝ => b.re*Real.sin (q*t)+b.im*Real.cos (q*t)
  have der (t : ℝ) : HasDerivAt f ((q:ℝ)*trig q b t) t := by
    have dt := (hasDerivAt_id t).const_mul (q:ℝ)
    convert (((Real.hasDerivAt_sin _).comp t dt).const_mul b.re).add
      (((Real.hasDerivAt_cos _).comp t dt).const_mul b.im) using 1 <;>
      first | rfl | (dsimp [trig]; ring)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=2*Real.pi) (fun t _ => der t)
    ((continuous_const.mul (trig_cont q b)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at e
  have s : Real.sin (q*(2*Real.pi))=0 := by simpa using Real.sin_add_int_mul_two_pi 0 q
  have c : Real.cos (q*(2*Real.pi))=1 := by simpa using Real.cos_add_int_mul_two_pi 0 q
  simp only [f,s,c,mul_zero,Real.sin_zero,Real.cos_zero,mul_one,zero_add,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_left (Int.cast_ne_zero.mpr z)

theorem parseval (d : ℕ) (P : ℂ[X]) (hp : P.natDegree≤d) :
    mass (fun t => ‖band d P (3*t)‖^2)=∑ j ∈ range (d+1), ‖P.coeff j‖^2 := by
  let S := range (d+1)
  let a := P.coeff
  let v := fun (i j : ℕ) => (6:ℤ)*((i:ℤ)-j)
  let b := fun i j : ℕ => a i*conj (a j)
  have eq (t : ℝ) : ‖band d P (3*t)‖^2=∑ i ∈ S, ∑ j ∈ S, trig (v i j) (b i j) t := by
    rw [norm_repr,Complex.sq_norm]
    have nrm (z : ℂ) : Complex.normSq z=(z*conj z).re := by rw [Complex.mul_conj,Complex.ofReal_re]
    rw [nrm,eval_repr d P hp,map_sum]
    simp only [Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [OrbitNorm.cross,FejerRiesz.circle_value]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
      Complex.mul_im,I_re,I_im,mul_zero,zero_mul,sub_zero,mul_one,add_zero,zero_add]
    have angle : ((2*((i:ℤ)-j):ℤ):ℝ)*(3*t)=((v i j:ℤ):ℝ)*t := by dsimp [v]; push_cast; ring
    rw [angle]; rfl
  have hcont (i : ℕ) : Continuous (fun t => ∑ j ∈ S, trig (v i j) (b i j) t) :=
    continuous_finsetSum _ (fun j _ => trig_cont _ _)
  have row (i : ℕ) (hi : i∈S) :
      (∑ j ∈ S, (if v i j=0 then 2*Real.pi*(b i j).re else 0))=2*Real.pi*‖a i‖^2 := by
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [v,b,Complex.mul_conj,Complex.sq_norm]
    · intro j _ ne; rw [if_neg]; dsimp [v]; omega
  unfold mass
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum (f:=fun i t => ∑ j ∈ S, trig (v i j) (b i j) t)
    (fun i _ => (hcont i).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (f:=fun j t => trig (v _ j) (b _ j) t)
    (fun _ _ => (trig_cont _ _).intervalIntegrable _ _),integrate]
  rw [Finset.sum_congr rfl row,←Finset.mul_sum,mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*Real.pi≠0)]

theorem evaluation (d : ℕ) (P : ℂ[X]) (hp : P.natDegree≤d) (s : ℝ) :
    ‖band d P s‖^2≤((d:ℝ)+1)*mass (fun t => ‖band d P (3*t)‖^2) := by
  rw [parseval d P hp,norm_repr,eval_repr d P hp]
  have bound := norm_sum_le (range (d+1)) (fun j => P.coeff j*(phase s^2)^j)
  simp only [norm_mul,norm_pow,phase,Complex.norm_exp_ofReal_mul_I,one_pow,mul_one] at bound
  apply (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans
  have c := Finset.sum_mul_sq_le_sq_mul_sq (range (d+1)) (fun _ => (1:ℝ)) (fun j => ‖P.coeff j‖)
  simpa using c

def uniform (m : ℕ) : ℂ[X] := ∑ j ∈ range (m+1), monomial j (1/((m:ℂ)+1))

theorem uniform_degree (m : ℕ) : (uniform m).natDegree≤m := by
  apply natDegree_sum_le_of_forall_le
  intro j hj; exact (natDegree_monomial_le _).trans (by simpa using hj)

theorem uniform_mass (m : ℕ) : mass (fun t => ‖band m (uniform m) (3*t)‖^2)=1/((m:ℝ)+1) := by
  rw [parseval _ _ (uniform_degree m)]
  have den : ‖(m:ℂ)+1‖=(m:ℝ)+1 := by
    rw [show (m:ℂ)+1=(((m:ℝ)+1:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  simp only [uniform,finsetSum_coeff,coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
  have same (j : ℕ) (hj : j∈range (m+1)) :
      ‖if j<m+1 then 1/((m:ℂ)+1) else 0‖^2=(1/((m:ℝ)+1))^2 := by
    rw [if_pos (mem_range.mp hj),norm_div,norm_one,den]
  rw [Finset.sum_congr rfl same,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
  field_simp

end
end MO136061.BandNorm

end

section

/-! Real and complex polynomial descriptions of the adaptive contact kernel. -/

open Polynomial Complex Set Finset MeasureTheory MO136061.GlobalFactor MO136061.WeightedRule MO136061.BandNorm
open scoped ComplexConjugate

namespace MO136061.AdaptiveFrame
noncomputable section

def atom (r : ℝ) : ℂ[X] := X+C (1/(4*(r:ℂ)))*(X-1)^2
def linear : ℂ[X] := C (1/2)*(X+1)
def product : List ℝ → ℂ[X]
  | [] => 1
  | r::rs => atom r*product rs
def polynomial (rs : List ℝ) (e : ℕ) : ℂ[X] := product rs*linear^e
def envelope (rs : List ℝ) (e : ℕ) (s : ℝ) : ℝ :=
  Real.cos s^e*(Stieltjes.nodes rs).eval (Real.sin s^2)

theorem nodes_degree (rs : List ℝ) : (Stieltjes.nodes rs).natDegree≤rs.length := by
  induction rs with
  | nil => simp [Stieltjes.nodes]
  | cons r rs ih =>
    have h : (Stieltjes.factor r).natDegree≤1 := natDegree_sub_le_of_le (m:=1) (n:=1) (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp))
    exact natDegree_mul_le.trans ((Nat.add_le_add h ih).trans (by simp; omega))

theorem node_origin (rs : List ℝ) : (Stieltjes.nodes rs).eval 0=1 := by
  induction rs with | nil => simp [Stieltjes.nodes] | cons r rs ih => simp [Stieltjes.nodes,Stieltjes.factor,ih]

private theorem atom_degree (r : ℝ) : (atom r).natDegree≤2 := by
  have sub : (X-1:ℂ[X]).natDegree≤1 := natDegree_sub_le_of_le (m:=1) (n:=1) (by simp) (by simp)
  have d : ((X-1:ℂ[X])^2).natDegree≤2 := by rw [natDegree_pow]; omega
  unfold atom
  apply (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans d))

theorem size (rs : List ℝ) (e : ℕ) : (polynomial rs e).natDegree≤2*rs.length+e := by
  have prod : (product rs).natDegree≤2*rs.length := by
    induction rs with
    | nil => simp [product]
    | cons r rs ih => exact natDegree_mul_le.trans ((Nat.add_le_add (atom_degree _) ih).trans (by simp; omega))
  have lm : linear.natDegree≤1 := (natDegree_C_mul_le (1/2:ℂ) (X+1)).trans
    (natDegree_add_le_of_le (m:=1) (n:=1) (by simp) (by simp))
  apply natDegree_mul_le.trans (Nat.add_le_add prod ?_)
  rw [natDegree_pow]; simpa using Nat.mul_le_mul_left e lm

theorem origin (rs : List ℝ) (e : ℕ) : (polynomial rs e).eval 1=1 := by
  have prod : (product rs).eval 1=1 := by
    induction rs with | nil => simp [product] | cons r rs ih => simp [product,atom,ih]
  norm_num [polynomial,prod,linear]

theorem frame_cont (rs : List ℝ) (e : ℕ) : Continuous (envelope rs e) :=
  (Real.continuous_cos.pow e).mul ((Stieltjes.nodes rs).continuous.comp (Real.continuous_sin.pow 2))

private theorem values (s : ℝ) :
    (phase s)^2-1=2*I*(Real.sin s:ℂ)*phase s ∧ (phase s)^2+1=2*(Real.cos s:ℂ)*phase s := by
  rw [phase,FejerRiesz.circle_value]
  have tr : (Real.sin s:ℂ)^2+(Real.cos s:ℂ)^2=1 := by exact_mod_cast Real.sin_sq_add_cos_sq s
  constructor
  · ring_nf; rw [Complex.I_sq]; linear_combination tr
  · ring_nf; rw [Complex.I_sq]; linear_combination -tr

theorem represented (rs : List ℝ) (e : ℕ) (s : ℝ) (p : ∀ r∈rs, 0<r) :
    (envelope rs e s:ℂ)=band (2*rs.length+e) (polynomial rs e) s := by
  let z := phase s
  have zn : z≠0 := Complex.exp_ne_zero _
  have vals := values s
  have aa (r : ℝ) (hr : 0<r) : (atom r).eval (z^2)=(z^2)*((Stieltjes.factor r).eval (Real.sin s^2):ℝ) := by
    simp only [atom,Stieltjes.factor,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_pow,eval_one,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
    rw [show z^2-1=2*I*(Real.sin s:ℂ)*z from vals.1]
    field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.ne']; ring_nf; rw [Complex.I_sq]; ring
  have P : (product rs).eval (z^2)=z^(2*rs.length)*((Stieltjes.nodes rs).eval (Real.sin s^2):ℝ) := by
    induction rs with
    | nil => simp [product,Stieltjes.nodes]
    | cons r rs ih =>
      rw [product,eval_mul,aa _ (p _ (by simp)),ih (fun x hx => p x (List.mem_cons_of_mem _ hx))]
      simp only [Stieltjes.nodes,eval_mul,List.length_cons,Nat.mul_add,Nat.mul_one,pow_add,Complex.ofReal_mul]
      ring
  have L : linear.eval (z^2)=(Real.cos s:ℂ)*z := by
    simp only [linear,eval_mul,eval_C,eval_add,eval_X,eval_one]
    rw [show z^2+1=2*(Real.cos s:ℂ)*z from vals.2]; ring
  change (envelope rs e s:ℂ)=(polynomial rs e).eval (z^2)/z^(2*rs.length+e)
  rw [eq_div_iff (pow_ne_zero _ zn)]
  simp only [envelope,polynomial,eval_mul,eval_pow,Complex.ofReal_mul,Complex.ofReal_pow,P,L,pow_add,mul_pow]
  ring

def fullNodes (rs : List ℝ) (endpoint : Bool) : List ℝ := rs++rs++(if endpoint then [1] else [])
def parity (endpoint : Bool) : ℕ := if endpoint then 1 else 0

theorem full_length (rs : List ℝ) (e : Bool) : (fullNodes rs e).length=2*rs.length+parity e := by
  cases e <;> simp [fullNodes,parity] <;> omega

private theorem nodes_append (r s : List ℝ) : Stieltjes.nodes (r++s)=Stieltjes.nodes r*Stieltjes.nodes s := by
  induction r with
  | nil => simp [Stieltjes.nodes]
  | cons a r ih => simp [Stieltjes.nodes,ih,mul_assoc]

theorem real_square (rs : List ℝ) (e : Bool) (s : ℝ) :
    envelope rs (parity e) s^2=(Stieltjes.nodes (fullNodes rs e)).eval (Real.sin s^2) := by
  have h := Real.sin_sq_add_cos_sq s
  cases e
  · simp [envelope,parity,fullNodes,nodes_append,pow_two]
  · simp [envelope,parity,fullNodes,nodes_append,Stieltjes.nodes,Stieltjes.factor]
    linear_combination ((Stieltjes.nodes rs).eval (Real.sin s^2))^2*h

theorem zero_node (rs : List ℝ) (p : ∀ r∈rs, 0<r) {x : ℝ} (mem : x∈rs) :
    (Stieltjes.nodes rs).eval x=0 := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rcases List.mem_cons.mp mem with rfl|hr
    · simp [Stieltjes.nodes,Stieltjes.factor,(p x (by simp)).ne']
    · simp [Stieltjes.nodes,ih (fun t ht => p t (List.mem_cons_of_mem _ ht)) hr]

end
end MO136061.AdaptiveFrame

end

section

/-! A feasible interpolant at the certified nodes gives the full lower score without reconstructing its coefficients. -/

open Finset Set Polynomial MO136061.ContactRows MO136061.ContactTables MO136061.Normalized MO136061.SineSpace
open MO136061.IntervalForms MO136061.IntervalForms.Expr
namespace MO136061.ContactCompetitor
noncomputable section

theorem rotated (m : ℕ) (H : ℝ[X]) (hd : H.natDegree<m) :
    ∃ v : ℕ → ℝ,∀ t, (∑ j ∈ range m,v j*Real.cos ((ContactSystem.mult j:ℝ)*t))=Real.cos t*H.eval (Real.cos t^2) := by
  obtain ⟨c,h⟩ := SineSpace.expand H hd
  refine ⟨fun i => c i*(-1)^i,fun t => ?_⟩
  have angle (i : ℕ) : (2*(i:ℝ)+1)*(t+Real.pi/2)=(ContactSystem.mult i:ℝ)*t+Real.pi/2+(i:ℝ)*Real.pi := by
    unfold ContactSystem.mult; push_cast; ring
  have obs (i : ℕ) : Real.sin ((2*(i:ℝ)+1)*(t+Real.pi/2))=(-1:ℝ)^i*Real.cos ((ContactSystem.mult i:ℝ)*t) := by
    rw [angle,Real.sin_add_nat_mul_pi,Real.sin_add_pi_div_two]
  have e := h (t+Real.pi/2)
  simp only [SineSpace.signal,Real.sin_add_pi_div_two,obs,←mul_assoc] at e
  exact e

theorem score_modes {m N : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2) (v : ℕ → ℝ) :
    score N (lift m v) 0=∑ j ∈ range m,weight (degree j)*(v j)^2 := by
  simp only [score,Pi.zero_apply,zero_pow (by decide : 2≠0),add_zero]
  rw [SineSpace.reduce_sum lo hi _ (fun j _ hn => by simp [lift,hn])]
  apply Finset.sum_congr rfl; intro j hj
  rw [show 6*j+3=degree j from rfl,lift_mode (mem_range.mp hj)]

theorem lower {m N : ℕ} (hm : 0<m) (lo : 6*m-3≤N) (hi : N≤6*m+2) {ρ a b : Vec}
    (rule : Rule m ρ) (pts : ∀ l∈atoms m,0<point m ρ l ∧ point m ρ l≤1)
    (rs : List ℝ) (sz : rs.length=m) (pr : ∀ x∈rs,0<x) (sample : ∀ l∈atoms m,point m ρ l^2∈rs)
    (cap : ∀ y∈Icc (0:ℝ) 1,(Stieltjes.nodes rs).eval y∈Icc (0:ℝ) 2)
    (max : Maximal N a b) : sumWeight m (mass m ρ)≤score N a b := by
  let H := Stieltjes.interpolant rs (fun _ => 1)
  have hd : H.natDegree<m := (Stieltjes.degree _ _).trans_lt (by rw [sz]; omega)
  obtain ⟨c,h⟩ := rotated m H hd
  have fb : Ball N (lift m c) 0 := feasible lo hi c (fun t => by
    rw [h]; exact Stieltjes.feasible rs pr cap _ (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩))
  have ct (l : ℕ) (hl : l∈atoms m) : ∑ j ∈ range m,c j*Real.cos ((degree j:ℝ)*angle m ρ l)=1 := by
    obtain ⟨p,u⟩ := pts l hl
    have eq := h (3*angle m ρ l)
    simp only [ContactRows.scale,cos_point (abs_le.mpr ⟨by linarith only [p],u⟩)] at eq
    have factor := (Stieltjes.error_formula rs pr (sq_pos_of_pos p)).1
    rw [AdaptiveFrame.zero_node rs pr (sample l hl),zero_mul,Real.sqrt_sq p.le] at factor
    exact eq.trans (by change point m ρ l*(Stieltjes.interpolant rs (fun _ => 1)).eval (point m ρ l^2)=1; linarith only [factor])
  have id : (∑ j ∈ range m,weight (degree j)*ρ j*c j)=sumWeight m (mass m ρ) := by
    have e (j : ℕ) (hj : j∈range m) :=
      congrArg (· * c j) (rule.weights j (mem_range.mp hj))
    rw [Finset.sum_congr rfl e]; simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    unfold sumWeight
    apply Finset.sum_congr rfl; intro l hl
    rw [←Finset.mul_sum,Finset.sum_congr rfl (fun j _ => mul_comm _ (c j)),ct l hl,mul_one]
  have upperU : (∑ j ∈ range m,weight (degree j)*ρ j^2)=sumWeight m (mass m ρ) :=
    (score_modes lo hi _).symm.trans (sharp lo hi rule)
  have en := Finset.sum_nonneg (s:=range m) (f:=fun j => weight (degree j)*(c j-ρ j)^2) (fun j _ => by
    have z : 3≤(degree j:ℝ) := by exact_mod_cast (show 3≤degree j by unfold ContactRows.degree; omega)
    exact mul_nonneg (div_nonneg (by norm_num) (by nlinarith only [z,sq_nonneg ((degree j:ℝ)-3)])) (sq_nonneg _))
  have term (j : ℕ) : weight (degree j)*(c j-ρ j)^2=(weight (degree j)*c j^2)-2*(weight (degree j)*ρ j*c j)+weight (degree j)*ρ j^2 := by ring
  simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,id,upperU] at en
  apply le_trans _ (max _ _ fb)
  rw [score_modes lo hi]
  linarith only [en]

end
end MO136061.ContactCompetitor

end

section

/-! Subdivision of the squared nodal product for the feasible Stieltjes interpolant. -/

open Set Finset Polynomial MO136061.ContactTables MO136061.ContactRows MO136061.IntervalForms
open MO136061.AdaptiveFrame MO136061.Normalized
namespace MO136061.ContactNodes
noncomputable section

def sites (m : ℕ) := List.range (m/2)
def entry (m : ℕ) (ρ : Vec) (i : ℕ) := point m ρ (i+m%2)^2
def roots (m : ℕ) (ρ : Vec) := (sites m).map (entry m ρ)
def endpoint (m : ℕ) := decide (m%2=1)
def full (m : ℕ) (ρ : Vec) := fullNodes (roots m ρ) (endpoint m)
def base (m : ℕ) (b : ℕ → Box) (i : ℕ) := Expr.powBox (Expr.bound b (ContactSystem.node m (i+m%2))) 2
def inverseBox (m : ℕ) (b : ℕ → Box) (i : ℕ) := (base m b i).inv

theorem inverse_sound {m : ℕ} {ρ : Vec} {b : ℕ → Box} (env : ∀ i,(b i).Holds (ρ i))
    (pos : ∀ i∈sites m,0<(base m b i).lo) (i : ℕ) (hi : i∈sites m) :
    (inverseBox m b i).Holds (1/entry m ρ i) := Box.inv_holds (Expr.pow_sound (Expr.sound env _) 2) (pos i hi)

def fac (I : Box) (b : Box) := Secant.magnitude ((Box.point 1).sub (b.times I))
def bound (m : ℕ) (b : ℕ → Box) (l u : ℚ) :=
  let v := ((sites m).map (fun i => fac ⟨l,u⟩ (b i))).prod
  v^2*(if endpoint m then 1-l else 1)

theorem product_eval (xs : List ℝ) (y : ℝ) :
    (Stieltjes.nodes xs).eval y=(xs.map (fun r => 1-(1/r)*y)).prod := by
  induction xs with
  | nil => simp [Stieltjes.nodes]
  | cons a xs ih => simp [Stieltjes.nodes,Stieltjes.factor,ih]

theorem shape (m : ℕ) (ρ : Vec) (y : ℝ) :
    (Stieltjes.nodes (full m ρ)).eval y=
    ((Stieltjes.nodes (roots m ρ)).eval y)^2*(if endpoint m then 1-y else 1) := by
  simp only [product_eval,full,fullNodes,List.map_append,List.prod_append]
  cases endpoint m <;> simp [sq]

theorem product_bound (b : ℕ → Box) (v : ℕ → ℝ) (s : List ℕ) (l u : ℚ) {y : ℝ} (hy : (⟨l,u⟩:Box).Holds y)
    (env : ∀ i∈s,(b i).Holds (1/v i)) :
    |((s.map (fun i => 1-(1/v i)*y)).prod)| ≤ (((s.map (fun i => fac ⟨l,u⟩ (b i))).prod:ℚ):ℝ) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have f := Secant.abs_bound (Box.sub_holds (Box.exact_point 1) (Box.times_holds (env a (by simp)) hy))
    simp only [Rat.cast_one] at f
    simp only [List.map_cons,List.prod_cons,abs_mul,Rat.cast_mul]
    exact mul_le_mul f (ih (fun i hi => env i (List.mem_cons_of_mem _ hi))) (abs_nonneg _) ((abs_nonneg _).trans f)

theorem estimate {m : ℕ} (ρ : Vec) (b : ℕ → Box) (l u : ℚ) {y : ℝ} (unit : y∈Icc (0:ℝ) 1)
    (hy : (⟨l,u⟩:Box).Holds y) (env : ∀ i∈sites m,(b i).Holds (1/entry m ρ i)) :
    (Stieltjes.nodes (full m ρ)).eval y∈Icc (0:ℝ) (bound m b l u:ℝ) := by
  rw [shape]
  have q := product_bound b (entry m ρ) (sites m) l u hy env
  have eq : (Stieltjes.nodes (roots m ρ)).eval y=((sites m).map (fun i => 1-(1/entry m ρ i)*y)).prod := by
    simp [product_eval,roots,List.map_map,Function.comp_def]
  rw [←eq] at q
  have pow := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at pow
  unfold bound
  cases endpoint m
  · simp only [Bool.false_eq_true,if_false,mul_one,Rat.cast_pow]
    exact ⟨sq_nonneg _,pow⟩
  · simp only [if_true,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_one]
    exact ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr unit.2),
      mul_le_mul pow (sub_le_sub_left hy.1 1) (sub_nonneg.mpr unit.2) ((sq_nonneg _).trans pow)⟩

def check (m : ℕ) (b : ℕ → Box) : ℕ → ℚ → ℚ → Bool
  | 0,l,u => decide (bound m b l u≤2)
  | d+1,l,u => if bound m b l u≤2 then true else check m b d l ((l+u)/2) && check m b d ((l+u)/2) u

theorem checked {m : ℕ} (ρ : Vec) (b : ℕ → Box) (env : ∀ i∈sites m,(b i).Holds (1/entry m ρ i))
    {y : ℝ} (unit : y∈Icc (0:ℝ) 1) (d : ℕ) (l u : ℚ) (ok : check m b d l u=true) (hy : (⟨l,u⟩:Box).Holds y) :
    (Stieltjes.nodes (full m ρ)).eval y∈Icc (0:ℝ) 2 := by
  have direct (l u : ℚ) (hy : (⟨l,u⟩:Box).Holds y) (pass : bound m b l u≤2) := by
    have s := estimate ρ b l u unit hy env
    exact And.intro s.1 (s.2.trans (show (bound m b l u:ℝ)≤2 by exact_mod_cast pass))
  induction d generalizing l u with
  | zero => exact direct l u hy (of_decide_eq_true ok)
  | succ d ih =>
    change (if bound m b l u≤2 then true else _)=true at ok
    split_ifs at ok with c
    · exact direct l u hy c
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rcases le_total y (((l+u)/2:ℚ):ℝ) with left|right
    · exact ih _ _ a ⟨hy.1,left⟩
    · exact ih _ _ b ⟨right,hy.2⟩

theorem lower {m N : ℕ} (hm : 0<m) (lo : 6*m-3≤N) (hi : N≤6*m+2) {ρ a b : Vec}
    (r : Rule m ρ) (pts : ∀ l∈atoms m,0<point m ρ l ∧ point m ρ l≤1)
    (bnd : ℕ → Box) (env : ∀ i∈sites m,(bnd i).Holds (1/entry m ρ i))
    (d : ℕ) (cert : check m bnd d 0 1=true) (max : Maximal N a b) : sumWeight m (mass m ρ)≤score N a b := by
  have member (i : ℕ) (hi : i∈sites m) : i+m%2∈atoms m := by
    have t : i<m/2 := List.mem_range.mp hi
    apply Finset.mem_range.mpr; unfold ContactSystem.count; omega
  have inside (v : ℝ) (hv : v∈roots m ρ) : 0<v := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact sq_pos_of_pos (pts _ (member i hi)).1
  apply ContactCompetitor.lower hm lo hi r pts (full m ρ) _ _ _ _ max
  · rw [full,full_length]; simp only [roots,sites,List.length_map,List.length_range,endpoint,parity]
    by_cases odd : m%2=1 <;> simp [odd] <;> omega
  · intro v hv; cases h : endpoint m <;> simp [full,fullNodes,h] at hv <;> grind
  · intro l hl
    have sz : l<(m+1)/2 := mem_range.mp hl
    by_cases e : l<m%2
    · have endpt : endpoint m=true := by simp [endpoint]; omega
      have p : point m ρ l=1 := by simp [point,ContactSystem.node,e]
      simp [full,fullNodes,endpt,p]
    · have mem : point m ρ l^2∈roots m ρ := by
        refine List.mem_map.mpr ⟨l-m%2,List.mem_range.mpr (by omega),?_⟩
        simp [entry,Nat.sub_add_cancel (by omega : m%2≤l)]
      simp [full,fullNodes,mem]
  · intro y hy
    exact checked ρ bnd env hy d 0 1 cert (by simpa [Box.Holds] using hy)
end
end MO136061.ContactNodes

end

section

/-! Interval data for the corrected contact matrices, including the masses of the individual samples. -/

open Finset MO136061.IntervalForms MO136061.IntervalForms.Expr
open MO136061.ContactTables MO136061.ContactRows MO136061.ContactVariance MO136061.FiniteContact
open MO136061.CertifiedGram MO136061.Normalized MO136061.Geometry
namespace MO136061.NearMatrices
noncomputable section

def sumE (m : ℕ) := ContactSystem.addTerms (ContactSystem.mass m) (ContactSystem.count m)
theorem sum_value (m : ℕ) (ρ : Vec) : value ρ (sumE m)=sumWeight m (mass m ρ) := ContactSystem.terms ..
def recip (m : ℕ) (b : ℕ → Box) := (bound b (sumE m)).inv
def prob (m : ℕ) (b : ℕ → Box) (l : ℕ) := ((recip m b).times (bound b (ContactSystem.mass m l))).rounded
def denominator (x : Box) := (Box.point 6).sub ((Box.point 2).times x)
def penaltyBox (x : Box) := ((powBox x 2).times (denominator x).inv).rounded

theorem penalty_id (p : Vec) (l : ℕ) (u : p l<3) : extra p l=(p l)^2/(6-2*p l) := by
  unfold extra ContactDeficit.penalty; field_simp [show 1-2*(p l/6)≠0 by linarith,show 6-2*p l≠0 by linarith]

theorem prob_holds {m : ℕ} {ρ : Vec} {b : ℕ → Box} (env : ∀ k,(b k).Holds (ρ k))
    (pos : 0<(bound b (sumE m)).lo) (l : ℕ) :
    (prob m b l).Holds ((1/sumWeight m (mass m ρ))*mass m ρ l) := by
  have h := Box.inv_holds (Expr.sound env (sumE m)) pos
  rw [sum_value] at h
  exact Box.rounded_holds (Box.times_holds h (Expr.sound env _))

theorem penalty_holds {x : Box} {p : Vec} (l : ℕ) (xp : x.Holds (p l)) (den : 0<(denominator x).lo) :
    (penaltyBox x).Holds (extra p l) := by
  have six : (Box.point 6).Holds (6:ℝ) := by exact_mod_cast Box.exact_point 6
  have two : (Box.point 2).Holds (2:ℝ) := by exact_mod_cast Box.exact_point 2
  have e : (denominator x).Holds (6-2*p l) := Box.sub_holds six (Box.times_holds two xp)
  have gt : (0:ℝ)<(denominator x).lo := by exact_mod_cast den
  rw [penalty_id p l (by linarith only [gt.trans_le e.1]),div_eq_mul_inv,←one_div]
  exact Box.rounded_holds (Box.times_holds (pow_sound xp 2) (Box.inv_holds e den))

def coef (m : ℕ) (ρ w : Vec) (k : ℕ) := ∑ l ∈ atoms m,w l*Real.cos ((k:ℝ)*(3*angle m ρ l))
def muBox (m : ℕ) (b w : ℕ → Box) (k : ℕ) :=
  let z := fun l => ((w l).times (bound b (ContactSystem.jet (ContactSystem.node m l) k).1)).rounded
  (⟨∑ l ∈ atoms m,(z l).lo,∑ l ∈ atoms m,(z l).hi⟩ : Box)

theorem mu_sound {m : ℕ} {ρ w : Vec} {b W : ℕ → Box} (env : ∀ i,(b i).Holds (ρ i))
    (pw : ∀ l∈atoms m,(W l).Holds (w l)) (pts : ∀ l∈atoms m,|point m ρ l|≤1) (k : ℕ) :
    (muBox m b W k).Holds (coef m ρ w k) := by
  let z := fun l => ((W l).times (bound b (ContactSystem.jet (ContactSystem.node m l) k).1)).rounded
  have each (l : ℕ) (hl : l∈atoms m) : (z l).Holds (w l*Real.cos ((k:ℝ)*(3*angle m ρ l))) := by
    have eq := (ContactSystem.trig ρ _ _ (cos_point (pts l hl)).symm k).1
    rw [←eq]; exact Box.rounded_holds (Box.times_holds (pw l hl) (Expr.sound env _))
  change ((∑ l ∈ atoms m,(z l).lo:ℚ):ℝ)≤_ ∧ _≤((∑ l ∈ atoms m,(z l).hi:ℚ):ℝ)
  simp only [Rat.cast_sum,coef]
  exact ⟨Finset.sum_le_sum (fun l hl => (each l hl).1),Finset.sum_le_sum (fun l hl => (each l hl).2)⟩

def datum (lam : ℝ) (P Z : ℕ → ℝ) : ℕ → ℝ
  | 0 => lam
  | i+1 => if i%2=0 then P (i/2) else Z (i/2)
def observed (z : Bool) (j : ℤ) : Expr := if (3:ℤ)∣j then
  var (1+2*(j.natAbs/3)+(if z then 1 else 0)) else 0

theorem observation (m : ℕ) (ρ p w : Vec) (lam : ℝ) (z : Bool) (j : ℤ) :
    value (datum lam (coef m ρ p) (coef m ρ w)) (observed z j)=
      ∑ l ∈ atoms m,(if z then w l else p l)*PositiveOrbits.moment (angle m ρ l) j := by
  by_cases h : (3:ℤ)∣j
  · obtain ⟨t,rfl⟩ := h
    have e : (3*t).natAbs/3=t.natAbs := by rw [Int.natAbs_mul]; simp
    have key (s : ℝ) : Real.cos ((t.natAbs:ℝ)*(3*s))=Real.cos (((3*t:ℤ):ℝ)*s) := by
      cases t with
      | ofNat v => simp; congr 1; ring
      | negSucc v =>
        simp only [Int.natAbs_negSucc,Int.cast_mul,Int.cast_negSucc,Int.cast_ofNat,Nat.cast_succ]
        push_cast
        rw [show (3:ℝ)*(-((v:ℝ)+1))*s= -(((v:ℝ)+1)*(3*s)) by ring,Real.cos_neg]
    simp at key
    simp only [observed,PositiveOrbits.moment,dvd_mul_right,if_true,e,value_var]
    cases z <;> simp [datum,coef,Nat.add_comm 1 (2*_),key,show ∀ k : ℕ,(2*k+1)%2=1 by omega,show ∀ k : ℕ,(2*k+1)/2=k by omega]
  · simp [observed,PositiveOrbits.moment,h]

def base (n : ℕ) (s z : Bool) (i j : ℕ) : Expr :=
  let a := freq i
  let b := freq j
  let r : ℚ := (a:ℚ)*b/(n:ℚ)^2
  num ((1+r)/2)*observed z ((a:ℤ)-b)+num ((if s then 1 else -1)*((1-r)/2))*observed z ((a:ℤ)+b)

theorem base_eq (m n : ℕ) (ρ p w : Vec) (lam : ℝ) (s z : Bool) (i j : ℕ) :
    value (datum lam (coef m ρ p) (coef m ρ w)) (base n s z i j)=kernel m ρ (if z then w else p) n s i j := by
  have even (u : ℤ) (eu : Even u) (a : ℝ) : PositiveOrbits.moment a u=Quadrature.moment a u := by
    have q : (3:ℤ)∣u ↔ (6:ℤ)∣u := by obtain ⟨d,e⟩ := eu; omega
    simp only [PositiveOrbits.moment,Quadrature.moment,q]
  have ea : Even ((freq i:ℤ)-freq j) := ⟨(i:ℤ)-j,by unfold freq; push_cast; ring⟩
  have eb : Even ((freq i:ℤ)+freq j) := ⟨(i:ℤ)+j+3,by unfold freq; push_cast; ring⟩
  simp only [base,value_add,value_mul,value_num,observation,even _ ea,even _ eb,Finset.mul_sum,←Finset.sum_add_distrib,kernel]
  apply Finset.sum_congr rfl; intro l _
  cases s <;> cases z <;> simp [block] <;> ring

def corrected (n : ℕ) (β γ : ℚ) (s : Bool) (i j : ℕ) : Expr :=
  let t := fun i => observed false (freq i)
  let w := fun i => observed true (freq i)
  num β*base n s false i j+num γ*base 0 s true i j-var 0*(if i=j then num (8/((freq i:ℚ)^2-1)) else 0)+
    (if s then (1-num β+num γ*observed true 0)*t i*t j-num γ*(t i*w j+w i*t j) else 0)

theorem corrected_eq (m n : ℕ) (ρ p : Vec) (lam : ℝ) (β γ : ℚ) (s : Bool) (i j : ℕ) :
    value (datum lam (coef m ρ p) (coef m ρ (extra p))) (corrected n β γ s i j)=AugmentedContact.matrix m n ρ p β γ lam s i j := by
  let d := datum lam (coef m ρ p) (coef m ρ (extra p))
  have e₀ : value d (observed true 0)=sumWeight m (extra p) := by
    rw [observation]; simp [sumWeight,PositiveOrbits.moment]
  have e₁ (i : ℕ) : value d (observed false (freq i))=moment m ρ p i := observation .. 
  have e₂ (i : ℕ) : value d (observed true (freq i))=moment m ρ (extra p) i := observation ..
  have ed : value d (if i=j then num (8/((freq i:ℚ)^2-1)) else 0)=ContactTables.diag (weight ∘ freq) i j := by
    by_cases eq : i=j <;> simp [eq,ContactTables.diag,weight]
  change value d (corrected n β γ s i j)=_
  cases s <;> simp only [corrected,AugmentedContact.matrix,AugmentedContact.correction,outer,if_true,Bool.false_eq_true,if_false,
    value_add,value_sub,value_mul,value_num,value_0,value_1,ed,e₀,e₁,e₂,show value d (var 0)=lam from rfl,
    show ∀ n s z, value d (base n s z i j)=kernel m ρ (if z then extra p else p) n s i j from fun n s z => base_eq ..] <;> ring

def raw (m : ℕ) (b : ℕ → Box) : ℕ → Box
  | 0 => recip m b
  | i+1 => let p := prob m b
           if i%2=0 then muBox m b p (i/2) else muBox m b (fun l => penaltyBox (p l)) (i/2)

theorem raw_sound {m : ℕ} {ρ : Vec} {b : ℕ → Box} (env : ∀ i,(b i).Holds (ρ i))
    (sp : 0<(bound b (sumE m)).lo) (dp : ∀ l∈atoms m,0<(denominator (prob m b l)).lo)
    (pts : ∀ l∈atoms m,|point m ρ l|≤1) :
    let lam := 1/sumWeight m (mass m ρ)
    let p := fun l => lam*mass m ρ l
    ∀ i,(raw m b i).Holds (datum lam (coef m ρ p) (coef m ρ (extra p)) i) := by
  dsimp only
  intro i; cases i with
  | zero =>
    have e := Box.inv_holds (Expr.sound env (sumE m)) sp
    rw [sum_value] at e; exact e
  | succ i =>
    simp only [raw,datum]
    split_ifs
    · exact mu_sound env (fun l _ => prob_holds env sp l) pts _
    · exact mu_sound env (fun l hl => penalty_holds l (prob_holds env sp l) (dp l hl)) pts _

def table (n : ℕ) (β γ : ℚ) (b : ℕ → Box) (s : Bool) (i j : ℕ) := bound b (corrected n β γ s (i+1) (j+1))

theorem strict {m k : ℕ} (ρ p : Vec) (lam : ℝ) (β γ : ℚ) (b : ℕ → Box)
    (h : ∀ i,(b i).Holds (datum lam (coef m ρ p) (coef m ρ (extra p)) i))
    (test : ∀ s,check k (table (2*(k+1)+1) β γ b s)=true) :
    AugmentedContact.Strict m k ρ p β γ lam := by
  intro s x
  apply CertifiedGram.sound (b:=table (2*(k+1)+1) β γ b s)
  · intro i _ j _; rw [←corrected_eq]; exact Expr.sound h _
  · intro i _ j _; exact AugmentedContact.symmetric ..
  · exact test s

end
end MO136061.NearMatrices

end

section

/-! Converting the square-wave deficit and interval bounds into a certified projection. -/

open Finset MO136061.ContactTables MO136061.ContactRows MO136061.ContactVariance MO136061.NearMatrices
open MO136061.IntervalForms MO136061.IntervalForms.Expr MO136061.Normalized MO136061.Geometry
namespace MO136061.NearBounds
noncomputable section

def pairE (m : ℕ) := ContactSystem.addTerms (fun k =>
  num (ContactSystem.wt k*(-1)^k/(ContactSystem.mult k:ℚ))*var k) m
def slopeUpper (m : ℕ) (b : ℕ → Box) := ∑ k ∈ range m,
  ContactSystem.wt k*Secant.magnitude (b k)*(ContactSystem.mult k:ℚ)

theorem pair_eq (ρ : Vec) (m : ℕ) : value ρ (pairE m)=ProjectionBound.pairing m ρ := by
  rw [pairE,ContactSystem.terms]
  apply Finset.sum_congr rfl; intro k _; simp; ring

theorem slope_le {ρ : Vec} {b : ℕ → Box} (env : ∀ i,(b i).Holds (ρ i)) (m : ℕ) :
    ProjectionBound.slope m ρ≤(slopeUpper m b:ℝ) := by
  unfold slopeUpper ProjectionBound.slope; push_cast
  apply Finset.sum_le_sum; intro k _
  have h : 1≤(ContactSystem.mult k:ℝ) := by exact_mod_cast (show 1≤ContactSystem.mult k by unfold ContactSystem.mult; omega)
  have w : 0≤(ContactSystem.wt k:ℝ) := by
    simp only [ContactSystem.wt]; push_cast
    exact div_nonneg (by norm_num) (by nlinarith only [h,sq_nonneg ((ContactSystem.mult k:ℝ)-1)])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Secant.abs_bound (env k)) w) (Nat.cast_nonneg _)

theorem projection {m N : ℕ} (lo : 6*m-3≤N) (hn : 3≤N) {ρ a b : Vec} {u : ℕ → Box}
    (env : ∀ i,(u i).Holds (ρ i)) (ball : Ball N a b) (oa : 0≤a 3) (ob : b 3=0)
    (best : sumWeight m (mass m ρ)≤score N a b)
    {J U P G D X : ℚ}
    (lower : J≤(bound u (sumE m)).lo) (upper : (bound u (sumE m)).hi≤U)
    (pair : P≤(bound u (pairE m)).lo) (slope : slopeUpper m u≤G)
    (jp : 0<J) (pp : 0≤P) (dp : 0≤D) (small : D≤2) (xp : 0≤X)
    (test : X*U≤CertifiedDeficit.bottom*P-D*G)
    (delta : ∀ A B : Vec,Ball N A B → A 3=0 → 0≤B 3 → (J:ℝ)≤score N A B →
      FourierDeficit.deficit (wave N A B)≤(D:ℝ)) :
    (X:ℝ)≤(1/sumWeight m (mass m ρ))*ProjectionBound.numerator m ρ a := by
  let A := FourierBall.cosine ProjectionBound.rotation a b
  let B := FourierBall.sine ProjectionBound.rotation a b
  have fb : Ball N A B := FourierBall.rotated_ball ball _
  have m₀ := ProjectionBound.mode a b 0
  have a0 : A 3=0 := by simpa [A,degree,ob] using m₀.1
  have b0 : 0≤B 3 := by simpa [B,degree] using (show 0≤FourierBall.sine ProjectionBound.rotation a b (degree 0) by rw [m₀.2]; simpa [degree] using oa)
  have sb := Box.inside (Expr.sound env (sumE m)) lower upper
  rw [sum_value] at sb
  have opt : (J:ℝ)≤score N A B := by rw [show score N A B=score N a b from FourierBall.rotate_score ..]; exact sb.1.trans best
  have d := delta A B fb a0 b0 opt
  have q := ProjectionBound.bound (ρ:=ρ) lo hn ball ob d (by exact_mod_cast small)
  have mp : (P:ℝ)≤ProjectionBound.pairing m ρ := by
    rw [←pair_eq]
    exact (show (P:ℝ)≤_ by exact_mod_cast pair).trans (Expr.sound env (pairE m)).1
  have sg := (slope_le env m).trans (show (slopeUpper m u:ℝ)≤G by exact_mod_cast slope)
  have left := mul_le_mul CertifiedDeficit.pi_bounds.1 mp (by exact_mod_cast pp) (by positivity : (0:ℝ)≤4/Real.pi)
  have right := mul_le_mul_of_nonneg_left sg (by exact_mod_cast dp : 0≤(D:ℝ))
  have chk : (X:ℝ)*U≤(CertifiedDeficit.bottom:ℝ)*P-(D:ℝ)*G := by exact_mod_cast test
  have calc₀ := (mul_le_mul_of_nonneg_left sb.2 (by exact_mod_cast xp : 0≤(X:ℝ))).trans
    (chk.trans ((sub_le_sub left right).trans q))
  have sp := (show (0:ℝ)<J by exact_mod_cast jp).trans_le sb.1
  rw [one_div,←div_eq_inv_mul,le_div_iff₀ sp]
  exact calc₀

end
end MO136061.NearBounds

end

section

/-! A rational factor and a uniform entrywise error bound certify strict positivity.
The error in a quadratic form is at most the dimension times the entry bound
times the squared Euclidean norm. -/

open Finset MO136061.CertifiedGram MO136061.ContactTables MO136061.IntervalForms
namespace MO136061.FactorGram

def scale : ℤ := 10^9
def gap : ℚ := 1/10000
def tol : ℚ := 1/2000000
def factor (F : Array (Array ℤ)) (i j : ℕ) : ℤ := ((F[i]?.getD #[])[j]?).getD 0
def product (n : ℕ) (F : Array (Array ℤ)) (i j : ℕ) : ℤ := ∑ k∈range n,factor F i k*factor F j k
def model (n : ℕ) (F : Array (Array ℤ)) (i j : ℕ) : ℚ :=
  (product n F i j:ℚ)/(scale:ℚ)^2 + if i=j then gap else 0
def encloses (n : ℕ) (F : Array (Array ℤ)) (b : Table Box) (i j : ℕ) : Bool :=
  let a := model n F i j
  decide (a-tol≤(b i j).lo ∧ (b i j).hi≤a+tol)

noncomputable def gram (r : ℕ) (G : Table ℝ) (i j : ℕ) := ∑ k∈range r,G i k*G j k

theorem positive_gram (n r : ℕ) (G : Table ℝ) (x : ℕ → ℝ) : 0≤form n (gram r G) x := by
  induction r with
  | zero => simp [gram,form]
  | succ r ih =>
    have e : gram (r+1) G=fun i j => gram r G i j+outer (fun i => G i r) (fun i => G i r) i j := by
      funext i j; simp [gram,outer,Finset.sum_range_succ]
    rw [e,form_add,form_outer]; exact add_nonneg ih (mul_self_nonneg _)

noncomputable def realFactor (F : Array (Array ℤ)) (i j : ℕ) : ℝ := (factor F i j:ℝ)/(scale:ℝ)

theorem model_eq (n : ℕ) (F : Array (Array ℤ)) (i j : ℕ) :
    (model n F i j:ℝ)=gram n (realFactor F) i j+diag (fun _ => (gap:ℝ)) i j := by
  simp only [model,Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_intCast,gram,product,Int.cast_sum,Int.cast_mul,Finset.sum_div]
  congr 1
  · simp only [Rat.cast_sum,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_intCast]
    apply Finset.sum_congr rfl; intro k _; unfold realFactor; ring
  · by_cases h : i=j <;> simp [ContactTables.diag,h]

private theorem summed (n : ℕ) (x : ℕ → ℝ) : (∑ i∈range n,∑ j∈range n, (x i^2+x j^2)/2)=
    (n:ℝ)*(∑ i∈range n,x i^2) := by
  calc
    _ = (∑ i∈range n,∑ j∈range n, (x i^2+x j^2))/2 := by simp only [Finset.sum_div]
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum]; ring

theorem error_bound (n : ℕ) (E : Table ℝ) (x : ℕ → ℝ) (he : ∀ i<n,∀ j<n,|E i j|≤(tol:ℝ)) :
    -((tol:ℝ)*n)*(∑ i∈range n,x i^2)≤form n E x := by
  have t : (0:ℝ)≤tol := by norm_num [tol]
  have each (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<n) :
      -(tol:ℝ)*((x i^2+x j^2)/2)≤E i j*x i*x j := by
    have am : |x i| * |x j|≤(x i^2+x j^2)/2 := by nlinarith only [sq_nonneg (|x i|-|x j|),sq_abs (x i),sq_abs (x j)]
    have u := mul_le_mul (he i hi j hj) am (mul_nonneg (abs_nonneg _) (abs_nonneg _)) t
    rw [←mul_assoc,←abs_mul,←abs_mul] at u
    simpa only [neg_mul] using (neg_le_neg u).trans (neg_abs_le _)
  calc
    _ = -(tol:ℝ)*((n:ℝ)*∑ i∈range n,x i^2) := by ring
    _ = ∑ i∈range n, ∑ j∈range n, -(tol:ℝ)*((x i^2+x j^2)/2) := by rw [←summed]; simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => each i (mem_range.mp hi) j (mem_range.mp hj)))

theorem verify (n : ℕ) (F : Array (Array ℤ)) (b : Table Box) (A : Table ℝ)
    (bounds : ∀ i<n,∀ j<n,(b i j).Holds (A i j))
    (checks : ∀ i : Fin n,∀ j : Fin n,encloses n F b i j=true)
    (margin : tol*n<gap) (x : ℕ → ℝ) :
    0≤form n A x ∧ (form n A x=0 → ∀ i<n,x i=0) := by
  let G := gram n (realFactor F)
  let D := diag (fun _ => (gap:ℝ))
  let E := fun i j => A i j-(G i j+D i j)
  have he (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<n) : |E i j|≤(tol:ℝ) := by
    obtain ⟨l,u⟩ : model n F i j-tol≤(b i j).lo ∧ (b i j).hi≤model n F i j+tol :=
      of_decide_eq_true (checks ⟨i,hi⟩ ⟨j,hj⟩)
    have p := Box.inside (bounds i hi j hj) l u
    simp only [Rat.cast_add,Rat.cast_sub,model_eq] at p
    dsimp [E,G,D]; rw [abs_le]; constructor <;> linarith only [p.1,p.2]
  let q := ∑ i∈range n,x i^2
  have non : 0≤q := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have ma : (tol:ℝ)*n<(gap:ℝ) := by exact_mod_cast margin
  have e := error_bound n E x he
  change -(↑tol*↑n)*q≤form n (fun i j => A i j-(G i j+D i j)) x at e
  rw [form_sub,form_add,show form n D x=(gap:ℝ)*q by simp only [D,q,form_diag,scalar,Finset.mul_sum]] at e
  have g := positive_gram n n (realFactor F) x
  change 0≤form n G x at g
  have low : ((gap:ℝ)-(tol:ℝ)*n)*q≤form n A x := by linarith only [e,g]
  have pos := sub_pos.mpr ma
  refine ⟨(mul_nonneg pos.le non).trans low,?_⟩
  intro zero i hi
  have z : q=0 := le_antisymm (nonpos_of_mul_nonpos_right (low.trans_eq zero) pos) non
  have one := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j∈range n) => sq_nonneg (x j))).mp z i (mem_range.mpr hi)
  exact (sq_eq_zero_iff.mp one)

end MO136061.FactorGram

end

section

/-! One common certificate for an entire six-cutoff contact block. -/

open Finset MO136061.ContactTables MO136061.ContactRows MO136061.ContactVariance MO136061.IntervalForms
open MO136061.IntervalForms.Expr MO136061.Normalized MO136061.Geometry MO136061.NearMatrices
namespace MO136061.FactorPhase
noncomputable section

theorem strict_factor {m k : ℕ} (ρ p : Vec) (lam : ℝ) (β γ : ℚ) (b : ℕ → Box)
    (h : ∀ i,(b i).Holds (datum lam (coef m ρ p) (coef m ρ (extra p)) i))
    (test : ∀ s,∃ F : Array (Array ℤ), (∀ i j : Fin k,FactorGram.encloses k F (table (2*(k+1)+1) β γ b s) i j=true) ∧ FactorGram.tol*k<FactorGram.gap) :
    AugmentedContact.Strict m k ρ p β γ lam := by
  intro s x
  obtain ⟨F,enc,margin⟩ := test s
  apply FactorGram.verify k F (table (2*(k+1)+1) β γ b s)
  · intro i _ j _; rw [←corrected_eq]; exact Expr.sound h _
  · exact enc
  · exact margin

theorem phase {m k N : ℕ} (hm : 0<m) (hn : 3≤2*(k+1)+1)
    (lo : 6*m-3≤2*(k+1)+1) (hi : 2*(k+1)+1≤6*m+2) (low : 6*m-3≤N) (high : N≤2*(k+1)+2) (upper : N≤6*m+2)
    {ρ : Vec} (u : ℕ → Box) (env : ∀ i,(u i).Holds (ρ i)) (roots : ∀ i : Fin (2*m),value ρ (ContactSystem.equation m i)=0)
    (β γ X J U P G D : ℚ) (mom : ℕ → Box) (depth : ℕ)
    (num : 0≤β ∧ β<1 ∧ 0≤γ ∧ 0≤X ∧ X≤1 ∧ 0<J ∧ 0≤P ∧ 0≤D ∧ D≤2)
    (nodes : ∀ l∈atoms m,0<(bound u (ContactSystem.node m l)).lo ∧ (bound u (ContactSystem.node m l)).hi≤1)
    (first : 0<(u 0).lo)
    (sp : 0<(bound u (sumE m)).lo)
    (probs : ∀ l∈atoms m,0<(prob m u l).lo ∧ (prob m u l).hi<3 ∧ 0<(denominator (prob m u l)).lo)
    (ip : ∀ i∈ContactNodes.sites m,0<(ContactNodes.base m u i).lo)
    (feasible : ContactNodes.check m (ContactNodes.inverseBox m u) depth 0 1=true)
    (obs : ∀ j,(mom j).lo≤(raw m u j).lo ∧ (raw m u j).hi≤(mom j).hi)
    (matrix : ∀ s,∃ F : Array (Array ℤ), (∀ i j : Fin k,FactorGram.encloses k F (table (2*(k+1)+1) β γ mom s) i j=true) ∧ FactorGram.tol*k<FactorGram.gap)
    (crit : γ*(1+(mom 2).hi)*(1-X)<(1-β)*(1+X))
    (bounds : J≤(bound u (sumE m)).lo ∧ (bound u (sumE m)).hi≤U ∧ P≤(bound u (NearBounds.pairE m)).lo ∧
      NearBounds.slopeUpper m u≤G ∧ X*U≤CertifiedDeficit.bottom*P-D*G)
    (delta : ∀ A B : Vec,Ball (2*(k+1)+1) A B → A 3=0 → 0≤B 3 → (J:ℝ)≤score (2*(k+1)+1) A B →
      FourierDeficit.deficit (wave (2*(k+1)+1) A B)≤(D:ℝ))
    {a b : Vec} (ball : Ball N a b) (max : Maximal N a b) : Phased N a b := by
  let S := sumWeight m (mass m ρ)
  let lam := 1/S
  let p := fun l => lam*mass m ρ l
  have pts (l : ℕ) (hl : l∈atoms m) : 0<point m ρ l ∧ point m ρ l≤1 := by
    have q := Expr.sound env (ContactSystem.node m l)
    exact ⟨(show (0:ℝ)<(bound u (ContactSystem.node m l)).lo by exact_mod_cast (nodes l hl).1).trans_le q.1,
      q.2.trans (show ((bound u (ContactSystem.node m l)).hi:ℝ)≤1 by exact_mod_cast (nodes l hl).2)⟩
  have pt (l : ℕ) (hl : l∈atoms m) : |point m ρ l|≤1 := by
    apply abs_le.mpr; exact ⟨(by linarith only [(pts l hl).1]),(pts l hl).2⟩
  have rule := of_equations pt roots
  have top := ContactNodes.lower hm low upper rule pts _ (ContactNodes.inverse_sound env ip) depth feasible max
  have n0 : ρ 0≠0 := ((show (0:ℝ)<(u 0).lo by exact_mod_cast first).trans_le (env 0).1).ne'
  have s0 : 0<S := by
    have e := (Expr.sound env (sumE m)).1
    rw [sum_value] at e; exact (show (0:ℝ)<(bound u (sumE m)).lo by exact_mod_cast sp).trans_le e
  have norm : sumWeight m p=1 := by unfold sumWeight p; rw [←Finset.mul_sum]; change 1/S*S=1; field_simp
  have pp (l : ℕ) (hl : l∈atoms m) : 0<p l ∧ p l<3 := by
    have q := prob_holds env sp l
    exact ⟨(show (0:ℝ)<(prob m u l).lo by exact_mod_cast (probs l hl).1).trans_le q.1,
      q.2.trans_lt (show ((prob m u l).hi:ℝ)<3 by exact_mod_cast (probs l hl).2.1)⟩
  have all (j : ℕ) : (mom j).Holds (datum lam (coef m ρ p) (coef m ρ (extra p)) j) :=
    Box.inside (raw_sound env sp (fun l hl => (probs l hl).2.2) pt j) (obs j).1 (obs j).2
  have z0 : datum lam (coef m ρ p) (coef m ρ (extra p)) 2=sumWeight m (extra p) := by simp [datum,coef,sumWeight]
  have zz := (all 2).2
  rw [z0] at zz
  obtain ⟨bp,bu,gp,xp,xu,jp,pp',dp,du⟩ := num
  have cr : (γ:ℝ)*(1+sumWeight m (extra p))*(1-X)<(1-(β:ℝ))*(1+X) := by
    have c : (γ:ℝ)*(1+(mom 2).hi)*(1-X)<(1-(β:ℝ))*(1+X) := by exact_mod_cast crit
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show 1+sumWeight m (extra p)≤1+((mom 2).hi:ℝ) by linarith only [zz]) (by exact_mod_cast gp : (0:ℝ)≤γ)) (show (0:ℝ)≤1-X from ?_)).trans_lt c
    exact sub_nonneg.mpr (by exact_mod_cast xu)
  apply NearContact.phase_of_lower lo hi low high rule n0 top (by exact_mod_cast bp) (by exact_mod_cast bu)
    (by exact_mod_cast gp) (by dsimp [lam]; positivity) norm pp (strict_factor ρ p lam β γ mom all matrix) cr _ ball max
  intro A B f o z best
  obtain ⟨jl,ju,pl,gu,cert⟩ := bounds
  exact NearBounds.projection lo hn env f o z best jl ju pl gu jp pp' dp du xp cert delta

end
end MO136061.FactorPhase

end

section

/-! Sparse secant evaluation. A missing entry represents an identically zero coefficient. -/

open Finset Set Metric MO136061.IntervalForms MO136061.IntervalForms.Expr MO136061.Secant
namespace MO136061.SparseSecant

def box : Option Box → Box
  | none => Box.point 0
  | some a => a

def plus : Option Box → Option Box → Option Box
  | none, b => b
  | a, none => a
  | some a, some b => some (a.plus b)

def negative : Option Box → Option Box
  | none => none
  | some a => some a.neg

def scale (a : Unit → Box) : Option Box → Option Box
  | none => none
  | some d => some ((a ()).times d).rounded

def entry (b : ℕ → Box) (j : ℕ) : Expr → Option Box
  | var i => if i=j then some (Box.point 1) else none
  | num _ => none
  | add a c => plus (entry b j a) (entry b j c)
  | neg a => negative (entry b j a)
  | mul a c => plus (scale (fun _ => bound b a) (entry b j c)) (scale (fun _ => bound b c) (entry b j a))
  | pow a k => scale (fun _ => geoBox (bound b a) k) (entry b j a)

private theorem none_eq {x : ℝ} (h : (box none).Holds x) : x=0 := by
  simpa [box,Box.point,Box.Holds,le_antisymm_iff] using le_antisymm h.2 h.1

private theorem plus_sound {a b : Option Box} {x y : ℝ} (p : (box a).Holds x) (q : (box b).Holds y) :
    (box (plus a b)).Holds (x+y) := by
  cases a with
  | none => simpa [plus,none_eq p] using q
  | some a =>
    cases b with
    | none => simpa [plus,none_eq q] using p
    | some b => exact Box.plus_holds p q

private theorem negative_sound {a : Option Box} {x : ℝ} (p : (box a).Holds x) :
    (box (negative a)).Holds (-x) := by
  cases a with
  | none => simpa [negative,none_eq p] using p
  | some a => exact Box.neg_holds p

private theorem scale_sound {e : Unit → Box} {a : Option Box} {x y : ℝ} (p : (e ()).Holds x)
    (q : (box a).Holds y) : (box (scale e a)).Holds (x*y) := by
  cases a with
  | none => simpa [scale,none_eq q] using q
  | some a => exact Box.rounded_holds (Box.times_holds p q)

theorem sound {n : ℕ} {x y : Vec n} {b : ℕ → Box}
    (hx : ∀ i,(b i).Holds (extend x i)) (hy : ∀ i,(b i).Holds (extend y i)) (j : Fin n) (e : Expr) :
    (box (entry b j e)).Holds (row x y j e) := by
  induction e with
  | var i => by_cases h : i=j.val <;> simp [entry,row,h,box,Box.point,Box.Holds]
  | num a => simp [entry,row,box,Box.point,Box.Holds]
  | add a c p q => exact plus_sound p q
  | neg a p => exact negative_sound p
  | mul a c p q =>
    exact plus_sound (scale_sound (Expr.sound hx a) q) (scale_sound (Expr.sound hy c) p)
  | pow a k p => exact scale_sound (geo_sound (Expr.sound hx a) (Expr.sound hy a) k) p

end MO136061.SparseSecant

end

section

/-! Caching rational enclosures of individual Jacobian entries before the fixed-point test. -/

open Finset Set Metric MO136061.IntervalForms MO136061.IntervalForms.Expr MO136061.Secant MO136061.ValidatedRoot
namespace MO136061.SparseRoot
noncomputable section

def sparseJacobian {n : ℕ} (f : Fin n → Expr) (b : ℕ → Box) (i j : Fin n) := SparseSecant.box (SparseSecant.entry b j (f i))

theorem residual_le {n : ℕ} {f : Fin n → Expr} {P : Mat n ℚ} {c : Fin n → ℚ} {r : ℚ}
    (hr : 0≤r) (small : ∀ k,|rational (centerQ c) (f k)|≤r/8) (budget : ∀ i,∑ k,|P i k|≤4)
    (i : Fin n) : |residual f P c i|≤r/2 := by
  unfold ValidatedRoot.residual
  calc
    _ ≤ ∑ k, |P i k*rational (centerQ c) (f k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |P i k| *(r/8) := by
      apply Finset.sum_le_sum; intro k _; rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (small k) (abs_nonneg _)
    _ = (∑ k, |P i k|)*(r/8) := by rw [Finset.sum_mul]
    _ ≤ 4*(r/8) := mul_le_mul_of_nonneg_right (budget i) (by positivity)
    _ = r/2 := by ring

def around {n : ℕ} (L : Mat n ℚ) (width : ℚ) (i j : Fin n) : Box := ⟨L i j-width,L i j+width⟩

theorem holds {n : ℕ} (P : Mat n ℚ) (J : Mat n Box) (f : Fin n → Expr) (c : Fin n → ℚ) (r : ℚ)
    (encl : ∀ i j,(J i j).lo≤(sparseJacobian f (cube c r) i j).lo ∧ (sparseJacobian f (cube c r) i j).hi≤(J i j).hi)
    {x y : Vec n} (hx : x∈closedBall (center c) (r:ℝ)) (hy : y∈closedBall (center c) (r:ℝ)) (i j : Fin n) :
    (defect P J i j).Holds (coeff f P x y i j) :=
  Box.sub_holds (Box.exact_point _) (bsum_holds (fun k => Box.rounded_holds (Box.times_holds
    (Box.exact_point _) (Box.inside (SparseSecant.sound (in_cube hx) (in_cube hy) j (f k)) (encl k j).1 (encl k j).2))))

theorem fixed {n : ℕ} (f : Fin n → Expr) (P : Mat n ℚ) (c : Fin n → ℚ) {r : ℚ}
    (J : Mat n Box) (encl : ∀ i j,(J i j).lo≤(sparseJacobian f (cube c r) i j).lo ∧
      (sparseJacobian f (cube c r) i j).hi≤(J i j).hi) (r0 : 0≤r) (small : ∀ i,|residual f P c i|≤r/2)
    (slope : ∀ i,∑ j,magnitude (defect P J i j)≤1/2) :
    ∃ x ∈ closedBall (center c) (r:ℝ),prod P (values f x)=0 := by
  let S := closedBall (center c) (r:ℝ)
  let T := iterate f P
  have rr : 0≤(r:ℝ) := by exact_mod_cast r0
  have bc : center c∈S := mem_closedBall_self rr
  have lips (x : Vec n) (hx : x∈S) (y : Vec n) (hy : y∈S) : dist (T x) (T y)≤dist x y/2 := by
    apply (dist_pi_le_iff (by positivity)).mpr; intro i
    rw [Real.dist_eq,show T x i-T y i=_ from expansion f P x y i]
    exact row_bound _ _ _ dist_nonneg (holds P J f c r encl hx hy i)
      (fun j => (Real.dist_eq ..) ▸ dist_le_pi_dist x y j) (slope i)
  have maps : MapsTo T S S := by
    intro x hx
    have near := lips x hx (center c) bc
    have init := center_step f P c r0 small
    change dist (T (center c)) (center c)≤(r:ℝ)/2 at init
    exact (dist_triangle _ (T (center c)) _).trans (by linarith only [near,init,mem_closedBall.mp hx])
  have contraction : ContractingWith (1/2) (maps.restrict T S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    change dist (T x.val) (T y.val)≤((1/2:NNReal):ℝ)*dist x.val y.val
    norm_num; linarith only [lips x x.property y y.property]
  obtain ⟨x,hx,hfix,_,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete maps contraction bc (by simp)
  refine ⟨x,hx,?_⟩
  funext i; have p := congrFun hfix.eq i
  change x i-prod P (values f x) i=x i at p
  change _=0; linarith only [p]


theorem exists_root {n : ℕ} (f : Fin n → Expr) (P L : Mat n ℚ) (c : Fin n → ℚ) {r : ℚ}
    (J : Mat n Box) (encl : ∀ i j,(J i j).lo≤(sparseJacobian f (cube c r) i j).lo ∧ (sparseJacobian f (cube c r) i j).hi≤(J i j).hi)
    (r0 : 0≤r) (small : ∀ i,|residual f P c i|≤r/2)
    (slope : ∀ i,∑ j,magnitude (defect P J i j)≤1/2)
    (tight : ∀ i,∑ j : Fin n,|eye i j-∑ k,L i k*P k j|≤1/2) :
    ∃ x : Vec n, (∀ k,(cube c r k).Holds (extend x k)) ∧ ∀ i,value (extend x) (f i)=0 := by
  obtain ⟨x,hx,z⟩ := fixed f P c J encl r0 small slope
  exact ⟨x,in_cube hx,fun i => congrFun (ValidatedRoot.injective P L tight _ z) i⟩
end
end MO136061.SparseRoot

end

section

/-! Integer dot products certify both approximate inverse identities of the finite Jacobian.
The small interval uncertainty is propagated once per matrix row. -/

open Finset Set Metric MO136061.IntervalForms MO136061.IntervalForms.Expr
open MO136061.Secant MO136061.ValidatedRoot
namespace MO136061.IntegerInverse
noncomputable section

def den : ℤ := 10^15
def matrix {n : ℕ} (A : Mat n ℤ) (i j : Fin n) : ℚ := (A i j:ℚ)/(den:ℚ)
def errorTerm {n : ℕ} (A B : Mat n ℤ) (i j : Fin n) : ℤ :=
  (if i=j then den^2 else 0) - ∑ k,A i k*B k j

theorem error_eq {n : ℕ} (A B : Mat n ℤ) (i j : Fin n) :
    eye i j-∑ k,matrix A i k*matrix B k j=(errorTerm A B i j:ℚ)/(den:ℚ)^2 := by
  have term (k : Fin n) : matrix A i k*matrix B k j=((A i k*B k j:ℤ):ℚ)/(den:ℚ)^2 := by
    simp only [matrix,Int.cast_mul]; ring
  rw [Finset.sum_congr rfl (fun k _ => term k),←Finset.sum_div]
  unfold errorTerm; push_cast; by_cases h : i=j <;> simp [eye,h,den] <;> ring

theorem error_budget {n : ℕ} {A B : Mat n ℤ}
    (tight : ∀ i,4*∑ j,|errorTerm A B i j|≤den^2) (i : Fin n) :
    ∑ j,|eye i j-∑ k,matrix A i k*matrix B k j|≤1/4 := by
  have p : (0:ℚ)<(den:ℚ)^2 := by norm_num [den]
  simp_rw [error_eq,abs_div,abs_of_pos p]
  rw [←Finset.sum_div,div_le_iff₀ p]
  have h : (4:ℚ)*(∑ j,|(errorTerm A B i j:ℚ)|)≤(den:ℚ)^2 := by exact_mod_cast tight i
  linarith only [h]

theorem magnitude_budget {n : ℕ} {A : Mat n ℤ}
    (budget : ∀ i,∑ j,|A i j|≤4*den) (i : Fin n) : ∑ j,|matrix A i j|≤4 := by
  have p : (0:ℚ)<den := by norm_num [den]
  simp only [matrix,abs_div,abs_of_pos p]; rw [←Finset.sum_div,div_le_iff₀ p]
  exact_mod_cast budget i

def span (q : ℚ) : Box := ⟨-q,q⟩
theorem magnitude_span (q : ℚ) : magnitude (span q)=q := by simp [magnitude,span]

def widthBound {n : ℕ} (A B : Mat n ℤ) (w : ℚ) (i j : Fin n) :=
  |eye i j-∑ k,matrix A i k*matrix B k j| + 4*w

theorem span_budget {n : ℕ} {A B : Mat n ℤ} {w : ℚ}
    (tight : ∀ i,4*∑ j,|errorTerm A B i j|≤den^2) (small : (n:ℚ)*(4*w)≤1/4) (i : Fin n) :
    ∑ j,magnitude (span (widthBound A B w i j))≤1/2 := by
  simp only [magnitude_span,widthBound,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  linarith only [error_budget tight i,small]

theorem coeff_bound {n : ℕ} {f : Fin n → Expr} {A B : Mat n ℤ} {w r : ℚ} {c : Fin n → ℚ}
    (positive : 0≤w) (budget : ∀ i,∑ j,|A i j|≤4*den)
    (encl : ∀ i j,(SparseRoot.around (matrix B) w i j).lo≤(SparseRoot.sparseJacobian f (cube c r) i j).lo ∧
      (SparseRoot.sparseJacobian f (cube c r) i j).hi≤(SparseRoot.around (matrix B) w i j).hi)
    {x y : Vec n} (hx : x∈closedBall (center c) (r:ℝ)) (hy : y∈closedBall (center c) (r:ℝ)) (i j : Fin n) :
    (span (widthBound A B w i j)).Holds (coeff f (matrix A) x y i j) := by
  let P := matrix A
  let L := matrix B
  let v := fun k => row x y j (f k)
  have vw (k : Fin n) : |v k-(L k j:ℝ)|≤(w:ℝ) := by
    have z := Box.inside (SparseSecant.sound (in_cube hx) (in_cube hy) j (f k)) (encl k j).1 (encl k j).2
    change ((matrix B k j-w:ℚ):ℝ)≤v k ∧ v k≤((matrix B k j+w:ℚ):ℝ) at z
    push_cast at z; change |v k-(matrix B k j:ℝ)|≤(w:ℝ); rw [abs_le]; constructor <;> linarith only [z.1,z.2]
  have acc : |∑ k,(P i k:ℝ)*(v k-(L k j:ℝ))|≤4*(w:ℝ) := by
    calc
      _ ≤ ∑ k,|(P i k:ℝ)*(v k-(L k j:ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k,|(P i k:ℝ)| * (w:ℝ) := by
        apply Finset.sum_le_sum; intro k _; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (vw k) (abs_nonneg _)
      _ = (∑ k,|(P i k:ℝ)|)*(w:ℝ) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast magnitude_budget budget i) (by exact_mod_cast positive)
  let e : ℚ := eye i j-∑ k,P i k*L k j
  have decomp : coeff f P x y i j=(e:ℝ)-∑ k,(P i k:ℝ)*(v k-(L k j:ℝ)) := by
    dsimp only [e,coeff,v]; simp only [Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,mul_sub,Finset.sum_sub_distrib]; ring
  have h := (abs_sub (e:ℝ) (∑ k,(P i k:ℝ)*(v k-(L k j:ℝ)))).trans (add_le_add_right acc |(e:ℝ)|)
  rw [←decomp] at h
  simp only [span,Box.Holds,Rat.cast_neg]
  apply abs_le.mp
  change |coeff f P x y i j|≤((|e|+4*w:ℚ):ℝ)
  push_cast; exact h

theorem fixed {n : ℕ} (f : Fin n → Expr) (A B : Mat n ℤ) (c : Fin n → ℚ) {r w : ℚ}
    (encl : ∀ i j,(SparseRoot.around (matrix B) w i j).lo≤(SparseRoot.sparseJacobian f (cube c r) i j).lo ∧
      (SparseRoot.sparseJacobian f (cube c r) i j).hi≤(SparseRoot.around (matrix B) w i j).hi)
    (r0 : 0≤r) (w0 : 0≤w) (small : ∀ k,|rational (centerQ c) (f k)|≤r/8)
    (budget : ∀ i,∑ k,|A i k|≤4*den)
    (right : ∀ i,4*∑ j,|errorTerm A B i j|≤den^2) (left : ∀ i,4*∑ j,|errorTerm B A i j|≤den^2)
    (width : (n:ℚ)*(4*w)≤1/4) :
    ∃ x : Vec n, (∀ k,(cube c r k).Holds (extend x k)) ∧ ∀ i,value (extend x) (f i)=0 := by
  let P := matrix A
  let S := closedBall (center c) (r:ℝ)
  let T := iterate f P
  have rr : 0≤(r:ℝ) := by exact_mod_cast r0
  have bc : center c∈S := mem_closedBall_self rr
  have lips (x : Vec n) (hx : x∈S) (y : Vec n) (hy : y∈S) : dist (T x) (T y)≤dist x y/2 := by
    apply (dist_pi_le_iff (by positivity)).mpr; intro i
    rw [Real.dist_eq,show T x i-T y i=_ from expansion f P x y i]
    exact row_bound _ _ _ dist_nonneg (coeff_bound w0 budget encl hx hy i)
      (fun j => (Real.dist_eq ..) ▸ dist_le_pi_dist x y j) (span_budget right width i)
  have maps : MapsTo T S S := by
    intro x hx
    have near := lips x hx (center c) bc
    have init := center_step f P c r0 (SparseRoot.residual_le r0 small (magnitude_budget budget))
    change dist (T (center c)) (center c)≤(r:ℝ)/2 at init
    exact (dist_triangle _ (T (center c)) _).trans (by linarith only [near,init,mem_closedBall.mp hx])
  have contraction : ContractingWith (1/2) (maps.restrict T S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    change dist (T x.val) (T y.val)≤((1/2:NNReal):ℝ)*dist x.val y.val
    norm_num; linarith only [lips x x.property y y.property]
  obtain ⟨x,hx,hfix,_,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete maps contraction bc (by simp)
  have z : prod P (values f x)=0 := by
    funext i; have p := congrFun hfix.eq i
    change x i-prod P (values f x) i=x i at p
    change _=0; linarith only [p]
  have inv (i : Fin n) : ∑ j : Fin n,|eye i j-∑ k,matrix B i k*P k j|≤1/2 :=
    (error_budget left i).trans (by norm_num)
  exact ⟨x,in_cube hx,fun i => congrFun (ValidatedRoot.injective P (matrix B) inv _ z) i⟩

end
end MO136061.IntegerInverse

end

section

/-! A certified real solution of the contact equations for 13 coefficients. -/

open Finset MO136061.ContactSystem MO136061.Secant MO136061.ValidatedRoot MO136061.IntervalForms
namespace MO136061.Block13Contact
noncomputable section

def c : Fin 26 → ℚ := ![12678886483145613639756738356823497/10000000000000000000000000000000000,-102481330884106694987511235099843/250000000000000000000000000000000,464585942897316872389569485008037/2000000000000000000000000000000000,-1527908824170900442619186805901247/10000000000000000000000000000000000,1066444472036218253066225812947479/10000000000000000000000000000000000,-761414574163316203178516978905843/10000000000000000000000000000000000,136110393101922577457323758880371/2500000000000000000000000000000000,-191745758677936241788810213521691/5000000000000000000000000000000000,261569328379353783292252349786589/10000000000000000000000000000000000,-168868027394876587935721366869713/10000000000000000000000000000000000,49704902687180978304726310294347/5000000000000000000000000000000000,-49454837672515832091977932780079/10000000000000000000000000000000000,16709640291927044401661314786057/10000000000000000000000000000000000,9747232884418385346766380187761611/10000000000000000000000000000000000,1800404051428664181387104825915919/2000000000000000000000000000000000,7802965772695358640146345831305527/10000000000000000000000000000000000,6212256705758170518929005790292959/10000000000000000000000000000000000,4312674161962033703037191748166799/10000000000000000000000000000000000,1102118094164671549897165810098899/5000000000000000000000000000000000,1769030219682661062518185658668497/10000000000000000000000000000000000,692572183924888821030952754154339/2000000000000000000000000000000000,1618925727704811862934434537854097/5000000000000000000000000000000000,2864830004710257257648138257162933/10000000000000000000000000000000000,1173460565289725516033014826200587/5000000000000000000000000000000000,52778453959353033317464080851781/312500000000000000000000000000000,11231093512868909511331677372627/125000000000000000000000000000000]
set_option maxHeartbeats 2000000 in
private def Pdata : Array (Array ℤ) := #[
  #[142879795671606, 278585615702907, 257428019231684, 223360115980426, 178105936036786, 123945319225508, 63583846465645, 55380952218, 192618593082, 336882257972, 399921700606, 324891118741, 134630210643, -5304998702, -89368514368, 183822785722, -263454997423, 324424287773, -365714699472, 387152792224, -388746401373, 370453186772, -332149722533, 273780867203, -195852982091, 100958396269],
  #[123643715125818, 191089090880419, 47381766373717, -120241509264369, -237738053217170, -253419022887419, -160641310547422, 1878561041425, 6061497447245, 9316968949336, 9139931646985, 5692413033641, 1657658026540, -89368514368, -1666995364158, 2868872048534, -3757509085608, 4395605749153, -4813390843826, 5026926097992, -5043454008853, 4863149210255, -4479005464705, 3874719662250, -3018262713334, 1838713226667],
  #[122026370979947, 109671355096960, -140179237585025, -221061151513935, -42301910939389, 190892077293644, 213245468116457, 1639363892999, 1799503657692, -5024399816050, -13511882897471, -13382258963868, -4997687734983, 183822785722, 2868872048534, -6991216000325, 9954464854085, -12079959388276, 13472449620814, -14184300625159, 14238728144044, -13635971555726, 12352706587983, -10333910844287, 7462727065724, -3308412693133],
  #[103176409190316, -9780103669539, -222851836973124, -3879544167860, 207693670547608, -9818604736391, -217330872608100, 2731507557433, 1611527185791, -2908761194928, 5814660529716, 16921806643947, 9202731967558, -263454997423, -3757509085608, 9954464854085, -16347340416629, 20813125165897, -23724857657213, 25210349591284, -25322216595822, 24060244376037, -21369364302729, 17109052696076, -10793203411564, 4430709783612],
  #[101390361452711, -77352911905445, -110653912348199, 197669972564328, -41293003403563, -142732734011238, 179616674855029, 1629326975615, -5206076847080, -4788088629789, 2120940198936, -13643413068958, -13443623019192, 324424287773, 4395605749153, -12079959388276, 20813125165897, -28738299440872, 33787242121488, -36349911421041, 36538215438666, -34349549220631, 29658982000721, -21963044737715, 13212667350553, -5249497905717],
  #[82631519289214, -145241549002882, 33870756446771, 63645309759579, -160614681047524, 164522368363981, -114955181225471, 1846973709700, -2679964746368, 9349763211489, 1934842179731, 5972643855592, 16891179808640, -365714699472, -4813390843826, 13472449620814, -23724857657213, 33787242121488, -41853031321056, 45855345102819, -46136667175838, 42684290510486, -35039507764786, 25150993432004, -14807284258858, 5790132933437],
  #[80795201538260, -141354177628358, 147457623013138, -115195175998895, 106509457056376, -65782567628341, 42013796888591, 52276623306, -3510564562968, 341511890476, -11712862171068, 389123240998, -18873243953651, 387152792224, 5026926097992, -14184300625159, 25210349591284, -36349911421041, 45855345102819, -51890266629304, 52271080900406, -46884279923262, 37782928477129, -26782118038432, 15624635777591, -6067542102247],
  #[62059920602842, -137169343474835, 109884475066862, -108056799206140, 71491237137494, -58086056007010, 21527414145200, -109841764198, 3709484797103, -686030650349, 12115901989781, -710919580179, 19003789103215, -388746401373, -5043454008853, 14238728144044, -25322216595822, 36538215438666, -46136667175838, 52271080900406, -52657061146406, 47176900068397, -37982986376251, 26904107951712, -15686675128743, 6088774330063],
  #[60221813556307, -78124607551834, 29696009347809, 60239725203031, -96607214913706, 113819814114908, -63088606918579, -1893000821264, 2728141814106, -9155033846900, -2521555149590, -5246501963027, -17257377791282, 370453186772, 4863149210255, -13635971555726, 24060244376037, -34349549220631, 42684290510486, -46884279923262, 47176900068397, -43543767990329, 35634991690134, -25515875146780, 14993262672030, -5853847877383],
  #[41466814813973, -46607845670360, -67418984435020, 80746403399184, -22249957733340, -80502880424134, 77679647310210, -1654788320948, 5066435217846, 5216562704702, -2257120775844, 13052576348099, 13974071674773, -332149722533, -4479005464705, 12352706587983, -21369364302729, 29658982000721, -35039507764786, 37782928477129, -37982986376251, 35634991690134, -30625628064805, 22564810946864, -13521303581608, 5355525574587],
  #[39674187182618, 9757425898586, -62802422462991, 3901286400029, 77849057473811, 9835060857953, -68273614812570, -2730942165472, -1831825119054, 2902572163048, -5163793619183, -16904494296913, -9793824744196, 273780867203, 3874719662250, -10333910844287, 17109052696076, -21963044737715, 25150993432004, -26782118038432, 26904107951712, -25515875146780, 22564810946864, -17923140878981, 11218418460862, -4577794370777],
  #[20835024098967, 14283550539775, -37941684597509, -57378778520869, -21224151952926, 32370335393367, 44110221271945, -1613709220964, -1936057556349, 4588950135369, 13346677271068, 13948404132305, 5533483112948, -195852982091, -3018262713334, 7462727065724, -10793203411564, 13212667350553, -14807284258858, 15624635777591, -15686675128743, 14993262672030, -13521303581608, 11218418460862, -7980665329860, 3491536079298],
  #[19198866497422, 32243500784608, 16129428921887, -3749854634507, -19620385044456, -25043109554829, -17487482940933, -1831108459850, -6004719881046, -9490897174373, -9705660903667, -6414270500379, -2031786661014, 100958396269, 1838713226667, -3308412693133, 4430709783612, -5249497905717, 5790132933437, -6067542102247, 6088774330063, -5853847877383, 5355525574587, -4577794370777, 3491536079298, -2039255374677],
  #[131369939228, 157047106967, 8246080788, -56238660005, -85323730226, -88860422282, -66240314470, 1974652860, 3455801664, 4041889987, 3849511184, 2973243104, 1574328737, -159928317952, -5424881579213, -4734131491417, -7888008270714, -4705147025632, -5333664136591, -150963681531, 317199468148, 5466580567922, 4778673932789, 7886375539934, 4660046298190, 5287848696067],
  #[327214228877, 563669907702, 206663616789, -168313424998, -317985769238, -347189888566, -264058670566, 3695957240, 13877618016, 16735913721, 15934459220, 12292370823, 6496350405, -594896324723, -18720739758205, -5557709124320, -4977149841444, 16078800768894, 8276984856395, 10842265654598, -11456624394876, -8425778179379, -15647522091791, 5657532917373, 5979451444921, 18545384072558],
  #[472045932998, 866332010697, 604880243757, -13644646579, -596073889566, -742677042163, -590862609143, 4885631208, 18915049936, 39259616336, 38302875901, 29501294007, 15541026117, -1175924077232, -32521891120999, 17538212765816, 10153346586519, 16713342927563, -32636363051616, -1192084311858, 2394664427632, 31956639074039, -18208978180641, -10131743099156, -16018228403863, 33129006463798],
  #[522965890761, 983904919547, 784235535584, 387264223613, -469628518878, -1168756390078, -1039985660549, 5679918964, 21983445163, 46755396557, 74716192111, 58879611881, 30889396744, -1704027013924, -38944349377127, 57572803454776, -24775696353634, -9037117486826, -8244172139065, 49907353163486, -51624666171844, 10744098370989, 9617369524842, 22002416493256, -56868878536931, 41354866072002],
  #[461234672441, 879355097320, 742837845203, 485037504296, 21775080055, -1025847549584, -1564392649731, 6096194670, 23566003131, 50041841123, 81819494342, 110746992719, 59578912236, -1923672767769, -33704645353629, 79236044493261, -100193624093386, 80782331883630, -35363885541436, -2303989671725, 4209338321598, 31064416261766, -77284001382879, 100091118088713, -82588176885634, 37978746647489],
  #[274464344574, 527271291431, 459124270575, 332692613231, 116738675473, -288260819056, -1422030376229, 6067620946, 23410696372, 49552607983, 80685573768, 111992046823, 130634936160, -1498409421233, -18449428195045, 55623343012600, -102424709991658, 149625045457373, -187995716860585, 210055725339944, -211508668784565, 192071432887504, -155528841189429, 109003463609460, -61586646778960, 22613410914594],
  #[22900979789966, 42340639013452, 36317310261907, 29657072588158, 22617678853245, 15302814718825, 7766526742713, 45491582857, 105947106720, 135233135246, 122735969960, 77898409356, 24660277759, -142879795671606, -123643715125818, -122026370979947, -103176409190316, -101390361452711, -82631519289214, -80795201538260, -62059920602842, -60221813556307, -41466814813973, -39674187182618, -20835024098967, -19198866497422],
  #[42340639013452, 82118074597422, 71998614514950, 58944714733416, 44987001223999, 30445100658353, 15451947220853, 54383228926, 182507943102, 248189393828, 230914724617, 148515208057, 47374665446, -278585615702907, -191089090880419, -109671355096960, 9780103669539, 77352911905445, 145241549002882, 141354177628358, 137169343474835, 78124607551834, 46607845670360, -9757425898586, -14283550539775, -32243500784608],
  #[36317310261907, 71998614514950, 68427523007862, 57685817757857, 44203229159433, 29949318266344, 15203332572609, 2855503090, 66914609240, 173287907157, 184053894981, 125458665639, 41251740935, -257428019231684, -47381766373717, 140179237585025, 222851836973124, 110653912348199, -33870756446771, -147457623013138, -109884475066862, -29696009347809, 67418984435020, 62802422462991, 37941684597509, -16129428921887],
  #[29657072588158, 58944714733416, 57685817757857, 53688795007455, 42680114877581, 29059386272236, 14767099234323, -19474665790, -54497386810, -3908959292, 90887858951, 81918494685, 29892014802, -223360115980426, 120241509264369, 221061151513935, 3879544167860, -197669972564328, -63645309759579, 115195175998895, 108056799206140, -60239725203031, -80746403399184, -3901286400029, 57378778520869, 3749854634507],
  #[22617678853245, 44987001223999, 44203229159433, 42680114877581, 38553452375365, 27563245154066, 14087391414255, -29546421092, -102959068573, -170765036385, -110218109448, 3677616192, 10488823846, -178105936036786, 237738053217170, 42301910939389, -207693670547608, 41293003403563, 160614681047524, -106509457056376, -71491237137494, 96607214913706, 22249957733340, -77849057473811, 21224151952926, 19620385044456],
  #[15302814718825, 30445100658353, 29949318266344, 29059386272236, 27563245154066, 23604369717849, 12966817882256, -30771128362, -112414928600, -212764347420, -274297906837, -173256472528, -25899873719, -123945319225508, 253419022887419, -190892077293644, 9818604736391, 142732734011238, -164522368363981, 65782567628341, 58086056007010, -113819814114908, 80502880424134, -9835060857953, -32370335393367, 25043109554829],
  #[7766526742713, 15451947220853, 15203332572609, 14767099234323, 14087391414255, 12966817882256, 9605633035941, -22938099628, -85498275081, -169272093133, -244076432224, -264211921402, -127767649069, -63583846465645, 160641310547422, -213245468116457, 217330872608100, -179616674855029, 114955181225471, -42013796888591, -21527414145200, 63088606918579, -77679647310210, 68273614812570, -44110221271945, 17487482940933]]
private def Pint (i j : Fin 26) : ℤ := (Pdata[i.val]!)[j.val]!
def P := IntegerInverse.matrix Pint
set_option maxHeartbeats 2000000 in
private def Ldata : Array (Array ℤ) := #[
  #[1000000000000000, 1000000000000000, 1000000000000000, 1000000000000000, 1000000000000000, 1000000000000000, 1000000000000000, 1000000000000000, 1000000000000000, 1000000000000000, 1000000000000000, 1000000000000000, 1000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[974723288441839, 780111943350658, 429744973645380, -6424036863699, -441310436738781, -788085658072308, -977513238507983, -971772437879758, -772009453211350, -418108571260586, 19271050156070, 452803051395119, 795929281131302, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[900202025714332, 217358053628698, -630361837933841, -999923750542287, -610998250215567, 241397071547623, 910681790938399, 889173162094949, 193186453294884, -649340922325316, -999313824646569, -591261970424679, 265288843914068, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[780296577269536, -440515657087236, -972119558018186, 17205229267004, 979611592204401, 409367612286654, -801352058525140, -758317162710734, 471142096259882, 963476456839615, -51595315439050, -985943688232995, -377734843624326, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[621225670575817, -904700054253576, -208397768510768, 999795012151329, -247823357398269, -886709579873054, 652441942175508, 588990753681775, -921207060553634, -168630462568900, 998155613567720, -286842581724868, -867265137017346, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[431267416196203, -972953808654767, 790795319930487, -20311733649452, -765283098714718, 981533067291063, -467555475061970, -394267651335444, 962768917335672, -815002518441386, 60901681182976, 738507956747768, -988492535184909, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[220423618832934, -618432344620859, 896251040497220, -999886674471037, 909198045882998, -641810152968469, 249688839892811, 190958572110772, -594493894661896, 882491536166502, -998980224345617, 921320815179063, -664606126485685, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1000000000000000, 8401025868370459, 20207865575510136, 31331101842147724, 36148738335791409, 30307743963733207, 12270241163885088, -15839553331308867, -48364527402634378, -77253099283276683, -93977789769660557, -91788787051756939, -67742553227122862, -3706555408889525, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1000000000000000, 6724364245202244, 8913323203637564, -198500857544247, -16360820122181805, -24512891871284586, -12332376825989118, 15761184845464271, 38302658446642180, 33181087052264657, -1786144477761342, -42595179229680678, -55351884823939805, 0, -1221772294490284, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1000000000000000, 4306352981982633, -1874657189176213, -11191006828954723, -2891076406222679, 16047185313757080, 12434264375605734, -15635010679453266, -23976243609467214, 8135576088416856, 33533267356297722, 6144441329434751, -37012292154325914, 0, 0, -888403476913357, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1000000000000000, 1631056005388483, -6240457957473119, 180860128197498, 11126715443582771, -6489777408018169, -12572108867459893, 15469124516906792, 8440489905038780, -23898863630720318, 1626851465888279, 28117146572290401, -15882669582591701, 0, 0, 0, -1081951436627466, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1000000000000000, -768100988729408, -3392065502735933, 7757003481892574, -6421070304945408, -2332256344101191, 12736888622405460, -15278836059639846, 5093565468332896, 12202833274165766, -23232607086133867, 17188222588661491, 4191576255963940, 0, 0, 0, 0, -2304649090937683, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1000000000000000, -2416961139127119, 2273658091906678, -108038854879572, -3841766446118407, 8648208491029777, -12905664259042321, 15095250638959203, -14014396870405009, 9161573141053333, -972055865117173, -9167967548462273, 19150877455553084, 0, 0, 0, 0, 0, -12939404399983118, 0, 0, 0, 0, 0, 0, 0],
  #[1000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -346286091962444, -323785145540962, -286483000471026, -234692113057945, -168891052669930, -89848748102951, -1000000000000000, -974723288441839, -900202025714332, -780296577269536, -621225670575817, -431267416196203, -220423618832934],
  #[0, 100000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2909158416433407, -2177249255803252, -1233696923365734, -382795980420474, 129725384543324, 217160932564055, -1000000000000000, -780111943350658, -217358053628698, 440515657087236, 904700054253576, 972953808654767, 618432344620859],
  #[0, 0, 35714285714286, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6997702797045818, -2886001650743426, 537057416409781, 1464586264488634, 572889513482426, -204285333171960, -1000000000000000, -429744973645380, 630361837933841, 972119558018186, 208397768510768, -790795319930487, -896251040497220],
  #[0, 0, 0, 18181818181818, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10849524813794678, 64271629049970, 3206033214650688, -42446445654602, -1310088483621147, 9707155857406, -1000000000000000, 6424036863699, 999923750542287, -17205229267004, -999795012151329, 20311733649452, 999886674471037],
  #[0, 0, 0, 0, 10989010989011, 0, 0, 0, 0, 0, 0, 0, 0, -12517805327674204, 5297390524430141, 828244243445663, -2611352358848911, 1084461323069857, 345177905687663, -1000000000000000, 441310436738781, 610998250215567, -979611592204401, 247823357398269, 765283098714718, -909198045882998],
  #[0, 0, 0, 0, 0, 7352941176471, 0, 0, 0, 0, 0, 0, 0, -10495150213399537, 7936910262173753, -4597245797799707, 1523099573163498, 393897229051372, -777030706252339, -1000000000000000, 788085658072308, -241397071547623, -409367612286654, 886709579873054, -981533067291063, 641810152968469],
  #[0, 0, 0, 0, 0, 0, 5263157894737, 0, 0, 0, 0, 0, 0, -4249013860078483, 3993040425468878, -3562205366973516, 2950574795698691, -2151146527177709, 1159557777111955, -1000000000000000, 977513238507983, -910681790938399, 801352058525140, -652441942175508, 467555475061970, -249688839892811],
  #[0, 0, 0, 0, 0, 0, 0, 3952569169960, 0, 0, 0, 0, 0, 5485017021529665, -5103237529086660, 4479164771846302, -3630481520029319, 2580458705683854, -1356289372210760, -1000000000000000, 971772437879758, -889173162094949, 758317162710734, -588990753681775, 394267651335444, -190958572110772],
  #[0, 0, 0, 0, 0, 0, 0, 0, 3076923076923, 0, 0, 0, 0, 16747963183868811, -12401831839751810, 6868786209264423, -1980916411057806, -860257633789946, 1259176014223808, -1000000000000000, 772009453211350, -193186453294884, -471142096259882, 921207060553634, -962768917335672, 594493894661896],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2463054187192, 0, 0, 0, 26751673842792598, -10743543100424854, -2330704248369992, 5608874805177425, -2060949357229501, -823155877377265, -1000000000000000, 418108571260586, 649340922325316, -963476456839615, 168630462568900, 815002518441386, -882491536166502],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2016129032258, 0, 0, 32543201550603943, 578327049689142, -9606711047829272, -381809208160736, 3923779467044017, 87338002566909, -1000000000000000, -19271050156070, 999313824646569, 51595315439050, -998155613567720, -60901681182976, 998980224345617],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1680672268908, 0, 31785180354125930, 13791686306225536, -1760277988274646, -6598872542210792, -2902937006524103, 823730406877818, -1000000000000000, -452803051395119, 591261970424679, 985943688232995, 286842581724868, -738507956747768, -921320815179063],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1422475106686, 23458304016578253, 17922118083685936, 10603392510681493, 3727537285339597, -707919726216033, -1720682364454477, -1000000000000000, -795929281131302, -265288843914068, 377734843624326, 867265137017346, 988492535184909, 664606126485685]]
private def Lint (i j : Fin 26) : ℤ := (Ldata[i.val]!)[j.val]!
def L := IntegerInverse.matrix Lint
def radius : ℚ := 1/10^22
def system (i : Fin 26) := equation 13 i
def J := SparseRoot.around L (1/10^8)


set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem centers : ∀ k : Fin 26,|rational (centerQ c) (system k)|≤radius/8 := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem budget : ∀ i : Fin 26,∑ j,|Pint i j|≤4*IntegerInverse.den := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem right_inverse : ∀ i : Fin 26,4*∑ j,|IntegerInverse.errorTerm Pint Lint i j|≤IntegerInverse.den^2 := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem left_inverse : ∀ i : Fin 26,4*∑ j,|IntegerInverse.errorTerm Lint Pint i j|≤IntegerInverse.den^2 := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_0 : ∀ j : Fin 26,(J (0:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (0:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (0:Fin 26) j).hi≤(J (0:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_1 : ∀ j : Fin 26,(J (1:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (1:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (1:Fin 26) j).hi≤(J (1:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_2 : ∀ j : Fin 26,(J (2:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (2:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (2:Fin 26) j).hi≤(J (2:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_3 : ∀ j : Fin 26,(J (3:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (3:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (3:Fin 26) j).hi≤(J (3:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_4 : ∀ j : Fin 26,(J (4:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (4:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (4:Fin 26) j).hi≤(J (4:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_5 : ∀ j : Fin 26,(J (5:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (5:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (5:Fin 26) j).hi≤(J (5:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_6 : ∀ j : Fin 26,(J (6:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (6:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (6:Fin 26) j).hi≤(J (6:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_7 : ∀ j : Fin 26,(J (7:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (7:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (7:Fin 26) j).hi≤(J (7:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_8 : ∀ j : Fin 26,(J (8:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (8:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (8:Fin 26) j).hi≤(J (8:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_9 : ∀ j : Fin 26,(J (9:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (9:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (9:Fin 26) j).hi≤(J (9:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_10 : ∀ j : Fin 26,(J (10:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (10:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (10:Fin 26) j).hi≤(J (10:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_11 : ∀ j : Fin 26,(J (11:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (11:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (11:Fin 26) j).hi≤(J (11:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_12 : ∀ j : Fin 26,(J (12:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (12:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (12:Fin 26) j).hi≤(J (12:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_13 : ∀ j : Fin 26,(J (13:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (13:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (13:Fin 26) j).hi≤(J (13:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_14 : ∀ j : Fin 26,(J (14:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (14:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (14:Fin 26) j).hi≤(J (14:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_15 : ∀ j : Fin 26,(J (15:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (15:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (15:Fin 26) j).hi≤(J (15:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_16 : ∀ j : Fin 26,(J (16:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (16:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (16:Fin 26) j).hi≤(J (16:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_17 : ∀ j : Fin 26,(J (17:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (17:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (17:Fin 26) j).hi≤(J (17:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_18 : ∀ j : Fin 26,(J (18:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (18:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (18:Fin 26) j).hi≤(J (18:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_19 : ∀ j : Fin 26,(J (19:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (19:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (19:Fin 26) j).hi≤(J (19:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_20 : ∀ j : Fin 26,(J (20:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (20:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (20:Fin 26) j).hi≤(J (20:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_21 : ∀ j : Fin 26,(J (21:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (21:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (21:Fin 26) j).hi≤(J (21:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_22 : ∀ j : Fin 26,(J (22:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (22:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (22:Fin 26) j).hi≤(J (22:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_23 : ∀ j : Fin 26,(J (23:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (23:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (23:Fin 26) j).hi≤(J (23:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_24 : ∀ j : Fin 26,(J (24:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (24:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (24:Fin 26) j).hi≤(J (24:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure_25 : ∀ j : Fin 26,(J (25:Fin 26) j).lo≤(SparseRoot.sparseJacobian system (cube c radius) (25:Fin 26) j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) (25:Fin 26) j).hi≤(J (25:Fin 26) j).hi := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem enclosure (i : Fin 26) : ∀ j : Fin 26,(J i j).lo≤(SparseRoot.sparseJacobian system (cube c radius) i j).lo ∧
    (SparseRoot.sparseJacobian system (cube c radius) i j).hi≤(J i j).hi := by
  fin_cases i
  · exact enclosure_0
  · exact enclosure_1
  · exact enclosure_2
  · exact enclosure_3
  · exact enclosure_4
  · exact enclosure_5
  · exact enclosure_6
  · exact enclosure_7
  · exact enclosure_8
  · exact enclosure_9
  · exact enclosure_10
  · exact enclosure_11
  · exact enclosure_12
  · exact enclosure_13
  · exact enclosure_14
  · exact enclosure_15
  · exact enclosure_16
  · exact enclosure_17
  · exact enclosure_18
  · exact enclosure_19
  · exact enclosure_20
  · exact enclosure_21
  · exact enclosure_22
  · exact enclosure_23
  · exact enclosure_24
  · exact enclosure_25

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
theorem exact_contacts : ∃ x : Vec 26,(∀ k,(cube c radius k).Holds (extend x k)) ∧
    ∀ i : Fin 26,Expr.value (extend x) (equation 13 i)=0 :=
  IntegerInverse.fixed system Pint Lint c enclosure (by norm_num [radius]) (by norm_num) centers budget
    right_inverse left_inverse (by norm_num)

end
end MO136061.Block13Contact

end

section

/-! Exact contact, feasibility, energy and positive-definiteness checks for cutoffs 75 through 80. -/

open Finset MO136061.IntervalForms MO136061.IntervalForms.Expr MO136061.ValidatedRoot MO136061.Block13Contact
open MO136061.ContactRows MO136061.ContactVariance MO136061.NearMatrices MO136061.CertifiedGram
open MO136061.Normalized MO136061.FourierDeficit MO136061.Geometry
namespace MO136061.Block13Full
noncomputable section

def u := cube c radius
def Jlo : ℚ := 40672229/25000000
def Jhi : ℚ := 162688919/100000000
def pair : ℚ := 2567661/2000000
def slope : ℚ := 18466597/12500000
def D : ℚ := 9567/1250000
def X : ℚ := 1995593/2000000
def β : ℚ := 9/10
def γ : ℚ := 83
def moments : ℕ → Box
  | 0 => ⟨61467001939689/100000000000000,61467001939694/100000000000000⟩
  | 1 => ⟨99999999999998/100000000000000,100000000000002/100000000000000⟩
  | 2 => ⟨2875539864892/100000000000000,2875539864897/100000000000000⟩
  | 3 => ⟨77933314005261/100000000000000,77933314005266/100000000000000⟩
  | 4 => ⟨2379608730391/100000000000000,2379608730396/100000000000000⟩
  | 5 => ⟨31424737721932/100000000000000,31424737721937/100000000000000⟩
  | 6 => ⟨1247799521650/100000000000000,1247799521655/100000000000000⟩
  | 7 => ⟨-2519688065697/100000000000000,-2519688065692/100000000000000⟩
  | 8 => ⟨207659026251/100000000000000,207659026256/100000000000000⟩
  | 9 => ⟨-8057526677674/100000000000000,-8057526677669/100000000000000⟩
  | 10 => ⟨-283376450021/100000000000000,-283376450016/100000000000000⟩
  | 11 => ⟨509941161662/100000000000000,509941161667/100000000000000⟩
  | 12 => ⟨-308066427428/100000000000000,-308066427423/100000000000000⟩
  | 13 => ⟨3862985190381/100000000000000,3862985190386/100000000000000⟩
  | 14 => ⟨-209130518222/100000000000000,-209130518217/100000000000000⟩
  | 15 => ⟨-170756317564/100000000000000,-170756317559/100000000000000⟩
  | 16 => ⟨-189584834851/100000000000000,-189584834846/100000000000000⟩
  | 17 => ⟨-2435002156385/100000000000000,-2435002156380/100000000000000⟩
  | 18 => ⟨-223740270648/100000000000000,-223740270643/100000000000000⟩
  | 19 => ⟨72034224647/100000000000000,72034224652/100000000000000⟩
  | 20 => ⟨-233975501903/100000000000000,-233975501898/100000000000000⟩
  | 21 => ⟨1817236099588/100000000000000,1817236099593/100000000000000⟩
  | 22 => ⟨-219232768215/100000000000000,-219232768210/100000000000000⟩
  | 23 => ⟨-34413140522/100000000000000,-34413140517/100000000000000⟩
  | 24 => ⟨-214314474834/100000000000000,-214314474829/100000000000000⟩
  | 25 => ⟨-1538044277854/100000000000000,-1538044277849/100000000000000⟩
  | 26 => ⟨-220992002074/100000000000000,-220992002069/100000000000000⟩
  | 27 => ⟨17613258517/100000000000000,17613258522/100000000000000⟩
  | 28 => ⟨-222411284331/100000000000000,-222411284326/100000000000000⟩
  | 29 => ⟨1449056235674/100000000000000,1449056235679/100000000000000⟩
  | 30 => ⟨-220161563711/100000000000000,-220161563706/100000000000000⟩
  | 31 => ⟨-9317025236/100000000000000,-9317025231/100000000000000⟩
  | 32 => ⟨-221850702770/100000000000000,-221850702765/100000000000000⟩
  | 33 => ⟨-1511908223656/100000000000000,-1511908223651/100000000000000⟩
  | 34 => ⟨-220707364579/100000000000000,-220707364574/100000000000000⟩
  | 35 => ⟨4947040741/100000000000000,4947040746/100000000000000⟩
  | 36 => ⟨-215030114587/100000000000000,-215030114582/100000000000000⟩
  | 37 => ⟨1757184590189/100000000000000,1757184590194/100000000000000⟩
  | 38 => ⟨-220035965366/100000000000000,-220035965361/100000000000000⟩
  | 39 => ⟨-2556603788/100000000000000,-2556603783/100000000000000⟩
  | 40 => ⟨-232866120466/100000000000000,-232866120461/100000000000000⟩
  | 41 => ⟨-2320314742647/100000000000000,-2320314742642/100000000000000⟩
  | 42 => ⟨-221548194252/100000000000000,-221548194247/100000000000000⟩
  | 43 => ⟨1231940058/100000000000000,1231940063/100000000000000⟩
  | 44 => ⟨-191483826798/100000000000000,-191483826793/100000000000000⟩
  | 45 => ⟨3645674875594/100000000000000,3645674875599/100000000000000⟩
  | 46 => ⟨-216472189144/100000000000000,-216472189139/100000000000000⟩
  | 47 => ⟨-510897583/100000000000000,-510897578/100000000000000⟩
  | 48 => ⟨-306281806071/100000000000000,-306281806066/100000000000000⟩
  | 49 => ⟨-7675466417490/100000000000000,-7675466417485/100000000000000⟩
  | 50 => ⟨-244902111784/100000000000000,-244902111779/100000000000000⟩
  | 51 => ⟨146101205/100000000000000,146101210/100000000000000⟩
  | 52 => ⟨297231373468/100000000000000,297231373473/100000000000000⟩
  | 53 => ⟨35561131689892/100000000000000,35561131689897/100000000000000⟩
  | 54 => ⟨1362593685630/100000000000000,1362593685635/100000000000000⟩
  | 55 => ⟨81132189964022/100000000000000,81132189964027/100000000000000⟩
  | 56 => ⟨2459776352133/100000000000000,2459776352138/100000000000000⟩
  | 57 => ⟨99835458035255/100000000000000,99835458035260/100000000000000⟩
  | 58 => ⟨2871207154945/100000000000000,2871207154950/100000000000000⟩
  | 59 => ⟨74519263674012/100000000000000,74519263674017/100000000000000⟩
  | 60 => ⟨2293281948547/100000000000000,2293281948552/100000000000000⟩
  | 61 => ⟨27310075894456/100000000000000,27310075894461/100000000000000⟩
  | 62 => ⟨1132371119039/100000000000000,1132371119044/100000000000000⟩
  | 63 => ⟨-4859714993346/100000000000000,-4859714993341/100000000000000⟩
  | 64 => ⟨121910051096/100000000000000,121910051101/100000000000000⟩
  | 65 => ⟨-8275117161144/100000000000000,-8275117161139/100000000000000⟩
  | 66 => ⟨-317153893733/100000000000000,-317153893728/100000000000000⟩
  | 67 => ⟨1073609124119/100000000000000,1073609124124/100000000000000⟩
  | 68 => ⟨-307108460625/100000000000000,-307108460620/100000000000000⟩
  | 69 => ⟨4055500845426/100000000000000,4055500845431/100000000000000⟩
  | 70 => ⟨-201326874995/100000000000000,-201326874990/100000000000000⟩
  | 71 => ⟨-368689789241/100000000000000,-368689789236/100000000000000⟩
  | 72 => ⟨-188178050599/100000000000000,-188178050594/100000000000000⟩
  | 73 => ⟨-2547012280209/100000000000000,-2547012280204/100000000000000⟩
  | 74 => ⟨-226215278840/100000000000000,-226215278835/100000000000000⟩
  | 75 => ⟨158469646174/100000000000000,158469646179/100000000000000⟩
  | 76 => ⟨-234979982421/100000000000000,-234979982416/100000000000000⟩
  | 77 => ⟨1878954612658/100000000000000,1878954612663/100000000000000⟩
  | 78 => ⟨-218291130569/100000000000000,-218291130564/100000000000000⟩
  | 79 => ⟨-79069461972/100000000000000,-79069461967/100000000000000⟩
  | 80 => ⟨-213622782203/100000000000000,-213622782198/100000000000000⟩
  | 81 => ⟨-1566752997319/100000000000000,-1566752997314/100000000000000⟩
  | 82 => ⟨-221355525775/100000000000000,-221355525770/100000000000000⟩
  | 83 => ⟨46202015595/100000000000000,46202015600/100000000000000⟩
  | 84 => ⟨-222966358421/100000000000000,-222966358416/100000000000000⟩
  | 85 => ⟨1451828797260/100000000000000,1451828797265/100000000000000⟩
  | 86 => ⟨-220099142453/100000000000000,-220099142448/100000000000000⟩
  | 87 => ⟨-35056481423/100000000000000,-35056481418/100000000000000⟩
  | 88 => ⟨-221289840151/100000000000000,-221289840146/100000000000000⟩
  | 89 => ⟨-1488577170268/100000000000000,-1488577170263/100000000000000⟩
  | 90 => ⟨-220499834221/100000000000000,-220499834216/100000000000000⟩
  | 91 => ⟨39575896189/100000000000000,39575896194/100000000000000⟩
  | 92 => ⟨-215759200759/100000000000000,-215759200754/100000000000000⟩
  | 93 => ⟨1699512901676/100000000000000,1699512901681/100000000000000⟩
  | 94 => ⟨-220701876934/100000000000000,-220701876929/100000000000000⟩
  | 95 => ⟨-65971562552/100000000000000,-65971562547/100000000000000⟩
  | 96 => ⟨-231679333645/100000000000000,-231679333640/100000000000000⟩
  | 97 => ⟨-2204980085457/100000000000000,-2204980085452/100000000000000⟩
  | 98 => ⟨-219657822244/100000000000000,-219657822239/100000000000000⟩
  | 99 => ⟨147194607597/100000000000000,147194607602/100000000000000⟩
  | 100 => ⟨-193806966414/100000000000000,-193806966409/100000000000000⟩
  | 101 => ⟨3409181302015/100000000000000,3409181302020/100000000000000⟩
  | 102 => ⟨-223163973009/100000000000000,-223163973004/100000000000000⟩
  | 103 => ⟨-448317902110/100000000000000,-448317902105/100000000000000⟩
  | 104 => ⟨-301551599488/100000000000000,-301551599483/100000000000000⟩
  | 105 => ⟨-7124712472792/100000000000000,-7124712472787/100000000000000⟩
  | 106 => ⟨-201722138853/100000000000000,-201722138848/100000000000000⟩
  | j => raw 13 u j


set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem enclosure (j : ℕ) : (moments j).lo≤(raw 13 u j).lo ∧ (raw 13 u j).hi≤(moments j).hi := by
  by_cases hh : j<107
  · interval_cases j <;> decide +kernel
  · have e : moments j=raw 13 u j := by
      match j with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33|34|35|36|37|38|39|40|41|42|43|44|45|46|47|48|49|50|51|52|53|54|55|56|57|58|59|60|61|62|63|64|65|66|67|68|69|70|71|72|73|74|75|76|77|78|79|80|81|82|83|84|85|86|87|88|89|90|91|92|93|94|95|96|97|98|99|100|101|102|103|104|105|106 => omega
      | _+107 => rfl
    rw [e]; exact ⟨le_rfl,le_rfl⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def sinFactor : Array (Array ℤ) := #[
  #[1200067345],
  #[128040110, 1236099858],
  #[0, 0, 1287343698],
  #[550381058, -688170, 0, 1143711425],
  #[57985729, 528990871, 0, 62960323, 1157154658],
  #[0, 0, 594930251, 0, 0, 1169049509],
  #[-128621055, 97135716, 0, 642069907, -1086318, 0, 1099444958],
  #[86364260, -134043287, 0, 30997672, 629814613, 0, 93851753, 1106235667],
  #[0, 0, -55856462, 0, 0, 682520091, 0, 0, 1131470044],
  #[-57567949, 73121925, 0, -108065147, 60287877, 0, 657651150, 3375474, 0, 1102537423],
  #[69135973, -62916010, 0, 52664929, -112163903, 0, 60355607, 649908560, 0, 69764117, 1107000471],
  #[0, 0, 23019887, 0, 0, -72399703, 0, 0, 725228700, 0, 0, 1114298459],
  #[-86715386, 88593816, 0, -18124964, 38494667, 0, -149897506, 97218400, 0, 686474471, -776557, 0, 1085212932],
  #[82046218, -92788557, 0, 34958156, -22604946, 0, 86333067, -155260597, 0, 40548895, 680927716, 0, 109146415, 1086998280],
  #[0, 0, -14894674, 0, 0, 33096833, 0, 0, -85748510, 0, 0, 758554749, 0, 0, 1099758228],
  #[-68808417, 75974861, 0, -58198724, 56487900, 0, -42339103, 63799584, 0, -136158049, 81705991, 0, 688623298, -17870984, 0, 1097667866],
  #[70862347, -74053800, 0, 51500054, -62940514, 0, 61282911, -46284032, 0, 72258667, -142026856, 0, 51865079, 685347176, 0, 136275060, 1094985408],
  #[0, 0, 12172647, 0, 0, -23891128, 0, 0, 44963873, 0, 0, -106253762, 0, 0, 820987507, 0, 0, 612479550],
  #[-82378896, 87882928, 0, -32187167, 38367346, 0, -94099851, 95495185, 0, -20114104, 34658994, 0, -172604054, 151840896, 0, 711784253, -772369698, 0, 754248829],
  #[81797711, -88536596, 0, 34034849, -36401767, 0, 89490251, -100072475, 0, 31355001, -23543933, 0, 136220572, -185754235, 0, -684430827, 800638328, 0, -424517637, 628165113],
  #[0, 0, -11777190, 0, 0, 22532526, 0, 0, -40293691, 0, 0, 84854173, 0, 0, -835324635, 0, 0, -192924368, 0, 0, 699584621],
  #[-70496679, 75115970, 0, -52770740, 59660386, 0, -58369084, 55570291, 0, -78327678, 109858747, 0, -38634713, -667840261, 0, -174373403, -902036301, 0, 255194195, 113951846, 0, 623663315],
  #[69761093, -75576531, 0, 55114390, -57792775, 0, 51374976, -61352982, 0, 104612820, -86222624, 0, -673888426, 30282242, 0, -918644907, -61933856, 0, -47697504, 274731356, 0, -71926938, 621989477],
  #[0, 0, 13399120, 0, 0, -27382453, 0, 0, 60349391, 0, 0, -756062520, 0, 0, -913457040, 0, 0, -86544953, 0, 0, 220194050, 0, 0, 659716114],
  #[-82233744, 90844148, 0, -34024974, 29465774, 0, -88367189, 127161123, 0, -36598576, -677313017, 0, -114676870, -922663050, 0, 18712026, 14099288, 0, -83941756, -18768966, 0, 285013846, 59844591, 0, 621052217],
  #[84931760, -88740015, 0, 24669568, -37708548, 0, 122482427, -97205635, 0, -686571528, 5143796, 0, -930454198, -21613665, 0, 17364065, 17415214, 0, 30535760, -79629007, 0, 27112244, 289552745, 0, -52614931, 620746426],
  #[0, 0, -18780887, 0, 0, 50179647, 0, 0, -733618416, 0, 0, -964469035, 0, 0, 3504108, 0, 0, 35001316, 0, 0, -50535637, 0, 0, 241280031, 0, 0, 655181800],
  #[-69190976, 67450281, 0, -53314871, 89544980, 0, -59048373, -660748360, 0, -71788440, -970871654, 0, 6414996, 22837064, 0, -18479488, 894676, 0, 28881972, 16308408, 0, -80024661, -28593456, 0, 292749864, 56113358, 0, 621878961],
  #[61856667, -73446106, 0, 86005240, -59984228, 0, -672255617, -557889, 0, -975805223, -10357635, 0, 24774806, 4865657, 0, -2796822, -18106708, 0, -2249864, 33177156, 0, -19645924, -82613193, 0, 31431575, 296142754, 0, -58965029, 619938481],
  #[0, 0, 39109072, 0, 0, -704816416, 0, 0, -1012666899, 0, 0, 20311539, 0, 0, -1782338, 0, 0, -6201026, 0, 0, 13943023, 0, 0, -52486789, 0, 0, 247020638, 0, 0, 654935147],
  #[-85768231, 117011291, 0, -30790947, -655764411, 0, -93630659, -999845792, 0, 3973204, 32260022, 0, -12325621, -6397990, 0, 6140457, 14001159, 0, -14252064, -14088030, 0, 36595797, 24320238, 0, -85975021, -31877953, 0, 299696572, 65273068, 0, 616393109],
  #[111927038, -95056819, 0, -671735913, 3268957, 0, -1004038302, -8315546, 0, 34879776, 2257378, 0, -9718719, -10932065, 0, 15382650, 4675358, 0, -5693550, -18813004, 0, 20765910, 38857096, 0, -25283180, -87809891, 0, 37105514, 304287043, 0, -73290559, 610861515],
  #[0, 0, -631534005, 0, 0, -1088648016, 0, 0, 38424273, 0, 0, -15530084, 0, 0, 11366809, 0, 0, -16181056, 0, 0, 4877903, 0, 0, 11874313, 0, 0, -51740195, 0, 0, 246083681, 0, 0, 652520209],
  #[-60410979, -570360795, 0, -61933459, -1093414968, 0, 3939956, 47636944, 0, -4965183, -21385036, 0, 2687258, 20924334, 0, -6677693, -15849997, 0, -10106429, 22984204, 0, -17636796, -26198139, 0, 38318091, 32415848, 0, -87786422, -43551808, 0, 309096065, 88452126, 0, 597305557],
  #[-596751951, 3495684, 0, -1096922721, -1862419, 0, 53492953, 461896, 0, -26646396, -2727244, 0, 23854871, 823743, 0, -20037935, -3194232, 0, 28934923, 2797609, 0, -26242179, -19044630, 0, 30692156, 39904908, 0, -36412638, -90582241, 0, 51773575, 317686778, 0, -111042245, 576837190],
  #[0, 0, -1292488244, 0, 0, 80405473, 0, 0, -43328471, 0, 0, 33756646, 0, 0, -29732674, 0, 0, 51953991, 0, 0, -28214845, 0, 0, 14389660, 0, 0, 3005396, 0, 0, -43128208, 0, 0, 237148952, 0, 0, 629567075],
  #[-115247435, -1284082519, 0, -7569741, 97920512, 0, 9368166, -58177549, 0, -5976912, 42594174, 0, 9423273, -42215730, 0, -5287165, 34706095, 0, 53917183, -45177756, 0, -5446941, 41137531, 0, -8983245, -44920717, 0, 34727149, 50079767, 0, -88239008, -69244410, 0, 332075910, 153417578, 0, 480444430],
  #[-1343571582, 26532328, 0, 143198063, -13718092, 0, -96870019, 25302358, 0, 64624011, -9514934, 0, -69988530, 27693708, 0, 48354381, -12520476, 0, -109910792, 39107998, 0, 57606969, -12758643, 0, -59762189, 55909, 0, 56539552, 30691449, 0, -67224483, -88854341, 0, 90105436, 359313625, 0, -251360247, 76188466]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def cosFactor : Array (Array ℤ) := #[
  #[1200067345],
  #[-128040110, 1236099858],
  #[0, 0, 1236226349],
  #[550381058, 688170, 0, 1143711425],
  #[-57985729, 528990871, 0, -62960323, 1157154658],
  #[0, 0, 445786615, 0, 0, 1165490369],
  #[-128621055, -97135716, 0, 642069907, 1086318, 0, 1099444958],
  #[-86364260, -134043287, 0, -30997672, 629814613, 0, -93851753, 1106235667],
  #[0, 0, -195411943, 0, 0, 562474113, 0, 0, 1106106169],
  #[-57567949, -73121925, 0, -108065147, -60287877, 0, 657651150, -3375474, 0, 1102537423],
  #[-69135973, -62916010, 0, -52664929, -112163903, 0, -60355607, 649908560, 0, -69764117, 1107000471],
  #[0, 0, -139258317, 0, 0, -152913653, 0, 0, 572180463, 0, 0, 1111234452],
  #[-86715386, -88593816, 0, -18124964, -38494667, 0, -149897506, -97218400, 0, 686474471, 776557, 0, 1085212932],
  #[-82046218, -92788557, 0, -34958156, -22604946, 0, -86333067, -155260597, 0, -40548895, 680927716, 0, -109146415, 1086998280],
  #[0, 0, -156839363, 0, 0, -81641927, 0, 0, -205455096, 0, 0, 595586536, 0, 0, 1101197618],
  #[-68808417, -75974861, 0, -58198724, -56487900, 0, -42339103, -63799584, 0, -136158049, -81705991, 0, 688623298, 17870984, 0, 1097667866],
  #[-70862347, -74053800, 0, -51500054, -62940514, 0, -61282911, -46284032, 0, -72258667, -142026856, 0, -51865079, 685347176, 0, -136275060, 1094985408],
  #[0, 0, -149690546, 0, 0, -104048001, 0, 0, -125804820, 0, 0, -180683446, 0, 0, 553142495, 0, 0, 1431285209],
  #[-82378896, -87882928, 0, -32187167, -38367346, 0, -94099851, -95495185, 0, -20114104, -34658994, 0, -172604054, -151840896, 0, 711784253, 772369698, 0, 754248829],
  #[-81797711, -88536596, 0, -34034849, -36401767, 0, -89490251, -100072475, 0, -31355001, -23543933, 0, -136220572, -185754235, 0, 684430827, 800638328, 0, 424517637, 628165113],
  #[0, 0, -151768734, 0, 0, -98330931, 0, 0, -141090355, 0, 0, -135704026, 0, 0, 494790128, 0, 0, 1302743257, 0, 0, 571635611],
  #[-70496679, -75115970, 0, -52770740, -59660386, 0, -58369084, -55570291, 0, -78327678, -109858747, 0, -38634713, 667840261, 0, -174373403, 902036301, 0, 255194195, -113951846, 0, 623663315],
  #[-69761093, -75576531, 0, -55114390, -57792775, 0, -51374976, -61352982, 0, -104612820, -86222624, 0, 673888426, 30282242, 0, 918644907, -61933856, 0, 47697504, 274731356, 0, 71926938, 621989477],
  #[0, 0, -154091000, 0, 0, -90354683, 0, 0, -172889080, 0, 0, 582913562, 0, 0, 945014894, 0, 0, -58223869, 0, 0, 326755237, 0, 0, 592631247],
  #[-82233744, -90844148, 0, -34024974, -29465774, 0, -88367189, -127161123, 0, -36598576, 677313017, 0, -114676870, 922663050, 0, 18712026, -14099288, 0, -83941756, 18768966, 0, 285013846, -59844591, 0, 621052217],
  #[-84931760, -88740015, 0, -24669568, -37708548, 0, -122482427, -97205635, 0, 686571528, 5143796, 0, 930454198, -21613665, 0, -17364065, 17415214, 0, -30535760, -79629007, 0, -27112244, 289552745, 0, 52614931, 620746426],
  #[0, 0, -144471386, 0, 0, -128712310, 0, 0, 577413729, 0, 0, 971160031, 0, 0, -40263635, 0, 0, 11590775, 0, 0, -101618696, 0, 0, 332217887, 0, 0, 594142597],
  #[-69190976, -67450281, 0, -53314871, -89544980, 0, -59048373, 660748360, 0, -71788440, 970871654, 0, 6414996, -22837064, 0, -18479488, -894676, 0, 28881972, -16308408, 0, -80024661, 28593456, 0, 292749864, -56113358, 0, 621878961],
  #[-61856667, -73446106, 0, -86005240, -59984228, 0, 672255617, -557889, 0, 975805223, -10357635, 0, -24774806, 4865657, 0, 2796822, -18106708, 0, 2249864, 33177156, 0, 19645924, -82613193, 0, -31431575, 296142754, 0, 58965029, 619938481],
  #[0, 0, -177744721, 0, 0, 585069990, 0, 0, 992689943, 0, 0, -39913698, 0, 0, 10015938, 0, 0, -23878549, 0, 0, 51943106, 0, 0, -112155949, 0, 0, 343641070, 0, 0, 586743393],
  #[-85768231, -117011291, 0, -30790947, 655764411, 0, -93630659, 999845792, 0, 3973204, -32260022, 0, -12325621, 6397990, 0, 6140457, -14001159, 0, -14252064, 14088030, 0, 36595797, -24320238, 0, -85975021, 31877953, 0, 299696572, -65273068, 0, 616393109],
  #[-111927038, -95056819, 0, 671735913, 3268957, 0, 1004038302, -8315546, 0, -34879776, 2257378, 0, 9718719, -10932065, 0, -15382650, 4675358, 0, 5693550, -18813004, 0, -20765910, 38857096, 0, 25283180, -87809891, 0, -37105514, 304287043, 0, 73290559, 610861515],
  #[0, 0, 485146900, 0, 0, 1089011645, 0, 0, -48686807, 0, 0, 19333892, 0, 0, -26992876, 0, 0, 12993556, 0, 0, -39765562, 0, 0, 64450763, 0, 0, -122424186, 0, 0, 365300956, 0, 0, 562671176],
  #[-60410979, 570360795, 0, -61933459, 1093414968, 0, 3939956, -47636944, 0, -4965183, 21385036, 0, 2687258, -20924334, 0, -6677693, 15849997, 0, -10106429, -22984204, 0, -17636796, 26198139, 0, 38318091, -32415848, 0, -87786422, 43551808, 0, 309096065, -88452126, 0, 597305557],
  #[596751951, 3495684, 0, 1096922721, -1862419, 0, -53492953, 461896, 0, 26646396, -2727244, 0, -23854871, 823743, 0, 20037935, -3194232, 0, -28934923, 2797609, 0, 26242179, -19044630, 0, -30692156, 39904908, 0, 36412638, -90582241, 0, -51773575, 317686778, 0, 111042245, 576837190],
  #[0, 0, 1235032921, 0, 0, -73281237, 0, 0, 38069594, 0, 0, -29700508, 0, 0, 27478263, 0, 0, -18547403, 0, 0, 32681857, 0, 0, -49769205, 0, 0, 77294766, 0, 0, -140075695, 0, 0, 413805341, 0, 0, 471568270],
  #[-115247435, 1284082519, 0, -7569741, -97920512, 0, 9368166, 58177549, 0, -5976912, -42594174, 0, 9423273, 42215730, 0, -5287165, -34706095, 0, 53917183, 45177756, 0, -5446941, -41137531, 0, -8983245, 44920717, 0, 34727149, -50079767, 0, -88239008, 69244410, 0, 332075910, -153417578, 0, 480444430],
  #[1343571582, 26532328, 0, -143198063, -13718092, 0, 96870019, 25302358, 0, -64624011, -9514934, 0, 69988530, 27693708, 0, -48354381, -12520476, 0, 109910792, 39107998, 0, -57606969, -12758643, 0, 59762189, 55909, 0, -56539552, 30691449, 0, 67224483, -88854341, 0, -90105436, 359313625, 0, 251360247, 76188466]]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private def factors (s : Bool) := if s then cosFactor else sinFactor

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_0 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 0 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_1 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 1 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_2 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 2 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_3 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 3 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_4 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 4 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_5 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 5 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_6 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 6 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_7 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 7 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_8 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 8 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_9 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 9 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_10 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 10 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_11 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 11 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_12 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 12 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_13 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 13 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_14 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 14 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_15 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 15 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_16 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 16 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_17 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 17 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_18 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 18 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_19 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 19 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_20 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 20 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_21 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 21 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_22 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 22 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_23 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 23 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_24 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 24 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_25 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 25 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_26 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 26 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_27 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 27 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_28 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 28 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_29 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 29 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_30 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 30 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_31 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 31 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_32 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 32 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_33 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 33 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_34 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 34 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_35 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 35 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_36 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 36 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_row_37 (s : Bool) : ∀ j : Fin 38,FactorGram.encloses 38 (factors s) (table 79 β γ moments s) 37 j=true := by
  cases s <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem matrix_checked (s : Bool) : ∃ F : Array (Array ℤ), (∀ i j : Fin 38,FactorGram.encloses 38 F (table 79 β γ moments s) i j=true) ∧ FactorGram.tol*38<FactorGram.gap := by
  refine ⟨factors s,?_,by decide +kernel⟩
  intro i
  fin_cases i
  · exact matrix_row_0 s
  · exact matrix_row_1 s
  · exact matrix_row_2 s
  · exact matrix_row_3 s
  · exact matrix_row_4 s
  · exact matrix_row_5 s
  · exact matrix_row_6 s
  · exact matrix_row_7 s
  · exact matrix_row_8 s
  · exact matrix_row_9 s
  · exact matrix_row_10 s
  · exact matrix_row_11 s
  · exact matrix_row_12 s
  · exact matrix_row_13 s
  · exact matrix_row_14 s
  · exact matrix_row_15 s
  · exact matrix_row_16 s
  · exact matrix_row_17 s
  · exact matrix_row_18 s
  · exact matrix_row_19 s
  · exact matrix_row_20 s
  · exact matrix_row_21 s
  · exact matrix_row_22 s
  · exact matrix_row_23 s
  · exact matrix_row_24 s
  · exact matrix_row_25 s
  · exact matrix_row_26 s
  · exact matrix_row_27 s
  · exact matrix_row_28 s
  · exact matrix_row_29 s
  · exact matrix_row_30 s
  · exact matrix_row_31 s
  · exact matrix_row_32 s
  · exact matrix_row_33 s
  · exact matrix_row_34 s
  · exact matrix_row_35 s
  · exact matrix_row_36 s
  · exact matrix_row_37 s

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem delta (a b : ContactTables.Vec) (ball : Ball 79 a b) (oa : a 3=0) (ob : 0≤b 3)
    (best : (Jlo:ℝ)≤score 79 a b) : deficit (wave 79 a b)≤(D:ℝ) := by
  have s0 := CertifiedDeficit.initial (A:=731011/10000000) (by decide) ball oa ob best (by decide +kernel)
  have s1 := CertifiedDeficit.step (m:=13) (B:=157313/5000000) (t:=1/78) (h:=95591/62500) (by decide) (by decide) (by decide)
    ball oa best s0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s2 := CertifiedDeficit.step (m:=13) (B:=34681/2500000) (t:=1/171) (h:=250849/250000) (by decide) (by decide) (by decide)
    ball oa best s1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s3 := CertifiedDeficit.step (m:=13) (B:=17767/2000000) (t:=1/406) (h:=666271/1000000) (by decide) (by decide) (by decide)
    ball oa best s2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s4 := CertifiedDeficit.step (m:=13) (B:=1967/250000) (t:=1/630) (h:=2665859/5000000) (by decide) (by decide) (by decide)
    ball oa best s3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s5 := CertifiedDeficit.step (m:=13) (B:=38449/5000000) (t:=1/703) (h:=501773/1000000) (by decide) (by decide) (by decide)
    ball oa best s4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s6 := CertifiedDeficit.step (m:=13) (B:=15319/2000000) (t:=1/741) (h:=2480291/5000000) (by decide) (by decide) (by decide)
    ball oa best s5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s7 := CertifiedDeficit.step (m:=13) (B:=598/78125) (t:=1/741) (h:=4950799/10000000) (by decide) (by decide) (by decide)
    ball oa best s6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s8 := CertifiedDeficit.step (m:=13) (B:=9567/1250000) (t:=1/741) (h:=4949151/10000000) (by decide) (by decide) (by decide)
    ball oa best s7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact s8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem phase {N : ℕ} (low : 75≤N) (high : N≤80) {a b : ContactTables.Vec} (ball : Ball N a b)
    (maximal : Maximal N a b) : Phased N a b := by
  obtain ⟨v,env,eq⟩ := exact_contacts
  apply FactorPhase.phase (m:=13) (k:=38) (by decide) (by decide) (by decide) (by decide)
    low high high u env eq β γ X Jlo Jhi pair slope D moments 12 (by decide +kernel) _ (by decide +kernel)
    (by decide +kernel) _ _ (by decide +kernel) enclosure matrix_checked (by decide +kernel) (by decide +kernel) delta ball maximal
  · intro l hl; have h : l<7 := mem_range.mp hl; interval_cases l <;> decide +kernel
  · intro l hl; have h : l<7 := mem_range.mp hl; interval_cases l <;> decide +kernel
  · intro l hl; have h : l<6 := List.mem_range.mp hl; interval_cases l <;> decide +kernel

end
end MO136061.Block13Full

end

theorem OMA.solution : OMA.R_mo_136061_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro N lo hi
  dsimp only
  intro a b ball best
  exact MO136061.Block13Full.phase lo hi ball best

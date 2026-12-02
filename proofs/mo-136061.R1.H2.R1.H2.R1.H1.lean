import OMAReductions.R_mo_136061_R1_H2_R1_H2_R1
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Reflection through cutoff twenty, including the one-, two- and three-mode equality cases.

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

/-! A feasible sharp third-and-ninth-harmonic comparator. -/

open Finset MO136061.Geometry MO136061.Normalized

namespace MO136061.ThirdNinth
noncomputable section

def z : ℝ := Real.sqrt (29/120)
def C : ℝ := Real.sqrt ((1+z)/2)
def ratio : ℝ := 10*(2*z-1)
def lam : ℝ := (1+z)/2*(1+10*(2*z-1)^2)

theorem zsq : z^2=29/120 := Real.sq_sqrt (by norm_num)
theorem zbox : 491/1000 ≤ z ∧ z ≤ 492/1000 := by
  have pos := Real.sqrt_nonneg (29/120)
  change 0≤z at pos
  constructor
  · by_contra! h
    linarith only [mul_pos (sub_pos.mpr h) (show 0<491/1000+z by linarith),zsq]
  · by_contra! h
    linarith only [mul_pos (sub_pos.mpr h) (show 0<492/1000+z by linarith),zsq]

theorem csq : C^2=(1+z)/2 := Real.sq_sqrt (by linarith [zbox.1])
theorem cpos : 1/2≤C := by
  have hp : 0≤C := Real.sqrt_nonneg _
  by_contra! h
  linarith only [mul_pos (sub_pos.mpr h) (show 0<1/2+C by linarith),csq,zbox.1]

theorem lam_pos : 0<lam := by
  unfold lam
  exact mul_pos (by linarith [zbox.1]) (by positivity)

def cubic (x : ℝ) := C*(x+ratio*(4*x^3-3*x))

theorem cubic_bound (x : ℝ) (h : |x|≤1) : |cubic x|≤lam := by
  have rank : 1+ratio*(12*C^2-3)=0 := by
    rw [csq]; unfold ratio; linear_combination 120*zsq
  have top : lam=cubic C := by
    unfold lam cubic ratio
    linear_combination -(1+10*(2*z-1)^2+40*(2*z-1)*C^2)*csq
  have identity (y : ℝ) : lam-cubic y=(-4*C*ratio)*(y-C)^2*(y+2*C) := by
    rw [top]
    unfold cubic
    linear_combination (C*(C-y))*rank
  have coef : 0 ≤ -4*C*ratio := by
    have neg : ratio≤0 := by unfold ratio; linarith only [zbox.2]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [cpos]) neg
  have le (y : ℝ) (hy : -1≤y) : cubic y≤lam := sub_nonneg.mp (by
    rw [identity]
    exact mul_nonneg (mul_nonneg coef (sq_nonneg _)) (by linarith only [cpos,hy]))
  have odd : cubic (-x)= -cubic x := by unfold cubic; ring
  have lo := le (-x) (by linarith [(abs_le.mp h).2])
  rw [odd] at lo
  exact abs_le.mpr ⟨by linarith,le x (abs_le.mp h).1⟩

def coeffs (j : ℕ) : ℝ := if j=3 then C/lam else if j=9 then C*ratio/lam else 0

private theorem two {n : ℕ} (hn : 9≤n) (f : ℕ → ℝ) (h : ∀ j, j≠3 → j≠9 → f j=0) :
    ∑ j ∈ range (n+1), f j = f 3+f 9 := by
  let s : Finset ℕ := {3,9}
  have sub : s ⊆ range (n+1) := by
    intro j hj
    simp [s] at hj
    rcases hj with rfl|rfl <;> simp <;> omega
  rw [←Finset.sum_subset sub (f:=f) (fun j _ hj => h j
    (by intro e; subst j; simp [s] at hj) (by intro e; subst j; simp [s] at hj))]
  simp [s]

theorem feasible {n : ℕ} (hn : 9≤n) : Ball n coeffs 0 := by
  refine ⟨⟨by norm_num [coeffs],rfl,by norm_num [coeffs],rfl,?_⟩,?_⟩
  · intro j _ _ he
    have j3 : j≠3 := by rintro rfl; exact (by decide : ¬Even (3:ℕ)) he
    have j9 : j≠9 := by rintro rfl; exact (by decide : ¬Even (9:ℕ)) he
    simp [coeffs,j3,j9]
  · intro t
    have eq : wave n coeffs 0 t=cubic (Real.cos (3*t))/lam := by
      unfold wave
      rw [two hn _ (fun j h3 h9 => by simp [coeffs,h3,h9])]
      norm_num [coeffs,cubic]
      rw [show (9:ℝ)*t=3*(3*t) by ring,Real.cos_three_mul (3*t)]
      ring
    rw [eq,abs_div,abs_of_pos lam_pos,div_le_one₀ lam_pos]
    exact cubic_bound _ (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)

theorem sharp_score {n : ℕ} (hn : 9≤n) : score n coeffs 0=1/lam := by
  unfold score
  rw [two hn _ (fun j h3 h9 => by simp [coeffs,h3,h9])]
  norm_num [coeffs,weight]
  field_simp [lam_pos.ne']
  unfold lam ratio
  linear_combination (10*(1+10*(2*z-1)^2))*csq

theorem lower_bound {n : ℕ} (hn : 9≤n) {a b : ℕ → ℝ} (h : Maximal n a b) :
    1 ≤ lam*score n a b := by
  have le := h _ _ (feasible hn)
  rw [sharp_score hn] at le
  linarith only [(div_le_iff₀ lam_pos).mp le]

end
end MO136061.ThirdNinth

end

section

/-! Exact real quadratic-form inequalities for the 9–14 contact rule. -/

open Finset MO136061.Normalized MO136061.ThirdNinth

namespace MO136061.DegreeFourteenForms
noncomputable section

def four (t p q r s : ℝ) : ℝ :=
  ((-1277/1014)+(29/9)*t)*p^2 +
  ((-2077/5070)+0*t)*p*q +
  (0+(224/169)*t)*p*r +
  (0+(-244/195)*t)*p*s +
  ((-551/2028)+(29/18)*t)*q^2 +
  (0+(-2806/2535)*t)*q*r +
  (0+(20/13)*t)*q*s +
  ((2491/5070)+(29/45)*t)*r^2 +
  ((-839/11700)+0*t)*r*s +
  ((31/42)+(29/63)*t)*s^2

private theorem lo (p q r s : ℝ) : (p^2+q^2+r^2+s^2)/32 ≤ four (491/1000) p q r s := by
  have e : four (491/1000) p q r s-(p^2+q^2+r^2+s^2)/32 =
    (1773439/6084000)*(p+(-1246200/1773439)*q+(1979712/1773439)*r+(-9344712/8867195)*s)^2 +
    (285653161571/829969452000)*(q+(-178808112228/1428265807855)*r+(134313383880/285653161571)*s)^2 +
    (17720436045770600917/43447845874949100000)*(r+(14221559114734535980/17720436045770600917)*s)^2 +
    (4311517980374353715151347/15948392441193540825300000)*(s)^2 := by unfold four; ring
  apply sub_nonneg.mp
  rw [e]
  positivity

private theorem hi (p q r s : ℝ) : (p^2+q^2+r^2+s^2)/32 ≤ four (123/250) p q r s := by
  have e : four (123/250) p q r s-(p^2+q^2+r^2+s^2)/32 =
    (199227/676000)*(p+(-415400/597681)*q+(10496/9487)*r+(-1040416/996135)*s)^2 +
    (32387039861/93238236000)*(q+(-21295946448/161935199305)*r+(15339910560/32387039861)*s)^2 +
    (224625011028672671/547340973650900000)*(r+(1607549095228029460/2021625099258054039)*s)^2 +
    (3494863256475931999889491/12736238125325740445700000)*(s)^2 := by unfold four; ring
  apply sub_nonneg.mp
  rw [e]
  positivity

theorem four_lower (p q r s : ℝ) : (p^2+q^2+r^2+s^2)/32 ≤ four z p q r s := by
  have l := mul_nonneg (sub_nonneg.mpr zbox.1) (sub_nonneg.mpr (hi p q r s))
  have h := mul_nonneg (sub_nonneg.mpr zbox.2) (sub_nonneg.mpr (lo p q r s))
  unfold four at *
  linarith only [l,h]

def ninthCos (t : ℝ) := ((641/3380)+(739/1690)*t)
def ninthSin (t : ℝ) := ((641/3380)+(1517/1014)*t)

theorem ninth_cos_pos : 1/4 ≤ ninthCos z := by unfold ninthCos; linarith only [zbox.1,zbox.2]
theorem ninth_sin_pos : 1/4 ≤ ninthSin z := by unfold ninthSin; linarith only [zbox.1,zbox.2]

def modes : Finset ℕ := {3,5,7,9,11,13}

def mu (t : ℝ) (j : ℤ) : ℝ := match j.natAbs with
  | 0 => 1
  | 6 => t
  | 12 => 2*t^2-1
  | 18 => 4*t^3-3*t
  | 24 => 8*t^4-8*t^2+1
  | _ => 0

def gram (t : ℝ) (i j : ℕ) (a b c d : ℝ) : ℝ :=
  ((a*c+b*d)*(1+(i:ℝ)*j/169)*mu t ((i:ℤ)-j)+(a*c-b*d)*(1-(i:ℝ)*j/169)*mu t ((i:ℤ)+j))/2

set_option maxHeartbeats 2000000 in
theorem difference (a b : ℕ → ℝ) (hb : b 3=0) :
    (∑ i ∈ modes, ∑ j ∈ modes, gram z i j (a i) (b i) (a j) (b j)) -
      lam*(∑ j ∈ modes, weight j*(a j^2+b j^2)) =
    four z (a 5) (a 7) (a 11) (a 13) + four z (b 5) (-(b 7)) (b 11) (-(b 13)) +
      ninthCos z*(a 9-ratio*a 3)^2+ninthSin z*(b 9)^2 := by
  have h3 : z^3=(29/120)*z := by rw [pow_succ,zsq]
  have h4 : z^4=(29/120)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,zsq]
  have h5 : z^5=(29/120)^2*z := by rw [pow_succ,h4]
  norm_num [modes,gram,mu,weight,four,ninthCos,ninthSin,lam,ratio,hb,Finset.sum_insert]
  ring_nf
  simp only [zsq,h3,h4,h5]
  ring

end
end MO136061.DegreeFourteenForms

end

section

/-! Unconditional reflection symmetry in the original problem through cutoff fourteen. -/

open Finset MO136061.Geometry MO136061.Normalized MO136061.FourierBall
open MO136061.Quadrature MO136061.ThirdNinth MO136061.DegreeFourteenForms
open MO136061.SmallDegrees OMA.S_mo_136061 MeasureTheory

namespace MO136061.DegreeFourteen
noncomputable section

private def angle := Real.arccos z/6

private theorem sample {j : ℤ} (lo : -26≤j) (hi : j≤26) : moment angle j=mu z j := by
  have six : Real.cos (6*angle)=z := by
    rw [show (6:ℝ)*angle=Real.arccos z by unfold angle; ring]
    exact Real.cos_arccos (by linarith [zbox.1]) (by linarith [zbox.2])
  have twelve : Real.cos (12*angle)=2*z^2-1 := by
    rw [show (12:ℝ)*angle=2*(6*angle) by ring,Real.cos_two_mul,six]
  have eighteen : Real.cos (18*angle)=4*z^3-3*z := by
    rw [show (18:ℝ)*angle=3*(6*angle) by ring,Real.cos_three_mul,six]
  have twentyfour : Real.cos (24*angle)=8*z^4-8*z^2+1 := by
    rw [show (24:ℝ)*angle=2*(12*angle) by ring,Real.cos_two_mul,twelve]; ring
  interval_cases j <;> norm_num [moment,mu,neg_mul,six,twelve,eighteen,twentyfour]

private theorem sparse {M : Type*} [AddCommMonoid M] {a b : ℕ → ℝ} (h : Centered 13 a b)
    (F : ℕ → ℝ → ℝ → M) (zero : ∀ j, F j 0 0=0) :
    (∑ j ∈ range (13+1), F j (a j) (b j)) = ∑ j ∈ modes, F j (a j) (b j) := by
  symm
  apply Finset.sum_subset (show modes⊆range (13+1) by decide)
  intro j hj hj'
  have le : j≤13 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases j0 : j=0
  · subst j; rw [h.1,h.2.1,zero]
  by_cases j1 : j=1
  · subst j; rw [h.2.2.1,h.2.2.2.1,zero]
  have he : Even j := by
    interval_cases j <;> first | decide | contradiction | (exfalso; apply hj'; decide)
  obtain ⟨ha,hb⟩ := h.2.2.2.2 j le (Nat.pos_of_ne_zero j0) he
  rw [ha,hb,zero]

private theorem analytic {a b : ℕ → ℝ} (h : Ball 13 a b) (b3 : b 3=0)
    (optimal : 1≤lam*score 13 a b) : ∀ j≤13, b j=0 := by
  have repr : wave 13 a b=∑ i ∈ modes, SampleGram.harmonic i (a i) (b i) := by
    funext t
    simp only [Finset.sum_apply,SampleGram.harmonic,cs,sn,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Int.cast_natCast,wave]
    exact sparse h.1 (fun j a b => a*Real.cos (j*t)+b*Real.sin (j*t)) (fun _ => by simp)
  have vel : Geometry.slope 13 a b=∑ i ∈ modes, SampleGram.velocity i (a i) (b i) := by
    funext t
    simp only [Finset.sum_apply,SampleGram.velocity,SampleGram.harmonic,cs,sn,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_natCast,Geometry.slope,wave]
    exact sparse h.1 (fun j a b => (j:ℝ)*b*Real.cos (j*t)+(-(j:ℝ))*a*Real.sin (j*t)) (fun _ => by simp)
  have maj := SampleGram.majorant angle (by decide : 0<13) a b modes repr vel h.2
  have eq : (∑ i ∈ modes, ∑ j ∈ modes, SampleGram.entry angle 13 i j (a i) (b i) (a j) (b j))
      = ∑ i ∈ modes, ∑ j ∈ modes, gram z i j (a i) (b i) (a j) (b j) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have bound (k : ℕ) (hk : k∈modes) : k≤13 := by simp [modes] at hk; omega
    have := bound i hi
    have := bound j hj
    simp only [SampleGram.entry,gram,Nat.cast_ofNat,show (13:ℝ)^2=169 by norm_num,
      sample (j:=(i:ℤ)-j) (by omega) (by omega),sample (j:=(i:ℤ)+j) (by omega) (by omega)]
  rw [eq] at maj
  have energy : score 13 a b=∑ j ∈ modes, weight j*(a j^2+b j^2) :=
    sparse h.1 (fun j a b => weight j*(a^2+b^2)) (fun _ => by simp)
  rw [energy] at optimal
  have total := difference a b b3
  have c := four_lower (a 5) (a 7) (a 11) (a 13)
  have s := four_lower (b 5) (-(b 7)) (b 11) (-(b 13))
  have cn := mul_nonneg (show 0≤ninthCos z by linarith only [ninth_cos_pos]) (sq_nonneg (a 9-ratio*a 3))
  have sn := mul_le_mul_of_nonneg_right ninth_sin_pos (sq_nonneg (b 9))
  have zeros : (b 5)^2+(b 7)^2+(b 9)^2+(b 11)^2+(b 13)^2 ≤ 0 := by
    linarith only [maj,optimal,total,c,s,cn,sn,sq_nonneg (a 5),sq_nonneg (a 7),sq_nonneg (a 11),
      sq_nonneg (a 13),sq_nonneg (b 9)]
  have bz : b 5=0 ∧ b 7=0 ∧ b 9=0 ∧ b 11=0 ∧ b 13=0 := by
    have h5 := sq_nonneg (b 5)
    have h7 := sq_nonneg (b 7)
    have h9 := sq_nonneg (b 9)
    have h11 := sq_nonneg (b 11)
    have h13 := sq_nonneg (b 13)
    repeat' apply And.intro
    all_goals apply sq_eq_zero_iff.mp; linarith only [zeros,h5,h7,h9,h11,h13]
  obtain ⟨b5,b7,b9,b11,b13⟩ := bz
  intro j hj
  by_cases j0 : j=0
  · subst j; exact h.1.2.1
  by_cases even : Even j
  · exact (h.1.2.2.2.2 j hj (Nat.pos_of_ne_zero j0) even).2
  have b1 := h.1.2.2.2.1
  interval_cases j <;> first | assumption | (exfalso; apply even; decide)

theorem phase {n : ℕ} (low : 9≤n) (high : n≤14) {a b : ℕ → ℝ}
    (h : Ball n a b) (max : Maximal n a b) : Phased n a b := by
  obtain ⟨φ,_,zero⟩ := orient a b
  let A := pad n (cosine φ a b)
  let B := pad n (sine φ a b)
  have full : Ball 14 A B := padded_ball high (rotated_ball h φ)
  obtain ⟨a14,b14⟩ := full.1.2.2.2.2 14 le_rfl (by decide) (by decide)
  have same (t : ℝ) : wave 14 A B t=wave 13 A B t := by
    change (∑ j ∈ range (14+1), _) = ∑ j ∈ range 14, _
    rw [Finset.sum_range_succ]; simp [a14,b14]
  have smaller : Ball 13 A B := ⟨⟨full.1.1,full.1.2.1,full.1.2.2.1,full.1.2.2.2.1,
    fun j hj => full.1.2.2.2.2 j (by omega)⟩,fun t => same t ▸ full.2 t⟩
  have ene : score 14 A B=score 13 A B := by
    change (∑ j ∈ range (14+1), _) = ∑ j ∈ range 14, _
    rw [Finset.sum_range_succ]; simp [a14,b14]
  have eq : score 14 A B=score n a b := (padded_score high _ _).trans (rotate_score ..)
  have opt := lower_bound low max
  rw [←eq,ene] at opt
  have b3 : B 3=0 := by simp only [B,pad,if_pos (by omega : 3≤n),zero]
  have bz := analytic smaller b3 opt
  refine ⟨φ,fun j hj => ?_⟩
  have le : j≤n := by simpa using hj
  have van : B j=0 := by
    by_cases small : j≤13
    · exact bz j small
    · have e : j=14 := by omega
      simpa [e] using b14
  simpa only [B,pad,if_pos le,sine,sub_eq_zero] using van

/-- At every cutoff through 14, each minimum-area constant-width body has
a cosine-only support function after translation and rotation. -/
theorem symmetry_through_fourteen {w : ℝ} {n : ℕ} (cut : n≤14) {K : Set (ℝ × ℝ)}
    (hw : 0<w) (hK : Admissible w n K) (min : ∀ L, Admissible w n L → volume K≤volume L) :
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ t, supportAt K o (φ+t)=
      ∑ j ∈ range (n+1), c j*Real.cos (j*t) := by
  apply symmetry_from_normalized _ hw hK min
  intro hn a b hf hm
  by_cases low : n≤8
  · exact small_phase (by omega) low hf hm
  · exact phase (by omega) cut hf hm

end
end MO136061.DegreeFourteen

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

/-! The quintic contact candidate for all cutoffs from 15 through 20. -/

open Set Finset MO136061.Geometry MO136061.Normalized MO136061.IntervalForms
open MO136061.IntervalForms.Expr

namespace MO136061.QuinticContact
noncomputable section

def X := Expr.var 0
def C := 1+2*X
def D := C^2
def G := 2*X*(X+1)^2
def K := G*X^2
def A := (2*X+X^2)*G-X^2*D
def B := G-C*D+(2*X+X^2)*C
def U := 16*A+12*B+10*C
def V := 4*B+5*C
def W := C
def Q := 16*K
def E := 40*X*(1-X^2)
def H := 10*U-V
def J := E*U-X*H
def eqn := 5*W-140*U-(140*U-14*V)*(1-4*X^2)

def enclosure : Box := ⟨70267793285/100000000000,70267793286/100000000000⟩

private theorem root_exists : ∃ x : ℝ, enclosure.Holds x ∧ Expr.value (fun _ => x) eqn=0 := by
  let f := fun x : ℝ => Expr.value (fun _ => x) eqn
  have cf : Continuous f := by simp [f,eqn,W,U,V,A,B,C,D,G,X]; fun_prop
  apply intermediate_value_Icc (f:=f) (by norm_num [enclosure] : (enclosure.lo:ℝ)≤enclosure.hi) cf.continuousOn
  constructor <;> norm_num [f,eqn,W,U,V,A,B,C,D,G,X,enclosure]

def node := Classical.choose root_exists
theorem node_box : enclosure.Holds node := (Classical.choose_spec root_exists).1
abbrev ev := Expr.value (fun _ => node)
theorem node_eq : ev eqn=0 := (Classical.choose_spec root_exists).2

theorem numeric (e : Expr) (l u : ℚ)
    (lo : l≤(Expr.bound (fun _ => enclosure) e).lo)
    (hi : (Expr.bound (fun _ => enclosure) e).hi≤u) : (l:ℝ)≤ev e ∧ ev e≤(u:ℝ) :=
  Box.inside (Expr.sound (fun _ => node_box) e) lo hi

theorem signs : 0<ev U ∧ 0<ev Q ∧ 0<ev E ∧ 0<ev H ∧ 0<ev J := by
  have a := (numeric U 38 39 (by decide +kernel) (by decide +kernel)).1
  have b := (numeric Q 32 33 (by decide +kernel) (by decide +kernel)).1
  have c := (numeric E 14 15 (by decide +kernel) (by decide +kernel)).1
  have d := (numeric H 397 398 (by decide +kernel) (by decide +kernel)).1
  have e := (numeric J 273 274 (by decide +kernel) (by decide +kernel)).1
  norm_num at a b c d e
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

def t3 (x : ℝ) := 4*x^3-3*x
def t5 (x : ℝ) := 16*x^5-20*x^3+5*x
def profile (x : ℝ) := ev U*x+ev V*t3 x+ev W*t5 x

theorem profile_monomial (x : ℝ) : profile x=16*x*(ev A+ev B*x^2+ev C*x^4) := by
  simp [profile,U,V,W,t3,t5]; ring

theorem remainder (x : ℝ) : ev Q-profile x=16*(1-x)*(x-node)^2*(ev C*x^2+ev D*x+ev G) := by
  rw [profile_monomial]; simp [Q,K,A,B,C,D,G,X]; ring

theorem values : profile node=ev Q ∧ profile 1=ev Q := by
  have r := remainder node
  have e := remainder 1
  simp only [sub_self,zero_pow (by decide : 2≠0),mul_zero,zero_mul] at r e
  exact ⟨by linarith only [r],by linarith only [e]⟩

theorem stationary : ev E*ev U=ev H*node+ev J ∧
    ev E*ev V/10=ev H*t3 node+ev J ∧ ev E*ev W/28=ev H*t5 node+ev J := by
  constructor
  · simp [J,X]; ring
  constructor
  · simp [H,J,E,t3,X]; ring
  · have root := node_eq
    simp [eqn,X] at root
    simp [J,H,E,t5,X]
    linear_combination (40*node*(1-node^2)/140)*root

theorem energy_identity : ev E*(ev U^2+ev V^2/10+ev W^2/28)=(ev H+ev J)*ev Q := by
  obtain ⟨h₁,h₃,h₅⟩ := stationary
  obtain ⟨a,b⟩ := values
  norm_num [profile,t3,t5] at b
  unfold profile at a
  linear_combination ev U*h₁+ev V*h₃+ev W*h₅+ev H*a+ev J*b

theorem bounded (x : ℝ) (hx : |x|≤1) : |profile x|≤ev Q := by
  have cp : 0≤ev C := by simpa using (numeric C 0 3 (by decide +kernel) (by decide +kernel)).1
  have dp : 0≤ev D := by simpa using (numeric D 0 6 (by decide +kernel) (by decide +kernel)).1
  have gp : 0≤ev G := by simpa using (numeric G 0 5 (by decide +kernel) (by decide +kernel)).1
  have kp : 0≤ev K := by simpa using (numeric K 0 3 (by decide +kernel) (by decide +kernel)).1
  have neg : ev B+2*ev C≤0 := by
    have h := (numeric (B+2*C) (-1) 0 (by decide +kernel) (by decide +kernel)).2
    simpa using h
  have abc : ev A+ev B+ev C=ev K := by simp [A,B,C,D,G,K,X]; ring
  have nonnegative (y : ℝ) (yp : 0≤y) (yl : y≤1) : 0≤profile y ∧ profile y≤ev Q := by
    have y2 : y^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr yl) (by linarith : 0≤1+y)]
    have fac : 0≤ -ev B-ev C*(1+y^2) := by nlinarith only [neg,mul_nonneg cp (sub_nonneg.mpr y2)]
    have id : ev A+ev B*y^2+ev C*y^4=ev K+(1-y^2)*(-ev B-ev C*(1+y^2)) := by rw [←abc]; ring
    constructor
    · rw [profile_monomial,id]; positivity
    · apply sub_nonneg.mp; rw [remainder]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr yl)) (sq_nonneg _))
        (add_nonneg (add_nonneg (mul_nonneg cp (sq_nonneg _)) (mul_nonneg dp yp)) gp)
  have odd : profile (-x)= -profile x := by simp [profile,t3,t5]; ring
  rcases le_total 0 x with pos|neg'
  · obtain ⟨p,l⟩ := nonnegative x pos (le_trans (le_abs_self _) hx)
    simpa [abs_of_nonneg p] using l
  · obtain ⟨p,l⟩ := nonnegative (-x) (neg_nonneg.mpr neg') (le_trans (neg_le_abs _) hx)
    rw [odd] at p l
    rwa [abs_of_nonpos (by linarith only [p] : profile x≤0)]

theorem cos_five (t : ℝ) : Real.cos (5*t)=t5 (Real.cos t) := by
  have id : Real.cos (5*t)+Real.cos t=2*Real.cos (3*t)*Real.cos (2*t) := by
    rw [show 5*t=3*t+2*t by ring,show Real.cos t=Real.cos (3*t-2*t) by ring_nf]
    rw [Real.cos_add,Real.cos_sub]; ring
  rw [Real.cos_three_mul,Real.cos_two_mul] at id
  unfold t5; linarith only [id]

def numer (j : ℕ) := if j=3 then ev U else if j=9 then ev V else if j=15 then ev W else 0
def coeffs (j : ℕ) := numer j/ev Q

theorem three {n : ℕ} (hn : 15≤n) (f : ℕ → ℝ) (h : ∀ j, j≠3 → j≠9 → j≠15 → f j=0) :
    ∑ j ∈ range (n+1), f j = f 3+f 9+f 15 := by
  let s : Finset ℕ := {3,9,15}
  have sub : s⊆range (n+1) := by intro j hj; simp [s] at hj; rcases hj with rfl|rfl|rfl <;> simp <;> omega
  rw [←Finset.sum_subset sub (f:=f) (fun j _ hj => h j
    (by rintro rfl; simp [s] at hj) (by rintro rfl; simp [s] at hj) (by rintro rfl; simp [s] at hj))]
  simp [s]; ring

theorem feasible {n : ℕ} (hn : 15≤n) : Ball n coeffs 0 := by
  refine ⟨⟨by norm_num [coeffs,numer],rfl,by norm_num [coeffs,numer],rfl,?_⟩,?_⟩
  · intro j _ _ he
    have h₃ : j≠3 := by rintro rfl; exact (by decide : ¬Even (3:ℕ)) he
    have h₉ : j≠9 := by rintro rfl; exact (by decide : ¬Even (9:ℕ)) he
    have h₁₅ : j≠15 := by rintro rfl; exact (by decide : ¬Even (15:ℕ)) he
    simp [coeffs,numer,h₃,h₉,h₁₅]
  · intro t
    have id : wave n coeffs 0 t=profile (Real.cos (3*t))/ev Q := by
      unfold wave
      rw [three hn _ (fun j h₃ h₉ h₁₅ => by simp [coeffs,numer,h₃,h₉,h₁₅])]
      norm_num [coeffs,numer,profile,t3]
      rw [show (9:ℝ)*t=3*(3*t) by ring,show (15:ℝ)*t=5*(3*t) by ring,Real.cos_three_mul (3*t),cos_five (3*t)]
      ring
    rw [id,abs_div,abs_of_pos signs.2.1,div_le_one₀ signs.2.1]
    exact bounded _ (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)

theorem lower_bound {n : ℕ} (hn : 15≤n) {a b : ℕ → ℝ} (h : Maximal n a b) :
    ev H+ev J ≤ ev Q*ev E*score n a b := by
  have best := h _ _ (feasible hn)
  have id : ev Q*ev E*score n coeffs 0=ev H+ev J := by
    unfold score
    rw [three hn _ (fun j h₃ h₉ h₁₅ => by simp [coeffs,numer,h₃,h₉,h₁₅])]
    norm_num [coeffs,numer,weight]
    field_simp [signs.2.1.ne']
    nlinarith only [energy_identity]
  exact id ▸ mul_le_mul_of_nonneg_left best (mul_nonneg signs.2.1.le signs.2.2.1.le)

end
end MO136061.QuinticContact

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

/-! Two positive contact orbits give a strict full-space certificate at degree 19. -/

open Finset MO136061.QuinticContact MO136061.IntervalForms MO136061.IntervalForms.Expr
open MO136061.Quadrature MO136061.CertifiedGram MO136061.FiniteContact MO136061.Normalized
namespace MO136061.QuinticGram
noncomputable section

def angle := Real.arccos node/3
def Z := 2*X^2-1

def cheb (x : Expr) : ℕ → Expr
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*cheb x (n+1)-cheb x n

theorem cheb_cos (x : Expr) (t : ℝ) (h : ev x=Real.cos t) (k : ℕ) :
    ev (cheb x k)=Real.cos ((k:ℝ)*t) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simpa [cheb] using h
  | more k a b =>
    have recurrence : Real.cos (((k:ℝ)+2)*t)+Real.cos ((k:ℝ)*t)=2*Real.cos t*Real.cos (((k:ℝ)+1)*t) := by
      rw [show ((k:ℝ)+2)*t=(((k:ℝ)+1)*t)+t by ring,
        show (k:ℝ)*t=(((k:ℝ)+1)*t)-t by ring,Real.cos_add,Real.cos_sub]; ring
    simp only [cheb,value_sub,value_mul,value_2,a,b,h,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    push_cast at b; linarith only [recurrence,b]

theorem angle_cos : ev Z=Real.cos (6*angle) := by
  have rx : Real.cos (Real.arccos node)=node := Real.cos_arccos
    (by have p := node_box.1; norm_num [enclosure] at p; linarith)
    (by have p := node_box.2; norm_num [enclosure] at p; linarith)
  rw [show 6*angle=2*Real.arccos node by unfold angle; ring,Real.cos_two_mul,rx]
  simp [Z,X]

def massExpr (k : ℕ) := H*cheb Z k+J
def dataExpr (k : ℕ) := if k<7 then massExpr k else Q*E
def ρ (k : ℕ) := ev (dataExpr k)
def box : ℕ → Box
  | 0 => ⟨671053/1000,671056/1000⟩
  | 1 => ⟨268488/1000,268491/1000⟩
  | 2 => ⟨-124022/1000,-124019/1000⟩
  | 3 => ⟨288345/1000,288348/1000⟩
  | 4 => ⟨670557/1000,670560/1000⟩
  | 5 => ⟨248644/1000,248647/1000⟩
  | 6 => ⟨-123031/1000,-123028/1000⟩
  | _ => ⟨457993/1000,457996/1000⟩

theorem data_holds (k : ℕ) : (box k).Holds (ρ k) := by
  by_cases le : k<7
  · change ((box k).lo:ℝ)≤ev (dataExpr k) ∧ ev (dataExpr k)≤((box k).hi:ℝ)
    interval_cases k <;> exact numeric _ _ _ (by decide +kernel) (by decide +kernel)
  · have b : box k=box 7 := by match k with | 0|1|2|3|4|5|6 => omega | _+7 => rfl
    rw [b]
    change ((box 7).lo:ℝ)≤ev (dataExpr k) ∧ ev (dataExpr k)≤((box 7).hi:ℝ)
    rw [dataExpr,if_neg le]
    exact numeric _ _ _ (by decide +kernel) (by decide +kernel)

def mom (j : ℤ) : Expr := if (6:ℤ)∣j then var (j.natAbs/6) else 0

theorem sample {j : ℤ} (lo : -38≤j) (hi : j≤38) :
    value ρ (mom j)=ev H*moment angle j+ev J*moment 0 j := by
  by_cases h : (6:ℤ)∣j
  · obtain ⟨d,rfl⟩ := h
    have hw : (6*d).natAbs/6=d.natAbs := by rw [Int.natAbs_mul]; simp
    have lim : d.natAbs<7 := by omega
    simp only [mom,dvd_mul_right,if_true,value_var,hw,ρ,dataExpr,if_pos lim,massExpr,value_add,value_mul,
      cheb_cos Z _ angle_cos,Quadrature.moment,mul_zero,Real.cos_zero,mul_one]
    have absval : ((d.natAbs:ℕ):ℝ)=|(d:ℝ)| := by
      cases d with
      | ofNat n => simp
      | negSucc n => simp; rw [abs_of_nonpos (by have p : 0≤(n:ℝ) := Nat.cast_nonneg _; linarith)]; ring
    rw [absval]
    have times : (d:ℝ)*(6*angle)=((6*d:ℤ):ℝ)*angle := by push_cast; ring
    rcases le_total 0 (d:ℝ) with p|p
    · rw [abs_of_nonneg p,times]
    · rw [abs_of_nonpos p,neg_mul,Real.cos_neg,times]
  · simp [mom,h,moment]

def matrixExpr (s : Bool) (i j : ℕ) : Expr :=
  let a := freq i
  let b := freq j
  let p : ℚ := (a:ℚ)*b/361
  num ((1+p)/2)*mom ((a:ℤ)-b) +
    num ((if s then 1 else -1)*((1-p)/2))*mom ((a:ℤ)+b) -
    (if i=j then num (8/((a:ℚ)^2-1))*var 7 else 0)

def gram (s : Bool) (i j : ℕ) := value ρ (matrixExpr s i j)
def table (s : Bool) (i j : ℕ) := bound box (matrixExpr s (i+1) (j+1))

theorem describes (s : Bool) {i j : ℕ} (hi : i<9) (hj : j<9) :
    gram s i j=ev H*block angle 19 (if s then 1 else -1) (freq i) (freq j)+
    ev J*block 0 19 (if s then 1 else -1) (freq i) (freq j)-
      (if i=j then ev Q*ev E*weight (freq i) else 0) := by
  have i' : freq i≤19 := by unfold freq; omega
  have j' : freq j≤19 := by unfold freq; omega
  simp only [gram,matrixExpr,value_sub,value_add,value_mul,value_num,
    sample (j:=(freq i:ℤ)-freq j) (by omega) (by omega),
    sample (j:=(freq i:ℤ)+freq j) (by omega) (by omega),block,weight]
  by_cases eq : i=j <;> cases s <;> simp [eq,ρ,dataExpr] <;> ring

theorem symmetric (s : Bool) {i j : ℕ} (hi : i<9) (hj : j<9) : gram s i j=gram s j i := by
  have even (x : ℝ) (u v : ℤ) : moment x (u-v)=moment x (v-u) := by
    have rev (k : ℤ) : moment x (-k)=moment x k := by simp only [moment,dvd_neg,Int.cast_neg,neg_mul,Real.cos_neg]
    rw [show v-u= -(u-v) by ring,rev]
  rw [describes s hi hj,describes s hj hi]
  unfold block
  rw [even angle (freq i) (freq j),even 0 (freq i) (freq j),add_comm (freq i:ℤ) (freq j),
    mul_comm (freq i:ℝ) (freq j)]
  by_cases h : i=j
  · subst j; rfl
  · rw [if_neg h,if_neg (Ne.symm h)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem accepted (s : Bool) : check 8 (table s)=true := by
  cases s <;> decide +kernel

theorem positive (s : Bool) (x : ℕ → ℝ) :
    0≤form 8 (fun i j => gram s (i+1) (j+1)) x ∧
    (form 8 (fun i j => gram s (i+1) (j+1)) x=0 → ∀ i<8,x i=0) := by
  apply CertifiedGram.sound (b:=table s)
  · intro i hi j hj; exact Expr.sound data_holds _
  · intro i hi j hj; exact symmetric s (by omega) (by omega)
  · exact accepted s

def kernel (i : ℕ) : ℝ := if i=0 then ev U else if i=3 then ev V else if i=6 then ev W else 0

theorem annihilates {i : ℕ} (hi : i<9) : ∑ j ∈ range 9,gram true i j*kernel j=0 := by
  have sparse : (∑ j ∈ range 9,gram true i j*kernel j)=gram true i 0*ev U+gram true i 3*ev V+gram true i 6*ev W := by
    rw [show (9:ℕ)=8+1 by decide]
    simp [Finset.sum_range_succ,kernel]
  rw [sparse]
  have root := node_eq
  simp [eqn,U,V,W,A,B,C,D,G,X] at root
  interval_cases i <;> norm_num [gram,matrixExpr,freq,mom,ρ,dataExpr,massExpr,cheb,Z,Q,E,H,J,K,U,V,W,A,B,C,D,G,X]
  all_goals ring_nf
  all_goals linear_combination ((-64/7:ℝ)*node^4*(1+node)^2*(1-node^2))*root

end
end MO136061.QuinticGram

end

section

/-! Reflection symmetry in the original geometric problem through cutoff twenty. -/

open Finset MO136061.Geometry MO136061.Normalized MO136061.FourierBall MO136061.SmallDegrees
open MO136061.QuinticContact MO136061.QuinticGram MO136061.FiniteContact MO136061.CertifiedGram
open OMA.S_mo_136061 MeasureTheory

namespace MO136061.DegreeTwenty
noncomputable section

theorem analytic {a b : ℕ → ℝ} (ball : Ball 19 a b) (orient : b 3=0)
    (best : ev H+ev J≤ev Q*ev E*score 19 a b) : ∀ j≤19,b j=0 := by
  let x := a ∘ freq
  let y := b ∘ freq
  let D := ev Q*ev E
  let g := fun s t i j => block t 19 (if s=true then 1 else -1) (freq i) (freq j)
  have left := sampled (k:=9) ball angle
  have right := sampled (k:=9) ball 0
  change form 9 (g true angle) x+form 9 (g false angle) y≤1 at left
  change form 9 (g true 0) x+form 9 (g false 0) y≤1 at right
  have mix (s : Bool) (z : ℕ → ℝ) : form 9 (gram s) z=
      ev H*form 9 (g s angle) z+ev J*form 9 (g s 0) z-D*(∑ i ∈ range 9,weight (freq i)*z i^2) := by
    apply mixed; intro i hi j hj; exact describes s hi hj
  have en := energy (k:=9) ball.1
  change score 19 a b=_ at en
  simp_rw [mul_add] at en
  rw [Finset.sum_add_distrib] at en
  change score 19 a b=(∑ i ∈ range 9,weight (freq i)*x i^2)+(∑ i ∈ range 9,weight (freq i)*y i^2) at en
  change ev H+ev J≤D*score 19 a b at best
  rw [en] at best
  have upper : form 9 (gram true) x+form 9 (gram false) y≤0 := by
    rw [mix,mix]
    linarith only [mul_le_mul_of_nonneg_left left signs.2.2.2.1.le,
      mul_le_mul_of_nonneg_left right signs.2.2.2.2.le,best]
  have coords := from_restricted (n:=8) (gram true) (gram false) kernel x y (by simpa [kernel] using signs.1.ne')
    (by simpa [y,freq] using orient) (fun _ hi _ hj => symmetric true hi hj) (fun _ hi => annihilates hi)
    (fun z => (positive true z).1) (positive false (fun i => y (i+1))).1 (positive false (fun i => y (i+1))).2 upper
  intro j hj
  by_cases zero : j=0
  · simpa [zero] using ball.1.2.1
  by_cases one : j=1
  · simpa [one] using ball.1.2.2.2.1
  by_cases even : Even j
  · exact (ball.1.2.2.2.2 j hj (by omega) even).2
  rw [Nat.even_iff] at even
  have rep : freq ((j-3)/2)=j := by unfold freq; omega
  have value := coords ((j-3)/2) (by omega)
  simpa only [y,Function.comp_apply,rep] using value

theorem phase {n : ℕ} (low : 15≤n) (high : n≤20) {a b : ℕ → ℝ}
    (h : Ball n a b) (max : Maximal n a b) : Phased n a b := by
  obtain ⟨φ,_,zero⟩ := orient a b
  let A := pad n (cosine φ a b)
  let B := pad n (sine φ a b)
  have full : Ball 20 A B := padded_ball high (rotated_ball h φ)
  obtain ⟨a20,b20⟩ := full.1.2.2.2.2 20 le_rfl (by decide) (by decide)
  have same (t : ℝ) : wave 20 A B t=wave 19 A B t := by
    change (∑ j ∈ range (20+1), _) = ∑ j ∈ range 20, _
    rw [Finset.sum_range_succ]; simp [a20,b20]
  have smaller : Ball 19 A B := ⟨⟨full.1.1,full.1.2.1,full.1.2.2.1,full.1.2.2.2.1,
    fun j hj => full.1.2.2.2.2 j (by omega)⟩,fun t => same t ▸ full.2 t⟩
  have ene : score 20 A B=score 19 A B := by
    change (∑ j ∈ range (20+1), _) = ∑ j ∈ range 20, _
    rw [Finset.sum_range_succ]; simp [a20,b20]
  have eq : score 20 A B=score n a b := (padded_score high _ _).trans (rotate_score ..)
  have opt := QuinticContact.lower_bound low max
  rw [←eq,ene] at opt
  have b3 : B 3=0 := by simp only [B,pad,if_pos (by omega : 3≤n),zero]
  have bz := analytic smaller b3 opt
  refine ⟨φ,fun j hj => ?_⟩
  have le : j≤n := by simpa using hj
  have van : B j=0 := by
    by_cases small : j≤19
    · exact bz j small
    · have e : j=20 := by omega
      simpa [e] using b20
  simpa only [B,pad,if_pos le,sine,sub_eq_zero] using van

/-- Every minimum-area body with any Fourier cutoff from zero through twenty
has a cosine-only support function in a translated and rotated frame. -/
theorem symmetry_through_twenty {w : ℝ} {n : ℕ} (cut : n≤20) {K : Set (ℝ × ℝ)}
    (hw : 0<w) (hK : Admissible w n K) (min : ∀ L, Admissible w n L → volume K≤volume L) :
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ t, supportAt K o (φ+t)=
      ∑ j ∈ range (n+1), c j*Real.cos (j*t) := by
  by_cases low : n≤14
  · exact DegreeFourteen.symmetry_through_fourteen low hw hK min
  apply symmetry_from_normalized _ hw hK min
  exact fun _ _ _ hf hm => phase (by omega) cut hf hm

end
end MO136061.DegreeTwenty

end

theorem OMA.solution : OMA.R_mo_136061_R1_H2_R1_H2_R1.H1 := by
  intro N lo hi
  dsimp only
  intro a b ball best
  by_cases x : N≤8
  · exact MO136061.SmallDegrees.small_phase (by omega) x ball best
  by_cases y : N≤14
  · exact MO136061.DegreeFourteen.phase (by omega) y ball best
  exact MO136061.DegreeTwenty.phase (by omega) hi ball best

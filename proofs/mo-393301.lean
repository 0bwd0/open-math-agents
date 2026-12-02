import OMAStatements.S_mo_393301
import Mathlib

-- Problem: Unique continuation in a disk
-- Upstream: formal-conjectures statements/mo-393301.lean:0 (declaration OMA.S_mo_393301.main)
-- Credit: @arod19
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Arod19Aux_mo_393301

open OMA.S_mo_393301
open scoped ContDiff Topology Classical
open MeasureTheory

lemma isOpen_unitDisc : IsOpen unitDisc := by
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  exact isOpen_lt hcont continuous_const

lemma partialX_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    partialX f p = fderiv ℝ f p (1, 0) := by
  have hfd : HasFDerivAt f (fderiv ℝ f p) p :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hfd.comp_hasDerivAt p.1 h1).deriv

lemma partialY_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    partialY f p = fderiv ℝ f p (0, 1) := by
  have hfd : HasFDerivAt f (fderiv ℝ f p) p :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hfd.comp_hasDerivAt p.2 h1).deriv

lemma contDiff_partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialX f) := by
  have heq : partialX f = fun p => fderiv ℝ f p (1, 0) := funext (partialX_eq_fderiv hf)
  rw [heq]
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd

lemma contDiff_partialY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialY f) := by
  have heq : partialY f = fun p => fderiv ℝ f p (0, 1) := funext (partialY_eq_fderiv hf)
  rw [heq]
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd

lemma hasDerivAt_partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => f (t, y)) (partialX f (x, y)) x := by
  have hfd : HasFDerivAt f (fderiv ℝ f (x, y)) (x, y) :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hd := hfd.comp_hasDerivAt x h1
  rwa [← partialX_eq_fderiv hf (x, y)] at hd

lemma hasDerivAt_partialY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => f (x, t)) (partialY f (x, y)) y := by
  have hfd : HasFDerivAt f (fderiv ℝ f (x, y)) (x, y) :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hd := hfd.comp_hasDerivAt y h1
  rwa [← partialY_eq_fderiv hf (x, y)] at hd

lemma tsupport_partialX_subset (f : ℝ × ℝ → ℝ) :
    tsupport (partialX f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro p hp
  by_contra hnot
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have hmem : (tsupport f)ᶜ ∈ 𝓝 p := hopen.mem_nhds hnot
  have hslice : (fun t : ℝ => (t, p.2)) ⁻¹' (tsupport f)ᶜ ∈ 𝓝 p.1 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hmem
  have heq : (fun t : ℝ => f (t, p.2)) =ᶠ[𝓝 p.1] 0 := by
    filter_upwards [hslice] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  have h0 : partialX f p = 0 := by
    rw [partialX, heq.deriv_eq]
    simp
  exact hp h0

lemma tsupport_partialY_subset (f : ℝ × ℝ → ℝ) :
    tsupport (partialY f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro p hp
  by_contra hnot
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have hmem : (tsupport f)ᶜ ∈ 𝓝 p := hopen.mem_nhds hnot
  have hslice : (fun t : ℝ => (p.1, t)) ⁻¹' (tsupport f)ᶜ ∈ 𝓝 p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hmem
  have heq : (fun t : ℝ => f (p.1, t)) =ᶠ[𝓝 p.2] 0 := by
    filter_upwards [hslice] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  have h0 : partialY f p = 0 := by
    rw [partialY, heq.deriv_eq]
    simp
  exact hp h0

noncomputable def P (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p ∈ unitDisc then
    w p * partialX w p + p.1 * (w p) ^ 2 / (1 - (p.1 ^ 2 + p.2 ^ 2))
  else 0

noncomputable def Q (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p ∈ unitDisc then
    w p * partialY w p + p.2 * (w p) ^ 2 / (1 - (p.1 ^ 2 + p.2 ^ 2))
  else 0

noncomputable def dP (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p ∈ unitDisc then
    let D := 1 - (p.1 ^ 2 + p.2 ^ 2)
    (partialX w p) ^ 2 + w p * partialX (partialX w) p +
      (w p) ^ 2 / D + 2 * p.1 * w p * partialX w p / D +
      2 * p.1 ^ 2 * (w p) ^ 2 / D ^ 2
  else 0

noncomputable def dQ (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p ∈ unitDisc then
    let D := 1 - (p.1 ^ 2 + p.2 ^ 2)
    (partialY w p) ^ 2 + w p * partialY (partialY w) p +
      (w p) ^ 2 / D + 2 * p.2 * w p * partialY w p / D +
      2 * p.2 ^ 2 * (w p) ^ 2 / D ^ 2
  else 0

lemma P_eq_zero_of_notMem_tsupport {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∉ tsupport w) :
    P w p = 0 := by
  have hw0 : w p = 0 := image_eq_zero_of_notMem_tsupport hp
  have hwx0 : partialX w p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hp (tsupport_partialX_subset w h))
  unfold P
  split_ifs <;> simp [hw0, hwx0]

lemma Q_eq_zero_of_notMem_tsupport {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∉ tsupport w) :
    Q w p = 0 := by
  have hw0 : w p = 0 := image_eq_zero_of_notMem_tsupport hp
  have hwy0 : partialY w p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hp (tsupport_partialY_subset w h))
  unfold Q
  split_ifs <;> simp [hw0, hwy0]

lemma dP_eq_zero_of_notMem_tsupport {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∉ tsupport w) :
    dP w p = 0 := by
  have hw0 : w p = 0 := image_eq_zero_of_notMem_tsupport hp
  have hwx0 : partialX w p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hp (tsupport_partialX_subset w h))
  unfold dP
  split_ifs <;> simp [hw0, hwx0]

lemma dQ_eq_zero_of_notMem_tsupport {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∉ tsupport w) :
    dQ w p = 0 := by
  have hw0 : w p = 0 := image_eq_zero_of_notMem_tsupport hp
  have hwy0 : partialY w p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hp (tsupport_partialY_subset w h))
  unfold dQ
  split_ifs <;> simp [hw0, hwy0]

lemma continuous_dP {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (htsupp : tsupport w ⊆ unitDisc) :
    Continuous (dP w) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ unitDisc
  · have hmem : unitDisc ∈ 𝓝 p := isOpen_unitDisc.mem_nhds hp
    have heq : dP w =ᶠ[𝓝 p] fun q =>
        let D := 1 - (q.1 ^ 2 + q.2 ^ 2)
        (partialX w q) ^ 2 + w q * partialX (partialX w) q +
          (w q) ^ 2 / D + 2 * q.1 * w q * partialX w q / D +
          2 * q.1 ^ 2 * (w q) ^ 2 / D ^ 2 := by
      filter_upwards [hmem] with q hq
      simp [dP, hq]
    rw [continuousAt_congr heq]
    have hD_ne : 1 - (p.1 ^ 2 + p.2 ^ 2) ≠ 0 := by
      have : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
      linarith
    have hc_w : ContinuousAt w p := hw.continuous.continuousAt
    have hc_wx : ContinuousAt (partialX w) p := (contDiff_partialX hw).continuous.continuousAt
    have hc_wxx : ContinuousAt (partialX (partialX w)) p :=
      (contDiff_partialX (contDiff_partialX hw)).continuous.continuousAt
    have hc_D : ContinuousAt (fun q : ℝ × ℝ => 1 - (q.1 ^ 2 + q.2 ^ 2)) p :=
      (continuous_const.sub ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousAt
    fun_prop (disch := simp [hD_ne])
  · have hp_not : p ∉ tsupport w := fun h => hp (htsupp h)
    have hmem : (tsupport w)ᶜ ∈ 𝓝 p := (isClosed_tsupport w).isOpen_compl.mem_nhds hp_not
    have heq : dP w =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hmem] with q hq
      exact dP_eq_zero_of_notMem_tsupport hq
    rw [continuousAt_congr heq]
    exact continuousAt_const

lemma continuous_dQ {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (htsupp : tsupport w ⊆ unitDisc) :
    Continuous (dQ w) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ unitDisc
  · have hmem : unitDisc ∈ 𝓝 p := isOpen_unitDisc.mem_nhds hp
    have heq : dQ w =ᶠ[𝓝 p] fun q =>
        let D := 1 - (q.1 ^ 2 + q.2 ^ 2)
        (partialY w q) ^ 2 + w q * partialY (partialY w) q +
          (w q) ^ 2 / D + 2 * q.2 * w q * partialY w q / D +
          2 * q.2 ^ 2 * (w q) ^ 2 / D ^ 2 := by
      filter_upwards [hmem] with q hq
      simp [dQ, hq]
    rw [continuousAt_congr heq]
    have hD_ne : 1 - (p.1 ^ 2 + p.2 ^ 2) ≠ 0 := by
      have : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
      linarith
    have hc_w : ContinuousAt w p := hw.continuous.continuousAt
    have hc_wy : ContinuousAt (partialY w) p := (contDiff_partialY hw).continuous.continuousAt
    have hc_wyy : ContinuousAt (partialY (partialY w)) p :=
      (contDiff_partialY (contDiff_partialY hw)).continuous.continuousAt
    have hc_D : ContinuousAt (fun q : ℝ × ℝ => 1 - (q.1 ^ 2 + q.2 ^ 2)) p :=
      (continuous_const.sub ((continuous_fst.pow 2).add (continuous_snd.pow 2))).continuousAt
    fun_prop (disch := simp [hD_ne])
  · have hp_not : p ∉ tsupport w := fun h => hp (htsupp h)
    have hmem : (tsupport w)ᶜ ∈ 𝓝 p := (isClosed_tsupport w).isOpen_compl.mem_nhds hp_not
    have heq : dQ w =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hmem] with q hq
      exact dQ_eq_zero_of_notMem_tsupport hq
    rw [continuousAt_congr heq]
    exact continuousAt_const

lemma hasDerivAt_P {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (htsupp : tsupport w ⊆ unitDisc)
    (x y : ℝ) : HasDerivAt (fun t : ℝ => P w (t, y)) (dP w (x, y)) x := by
  by_cases hp : (x, y) ∈ unitDisc
  · have hmem : (fun t : ℝ => (t, y)) ⁻¹' unitDisc ∈ 𝓝 x :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (isOpen_unitDisc.mem_nhds hp)
    have heq : (fun t : ℝ => P w (t, y)) =ᶠ[𝓝 x]
        fun t : ℝ => w (t, y) * partialX w (t, y) +
          t * (w (t, y)) ^ 2 / (1 - (t ^ 2 + y ^ 2)) := by
      filter_upwards [hmem] with t ht
      have ht' : (t, y) ∈ unitDisc := ht
      simp [P, ht']
    have hDw : HasDerivAt (fun t => w (t, y)) (partialX w (x, y)) x := hasDerivAt_partialX hw x y
    have hDwx : HasDerivAt (fun t => partialX w (t, y)) (partialX (partialX w) (x, y)) x :=
      hasDerivAt_partialX (contDiff_partialX hw) x y
    have hD1 : HasDerivAt (fun t => w (t, y) * partialX w (t, y))
        (partialX w (x, y) * partialX w (x, y) + w (x, y) * partialX (partialX w) (x, y)) x :=
      hDw.mul hDwx
    have hDnum : HasDerivAt (fun t => t * (w (t, y)) ^ 2)
        (1 * (w (x, y)) ^ 2 + x * (2 * (w (x, y)) ^ (2 - 1) * partialX w (x, y))) x :=
      (hasDerivAt_id x).mul (hDw.pow 2)
    have hDden : HasDerivAt (fun t => 1 - (t ^ 2 + y ^ 2))
        (0 - (2 * x ^ (2 - 1) + 0)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_pow 2 x).add (hasDerivAt_const x (y ^ 2))))
    have hD_ne : 1 - (x ^ 2 + y ^ 2) ≠ 0 := by
      have : x ^ 2 + y ^ 2 < 1 := hp
      linarith
    have hD2 := hDnum.div hDden hD_ne
    have hDtot := hD1.add hD2
    have hval :
        partialX w (x, y) * partialX w (x, y) + w (x, y) * partialX (partialX w) (x, y) +
          ((1 * w (x, y) ^ 2 + x * (2 * w (x, y) ^ (2 - 1) * partialX w (x, y))) *
              (1 - (x ^ 2 + y ^ 2)) -
            x * w (x, y) ^ 2 * (0 - (2 * x ^ (2 - 1) + 0))) /
            (1 - (x ^ 2 + y ^ 2)) ^ 2 = dP w (x, y) := by
      simp only [dP, hp, ↓reduceIte]
      field_simp [hD_ne]
      ring
    rw [← hval]
    exact hDtot.congr_of_eventuallyEq heq
  · have hp_not : (x, y) ∉ tsupport w := fun h => hp (htsupp h)
    have hmem : (fun t : ℝ => (t, y)) ⁻¹' (tsupport w)ᶜ ∈ 𝓝 x :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        ((isClosed_tsupport w).isOpen_compl.mem_nhds hp_not)
    have heq : (fun t : ℝ => P w (t, y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hmem] with t ht
      exact P_eq_zero_of_notMem_tsupport ht
    rw [dP_eq_zero_of_notMem_tsupport hp_not]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq

lemma hasDerivAt_Q {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (htsupp : tsupport w ⊆ unitDisc)
    (x y : ℝ) : HasDerivAt (fun t : ℝ => Q w (x, t)) (dQ w (x, y)) y := by
  by_cases hp : (x, y) ∈ unitDisc
  · have hmem : (fun t : ℝ => (x, t)) ⁻¹' unitDisc ∈ 𝓝 y :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (isOpen_unitDisc.mem_nhds hp)
    have heq : (fun t : ℝ => Q w (x, t)) =ᶠ[𝓝 y]
        fun t : ℝ => w (x, t) * partialY w (x, t) +
          t * (w (x, t)) ^ 2 / (1 - (x ^ 2 + t ^ 2)) := by
      filter_upwards [hmem] with t ht
      have ht' : (x, t) ∈ unitDisc := ht
      simp [Q, ht']
    have hDw : HasDerivAt (fun t => w (x, t)) (partialY w (x, y)) y := hasDerivAt_partialY hw x y
    have hDwy : HasDerivAt (fun t => partialY w (x, t)) (partialY (partialY w) (x, y)) y :=
      hasDerivAt_partialY (contDiff_partialY hw) x y
    have hD1 : HasDerivAt (fun t => w (x, t) * partialY w (x, t))
        (partialY w (x, y) * partialY w (x, y) + w (x, y) * partialY (partialY w) (x, y)) y :=
      hDw.mul hDwy
    have hDnum : HasDerivAt (fun t => t * (w (x, t)) ^ 2)
        (1 * (w (x, y)) ^ 2 + y * (2 * (w (x, y)) ^ (2 - 1) * partialY w (x, y))) y :=
      (hasDerivAt_id y).mul (hDw.pow 2)
    have hDden : HasDerivAt (fun t => 1 - (x ^ 2 + t ^ 2))
        (0 - (0 + 2 * y ^ (2 - 1))) y :=
      (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_const y (x ^ 2)).add (hasDerivAt_pow 2 y))
    have hD_ne : 1 - (x ^ 2 + y ^ 2) ≠ 0 := by
      have : x ^ 2 + y ^ 2 < 1 := hp
      linarith
    have hD2 := hDnum.div hDden hD_ne
    have hDtot := hD1.add hD2
    have hval :
        partialY w (x, y) * partialY w (x, y) + w (x, y) * partialY (partialY w) (x, y) +
          ((1 * w (x, y) ^ 2 + y * (2 * w (x, y) ^ (2 - 1) * partialY w (x, y))) *
              (1 - (x ^ 2 + y ^ 2)) -
            y * w (x, y) ^ 2 * (0 - (0 + 2 * y ^ (2 - 1)))) /
            (1 - (x ^ 2 + y ^ 2)) ^ 2 = dQ w (x, y) := by
      simp only [dQ, hp, ↓reduceIte]
      field_simp [hD_ne]
      ring
    rw [← hval]
    exact hDtot.congr_of_eventuallyEq heq
  · have hp_not : (x, y) ∉ tsupport w := fun h => hp (htsupp h)
    have hmem : (fun t : ℝ => (x, t)) ⁻¹' (tsupport w)ᶜ ∈ 𝓝 y :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        ((isClosed_tsupport w).isOpen_compl.mem_nhds hp_not)
    have heq : (fun t : ℝ => Q w (x, t)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hmem] with t ht
      exact Q_eq_zero_of_notMem_tsupport ht
    rw [dQ_eq_zero_of_notMem_tsupport hp_not]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq heq

lemma sq_le_dP_add_dQ {w : ℝ × ℝ → ℝ} (htsupp : tsupport w ⊆ unitDisc)
    (hpde : ∀ p ∈ unitDisc, (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 * laplacian w p + w p = 0)
    (p : ℝ × ℝ) : (w p) ^ 2 ≤ dP w p + dQ w p := by
  by_cases hp : p ∈ unitDisc
  · set D : ℝ := 1 - (p.1 ^ 2 + p.2 ^ 2)
    have hD_pos : 0 < D := by
      have : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
      linarith
    have hD_le : D ≤ 1 := by
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hpde_p : D ^ 2 * (partialX (partialX w) p + partialY (partialY w) p) + w p = 0 :=
      hpde p hp
    have hlap : w p * (partialX (partialX w) p + partialY (partialY w) p) = -(w p) ^ 2 / D ^ 2 := by
      have h1 : D ^ 2 * (w p * (partialX (partialX w) p + partialY (partialY w) p)) = -(w p) ^ 2 := by
        linear_combination w p * hpde_p
      field_simp [hD_ne]
      linarith
    have hid : dP w p + dQ w p =
        (partialX w p + p.1 * w p / D) ^ 2 + (partialY w p + p.2 * w p / D) ^ 2 +
          (w p) ^ 2 / D := by
      simp only [dP, dQ, hp, ↓reduceIte]
      have hrearr :
          (partialX w p) ^ 2 + w p * partialX (partialX w) p + (w p) ^ 2 / D +
            2 * p.1 * w p * partialX w p / D + 2 * p.1 ^ 2 * (w p) ^ 2 / D ^ 2 +
            ((partialY w p) ^ 2 + w p * partialY (partialY w) p + (w p) ^ 2 / D +
            2 * p.2 * w p * partialY w p / D + 2 * p.2 ^ 2 * (w p) ^ 2 / D ^ 2) =
          w p * (partialX (partialX w) p + partialY (partialY w) p) +
            ((partialX w p) ^ 2 + (partialY w p) ^ 2 + 2 * (w p) ^ 2 / D +
            2 * p.1 * w p * partialX w p / D + 2 * p.2 * w p * partialY w p / D +
            2 * (p.1 ^ 2 + p.2 ^ 2) * (w p) ^ 2 / D ^ 2) := by ring
      rw [hrearr, hlap]
      have hr2 : p.1 ^ 2 + p.2 ^ 2 = 1 - D := by simp [D]
      field_simp [hD_ne]
      nlinarith [hr2]
    rw [hid]
    have hsq1 : 0 ≤ (partialX w p + p.1 * w p / D) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (partialY w p + p.2 * w p / D) ^ 2 := sq_nonneg _
    have hfrac : (w p) ^ 2 ≤ (w p) ^ 2 / D := by
      rw [le_div_iff₀ hD_pos]
      nlinarith [sq_nonneg (w p)]
    linarith
  · have hw0 : w p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (htsupp h))
    simp [dP, dQ, hp, hw0]

lemma main_proof :
    ∀ w : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ w →
      HasCompactSupport w →
      tsupport w ⊆ unitDisc →
      (∀ p ∈ unitDisc, (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ 2 * laplacian w p + w p = 0) →
      ∀ p : ℝ × ℝ, w p = 0 := by
  intro w hw _hsupp htsupp hpde p
  by_contra hwp
  have hp_disc : p ∈ unitDisc := htsupp (subset_tsupport w hwp)
  have hdP_cont : Continuous (dP w) := continuous_dP hw htsupp
  have hdQ_cont : Continuous (dQ w) := continuous_dQ hw htsupp
  have hint_P : ∀ y : ℝ, ∫ x in (-1 : ℝ)..1, dP w (x, y) = 0 := by
    intro y
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => P w (x, y)) (f' := fun x => dP w (x, y))
      (fun x _ => hasDerivAt_P hw htsupp x y)
      ((hdP_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-1) 1)
    have h1 : (1, y) ∉ unitDisc := by
      simp only [unitDisc, Set.mem_ofPred_eq, not_lt]
      nlinarith [sq_nonneg y]
    have hm1 : (-1, y) ∉ unitDisc := by
      simp only [unitDisc, Set.mem_ofPred_eq, not_lt]
      nlinarith [sq_nonneg y]
    rw [hftc]
    simp [P, h1, hm1]
  have hint_Q : ∀ x : ℝ, ∫ y in (-1 : ℝ)..1, dQ w (x, y) = 0 := by
    intro x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => Q w (x, y)) (f' := fun y => dQ w (x, y))
      (fun y _ => hasDerivAt_Q hw htsupp x y)
      ((hdQ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-1) 1)
    have h1 : (x, 1) ∉ unitDisc := by
      simp only [unitDisc, Set.mem_ofPred_eq, not_lt]
      nlinarith [sq_nonneg x]
    have hm1 : (x, -1) ∉ unitDisc := by
      simp only [unitDisc, Set.mem_ofPred_eq, not_lt]
      nlinarith [sq_nonneg x]
    rw [hftc]
    simp [Q, h1, hm1]
  have hQ_swap : (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, dQ w (x, y)) = 0 := by
    let μ : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 1)
    have h_int : Integrable (Function.uncurry fun x y : ℝ => dQ w (x, y)) (μ.prod μ) := by
      have h1 : IntegrableOn (dQ w) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
          (volume.prod volume) :=
        hdQ_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have h2 : IntegrableOn (dQ w) (Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1)
          (volume.prod volume) :=
        h1.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      have hunc : (Function.uncurry fun x y : ℝ => dQ w (x, y)) = dQ w := by
        ext ⟨x, y⟩; rfl
      rw [hunc]
      simpa [IntegrableOn, μ, Measure.prod_restrict] using h2
    have hsw := MeasureTheory.integral_integral_swap h_int
    have hle : (-1 : ℝ) ≤ 1 := by norm_num
    calc (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, dQ w (x, y))
        = ∫ y, (∫ x, dQ w (x, y) ∂μ) ∂μ := by
            simp only [intervalIntegral.integral_of_le hle, μ]
      _ = ∫ x, (∫ y, dQ w (x, y) ∂μ) ∂μ := hsw.symm
      _ = ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, dQ w (x, y) := by
            simp only [intervalIntegral.integral_of_le hle, μ]
      _ = 0 := by simp [hint_Q]
  have hP_dbl : (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, dP w (x, y)) = 0 := by
    simp [hint_P]
  have hle_dbl : (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, (w (x, y)) ^ 2) ≤ 0 := by
    have hw2_cont : Continuous (fun q : ℝ × ℝ => (w q) ^ 2) := hw.continuous.pow 2
    have h_inner_le : ∀ y : ℝ, (∫ x in (-1 : ℝ)..1, (w (x, y)) ^ 2) ≤
        (∫ x in (-1 : ℝ)..1, dP w (x, y)) + (∫ x in (-1 : ℝ)..1, dQ w (x, y)) := by
      intro y
      have hP_int : IntervalIntegrable (fun x : ℝ => dP w (x, y)) volume (-1) 1 :=
        (hdP_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-1) 1
      have hQ_int : IntervalIntegrable (fun x : ℝ => dQ w (x, y)) volume (-1) 1 :=
        (hdQ_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-1) 1
      have hw_int : IntervalIntegrable (fun x : ℝ => (w (x, y)) ^ 2) volume (-1) 1 :=
        (hw2_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-1) 1
      rw [← intervalIntegral.integral_add hP_int hQ_int]
      exact intervalIntegral.integral_mono_on (by norm_num) hw_int (hP_int.add hQ_int)
        (fun x _ => sq_le_dP_add_dQ htsupp hpde (x, y))
    have hc1 : Continuous (fun y : ℝ => ∫ x in (-1 : ℝ)..1, (w (x, y)) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x => (w (x, y)) ^ 2)
        (show Continuous (Function.uncurry fun y x : ℝ => (w (x, y)) ^ 2) from
          (hw.continuous.comp continuous_swap).pow 2) (-1) 1
    have hc2 : Continuous (fun y : ℝ => ∫ x in (-1 : ℝ)..1, dP w (x, y)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x => dP w (x, y))
        (show Continuous (Function.uncurry fun y x : ℝ => dP w (x, y)) from
          hdP_cont.comp continuous_swap) (-1) 1
    have hc3 : Continuous (fun y : ℝ => ∫ x in (-1 : ℝ)..1, dQ w (x, y)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x => dQ w (x, y))
        (show Continuous (Function.uncurry fun y x : ℝ => dQ w (x, y)) from
          hdQ_cont.comp continuous_swap) (-1) 1
    calc (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, (w (x, y)) ^ 2)
        ≤ ∫ y in (-1 : ℝ)..1,
            ((∫ x in (-1 : ℝ)..1, dP w (x, y)) + (∫ x in (-1 : ℝ)..1, dQ w (x, y))) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (hc1.intervalIntegrable (-1) 1) ((hc2.add hc3).intervalIntegrable (-1) 1)
            (fun y _ => h_inner_le y)
      _ = (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, dP w (x, y)) +
            (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, dQ w (x, y)) :=
          intervalIntegral.integral_add (hc2.intervalIntegrable (-1) 1) (hc3.intervalIntegrable (-1) 1)
      _ = 0 := by rw [hP_dbl, hQ_swap, add_zero]
  have hp1_mem : p.1 ∈ Set.Icc (-1 : ℝ) 1 := by
    have : p.1 ^ 2 + p.2 ^ 2 < 1 := hp_disc
    constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hp2_mem : p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have : p.1 ^ 2 + p.2 ^ 2 < 1 := hp_disc
    constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hinner_pos : 0 < ∫ x in (-1 : ℝ)..1, (w (x, p.2)) ^ 2 := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ : ℝ => (0 : ℝ)) (g := fun x : ℝ => (w (x, p.2)) ^ 2)
      (by norm_num : (-1 : ℝ) < 1) continuousOn_const
      ((hw.continuous.pow 2).comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun x _ => sq_nonneg _)
      ⟨p.1, hp1_mem, sq_pos_of_ne_zero hwp⟩
    simpa using hlt
  have houter_pos : 0 < ∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1, (w (x, y)) ^ 2 := by
    have hc1 : Continuous (fun y : ℝ => ∫ x in (-1 : ℝ)..1, (w (x, y)) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x => (w (x, y)) ^ 2)
        (show Continuous (Function.uncurry fun y x : ℝ => (w (x, y)) ^ 2) from
          (hw.continuous.comp continuous_swap).pow 2) (-1) 1
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ : ℝ => (0 : ℝ)) (g := fun y : ℝ => ∫ x in (-1 : ℝ)..1, (w (x, y)) ^ 2)
      (by norm_num : (-1 : ℝ) < 1) continuousOn_const hc1.continuousOn
      (fun y _ => intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _))
      ⟨p.2, hp2_mem, hinner_pos⟩
    simpa using hlt
  linarith

end Arod19Aux_mo_393301

theorem OMA.solution : type_of% @OMA.S_mo_393301.main :=
  Arod19Aux_mo_393301.main_proof

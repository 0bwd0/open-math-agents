import OMAStatements.S_mo_259475
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Filter
open scoped BigOperators Topology
open OMA.S_mo_259475

namespace PIDQuadratic

noncomputable section

variable {V : Type*} [Fintype V]

private theorem dot_sub (a x y : V → ℝ) :
    dot a (fun j => x j - y j) = dot a x - dot a y := by
  simp only [dot, mul_sub, Finset.sum_sub_distrib]

private theorem dot_scale (a x : V → ℝ) (c : ℝ) :
    dot a (fun j => c * x j) = c * dot a x := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem scale_pos (q : ℝ) (a : V → ℝ) (hq : 0 < q) (ha : 0 < dot a a) :
    0 < scale q a := by
  unfold scale stepSize
  positivity

private theorem stepsize_identity (q : ℝ) (hq : 0 < q) : stepSize q * q = 1 / 2 := by
  unfold stepSize
  field_simp [hq.ne']

private theorem feasible (a z : V → ℝ) (b : ℝ) (ha : 0 < dot a a) :
    dot a (optimum a z b) = b := by
  unfold optimum projectFactor
  rw [dot_sub, dot_scale]
  field_simp [ha.ne']
  ring

private theorem stationarity (q : ℝ) (a z : V → ℝ) (b : ℝ) (j : V) :
    q * (optimum a z b j - z j) + optimalMultiplier q a z b * a j = 0 := by
  unfold optimum optimalMultiplier
  ring

private theorem optimal_squared (a z : V → ℝ) (b : ℝ) (ha : 0 < dot a a)
    (x : V → ℝ) (hx : dot a x = b) :
    (∑ j, (x j - z j) ^ 2) =
      (∑ j, (optimum a z b j - z j) ^ 2) + ∑ j, (x j - optimum a z b j) ^ 2 := by
  have hpoint (j : V) : (x j - z j) ^ 2 =
      (optimum a z b j - z j) ^ 2 + (x j - optimum a z b j) ^ 2 -
        ((2 * projectFactor a z b) * (a j * (x j - optimum a z b j))) := by
    unfold optimum
    ring
  have horth : (∑ j, a j * (x j - optimum a z b j)) = 0 := by
    change dot a (fun j => x j - optimum a z b j) = 0
    rw [dot_sub, hx, feasible a z b ha, sub_self]
  conv_lhs => simp only [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, horth, mul_zero, sub_zero]

private def normal (a : V → ℝ) (b : ℝ) (u : State V) : ℝ :=
  dot a u.point - b

private def accumError (q : ℝ) (a z : V → ℝ) (b : ℝ) (u : State V) : ℝ :=
  u.accumulated - optimalMultiplier q a z b / integralGain q a

private def dualError (q : ℝ) (a z : V → ℝ) (b : ℝ) (u : State V) : ℝ :=
  scale q a * (u.multiplier - optimalMultiplier q a z b)

private def offset (a z : V → ℝ) (b : ℝ) (u : State V) (j : V) : ℝ :=
  u.point j - optimum a z b j

private def tangent (a z : V → ℝ) (b : ℝ) (u : State V) (j : V) : ℝ :=
  offset a z b u j - (normal a b u / dot a a) * a j

private theorem offset_step (q : ℝ) (a z : V → ℝ) (b : ℝ) (hq : 0 < q)
    (u : State V) (j : V) :
    offset a z b (iterateStep q a z b u) j =
      (1 / 2) * offset a z b u j -
        (stepSize q * (u.multiplier - optimalMultiplier q a z b)) * a j := by
  have hk := stationarity q a z b j
  have he : q * (u.point j - z j) + u.multiplier * a j =
      q * (u.point j - optimum a z b j) + (u.multiplier - optimalMultiplier q a z b) * a j := by
    nlinarith only [hk]
  change u.point j - stepSize q * (q * (u.point j - z j) + u.multiplier * a j) -
       optimum a z b j = _
  rw [he]
  calc
    _ = (1 - stepSize q * q) * offset a z b u j -
        (stepSize q * (u.multiplier - optimalMultiplier q a z b)) * a j := by
      unfold offset
      ring
    _ = _ := by rw [stepsize_identity q hq]; ring

private theorem normal_identity (a z : V → ℝ) (b : ℝ) (ha : 0 < dot a a) (u : State V) :
    normal a b u = dot a (offset a z b u) := by
  unfold normal offset
  rw [dot_sub, feasible a z b ha]

private theorem normal_step (q : ℝ) (a z : V → ℝ) (b : ℝ) (hq : 0 < q) (ha : 0 < dot a a)
    (u : State V) :
    normal a b (iterateStep q a z b u) =
      (1 / 2) * normal a b u - dualError q a z b u := by
  rw [normal_identity a z b ha (iterateStep q a z b u)]
  have hf : offset a z b (iterateStep q a z b u) = fun j =>
      (1 / 2) * offset a z b u j -
        (stepSize q * (u.multiplier - optimalMultiplier q a z b)) * a j :=
    funext (offset_step q a z b hq u)
  rw [hf, dot_sub, dot_scale, dot_scale, ← normal_identity a z b ha u]
  unfold dualError scale
  ring

private theorem accum_step (q : ℝ) (a z : V → ℝ) (b : ℝ) (u : State V) :
    accumError q a z b (iterateStep q a z b u) = accumError q a z b u + normal a b u := by
  unfold accumError normal iterateStep
  dsimp
  ring

private theorem dual_step (q : ℝ) (a z : V → ℝ) (b : ℝ) (hq : 0 < q) (ha : 0 < dot a a)
    (u : State V) :
    dualError q a z b (iterateStep q a z b u) =
      (1 / 2) * normal a b u + (1 / 4) * accumError q a z b u -
        (5 / 12) * dualError q a z b u := by
  have hsc := scale_pos q a hq ha
  have hi : 0 < integralGain q a := div_pos (by norm_num) hsc
  have hI : integralGain q a * (optimalMultiplier q a z b / integralGain q a) =
      optimalMultiplier q a z b := by field_simp [hi.ne']
  have hpScaled : scale q a * proportional q a = 17 / 24 := by
    unfold proportional
    field_simp [hsc.ne']
  have hiScaled : scale q a * integralGain q a = 1 / 4 := by
    unfold integralGain
    field_simp [hsc.ne']
  have hdScaled : scale q a * derivative q a = 5 / 12 := by
    unfold derivative
    field_simp [hsc.ne']
  have hd : dot a (iterateStep q a z b u).point - dot a u.point =
      normal a b (iterateStep q a z b u) - normal a b u := by
    unfold normal
    ring
  change scale q a * (proportional q a * normal a b u + integralGain q a * u.accumulated +
      derivative q a * (dot a (iterateStep q a z b u).point - dot a u.point) -
      optimalMultiplier q a z b) = _
  rw [hd, normal_step q a z b hq ha u]
  calc
    _ = (scale q a * proportional q a) * normal a b u +
        (scale q a * integralGain q a) * accumError q a z b u +
        (scale q a * derivative q a) *
          ((1 / 2) * normal a b u - dualError q a z b u - normal a b u) := by
      unfold accumError
      rw [← hI]
      field_simp [hi.ne']
      ring
    _ = _ := by
      rw [hpScaled, hiScaled, hdScaled]
      ring

private theorem tangent_step (q : ℝ) (a z : V → ℝ) (b : ℝ) (hq : 0 < q) (ha : 0 < dot a a)
    (u : State V) (j : V) :
    tangent a z b (iterateStep q a z b u) j = (1 / 2) * tangent a z b u j := by
  unfold tangent
  rw [offset_step q a z b hq u, normal_step q a z b hq ha u]
  unfold dualError scale
  field_simp [ha.ne']
  ring

private theorem geometric_limit {f : ℕ → ℝ} (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1)
    (hstep : ∀ n, f (n + 1) = r * f n) : Tendsto f atTop (𝓝 0) := by
  have hf (n : ℕ) : f n = r ^ n * f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hstep, ih, pow_succ]
      ring
  have he : f = (fun n => r ^ n * f 0) := funext hf
  rw [he]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (f 0)

private theorem convergence (q : ℝ) (a z : V → ℝ) (b : ℝ) (hq : 0 < q) (ha : 0 < dot a a)
    (u : State V) :
    (∀ j, Tendsto (fun n => (run q a z b u n).point j) atTop (𝓝 (optimum a z b j))) ∧
      Tendsto (fun n => (run q a z b u n).multiplier) atTop (𝓝 (optimalMultiplier q a z b)) := by
  let E n := normal a b (run q a z b u n)
  let I n := accumError q a z b (run q a z b u n)
  let B n := dualError q a z b (run q a z b u n)
  have hE (n : ℕ) : E (n + 1) = (1 / 2) * E n - B n :=
    normal_step q a z b hq ha (run q a z b u n)
  have hI (n : ℕ) : I (n + 1) = I n + E n :=
    accum_step q a z b (run q a z b u n)
  have hB (n : ℕ) : B (n + 1) = (1 / 2) * E n + (1 / 4) * I n - (5 / 12) * B n :=
    dual_step q a z b hq ha (run q a z b u n)
  let L n := B n - (2 / 3) * E n - (1 / 3) * I n
  let M n := B n - (3 / 4) * E n - (3 / 8) * I n
  let R n := B n - (11 / 12) * E n - (1 / 2) * I n
  have hL := geometric_limit (f := L) (1 / 4) (by norm_num) (by norm_num) (fun n => by
    dsimp only [L]
    rw [hE, hI, hB]
    ring)
  have hM := geometric_limit (f := M) (1 / 3) (by norm_num) (by norm_num) (fun n => by
    dsimp only [M]
    rw [hE, hI, hB]
    ring)
  have hR := geometric_limit (f := R) (1 / 2) (by norm_num) (by norm_num) (fun n => by
    dsimp only [R]
    rw [hE, hI, hB]
    ring)
  have he : E = fun n => 36 * L n - 48 * M n + 12 * R n := by funext n; dsimp only [L, M, R]; ring
  have hb : B = fun n => 9 * L n - 8 * M n := by funext n; dsimp only [L, M]; ring
  have helim : Tendsto E atTop (𝓝 0) := by
    rw [he]
    simpa using (((hL.const_mul 36).sub (hM.const_mul 48)).add (hR.const_mul 12))
  have hblim : Tendsto B atTop (𝓝 0) := by
    rw [hb]
    simpa using ((hL.const_mul 9).sub (hM.const_mul 8))
  constructor
  · intro j
    have htan := geometric_limit (f := fun n => tangent a z b (run q a z b u n) j)
      (1 / 2) (by norm_num) (by norm_num) (fun n => tangent_step q a z b hq ha (run q a z b u n) j)
    have heq : (fun n => (run q a z b u n).point j) =
        fun n => tangent a z b (run q a z b u n) j + (E n / dot a a) * a j + optimum a z b j := by
      funext n
      dsimp [tangent, E, offset]
      ring
    rw [heq]
    simpa using (htan.add ((helim.div_const (dot a a)).mul_const (a j))).add_const (optimum a z b j)
  · have hsq : scale q a ≠ 0 := (scale_pos q a hq ha).ne'
    have heq : (fun n => (run q a z b u n).multiplier) =
        fun n => B n / scale q a + optimalMultiplier q a z b := by
      funext n
      dsimp [B, dualError]
      field_simp [hsq]
      ring
    rw [heq]
    simpa using (hblim.div_const (scale q a)).add_const (optimalMultiplier q a z b)

end

end PIDQuadratic

theorem OMA.solution : type_of% @OMA.S_mo_259475.main := by
  intro V _ q a z b hq ha
  have hs := PIDQuadratic.scale_pos q a hq ha
  refine ⟨div_pos (by norm_num) hs, div_pos (by norm_num) hs, div_pos (by norm_num) hs,
    PIDQuadratic.feasible a z b ha, PIDQuadratic.stationarity q a z b,
    PIDQuadratic.optimal_squared a z b ha, PIDQuadratic.convergence q a z b hq ha⟩

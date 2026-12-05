import OMAStatements.S_mo_372427
import Mathlib

open OMA.S_mo_372427 Filter
open scoped Topology BigOperators

namespace ResonanceCounterexample

/- Along the affine line through (1, 1, -1, -1) with direction (1, 1, 1, 1),
each vanishing subset sum contributes one inverse power of the parameter.
Multiplying by its cube distinguishes a wedge with three vanishing sums from
the span of rooted-tree wedges, which have at most two. -/

private abbrev V := Fin 4
private abbrev Supports := V → Finset V
private def sign (i : V) : ℤ := if i.val < 2 then 1 else -1
private def offset (I : Finset V) : ℤ := ∑ i ∈ I, sign i
private def poleOrder (s : Supports) : ℕ :=
  (Finset.univ.filter fun i => offset (s i) = 0).card

private def witness : Supports := ![{0, 2}, {1, 2}, {0, 3}, {0}]

private theorem witness_nonempty : ∀ i, (witness i).Nonempty := by decide +kernel
private theorem witness_order : poleOrder witness = 3 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem tree_order : ∀ p : V → Option V,
    RootedTree p → poleOrder (pathLabels p) ≤ 2 := by
  unfold OMA.S_mo_372427.RootedTree
  decide +kernel

private noncomputable abbrev punctured : Filter ℂ := 𝓝[≠] (0 : ℂ)
private def affine (I : Finset V) (t : ℂ) : ℂ := (offset I : ℂ) + (I.card : ℂ) * t

private theorem sum_curve (I : Finset V) (t : ℂ) :
    (∑ i ∈ I, ((sign i : ℂ) + t)) = affine I t := by
  simp [affine, offset, Finset.sum_add_distrib, nsmul_eq_mul]

private theorem eventually_punctured : ∀ᶠ t : ℂ in punctured, t ≠ 0 :=
  self_mem_nhdsWithin

private theorem eventually_on_curve :
    ∀ᶠ t : ℂ in punctured, ∀ I : Finset V, I.Nonempty →
      ∑ i ∈ I, ((sign i : ℂ) + t) ≠ 0 := by
  apply eventually_all.mpr
  intro I
  by_cases hI : I.Nonempty
  · simp only [hI, true_implies, sum_curve]
    by_cases h : offset I = 0
    · filter_upwards [eventually_punctured] with t ht
      simp [affine, h, Finset.card_ne_zero.mpr hI, ht]
    · have hc : ContinuousAt (affine I) 0 := by unfold affine; fun_prop
      exact (hc.eventually_ne (by simpa [affine] using h : affine I 0 ≠ 0)).filter_mono
        nhdsWithin_le_nhds
  · simp [hI]

private noncomputable def onCurve (t : ℂ)
    (h : ∀ I : Finset V, I.Nonempty → ∑ i ∈ I, ((sign i : ℂ) + t) ≠ 0) :
    Complement 4 :=
  ⟨fun i => (sign i : ℂ) + t, h⟩

private noncomputable def fallback : Complement 4 :=
  ⟨fun _ => 1, by
    intro I hI
    simp [Finset.card_ne_zero.mpr hI]⟩

private noncomputable def curve (t : ℂ) : Complement 4 := by
  classical
  exact if h : ∀ I : Finset V, I.Nonempty → ∑ i ∈ I, ((sign i : ℂ) + t) ≠ 0 then
    onCurve t h
  else fallback

private noncomputable def incidence (s : Supports) : Matrix V V ℂ :=
  Matrix.of fun i j => if j ∈ s i then 1 else 0

private noncomputable def regular (I : Finset V) (t : ℂ) : ℂ :=
  if offset I = 0 then (I.card : ℂ)⁻¹ else (affine I t)⁻¹

private noncomputable def regularProduct (s : Supports) (t : ℂ) : ℂ :=
  (incidence s).det * ∏ i, regular (s i) t

private theorem regular_continuous (I : Finset V) : ContinuousAt (regular I) 0 := by
  unfold regular
  split_ifs with h
  · exact continuousAt_const
  · apply ContinuousAt.inv₀
    · unfold affine
      fun_prop
    · simpa [affine] using h

private theorem product_continuous (s : Supports) : ContinuousAt (regularProduct s) 0 := by
  unfold regularProduct
  exact continuousAt_const.mul (tendsto_finsetProd _ fun i _ => (regular_continuous (s i)).tendsto)

private theorem regularize (s : Supports) :
    (fun t => t ^ poleOrder s * wedgeCoefficient s (curve t)) =ᶠ[punctured]
      regularProduct s := by
  classical
  filter_upwards [eventually_on_curve, eventually_punctured] with t ht ht0
  let d : V → ℂ := fun i => (affine (s i) t)⁻¹
  have hm : wedgeCoefficient s (curve t) =
      (Matrix.diagonal d * incidence s).det := by
    unfold wedgeCoefficient
    apply congrArg Matrix.det
    have hcurve : (curve t).val = fun i => (sign i : ℂ) + t := by
      unfold curve
      rw [dif_pos ht]
      rfl
    ext i j
    by_cases hj : j ∈ s i <;>
      simp [Matrix.diagonal_mul, incidence, d, hcurve, sum_curve, hj]
  let z : V → ℂ := fun i => if offset (s i) = 0 then t else 1
  have hz : (∏ i, z i) = t ^ poleOrder s := by
    change (∏ i, if offset (s i) = 0 then t else 1) = _
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  have hr (i : V) : z i * d i = regular (s i) t := by
    by_cases h : offset (s i) = 0
    · simp [z, d, regular, affine, h, mul_inv_rev, ht0]
    · simp [z, d, regular, h]
  rw [hm, Matrix.det_mul, Matrix.det_diagonal, ← hz, regularProduct, ← mul_assoc,
    ← Finset.prod_mul_distrib]
  simp_rw [hr]
  exact mul_comm _ _

private theorem scaled_limit (s : Supports) (h : poleOrder s ≤ 3) :
    Tendsto (fun t => t ^ 3 * wedgeCoefficient s (curve t)) punctured
      (𝓝 (0 ^ (3 - poleOrder s) * regularProduct s 0)) := by
  have hc : ContinuousAt (fun t : ℂ => t ^ (3 - poleOrder s) * regularProduct s t) 0 :=
    (continuousAt_id.pow _).mul (product_continuous s)
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [regularize s] with t ht
  rw [← ht, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

private theorem witness_det : (incidence witness).det ≠ 0 := by
  let A : Matrix V V ℤ := Matrix.of fun i j => if j ∈ witness i then 1 else 0
  let B : Matrix V V ℤ := !![0, 0, 0, 1; -1, 1, 0, 1; 1, 0, 0, -1; 0, 0, 1, -1]
  have hAB : ∀ i j, (A * B) i j = (1 : Matrix V V ℤ) i j := by
    intro i j
    dsimp only [A, B]
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hA : A.map (Int.cast : ℤ → ℂ) = incidence witness := by
    ext i j
    by_cases h : j ∈ witness i <;> simp [A, incidence, h]
  have hB : incidence witness * B.map (Int.cast : ℤ → ℂ) = 1 := by
    rw [← hA, ← Matrix.map_mul_intCast, Matrix.ext hAB]
    exact Matrix.map_one _ (Int.cast_zero) (Int.cast_one)
  intro h
  have hd := congrArg Matrix.det hB
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

private theorem product_nonzero : regularProduct witness 0 ≠ 0 := by
  apply mul_ne_zero witness_det
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hi := Finset.card_ne_zero.mpr (witness_nonempty i)
  by_cases h : offset (witness i) = 0
  · simp [regular, h, hi]
  · simp [regular, h, affine]

open Submodule in
private theorem tree_span_limit (f : Complement 4 → ℂ)
    (hf : f ∈ span ℂ {g | ∃ p : V → Option V,
      RootedTree p ∧ g = wedgeCoefficient (pathLabels p)}) :
    Tendsto (fun t => t ^ 3 * f (curve t)) punctured (𝓝 0) := by
  induction hf using span_induction with
  | mem g hg =>
    obtain ⟨p, hp, rfl⟩ := hg
    have h := tree_order p hp
    have he : 3 - poleOrder (pathLabels p) ≠ 0 := by omega
    simpa [zero_pow he] using scaled_limit (pathLabels p) (by omega)
  | zero => simp
  | add g h _ _ hg hh =>
    simpa only [Pi.add_apply, mul_add, zero_add] using hg.add hh
  | smul c g _ hg =>
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_zero] using
      tendsto_const_nhds.mul hg (f := fun _ : ℂ => c)

end ResonanceCounterexample

open ResonanceCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372427.main) := by
  intro h
  have hw := Submodule.subset_span (R := ℂ)
    (s := {f : Complement 4 → ℂ | ∃ s : Supports,
      (∀ i, (s i).Nonempty) ∧ f = wedgeCoefficient s})
    (show wedgeCoefficient witness ∈ _ from ⟨witness, witness_nonempty, rfl⟩)
  rw [h 4] at hw
  have hzero := tree_span_limit _ hw
  have hnonzero : Tendsto (fun t => t ^ 3 * wedgeCoefficient witness (curve t))
      punctured (𝓝 (regularProduct witness 0)) := by
    simpa [witness_order] using scaled_limit witness (by rw [witness_order])
  exact product_nonzero (tendsto_nhds_unique hnonzero hzero)

import OMAStatements.S_mo_449400
import Mathlib

open OMA.S_mo_449400
open scoped Interval

theorem OMA.solution : type_of% @OMA.S_mo_449400.main := by
  intro n hn F y hF hy h0 hd hu hdec t ht
  obtain ⟨f, hf⟩ := hdec
  let c : ℝ → V n := fun a _ => a
  let g : Fin n → ℝ → ℝ := fun i a => y t (c a) i
  have sep (x : V n) (i : Fin n) : g i (x i) = y t x i := by
    let z : ℝ → V n := fun s j => y s (c (x j)) j
    have hz : z 0 = x := by ext j; simp [z, h0, c]
    have hd' (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt z (F (z s)) (Set.Ici 0) s := by
      apply hasDerivWithinAt_pi.mpr
      intro j
      have hj := hasDerivWithinAt_pi.mp (hd (c (x j)) s hs) j
      simpa only [hf, z] using hj
    exact congrFun (hu x z hz hd' ht) i
  have hg (i : Fin n) : Continuous (g i) := by
    have hc : Continuous (fun a : ℝ => (t, c a)) := continuous_const.prodMk (continuous_pi fun _ => continuous_id)
    have H := hy.continuousOn.comp_continuous hc (fun a => ⟨ht, Set.mem_univ _⟩)
    exact (continuous_apply i).comp H
  let G : Fin n → ℝ → ℝ := fun i a => ∫ u in 0..a, g i u
  refine ⟨fun x => ∑ i, G i (x i), fun x => ?_⟩
  apply HasFDerivAt.fun_sum
  intro i hi
  have hG : HasDerivAt (G i) (g i (x i)) (x i) := ((hg i).integral_hasStrictDerivAt 0 (x i)).hasDerivAt
  have H := hG.hasFDerivAt.comp x ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt)
  apply H.congr_fderiv
  ext v
  simp [sep, mul_comm]

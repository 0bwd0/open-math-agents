import OMAStatements.S_mo_262877
import Mathlib

open OMA.S_mo_262877

theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro L _ K hstar T a odd
  dsimp only
  let e : ℝ := if odd then -1 else 1
  let S := symmPart T
  let d := S - T
  intro hR hA h2 hc
  change T * a - e • (a * T) ∈ K at hc
  have sc (r : ℝ) {x : L} (h : x ∈ K) : r • x ∈ K := by
    rw [Algebra.smul_def]
    exact K.mul_mem_left _ _ h
  have hd : d = (-(2⁻¹) : ℝ) • (T - star T) := by
    dsimp [d, S, symmPart]
    module
  have hr : d * a ∈ K := by
    rw [hd, smul_mul_assoc]
    exact sc _ hR
  have hl0 := hstar _ hA
  simp only [star_mul, star_sub, star_star] at hl0
  have hl : a * d ∈ K := by
    rw [hd, mul_smul_comm, ← neg_sub (star T) T, mul_neg]
    exact sc _ (K.neg_mem hl0)
  have hdt : d * (T * a) ∈ K := by
    have hA' : d * (T * a - e • (a * T)) ∈ K :=
      K.mul_mem_left d _ hc
    have hB' : e • (d * (a * T)) ∈ K := by
      have ht := sc e (K.mul_mem_right _ T hr)
      simpa [mul_assoc] using ht
    have hsum := K.add_mem hA' hB'
    convert hsum using 1 <;> rw [mul_sub, mul_smul_comm, sub_add_cancel]
  refine ⟨?_, hr, hl, ?_, ?_⟩
  · change star ((2⁻¹ : ℝ) • (T + star T)) = _
    simp [S, symmPart, add_comm]
  · have h := K.add_mem (K.add_mem h2 (K.mul_mem_left S _ hr)) hdt
    change (S ^ 2 - 1) * a ∈ K
    convert h using 1 <;> dsimp only [d] <;> noncomm_ring
  · change S * a - e • (a * S) ∈ K
    have h := K.sub_mem (K.add_mem hc hr) (sc e hl)
    convert h using 1 <;> dsimp only [d] <;> simp only [mul_sub, sub_mul, smul_sub] <;> abel

import OMAStatements.S_mo_401265
import Mathlib
open OMA.S_mo_401265
open scoped IntermediateField
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401265.main) := by
  intro H
  let k := ZMod 2
  let F := K k
  let u : F := HahnSeries.single 1 1
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) u) (n := 2) (by decide)
  let L := F⟮a⟯
  let b : L := IntermediateField.AdjoinSimple.gen F a
  have hb : b*b = algebraMap F L u := by
    apply Subtype.ext
    change a*a = algebraMap F (AlgebraicClosure F) u
    simpa only [pow_two] using ha
  obtain ⟨D, hz, _, _, hm, he⟩ := H k a
  have hm' := hm 1 b b
  change D 1 (b*b) = _ at hm'
  simp [Finset.sum_range_succ, hz, mul_comm] at hm'
  have htwo : (2 : L) = 0 := by
    have hk : (2 : k) = 0 := by decide
    have hf : (2 : F) = 0 := by simpa only [map_ofNat, map_zero] using congrArg (HahnSeries.C : k →+* F) hk
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap F L) hf
  have hd : D 1 (b*b) = 0 := by rw [hm']; linear_combination (D 1 b * b) * htwo
  obtain ⟨y, hy, hc⟩ := he 1 u
  rw [hb, hy] at hd
  have yy : y = 0 := RingHom.injective (algebraMap F L) (by simpa only [map_zero] using hd)
  specialize hc 1
  rw [yy] at hc
  norm_num [u, HahnSeries.coeff_single, binomZ, k, Finset.prod_range_succ] at hc

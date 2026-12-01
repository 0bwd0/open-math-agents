import OMAStatements.S_mo_239651
import Mathlib

namespace CubicWitness
open OMA.S_mo_239651
abbrev L := Multiplicative (ℤ × ℤ)
def pt (a b : ℤ) : L := Multiplicative.ofAdd (a,b)
def ringSet : Finset L := {pt 0 0, pt 1 0, pt 0 1, pt 1 1, pt 1 2, pt 1 3, pt 0 3, pt 0 4, pt (-1) 5, pt (-2) 5, pt (-2) 6, pt (-3) 6, pt (-4) 6, pt (-5) 6, pt (-4) 5, pt (-5) 5, pt (-5) 4, pt (-5) 3, pt (-4) 3, pt (-4) 2, pt (-3) 1, pt (-2) 0, pt (-2) 1, pt (-1) 0}
instance (a b : L) : Decidable (Adj (pt 1 0) (pt 0 1) a b) := by unfold Adj Arc; infer_instance
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem degrees : ∀ a ∈ ringSet, (ringSet.filter (Adj (pt 1 0) (pt 0 1) a)).card = 3 := by decide
end CubicWitness

open CubicWitness OMA.S_mo_239651 in
theorem OMA.solution : type_of% @OMA.S_mo_239651.main := by
  refine ⟨L, inferInstance, ?_, ?_, pt 1 0, pt 0 1, ?_, ringSet, ?_, ?_⟩
  · intro g n hn h
    exact (pow_eq_one_iff.mp h).resolve_right (Nat.ne_of_gt hn)
  · intro hc
    obtain ⟨v,hv⟩ := hc.exists_zpow_surjective
    obtain ⟨i,hi⟩ := hv (pt 1 0)
    obtain ⟨j,hj⟩ := hv (pt 0 1)
    have hi' := congrArg Multiplicative.toAdd hi
    have hj' := congrArg Multiplicative.toAdd hj
    change i • v.toAdd = ((1,0) : ℤ × ℤ) at hi'
    change j • v.toAdd = ((0,1) : ℤ × ℤ) at hj'
    have A := congrArg Prod.fst hi'
    have B := congrArg Prod.snd hi'
    have C := congrArg Prod.snd hj'
    simp only [Prod.fst_smul, Prod.snd_smul, zsmul_eq_mul] at A B C
    have hvn : v.toAdd.2 ≠ 0 := by
      intro hzero
      simp [hzero] at C
    have hi0 : i = 0 := (mul_eq_zero.mp B).resolve_right hvn
    simp [hi0] at A
  · let H := Subgroup.closure ({pt 1 0, pt 0 1} : Set L)
    have hx : pt 1 0 ∈ H := Subgroup.mem_closure_of_mem (by simp)
    have hy : pt 0 1 ∈ H := Subgroup.mem_closure_of_mem (by simp)
    apply (Subgroup.eq_top_iff' H).mpr
    intro g
    have h := H.mul_mem (H.zpow_mem hx g.toAdd.1) (H.zpow_mem hy g.toAdd.2)
    convert h using 1
    apply Multiplicative.toAdd.injective
    change g.toAdd = g.toAdd.1 • ((1,0) : ℤ × ℤ) + g.toAdd.2 • ((0,1) : ℤ × ℤ)
    ext <;> simp
  · exact ⟨pt 0 0, by decide⟩
  · intro a ha
    have he : {b : L | b ∈ ringSet ∧ Adj (pt 1 0) (pt 0 1) a b} = ↑(ringSet.filter (Adj (pt 1 0) (pt 0 1) a)) := by ext; simp
    rw [he, Set.ncard_coe_finset]
    exact degrees a ha

import OMAStatements.S_mo_383304
import Mathlib

open OMA.S_mo_383304 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  classical
  have char (a : ℕ → ℕ → G) : a ∈ nullSeq G ↔ ∀ i, (Function.support (fun n => a n i)).Finite := by
    change Tendsto a atTop (𝓝 0) ↔ _
    rw [tendsto_pi_nhds]
    apply forall_congr'
    intro i
    change Tendsto (fun n => a n i) atTop (𝓝 (0 : G)) ↔ _
    rw [nhds_discrete, tendsto_pure, ← Nat.cofinite_eq_atTop, eventually_cofinite]
    rfl
  refine ⟨{ toFun := fun a i => Finsupp.ofSupportFinite (fun n => a.val n i) ((char a.val).mp a.property i)
            invFun := fun b => ⟨fun n i => b i n, (char _).mpr (fun i => (b i).finite_support)⟩
            left_inv := fun a => Subtype.ext rfl
            right_inv := fun b => funext (fun i => Finsupp.ext (fun n => rfl))
            map_add' := fun a b => funext (fun i => Finsupp.ext (fun n => rfl)) }⟩

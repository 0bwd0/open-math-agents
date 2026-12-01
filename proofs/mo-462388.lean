import OMAStatements.S_mo_462388
import Mathlib

open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_462388.main := by
  intro p hp V _ _ b
  letI : TopologicalSpace (ZMod p) := ⊥
  letI : DiscreteTopology (ZMod p) := ⟨rfl⟩
  letI : TopologicalSpace (Module.Dual (ZMod p) V) := TopologicalSpace.induced (fun f : Module.Dual (ZMod p) V => (f : V → ZMod p)) inferInstance
  let c := b.constr (M' := ZMod p) (ZMod p)
  let e : Module.Dual (ZMod p) V ≃ₜ (ℕ → ZMod p) := {
    toEquiv := c.symm.toEquiv
    continuous_toFun := continuous_pi fun i => (continuous_apply (b i)).comp continuous_induced_dom
    continuous_invFun := by
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro v
      change Continuous (fun x : ℕ → ZMod p => c x v)
      have h : (fun x : ℕ → ZMod p => c x v) = fun x => ∑ i ∈ (b.repr v).support, b.repr v i • x i := by
        funext x
        exact b.constr_apply (ZMod p) x v
      rw [h]
      apply continuous_finsetSum
      intro i hi
      fun_prop }
  exact ⟨⟨e, by intro f i; rfl⟩, e.isEmbedding.separableSpace, e.isEmbedding.metrizableSpace⟩

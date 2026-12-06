import OMAStatements.S_mo_268727
import Mathlib

open Set TopologicalSpace
open scoped Distributions

namespace OMA.S_mo_268727_disproof

open OMA.S_mo_268727

noncomputable section

def K0 : Compacts ℝ := ⟨{0}, isCompact_singleton⟩

abbrev N := Neighborhood K0

instance instDir : IsDirectedOrder N := by
  constructor
  intro a b
  refine ⟨OrderDual.toDual ⟨(OrderDual.ofDual a).1 ⊓ (OrderDual.ofDual b).1,
    subset_inter (OrderDual.ofDual a).2 (OrderDual.ofDual b).2⟩, ?_, ?_⟩
  · change ((OrderDual.ofDual a).1 ⊓ (OrderDual.ofDual b).1 : Opens ℝ) ≤ (OrderDual.ofDual a).1
    exact inf_le_left
  · change ((OrderDual.ofDual a).1 ⊓ (OrderDual.ofDual b).1 : Opens ℝ) ≤ (OrderDual.ofDual b).1
    exact inf_le_right

theorem transition_apply (U V : N) (h : U ≤ V) (T : onOpen U) (φ : 𝓓((OrderDual.ofDual V).1, ℝ)) :
    transition U V h T φ = T (TestFunction.monoCLM ℝ φ) := rfl

theorem mono_self (U : Opens ℝ) (φ : 𝓓(U, ℝ)) :
    (TestFunction.monoCLM ℝ φ : 𝓓(U, ℝ)) = φ := by
  ext x
  simp

theorem mono_mono (U V W : Opens ℝ) (h1 : W ≤ V) (h2 : V ≤ U) (φ : 𝓓(W, ℝ)) :
    (TestFunction.monoCLM ℝ (TestFunction.monoCLM ℝ φ : 𝓓(V, ℝ)) : 𝓓(U, ℝ)) =
      TestFunction.monoCLM ℝ φ := by
  ext x
  simp [h1, h2, h1.trans h2]

instance instDS : DirectedSystem (fun U : N => onOpen U)
    (fun U V h => (transition U V h : onOpen U →ₗ[ℝ] onOpen V)) where
  map_self U T := by
    ext φ
    show T (TestFunction.monoCLM ℝ φ) = T φ
    rw [mono_self]
  map_map W V U h1 h2 T := by
    ext φ
    show T (TestFunction.monoCLM ℝ (TestFunction.monoCLM ℝ φ)) = T (TestFunction.monoCLM ℝ φ)
    have a1 : (OrderDual.ofDual W).1 ≤ (OrderDual.ofDual V).1 := h2
    have a2 : (OrderDual.ofDual V).1 ≤ (OrderDual.ofDual U).1 := h1
    congr 1
    ext x
    simp [a1, a2, a1.trans a2]

def delta (U : N) : onOpen U :=
  (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)).comp (TestFunction.toBoundedContinuousFunctionCLM ℝ)

theorem delta_apply (U : N) (φ : 𝓓((OrderDual.ofDual U).1, ℝ)) : delta U φ = φ 0 := rfl

theorem restr_delta (U : N) : restriction U (delta U) = 0 := by
  ext φ
  show delta U (TestFunction.ofSupportedIn (OrderDual.ofDual U).2 φ) = 0
  rw [delta_apply]
  show φ 0 = 0
  by_contra h0
  have hopen : IsOpen (Function.support φ) := φ.continuous.isOpen_support
  have hsub : Function.support φ ⊆ ({0} : Set ℝ) := φ.support_subset
  have hmem : (0 : ℝ) ∈ Function.support φ := h0
  have : Function.support φ = {0} := Subset.antisymm hsub (singleton_subset_iff.2 hmem)
  rw [this] at hopen
  exact not_isOpen_singleton (0 : ℝ) hopen

theorem bump_exists (V : N) : ∃ φ : 𝓓((OrderDual.ofDual V).1, ℝ), φ 0 = 1 := by
  have h0 : (0 : ℝ) ∈ ((OrderDual.ofDual V).1 : Set ℝ) := (OrderDual.ofDual V).2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (OrderDual.ofDual V).1.isOpen 0 h0
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport, ?_⟩, ?_⟩
  · rw [b.tsupport_eq]
    refine (Metric.closedBall_subset_ball ?_).trans hball
    show ε / 2 < ε
    linarith
  · exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))

end

end OMA.S_mo_268727_disproof

open OMA.S_mo_268727_disproof OMA.S_mo_268727 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268727.main) := by
  intro h
  classical
  let W := Module.DirectLimit (R := ℝ) (ι := N) (fun U : N => onOpen U)
    (fun U V h => (transition U V h : onOpen U →ₗ[ℝ] onOpen V))
  let tW : TopologicalSpace W := ⊤
  have : IsTopologicalAddGroup W :=
    { continuous_add := continuous_top, continuous_neg := continuous_top }
  have : ContinuousSMul ℝ W := ⟨continuous_top⟩
  have : LocallyConvexSpace ℝ W :=
    LocallyConvexSpace.ofBasisZero ℝ W (fun _ : Unit => (univ : Set W)) (fun _ => True)
      (by rw [nhds_top]; exact Filter.hasBasis_top) (fun _ _ => convex_univ)
  let F : ∀ U : N, onOpen U →L[ℝ] W := fun U =>
    ⟨Module.DirectLimit.of ℝ N (fun U : N => onOpen U)
      (fun U V h => (transition U V h : onOpen U →ₗ[ℝ] onOpen V)) U, continuous_top⟩
  have compat : ∀ U V (hUV : U ≤ V) (T : onOpen U), F V (transition U V hUV T) = F U T :=
    fun U V hUV T => Module.DirectLimit.of_f
  obtain ⟨L, hL, -⟩ := h ℝ K0 W F compat
  let U0 : N := OrderDual.toDual ⟨⊤, subset_univ _⟩
  have h1 := hL U0 (delta U0)
  rw [restr_delta, map_zero] at h1
  obtain ⟨V, hV, hz⟩ := Module.DirectLimit.of.zero_exact h1.symm
  obtain ⟨φ, hφ⟩ := bump_exists V
  have := congrArg (fun T : onOpen V => T φ) hz
  change transition U0 V hV (delta U0) φ = 0 at this
  rw [transition_apply, delta_apply] at this
  have hm : ((TestFunction.monoCLM ℝ φ : 𝓓((OrderDual.ofDual U0).1, ℝ)) : ℝ → ℝ) 0 = φ 0 := by
    rw [TestFunction.monoCLM_apply, if_pos ⟨le_rfl, le_top⟩]
  rw [hm, hφ] at this
  exact one_ne_zero this

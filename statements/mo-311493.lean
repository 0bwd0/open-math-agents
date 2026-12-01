import Mathlib

/-!
# semisimplicity of maps in braided vector spaces
[Source](https://mathoverflow.net/questions/311493)
-/

namespace OMA.S_mo_311493

open scoped TensorProduct

noncomputable section

/-- Bundled complex vector space used to construct iterated tensor powers cleanly. -/
structure ComplexVec where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module ℂ carrier

/-- Iterated tensor power `V^{⊗ n}` bundled with its vector space structure. -/
def tensorPowVec (V : Type) [AddCommGroup V] [Module ℂ V] : ℕ → ComplexVec
  | 0 => ⟨ℂ, inferInstance, inferInstance⟩
  | n + 1 =>
      let prev := tensorPowVec V n
      letI := prev.addCommGroup
      letI := prev.module
      ⟨V ⊗[ℂ] prev.carrier, inferInstance, inferInstance⟩

/-- The `n`-th tensor power of a complex vector space `V`. -/
abbrev tensorPow (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) : Type :=
  (tensorPowVec V n).carrier

instance tensorPowAddCommGroup (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) :
    AddCommGroup (tensorPow V n) :=
  (tensorPowVec V n).addCommGroup

instance tensorPowModule (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) :
    Module ℂ (tensorPow V n) :=
  (tensorPowVec V n).module

/-- The braid equation (Yang-Baxter equation) for a linear automorphism `c` of `V ⊗ V`. -/
def IsBraiding {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : (V ⊗[ℂ] V) ≃ₗ[ℂ] (V ⊗[ℂ] V)) : Prop :=
  let c12 : ((V ⊗[ℂ] V) ⊗[ℂ] V) →ₗ[ℂ] ((V ⊗[ℂ] V) ⊗[ℂ] V) :=
    TensorProduct.map c.toLinearMap LinearMap.id
  let c23 : ((V ⊗[ℂ] V) ⊗[ℂ] V) →ₗ[ℂ] ((V ⊗[ℂ] V) ⊗[ℂ] V) :=
    (TensorProduct.assoc ℂ V V V).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id c.toLinearMap ∘ₗ
      (TensorProduct.assoc ℂ V V V).toLinearMap
  c12 ∘ₗ c23 ∘ₗ c12 = c23 ∘ₗ c12 ∘ₗ c23

/-- The action of the braid group generator `σ_i` on `V^{⊗ n}` via `c` on factors `i` and `i + 1`. -/
def braidGen {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : (V ⊗[ℂ] V) ≃ₗ[ℂ] (V ⊗[ℂ] V)) :
    ∀ (n : ℕ), Fin (n - 1) → Module.End ℂ (tensorPow V n)
  | 0, i => absurd i.isLt (Nat.not_lt_zero _)
  | 1, i => absurd i.isLt (Nat.not_lt_zero _)
  | m + 2, ⟨0, _⟩ =>
      (TensorProduct.assoc ℂ V V (tensorPow V m)).toLinearMap ∘ₗ
        TensorProduct.map c.toLinearMap LinearMap.id ∘ₗ
        (TensorProduct.assoc ℂ V V (tensorPow V m)).symm.toLinearMap
  | m + 2, ⟨k + 1, hk⟩ =>
      TensorProduct.map LinearMap.id (braidGen c (m + 1) ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- The adjacent transposition `(i, i+1)` in `S_n`. -/
def adjSwap (n : ℕ) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

/-- The permutation represented by a word in adjacent transpositions. -/
def wordPerm (n : ℕ) (w : List (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  (w.map (adjSwap n)).prod

/-- A word `w` is a reduced expression for `τ ∈ S_n` if it represents `τ` with minimal length. -/
def isReducedWord (n : ℕ) (τ : Equiv.Perm (Fin n)) (w : List (Fin (n - 1))) : Prop :=
  wordPerm n w = τ ∧ ∀ w' : List (Fin (n - 1)), wordPerm n w' = τ → w.length ≤ w'.length

/-- The endomorphism of `V^{⊗ n}` corresponding to a braid word. -/
def wordAct {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : (V ⊗[ℂ] V) ≃ₗ[ℂ] (V ⊗[ℂ] V)) (n : ℕ) (w : List (Fin (n - 1))) :
    Module.End ℂ (tensorPow V n) :=
  (w.map (braidGen c n)).prod

/-- The Matsumoto lifting `s_n : S_n → End(V^{⊗ n})` sending a permutation to the action of a
reduced word. -/
def matsumotoLift {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : (V ⊗[ℂ] V) ≃ₗ[ℂ] (V ⊗[ℂ] V)) (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    Module.End ℂ (tensorPow V n) :=
  open Classical in
  if h : ∃ w, isReducedWord n τ w then wordAct c n (Classical.choose h) else 0

/-- The quantum symmetrizer `ш_n = (1 / n!) ∑_{τ ∈ S_n} s_n(τ)` on `V^{⊗ n}`. -/
def quantumSymmetrizer {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : (V ⊗[ℂ] V) ≃ₗ[ℂ] (V ⊗[ℂ] V)) (n : ℕ) : Module.End ℂ (tensorPow V n) :=
  ((Nat.factorial n : ℂ)⁻¹) • ∑ τ : Equiv.Perm (Fin n), matsumotoLift c n τ

end

theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      (c : (V ⊗[ℂ] V) ≃ₗ[ℂ] (V ⊗[ℂ] V)),
      IsBraiding c →
      ∀ (n : ℕ), 1 ≤ n →
        LinearMap.ker (quantumSymmetrizer c n) =
          LinearMap.ker (quantumSymmetrizer c n ∘ₗ quantumSymmetrizer c n) := by
  sorry

end OMA.S_mo_311493

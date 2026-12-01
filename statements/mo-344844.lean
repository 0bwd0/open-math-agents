import Mathlib
/-! # A complete Tate Huber ring is Banachizable (maybe not)?
https://mathoverflow.net/questions/344844
-/
namespace OMA.S_mo_344844
open Filter Topology Set

def BoundedSub {A : Type*} [CommRing A] [TopologicalSpace A] (S : Subring A) : Prop :=
  ∀ U ∈ 𝓝 (0 : A), ∃ V ∈ 𝓝 (0 : A), ∀ v ∈ V, ∀ s ∈ S, v*s ∈ U

def TateData {A : Type*} [CommRing A] [TopologicalSpace A] (S : Subring A) (u : Aˣ) : Prop :=
  IsOpen (S : Set A) ∧ BoundedSub S ∧ (u : A) ∈ S ∧ (𝓝 (0 : A)).HasBasis (fun _ : ℕ => True) (fun n => (fun x : A => (u : A)^n*x) '' (S : Set A))

theorem main : ∀ (A : Type) [CommRing A] [Nontrivial A] [UniformSpace A] [T2Space A] [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] (S : Subring A) (u : Aˣ), TateData S u → ∃ B : Subring A, IsOpen (B : Set A) ∧ BoundedSub B ∧ ∀ a : A, ∀ m : ℕ, 0 < m → a^m ∈ B → a ∈ B := by sorry
end OMA.S_mo_344844

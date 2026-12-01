import Mathlib
/-! # Matrix affine functions and matrix convex sets
https://mathoverflow.net/questions/430298 -/
namespace OMA.S_mo_430298
open scoped BigOperators ComplexOrder
/-- Level parameter `n` stands for matrix size `n+1`. -/
abbrev I (n : ℕ) := Fin (n+1)
abbrev M (n : ℕ) (W : Type*) := Matrix (I n) (I n) W
/-- The isometric-column condition for a matrix convex combination. -/
def Normalized {s n : ℕ} {d : Fin s → ℕ}
    (g : (t : Fin s) → Matrix (I (d t)) (I n) ℂ) : Prop :=
  ∀ a b, (∑ t, ∑ u, star (g t u a) * g t u b) = (1 : M n ℂ) a b
noncomputable def mix {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {s n : ℕ} {d : Fin s → ℕ} (g : (t : Fin s) → Matrix (I (d t)) (I n) ℂ)
    (x : (t : Fin s) → M (d t) V) : M n V :=
  Matrix.of fun a b => ∑ t, ∑ u, ∑ v, (star (g t u a) * g t v b) • x t u v
structure Body (V : Type*) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] where
  level : (n : ℕ) → Set (M n V)
  compact : ∀ n, IsCompact (level n)
  inhabitedLevel : (level 0).Nonempty
  closedMix : ∀ {s n : ℕ} {d : Fin s → ℕ} (g : (t : Fin s) → Matrix (I (d t)) (I n) ℂ),
    Normalized g → ∀ x : (t : Fin s) → level (d t), mix g (fun t => (x t).val) ∈ level n
structure Aff {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (K : Body V) (W : Type*) [AddCommMonoid W] [Module ℂ W] [TopologicalSpace W] where
  val : (n : ℕ) → K.level n → M n W
  cont : Continuous (val 0)
  preserve : ∀ {s n : ℕ} {d : Fin s → ℕ} (g : (t : Fin s) → Matrix (I (d t)) (I n) ℂ)
    (h : Normalized g) (x : (t : Fin s) → K.level (d t)),
    val n ⟨_, K.closedMix g h x⟩ = mix g (fun t => val (d t) (x t))
abbrev R (r : ℕ) (W : Type*) := Matrix (Fin r) (Fin r) W
theorem main : ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] [LocallyConvexSpace ℝ V]
    (K : Body V) (r : ℕ), 0 < r →
    ∃ e : R r (Aff K ℂ) ≃ Aff K (R r ℂ),
      (∀ F n x a b i j, (e F).val n x a b i j = (F i j).val n x a b) ∧
      ∀ F, (∀ n x, (Matrix.of fun (p q : I n × Fin r) =>
        (e F).val n x p.1 q.1 p.2 q.2).PosSemidef) ↔
        ∀ n x, (Matrix.of fun (p q : Fin r × I n) =>
          (F p.1 q.1).val n x p.2 q.2).PosSemidef := by sorry
end OMA.S_mo_430298

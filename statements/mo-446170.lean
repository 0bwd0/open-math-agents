import Mathlib
/-! # Is an orthogonal direct sum decomposition with respect to two quadratic forms necessarily unique up to isomorphism?
https://mathoverflow.net/questions/446170 -/
namespace OMA.S_mo_446170
abbrev Block (F : Type*) (d : ℕ) := Fin d → F
structure Decomp (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  n : ℕ
  d : Fin n → ℕ
  pos : ∀ i, 0 < d i
  coord : ((i : Fin n) → Block F (d i)) ≃ₗ[F] V
noncomputable def inc {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (D : Decomp F V) (i : Fin D.n) (x : Block F (D.d i)) : V := D.coord (Pi.single i x)
def Orth {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (Q P : QuadraticForm F V) (x y : V) : Prop := Q (x+y) = Q x + Q y ∧ P (x+y) = P x + P y
def Complete {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (Q P : QuadraticForm F V) (D : Decomp F V) : Prop :=
  (∀ i j, i ≠ j → ∀ x y, Orth Q P (inc D i x) (inc D j y)) ∧
  ∀ i (r s : ℕ), 0 < r → 0 < s → r+s = D.d i →
    ¬ ∃ e : (Block F r × Block F s) ≃ₗ[F] Block F (D.d i), ∀ x y, Orth Q P (inc D i (e (x,0))) (inc D i (e (0,y)))
theorem main : ∀ (F : Type) [Field F], (∀ p : Polynomial F, p.natDegree = 2 → ∃ x, p.IsRoot x) →
  ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V] (Q P : QuadraticForm F V) (A B : Decomp F V), Complete Q P A → Complete Q P B →
  ∃ σ : Fin A.n ≃ Fin B.n, ∀ i, ∃ e : Block F (A.d i) ≃ₗ[F] Block F (B.d (σ i)), ∀ x,
    Q (inc A i x) = Q (inc B (σ i) (e x)) ∧ P (inc A i x) = P (inc B (σ i) (e x)) := by sorry
end OMA.S_mo_446170

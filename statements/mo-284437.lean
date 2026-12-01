import Mathlib
/-! # Existence and uniqueness of fixed point in generalized condition of triangular norm
https://mathoverflow.net/questions/284437

Replace global idempotence by subunit idempotents arbitrarily close to one.
-/
namespace OMA.S_mo_284437
open Set Filter Topology
abbrev I := Set.Icc (0 : ℝ) 1
structure Menger (S : Type*) where
  T : I → I → I
  comm : ∀ a b, T a b = T b a
  mono : ∀ {a b c d}, a ≤ c → b ≤ d → T a b ≤ T c d
  assoc : ∀ a b c, T a (T b c) = T (T a b) c
  unit : ∀ a, T a 1 = a
  F : S → S → ℝ → I
  increasing : ∀ p q, Monotone (F p q)
  leftCont : ∀ p q t, ContinuousWithinAt (F p q) (Iic t) t
  zero : ∀ p q, F p q 0 = 0
  tail : ∀ p q (a : ℝ), a < 1 → ∃ t : ℝ, 0 < t ∧ a ≤ (F p q t : ℝ)
  separated : ∀ p q, p = q ↔ ∀ t : ℝ, 0 < t → F p q t = 1
  symm : ∀ p q t, F p q t = F q p t
  triangle : ∀ p q r s t, 0 ≤ s → 0 ≤ t → T (F p q s) (F q r t) ≤ F p r (s+t)

def Fundamental {S} (P : Menger S) (u : ℕ → S) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ l : ℝ, 0 < l → ∃ N, ∀ n ≥ N, ∀ m ≥ N, 1-l < (P.F (u n) (u m) e : ℝ)
def Converges {S} (P : Menger S) (u : ℕ → S) (p : S) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ l : ℝ, 0 < l → ∃ N, ∀ n ≥ N, 1-l < (P.F (u n) p e : ℝ)

theorem main : ∀ (S : Type*) [Nonempty S] (P : Menger S),
    Continuous (fun z : I × I => P.T z.1 z.2) →
    (∀ b : ℝ, b < 1 → ∃ a : I, b < (a : ℝ) ∧ (a : ℝ) < 1 ∧ P.T a a = a) →
    (∀ u, Fundamental P u → ∃ p, Converges P u p) →
    ∀ (G : S → S) (k : ℝ), 0 < k → k < 1 →
    (∀ p q x, 0 < x → P.F p q x ≤ P.F (G p) (G q) (k*x)) → ∃! p, G p = p := by sorry
end OMA.S_mo_284437

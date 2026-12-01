import Mathlib
/-! # Semistability of Frey curves: why no additive reduction?
https://mathoverflow.net/questions/472643
-/
namespace OMA.S_mo_472643

def frey (a b : ℤ) (p : ℕ) : WeierstrassCurve ℤ := ⟨0,b^p-a^p,0,-(a^p*b^p),0⟩

/-- Local minimality by the weight-4 and weight-12 invariant test: no scale
with positive valuation can divide out of the invariants of the equation.
The candidate new invariants have denominators prime to l. -/
def noDescent (W : WeierstrassCurve ℤ) (l : ℕ) : Prop :=
  ∀ m n r s d e : ℤ, ¬ (l : ℤ) ∣ n → ¬ (l : ℤ) ∣ d → ¬ (l : ℤ) ∣ e →
    d*n^4*W.c₄ = m^4*r → e*n^12*W.Δ = m^12*s → ¬ (l : ℤ) ∣ m

theorem main : ∀ (a b c : ℤ) (p l : ℕ), p.Prime → 5 ≤ p → l.Prime → l ≠ 2 →
  a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → IsCoprime b c → IsCoprime c a →
  a^p+b^p+c^p=0 → let W := frey a b p
  noDescent W l ∧ ((l : ℤ) ∣ W.Δ ↔ (l : ℤ) ∣ a*b*c) ∧
    ((l : ℤ) ∣ W.Δ → ¬ (l : ℤ) ∣ W.c₄) := by sorry
end OMA.S_mo_472643

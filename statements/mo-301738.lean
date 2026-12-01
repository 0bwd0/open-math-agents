import Mathlib

/-! # Proof of existence and uniqueness of solution to f(c)=0
https://mathoverflow.net/questions/301738 -/

namespace OMA.S_mo_301738
open Set Filter Topology

def Pos {n : ℕ} (c : Fin n → ℝ) : Prop := ∀ i, 0 < c i

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (f : (Fin n → ℝ) → Fin n → ℝ),
    (∀ c, Pos c → ∀ i j, ∃ d : ℝ,
      HasDerivAt (fun x => f (Function.update c j x) i) d (c j) ∧
      d ≠ 0 ∧ (0 < d ↔ i = j)) →
    (∀ c, Pos c → ∀ i, Tendsto (fun x => f (Function.update c i x) i) atTop atTop) →
    (∃ A : Fin n → ℝ, ∀ c, Pos c → ∀ i j, j ≠ i →
      Tendsto (fun x => f (Function.update c j x) i) atTop (𝓝 (A i))) →
    (∀ c, Pos c → ∀ t : ℝ, 0 < t → f (t • c) = f c) →
    ∃ c, Pos c ∧ ∀ i j, f c i = f c j := by sorry

end OMA.S_mo_301738

import Mathlib
/-! # Cesaro mean of products of converging matrices
https://mathoverflow.net/questions/192093 -/
namespace OMA.S_mo_192093
open Filter Topology
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
def Transition {d : ℕ} (A : Mat d) : Prop := (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1
noncomputable def prodM {d : ℕ} (T : ℕ → Mat d) : ℕ → Mat d
  | 0 => 1
  | n+1 => prodM T n * T n
/-- A common harmonic projection criterion: the transitions preserve P on the right,
while the complementary directions lie in the range of I-M. -/
theorem main : ∀ (d : ℕ) [NeZero d] (T : ℕ → Mat d) (M P B : Mat d),
    (∀ n, Transition (T n)) → Transition M →
    (∀ i j, Tendsto (fun n => T n i j) atTop (𝓝 (M i j))) →
    (∀ n, T n * P = P) → (1 - M) * B = 1 - P →
    ∀ i j, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, prodM T (n+1) i j) atTop (𝓝 (P i j)) := by sorry
end OMA.S_mo_192093

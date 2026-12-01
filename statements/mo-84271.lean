import Mathlib
/-! # Distribution of the sizes of conjugacy classes in the symmetric group
https://mathoverflow.net/questions/84271

For a uniformly sampled class its size escapes to infinity, whereas its size
as a proportion of the whole group converges to zero in probability. -/
namespace OMA.S_mo_84271
open Filter Topology
abbrev G (n : ℕ) := Equiv.Perm (Fin n)
abbrev C (n : ℕ) := ConjClasses (G n)
noncomputable def size {n : ℕ} (c : C n) := Nat.card c.carrier
noncomputable def freq {n : ℕ} (p : C n → Prop) : ℝ := (Nat.card {c // p c} : ℝ) / Nat.card (C n)
theorem main : (∀ K : ℕ, Tendsto (fun n => freq (n := n) (fun c => size c ≤ K)) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => freq (n := n) (fun c => ε * n.factorial ≤ (size c : ℝ))) atTop (𝓝 0)) := by sorry
end OMA.S_mo_84271

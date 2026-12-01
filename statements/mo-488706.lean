import Mathlib
/-! # Recurrence for permutations avoiding fixed points and consecutive values at adjacent positions
https://mathoverflow.net/questions/488706
-/
namespace OMA.S_mo_488706

def far {n : ℕ} (x y : Fin n) : Prop := 1 < Nat.dist x.val y.val

noncomputable def choices {n : ℕ} (p : ℕ) (s a : Finset (Fin n)) :=
  (s ∩ a).filter (fun x => x.val ≠ p)

noncomputable def neighbors {n : ℕ} (x : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (far x)

noncomputable def dp {n : ℕ} : ℕ → ℕ → Finset (Fin n) → Finset (Fin n) → ℕ
  | 0, _, _, _ => 1
  | k+1, p, s, a => ∑ x : choices p s a, dp k (p+1) (s.erase x.val) (neighbors x.val)

noncomputable def A (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      (∀ i, σ i ≠ i) ∧ (∀ i j : Fin n, j.val = i.val + 1 → far (σ i) (σ j)))).card

theorem main : ∀ n : ℕ, A n = dp (n := n) n 0 Finset.univ Finset.univ := by sorry

end OMA.S_mo_488706

import Mathlib
/-!
# A family of distinct similarity classes of 0–1 matrices
For every n, the diagonal matrices with k ones, for 0≤k≤n, are 0–1
matrices with traces k. As trace is invariant under similarity, they lie in
n+1 distinct adjoint orbits. Thus the number f(n) in the question is at
least n+1.
Source: https://mathoverflow.net/questions/347272
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_347272

noncomputable def D (n k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => if i.val < k then 1 else 0)

theorem main : ∀ n k l : ℕ, k ≤ n → l ≤ n →
  (∀ i j, D n k i j = 0 ∨ D n k i j = 1) ∧
  (D n k).trace = (k : ℂ) ∧
  (∀ X Y : Matrix (Fin n) (Fin n) ℂ, Y*X=1 →
    D n l = X*(D n k)*Y → k=l) := by sorry
end OMA.S_mo_347272
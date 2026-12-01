import Mathlib
/-! # Certain (pre) simplicial sets have torsion-free homology?
https://mathoverflow.net/questions/84395

Faces are nonempty lists of vertices in increasing order. A chain is specified by its
integer coefficients on the faces of the relevant dimension (other entries are ignored).
-/
namespace OMA.S_mo_84395
abbrev Face := List ℕ
abbrev Faces := List Face
def attach (K S : Faces) (v : ℕ) : Faces := K ++ [[v]] ++ S.map (· ++ [v])
def Subcomplex (S K : Faces) : Prop := S.Nodup ∧ (∀ s ∈ S, s ∈ K) ∧
  ∀ s ∈ S, 1 < s.length → ∀ i ∈ List.range s.length, s.eraseIdx i ∈ S
inductive Built : ℕ → Faces → Prop where
  | start : Built 1 [[0]]
  | step {k K S} : Built k K → Subcomplex S K → Built (k+1) (attach K S k)
abbrev Coeff := Face → ℤ
/-- Cofaces contributing with the specified parity of the deleted vertex index. -/
def incident (K : Faces) (n : ℕ) (s : Face) (p : ℕ) : Faces := K.filter fun t =>
  t.length == n+2 && (List.range t.length).any (fun i => i%2 == p && t.eraseIdx i == s)
/-- Coefficient of the oriented simplicial boundary at an n-simplex. -/
def bd (K : Faces) (n : ℕ) (c : Coeff) (s : Face) : ℤ :=
  ((incident K n s 0).map c).sum - ((incident K n s 1).map c).sum
theorem main : ∀ k K, Built k K → ∀ n (c : Coeff),
    (n = 0 ∨ ∀ s ∈ K, s.length = n → bd K (n-1) c s = 0) →
    ∀ m : ℕ, 0 < m → (∃ b : Coeff, ∀ s ∈ K, s.length = n+1 → bd K n b s = m * c s) →
    ∃ a : Coeff, ∀ s ∈ K, s.length = n+1 → bd K n a s = c s := by sorry
end OMA.S_mo_84395

import Mathlib
/-! # Create matrix containing values in [0,1] where sum of all diagonals and anti-diagonals is fixed
https://mathoverflow.net/questions/203588

A finite elimination algorithm over exact real arithmetic. Each inequality is a row
representing an affine function required to be nonnegative. For the first unknown,
branch on zero and on the roots of the nonconstant rows, then substitute recursively.
-/
namespace OMA.S_mo_203588
structure Row (m : ℕ) where
  c : ℝ
  v : Fin m → ℝ
noncomputable def val {m} (r : Row m) (x : Fin m → ℝ) := r.c + ∑ j, r.v j * x j
noncomputable def root {m} (s : Row (m+1)) : Row m :=
  ⟨-s.c / s.v 0, fun j => -s.v j.succ / s.v 0⟩
noncomputable def substRow {m} (s : Row m) (r : Row (m+1)) : Row m :=
  ⟨r.c + r.v 0 * s.c, fun j => r.v j.succ + r.v 0 * s.v j⟩
noncomputable def solve : (m : ℕ) → List (Row m) → List (Fin m → ℝ)
  | 0, rs => if rs.all (fun r => decide (0 ≤ r.c)) then [fun _ => 0] else []
  | m+1, rs => ((⟨0,fun _ => 0⟩ : Row m) :: rs.map root).flatMap fun s =>
      (solve m (rs.map (substRow s))).map fun y => Fin.cons (val s y) y
abbrev Cell (n : ℕ) := Fin (n*n)
def ij {n} (q : Cell n) : Fin n × Fin n := finProdFinEquiv.symm q
noncomputable def boxRows {n} (k : Cell n) : List (Row (n*n)) :=
  [⟨0,fun q => if q = k then 1 else 0⟩, ⟨1,fun q => if q = k then -1 else 0⟩]
noncomputable def eqRows {n} (w : Cell n → Bool) (t : ℝ) : List (Row (n*n)) :=
  [⟨-t,fun q => if w q then 1 else 0⟩, ⟨t,fun q => if w q then -1 else 0⟩]
noncomputable def rows (n : ℕ) (a b : Fin (2*n-1) → ℝ) :=
  (List.ofFn (boxRows (n := n))).flatten ++ eqRows (n := n) (fun _ => true) 1 ++
  (List.ofFn fun k : Fin (2*n-1) => eqRows (n := n) (fun q => decide ((ij q).1.val + (ij q).2.val = k.val)) (a k)).flatten ++
  (List.ofFn fun k : Fin (2*n-1) => eqRows (n := n) (fun q => decide ((ij q).1.val + (n-1-(ij q).2.val) = k.val)) (b k)).flatten

def Fits (n : ℕ) (a b : Fin (2*n-1) → ℝ) (x : Cell n → ℝ) : Prop :=
  (∀ q, 0 ≤ x q ∧ x q ≤ 1) ∧ (∑ q, x q) = 1 ∧
  (∀ k : Fin (2*n-1), (∑ q, if (ij q).1.val + (ij q).2.val = k.val then x q else 0) = a k) ∧
  (∀ k : Fin (2*n-1), (∑ q, if (ij q).1.val + (n-1-(ij q).2.val) = k.val then x q else 0) = b k)
theorem main : ∀ n : ℕ, 0 < n → ∀ a b : Fin (2*n-1) → ℝ,
    (∀ k, a k ∈ Set.Ioo 0 1 ∧ b k ∈ Set.Ioo 0 1) →
    (∀ x ∈ solve (n*n) (rows n a b), Fits n a b x) ∧
    ((solve (n*n) (rows n a b)).isEmpty = false ↔ ∃ x, Fits n a b x) := by sorry
end OMA.S_mo_203588

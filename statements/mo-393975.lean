import Mathlib

/-! # Fundamental weights for PGL_n(C)
https://mathoverflow.net/questions/393975

In fundamental-weight coordinates the dominant root-lattice weights are the
nonnegative tuples whose weighted sum is divisible by n. Enumerate the box
[0,n] in every coordinate and discard zero, nonsolutions, and tuples above a
smaller nonzero solution. The result is the least generating set.
-/
namespace OMA.S_mo_393975

abbrev Weight (n : ℕ) := Fin (n-1) → ℕ

def degree {n : ℕ} (x : Weight n) := ∑ i, (i.val+1) * x i

def box (n : ℕ) : Finset (Weight n) := Fintype.piFinset (fun _ => Finset.range (n+1))

def generators (n : ℕ) : Finset (Weight n) :=
  (box n).filter (fun x => x ≠ 0 ∧ n ∣ degree x ∧
    ∀ y ∈ box n, (∀ i, y i ≤ x i) → y ≠ x → n ∣ degree y → y = 0)

theorem main : ∀ n : ℕ, 2 ≤ n →
    (∀ x : Weight n, x ∈ AddSubmonoid.closure (generators n : Set (Weight n)) ↔ n ∣ degree x) ∧
    (∀ S : Set (Weight n), (∀ x, x ∈ AddSubmonoid.closure S ↔ n ∣ degree x) →
      (generators n : Set (Weight n)) ⊆ S) := by sorry

end OMA.S_mo_393975

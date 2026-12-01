import Mathlib

/-! # Does the Plücker embedding topology agree with the quotient topology?
https://mathoverflow.net/questions/368169
-/
namespace OMA.S_mo_368169

/-- Polynomial functions in the coordinate projections. -/
inductive Poly {F ι : Type} [Field F] : ((ι → F) → F) → Prop
  | const (c : F) : Poly (fun _ => c)
  | var (i : ι) : Poly (fun x => x i)
  | add {p q} : Poly p → Poly q → Poly (fun x => p x + q x)
  | mul {p q} : Poly p → Poly q → Poly (fun x => p x * q x)

abbrev Frame (F : Type) (n k : ℕ) := Matrix (Fin n) (Fin k) F
abbrev Idx (n k : ℕ) := Fin k → Fin n

def coords {F n k} (A : Frame F n k) (i : Fin n × Fin k) := A i.1 i.2

/-- Ordered maximal minors (repetition gives zero, permutation only changes sign). -/
noncomputable def pl {F n k} [Field F] (A : Frame F n k) (I : Idx n k) := (A.submatrix I id).det

def Full {F n k} [Field F] (A : Frame F n k) := ∃ I, pl A I ≠ 0

noncomputable def chart {F n k} [Field F] (A : Frame F n k) (I J : Idx n k) := pl A J / pl A I

/-- Compare openness for an orbit-invariant subset of the full-rank locus.
On the left use affine principal-open neighborhoods in matrix space; on the right
use principal-open neighborhoods in the standard affine charts of projective space. -/
theorem main : ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F] (n k : ℕ),
    0 < k → k ≤ n → ∀ U : Set (Frame F n k), U ⊆ Full →
    (∀ A : Frame F n k, Full A → ∀ X : Matrix (Fin k) (Fin k) F, X.det ≠ 0 →
      (A * X ∈ U ↔ A ∈ U)) →
    ( (∀ A ∈ U, ∃ p, Poly p ∧ p (coords A) ≠ 0 ∧
        ∀ B, Full B → p (coords B) ≠ 0 → B ∈ U) ↔
      (∀ A ∈ U, ∃ I p, pl A I ≠ 0 ∧ Poly p ∧ p (chart A I) ≠ 0 ∧
        ∀ B, pl B I ≠ 0 → p (chart B I) ≠ 0 → B ∈ U) ) := by sorry

end OMA.S_mo_368169

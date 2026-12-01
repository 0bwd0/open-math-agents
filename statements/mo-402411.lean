import Mathlib
/-! # A Variant of the Malfatti Problem — optimal triangular sheets for disks
https://mathoverflow.net/questions/402411
-/
namespace OMA.S_mo_402411
structure Disk where
  x : ℝ
  y : ℝ
  r : ℝ
  pos : 0 < r

/-- Sheet with base endpoints (-b,0),(b,0) and apex (t,h). The three signed distances to its supporting lines must be at least the radius. -/
def Fits (b t h : ℝ) (d : Disk) : Prop :=
  d.r ≤ d.y ∧ d.r * Real.sqrt (h^2 + (b+t)^2) ≤ h*(b+d.x) - (b+t)*d.y ∧
  d.r * Real.sqrt (h^2 + (b-t)^2) ≤ h*(b-d.x) - (b-t)*d.y

def Apart (a b : Disk) : Prop := (a.r+b.r)^2 ≤ (a.x-b.x)^2+(a.y-b.y)^2

def Packing {n : ℕ} (b t h : ℝ) (p : Fin n → Disk) : Prop :=
  (∀ i, Fits b t h (p i)) ∧ ∀ i j, i ≠ j → Apart (p i) (p j)

def Greedy {n : ℕ} (b t h : ℝ) (p : Fin n → Disk) : Prop :=
  Packing b t h p ∧ ∀ i d, Fits b t h d → (∀ j < i, Apart d (p j)) → d.r ≤ (p i).r

/-- The further conjecture: for each disk count a greedy packing of an equilateral sheet attains the best fraction among all triangular sheets. Normalize the equilateral height to three by similarity; the common disk area factor π cancels. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ p : Fin n → Disk,
    Greedy (Real.sqrt 3) 0 3 p ∧ ∀ b t h : ℝ, 0 < b → 0 < h → ∀ q : Fin n → Disk,
    Packing b t h q → (∑ i, (q i).r^2)/(b*h) ≤ (∑ i, (p i).r^2)/(Real.sqrt 3 * 3) := by sorry
end OMA.S_mo_402411

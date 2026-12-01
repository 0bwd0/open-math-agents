import Mathlib
/-! # A228803: Denominators of rational numbers having continued fraction consisting entirely of 1s and 2s
https://oeis.org/A228803
-/
namespace OMA.S_oeis_a228803

def tail : List ℕ → ℚ
  | [] => 0
  | a :: s => 1 / ((a : ℚ) + tail s)

def digits (s : List ℕ) : Prop := ∀ a ∈ s, a = 1 ∨ a = 2

/-- All candidate reduced pairs through depth k, including the empty tail. -/
def candidates : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0,1)}
  | k+1 => insert (0,1) (((candidates k).image (fun x => (x.2,x.1+x.2))) ∪ ((candidates k).image (fun x => (x.2,x.1+x.2*2))))

/-- Finite membership test for the sequence. -/
def occurs (n : ℕ) : Bool := decide (n ∈ (candidates n).image Prod.snd)

theorem main : ∀ n : ℕ, occurs n = true ↔ ∃ (d : ℕ) (s : List ℕ), (d = 1 ∨ d = 2) ∧ digits s ∧ ((d : ℚ) + tail s).den = n := by sorry
end OMA.S_oeis_a228803

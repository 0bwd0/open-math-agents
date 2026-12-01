import Mathlib
/-! # Critical set of a self similar structure
https://mathoverflow.net/questions/231625 -/
namespace OMA.S_mo_231625

def prepend {A : Type} (i : A) (s : ℕ → A) : ℕ → A
| 0 => i
| n+1 => s n

def cell {K A : Type} (F : A → K → K) (w : List A) : Set K := Set.range (fun x => w.foldr F x)

theorem main : ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K) (_ : Nontrivial K)
    (m : ℕ) (_ : 2 ≤ m) (F : Fin m → K → K) (π : (ℕ → Fin m) → K),
    Continuous π ∧ Function.Surjective π ∧
    (∀ i, Continuous (F i) ∧ Function.Injective (F i) ∧ ∃! x, F i x = x) ∧
    (∀ i s, π (prepend i s) = F i (π s)) ∧
    (∀ w : List (Fin m), ∃ x ∈ cell F w, ∀ v, v.length = w.length → x ∈ cell F v → v = w) ∧
    ∃ i j : Fin m, i ≠ j ∧ ∃ x, F i x = x ∧ x ∈ Set.range (F j) := by sorry
end OMA.S_mo_231625

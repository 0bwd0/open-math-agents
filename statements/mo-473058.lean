import Mathlib

/-! Chaotic dynamics of maps on the unit square that are not triangular.
https://mathoverflow.net/questions/473058

The swapped tent map has a two-piece horseshoe and does not agree with a triangular map on any open rectangle.
-/
namespace OMA.S_mo_473058

def tent (t : ℝ) : ℝ := min (2 * t) (2 * (1 - t))

def square : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

def swapTent (p : ℝ × ℝ) : ℝ × ℝ := (tent p.2, tent p.1)

def J₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)

def J₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 1

theorem main :
    ContinuousOn swapTent square ∧
      Set.MapsTo swapTent square square ∧
      IsCompact J₁ ∧ IsCompact J₂ ∧
      (interior J₁).Nonempty ∧ (interior J₂).Nonempty ∧
      Disjoint (interior J₁) (interior J₂) ∧
      J₁ ∪ J₂ ⊆ (swapTent '' J₁) ∩ (swapTent '' J₂) ∧
      (∀ a b c d : ℝ, a < b → c < d →
        ¬ ∃ f : ℝ → ℝ,
          ∀ p ∈ Set.Ioo a b ×ˢ Set.Ioo c d,
            (swapTent p).1 = f p.1) := by
  sorry
end OMA.S_mo_473058

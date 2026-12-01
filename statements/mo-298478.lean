import Mathlib

/-! # Is the Banach space C(K) a 1-Lipschitz comp-extensor?
https://mathoverflow.net/questions/298478
-/
namespace OMA.S_mo_298478

theorem main : ∀ (K : Type*) [MetricSpace K] [CompactSpace K]
    (A : Set C(K, ℝ)), IsCompact A → ∀ (f : A → A) (L : NNReal), LipschitzWith L f →
    ∃ F : C(K, ℝ) → C(K, ℝ), LipschitzWith L F ∧ ∀ a : A, F a = (f a : C(K, ℝ)) := by sorry

end OMA.S_mo_298478

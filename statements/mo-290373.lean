import Mathlib

namespace OMA.S_mo_290373

/-- https://mathoverflow.net/questions/290373
On a finite counting-measure space, if the overlap ∑ min(|f|,|g|) is at
most δ times ∑(|f|+|g|), then the desired reverse L¹ triangle inequality
holds with c=1−2δ, positive for δ<1/2. This is a direct sufficient
condition and does not require L² normalization. -/
theorem main : ∀ (n : ℕ) (f g : Fin n → ℝ) (δ : ℝ) (hδ : δ < 1/2) (h : (∑ i, min |f i| |g i|) ≤ δ * (∑ i, (|f i| + |g i|))),
    (0 < 1-2*δ) ∧
      (1-2*δ) * (∑ i, (|f i| + |g i|)) ≤ ∑ i, |f i + g i| := by
  sorry

end OMA.S_mo_290373

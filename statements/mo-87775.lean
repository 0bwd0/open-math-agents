import Mathlib

/-!
# Intersections of General positions of system of linear subspaces
[Source](https://mathoverflow.net/questions/87775)
-/

namespace OMA.S_mo_87775

theorem main :
    ∀ (k V : Type*) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (r n : ℕ) (m : Fin n → ℕ),
      0 < n →
      Module.finrank k V = r + 1 →
      (∀ i, m i ≤ r + 1) →
      (∑ i, m i = (n - 1) * r + n) →
      IsLeast
        {p : ℕ | ∃ (W : Fin n → Submodule k V),
          (∀ i, Module.finrank k (W i) = m i) ∧
          Module.finrank k (⨅ i, W i : Submodule k V) < p + 1}
        1 := by
  sorry

end OMA.S_mo_87775

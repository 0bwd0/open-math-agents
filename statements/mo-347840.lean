import Mathlib

/-! # When is the exponential of a map proper?
Source: https://mathoverflow.net/questions/347840

Continuous maps admitting a continuous section give a class beyond the discrete case.
For locally compact Hausdorff domains the compact-open mapping spaces are exponentials. -/
namespace OMA.S_mo_347840

theorem main : ∀ (A B X : Type*) [TopologicalSpace A] [TopologicalSpace B]
    [LocallyCompactSpace A] [T2Space A] [LocallyCompactSpace B] [T2Space B]
    [TopologicalSpace X] [T2Space X] (f : C(A, B)),
    (∃ s : C(B, A), Function.RightInverse s f) →
    IsProperMap (fun g : C(B, X) => g.comp f) := by
  sorry

end OMA.S_mo_347840

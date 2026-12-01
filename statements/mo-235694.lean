import Mathlib

/-!
# LCH topologies on Groups that are not group topologies
[Source](https://mathoverflow.net/questions/235694)
-/

namespace OMA.S_mo_235694

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      LocallyCompactSpace G ∧ T2Space G ∧
      (∀ a : G, Continuous (fun x => a * x)) ∧
      (∃ b : G, ¬ Continuous (fun x => x * b)) ∧
      ¬ Continuous (fun x : G => x⁻¹) := by
  sorry

end OMA.S_mo_235694

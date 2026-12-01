import Mathlib

/-!
# Conditions replacing compactness
[Source](https://mathoverflow.net/questions/406065)
-/

namespace OMA.S_mo_406065

theorem main :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (C : Set X), C.Nonempty → IsClosed C → Convex ℝ C →
      (IsCompact (toWeakSpace ℝ X '' C) ↔
        ∀ (T : C → C), Continuous T →
          ∀ (𝒞 : Set (Set X)), 𝒞.Nonempty → IsChain (· ⊆ ·) 𝒞 →
            (∀ K ∈ 𝒞, K ⊆ C ∧ K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧
              ∀ x : C, (x : X) ∈ K → (T x : X) ∈ K) →
            (⋂₀ 𝒞).Nonempty) := by
  sorry

end OMA.S_mo_406065

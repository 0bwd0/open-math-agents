import Mathlib

/-!
https://mathoverflow.net/questions/311307

Rényi's characterization of strong mixing asks whether checking return correlations
for each measurable set against itself suffices. On a probability space, Strong
checks the usual two-set limit and Diagonal checks the one-set limit. The preimage
under the nth iterate represents the inverse image used in both definitions.
The question recalls an operator proof and asks for a different argument.
No answer giving that argument was posted on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_311307

open Filter MeasureTheory Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def Strong (T : X → X) : Prop := ∀ (A B : Set X), MeasurableSet A → MeasurableSet B →
  Tendsto (fun n : ℕ => μ.real (A ∩ (T^[n]) ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B))

def Diagonal (T : X → X) : Prop := ∀ A : Set X, MeasurableSet A →
  Tendsto (fun n : ℕ => μ.real (A ∩ (T^[n]) ⁻¹' A)) atTop (𝓝 (μ.real A ^ 2))

theorem main : ∀ [IsProbabilityMeasure μ] (T : X → X), MeasurePreserving T μ μ → (Strong μ T ↔ Diagonal μ T) := by
  sorry

end OMA.S_mo_311307

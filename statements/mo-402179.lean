import Mathlib

namespace OMA.S_mo_402179

abbrev L := RatFunc ℂ

noncomputable def f : L := RatFunc.X * (RatFunc.X - 1) ^ 2
noncomputable def g : L := RatFunc.X ^ 2 * (RatFunc.X - 1)
noncomputable def K₁ : IntermediateField ℂ L := IntermediateField.adjoin ℂ {f}
noncomputable def K₂ : IntermediateField ℂ L := IntermediateField.adjoin ℂ {g}

/--
https://mathoverflow.net/questions/402179

Does the question's explicit pair of subfields of the complex rational
function field admit a simultaneous finite Galois closure? The two base
fields are generated over ℂ by X times (X - 1) squared and by X squared
times (X - 1), respectively. An extension field is required to be finite
over ℂ(X). Each of the two induced extensions must be Galois.

This question had no answer on MathOverflow when formalized.
Credit: @mjkang-estrella
-/
theorem main : ∃ (E : Type) (fieldE : Field E),
    letI := fieldE
    ∃ extension : Algebra L E,
      letI := extension
      FiniteDimensional L E ∧ IsGalois K₁ E ∧ IsGalois K₂ E := by
  sorry

end OMA.S_mo_402179

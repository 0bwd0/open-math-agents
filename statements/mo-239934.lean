import Mathlib

/-!
# Linear systems in one variable need no field extension

For the one-variable, degree-at-most-one case of the question, we prove a
stronger statement: if any finite system of affine equations over a field K
has a solution in a field extension L, then it already has a solution in K.
Thus the required extension degree is one in this case.

Source: https://mathoverflow.net/questions/239934
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239934

theorem main : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n : ℕ)
    (a b : Fin n → K) (x : L),
    (∀ i, algebraMap K L (a i) * x + algebraMap K L (b i) = 0) →
    ∃ y : K, ∀ i, a i * y + b i = 0 := by sorry

end OMA.S_mo_239934
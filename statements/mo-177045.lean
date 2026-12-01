import Mathlib

/-!
# A vanishing pattern inherited by larger column sets

If a selected set of columns is linearly dependent, every maximal minor of
any larger column set containing it vanishes. This proves one general
restriction on the patterns in the question; the equivalence between column
dependence and vanishing of the smaller maximal minors is not formalized.

Source: https://mathoverflow.net/questions/177045
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_177045

theorem main : ∀ (m l k : ℕ) (A : Matrix (Fin m) (Fin l) ℂ) (h : Fin k → Fin l),
  Function.Injective h →
  ¬ LinearIndependent ℂ (fun j : Fin k => fun i : Fin m => A i (h j)) →
  ∀ r : Fin l → Fin m, Matrix.det (A.submatrix r id) = 0 := by sorry

end OMA.S_mo_177045
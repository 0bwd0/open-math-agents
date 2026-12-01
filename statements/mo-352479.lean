import Mathlib

/-! # Positive definite kernels on categories
https://mathoverflow.net/questions/352479

A construction for locally finite categories: count the arrows into each object
from each member of a finite family of probes, and add a delta term to the
inner product of the count vectors.
-/
namespace OMA.S_mo_352479
open CategoryTheory
open scoped Classical

noncomputable def homKernel {C : Type*} [Category C] [∀ A B : C, Fintype (A ⟶ B)]
    {ι : Type*} [Fintype ι] (P : ι → C) (A B : C) : ℝ :=
  (if A = B then 1 else 0) +
    ∑ i, (Fintype.card (P i ⟶ A) : ℝ) * (Fintype.card (P i ⟶ B) : ℝ)

theorem main : ∀ (C : Type*) [Category C] [∀ A B : C, Fintype (A ⟶ B)]
    (ι : Type*) [Fintype ι] (P : ι → C) (s : Finset C),
    Matrix.PosDef (fun A B : s => homKernel P A.val B.val) := by sorry

end OMA.S_mo_352479

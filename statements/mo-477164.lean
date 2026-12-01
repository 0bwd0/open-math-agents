import Mathlib

/-! # Splitting in additive categories
https://mathoverflow.net/questions/477164
-/
namespace OMA.S_mo_477164
open CategoryTheory CategoryTheory.Limits

theorem main : ∀ {A : Type*} [Category A] [Preadditive A] [HasBinaryBiproducts A]
    {B C : A} (i : B ⟶ C), i ≠ 0 →
    (IsSplitMono i ↔ ∃ t : C ⟶ B, IsIso (i ≫ t)) ∧
    (∀ (t : C ⟶ B) [IsIso (i ≫ t)] [HasKernel t],
      ∃ e : B ⊞ kernel t ≅ C, i ≫ e.inv = biprod.inl) := by sorry
end OMA.S_mo_477164

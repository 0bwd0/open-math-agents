import OMAStatements.S_mo_325004
import Mathlib
open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_325004.main := by
  intro k _ X Y Z _ _ _ _ _ p q _ _ _ _ _ _ f g h hf hfin
  have : IsSeparated (g ≫ q) := h ▸ inferInstanceAs (IsSeparated p)
  have : IsSeparated g := IsSeparated.of_comp g q
  have : IsProper f := IsProper.of_comp f g
  have hc : IsClopen (Set.range f) := ⟨f.isClosedMap.isClosed_range, f.isOpenEmbedding.isOpen_range⟩
  have : Surjective f := ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty f))⟩
  exact Flat.isIso_of_surjective_of_mono f

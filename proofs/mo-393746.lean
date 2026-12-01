import OMAStatements.S_mo_393746
import Mathlib

open OMA.S_mo_393746

theorem OMA.solution : type_of% @OMA.S_mo_393746.main := by
  intro R I _ _ _ _ M N _ _ _ _ S T _ _ h nat sur kill y
  choose J a ha using kill
  choose u hu using fun i => sur i (y.val i)
  let x := fun i => S.tr (a i) (u (J i))
  have stable (i k : I) (b : J i ≤ k) : S.tr ((a i).trans b) (u k) = x i := by
    have hz : h (J i) (S.tr b (u k) - u (J i)) = 0 := by
      rw [map_sub, nat, hu, hu, y.property, sub_self]
    have he := ha i _ hz
    rw [map_sub, sub_eq_zero] at he
    exact (S.trans_apply (a i) b _).symm.trans he
  refine ⟨⟨x, ?_⟩, ?_⟩
  · intro i j c
    obtain ⟨k, bi, bj⟩ := exists_ge_ge (J i) (J j)
    rw [← stable j k bj, ← stable i k bi, S.trans_apply]
  · apply Subtype.ext
    funext i
    change h i (S.tr (a i) (u (J i))) = y.val i
    rw [nat, hu, y.property]

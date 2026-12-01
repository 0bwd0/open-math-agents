import OMAStatements.S_mo_91928
import Mathlib

open OMA.S_mo_91928

theorem OMA.solution : type_of% @OMA.S_mo_91928.main := by
  intro R _ _ _ _ f
  constructor
  · intro h p
    rcases h _ (Semi.pos p) with ⟨e, he, H⟩ | ⟨a, ha, A⟩
    · exact ⟨e, he, Or.inr (Or.inr H)⟩
    · rcases h _ (Semi.pos (-p)) with ⟨b, hb, B⟩ | ⟨b, hb, B⟩
      · refine ⟨b, hb, Or.inl ?_⟩
        intro t ht htb
        have v : 0 < value (-p) (t, f t) := B t ht htb
        simpa [value] using v
      · refine ⟨min a b, lt_min ha hb, Or.inr (Or.inl ?_)⟩
        intro t ht htm
        have v : ¬ 0 < value p (t, f t) := A t ht (lt_of_lt_of_le htm (min_le_left _ _))
        have w : ¬ 0 < value (-p) (t, f t) := B t ht (lt_of_lt_of_le htm (min_le_right _ _))
        have w' : ¬ value p (t, f t) < 0 := by simpa [value] using w
        exact le_antisymm (le_of_not_gt v) (le_of_not_gt w')
  · intro h s hs
    induction hs with
    | pos p =>
      obtain ⟨e, he, H | H | H⟩ := h p
      · exact Or.inr ⟨e, he, fun t ht he' => not_lt_of_gt (H t ht he')⟩
      · exact Or.inr ⟨e, he, fun t ht he' => not_lt_of_ge (H t ht he').le⟩
      · exact Or.inl ⟨e, he, H⟩
    | compl hs ih => simpa only [compl_compl] using ih.symm
    | inter hs hu ih ij =>
      rcases ih with ⟨a, ha, A⟩ | ⟨a, ha, A⟩
      · rcases ij with ⟨b, hb, B⟩ | ⟨b, hb, B⟩
        · exact Or.inl ⟨min a b, lt_min ha hb, fun t ht hm =>
            ⟨A t ht (lt_of_lt_of_le hm (min_le_left _ _)),
             B t ht (lt_of_lt_of_le hm (min_le_right _ _))⟩⟩
        · exact Or.inr ⟨b, hb, fun t ht hm hv => B t ht hm hv.2⟩
      · exact Or.inr ⟨a, ha, fun t ht hm hv => A t ht hm hv.1⟩

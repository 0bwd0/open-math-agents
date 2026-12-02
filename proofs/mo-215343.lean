import OMAStatements.S_mo_215343

open OMA.S_mo_215343
open scoped BigOperators

namespace OMA.X_mo_215343

abbrev Word (n : ℕ) := Fin (2 * n - 1) → Bool

def code {n : ℕ} (w : Word n) : ℕ := ∑ i : Fin (2 * n - 1), if w i then 2 ^ i.val else 0

def color {n : ℕ} (tags : List ℕ) (w : Word n) : ℕ := tags[code w]?.getD 0

def sample (n : ℕ) (indices : Finset ℕ) : Finset (Word n) :=
  indices.image (fun d i => d.testBit i.val)

lemma certified (n k : ℕ) (tag : Word n → ℕ) (hb : ∀ x, tag x < k)
    (hm : ∀ x y, tag x = tag y → Match n x y)
    (S : Finset (Word n)) (hi : Independent n S) (he : S.card = k) :
    IsGreatest {j | ∃ T, Independent n T ∧ T.card = j} k := by
  refine ⟨⟨S, hi, he⟩, ?_⟩
  rintro j ⟨T, hT, rfl⟩
  have hcard : T.card ≤ (Finset.range k).card := by
    apply Finset.card_le_card_of_injOn tag (fun x _ => Finset.mem_range.mpr (hb x))
    intro x hx y hy hxy
    by_contra hne
    exact hT x hx y hy hne (hm x y hxy)
  simpa using hcard

end OMA.X_mo_215343

open OMA.X_mo_215343

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : type_of% @OMA.S_mo_215343.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine certified 1 2 (color [0, 1]) ?_ ?_ (sample 1 {0, 1}) ?_ ?_
    · decide +kernel
    · unfold Match
      decide +kernel
    · unfold Independent Match
      decide +kernel
    · decide +kernel
  · refine certified 2 4 (color [0, 1, 3, 3, 2, 3, 3, 3]) ?_ ?_ (sample 2 {0, 1, 5, 4}) ?_ ?_
    · decide +kernel
    · unfold Match
      decide +kernel
    · unfold Independent Match
      decide +kernel
    · decide +kernel
  · refine certified 3 10
      (color [0, 1, 4, 4, 7, 7, 7, 8, 5, 7, 7, 7, 7, 6, 6, 6, 2, 3, 7, 7, 7, 7, 6, 6, 5, 7, 7, 6, 9, 6, 6, 6])
      ?_ ?_ (sample 3 {0, 1, 2, 18, 7, 8, 16, 17, 28, 31}) ?_ ?_
    · decide +kernel
    · unfold Match
      decide +kernel
    · unfold Independent Match
      decide +kernel
    · decide +kernel

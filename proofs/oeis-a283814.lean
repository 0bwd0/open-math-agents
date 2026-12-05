import OMAStatements.S_oeis_a283814
import Mathlib

namespace OMA.Aux283814

theorem primes : (List.range 300).filter OMA.S_oeis_a283814.isP =
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
      89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
      181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
      281, 283, 293] := by
  decide +kernel

theorem flat : ((List.range' 1 12).flatMap fun n =>
    ((OMA.S_oeis_a283814.tbl.filter fun x => x.2 == n).map Prod.fst)) =
    [1, 2, 3, 4, 8, 5, 6, 11, 7, 9, 10, 18, 12, 13, 14, 15, 16, 17, 19, 20] := by
  simp only [OMA.S_oeis_a283814.tbl, OMA.S_oeis_a283814.ways, OMA.S_oeis_a283814.pr, primes]
  decide +kernel

end OMA.Aux283814

theorem OMA.solution : type_of% @OMA.S_oeis_a283814.main := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk1, hk2⟩ := hk
  simp only [OMA.S_oeis_a283814.a, OMA.Aux283814.flat]
  interval_cases k <;> rfl

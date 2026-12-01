import Mathlib

/-! # A differential equation and recurrence related to P-partitions
https://mathoverflow.net/questions/476259

Binary words are stored newest bit first. Each run of true bits in chronological
order contributes its starting position times X (positions start at one).
-/
namespace OMA.S_mo_476259

open Polynomial

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (List.cons false) ++ (words n).map (List.cons true)

noncomputable def weight : List Bool → Polynomial ℤ
  | [] => 1
  | false :: s => weight s
  | true :: s => if s.head? = some true then weight s else
      ((s.length + 1 : ℕ) : Polynomial ℤ) * X * weight s

theorem main : ∀ G : ℕ → Polynomial ℤ, G 0 = 1 → G 1 = 1 →
    (∀ n : ℕ, G (n+2) - 2 * G (n+1) + (1 - ((n+1 : ℕ) : Polynomial ℤ) * X) * G n = 0) →
    ∀ n, G (n+1) = ((words n).map weight).sum := by sorry

end OMA.S_mo_476259

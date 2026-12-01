import Mathlib

/-! # Calculating presentations for the normal subgroup of a semidirect product
https://mathoverflow.net/questions/20814

Oracle algorithm, in the greater generality of an arbitrary decidable subgroup.
Enumerate signed words, keeping those accepted by the subgroup test. Enumerate
triples of retained words and emit a triangular relator if the ambient word
problem test accepts the product of the first two times the inverse of the third.
-/
namespace OMA.S_mo_20814

abbrev Word (n : ℕ) := List (Fin n × Bool)

def inverseWord {n : ℕ} (u : Word n) : Word n :=
  (u.map (fun p => (p.1, !p.2))).reverse

abbrev Gen {n : ℕ} (inside : Word n → Bool) := {w : Word n // inside w = true}

def triangular {n : ℕ} (inside trivial : Word n → Bool) : Set (FreeGroup (Gen inside)) :=
  {r | ∃ a b c : Gen inside,
    trivial (a.val ++ b.val ++ inverseWord c.val) = true ∧
    r = FreeGroup.of a * FreeGroup.of b * (FreeGroup.of c)⁻¹}

abbrev Ambient {n : ℕ} (R : Finset (FreeGroup (Fin n))) := PresentedGroup (R : Set (FreeGroup (Fin n)))

def value {n : ℕ} (R : Finset (FreeGroup (Fin n))) (w : Word n) : Ambient R :=
  PresentedGroup.mk (R : Set (FreeGroup (Fin n))) (FreeGroup.mk w)

theorem main : ∀ (n : ℕ) (R : Finset (FreeGroup (Fin n))) (N : Subgroup (Ambient R))
    (inside trivial : Word n → Bool),
    (∀ w, inside w = true ↔ value R w ∈ N) →
    (∀ w, trivial w = true ↔ value R w = 1) →
    ∃ e : PresentedGroup (triangular inside trivial) ≃* N,
      ∀ a : Gen inside, (e (PresentedGroup.of a)).val = value R a.val := by sorry

end OMA.S_mo_20814

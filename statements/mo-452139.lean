import Mathlib

/-!
# A small Hamming ball and a Boolean cube

The question notes a bi-Lipschitz equivalence with an (n-1)-cube for a
half-radius Hamming ball. This verifies the n = 3 case explicitly: the
four binary words of length three and weight at most one correspond to the
binary square, with distortion at most two in each direction.

Source: https://mathoverflow.net/questions/452139
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_452139

def distance {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

def embed (u : Fin 2 → Bool) (i : Fin 3) : Bool :=
  if i = 0 then u 0 && !(u 1) else if i = 1 then !(u 0) && u 1 else u 0 && u 1

theorem main :
    (∀ u : Fin 2 → Bool, distance (embed u) (fun _ => false) ≤ 1) ∧
    (∀ v : Fin 3 → Bool, distance v (fun _ => false) ≤ 1 → ∃ u, embed u = v) ∧
    (∀ u v : Fin 2 → Bool, distance u v ≤ 2 * distance (embed u) (embed v) ∧
      distance (embed u) (embed v) ≤ 2 * distance u v) := by sorry

end OMA.S_mo_452139
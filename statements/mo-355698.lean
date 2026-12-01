import Mathlib

/-! # On the number of connected functional digraphs recoverable from the preimage set size structure
https://mathoverflow.net/questions/355698
-/
namespace OMA.S_mo_355698

def sigma {n : ℕ} (f : Fin n → Fin n) (i j : Fin n) : ℕ :=
  (Finset.univ.filter (fun x => f^[j.val + 1] x = i)).card

def Connected {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ x y, ∃ a b : ℕ, f^[a] x = f^[b] y

def Isomorphic {n : ℕ} (f g : Fin n → Fin n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ x, e (f x) = g (e x)

/-- One Sigma class with two nonisomorphic connected members having cycles of the same length (one). -/
theorem main : ∃ n : ℕ, 0 < n ∧ ∃ f g : Fin n → Fin n,
    sigma f = sigma g ∧ Connected f ∧ Connected g ∧
    (∃ x, f x = x) ∧ (∃ x, g x = x) ∧ ¬ Isomorphic f g := by sorry

end OMA.S_mo_355698

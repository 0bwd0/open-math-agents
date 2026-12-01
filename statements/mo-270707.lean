import Mathlib

/-!
# One-wise independence cannot yield uniform anti-concentration
MathOverflow question 270707 asks how much independence is needed for a
small-ball bound. For D=2 and any n>0, take a uniform sample from the
two-element space and set all n coordinates equal to that sample. Each
coordinate has the required uniform marginal (one-wise independence), but
exactly one of the two outcomes gives S=n=nD/2. Thus the small-ball
probability at radius zero is 1/2 for every n. Independence of larger sets
is not claimed.

Source: https://mathoverflow.net/questions/270707
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_270707

theorem main : ∀ (n : ℕ) (hn : 0 < n),
    ((Finset.univ : Finset (Fin 2)).filter
      (fun w => (∑ _i : Fin n, w.val) = n)).card = 1 := by sorry

end OMA.S_mo_270707

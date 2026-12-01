import Mathlib

/-!
Source: https://mathoverflow.net/questions/231681
Formalization: AI-generated with Codex, submitted by @Genbox.

For N = 4, there are 4 degree-one and 16 degree-two weight-zero monomials. A variable indexed by i encodes matrix position (i/4,i mod 4); degree-two monomials are represented by ordered pairs i ≤ j. The general Hilbert series is not claimed.
-/
namespace OMA.S_mo_231681

theorem main :
    let wt := fun (i : Fin 16) (k : Fin 4) =>
      (if i.val / 4 = k.val then (1 : ℤ) else 0) - (if i.val % 4 = k.val then 1 else 0)
    ((Finset.univ : Finset (Fin 16)).filter (fun i => ∀ k : Fin 4, wt i k = 0)).card = 4 ∧
    ((Finset.univ : Finset (Fin 16 × Fin 16)).filter (fun ij =>
      ij.1 ≤ ij.2 ∧ ∀ k : Fin 4, wt ij.1 k + wt ij.2 k = 0)).card = 16 := by sorry

end OMA.S_mo_231681
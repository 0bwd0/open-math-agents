import Mathlib

/-!
# Closed subgroup of $\mathrm{GL}_2(\mathbb Z_\ell)$ whose reduction contains $\mathrm{SL}_2(\mathbb F_\ell)$
[Source](https://mathoverflow.net/questions/255902)
-/

namespace OMA.S_mo_255902

open Matrix

/-- The reduction homomorphism $\mathrm{GL}_2(\mathbb Z/\ell^n\mathbb Z) \to \mathrm{GL}_2(\mathbb Z/\ell^{n-1}\mathbb Z)$. -/
def redGL (ℓ n : ℕ) :
    GeneralLinearGroup (Fin 2) (ZMod (ℓ ^ n)) →*
      GeneralLinearGroup (Fin 2) (ZMod (ℓ ^ (n - 1))) :=
  GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow ℓ (Nat.sub_le n 1)) (ZMod (ℓ ^ (n - 1))))

/-- The reduction homomorphism $\mathrm{SL}_2(\mathbb Z/\ell^n\mathbb Z) \to \mathrm{SL}_2(\mathbb Z/\ell^{n-1}\mathbb Z)$. -/
def redSL (ℓ n : ℕ) :
    SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ n)) →*
      SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ (n - 1))) :=
  SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow ℓ (Nat.sub_le n 1)) (ZMod (ℓ ^ (n - 1))))

theorem main :
    ∀ (ℓ n : ℕ), ℓ.Prime → 3 < ℓ → 1 < n →
    ∀ (G : Subgroup (GeneralLinearGroup (Fin 2) (ZMod (ℓ ^ n)))),
      (∀ y : SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ (n - 1))),
        SpecialLinearGroup.toGL y ∈ G.map (redGL ℓ n)) →
      (∀ x : SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ n)),
        redSL ℓ n x = 1 → SpecialLinearGroup.toGL x ∈ G) →
      (∀ y : SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ (n - 1))),
        ∃ x : SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ n)),
          SpecialLinearGroup.toGL x ∈ G ∧ redSL ℓ n x = y) ∧
      (∀ x : SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ n)),
        SpecialLinearGroup.toGL x ∈ G) := by
  sorry

end OMA.S_mo_255902

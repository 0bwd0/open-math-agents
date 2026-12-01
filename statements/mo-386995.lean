import Mathlib
/-! # The forgetful functor from Groups to Semigroups
https://mathoverflow.net/questions/386995
-/
namespace OMA.S_mo_386995
universe u
/-- Universal arrows describe a left adjoint to the forgetful functor. -/
def UniversalGroup (S : Type u) [Semigroup S] :=
  ∃ (Q : Type u) (_ : Group Q) (η : S →ₙ* Q), ∀ (H : Type u) [Group H] (f : S →ₙ* H),
    ∃! g : Q →* H, ∀ x, g (η x) = f x

theorem main : (∀ (S : Type u) [Semigroup S], UniversalGroup S) ∧
    (∀ (G H : Type u) [Group G] [Group H], Function.Bijective (fun f : G →* H => f.toMulHom)) ∧
    (∀ (S : Type u) [s : Semigroup S] [Nonempty S],
      (∃ g : Group S, g.mul = s.mul) ↔
      ∀ a : S, Function.Bijective (fun x : S => a * x) ∧ Function.Bijective (fun x : S => x * a)) := by sorry
end OMA.S_mo_386995

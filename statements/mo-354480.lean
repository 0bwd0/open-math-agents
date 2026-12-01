import Mathlib

/-!
# When will a monad satisfy Moggi’s “equalizer” property?
[Source](https://mathoverflow.net/questions/354480)

For a monad `T` on a category `C` with equalizers, `T` satisfies Moggi's equalizer
property (that `η_X` is an equalizer of `η_{TX}` and `T(η_X)` for every `X`) if and only if
the underlying endofunctor of `T` reflects isomorphisms and preserves the equalizer of
`(η_{TX}, T(η_X))` for every `X`.
-/

namespace OMA.S_mo_354480

open CategoryTheory CategoryTheory.Limits

universe v u

theorem main : ∀ {C : Type u} [Category.{v} C] [HasEqualizers C] (T : Monad C),
    (∀ X : C, Nonempty (IsLimit (Fork.ofι (T.η.app X) (T.η.naturality (T.η.app X))))) ↔
      T.toFunctor.ReflectsIsomorphisms ∧
      ∀ X : C, PreservesLimit (parallelPair (T.η.app (T.obj X)) (T.map (T.η.app X))) T.toFunctor := by
  sorry

end OMA.S_mo_354480

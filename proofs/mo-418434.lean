import OMAStatements.S_mo_418434
import Mathlib

/-!
Counterexample: the identity monad on the one-object category `SingleObj ℕ`
(morphisms are natural numbers, composition is multiplication) and the natural
transformation `α` with component `2`. The trivial algebra `𝟙` is sent to `2`,
whose unit law would force `2 = 1`.
-/

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418434.main) := by
  intro H
  let X := SingleObj ℕ
  let μ : 𝟭 X ⋙ 𝟭 X ⟶ 𝟭 X := (Functor.leftUnitor (𝟭 X)).hom
  have hM : OMA.S_mo_418434.MonadLaws (𝟭 X) (𝟙 _) μ := by
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> simp [μ]
  let α : 𝟭 X ⟶ 𝟭 X :=
    { app := fun _ => (2 : ℕ)
      naturality := fun _ _ f => by
        change (2 : ℕ) * (show ℕ from f) = (show ℕ from f) * 2
        exact mul_comm 2 _ }
  have halg : OMA.S_mo_418434.AlgebraLaws (𝟭 X) (𝟙 _) μ (SingleObj.star ℕ) (𝟙 _) := by
    refine ⟨?_, ?_⟩ <;> simp [μ]
  have h := (H X (𝟭 X) (𝟭 X) (𝟙 _) μ (𝟙 _) μ hM hM α (SingleObj.star ℕ) (𝟙 _) halg).1
  change (1 : ℕ) * (2 * 1) = 1 at h
  omega

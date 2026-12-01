import OMAStatements.S_mo_397916
import Mathlib
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_397916.main := by
  intro X P D f _ _ _ _ p a h _ U j Z s
  let q := pullback.snd f j
  have : EffectiveEpi q := by dsimp [q]; infer_instance
  constructor
  · intro hs
    have compat : ∀ {T : Scheme} (b c : T ⟶ pullback f j), b ≫ q = c ≫ q → b ≫ s = c ≫ s := by
      intro T b c e
      have w : (b ≫ pullback.fst f j) ≫ f = (c ≫ pullback.fst f j) ≫ f := by
        simpa only [Category.assoc, pullback.condition (f := f) (g := j)] using congrArg (fun k => k ≫ j) e
      let d := pullback.lift _ _ w ≫ inv (pullback.lift p a h)
      have hd : d ≫ pullback.lift p a h = pullback.lift _ _ w := by simp [d]
      apply hs T d b c _ _ e
      · simpa only [Category.assoc, pullback.lift_fst] using congrArg (fun k => k ≫ pullback.fst f f) hd.symm
      · simpa only [Category.assoc, pullback.lift_snd] using congrArg (fun k => k ≫ pullback.snd f f) hd.symm
    exact ⟨EffectiveEpi.desc q s compat, EffectiveEpi.fac q s compat, fun t ht => (cancel_epi q).1 (ht.trans (EffectiveEpi.fac q s compat).symm)⟩
  · rintro ⟨t, ht, -⟩ T d b c _ _ e
    rw [← ht, ← Category.assoc, e, Category.assoc]

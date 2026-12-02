import OMAStatements.S_mo_477217
import Mathlib

namespace OMA.W289_477217

open CategoryTheory

/-- The left shift on sequences of rationals, a surjective ring endomorphism. -/
def shift : (ℕ → ℚ) →+* (ℕ → ℚ) := RingHom.pi (fun n => Pi.evalRingHom (fun _ : ℕ => ℚ) (n + 1))

lemma shift_apply (x : ℕ → ℚ) (n : ℕ) : shift x n = x (n + 1) := rfl

lemma shift_surjective : Function.Surjective shift := by
  intro y
  refine ⟨fun n => Nat.casesOn n 0 y, ?_⟩
  funext n
  rfl

noncomputable abbrev F : ModuleCat.{0} (ℕ → ℚ) ⥤ ModuleCat.{0} (ℕ → ℚ) :=
  ModuleCat.restrictScalars.{0} shift

instance : F.Full where
  map_surjective {X Y} f := by
    refine ⟨ModuleCat.ofHom
      { toFun := f.hom, map_add' := f.hom.map_add, map_smul' := ?_ }, ?_⟩
    · intro s m
      obtain ⟨r, rfl⟩ := shift_surjective s
      exact f.hom.map_smul r m
    · rfl

lemma not_equiv : ¬ F.IsEquivalence := by
  intro hE
  have hes : F.EssSurj := inferInstance
  let Y := F.objPreimage (ModuleCat.of (ℕ → ℚ) (ℕ → ℚ))
  let i : F.obj Y ≅ ModuleCat.of (ℕ → ℚ) (ℕ → ℚ) := F.objObjPreimageIso _
  let e0 : ℕ → ℚ := Pi.single 0 1
  have hz : shift e0 = 0 := by
    funext n
    simp [shift_apply, e0]
  have h1 : (e0 • i.inv.hom (1 : ℕ → ℚ) : F.obj Y) = 0 := by
    change shift e0 • (i.inv.hom (1 : ℕ → ℚ) : Y) = 0
    rw [hz, zero_smul]
  have h2 : i.hom.hom (e0 • i.inv.hom (1 : ℕ → ℚ)) = e0 • (1 : ℕ → ℚ) := by
    rw [i.hom.hom.map_smul]
    congr 1
    change (i.inv ≫ i.hom).hom 1 = 1
    rw [i.inv_hom_id]
    rfl
  rw [h1, map_zero] at h2
  have := congrFun h2 0
  simp [e0] at this
  change (0 : ℚ) = 1 at this
  exact zero_ne_one this

end OMA.W289_477217

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477217.main) := by
  intro h
  exact OMA.W289_477217.not_equiv (h _ OMA.W289_477217.F)

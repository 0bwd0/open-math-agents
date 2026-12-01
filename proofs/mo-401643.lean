import OMAStatements.S_mo_401643
import Mathlib

open CategoryTheory OMA.S_mo_401643

private lemma rigid_eq_zero_or_one (M : CommMonWithZeroCat)
    (hrigid : ∀ f : M ⟶ M, f = 𝟙 M) :
    ∀ x : M.carrier, x = 0 ∨ x = 1 := by
  have hsq : ∀ x : M.carrier, x * x = x := by
    let sq : M ⟶ M :=
      { toFun := fun x => x * x
        map_zero' := mul_zero 0
        map_one' := mul_one 1
        map_mul' := fun x y => mul_mul_mul_comm x y x y }
    have h := hrigid sq
    intro x
    exact congrArg (fun (f : M.carrier →*₀ M.carrier) => f x) h
  intro a
  by_contra hne
  push Not at hne
  rcases hne with ⟨ha0, ha1⟩
  classical
  let f : M.carrier →*₀ M.carrier :=
    { toFun := fun x => if a * x = a then 1 else 0
      map_zero' := by
        simp [mul_zero, ha0.symm]
      map_one' := by
        simp [mul_one]
      map_mul' := fun x y => by
        have hiff : a * (x * y) = a ↔ a * x = a ∧ a * y = a := by
          constructor
          · intro hxy
            constructor
            · calc
                a * x = (a * (x * y)) * x := by rw [hxy]
                _ = a * ((x * x) * y) := by ac_rfl
                _ = a * (x * y) := by rw [hsq x]
                _ = a := hxy
            · calc
                a * y = (a * (x * y)) * y := by rw [hxy]
                _ = a * (x * (y * y)) := by ac_rfl
                _ = a * (x * y) := by rw [hsq y]
                _ = a := hxy
          · rintro ⟨hx, hy⟩
            rw [← mul_assoc, hx, hy]
        by_cases hx : a * x = a <;> by_cases hy : a * y = a <;> simp [hiff, hx, hy] }
  have hf := hrigid f
  have hfa : f a = a := congrArg (fun (g : M.carrier →*₀ M.carrier) => g a) hf
  have hfa1 : f a = 1 := by
    change (if a * a = a then (1 : M.carrier) else 0) = 1
    rw [if_pos (hsq a)]
  exact ha1 (hfa.symm.trans hfa1)

private lemma nonempty_hom_of_zero_eq_one_iff (M N : CommMonWithZeroCat)
    (hM : ∀ x : M.carrier, x = 0 ∨ x = 1)
    (hiff : ((0 : M.carrier) = 1) ↔ ((0 : N.carrier) = 1)) :
    Nonempty (M ⟶ N) := by
  classical
  by_cases hM01 : (0 : M.carrier) = 1
  · have hN01 : (0 : N.carrier) = 1 := hiff.mp hM01
    refine ⟨{ toFun := fun _ => 0
              map_zero' := rfl
              map_one' := hN01
              map_mul' := fun _ _ => (mul_zero 0).symm }⟩
  · have hN01 : (0 : N.carrier) ≠ 1 := fun h => hM01 (hiff.mpr h)
    refine ⟨{ toFun := fun x => if x = 0 then 0 else 1
              map_zero' := by simp
              map_one' := by simp [Ne.symm hM01]
              map_mul' := fun x y => by
                rcases hM x with rfl | rfl <;> rcases hM y with rfl | rfl <;>
                  simp [Ne.symm hM01] }⟩

private lemma no_full_functor_of_three_rigid {C : Type*} [Category C]
    (A B D : C)
    (hA : ∀ f : A ⟶ A, f = 𝟙 A)
    (hB : ∀ f : B ⟶ B, f = 𝟙 B)
    (hD : ∀ f : D ⟶ D, f = 𝟙 D)
    (hAB : IsEmpty (A ⟶ B))
    (hAD : IsEmpty (A ⟶ D))
    (hBD : IsEmpty (B ⟶ D))
    (F : C ⥤ CommMonWithZeroCat) (hF : F.Full) : False := by
  have rigid_obj : ∀ (X : C), (∀ f : X ⟶ X, f = 𝟙 X) →
      ∀ x : (F.obj X).carrier, x = 0 ∨ x = 1 := by
    intro X hX
    apply rigid_eq_zero_or_one
    intro f
    obtain ⟨g, rfl⟩ := hF.map_surjective f
    rw [hX g, F.map_id]
  have hFA := rigid_obj A hA
  have hFB := rigid_obj B hB
  have hFD := rigid_obj D hD
  have lift_absurd : ∀ {X Y : C}, IsEmpty (X ⟶ Y) →
      Nonempty (F.obj X ⟶ F.obj Y) → False := by
    intro X Y hXY ⟨u⟩
    obtain ⟨g, _⟩ := hF.map_surjective u
    exact hXY.false g
  by_cases h1 : (0 : (F.obj A).carrier) = 1
  · by_cases h2 : (0 : (F.obj B).carrier) = 1
    · exact lift_absurd hAB (nonempty_hom_of_zero_eq_one_iff _ _ hFA (by simp [h1, h2]))
    · by_cases h3 : (0 : (F.obj D).carrier) = 1
      · exact lift_absurd hAD (nonempty_hom_of_zero_eq_one_iff _ _ hFA (by simp [h1, h3]))
      · exact lift_absurd hBD (nonempty_hom_of_zero_eq_one_iff _ _ hFB (by simp [h2, h3]))
  · by_cases h2 : (0 : (F.obj B).carrier) = 1
    · by_cases h3 : (0 : (F.obj D).carrier) = 1
      · exact lift_absurd hBD (nonempty_hom_of_zero_eq_one_iff _ _ hFB (by simp [h2, h3]))
      · exact lift_absurd hAD (nonempty_hom_of_zero_eq_one_iff _ _ hFA (by simp [h1, h3]))
    · exact lift_absurd hAB (nonempty_hom_of_zero_eq_one_iff _ _ hFA (by simp [h1, h2]))

private lemma ringHom_zmod_eq_id (n : ℕ) [NeZero n] (f : ZMod n →+* ZMod n) :
    f = RingHom.id (ZMod n) := by
  ext x
  rw [← ZMod.natCast_zmod_val x, map_natCast, RingHom.id_apply]

private lemma isEmpty_ringHom_zmod (p q : ℕ) (h : (p : ZMod q) ≠ 0) :
    IsEmpty (ZMod p →+* ZMod q) := by
  refine ⟨fun f => h ?_⟩
  have h0 : f (p : ZMod p) = 0 := by
    rw [ZMod.natCast_self, map_zero]
  rwa [map_natCast] at h0

theorem OMA.solution : type_of% @OMA.S_mo_401643.main := by
  constructor
  · rintro ⟨F, hFull, _⟩
    refine no_full_functor_of_three_rigid
      (CommRingCat.of (ZMod 2)) (CommRingCat.of (ZMod 3)) (CommRingCat.of (ZMod 5))
      ?_ ?_ ?_ ?_ ?_ ?_ F hFull
    · intro f; exact CommRingCat.hom_ext (ringHom_zmod_eq_id 2 f.hom)
    · intro f; exact CommRingCat.hom_ext (ringHom_zmod_eq_id 3 f.hom)
    · intro f; exact CommRingCat.hom_ext (ringHom_zmod_eq_id 5 f.hom)
    · exact ⟨fun f => (isEmpty_ringHom_zmod 2 3 (by decide)).false f.hom⟩
    · exact ⟨fun f => (isEmpty_ringHom_zmod 2 5 (by decide)).false f.hom⟩
    · exact ⟨fun f => (isEmpty_ringHom_zmod 3 5 (by decide)).false f.hom⟩
  · rintro ⟨G, hFull, _⟩
    refine no_full_functor_of_three_rigid
      (CommSemiRingCat.of (ZMod 2)) (CommSemiRingCat.of (ZMod 3)) (CommSemiRingCat.of (ZMod 5))
      ?_ ?_ ?_ ?_ ?_ ?_ G hFull
    · intro f; exact CommSemiRingCat.hom_ext (ringHom_zmod_eq_id 2 f.hom)
    · intro f; exact CommSemiRingCat.hom_ext (ringHom_zmod_eq_id 3 f.hom)
    · intro f; exact CommSemiRingCat.hom_ext (ringHom_zmod_eq_id 5 f.hom)
    · exact ⟨fun f => (isEmpty_ringHom_zmod 2 3 (by decide)).false f.hom⟩
    · exact ⟨fun f => (isEmpty_ringHom_zmod 2 5 (by decide)).false f.hom⟩
    · exact ⟨fun f => (isEmpty_ringHom_zmod 3 5 (by decide)).false f.hom⟩

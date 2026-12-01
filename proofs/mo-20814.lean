import OMAStatements.S_mo_20814
import Mathlib

open OMA.S_mo_20814

private theorem app_word {n : ℕ} (a b : Word n) : FreeGroup.mk (a ++ b) = FreeGroup.mk a * FreeGroup.mk b := rfl
private theorem inv_word {n : ℕ} (w : Word n) : FreeGroup.mk (inverseWord w) = (FreeGroup.mk w)⁻¹ := rfl

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_20814.main := by
  intro n R N inside trivial hi ht
  let g := fun a : Gen inside => (⟨value R a.val, (hi _).mp a.property⟩ : N)
  have test (a b c : Gen inside) : trivial (a.val ++ b.val ++ inverseWord c.val) = true ↔ g a * g b = g c := by
    rw [ht, value, app_word, app_word, inv_word, map_mul, map_mul, map_inv, mul_inv_eq_one]
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val h
  let P := PresentedGroup (triangular inside trivial)
  have kill : ∀ r ∈ triangular inside trivial, FreeGroup.lift g r = 1 := by
    rintro r ⟨a,b,c,h,rfl⟩
    simpa using (mul_inv_eq_one.mpr ((test a b c).mp h))
  let f : P →* N := PresentedGroup.toGroup kill
  have fg (a : Gen inside) : f (PresentedGroup.of a) = g a := PresentedGroup.toGroup.of kill
  have prod (a b c : Gen inside) (h : g a * g b = g c) :
      (PresentedGroup.of a : P) * PresentedGroup.of b = PresentedGroup.of c := by
    apply mul_inv_eq_one.mp
    have hr := PresentedGroup.one_of_mem (rels := triangular inside trivial) (show FreeGroup.of a * FreeGroup.of b * (FreeGroup.of c)⁻¹ ∈ triangular inside trivial from ⟨a,b,c,(test a b c).mpr h,rfl⟩)
    simpa [PresentedGroup.of] using hr
  have sur : Function.Surjective g := by
    intro x
    obtain ⟨v,hv⟩ := QuotientGroup.mk'_surjective (Subgroup.normalClosure (↑R : Set (FreeGroup (Fin n)))) x.val
    change PresentedGroup.mk (↑R) v = x.val at hv
    refine ⟨⟨v.toWord, (hi _).mpr ?_⟩, ?_⟩
    · simpa only [value, FreeGroup.mk_toWord, hv] using x.property
    · apply Subtype.ext
      simpa only [g, value, FreeGroup.mk_toWord] using hv
  choose rep hrep using sur
  let k : N →* P := MonoidHom.mk' (fun x => PresentedGroup.of (rep x)) (by
    intro x y
    exact (prod _ _ _ (by simp [hrep])).symm)
  have fk (x : N) : f (k x) = x := (fg _).trans (hrep _)
  have kf : k.comp f = MonoidHom.id P := by
    apply PresentedGroup.ext
    intro a
    change (PresentedGroup.of (rep (f (PresentedGroup.of a))) : P) = PresentedGroup.of a
    rw [fg]
    have h := prod (rep (g a)) (rep 1) a (by simp [hrep])
    change PresentedGroup.of (rep (g a)) * k 1 = PresentedGroup.of a at h
    simpa using h
  refine ⟨MulEquiv.ofBijective f ⟨?_, fun x => ⟨k x, fk x⟩⟩, fun a => congrArg Subtype.val (fg a)⟩
  intro x y h
  have left (z : P) : k (f z) = z := DFunLike.congr_fun kf z
  simpa only [left] using congrArg k h

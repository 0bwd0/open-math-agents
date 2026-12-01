import OMAStatements.S_mo_386995
import Mathlib
open OMA.S_mo_386995
private def rels (S : Type*) [Semigroup S] : Set (FreeGroup S) :=
  {r | ∃ a b : S, r = FreeGroup.of a * FreeGroup.of b * (FreeGroup.of (a*b))⁻¹}

theorem OMA.solution : type_of% @OMA.S_mo_386995.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro S s
    let Q := PresentedGroup (rels S)
    let η : S →ₙ* Q := ⟨PresentedGroup.of, by
      intro a b
      have h := PresentedGroup.one_of_mem (rels := rels S) (x := FreeGroup.of a * FreeGroup.of b * (FreeGroup.of (a*b))⁻¹) ⟨a,b,rfl⟩
      rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h
      exact h.symm⟩
    refine ⟨Q, inferInstance, η, ?_⟩
    intro H _ f
    have hr : ∀ r ∈ rels S, FreeGroup.lift (fun a => f a) r = 1 := by
      rintro _ ⟨a,b,rfl⟩
      simp
    refine ⟨PresentedGroup.toGroup hr, fun _ => PresentedGroup.toGroup.of hr, ?_⟩
    intro g hg
    apply PresentedGroup.ext
    intro x
    exact (hg x).trans (PresentedGroup.toGroup.of hr).symm
  · intro G H _ _
    constructor
    · intro f g h
      ext x
      exact DFunLike.congr_fun h x
    · intro f
      refine ⟨{ f with map_one' := ?_ }, rfl⟩
      apply mul_left_cancel (a := f 1)
      simpa using (f.map_mul (1 : G) 1).symm
  · intro S s hn
    constructor
    · rintro ⟨g,hg⟩ a
      change Function.Bijective (fun x => s.mul a x) ∧ Function.Bijective (fun x => s.mul x a)
      rw [← hg]
      exact ⟨@Group.mulLeft_bijective S g a, @Group.mulRight_bijective S g a⟩
    · intro h
      let a : S := Classical.choice hn
      obtain ⟨e,he⟩ := (h a).1.2 a
      change a * e = a at he
      have leftId (x : S) : e*x = x := (h a).1.1 (by change a*(e*x) = a*x; rw [← mul_assoc, he])
      let inv (x : S) := Classical.choose ((h x).2.2 e)
      letI : One S := ⟨e⟩
      letI : Inv S := ⟨inv⟩
      exact ⟨Group.ofLeftAxioms mul_assoc leftId (fun x => Classical.choose_spec ((h x).2.2 e)), rfl⟩

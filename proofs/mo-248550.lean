import OMAStatements.S_mo_248550
import Mathlib
open CategoryTheory
universe w v u
theorem OMA.solution : type_of% @OMA.S_mo_248550.main := by
  intro C cat loc pb
  constructor
  · intro h X
    let A := {Y : C // Nonempty (X ≅ Y)}
    letI : Small A := h X
    letI (Y : A) : Small (X ≅ Y.val) := small_of_injective (f := fun e : X ≅ Y.val => e.hom) (fun _ _ h => Iso.ext h)
    let f : (Σ Y : A, X ≅ Y.val) → (Σ Y : C, X ≅ Y) := fun p => ⟨p.1.val, p.2⟩
    apply small_of_surjective (f := f)
    rintro ⟨Y,e⟩
    exact ⟨⟨⟨Y,⟨e⟩⟩,e⟩,rfl⟩
  · intro h X
    letI := h X
    let f : (Σ Y : C, X ≅ Y) → {Y : C // Nonempty (X ≅ Y)} := fun p => ⟨p.1,⟨p.2⟩⟩
    apply small_of_surjective (f := f)
    rintro ⟨Y,⟨e⟩⟩
    exact ⟨⟨Y,e⟩,rfl⟩

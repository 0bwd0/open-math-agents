import OMAStatements.S_mo_425071
import Mathlib

open OMA.S_mo_425071

theorem OMA.solution : type_of% @OMA.S_mo_425071.main := by
  classical
  intro A B T hT
  constructor
  · rintro ⟨f, S, hf, _, rfl⟩
    let g : A → B := Function.surjInv hf
    have hg : Function.RightInverse g f := Function.rightInverse_surjInv hf
    refine ⟨Set.range g, ⟨(Equiv.ofInjective g hg.injective).symm⟩, ?_⟩
    intro x
    refine ⟨⟨g (f x), ⟨f x, rfl⟩⟩, ?_⟩
    ext t
    change (t ∈ Set.preimage f '' S ∧ g (f x) ∈ t) ↔ (t ∈ Set.preimage f '' S ∧ x ∈ t)
    by_cases ht : t ∈ Set.preimage f '' S
    · obtain ⟨U, _, rfl⟩ := ht
      change (_ ∧ f (g (f x)) ∈ U) ↔ (_ ∧ f x ∈ U)
      rw [hg (f x)]
    · simp [ht]
  · rintro ⟨D, ⟨e⟩, hD⟩
    let p (x : B) : D := if h : x ∈ D then ⟨x,h⟩ else (hD x).choose
    have hp (x : B) : profile T (p x) = profile T x := by
      by_cases h : x ∈ D
      · simp [p,h]
      · simpa [p,h] using (hD x).choose_spec
    let f (x : B) : A := e (p x)
    have hf : Function.Surjective f := by
      intro a
      refine ⟨(e.symm a).val, ?_⟩
      simp [f,p,(e.symm a).property]
    have sat (t : Set B) (ht : t ∈ T) : f ⁻¹' (f '' t) = t := by
      ext x
      constructor
      · rintro ⟨y,hy,hxy⟩
        have he : p y = p x := e.injective hxy
        have he' : profile T y = profile T x := (hp y).symm.trans ((congrArg (fun d : D => profile T d.val) he).trans (hp x))
        have hy' : t ∈ profile T y := ⟨ht,hy⟩
        rw [he'] at hy'
        exact hy'.2
      · intro hx
        exact ⟨x,hx,rfl⟩
    refine ⟨f, Set.image f '' T, hf, ?_, ?_⟩
    · rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩ hne hsub
      apply hT ht hu (fun h => hne (congrArg (Set.image f) h))
      rw [← sat t ht, ← sat u hu]
      exact Set.preimage_mono hsub
    · ext t
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rwa [sat u hu]
      · intro ht
        exact ⟨f '' t, ⟨t, ht, rfl⟩, sat t ht⟩

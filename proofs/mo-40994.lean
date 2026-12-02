import OMAStatements.S_mo_40994
import Mathlib

theorem OMA.reflect_258 {P : Type} [PartialOrder P] [Finite P] (a : P → P)
    (hb : Function.Bijective a) (ha : Antitone a) {i j : P} (h : a i ≤ a j) : j ≤ i := by
  let S := {p : P × P // p.1 ≤ p.2}
  let φ : S → S := fun p => ⟨(a p.1.2, a p.1.1), ha p.2⟩
  have hinj : Function.Injective φ := by
    intro p q hpq
    have h1 := congrArg (fun r : S => r.1.1) hpq
    have h2 := congrArg (fun r : S => r.1.2) hpq
    simp only [φ] at h1 h2
    apply Subtype.ext
    exact Prod.ext (hb.1 h2) (hb.1 h1)
  have hsurj := Finite.injective_iff_surjective.mp hinj
  obtain ⟨p, hp⟩ := hsurj ⟨(a i, a j), h⟩
  have h1 := congrArg (fun r : S => r.1.1) hp
  have h2 := congrArg (fun r : S => r.1.2) hp
  simp only [φ] at h1 h2
  have e1 := hb.1 h1
  have e2 := hb.1 h2
  have := p.2
  rw [e1, e2] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_40994.main := by
  intro P _ _ a hb ha
  let f : LowerSet P → LowerSet P := fun I =>
    ⟨(a '' (I : Set P))ᶜ, by
      intro y z hzy hy hz
      obtain ⟨i, hi, rfl⟩ := hz
      obtain ⟨j, rfl⟩ := hb.2 y
      apply hy
      exact ⟨j, I.lower (OMA.reflect_258 a hb ha hzy) hi, rfl⟩⟩
  refine ⟨f, fun I => rfl, ⟨?_, ?_⟩, ?_⟩
  · intro I J hIJ
    have h : ((f I : Set P)) = (f J : Set P) := congrArg (fun K : LowerSet P => (K : Set P)) hIJ
    change (a '' (I : Set P))ᶜ = (a '' (J : Set P))ᶜ at h
    rw [compl_inj_iff, Set.image_eq_image hb.1] at h
    exact SetLike.coe_injective h
  · intro K
    refine ⟨⟨a ⁻¹' (K : Set P)ᶜ, ?_⟩, ?_⟩
    · intro y x hxy hy hx
      exact hy (K.lower (ha hxy) hx)
    · apply SetLike.coe_injective
      change (a '' (a ⁻¹' (K : Set P)ᶜ))ᶜ = (K : Set P)
      rw [Set.image_preimage_eq _ hb.2, compl_compl]
  · intro I J hIJ
    change (a '' (J : Set P))ᶜ ⊆ (a '' (I : Set P))ᶜ
    exact Set.compl_subset_compl.mpr (Set.image_mono hIJ)

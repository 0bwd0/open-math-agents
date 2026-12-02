import OMAStatements.S_mo_34657
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_34657.main := by
  intro L K _ _ F U₀ ρ huniv
  have hmap_ex : ∀ {A A' : L} (f : A ⟶ A'),
      ∃ h : U₀ A ⟶ U₀ A',
        F.map (X := (Opposite.op A, U₀ A)) (Y := (Opposite.op A, U₀ A'))
          (𝟙 (Opposite.op A), h) (ρ A) =
        F.map (X := (Opposite.op A', U₀ A')) (Y := (Opposite.op A, U₀ A'))
          (f.op, 𝟙 (U₀ A')) (ρ A') :=
    fun {A A'} f => (huniv A (U₀ A')
      (F.map (X := (Opposite.op A', U₀ A')) (Y := (Opposite.op A, U₀ A'))
        (f.op, 𝟙 (U₀ A')) (ρ A'))).exists
  let map : ∀ {A A' : L}, (A ⟶ A') → (U₀ A ⟶ U₀ A') :=
    fun f => Classical.choose (hmap_ex f)
  have hmap_spec : ∀ {A A' : L} (f : A ⟶ A'),
      F.map (X := (Opposite.op A, U₀ A)) (Y := (Opposite.op A, U₀ A'))
        (𝟙 (Opposite.op A), map f) (ρ A) =
      F.map (X := (Opposite.op A', U₀ A')) (Y := (Opposite.op A, U₀ A'))
        (f.op, 𝟙 (U₀ A')) (ρ A') :=
    fun f => Classical.choose_spec (hmap_ex f)
  have hFcomp : ∀ {X Y Z : Lᵒᵖ × K} (p : X ⟶ Y) (q : Y ⟶ Z) (x : F.obj X),
      F.map q (F.map p x) = F.map (p ≫ q) x := by
    intro X Y Z p q x
    have h := congrArg (fun k => k x) (F.map_comp p q)
    simpa [types_comp_apply] using h.symm
  refine ⟨map, ⟨?_, ?_, hmap_spec, ?_⟩, ?_⟩
  · intro A
    apply (huniv A (U₀ A)
      (F.map (X := (Opposite.op A, U₀ A)) (Y := (Opposite.op A, U₀ A))
        ((𝟙 A).op, 𝟙 (U₀ A)) (ρ A))).unique (hmap_spec (𝟙 A))
    simp
  · intro A B C f g
    apply (huniv A (U₀ C)
      (F.map (X := (Opposite.op C, U₀ C)) (Y := (Opposite.op A, U₀ C))
        ((f ≫ g).op, 𝟙 (U₀ C)) (ρ C))).unique (hmap_spec (f ≫ g))
    calc
      F.map (X := (Opposite.op A, U₀ A)) (Y := (Opposite.op A, U₀ C))
          (𝟙 (Opposite.op A), map f ≫ map g) (ρ A)
          = F.map (((𝟙 (Opposite.op A), map f) : (Opposite.op A, U₀ A) ⟶ (Opposite.op A, U₀ B)) ≫
              ((𝟙 (Opposite.op A), map g) : (Opposite.op A, U₀ B) ⟶ (Opposite.op A, U₀ C))) (ρ A) :=
            congrArg (fun k => F.map k (ρ A)) (by ext <;> simp)
      _ = F.map (X := (Opposite.op A, U₀ B)) (Y := (Opposite.op A, U₀ C))
            (𝟙 (Opposite.op A), map g)
            (F.map (X := (Opposite.op A, U₀ A)) (Y := (Opposite.op A, U₀ B))
              (𝟙 (Opposite.op A), map f) (ρ A)) := (hFcomp _ _ _).symm
      _ = F.map (X := (Opposite.op A, U₀ B)) (Y := (Opposite.op A, U₀ C))
            (𝟙 (Opposite.op A), map g)
            (F.map (X := (Opposite.op B, U₀ B)) (Y := (Opposite.op A, U₀ B))
              (f.op, 𝟙 (U₀ B)) (ρ B)) := by rw [hmap_spec f]
      _ = F.map (((f.op, 𝟙 (U₀ B)) : (Opposite.op B, U₀ B) ⟶ (Opposite.op A, U₀ B)) ≫
              ((𝟙 (Opposite.op A), map g) : (Opposite.op A, U₀ B) ⟶ (Opposite.op A, U₀ C))) (ρ B) :=
            hFcomp _ _ _
      _ = F.map (((𝟙 (Opposite.op B), map g) : (Opposite.op B, U₀ B) ⟶ (Opposite.op B, U₀ C)) ≫
              ((f.op, 𝟙 (U₀ C)) : (Opposite.op B, U₀ C) ⟶ (Opposite.op A, U₀ C))) (ρ B) :=
            congrArg (fun k => F.map k (ρ B)) (by ext <;> simp)
      _ = F.map (X := (Opposite.op B, U₀ C)) (Y := (Opposite.op A, U₀ C))
            (f.op, 𝟙 (U₀ C))
            (F.map (X := (Opposite.op B, U₀ B)) (Y := (Opposite.op B, U₀ C))
              (𝟙 (Opposite.op B), map g) (ρ B)) := (hFcomp _ _ _).symm
      _ = F.map (X := (Opposite.op B, U₀ C)) (Y := (Opposite.op A, U₀ C))
            (f.op, 𝟙 (U₀ C))
            (F.map (X := (Opposite.op C, U₀ C)) (Y := (Opposite.op B, U₀ C))
              (g.op, 𝟙 (U₀ C)) (ρ C)) := by rw [hmap_spec g]
      _ = F.map (((g.op, 𝟙 (U₀ C)) : (Opposite.op C, U₀ C) ⟶ (Opposite.op B, U₀ C)) ≫
              ((f.op, 𝟙 (U₀ C)) : (Opposite.op B, U₀ C) ⟶ (Opposite.op A, U₀ C))) (ρ C) :=
            hFcomp _ _ _
      _ = F.map (X := (Opposite.op C, U₀ C)) (Y := (Opposite.op A, U₀ C))
            ((f ≫ g).op, 𝟙 (U₀ C)) (ρ C) :=
            congrArg (fun k => F.map k (ρ C)) (by ext <;> simp)
  · intro A A' B B' f g h
    calc
      F.map (X := (Opposite.op A', B)) (Y := (Opposite.op A, B')) (f.op, g)
          (F.map (X := (Opposite.op A', U₀ A')) (Y := (Opposite.op A', B))
            (𝟙 (Opposite.op A'), h) (ρ A'))
          = F.map (((𝟙 (Opposite.op A'), h) : (Opposite.op A', U₀ A') ⟶ (Opposite.op A', B)) ≫
              ((f.op, g) : (Opposite.op A', B) ⟶ (Opposite.op A, B'))) (ρ A') := hFcomp _ _ _
      _ = F.map (((f.op, 𝟙 (U₀ A')) : (Opposite.op A', U₀ A') ⟶ (Opposite.op A, U₀ A')) ≫
              ((𝟙 (Opposite.op A), h ≫ g) : (Opposite.op A, U₀ A') ⟶ (Opposite.op A, B'))) (ρ A') :=
            congrArg (fun k => F.map k (ρ A')) (by ext <;> simp)
      _ = F.map (X := (Opposite.op A, U₀ A')) (Y := (Opposite.op A, B'))
            (𝟙 (Opposite.op A), h ≫ g)
            (F.map (X := (Opposite.op A', U₀ A')) (Y := (Opposite.op A, U₀ A'))
              (f.op, 𝟙 (U₀ A')) (ρ A')) := (hFcomp _ _ _).symm
      _ = F.map (X := (Opposite.op A, U₀ A')) (Y := (Opposite.op A, B'))
            (𝟙 (Opposite.op A), h ≫ g)
            (F.map (X := (Opposite.op A, U₀ A)) (Y := (Opposite.op A, U₀ A'))
              (𝟙 (Opposite.op A), map f) (ρ A)) := by rw [← hmap_spec f]
      _ = F.map (((𝟙 (Opposite.op A), map f) : (Opposite.op A, U₀ A) ⟶ (Opposite.op A, U₀ A')) ≫
              ((𝟙 (Opposite.op A), h ≫ g) : (Opposite.op A, U₀ A') ⟶ (Opposite.op A, B'))) (ρ A) :=
            hFcomp _ _ _
      _ = F.map (X := (Opposite.op A, U₀ A)) (Y := (Opposite.op A, B'))
            (𝟙 (Opposite.op A), map f ≫ h ≫ g) (ρ A) :=
            congrArg (fun k => F.map k (ρ A)) (by ext <;> simp)
  · intro map' hmap'
    funext A A' f
    exact (huniv A (U₀ A')
      (F.map (X := (Opposite.op A', U₀ A')) (Y := (Opposite.op A, U₀ A'))
        (f.op, 𝟙 (U₀ A')) (ρ A'))).unique (hmap'.2.2.1 f) (hmap_spec f)

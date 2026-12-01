import Mathlib
/-! # Composition of spans as a morphism of profunctors
https://mathoverflow.net/questions/131635 -/
namespace OMA.S_mo_131635
open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C] {A B A' B' : C}
structure Sp (A B : C) where
  tip : C
  l : tip ⟶ A
  r : tip ⟶ B
structure Zig (A B : C) where
  X : C
  Y : C
  M : C
  s : Sp A X
  i : X ⟶ M
  j : Y ⟶ M
  t : Sp Y B
inductive Slide : Zig A B → Zig A B → Prop where
  | left {X X' Y M : C} (s : Sp A X) (f : X ⟶ X') (i : X' ⟶ M) (j : Y ⟶ M) (t : Sp Y B) :
    Slide ⟨X',Y,M,⟨s.tip,s.l,s.r ≫ f⟩,i,j,t⟩ ⟨X,Y,M,s,f ≫ i,j,t⟩
  | right {X Y Y' M : C} (s : Sp A X) (i : X ⟶ M) (f : Y ⟶ Y') (j : Y' ⟶ M) (t : Sp Y B) :
    Slide ⟨X,Y',M,s,i,j,⟨t.tip,t.l ≫ f,t.r⟩⟩ ⟨X,Y,M,s,i,f ≫ j,t⟩
abbrev Co (A B : C) := Quot (@Slide C _ A B)
structure Normal (A B : C) where
  M : C
  s : Sp A M
  t : Sp M B
def norm (z : Zig A B) : Normal A B := ⟨z.M,⟨z.s.tip,z.s.l,z.s.r ≫ z.i⟩,⟨z.t.tip,z.t.l ≫ z.j,z.t.r⟩⟩
def change (a : A ⟶ A') (b : B ⟶ B') (z : Zig A B) : Zig A' B' :=
  ⟨z.X,z.Y,z.M,⟨z.s.tip,z.s.l ≫ a,z.s.r⟩,z.i,z.j,⟨z.t.tip,z.t.l,z.t.r ≫ b⟩⟩
def post (a : A ⟶ A') (b : B ⟶ B') (s : Sp A B) : Sp A' B' := ⟨s.tip,s.l ≫ a,s.r ≫ b⟩
noncomputable def compose [HasPullbacks C] (n : Normal A B) : Sp A B :=
  ⟨pullback n.s.r n.t.l,pullback.fst _ _ ≫ n.s.l,pullback.snd _ _ ≫ n.t.r⟩
theorem main : ∀ (C : Type u) [Category.{v} C] [HasPullbacks C],
    ∃ (e : ∀ A B : C, Co A B ≃ Normal A B) (μ : ∀ A B : C, Co A B → Sp A B),
      (∀ (A B : C) (z : Zig A B), e A B (Quot.mk _ z) = norm z) ∧
      (∀ (A B : C) (q : Co A B), μ A B q = compose (e A B q)) ∧
      (∀ {A B A' B' : C} (a : A ⟶ A') (b : B ⟶ B') (z : Zig A B),
        μ A' B' (Quot.mk _ (change a b z)) = post a b (μ A B (Quot.mk _ z))) := by sorry
end OMA.S_mo_131635

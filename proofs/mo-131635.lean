import OMAStatements.S_mo_131635
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_131635
universe v u
variable {C : Type u} [Category.{v} C] {A B : C}
private def valN : Co A B → Normal A B := Quot.lift OMA.S_mo_131635.norm (by
  intro x y h
  cases h <;> simp [OMA.S_mo_131635.norm, Category.assoc])
private def rep (n : Normal A B) : Zig A B := ⟨n.M,n.M,n.M,n.s,𝟙 _,𝟙 _,n.t⟩
private def equivN : Co A B ≃ Normal A B where
  toFun := valN
  invFun := fun n => Quot.mk _ (rep n)
  right_inv := by intro n; simp [valN,rep,OMA.S_mo_131635.norm]
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ z =>
      obtain ⟨X,Y,M,s,i,j,t⟩ := z
      let s' : Sp A M := ⟨s.tip,s.l,s.r ≫ i⟩
      have h₁ := Quot.sound (Slide.right s' (𝟙 M) j (𝟙 M) t)
      have h₂ := Quot.sound (Slide.left s i (𝟙 M) j t)
      simp only [Category.comp_id] at h₁ h₂
      exact h₁.trans h₂

theorem OMA.solution : type_of% @OMA.S_mo_131635.main := by
  intro C inst hp
  refine ⟨fun _ _ => equivN, fun _ _ q => compose (valN q), ?_, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
  · intro A B A' B' a b z
    change compose (OMA.S_mo_131635.norm (change a b z)) = post a b (compose (OMA.S_mo_131635.norm z))
    simp [compose,OMA.S_mo_131635.norm,change,post,Category.assoc]

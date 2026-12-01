import OMAStatements.S_mo_481527
import Mathlib
open CategoryTheory OMA.S_mo_481527
namespace OMA.Proof481527
universe u v
variable {C : Type u} [Category.{v} C] {V W : MorphismProperty C}
private theorem preserve (h : Independent V W) (Q : Reflection W) (X : C) (hx : Local V X) : Local V (Q.R.obj X) := by
  intro A B f hf
  let g := Q.η.app X
  obtain ⟨ca,cb⟩ := h f hf g (Q.universal X)
  have hv := hx f hf
  constructor
  · intro b c he
    obtain ⟨b',rfl⟩ := cb.2 b
    obtain ⟨c',rfl⟩ := cb.2 c
    have eq : f ≫ b' = f ≫ c' := ca.1 (by simpa only [Category.assoc] using he)
    exact congrArg (fun t => t ≫ g) (hv.1 eq)
  · intro a
    obtain ⟨a',rfl⟩ := ca.2 a
    obtain ⟨b,hb⟩ := hv.2 a'
    change f ≫ b = a' at hb
    exact ⟨b ≫ g, by change f ≫ b ≫ g = a' ≫ g; rw [← Category.assoc,hb]⟩
private noncomputable def lift {X A B : C} (a : X ⟶ A) (b : X ⟶ B) (h : Orth a B) : A ⟶ B := (h.2 b).choose
private theorem lift_fac {X A B : C} (a : X ⟶ A) (b : X ⟶ B) (h : Orth a B) : a ≫ lift a b h = b := (h.2 b).choose_spec
private noncomputable def uniqueTarget {X A B : C} (a : X ⟶ A) (b : X ⟶ B)
    (aa : Orth a A) (ab : Orth a B) (ba : Orth b A) (bb : Orth b B) : A ≅ B where
  hom := lift a b ab
  inv := lift b a ba
  hom_inv_id := by
    apply aa.1
    change a ≫ _ ≫ _ = a ≫ 𝟙 _
    rw [← Category.assoc, lift_fac, lift_fac, Category.comp_id]
  inv_hom_id := by
    apply bb.1
    change b ≫ _ ≫ _ = b ≫ 𝟙 _
    rw [← Category.assoc, lift_fac, lift_fac, Category.comp_id]
private def unit2 (P : Reflection V) (Q : Reflection W) : 𝟭 C ⟶ P.R ⋙ Q.R where
  app X := P.η.app X ≫ Q.η.app _
  naturality X Y f := by
    simpa only [Functor.id_map, Functor.comp_map, Category.assoc, ← Q.η.naturality (P.R.map f)] using P.η.naturality_assoc f (Q.η.app (P.R.obj Y))
private theorem orth2 (P : Reflection V) (Q : Reflection W) (X Z : C) (h : Local V Z) (k : Local W Z) : Orth ((unit2 P Q).app X) Z := by
  simpa [Orth,unit2, Function.comp_def, Category.assoc] using (P.universal X Z h).comp (Q.universal (P.R.obj X) Z k)
end OMA.Proof481527
open OMA.Proof481527
theorem OMA.solution : type_of% @OMA.S_mo_481527.main := by
  intro C _ V W P Q h k
  let a := unit2 P Q
  let b := unit2 Q P
  have av (X : C) := preserve h Q _ (P.localObj X)
  have bw (X : C) := preserve k P _ (Q.localObj X)
  let aa X := orth2 P Q X _ (av X) (Q.localObj _)
  let ab X := orth2 P Q X _ (P.localObj _) (bw X)
  let ba X := orth2 Q P X _ (Q.localObj _) (av X)
  let bb X := orth2 Q P X _ (bw X) (P.localObj _)
  let e X := uniqueTarget (a.app X) (b.app X) (aa X) (ab X) (ba X) (bb X)
  have fac X : a.app X ≫ (e X).hom = b.app X := lift_fac _ _ (ab X)
  refine ⟨NatIso.ofComponents e ?_⟩
  intro X Y f
  apply (orth2 P Q X _ (P.localObj _) (bw Y)).1
  change a.app X ≫ _ ≫ _ = a.app X ≫ _ ≫ _
  rw [← Category.assoc, ← a.naturality, Category.assoc, fac, ← Category.assoc, fac, b.naturality]

import OMAStatements.S_mo_80074

/-!
# Disproof of mo-80074 (Two-stage refinement of Grothendieck topologies and sheafification)
-/

namespace OMA.P_mo_80074

open CategoryTheory Opposite

inductive Obj : Type
  | A | B | C | D
  deriving DecidableEq

def Hom : Obj → Obj → Type
  | .A, .A => Unit
  | .B, .B => Unit
  | .C, .C => Unit
  | .D, .D => Unit
  | .A, .B => Unit
  | .B, .C => Bool
  | .C, .D => Unit
  | .A, .C => Unit
  | .B, .D => Unit
  | .A, .D => Unit
  | _, _ => Empty

def idHom : (X : Obj) → Hom X X
  | .A => ()
  | .B => ()
  | .C => ()
  | .D => ()

def compHom : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  | .A, .A, .A => fun _ _ => ()
  | .A, .A, .B => fun _ _ => ()
  | .A, .A, .C => fun _ _ => ()
  | .A, .A, .D => fun _ _ => ()
  | .A, .B, .B => fun _ _ => ()
  | .A, .B, .C => fun _ _ => ()
  | .A, .B, .D => fun _ _ => ()
  | .A, .C, .C => fun _ _ => ()
  | .A, .C, .D => fun _ _ => ()
  | .A, .D, .D => fun _ _ => ()
  | .B, .B, .B => fun _ _ => ()
  | .B, .B, .C => fun _ g => g
  | .B, .B, .D => fun _ _ => ()
  | .B, .C, .C => fun f _ => f
  | .B, .C, .D => fun _ _ => ()
  | .B, .D, .D => fun _ _ => ()
  | .C, .C, .C => fun _ _ => ()
  | .C, .C, .D => fun _ _ => ()
  | .C, .D, .D => fun _ _ => ()
  | .D, .D, .D => fun _ _ => ()
  | .A, .B, .A => fun _ g => Empty.elim g
  | .A, .C, .A => fun _ g => Empty.elim g
  | .A, .C, .B => fun _ g => Empty.elim g
  | .A, .D, .A => fun _ g => Empty.elim g
  | .A, .D, .B => fun _ g => Empty.elim g
  | .A, .D, .C => fun _ g => Empty.elim g
  | .B, .A, _ => fun f _ => Empty.elim f
  | .B, .B, .A => fun _ g => Empty.elim g
  | .B, .C, .A => fun _ g => Empty.elim g
  | .B, .C, .B => fun _ g => Empty.elim g
  | .B, .D, .A => fun _ g => Empty.elim g
  | .B, .D, .B => fun _ g => Empty.elim g
  | .B, .D, .C => fun _ g => Empty.elim g
  | .C, .A, _ => fun f _ => Empty.elim f
  | .C, .B, _ => fun f _ => Empty.elim f
  | .C, .C, .A => fun _ g => Empty.elim g
  | .C, .C, .B => fun _ g => Empty.elim g
  | .C, .D, .A => fun _ g => Empty.elim g
  | .C, .D, .B => fun _ g => Empty.elim g
  | .C, .D, .C => fun _ g => Empty.elim g
  | .D, .A, _ => fun f _ => Empty.elim f
  | .D, .B, _ => fun f _ => Empty.elim f
  | .D, .C, _ => fun f _ => Empty.elim f
  | .D, .D, .A => fun _ g => Empty.elim g
  | .D, .D, .B => fun _ g => Empty.elim g
  | .D, .D, .C => fun _ g => Empty.elim g

instance : SmallCategory Obj where
  Hom := Hom
  id := idHom
  comp := @compHom
  id_comp {X Y} f := by cases X <;> cases Y <;> cases f <;> rfl
  comp_id {X Y} f := by cases X <;> cases Y <;> cases f <;> rfl
  assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> cases h <;> rfl

def fAB : Obj.A ⟶ Obj.B := ()
def gBC (b : Bool) : Obj.B ⟶ Obj.C := b
def hCD : Obj.C ⟶ Obj.D := ()
def ac : Obj.A ⟶ Obj.C := ()
def bd : Obj.B ⟶ Obj.D := ()
def ad : Obj.A ⟶ Obj.D := ()

private lemma sieve_eq_top_of_id {X : Obj} {S : Sieve X} (h : S (𝟙 X)) : S = ⊤ :=
  Sieve.id_mem_iff_eq_top.1 h

private lemma mem_of_D {Y : Obj} (hY : Y ≠ .D) (u : Y ⟶ Obj.D) {S : Sieve Obj.D}
    (hS : S hCD) : S u := by
  cases Y with
  | A =>
    have heq : u = ac ≫ hCD := by change Unit at u; cases u; rfl
    rw [heq]
    exact S.downward_closed hS ac
  | B =>
    have heq : u = gBC false ≫ hCD := by change Unit at u; cases u; rfl
    rw [heq]
    exact S.downward_closed hS (gBC false)
  | C =>
    have heq : u = hCD := by change Unit at u; cases u; rfl
    rw [heq]
    exact hS
  | D => exact absurd rfl hY

private lemma mem_of_B {Y : Obj} (hY : Y ≠ .B) (u : Y ⟶ Obj.B) {S : Sieve Obj.B}
    (hS : S fAB) : S u := by
  cases Y with
  | A =>
    have heq : u = fAB := by change Unit at u; cases u; rfl
    rw [heq]
    exact hS
  | B => exact absurd rfl hY
  | C => change Empty at u; exact Empty.elim u
  | D => change Empty at u; exact Empty.elim u

def J₁ : GrothendieckTopology Obj where
  sieves X S := match X with
    | .D => S hCD
    | _ => S = ⊤
  top_mem' X := by cases X <;> first | rfl | trivial
  pullback_stable' {X Y} S u hS := by
    cases X with
    | A => subst hS; rw [Sieve.pullback_top]; cases Y <;> first | rfl | trivial
    | B => subst hS; rw [Sieve.pullback_top]; cases Y <;> first | rfl | trivial
    | C => subst hS; rw [Sieve.pullback_top]; cases Y <;> first | rfl | trivial
    | D =>
      cases Y with
      | A =>
        apply sieve_eq_top_of_id
        rw [Sieve.pullback_apply, Category.id_comp]
        exact mem_of_D (by decide) u hS
      | B =>
        apply sieve_eq_top_of_id
        rw [Sieve.pullback_apply, Category.id_comp]
        exact mem_of_D (by decide) u hS
      | C =>
        apply sieve_eq_top_of_id
        rw [Sieve.pullback_apply, Category.id_comp]
        exact mem_of_D (by decide) u hS
      | D =>
        have heq : u = 𝟙 Obj.D := by change Unit at u; cases u; rfl
        rw [heq, Sieve.pullback_id]
        exact hS
  transitive' {X} S hS R hR := by
    cases X with
    | A =>
      subst hS
      have h1 := @hR Obj.A (𝟙 Obj.A) trivial
      simpa using h1
    | B =>
      subst hS
      have h1 := @hR Obj.B (𝟙 Obj.B) trivial
      simpa using h1
    | C =>
      subst hS
      have h1 := @hR Obj.C (𝟙 Obj.C) trivial
      simpa using h1
    | D =>
      have h1 := @hR Obj.C hCD hS
      dsimp at h1
      have hid : (R.pullback hCD) (𝟙 Obj.C) := by rw [h1]; trivial
      rw [Sieve.pullback_apply, Category.id_comp] at hid
      exact hid

def J₂ : GrothendieckTopology Obj where
  sieves X S := match X with
    | .B => S fAB
    | _ => S = ⊤
  top_mem' X := by cases X <;> first | rfl | trivial
  pullback_stable' {X Y} S u hS := by
    cases X with
    | A => subst hS; rw [Sieve.pullback_top]; cases Y <;> first | rfl | trivial
    | B =>
      cases Y with
      | A =>
        apply sieve_eq_top_of_id
        rw [Sieve.pullback_apply, Category.id_comp]
        exact mem_of_B (by decide) u hS
      | B =>
        have heq : u = 𝟙 Obj.B := by change Unit at u; cases u; rfl
        rw [heq, Sieve.pullback_id]
        exact hS
      | C => change Empty at u; exact Empty.elim u
      | D => change Empty at u; exact Empty.elim u
    | C => subst hS; rw [Sieve.pullback_top]; cases Y <;> first | rfl | trivial
    | D => subst hS; rw [Sieve.pullback_top]; cases Y <;> first | rfl | trivial
  transitive' {X} S hS R hR := by
    cases X with
    | A => subst hS; have h1 := @hR Obj.A (𝟙 Obj.A) trivial; simpa using h1
    | B =>
      have h1 := @hR Obj.A fAB hS
      dsimp at h1
      have hid : (R.pullback fAB) (𝟙 Obj.A) := by rw [h1]; trivial
      rw [Sieve.pullback_apply, Category.id_comp] at hid
      exact hid
    | C => subst hS; have h1 := @hR Obj.C (𝟙 Obj.C) trivial; simpa using h1
    | D => subst hS; have h1 := @hR Obj.D (𝟙 Obj.D) trivial; simpa using h1

def Jᵤ : GrothendieckTopology Obj where
  sieves X S := match X with
    | .B => S fAB
    | .D => S hCD
    | _ => S = ⊤
  top_mem' X := by cases X <;> first | rfl | trivial
  pullback_stable' {X Y} S u hS := by
    cases X with
    | A => subst hS; rw [Sieve.pullback_top]; cases Y <;> first | rfl | trivial
    | B =>
      cases Y with
      | A =>
        apply sieve_eq_top_of_id
        rw [Sieve.pullback_apply, Category.id_comp]
        exact mem_of_B (by decide) u hS
      | B =>
        have heq : u = 𝟙 Obj.B := by change Unit at u; cases u; rfl
        rw [heq, Sieve.pullback_id]
        exact hS
      | C => change Empty at u; exact Empty.elim u
      | D => change Empty at u; exact Empty.elim u
    | C => subst hS; rw [Sieve.pullback_top]; cases Y <;> first | rfl | trivial
    | D =>
      cases Y with
      | A =>
        apply sieve_eq_top_of_id
        rw [Sieve.pullback_apply, Category.id_comp]
        exact mem_of_D (by decide) u hS
      | B =>
        change (Sieve.pullback u S).arrows fAB
        rw [Sieve.pullback_apply]
        exact mem_of_D (by decide) (fAB ≫ u) hS
      | C =>
        apply sieve_eq_top_of_id
        rw [Sieve.pullback_apply, Category.id_comp]
        exact mem_of_D (by decide) u hS
      | D =>
        have heq : u = 𝟙 Obj.D := by change Unit at u; cases u; rfl
        rw [heq, Sieve.pullback_id]
        exact hS
  transitive' {X} S hS R hR := by
    cases X with
    | A => subst hS; have h1 := @hR Obj.A (𝟙 Obj.A) trivial; simpa using h1
    | B =>
      have h1 := @hR Obj.A fAB hS
      dsimp at h1
      have hid : (R.pullback fAB) (𝟙 Obj.A) := by rw [h1]; trivial
      rw [Sieve.pullback_apply, Category.id_comp] at hid
      exact hid
    | C => subst hS; have h1 := @hR Obj.C (𝟙 Obj.C) trivial; simpa using h1
    | D =>
      have h1 := @hR Obj.C hCD hS
      dsimp at h1
      have hid : (R.pullback hCD) (𝟙 Obj.C) := by rw [h1]; trivial
      rw [Sieve.pullback_apply, Category.id_comp] at hid
      exact hid

private lemma sup_le_Ju : J₁ ⊔ J₂ ≤ Jᵤ := by
  refine sup_le ?_ ?_
  · intro X S hS
    cases X <;> first | exact hS | (subst hS; simp [Jᵤ])
  · intro X S hS
    cases X <;> first | exact hS | (subst hS; simp [Jᵤ])

private lemma twoStage_hold :
    ∀ (X : Obj) (S : Sieve X), S ∈ (J₁ ⊔ J₂) X → OMA.S_mo_80074.TwoStage J₁ J₂ S := by
  intro X S hS
  have hJu : S ∈ Jᵤ X := sup_le_Ju X hS
  cases X with
  | A =>
    change S = ⊤ at hJu
    subst hJu
    refine ⟨⊤, J₂.top_mem _, fun Y f _ => ?_⟩
    simp [J₁]
  | B =>
    change S fAB at hJu
    refine ⟨S, hJu, fun Y f hf => ?_⟩
    have htop : S.pullback f = ⊤ := by
      apply sieve_eq_top_of_id
      rw [Sieve.pullback_apply, Category.id_comp]
      exact hf
    rw [htop]
    exact J₁.top_mem Y
  | C =>
    change S = ⊤ at hJu
    subst hJu
    refine ⟨⊤, J₂.top_mem _, fun Y f _ => ?_⟩
    simp [J₁]
  | D =>
    change S hCD at hJu
    refine ⟨⊤, J₂.top_mem _, fun Y f _ => J₁.pullback_stable f hJu⟩

def objF : Obj → Type
  | .A => Unit
  | .B => Bool
  | .C => Unit
  | .D => Empty

def mapF : {X Y : Obj} → (X ⟶ Y) → objF Y → objF X
  | .A, .A, _ => fun x => x
  | .A, .B, _ => fun _ => ()
  | .A, .C, _ => fun _ => ()
  | .A, .D, _ => Empty.elim
  | .B, .B, _ => fun x => x
  | .B, .C, u => fun _ => u
  | .B, .D, _ => Empty.elim
  | .C, .C, _ => fun x => x
  | .C, .D, _ => Empty.elim
  | .D, .D, _ => Empty.elim
  | .B, .A, u => Empty.elim u
  | .C, .A, u => Empty.elim u
  | .C, .B, u => Empty.elim u
  | .D, .A, u => Empty.elim u
  | .D, .B, u => Empty.elim u
  | .D, .C, u => Empty.elim u

private lemma mapF_id (X : Obj) : mapF (𝟙 X) = id := by
  cases X <;> funext x <;> first | rfl | exact Empty.elim x

private lemma mapF_comp {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z) :
    mapF (compHom f g) = mapF f ∘ mapF g := by
  cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> funext x <;>
    first | rfl | exact Empty.elim x

def F : Objᵒᵖ ⥤ Type where
  obj X := objF X.unop
  map {X Y} f := TypeCat.ofHom (mapF f.unop)
  map_id X := by ext x; exact congrFun (mapF_id X.unop) x
  map_comp {X Y Z} f g := by ext x; exact congrFun (mapF_comp g.unop f.unop) x

def objG : Obj → Type
  | .A => Unit
  | .B => Unit
  | .C => Unit
  | .D => Empty

def mapG : {X Y : Obj} → (X ⟶ Y) → objG Y → objG X
  | .A, .A, _ => fun x => x
  | .A, .B, _ => fun x => x
  | .A, .C, _ => fun x => x
  | .A, .D, _ => Empty.elim
  | .B, .B, _ => fun x => x
  | .B, .C, _ => fun x => x
  | .B, .D, _ => Empty.elim
  | .C, .C, _ => fun x => x
  | .C, .D, _ => Empty.elim
  | .D, .D, _ => Empty.elim
  | .B, .A, u => Empty.elim u
  | .C, .A, u => Empty.elim u
  | .C, .B, u => Empty.elim u
  | .D, .A, u => Empty.elim u
  | .D, .B, u => Empty.elim u
  | .D, .C, u => Empty.elim u

private lemma mapG_id (X : Obj) : mapG (𝟙 X) = id := by
  cases X <;> funext x <;> first | rfl | exact Empty.elim x

private lemma mapG_comp {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z) :
    mapG (compHom f g) = mapG f ∘ mapG g := by
  cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> funext x <;>
    first | rfl | exact Empty.elim x

def G : Objᵒᵖ ⥤ Type where
  obj X := objG X.unop
  map {X Y} f := TypeCat.ofHom (mapG f.unop)
  map_id X := by ext x; exact congrFun (mapG_id X.unop) x
  map_comp {X Y Z} f g := by ext x; exact congrFun (mapG_comp g.unop f.unop) x

def etaApp : (X : Obj) → objF X → objG X
  | .A => fun _ => ()
  | .B => fun _ => ()
  | .C => fun _ => ()
  | .D => id

private lemma etaApp_nat {X Y : Obj} (f : Hom X Y) :
    etaApp X ∘ mapF f = mapG f ∘ etaApp Y := by
  cases X <;> cases Y <;> cases f <;> funext x <;> first | rfl | exact Empty.elim x

def eta : F ⟶ G where
  app X := TypeCat.ofHom (etaApp X.unop)
  naturality {X Y} f := by ext x; exact congrFun (etaApp_nat f.unop) x

private lemma F_isSheaf_J₁ : Presheaf.IsSheaf J₁ F := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS
  cases X with
  | A => change S = ⊤ at hS; subst hS; exact Presieve.isSheafFor_top F
  | B => change S = ⊤ at hS; subst hS; exact Presieve.isSheafFor_top F
  | C => change S = ⊤ at hS; subst hS; exact Presieve.isSheafFor_top F
  | D =>
    change S hCD at hS
    intro x hx
    have hcomp := hx (gBC false) (gBC true) hS hS (by rfl)
    change false = true at hcomp
    cases hcomp

private lemma G_isSheaf_J₂ : Presheaf.IsSheaf J₂ G := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS
  cases X with
  | A => change S = ⊤ at hS; subst hS; exact Presieve.isSheafFor_top G
  | C => change S = ⊤ at hS; subst hS; exact Presieve.isSheafFor_top G
  | D => change S = ⊤ at hS; subst hS; exact Presieve.isSheafFor_top G
  | B =>
    change S fAB at hS
    intro x _
    refine ⟨(), ?_, fun y _ => Subsingleton.elim (α := Unit) y ()⟩
    intro Y u hu
    cases Y with
    | A => exact Subsingleton.elim (α := Unit) _ _
    | B => exact Subsingleton.elim (α := Unit) _ _
    | C => change Empty at u; exact Empty.elim u
    | D => change Empty at u; exact Empty.elim u

def sieveB : Sieve Obj.B where
  arrows Y _ := Y = .A
  downward_closed {Y Z _} hf g := by
    cases Y with
    | A =>
      cases Z with
      | A => rfl
      | B => change Empty at g; exact Empty.elim g
      | C => change Empty at g; exact Empty.elim g
      | D => change Empty at g; exact Empty.elim g
    | B => exact absurd hf (by decide)
    | C => exact absurd hf (by decide)
    | D => exact absurd hf (by decide)

def sieveD : Sieve Obj.D where
  arrows Y _ := Y ≠ .D
  downward_closed {Y Z _} hf g hZ := by
    subst hZ
    cases Y with
    | A => change Empty at g; exact Empty.elim g
    | B => change Empty at g; exact Empty.elim g
    | C => change Empty at g; exact Empty.elim g
    | D => exact hf rfl

private lemma not_isSheaf_J₁_sheafify : ¬ Presheaf.IsSheaf J₁ (J₂.sheafify F) := by
  intro hJ₁
  have hJ₁' : Presieve.IsSheaf J₁ (J₂.sheafify F) :=
    (isSheaf_iff_isSheaf_of_type J₁ (J₂.sheafify F)).1 hJ₁
  have hJ₂' : Presieve.IsSheaf J₂ (J₂.sheafify F) :=
    (isSheaf_iff_isSheaf_of_type J₂ (J₂.sheafify F)).1 (J₂.sheafify_isSheaf F)
  let s : (J₂.sheafify F).obj (op Obj.C) := (J₂.toSheafify F).app (op Obj.C) ()
  let s₀ : (J₂.sheafify F).obj (op Obj.B) := (J₂.sheafify F).map (gBC false).op s
  let s₁ : (J₂.sheafify F).obj (op Obj.B) := (J₂.sheafify F).map (gBC true).op s
  have hs_eq : s₀ = s₁ := by
    have hB : sieveB ∈ J₂ Obj.B := rfl
    have hsep : Presieve.IsSeparatedFor (J₂.sheafify F) sieveB.arrows :=
      (hJ₂' sieveB hB).isSeparatedFor
    let y : Presieve.FamilyOfElements (J₂.sheafify F) sieveB.arrows :=
      fun _ u _ => (J₂.sheafify F).map u.op s₀
    have ha₀ : y.IsAmalgamation s₀ := fun _ _ _ => rfl
    have ha₁ : y.IsAmalgamation s₁ := by
      intro Y u hu
      cases Y with
      | A =>
        have heq : u = fAB := by change Unit at u; cases u; rfl
        rw [heq]
        dsimp [y, s₀, s₁]
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        have hcomp : (gBC false).op ≫ fAB.op = (gBC true).op ≫ fAB.op := by
          rw [← op_comp, ← op_comp]
          rfl
        rw [hcomp]
      | B => exact absurd hu (by simp [sieveB])
      | C => change Empty at u; exact Empty.elim u
      | D => change Empty at u; exact Empty.elim u
    exact hsep y s₀ s₁ ha₀ ha₁
  have hD : sieveD ∈ J₁ Obj.D := by intro h; cases h
  let x : Presieve.FamilyOfElements (J₂.sheafify F) sieveD.arrows :=
    fun Y _ h => match Y with
      | .A => (J₂.sheafify F).map ac.op s
      | .B => s₀
      | .C => s
      | .D => False.elim (h rfl)
  have x_pull : ∀ {Y Z : Obj} (g : Z ⟶ Y) (f : Y ⟶ Obj.D) (h : sieveD f),
      (J₂.sheafify F).map g.op (x f h) = x (g ≫ f) (sieveD.downward_closed h g) := by
    intro Y Z g f h
    cases Z with
    | A =>
      cases Y with
      | A =>
        have hg : g = 𝟙 Obj.A := by change Unit at g; cases g; rfl
        rw [hg, op_id, Functor.map_id_apply]
      | B =>
        have hg : g = fAB := by change Unit at g; cases g; rfl
        rw [hg]
        dsimp [x, s₀]
        rw [← Functor.map_comp_apply]
        have hc : (gBC false).op ≫ fAB.op = ac.op := by rw [← op_comp]; rfl
        rw [hc]
      | C =>
        have hg : g = ac := by change Unit at g; cases g; rfl
        rw [hg]
      | D => exact absurd rfl h
    | B =>
      cases Y with
      | A => change Empty at g; exact Empty.elim g
      | B =>
        have hg : g = 𝟙 Obj.B := by change Unit at g; cases g; rfl
        rw [hg, op_id, Functor.map_id_apply]
      | C =>
        change Bool at g
        cases g
        · rfl
        · exact hs_eq.symm
      | D => exact absurd rfl h
    | C =>
      cases Y with
      | A => change Empty at g; exact Empty.elim g
      | B => change Empty at g; exact Empty.elim g
      | C =>
        have hg : g = 𝟙 Obj.C := by change Unit at g; cases g; rfl
        rw [hg, op_id, Functor.map_id_apply]
      | D => exact absurd rfl h
    | D =>
      cases Y with
      | A => change Empty at g; exact Empty.elim g
      | B => change Empty at g; exact Empty.elim g
      | C => change Empty at g; exact Empty.elim g
      | D => exact absurd rfl h
  have hx : x.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ _
    rw [x_pull g₁ f₁ h₁, x_pull g₂ f₂ h₂]
    cases Z <;> rfl
  obtain ⟨t, _, _⟩ := hJ₁' sieveD hD x hx
  let ψ := J₂.sheafifyLift eta G_isSheaf_J₂
  exact Empty.elim (ψ.app (op Obj.D) t)

private lemma disproof_main : ¬ (∀ (C : Type) [SmallCategory C] (J₁ J₂ : GrothendieckTopology C),
      (∀ (X : C) (S : Sieve X), S ∈ (J₁ ⊔ J₂) X → OMA.S_mo_80074.TwoStage J₁ J₂ S) →
      ∀ (F : Cᵒᵖ ⥤ Type), Presheaf.IsSheaf J₁ F →
        Presheaf.IsSheaf J₁ (J₂.sheafify F) ∧
        Presheaf.IsSheaf (J₁ ⊔ J₂) (J₂.sheafify F)) := by
  intro hmain
  have hres := (hmain Obj J₁ J₂ twoStage_hold F F_isSheaf_J₁).1
  exact not_isSheaf_J₁_sheafify hres

end OMA.P_mo_80074

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80074.main) :=
  OMA.P_mo_80074.disproof_main
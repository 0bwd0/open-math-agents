import OMAStatements.S_mo_270718

namespace OMA.X_mo_270718

open OMA.S_mo_270718 CategoryTheory

variable {G H : Type} [Group G] [Group H]
variable (φ : H →* MulAut G)

theorem applyAction_one (P : Action PartOrd G) (x : P.V) :
    applyAction P 1 x = x := by
  unfold applyAction
  rw [Action.ρ_one]
  rfl

theorem applyAction_mul (P : Action PartOrd G) (g h : G) (x : P.V) :
    applyAction P (g * h) x = applyAction P g (applyAction P h x) := by
  unfold applyAction
  rw [map_mul, End.mul_def]
  rfl

/-- Reindex the H-family and act by a twisted G-element in each coordinate. -/
def act (P : Action PartOrd G) (Q : Action PartOrd H) (s : G ⋊[φ] H) :
    ((H → P.V) × Q.V) →o ((H → P.V) × Q.V) where
  toFun p := (fun t => (applyAction P (φ t⁻¹ s.left)) (p.1 (s.right⁻¹ * t)), (applyAction Q s.right) p.2)
  monotone' := by
    intro p q hp
    exact ⟨fun t => (applyAction P (φ t⁻¹ s.left)).monotone (hp.1 (s.right⁻¹ * t)),
      (applyAction Q s.right).monotone hp.2⟩

def action (P : Action PartOrd G) (Q : Action PartOrd H) :
    Action PartOrd (G ⋊[φ] H) where
  V := PartOrd.of ((H → P.V) × Q.V)
  ρ :=
    { toFun := fun s => PartOrd.ofHom (act φ P Q s)
      map_one' := by
        apply PartOrd.ext
        intro p
        apply Prod.ext
        · funext t
          change (applyAction P (φ t⁻¹ 1)) (p.1 (1⁻¹ * t)) = p.1 t
          simp [applyAction_one]
        · change (applyAction Q 1) p.2 = p.2
          simp [applyAction_one]
      map_mul' := by
        intro s r
        apply PartOrd.ext
        intro p
        rw [End.mul_def, PartOrd.comp_apply]
        apply Prod.ext
        · funext t
          change (applyAction P (φ t⁻¹ (s * r).left)) (p.1 ((s * r).right⁻¹ * t)) =
            (applyAction P (φ t⁻¹ s.left))
              ((applyAction P (φ (s.right⁻¹ * t)⁻¹ r.left)) (p.1 (r.right⁻¹ * (s.right⁻¹ * t))))
          simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul,
            mul_inv_rev, inv_inv, MulAut.mul_apply, applyAction_mul, mul_assoc]
        · change (applyAction Q (s * r).right) p.2 = (applyAction Q s.right) ((applyAction Q r.right) p.2)
          simp only [SemidirectProduct.mul_right, applyAction_mul] }

def actionMap {P R : Action PartOrd G} {Q S : Action PartOrd H}
    (f : P ⟶ R) (g : Q ⟶ S) : action φ P Q ⟶ action φ R S where
  hom := PartOrd.ofHom
    { toFun := fun p => (fun t => f.hom (p.1 t), g.hom p.2)
      monotone' := fun _ _ hp =>
        ⟨fun t => f.hom.hom.monotone (hp.1 t), g.hom.hom.monotone hp.2⟩ }
  comm := by
    intro s
    apply PartOrd.ext
    intro p
    apply Prod.ext
    · funext t
      exact congrArg (fun q : P.V ⟶ R.V => q (p.1 (s.right⁻¹ * t)))
        (f.comm (φ t⁻¹ s.left))
    · exact congrArg (fun q : Q.V ⟶ S.V => q p.2) (g.comm s.right)

def combine : (Action PartOrd G × Action PartOrd H) ⥤ Action PartOrd (G ⋊[φ] H) where
  obj X := action φ X.1 X.2
  map f := actionMap φ f.1 f.2
  map_id X := by
    apply Action.hom_ext
    apply PartOrd.ext
    intro p
    rfl
  map_comp f g := by
    apply Action.hom_ext
    apply PartOrd.ext
    intro p
    rfl

end OMA.X_mo_270718

open OMA.X_mo_270718

theorem OMA.solution : type_of% @OMA.S_mo_270718.main := by
  intro G H _ _ _ _ _ _ _ _ φ _
  exact ⟨combine φ, fun _ _ => ⟨OrderIso.refl _, fun _ _ => rfl⟩⟩

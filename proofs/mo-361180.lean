import OMAStatements.S_mo_361180
import Mathlib

open CategoryTheory OMA.S_mo_361180

private lemma minimalCubeHom_ext {m n : MinimalCube} {f g : MinimalCubeHom m n}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

private lemma cartesianCubeHom_ext {m n : CartesianCube} {f g : CartesianCubeHom m n}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

private lemma minimalCube_retraction_unique {a b : MinimalCube}
    (s : a ⟶ b) (r₁ r₂ : b ⟶ a)
    (h₁ : s ≫ r₁ = 𝟙 a) (h₂ : s ≫ r₂ = 𝟙 a) : r₁ = r₂ := by
  apply minimalCubeHom_ext
  funext y i
  have hr₁ : ∀ x, r₁.toFun (s.toFun x) i = x i := fun x =>
    congrFun (congrFun (congrArg MinimalCubeHom.toFun h₁) x) i
  have hr₂ : ∀ x, r₂.toFun (s.toFun x) i = x i := fun x =>
    congrFun (congrFun (congrArg MinimalCubeHom.toFun h₂) x) i
  have hj₁ : ∃ j₁, ∀ z, r₁.toFun z i = z j₁ := by
    rcases r₁.coord i with ⟨c, hc⟩ | ⟨j₁, hj₁⟩
    · exfalso
      have h := hr₁ (fun _ => !c)
      simp [hc] at h
    · exact ⟨j₁, hj₁⟩
  have hj₂ : ∃ j₂, ∀ z, r₂.toFun z i = z j₂ := by
    rcases r₂.coord i with ⟨c, hc⟩ | ⟨j₂, hj₂⟩
    · exfalso
      have h := hr₂ (fun _ => !c)
      simp [hc] at h
    · exact ⟨j₂, hj₂⟩
  rcases hj₁ with ⟨j₁, hj₁⟩
  rcases hj₂ with ⟨j₂, hj₂⟩
  have hs₁ : ∀ x, s.toFun x j₁ = x i := fun x => by simpa [hj₁] using hr₁ x
  have hs₂ : ∀ x, s.toFun x j₂ = x i := fun x => by simpa [hj₂] using hr₂ x
  have hjeq : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · exact absurd (s.strictMono_proj hlt hs₁ hs₂) (lt_irrefl i)
    · exact heq
    · exact absurd (s.strictMono_proj hgt hs₂ hs₁) (lt_irrefl i)
  rw [hj₁, hj₂, hjeq]

private lemma not_exists_faithful_minimalCube :
    ¬ ∃ F : MinimalCubeᵒᵖ ⥤ MinimalCube, F.Faithful := by
  rintro ⟨F, hF⟩
  let δ₀ : MinimalCube.mk 0 ⟶ MinimalCube.mk 1 :=
    { toFun := fun _ _ => false
      coord := fun _ => Or.inl ⟨false, fun _ => rfl⟩
      strictMono_proj := fun {j₁ j₂ i₁} _ _ _ => absurd i₁.isLt (Nat.not_lt_zero _) }
  let δ₁ : MinimalCube.mk 0 ⟶ MinimalCube.mk 1 :=
    { toFun := fun _ _ => true
      coord := fun _ => Or.inl ⟨true, fun _ => rfl⟩
      strictMono_proj := fun {j₁ j₂ i₁} _ _ _ => absurd i₁.isLt (Nat.not_lt_zero _) }
  let σ : MinimalCube.mk 1 ⟶ MinimalCube.mk 0 :=
    { toFun := fun _ i => nomatch i
      coord := fun i => nomatch i
      strictMono_proj := fun {j₁} _ _ _ => nomatch j₁ }
  have h₀ : δ₀ ≫ σ = 𝟙 (MinimalCube.mk 0) := by
    apply minimalCubeHom_ext
    funext x i
    exact nomatch i
  have h₁ : δ₁ ≫ σ = 𝟙 (MinimalCube.mk 0) := by
    apply minimalCubeHom_ext
    funext x i
    exact nomatch i
  have hop₀ : F.map σ.op ≫ F.map δ₀.op = 𝟙 (F.obj (Opposite.op (MinimalCube.mk 0))) := by
    rw [← F.map_comp, ← op_comp, h₀, op_id, F.map_id]
  have hop₁ : F.map σ.op ≫ F.map δ₁.op = 𝟙 (F.obj (Opposite.op (MinimalCube.mk 0))) := by
    rw [← F.map_comp, ← op_comp, h₁, op_id, F.map_id]
  have heq : F.map δ₀.op = F.map δ₁.op :=
    minimalCube_retraction_unique (F.map σ.op) (F.map δ₀.op) (F.map δ₁.op) hop₀ hop₁
  have hδop : δ₀.op = δ₁.op := hF.map_injective heq
  have hδ : δ₀ = δ₁ := congrArg Quiver.Hom.unop hδop
  have hfalse : false = true :=
    congrFun (congrFun (congrArg MinimalCubeHom.toFun hδ) (fun i => nomatch i)) ⟨0, Nat.zero_lt_one⟩
  exact Bool.false_ne_true hfalse

private noncomputable def cubeEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

private noncomputable def cartesianCubeOpEmbed : CartesianCubeᵒᵖ ⥤ CartesianCube where
  obj X := ⟨2 ^ X.unop.dim⟩
  map {X Y} f :=
    { toFun := fun φ j => φ (cubeEquiv X.unop.dim (f.unop.toFun ((cubeEquiv Y.unop.dim).symm j)))
      coord := fun j =>
        Or.inr ⟨cubeEquiv X.unop.dim (f.unop.toFun ((cubeEquiv Y.unop.dim).symm j)), fun _ => rfl⟩ }
  map_id X := by
    apply cartesianCubeHom_ext
    funext φ j
    simp [CategoryStruct.id]
  map_comp {X Y Z} f g := by
    apply cartesianCubeHom_ext
    funext φ k
    simp [CategoryStruct.comp]

private lemma exists_embedding_cartesianCube :
    ∃ F : CartesianCubeᵒᵖ ⥤ CartesianCube,
      Function.Injective F.obj ∧ F.Faithful ∧ ¬ F.Full := by
  refine ⟨cartesianCubeOpEmbed, ?_, ?_, ?_⟩
  · intro X Y hXY
    have hpow : 2 ^ X.unop.dim = 2 ^ Y.unop.dim := congrArg CartesianCube.dim hXY
    have hdim : X.unop.dim = Y.unop.dim := Nat.pow_right_injective (by norm_num) hpow
    cases X with
    | op x =>
      cases Y with
      | op y =>
        cases x
        cases y
        cases hdim
        rfl
  · refine ⟨fun {X Y} {f g} hfg => ?_⟩
    apply Quiver.Hom.unop_inj
    apply cartesianCubeHom_ext
    funext y
    let j : Fin (cartesianCubeOpEmbed.obj Y).dim := cubeEquiv Y.unop.dim y
    let i : Fin (cartesianCubeOpEmbed.obj X).dim := cubeEquiv X.unop.dim (f.unop.toFun y)
    have h := congrFun (congrFun (congrArg CartesianCubeHom.toFun hfg) (fun k => decide (k = i))) j
    simp only [cartesianCubeOpEmbed, j, Equiv.symm_apply_apply, i, decide_true] at h
    have heq : cubeEquiv X.unop.dim (g.unop.toFun y) = cubeEquiv X.unop.dim (f.unop.toFun y) :=
      of_decide_eq_true h.symm
    exact ((cubeEquiv X.unop.dim).injective heq).symm
  · intro hFull
    let c0 : cartesianCubeOpEmbed.obj (Opposite.op ⟨0⟩) ⟶
        cartesianCubeOpEmbed.obj (Opposite.op ⟨0⟩) :=
      { toFun := fun _ _ => false
        coord := fun _ => Or.inl ⟨false, fun _ => rfl⟩ }
    obtain ⟨f, hf⟩ := hFull.map_surjective c0
    have h := congrFun (congrFun (congrArg CartesianCubeHom.toFun hf) (fun _ => true))
      ⟨0, by simp [cartesianCubeOpEmbed]⟩
    simp [cartesianCubeOpEmbed, c0] at h

theorem OMA.solution : type_of% @OMA.S_mo_361180.main :=
  ⟨not_exists_faithful_minimalCube, exists_embedding_cartesianCube⟩

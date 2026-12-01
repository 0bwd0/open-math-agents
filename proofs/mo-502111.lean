import OMAStatements.S_mo_502111
import Mathlib
open CategoryTheory OMA.S_mo_502111
private def predF : ℕ ⥤ ℕ where
  obj n := n - 1
  map f := homOfLE (Nat.sub_le_sub_right (leOfHom f) 1)
private def succG : ℕ ⥤ ℕ where
  obj n := n+1
  map f := homOfLE (Nat.add_le_add_right (leOfHom f) 1)
private def adjNat : predF ⊣ succG := Adjunction.mkOfHomEquiv {
  homEquiv := fun n m => {
    toFun := fun f => homOfLE (by have h : n - 1 ≤ m := leOfHom f; change n ≤ m+1; omega)
    invFun := fun f => homOfLE (by have h : n ≤ m+1 := leOfHom f; change n - 1 ≤ m; omega)
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }
  homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
  homEquiv_naturality_right := by intros; apply Subsingleton.elim }
theorem OMA.solution : type_of% @OMA.S_mo_502111.main := by
  constructor
  · refine ⟨ℕ, ℕ, inferInstance, inferInstance, predF, succG, ⟨adjNat⟩, ⟨fun _ => Subsingleton.elim _ _⟩, ?_, ⟨fun _ => Subsingleton.elim _ _⟩, ?_⟩
    · constructor
      intro a b f
      have h : a+1 ≤ b+1 := leOfHom f
      exact ⟨homOfLE (by omega), Subsingleton.elim _ _⟩
    · intro h
      have f : predF.obj 1 ⟶ predF.obj 0 := homOfLE (by decide)
      have hn : 1 ≤ (0 : ℕ) := leOfHom (predF.preimage f)
      omega
  · intro C _ D _ W L _ R adj
    constructor
    · intro h X Y f g hfg
      refine ⟨R.obj (L.obj Y), adj.unit.app Y, ?_, ?_⟩
      · intro A B w hw
        have := Localization.inverts L W w hw
        let e := adj.homEquiv B (L.obj Y)
        let d := adj.homEquiv A (L.obj Y)
        have eqn (k : B ⟶ R.obj (L.obj Y)) : w ≫ k = d (L.map w ≫ e.symm k) := by
          simp [e, d, adj.homEquiv_naturality_left]
        have p : Function.Bijective (fun t : L.obj B ⟶ L.obj Y => L.map w ≫ t) := ⟨fun _ _ hh => (cancel_epi _).mp hh, fun t => ⟨inv (L.map w) ≫ t, by simp⟩⟩
        exact (show (fun k : B ⟶ R.obj (L.obj Y) => w ≫ k) = d ∘ (fun t => L.map w ≫ t) ∘ e.symm from funext eqn) ▸ d.bijective.comp (p.comp e.symm.bijective)
      · intro hh
        apply hfg
        apply L.map_injective
        apply (adj.homEquiv X (L.obj Y)).injective
        simpa [Adjunction.homEquiv_unit] using hh
    · intro sep
      constructor
      intro X Y f g h
      by_contra hn
      obtain ⟨T, k, ht, hk⟩ := sep f g hn
      let H := (yoneda.obj T).rightOp
      have hi : W.IsInvertedBy H := by
        intro A B w hw
        change IsIso (((yoneda.obj T).map w.op).op)
        have : IsIso ((yoneda.obj T).map w.op) := (isIso_iff_bijective _).mpr (ht w hw)
        infer_instance
      let e := Localization.fac H hi L
      have hm : H.map f = H.map g := by
        apply (cancel_epi (e.hom.app X)).mp
        rw [← e.hom.naturality f, ← e.hom.naturality g]
        simp only [Functor.comp_map, h]
      apply hk
      change (H.map f).unop k = (H.map g).unop k
      rw [hm]

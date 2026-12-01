import OMAStatements.S_mo_418590
import Mathlib

open OMA.S_mo_418590

private def eqFlag (p : Bool × Bool) : Bool :=
  p.1 == p.2

private def counterexample : TopGroupoid where
  Obj := Bool
  Mor := Bool × Bool
  topObj := ⊤
  topMor := TopologicalSpace.induced eqFlag ⊥
  src := Prod.fst
  tgt := Prod.snd
  id x := (x, x)
  inv p := (p.2, p.1)
  comp p := (p.1.1.1, p.1.2.2)
  src_id _ := rfl
  tgt_id _ := rfl
  src_comp _ := rfl
  tgt_comp _ := rfl
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ _ _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl
  continuous_src := continuous_top
  continuous_tgt := continuous_top
  continuous_id := by
    rw [continuous_induced_rng]
    have hconst : (eqFlag ∘ fun x : Bool => (x, x)) = fun _ => true := by
      funext x
      cases x <;> rfl
    rw [hconst]
    exact @continuous_const _ _ ⊤ ⊥ true
  continuous_inv := by
    rw [continuous_induced_rng]
    have hinv : (eqFlag ∘ fun p : Bool × Bool => (p.2, p.1)) = eqFlag := by
      funext ⟨a, b⟩
      cases a <;> cases b <;> rfl
    rw [hinv]
    exact @continuous_induced_dom _ _ eqFlag ⊥
  continuous_comp := by
    rw [continuous_induced_rng]
    let tMor : TopologicalSpace (Bool × Bool) := TopologicalSpace.induced eqFlag ⊥
    let tProd : TopologicalSpace ((Bool × Bool) × (Bool × Bool)) :=
      @instTopologicalSpaceProd _ _ tMor tMor
    let tSub : TopologicalSpace {p : (Bool × Bool) × (Bool × Bool) // p.1.2 = p.2.1} :=
      @instTopologicalSpaceSubtype _ _ tProd
    have hsub : @Continuous {p : (Bool × Bool) × (Bool × Bool) // p.1.2 = p.2.1}
        ((Bool × Bool) × (Bool × Bool)) tSub tProd Subtype.val :=
      @continuous_subtype_val _ tProd _
    have h1 : @Continuous _ Bool tSub ⊥ (fun p => eqFlag p.1.1) :=
      @Continuous.comp _ _ _ tSub tMor ⊥ (fun p => p.1.1) eqFlag
        (@continuous_induced_dom _ _ eqFlag ⊥)
        (@Continuous.comp _ _ _ tSub tProd tMor Subtype.val Prod.fst
          (@continuous_fst _ _ tMor tMor) hsub)
    have h2 : @Continuous _ Bool tSub ⊥ (fun p => eqFlag p.1.2) :=
      @Continuous.comp _ _ _ tSub tMor ⊥ (fun p => p.1.2) eqFlag
        (@continuous_induced_dom _ _ eqFlag ⊥)
        (@Continuous.comp _ _ _ tSub tProd tMor Subtype.val Prod.snd
          (@continuous_snd _ _ tMor tMor) hsub)
    have hpair : @Continuous _ (Bool × Bool) tSub (@instTopologicalSpaceProd _ _ ⊥ ⊥)
        (fun p => (eqFlag p.1.1, eqFlag p.1.2)) := by
      let _ : TopologicalSpace {p : (Bool × Bool) × (Bool × Bool) // p.1.2 = p.2.1} := tSub
      let _ : TopologicalSpace Bool := ⊥
      exact h1.prodMk h2
    have hbeq : @Continuous (Bool × Bool) Bool (@instTopologicalSpaceProd _ _ ⊥ ⊥) ⊥
        (fun q => q.1 == q.2) := by
      clear tMor tProd tSub hsub h1 h2 hpair
      let _ : TopologicalSpace Bool := ⊥
      have _ : DiscreteTopology Bool := ⟨rfl⟩
      exact continuous_of_discreteTopology
    have hcomp : @Continuous _ Bool tSub ⊥ (fun p => eqFlag p.1.1 == eqFlag p.1.2) :=
      @Continuous.comp _ _ _ tSub (@instTopologicalSpaceProd _ _ ⊥ ⊥) ⊥ _ _ hbeq hpair
    have heq : (eqFlag ∘ fun p : {p : (Bool × Bool) × (Bool × Bool) // p.1.2 = p.2.1} =>
        (p.1.1.1, p.1.2.2)) = fun p => eqFlag p.1.1 == eqFlag p.1.2 := by
      funext ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hbc⟩
      dsimp at hbc
      subst hbc
      cases a <;> cases b <;> cases d <;> rfl
    rw [heq]
    exact hcomp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418590.main) := by
  intro h
  have hinsep_all : ∀ x y : Bool, @Inseparable Bool ⊤ x y := by
    let _ : TopologicalSpace Bool := ⊤
    have _ : IndiscreteTopology Bool := ⟨rfl⟩
    exact TopologicalSpace.indiscrete_iff_forall_inseparable.mp inferInstance
  have hinsep : ∀ x y : counterexample.Obj, counterexample.IsIsoObj x y →
      @Inseparable counterexample.Obj counterexample.topObj x y :=
    fun x y _ => hinsep_all x y
  obtain ⟨H, hSkel, ⟨e⟩⟩ := h counterexample hinsep
  have hiso : H.IsIsoObj (e.toFun.obj false) (e.toFun.obj true) :=
    ⟨e.toFun.mor (false, true), e.toFun.map_src (false, true), e.toFun.map_tgt (false, true)⟩
  have hobj : e.toFun.obj false = e.toFun.obj true := hSkel _ _ hiso
  have hflag_cont : @Continuous Bool Bool ⊤ ⊥ (eqFlag ∘ e.unitIso.app) :=
    (continuous_induced_rng (f := eqFlag) (g := e.unitIso.app) (t₁ := ⊤) (t₂ := ⊥)).mp
      e.unitIso.continuous_app
  have hinsep_img : @Inseparable Bool ⊥
      (eqFlag (e.unitIso.app false)) (eqFlag (e.unitIso.app true)) :=
    @Inseparable.map Bool Bool ⊤ ⊥ false true (eqFlag ∘ e.unitIso.app)
      (hinsep_all false true) hflag_cont
  have hsame : eqFlag (e.unitIso.app false) = eqFlag (e.unitIso.app true) := by
    let _ : TopologicalSpace Bool := ⊥
    have _ : DiscreteTopology Bool := ⟨rfl⟩
    exact hinsep_img.eq
  have hsrc_f : (e.unitIso.app false).1 = e.invFun.obj (e.toFun.obj false) :=
    e.unitIso.src_app false
  have htgt_f : (e.unitIso.app false).2 = false :=
    e.unitIso.tgt_app false
  have hsrc_t : (e.unitIso.app true).1 = e.invFun.obj (e.toFun.obj false) :=
    (e.unitIso.src_app true).trans (congrArg e.invFun.obj hobj.symm)
  have htgt_t : (e.unitIso.app true).2 = true :=
    e.unitIso.tgt_app true
  unfold eqFlag at hsame
  rw [hsrc_f, htgt_f, hsrc_t, htgt_t] at hsame
  cases hc : e.invFun.obj (e.toFun.obj false) <;> simp [hc] at hsame

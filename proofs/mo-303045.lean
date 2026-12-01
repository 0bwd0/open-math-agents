import OMAStatements.S_mo_303045
import Mathlib

open OMA.S_mo_303045

namespace OMA.P_mo_303045

private inductive Sym4 : Type
  | F | G | A | C
  deriving DecidableEq

private abbrev sig4 : Signature where
  Sym := Sym4
  arity
    | .F => 1
    | .G => 1
    | .A => 0
    | .C => 0

private def noArgs : Fin 0 → Term sig4 := fun i => (Nat.not_lt_zero _ i.isLt).elim
private def noVars : Fin 0 → ℕ := fun i => (Nat.not_lt_zero _ i.isLt).elim

private def termA : Term sig4 := .agent .A noArgs
private def termC : Term sig4 := .agent .C noArgs
private def termF (t : Term sig4) : Term sig4 := .agent .F (fun _ => t)
private def termG (t : Term sig4) : Term sig4 := .agent .G (fun _ => t)

private def ruleF : Rule sig4 where
  lhsSym := .F
  rhsSym := .A
  lhsVars := fun _ => 0
  rhsVars := noVars
  body := [⟨.var 0, termC⟩]

private def ruleG : Rule sig4 where
  lhsSym := .G
  rhsSym := .A
  lhsVars := fun _ => 0
  rhsVars := noVars
  body := [⟨.var 0, termC⟩]

private lemma varCountTerm_termC (x : ℕ) : varCountTerm x termC = 0 := by
  simp only [termC, varCountTerm, sig4]
  exact Finset.sum_empty

private lemma varCountEqns_body (x : ℕ) :
    varCountEqns x [⟨.var 0, termC⟩] = if 0 = x then 1 else 0 := by
  simp [varCountEqns, varCountEqn, varCountTerm, varCountTerm_termC]

private lemma valid_ruleF : ValidRule ruleF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j _; exact Fin.ext (by have := i.isLt; have := j.isLt; simp [ruleF] at *; omega)
  · intro i; exact (Nat.not_lt_zero _ i.isLt).elim
  · intro _ j; exact (Nat.not_lt_zero _ j.isLt).elim
  · intro _; simp [ruleF, varCountEqns_body]
  · intro j; exact (Nat.not_lt_zero _ j.isLt).elim
  · intro v hv _
    left
    have h0 : (0 : ℕ) ≠ v := hv ⟨0, by decide⟩
    simp [ruleF, varCountEqns_body, h0]

private lemma valid_ruleG : ValidRule ruleG := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j _; exact Fin.ext (by have := i.isLt; have := j.isLt; simp [ruleG] at *; omega)
  · intro i; exact (Nat.not_lt_zero _ i.isLt).elim
  · intro _ j; exact (Nat.not_lt_zero _ j.isLt).elim
  · intro _; simp [ruleG, varCountEqns_body]
  · intro j; exact (Nat.not_lt_zero _ j.isLt).elim
  · intro v hv _
    left
    have h0 : (0 : ℕ) ≠ v := hv ⟨0, by decide⟩
    simp [ruleG, varCountEqns_body, h0]

private abbrev sys4 : InteractionSystem where
  sig := sig4
  rules := [ruleF, ruleG]
  rules_valid := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact valid_ruleF
    · exact valid_ruleG
  deterministic := by
    intro r₁ hr₁ r₂ hr₂ h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · rfl
    · simp [ruleF, ruleG] at h
    · simp [ruleF, ruleG] at h
    · rfl

private def cfg1 : Config sig4 := ⟨[.var 0], [⟨termF (.var 0), termA⟩]⟩
private def cfg2 : Config sig4 := ⟨[.var 0], [⟨termG (.var 0), termA⟩]⟩
private def cfgC : Config sig4 := ⟨[termC], []⟩

private lemma valid_cfg1 : ValidConfig cfg1 := by
  intro x
  simp only [cfg1, termF, termA, varCountConfig, varCountList, varCountEqns, varCountEqn,
    varCountTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  split_ifs <;> omega

private lemma valid_cfg2 : ValidConfig cfg2 := by
  intro x
  simp only [cfg2, termG, termA, varCountConfig, varCountList, varCountEqns, varCountEqn,
    varCountTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  split_ifs <;> omega

private lemma cfg1_reduces_cfgC : ReducesStar sys4 cfg1 cfgC := by
  have h1 : Step sys4 cfg1 ⟨[.var 0], [⟨.var 0, termC⟩]⟩ := by
    have hstep : Step sys4 cfg1
        ⟨[.var 0], applySubstEqns (fun n => if n = 0 then .var 0 else .var n) ruleF.body ++ []⟩ :=
      @Step.interact sys4 [.var 0] [] ruleF (fun _ => .var 0) noArgs id
        (fun n => if n = 0 then .var 0 else .var n)
        (by simp [sys4])
        Function.injective_id
        (by
          intro v hv _ h2
          have h0 : (0 : ℕ) ≠ v := hv ⟨0, by decide⟩
          have h0' : varCountEqns v ruleF.body = 0 := by
            simp [ruleF, varCountEqns_body, h0]
          omega)
        (by intro _; simp [ruleF])
        (by intro j; exact (Nat.not_lt_zero _ j.isLt).elim)
        (by
          intro v hv _
          have h0 : v ≠ 0 := (hv ⟨0, by decide⟩).symm
          simp [h0])
    have hbody : applySubstEqns (fun n => if n = 0 then .var 0 else .var n) ruleF.body ++ [] =
        [⟨.var 0, termC⟩] := by
      simp only [ruleF, applySubstEqns, applySubstEqn, applySubstTerm, termC, List.map_cons,
        List.map_nil, List.append_nil, ↓reduceIte]
      congr 1
      congr 1
      congr 1
      funext i
      exact (Nat.not_lt_zero _ i.isLt).elim
    rw [hbody] at hstep
    exact hstep
  have h2 : Step sys4 ⟨[.var 0], [⟨.var 0, termC⟩]⟩ cfgC := by
    have hstep : Step sys4 ⟨[.var 0], [⟨.var 0, termC⟩]⟩ ⟨substList 0 termC [.var 0], []⟩ :=
      @Step.collect sys4 [.var 0] 0 termC []
        (by simp [varCountList, varCountTerm])
        (varCountTerm_termC 0)
        (by simp [varCountEqns])
    have hsub : substList 0 termC [.var 0] = [termC] := by
      simp [substList, substTerm, applySubstTerm]
    rw [hsub] at hstep
    exact hstep
  exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)

private lemma cfg2_reduces_cfgC : ReducesStar sys4 cfg2 cfgC := by
  have h1 : Step sys4 cfg2 ⟨[.var 0], [⟨.var 0, termC⟩]⟩ := by
    have hstep : Step sys4 cfg2
        ⟨[.var 0], applySubstEqns (fun n => if n = 0 then .var 0 else .var n) ruleG.body ++ []⟩ :=
      @Step.interact sys4 [.var 0] [] ruleG (fun _ => .var 0) noArgs id
        (fun n => if n = 0 then .var 0 else .var n)
        (by simp [sys4])
        Function.injective_id
        (by
          intro v hv _ h2
          have h0 : (0 : ℕ) ≠ v := hv ⟨0, by decide⟩
          have h0' : varCountEqns v ruleG.body = 0 := by
            simp [ruleG, varCountEqns_body, h0]
          omega)
        (by intro _; simp [ruleG])
        (by intro j; exact (Nat.not_lt_zero _ j.isLt).elim)
        (by
          intro v hv _
          have h0 : v ≠ 0 := (hv ⟨0, by decide⟩).symm
          simp [h0])
    have hbody : applySubstEqns (fun n => if n = 0 then .var 0 else .var n) ruleG.body ++ [] =
        [⟨.var 0, termC⟩] := by
      simp only [ruleG, applySubstEqns, applySubstEqn, applySubstTerm, termC, List.map_cons,
        List.map_nil, List.append_nil, ↓reduceIte]
      congr 1
      congr 1
      congr 1
      funext i
      exact (Nat.not_lt_zero _ i.isLt).elim
    rw [hbody] at hstep
    exact hstep
  have h2 : Step sys4 ⟨[.var 0], [⟨.var 0, termC⟩]⟩ cfgC := by
    have hstep : Step sys4 ⟨[.var 0], [⟨.var 0, termC⟩]⟩ ⟨substList 0 termC [.var 0], []⟩ :=
      @Step.collect sys4 [.var 0] 0 termC []
        (by simp [varCountList, varCountTerm])
        (varCountTerm_termC 0)
        (by simp [varCountEqns])
    have hsub : substList 0 termC [.var 0] = [termC] := by
      simp [substList, substTerm, applySubstTerm]
    rw [hsub] at hstep
    exact hstep
  exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)

private def symEq (a b : Sym4) : ℕ :=
  if a = b then 1 else 0

private def symCountTerm (s : Sym4) : Term sys4.sig → ℕ
  | .var _ => 0
  | .agent s' args => symEq s' s + ∑ i, symCountTerm s (args i)

private def symCountList (s : Sym4) (ts : List (Term sys4.sig)) : ℕ :=
  (ts.map (symCountTerm s)).sum

private def symCountEqn (s : Sym4) (e : Eqn sys4.sig) : ℕ :=
  symCountTerm s e.lhs + symCountTerm s e.rhs

private def symCountEqns (s : Sym4) (Δ : List (Eqn sys4.sig)) : ℕ :=
  (Δ.map (symCountEqn s)).sum

private def symCountConfig (s : Sym4) (c : Config sys4.sig) : ℕ :=
  symCountList s c.interface + symCountEqns s c.eqns

private lemma symCountTerm_rename (s : Sym4) (ρ : ℕ → ℕ) :
    ∀ t : Term sys4.sig, symCountTerm s (renameTerm ρ t) = symCountTerm s t
  | .var _ => rfl
  | .agent s' args => by
      simp only [renameTerm, applySubstTerm, symCountTerm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact symCountTerm_rename s ρ (args i)

private lemma symCountList_rename (s : Sym4) (ρ : ℕ → ℕ) (ts : List (Term sys4.sig)) :
    symCountList s (ts.map (renameTerm ρ)) = symCountList s ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      simp only [symCountList, List.map_cons, List.sum_cons, symCountTerm_rename] at ih ⊢
      omega

private lemma symCountEqns_rename (s : Sym4) (ρ : ℕ → ℕ) (Δ : List (Eqn sys4.sig)) :
    symCountEqns s (Δ.map (renameEqn ρ)) = symCountEqns s Δ := by
  induction Δ with
  | nil => rfl
  | cons e Δ ih =>
      simp only [symCountEqns, symCountEqn, renameEqn, List.map_cons, List.sum_cons,
        symCountTerm_rename] at ih ⊢
      omega

private lemma symCountConfig_rename (s : Sym4) (ρ : ℕ → ℕ) (c : Config sys4.sig) :
    symCountConfig s (renameConfig ρ c) = symCountConfig s c := by
  simp only [symCountConfig, renameConfig]
  rw [symCountList_rename, symCountEqns_rename]

private lemma symCountTerm_subst (s : Sym4) (x : ℕ) (u : Term sys4.sig) :
    ∀ t : Term sys4.sig,
      symCountTerm s (substTerm x u t) = symCountTerm s t + varCountTerm x t * symCountTerm s u
  | .var y => by
      simp only [substTerm, applySubstTerm, symCountTerm, varCountTerm]
      split_ifs <;> simp [symCountTerm]
  | .agent s' args => by
      simp only [substTerm, applySubstTerm, symCountTerm, varCountTerm]
      have hih : ∀ i, symCountTerm s (substTerm x u (args i)) =
          symCountTerm s (args i) + varCountTerm x (args i) * symCountTerm s u :=
        fun i => symCountTerm_subst s x u (args i)
      simp only [substTerm] at hih
      rw [Finset.sum_congr rfl (fun i _ => hih i), Finset.sum_add_distrib, ← Finset.sum_mul]
      omega

private lemma symCountList_subst (s : Sym4) (x : ℕ) (u : Term sys4.sig) (ts : List (Term sys4.sig)) :
    symCountList s (substList x u ts) = symCountList s ts + varCountList x ts * symCountTerm s u := by
  induction ts with
  | nil => simp [symCountList, substList, varCountList]
  | cons t ts ih =>
      simp only [symCountList, substList, varCountList, List.map_cons, List.sum_cons] at ih ⊢
      rw [symCountTerm_subst, ih, Nat.add_mul]
      omega

private lemma symCountEqns_subst (s : Sym4) (x : ℕ) (u : Term sys4.sig) (Δ : List (Eqn sys4.sig)) :
    symCountEqns s (substEqns x u Δ) = symCountEqns s Δ + varCountEqns x Δ * symCountTerm s u := by
  induction Δ with
  | nil => simp [symCountEqns, substEqns, varCountEqns]
  | cons e Δ ih =>
      simp only [symCountEqns, substEqns, varCountEqns, symCountEqn, substEqn, varCountEqn,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [symCountTerm_subst, symCountTerm_subst, ih, Nat.add_mul, Nat.add_mul]
      omega

private lemma symCountEqns_append (s : Sym4) (Δ₁ Δ₂ : List (Eqn sys4.sig)) :
    symCountEqns s (Δ₁ ++ Δ₂) = symCountEqns s Δ₁ + symCountEqns s Δ₂ := by
  simp [symCountEqns, List.map_append, List.sum_append]

private lemma step_symCount {c₁ c₂ : Config sys4.sig} (h : Step sys4 c₁ c₂) :
    symCountConfig .C c₁ ≤ symCountConfig .C c₂ ∧
    (symCountConfig .C c₁ = symCountConfig .C c₂ → symCountConfig .F c₁ = symCountConfig .F c₂) := by
  cases h with
  | perm hperm =>
      have hC : symCountEqns .C _ = symCountEqns .C _ := (hperm.map (symCountEqn .C)).sum_eq
      have hF : symCountEqns .F _ = symCountEqns .F _ := (hperm.map (symCountEqn .F)).sum_eq
      simp [symCountConfig, hC, hF]
  | symm =>
      simp only [symCountConfig, symCountEqns, symCountEqn, List.map_cons, List.sum_cons]
      constructor <;> omega
  | alpha _ _ =>
      simp [symCountConfig_rename]
  | collect hts _ _ =>
      simp only [symCountConfig, symCountList_subst, hts, one_mul, symCountEqns, symCountEqn,
        symCountTerm, List.map_cons, List.sum_cons, zero_add]
      constructor <;> omega
  | indirection _ _ hΔ =>
      simp only [symCountConfig]
      rw [symCountEqns_subst, symCountEqns_subst, hΔ]
      simp only [symCountEqns, symCountEqn, symCountTerm, List.map_cons, List.sum_cons,
        one_mul, zero_add]
      constructor <;> omega
  | @interact ts Δ r args₁ args₂ ρ σ hr _ _ hσ₁ _ _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have h0 : σ 0 = args₁ ⟨0, by decide⟩ := hσ₁ ⟨0, by decide⟩
        have hC : symCountConfig .C ⟨ts, applySubstEqns σ ruleF.body ++ Δ⟩ =
            symCountConfig .C ⟨ts, ⟨.agent ruleF.lhsSym args₁, .agent ruleF.rhsSym args₂⟩ :: Δ⟩ + 1 := by
          simp only [symCountConfig, ruleF, applySubstEqns, applySubstEqn,
            applySubstTerm, termC, symCountEqns, symCountEqn, symCountTerm, symEq,
            List.map_cons, List.map_nil, List.sum_cons, List.cons_append, List.nil_append,
            Finset.univ_unique, Finset.sum_singleton, h0]
          have : (default : Fin 1) = ⟨0, by decide⟩ := rfl
          rw [this]
          simp only [reduceCtorEq, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty]
          omega
        rw [hC]
        exact ⟨Nat.le_succ _, fun heq => by omega⟩
      · have h0 : σ 0 = args₁ ⟨0, by decide⟩ := hσ₁ ⟨0, by decide⟩
        have hC : symCountConfig .C ⟨ts, applySubstEqns σ ruleG.body ++ Δ⟩ =
            symCountConfig .C ⟨ts, ⟨.agent ruleG.lhsSym args₁, .agent ruleG.rhsSym args₂⟩ :: Δ⟩ + 1 := by
          simp only [symCountConfig, ruleG, applySubstEqns, applySubstEqn,
            applySubstTerm, termC, symCountEqns, symCountEqn, symCountTerm, symEq,
            List.map_cons, List.map_nil, List.sum_cons, List.cons_append, List.nil_append,
            Finset.univ_unique, Finset.sum_singleton, h0]
          have : (default : Fin 1) = ⟨0, by decide⟩ := rfl
          rw [this]
          simp only [reduceCtorEq, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty]
          omega
        rw [hC]
        exact ⟨Nat.le_succ _, fun heq => by omega⟩

private lemma reducesStar_symCount {c₁ c₂ : Config sys4.sig} (h : ReducesStar sys4 c₁ c₂) :
    symCountConfig .C c₁ ≤ symCountConfig .C c₂ ∧
    (symCountConfig .C c₁ = symCountConfig .C c₂ → symCountConfig .F c₁ = symCountConfig .F c₂) := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ => rfl⟩
  | @tail b c _ hstep ih =>
      obtain ⟨hC₁, hF₁⟩ := ih
      obtain ⟨hC₂, hF₂⟩ := step_symCount hstep
      refine ⟨le_trans hC₁ hC₂, fun heq => ?_⟩
      have hmid : symCountConfig .C c₁ = symCountConfig .C b := by omega
      exact (hF₁ hmid).trans (hF₂ (by omega))

private lemma no_common_ancestor :
    ¬ ∃ c', ReducesStar sys4 c' cfg1 ∧ ReducesStar sys4 c' cfg2 := by
  rintro ⟨c', h1, h2⟩
  obtain ⟨hC1, hF1⟩ := reducesStar_symCount h1
  obtain ⟨hC2, hF2⟩ := reducesStar_symCount h2
  have hc1C : symCountConfig .C cfg1 = 0 := by decide
  have hc1F : symCountConfig .F cfg1 = 1 := by decide
  have hc2C : symCountConfig .C cfg2 = 0 := by decide
  have hc2F : symCountConfig .F cfg2 = 0 := by decide
  have hC0 : symCountConfig .C c' = 0 := by omega
  have hF1' : symCountConfig .F c' = 1 := by
    rw [hF1 (by omega), hc1F]
  have hF2' : symCountConfig .F c' = 0 := by
    rw [hF2 (by omega), hc2F]
  omega

end OMA.P_mo_303045

theorem OMA.solution : type_of% @OMA.S_mo_303045.main := by
  exact ⟨OMA.P_mo_303045.sys4, OMA.P_mo_303045.cfg1, OMA.P_mo_303045.cfg2,
    OMA.P_mo_303045.valid_cfg1, OMA.P_mo_303045.valid_cfg2,
    ⟨OMA.P_mo_303045.cfgC, OMA.P_mo_303045.cfg1_reduces_cfgC, OMA.P_mo_303045.cfg2_reduces_cfgC⟩,
    OMA.P_mo_303045.no_common_ancestor⟩

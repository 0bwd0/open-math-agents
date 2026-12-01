import Mathlib

/-!
# Upward confluence in the interaction calculus
[Source](https://mathoverflow.net/questions/303045)
-/

namespace OMA.S_mo_303045

/-- A signature for the interaction calculus assigns an arity to each agent symbol. -/
structure Signature where
  Sym : Type
  arity : Sym → ℕ

/-- Terms of the interaction calculus over a signature `sig`. -/
inductive Term (sig : Signature) : Type where
  | var : ℕ → Term sig
  | agent : (s : sig.Sym) → (Fin (sig.arity s) → Term sig) → Term sig

/-- An equation `lhs ⋈ rhs` between two terms. -/
structure Eqn (sig : Signature) where
  lhs : Term sig
  rhs : Term sig

/-- A configuration `⟨interface | eqns⟩` of the interaction calculus. -/
structure Config (sig : Signature) where
  interface : List (Term sig)
  eqns : List (Eqn sig)

/-- Number of occurrences of variable `x` in a term. -/
def varCountTerm {sig : Signature} (x : ℕ) : Term sig → ℕ
  | .var y => if y = x then 1 else 0
  | .agent _ args => ∑ i, varCountTerm x (args i)

def varCountList {sig : Signature} (x : ℕ) (ts : List (Term sig)) : ℕ :=
  (ts.map (varCountTerm x)).sum

def varCountEqn {sig : Signature} (x : ℕ) (e : Eqn sig) : ℕ :=
  varCountTerm x e.lhs + varCountTerm x e.rhs

def varCountEqns {sig : Signature} (x : ℕ) (Δ : List (Eqn sig)) : ℕ :=
  (Δ.map (varCountEqn x)).sum

def varCountConfig {sig : Signature} (x : ℕ) (c : Config sig) : ℕ :=
  varCountList x c.interface + varCountEqns x c.eqns

/-- A configuration is valid (linear) if every variable occurs at most twice. -/
def ValidConfig {sig : Signature} (c : Config sig) : Prop :=
  ∀ x, varCountConfig x c ≤ 2

/-- Simultaneous substitution of terms for variables in a term. -/
def applySubstTerm {sig : Signature} (σ : ℕ → Term sig) : Term sig → Term sig
  | .var y => σ y
  | .agent s args => .agent s (fun i => applySubstTerm σ (args i))

def applySubstEqn {sig : Signature} (σ : ℕ → Term sig) (e : Eqn sig) : Eqn sig :=
  ⟨applySubstTerm σ e.lhs, applySubstTerm σ e.rhs⟩

def applySubstEqns {sig : Signature} (σ : ℕ → Term sig) (Δ : List (Eqn sig)) : List (Eqn sig) :=
  Δ.map (applySubstEqn σ)

/-- Single-variable substitution `t[u/x]`. -/
def substTerm {sig : Signature} (x : ℕ) (u : Term sig) : Term sig → Term sig :=
  applySubstTerm (fun y => if y = x then u else .var y)

def substList {sig : Signature} (x : ℕ) (u : Term sig) (ts : List (Term sig)) : List (Term sig) :=
  ts.map (substTerm x u)

def substEqn {sig : Signature} (x : ℕ) (u : Term sig) (e : Eqn sig) : Eqn sig :=
  ⟨substTerm x u e.lhs, substTerm x u e.rhs⟩

def substEqns {sig : Signature} (x : ℕ) (u : Term sig) (Δ : List (Eqn sig)) : List (Eqn sig) :=
  Δ.map (substEqn x u)

/-- Variable renaming in terms, equations, and configurations. -/
def renameTerm {sig : Signature} (ρ : ℕ → ℕ) : Term sig → Term sig :=
  applySubstTerm (fun y => .var (ρ y))

def renameEqn {sig : Signature} (ρ : ℕ → ℕ) (e : Eqn sig) : Eqn sig :=
  ⟨renameTerm ρ e.lhs, renameTerm ρ e.rhs⟩

def renameConfig {sig : Signature} (ρ : ℕ → ℕ) (c : Config sig) : Config sig :=
  ⟨c.interface.map (renameTerm ρ), c.eqns.map (renameEqn ρ)⟩

/-- An interaction rule `lhsSym(lhsVars) ⋈ rhsSym(rhsVars) → body`. -/
structure Rule (sig : Signature) where
  lhsSym : sig.Sym
  rhsSym : sig.Sym
  lhsVars : Fin (sig.arity lhsSym) → ℕ
  rhsVars : Fin (sig.arity rhsSym) → ℕ
  body : List (Eqn sig)

/-- Linearity and interface-variable validity for an interaction rule. -/
def ValidRule {sig : Signature} (r : Rule sig) : Prop :=
  Function.Injective r.lhsVars ∧
  Function.Injective r.rhsVars ∧
  (∀ i j, r.lhsVars i ≠ r.rhsVars j) ∧
  (∀ i, varCountEqns (r.lhsVars i) r.body = 1) ∧
  (∀ j, varCountEqns (r.rhsVars j) r.body = 1) ∧
  (∀ v, (∀ i, r.lhsVars i ≠ v) → (∀ j, r.rhsVars j ≠ v) →
    varCountEqns v r.body = 0 ∨ varCountEqns v r.body = 2)

/-- An interaction system consists of a signature and a deterministic list of valid rules. -/
structure InteractionSystem where
  sig : Signature
  rules : List (Rule sig)
  rules_valid : ∀ r ∈ rules, ValidRule r
  deterministic : ∀ r₁ ∈ rules, ∀ r₂ ∈ rules,
    ((r₁.lhsSym = r₂.lhsSym ∧ r₁.rhsSym = r₂.rhsSym) ∨
     (r₁.lhsSym = r₂.rhsSym ∧ r₁.rhsSym = r₂.lhsSym)) → r₁ = r₂

/-- One-step reduction in the interaction calculus, including structural equivalence
    (equation permutation, equation symmetry, α-renaming of bound variables),
    Collect, Indirection, and Interaction. -/
inductive Step (sys : InteractionSystem) : Config sys.sig → Config sys.sig → Prop where
  | perm {ts Δ₁ Δ₂} :
      Δ₁.Perm Δ₂ →
      Step sys ⟨ts, Δ₁⟩ ⟨ts, Δ₂⟩
  | symm {ts t u Δ} :
      Step sys ⟨ts, ⟨t, u⟩ :: Δ⟩ ⟨ts, ⟨u, t⟩ :: Δ⟩
  | alpha {c} {ρ : ℕ → ℕ} :
      Function.Injective ρ →
      (∀ x, varCountConfig x c = 1 → ρ x = x) →
      Step sys c (renameConfig ρ c)
  | collect {ts x u Δ} :
      varCountList x ts = 1 →
      varCountTerm x u = 0 →
      varCountEqns x Δ = 0 →
      Step sys ⟨ts, ⟨.var x, u⟩ :: Δ⟩ ⟨substList x u ts, Δ⟩
  | indirection {ts x u Δ} :
      varCountList x ts = 0 →
      varCountTerm x u = 0 →
      varCountEqns x Δ = 1 →
      Step sys ⟨ts, ⟨.var x, u⟩ :: Δ⟩ ⟨ts, substEqns x u Δ⟩
  | interact {ts Δ} {r : Rule sys.sig}
      {args₁ : Fin (sys.sig.arity r.lhsSym) → Term sys.sig}
      {args₂ : Fin (sys.sig.arity r.rhsSym) → Term sys.sig}
      {ρ : ℕ → ℕ} {σ : ℕ → Term sys.sig} :
      r ∈ sys.rules →
      Function.Injective ρ →
      (∀ v, (∀ i, r.lhsVars i ≠ v) → (∀ j, r.rhsVars j ≠ v) →
        varCountEqns v r.body = 2 →
        varCountConfig (ρ v) ⟨ts, ⟨.agent r.lhsSym args₁, .agent r.rhsSym args₂⟩ :: Δ⟩ = 0) →
      (∀ i, σ (r.lhsVars i) = args₁ i) →
      (∀ j, σ (r.rhsVars j) = args₂ j) →
      (∀ v, (∀ i, r.lhsVars i ≠ v) → (∀ j, r.rhsVars j ≠ v) → σ v = .var (ρ v)) →
      Step sys ⟨ts, ⟨.agent r.lhsSym args₁, .agent r.rhsSym args₂⟩ :: Δ⟩
        ⟨ts, applySubstEqns σ r.body ++ Δ⟩

/-- Multi-step reduction `→*` in the interaction system `sys`. -/
def ReducesStar (sys : InteractionSystem) : Config sys.sig → Config sys.sig → Prop :=
  Relation.ReflTransGen (Step sys)

/-- The interaction calculus is not upward confluent: there exists a valid interaction system
    and valid configurations `c₁, c₂` with a common reduct `c`, but no common ancestor `c'`. -/
theorem main :
    ∃ (sys : InteractionSystem) (c₁ c₂ : Config sys.sig),
      ValidConfig c₁ ∧ ValidConfig c₂ ∧
      (∃ c, ReducesStar sys c₁ c ∧ ReducesStar sys c₂ c) ∧
      ¬ ∃ c', ReducesStar sys c' c₁ ∧ ReducesStar sys c' c₂ := by
  sorry

end OMA.S_mo_303045

import OMAReductions.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H1_R1
import Mathlib

-- Credit: @NotoriousPyro

/- The exact sample-consistency verifier runs in polynomial time.
The FinTM2 combinators reuse the Apache-2.0 Left to Solve proofs
by stochastic-parrot-ftw and contributors in ComplexityTheory.P_eq_BPP.R1
and ComplexityTheory.P_eq_BPP.R1.H2 at 656751016ccd101f2101b6c4e7a788b754f8814c.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1
open ComplexityTheory BitstringEncoding Turing Computability StateTransition

lemma rIn_single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

lemma rIn_trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

end OMA.R_ComplexityTheory_P_eq_BPP_R1


namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding Turing Computability StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono eval_mono)

/- ### Stack growth -/

/-- Number of pushes in a statement: an upper bound on how much one step grows any stack. -/
def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushes q + 1
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + stmtPushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp; omega
    · rw [Function.update_of_ne h]; omega
  | peek k f q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | pop k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h]
  | load a q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases f v
    · exact (ih₂ _ _).trans (by omega)
    · exact (ih₁ _ _).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

/-- The largest number of pushes of any statement of the machine. -/
def maxPushes (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => stmtPushes (tm.m l)

lemma step_stk_length (tm : FinTM2) {c d : tm.Cfg} (h : tm.step c = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + maxPushes tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    cases Option.some.inj h
    refine (stepAux_stk_length _ _ _ _).trans ?_
    letI := tm.ΛFin
    have : stmtPushes (tm.m l) ≤ maxPushes tm :=
      Finset.le_sup (f := fun l => stmtPushes (tm.m l)) (Finset.mem_univ l)
    exact Nat.add_le_add_left this _

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_stk_length (tm : FinTM2) (n : ℕ) :
    ∀ (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      ∀ j, (d.stk j).length ≤ (c.stk j).length + maxPushes tm * n := by
  induction n with
  | zero =>
    intro c d h j
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    intro c d h j
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some d at h
    cases hc : tm.step c with
    | none => rw [hc, iterate_none] at h; exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      have h1 := ih c' d h j
      have h2 := step_stk_length tm hc j
      rw [Nat.mul_succ]; omega

lemma initList_stk_length (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  simp only [initList]
  split
  · rename_i h
    subst h
    rfl
  · simp

lemma haltList_stk_k₁ (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

/-- The output of a run is at most the input plus `maxPushes` per step. -/
lemma output_length_le (tm : FinTM2) {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {T : ℕ}
    (h : TM2OutputsInTime tm s (some out) T) : out.length ≤ s.length + maxPushes tm * T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  have := iterate_stk_length tm n _ _ hn tm.k₁
  rw [haltList_stk_k₁] at this
  have h2 := initList_stk_length tm s tm.k₁
  have h3 : maxPushes tm * n ≤ maxPushes tm * T := Nat.mul_le_mul_left _ hle
  omega


/- ### The composed machine -/

section Comp

variable (M1 M2 : FinTM2)

/-- Stacks of the composed machine: those of `M1`, those of `M2`, and one Bool buffer. -/
abbrev compK := M1.K ⊕ (M2.K ⊕ Unit)

/-- Alphabets of the composed machine. -/
abbrev compΓ (k : compK M1 M2) : Type :=
  Sum.casesOn (motive := fun _ => Type) k M1.Γ
    (fun k => Sum.casesOn (motive := fun _ => Type) k M2.Γ (fun _ => Bool))

/-- Labels: those of `M1`, those of `M2`, and two copy phases. -/
abbrev compΛ := M1.Λ ⊕ (M2.Λ ⊕ Bool)

/-- States: both machines' states and one buffered bit. -/
abbrev compσ := M1.σ × M2.σ × Option Bool

/-- `M1`'s statements, with `halt` replaced by a jump to the copy phase. -/
def lift1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (lift1 q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lift1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lift1 q₁) (lift1 q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

/-- `M2`'s statements. -/
def lift2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (lift2 q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (lift2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (lift2 q₁) (lift2 q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .halt

variable (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

/-- The program of the composed machine. Phase `false` moves `M1`'s output onto the buffer
(reversing it), phase `true` moves the buffer onto `M2`'s input (reversing it back). -/
def compProg : compΛ M1 M2 → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .inl l => lift1 M1 M2 (M1.m l)
  | .inr (.inl l) => lift2 M1 M2 (M2.m l)
  | .inr (.inr false) =>
    .pop (Sum.inl M1.k₁) (fun v o => (v.1, v.2.1, o.map e1)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr false))
        (.goto fun _ => Sum.inr (Sum.inr true))
  | .inr (.inr true) =>
    .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl M2.k₀)) (fun v => e2 (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr true))
        (.goto fun _ => Sum.inr (Sum.inl M2.main))

/-- The composed machine. -/
def compTM : FinTM2 :=
  letI := M1.kFin; letI := M2.kFin; letI := M1.ΛFin; letI := M2.ΛFin
  letI := M1.σFin; letI := M2.σFin
  { K := compK M1 M2
    k₀ := Sum.inl M1.k₀
    k₁ := Sum.inr (Sum.inl M2.k₁)
    Γ := compΓ M1 M2
    Λ := compΛ M1 M2
    main := Sum.inl M1.main
    σ := compσ M1 M2
    initialState := (M1.initialState, M2.initialState, none)
    Γk₀Fin := M1.Γk₀Fin
    m := compProg M1 M2 e1 e2 }

/-- Stacks of the composed machine from stacks of the parts and the buffer. -/
def mkStk (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool) :
    ∀ k : compK M1 M2, List (compΓ M1 M2 k)
  | .inl k => S1 k
  | .inr (.inl k) => S2 k
  | .inr (.inr _) => a

end Comp


section CompLemmas

variable (M1 M2 : FinTM2) (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

lemma mkStk_update_inl (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M1.K) (v : List (M1.Γ k)) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inl k) v =
      mkStk M1 M2 (Function.update S1 k v) S2 a := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [mkStk, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

lemma mkStk_update_inr (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M2.K) (v : List (M2.Γ k)) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inl k)) v =
      mkStk M1 M2 S1 (Function.update S2 k v) a := by
  funext k'
  rcases k' with k' | k' | u
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [mkStk, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma mkStk_update_buf (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a a' : List Bool) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inr ())) a' = mkStk M1 M2 S1 S2 a' := by
  funext k'
  rcases k' with k' | k' | u
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases u; simp [mkStk]

/-- Configurations of `M1` inside the composed machine; a halted `M1` sits at the copy phase. -/
def liftCfg1 (c : TM2.Cfg M1.Γ M1.Λ M1.σ) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨c.l.elim (some (Sum.inr (Sum.inr false))) (fun l => some (Sum.inl l)),
    (c.var, M2.initialState, none), mkStk M1 M2 c.stk (fun _ => []) []⟩

/-- Configurations of `M2` inside the composed machine. -/
def liftCfg2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (M1.initialState, c.var, none),
    mkStk M1 M2 (fun _ => []) c.stk []⟩

lemma stepAux_lift1 (q : TM2.Stmt M1.Γ M1.Λ M1.σ) (v : M1.σ) (S : ∀ k, List (M1.Γ k)) :
    TM2.stepAux (lift1 M1 M2 q) (v, M2.initialState, none) (mkStk M1 M2 S (fun _ => []) []) =
      liftCfg1 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift1, TM2.stepAux]
    rw [show mkStk M1 M2 S (fun _ => []) [] (Sum.inl k) = S k from rfl, mkStk_update_inl]
    exact ih _ _
  | peek k f q ih =>
    simp only [lift1, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift1, TM2.stepAux]
    rw [show mkStk M1 M2 S (fun _ => []) [] (Sum.inl k) = S k from rfl, mkStk_update_inl]
    exact ih _ _
  | load a q ih =>
    simp only [lift1, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift1, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma stepAux_lift2 (q : TM2.Stmt M2.Γ M2.Λ M2.σ) (v : M2.σ) (S : ∀ k, List (M2.Γ k)) :
    TM2.stepAux (lift2 M1 M2 q) (M1.initialState, v, none) (mkStk M1 M2 (fun _ => []) S []) =
      liftCfg2 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift2, TM2.stepAux]
    rw [show mkStk M1 M2 (fun _ => []) S [] (Sum.inr (Sum.inl k)) = S k from rfl,
      mkStk_update_inr]
    exact ih _ _
  | peek k f q ih =>
    simp only [lift2, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift2, TM2.stepAux]
    rw [show mkStk M1 M2 (fun _ => []) S [] (Sum.inr (Sum.inl k)) = S k from rfl,
      mkStk_update_inr]
    exact ih _ _
  | load a q ih =>
    simp only [lift2, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift2, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_lift1 (l : M1.Λ) (v : M1.σ) (S : ∀ k, List (M1.Γ k)) :
    (compTM M1 M2 e1 e2).step (liftCfg1 M1 M2 ⟨some l, v, S⟩) =
      some (liftCfg1 M1 M2 (TM2.stepAux (M1.m l) v S)) := by
  show some (TM2.stepAux (lift1 M1 M2 (M1.m l)) (v, M2.initialState, none)
    (mkStk M1 M2 S (fun _ => []) [])) = _
  rw [stepAux_lift1]

lemma step_lift2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
    (compTM M1 M2 e1 e2).step (liftCfg2 M1 M2 c) = (M2.step c).map (liftCfg2 M1 M2) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (lift2 M1 M2 (M2.m l)) (M1.initialState, v, none)
      (mkStk M1 M2 (fun _ => []) S [])) = _
    rw [stepAux_lift2]
    rfl

lemma run_lift1 (n : ℕ) : ∀ (c d : TM2.Cfg M1.Γ M1.Λ M1.σ),
    (flip bind M1.step)^[n] (some c) = some d →
      (flip bind (compTM M1 M2 e1 e2).step)^[n] (some (liftCfg1 M1 M2 c)) =
        some (liftCfg1 M1 M2 d) := by
  induction n with
  | zero =>
    intro c d h
    cases Option.some.inj h
    rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M1.step)^[n] (M1.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M1.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M1.step)^[n] (some (TM2.stepAux (M1.m l) v S)) = some d at h
      change (flip bind (compTM M1 M2 e1 e2).step)^[n]
        ((compTM M1 M2 e1 e2).step (liftCfg1 M1 M2 ⟨some l, v, S⟩)) = _
      rw [step_lift1]
      exact ih _ _ h

lemma run_lift2 (n : ℕ) (o : Option (TM2.Cfg M2.Γ M2.Λ M2.σ)) :
    (flip bind (compTM M1 M2 e1 e2).step)^[n] (o.map (liftCfg2 M1 M2)) =
      ((flip bind M2.step)^[n] o).map (liftCfg2 M1 M2) := by
  have hs : Function.Semiconj (Option.map (liftCfg2 M1 M2)) (flip bind M2.step)
      (flip bind (compTM M1 M2 e1 e2).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (M2.step c).map (liftCfg2 M1 M2) = (compTM M1 M2 e1 e2).step (liftCfg2 M1 M2 c)
      rw [step_lift2]
  exact ((hs.iterate_right n) o).symm

end CompLemmas


section CompCopy

variable (M1 M2 : FinTM2) (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

/-- A configuration in one of the two copy phases. -/
def copyCfg (b : Bool) (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨some (Sum.inr (Sum.inr b)), (M1.initialState, M2.initialState, o), mkStk M1 M2 S1 S2 a⟩

lemma step_copy0_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) (x : M1.Γ M1.k₁) (t : List (M1.Γ M1.k₁)) (h : S1 M1.k₁ = x :: t) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 false o S1 S2 a) =
      some (copyCfg M1 M2 false (some (e1 x)) (Function.update S1 M1.k₁ t) S2 (e1 x :: a)) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
    Option.getD_some]
  rw [show mkStk M1 M2 (Function.update S1 M1.k₁ t) S2 a (Sum.inr (Sum.inr ())) = a from rfl,
    mkStk_update_buf]
  rfl

lemma step_copy0_nil (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) (h : S1 M1.k₁ = []) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 false o S1 S2 a) =
      some (copyCfg M1 M2 true none S1 S2 a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
  rw [← h, Function.update_eq_self]
  rfl

lemma step_copy1_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (b : Bool) (a : List Bool) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o S1 S2 (b :: a)) =
      some (copyCfg M1 M2 true (some b) S1 (Function.update S2 M2.k₀ (e2 b :: S2 M2.k₀)) a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 (b :: a))) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 (b :: a) (Sum.inr (Sum.inr ())) = b :: a from rfl, mkStk_update_buf]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inr (Sum.inl M2.k₀)) = S2 M2.k₀ from rfl, mkStk_update_inr]
  rfl

lemma step_copy1_nil (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o (fun _ => []) S2 []) =
      some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState, S2⟩) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 (fun _ => []) S2 [])) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 (fun _ => []) S2 [] (Sum.inr (Sum.inr ())) = [] from rfl, mkStk_update_buf]
  rfl

lemma copy0_run (S2 : ∀ k, List (M2.Γ k)) (out : List (M1.Γ M1.k₁)) :
    ∀ (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (a : List Bool), S1 M1.k₁ = out →
      ∃ n ≤ out.length + 1, (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (some (copyCfg M1 M2 false o S1 S2 a)) =
        some (copyCfg M1 M2 true none (Function.update S1 M1.k₁ []) S2
          ((out.map e1).reverse ++ a)) := by
  induction out with
  | nil =>
    intro o S1 a h
    have h' : Function.update S1 M1.k₁ [] = S1 := by rw [← h, Function.update_eq_self]
    rw [h']
    exact rIn_single (step_copy0_nil M1 M2 e1 e2 o S1 S2 a h)
  | cons x t ih =>
    intro o S1 a h
    have h1 := rIn_single (step_copy0_cons M1 M2 e1 e2 o S1 S2 a x t h)
    have h2 := ih (some (e1 x)) (Function.update S1 M1.k₁ t) (e1 x :: a) (by simp)
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 2
    · exact Function.update_idem _ _ _
    · simp

lemma copy1_run (a : List Bool) :
    ∀ (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)),
      ∃ n ≤ a.length + 1, (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (some (copyCfg M1 M2 true o (fun _ => []) S2 a)) =
        some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState,
          Function.update S2 M2.k₀ ((a.map e2).reverse ++ S2 M2.k₀)⟩) := by
  induction a with
  | nil =>
    intro o S2
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step_copy1_nil M1 M2 e1 e2 o S2)
  | cons b a ih =>
    intro o S2
    have h1 := rIn_single (step_copy1_cons M1 M2 e1 e2 o (fun _ => []) S2 b a)
    have h2 := ih (some b) (Function.update S2 M2.k₀ (e2 b :: S2 M2.k₀))
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma initList_comp (s : List (M1.Γ M1.k₀)) :
    initList (compTM M1 M2 e1 e2) s = liftCfg1 M1 M2 (initList M1 s) := by
  simp only [initList, liftCfg1]
  congr 1
  funext k
  rcases k with k | k | u
  · by_cases h : k = M1.k₀
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]
  · simp [mkStk, compTM]

lemma initList_eq_update (s : List (M2.Γ M2.k₀)) :
    (⟨some M2.main, M2.initialState, Function.update (fun _ => []) M2.k₀ s⟩ :
      TM2.Cfg M2.Γ M2.Λ M2.σ) = initList M2 s := by
  simp only [initList]
  congr 1
  funext k
  by_cases h : k = M2.k₀
  · subst h; simp
  · rw [Function.update_of_ne h, dif_neg h]

lemma haltList_update_k₁ (out : List (M1.Γ M1.k₁)) :
    Function.update (haltList M1 out).stk M1.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M1.k₁
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [haltList, h]

lemma haltList_comp (out : List (M2.Γ M2.k₁)) :
    liftCfg2 M1 M2 (haltList M2 out) = haltList (compTM M1 M2 e1 e2) out := by
  simp only [liftCfg2, haltList]
  congr 1
  funext k
  rcases k with k | k | u
  · simp [mkStk, compTM]
  · by_cases h : k = M2.k₁
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]

end CompCopy


/-- Composition of polynomial-time machines whose intermediate alphabet is `Bool`. -/
theorem tm2_comp {α β γ αΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List Bool}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ} (h1 : TM2ComputableInPolyTime ea eb f)
    (h2 : TM2ComputableInPolyTime eb ec g) : Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  classical
  let M1 := h1.tm
  let M2 := h2.tm
  let e1 : M1.Γ M1.k₁ → Bool := h1.outputAlphabet
  let e2 : Bool → M2.Γ M2.k₀ := h2.inputAlphabet.symm
  let c := maxPushes M1
  let N := compTM M1 M2 e1 e2
  let P : Polynomial ℕ := Polynomial.X + Polynomial.C c * h1.time
  let T : Polynomial ℕ := h1.time + 2 * P + 3 + h2.time.comp P
  refine ⟨⟨⟨N, h1.inputAlphabet, h2.outputAlphabet⟩, T, fun a => ?_⟩⟩
  set L := (ea a).length with hL
  set s1 : List (M1.Γ M1.k₀) := List.map h1.inputAlphabet.invFun (ea a) with hs1
  set out : List (M1.Γ M1.k₁) := List.map h1.outputAlphabet.invFun (eb (f a)) with hout
  set s2 : List (M2.Γ M2.k₀) := List.map h2.inputAlphabet.invFun (eb (f a)) with hs2
  set out2 : List (M2.Γ M2.k₁) := List.map h2.outputAlphabet.invFun (ec (g (f a))) with hout2
  have hr1 : TM2OutputsInTime M1 s1 (some out) (h1.time.eval L) := h1.outputsFun a
  have hlen := output_length_le M1 hr1
  obtain ⟨⟨n1, hn1⟩, hle1⟩ := hr1
  have hr2 : TM2OutputsInTime M2 s2 (some out2) (h2.time.eval (eb (f a)).length) :=
    h2.outputsFun (f a)
  obtain ⟨⟨n2, hn2⟩, hle2⟩ := hr2
  have A : ∃ n ≤ n1, (flip bind N.step)^[n] (some (initList N s1)) =
      some (copyCfg M1 M2 false none (haltList M1 out).stk (fun _ => []) []) := by
    refine ⟨n1, le_rfl, ?_⟩
    rw [initList_comp]
    exact run_lift1 M1 M2 e1 e2 n1 _ _ hn1
  have B := copy0_run M1 M2 e1 e2 (fun _ => []) out none (haltList M1 out).stk []
    (haltList_stk_k₁ M1 out)
  rw [haltList_update_k₁] at B
  have C := copy1_run M1 M2 e1 e2 ((out.map e1).reverse ++ []) none (fun _ => [])
  have hmid : ((((out.map e1).reverse ++ []).map e2).reverse ++ ([] : List (M2.Γ M2.k₀))) = s2 := by
    simp only [List.append_nil, List.map_reverse, List.reverse_reverse, List.map_map, hout, hs2]
    congr 1
    funext b
    simp [e1, e2]
  rw [hmid, initList_eq_update] at C
  have D : ∃ n ≤ n2, (flip bind N.step)^[n] (some (liftCfg2 M1 M2 (initList M2 s2))) =
      some (haltList N out2) := by
    refine ⟨n2, le_rfl, ?_⟩
    have := run_lift2 M1 M2 e1 e2 n2 (some (initList M2 s2))
    exact this.trans ((congrArg (Option.map (liftCfg2 M1 M2)) hn2).trans
      (congrArg some (haltList_comp M1 M2 e1 e2 out2)))
  have hall := rIn_trans (rIn_trans (rIn_trans A B) C) D
  have hs1L : s1.length = L := by simp [hs1, hL]
  have houtL : out.length = (eb (f a)).length := by simp [hout]
  have hlen' : out.length ≤ L + c * h1.time.eval L := by
    have := hlen; rw [hs1L] at this; exact this
  have hPL : P.eval L = L + c * h1.time.eval L := by
    simp [P]
  have h2b : h2.time.eval (eb (f a)).length ≤ h2.time.eval (L + c * h1.time.eval L) := by
    apply eval_mono; rw [← houtL]; exact hlen'
  have hTL : T.eval L = h1.time.eval L + 2 * (L + c * h1.time.eval L) + 3 +
      h2.time.eval (L + c * h1.time.eval L) := by
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_comp, hPL]
  have hb : n1 + (out.length + 1) + (((out.map e1).reverse ++ []).length + 1) + n2 ≤ T.eval L := by
    rw [hTL]
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
      Nat.add_zero]
    have hle1' : n1 ≤ h1.time.eval L := hle1
    have hle2' : n2 ≤ h2.time.eval (eb (f a)).length := hle2
    omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hall hb
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  obtain ⟨M1⟩ := hf
  obtain ⟨M2⟩ := hg
  exact tm2_comp M1 M2


/- ### Running a machine on the second component -/

section PMR

variable (M : FinTM2)

/-- Stacks: input, stash, buffer (all Bool), then `M`'s. -/
abbrev pmrΓ (k : Fin 3 ⊕ M.K) : Type := Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

abbrev pmrΛ := M.Λ ⊕ Fin 5

abbrev pmrσ := M.σ × Option Bool

/-- `M`'s statements, with `halt` replaced by a jump to phase 3. -/
def liftP : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftP q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftP q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftP q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftP q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftP q₁) (liftP q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr 3)

variable (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

def pmr0 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2 == some true)
      (.pop (Sum.inl 0) (fun v o => (v.1, o)) <|
        .push (Sum.inl 1) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 0)
      (.goto fun _ => Sum.inr 1)

def pmr1 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 2) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 1)
      (.goto fun _ => Sum.inr 2)

def pmr2 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 2) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₀) (fun v => ei (v.2.getD false)) <| .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inl M.main)

def pmr3 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .push (Sum.inr M.k₁) (fun _ => eo false) <| .goto fun _ => Sum.inr 4

def pmr4 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₁) (fun v => eo (v.2.getD false)) <|
        .push (Sum.inr M.k₁) (fun _ => eo true) <| .goto fun _ => Sum.inr 4)
      .halt

/-- Phases: 0 parse the first block into the stash, 1 move the rest to the buffer, 2 buffer to
`M`'s input, 3 push the block terminator, 4 stash onto the output. -/
def pmrProg : pmrΛ M → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .inl l => liftP M (M.m l)
  | .inr p =>
    if p = 0 then pmr0 M else if p = 1 then pmr1 M else if p = 2 then pmr2 M ei
    else if p = 3 then pmr3 M eo else pmr4 M eo

def pmrTM : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Fin 3 ⊕ M.K
    k₀ := Sum.inl 0
    k₁ := Sum.inr M.k₁
    Γ := pmrΓ M
    Λ := pmrΛ M
    main := Sum.inr 0
    σ := pmrσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := pmrProg M ei eo }

def pmrStk (i st b : List Bool) (S : ∀ k, List (M.Γ k)) : ∀ k : Fin 3 ⊕ M.K, List (pmrΓ M k)
  | .inl j => if j = 0 then i else if j = 1 then st else b
  | .inr k => S k

lemma pmrStk_update_inr (i st b : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K)
    (v : List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inr k) v = pmrStk M i st b (Function.update S k v) := by
  funext k'
  rcases k' with j | k'
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [pmrStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [pmrStk, Function.update_of_ne h]

lemma pmrStk_update_0 (i st b i' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 0) i' = pmrStk M i' st b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma pmrStk_update_1 (i st b st' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 1) st' = pmrStk M i st' b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma pmrStk_update_2 (i st b b' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 2) b' = pmrStk M i st b' S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

end PMR


section PMRLemmas

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

def cfgP (p : Fin 5) (o : Option Bool) (i st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨some (Sum.inr p), (M.initialState, o), pmrStk M i st b S⟩

def liftCfgP (st : List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨c.l.elim (some (Sum.inr 3)) (fun l => some (Sum.inl l)), (c.var, none), pmrStk M [] st [] c.stk⟩

lemma stepAux_liftP (st : List Bool) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftP M q) (v, none) (pmrStk M [] st [] S) = liftCfgP M st (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M [] st [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | peek k f q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M [] st [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | load a q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftP, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftP (st : List Bool) (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (liftCfgP M st ⟨some l, v, S⟩) =
      some (liftCfgP M st (TM2.stepAux (M.m l) v S)) := by
  show some (TM2.stepAux (liftP M (M.m l)) (v, none) (pmrStk M [] st [] S)) = _
  rw [stepAux_liftP]


lemma run_liftP (st : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
      (flip bind (pmrTM M ei eo).step)^[n] (some (liftCfgP M st c)) = some (liftCfgP M st d) := by
  induction n with
  | zero => intro c d h; cases Option.some.inj h; rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some d at h
      change (flip bind (pmrTM M ei eo).step)^[n]
        ((pmrTM M ei eo).step (liftCfgP M st ⟨some l, v, S⟩)) = _
      rw [step_liftP]
      exact ih _ _ h

lemma step0_true (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (true :: x :: rest) st b S) =
      some (cfgP M 0 (some x) rest (x :: st) b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step0_false (o : Option Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (false :: rest) st b S) =
      some (cfgP M 1 (some false) rest st b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step1_cons (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o (x :: rest) st b S) =
      some (cfgP M 1 (some x) rest st (x :: b) S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step1_nil (o : Option Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o [] st b S) = some (cfgP M 2 none [] st b S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step2_cons (o : Option Bool) (x : Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st (x :: b) S) =
      some (cfgP M 2 (some x) [] st b (Function.update S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step2_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st [] S) =
      some (liftCfgP M st ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step3 (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 3 o [] st [] S) =
      some (cfgP M 4 o [] st [] (Function.update S M.k₁ (eo false :: S M.k₁))) := by
  change some (TM2.stepAux (pmr3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [pmr3, TM2.stepAux]
  rw [show pmrStk M [] st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, pmrStk_update_inr]
  rfl

lemma step4_cons (o : Option Bool) (x : Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] (x :: st) [] S) =
      some (cfgP M 4 (some x) [] st [] (Function.update S M.k₁ (eo true :: eo x :: S M.k₁))) := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step4_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] [] [] S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] [] S⟩ := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]
  rfl

end PMRLemmas


section PMRRuns

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

lemma parse_runP (b : List Bool) (S : ∀ k, List (M.Γ k)) (rest : List Bool) (A : List Bool) :
    ∀ (st : List Bool) (o : Option Bool),
      ∃ n ≤ A.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 0 o (delimit A ++ rest) st b S)) =
        some (cfgP M 1 (some false) rest (A.reverse ++ st) b S) := by
  induction A with
  | nil => intro st o; exact rIn_single (step0_false M ei eo o rest st b S)
  | cons x A ih =>
    intro st o
    obtain ⟨n, hn, he⟩ := rIn_trans
      (rIn_single (step0_true M ei eo o x (delimit A ++ rest) st b S)) (ih (x :: st) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma move_runP (st : List Bool) (S : ∀ k, List (M.Γ k)) (B : List Bool) :
    ∀ (b : List Bool) (o : Option Bool),
      ∃ n ≤ B.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 1 o B st b S)) = some (cfgP M 2 none [] st (B.reverse ++ b) S) := by
  induction B with
  | nil => intro b o; exact rIn_single (step1_nil M ei eo o st b S)
  | cons x B ih =>
    intro b o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step1_cons M ei eo o x B st b S)) (ih (x :: b) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma buf_runP (st : List Bool) (b : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ b.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 2 o [] st b S)) =
        some (liftCfgP M st ⟨some M.main, M.initialState,
          Function.update S M.k₀ ((b.map ei).reverse ++ S M.k₀)⟩) := by
  induction b with
  | nil =>
    intro S o
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step2_nil M ei eo o st S)
  | cons x b ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step2_cons M ei eo o x st b S))
      (ih (Function.update S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma out_runP (l : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ l.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 4 o [] l [] S)) =
        some ⟨none, (M.initialState, none), pmrStk M [] [] [] (Function.update S M.k₁
          ((l.reverse.flatMap fun x => [eo true, eo x]) ++ S M.k₁))⟩ := by
  induction l with
  | nil =>
    intro S o
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step4_nil M ei eo o S)
  | cons x l ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step4_cons M ei eo o x l S))
      (ih (Function.update S M.k₁ (eo true :: eo x :: S M.k₁)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma initList_pmr (l : List Bool) :
    initList (pmrTM M ei eo) l = cfgP M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgP]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, pmrTM] <;> rfl
  · simp [pmrStk, pmrTM]

lemma haltList_pmr (S : ∀ k, List (M.Γ k)) (hS : ∀ k, k ≠ M.k₁ → S k = []) (Z : List (M.Γ M.k₁)) :
    (⟨none, (M.initialState, none), pmrStk M [] [] [] (Function.update S M.k₁ Z)⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) = haltList (pmrTM M ei eo) Z := by
  simp only [haltList]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, pmrTM]
  · by_cases h : k = M.k₁
    · subst h; simp [pmrStk, pmrTM]; rfl
    · simp [pmrStk, pmrTM, h, hS k h]

end PMRRuns

lemma delimit_eq_flatMap (A : List Bool) :
    delimit A = (A.flatMap fun x => [true, x]) ++ [false] := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [delimit, ih]

theorem isPolyTime_prodMap_right {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {g : β → γ} (hg : IsPolyTime g) :
    IsPolyTime (fun p : α × β => (p.1, g p.2)) := by
  classical
  obtain ⟨H⟩ := hg
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : Bool → M.Γ M.k₁ := H.outputAlphabet.symm
  let N := pmrTM M ei eo
  let T : Polynomial ℕ := 3 * Polynomial.X + 5 + H.time
  refine ⟨⟨⟨N, Equiv.refl Bool, H.outputAlphabet⟩, T, fun p => ?_⟩⟩
  set A := bitEncode p.1 with hA
  set B := bitEncode p.2 with hB
  have henc : (BitstringEncoding.toEncoding (α := α × β)).encode p = delimit A ++ B := rfl
  have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × β)).encode p) = delimit A ++ B := by
    rw [henc]; exact List.map_id _
  set sB : List (M.Γ M.k₀) := List.map H.inputAlphabet.invFun B with hsB
  set outM : List (M.Γ M.k₁) :=
    List.map H.outputAlphabet.invFun ((BitstringEncoding.toEncoding (α := γ)).encode (g p.2))
    with houtM
  have hr : TM2OutputsInTime M sB (some outM) (H.time.eval B.length) := H.outputsFun p.2
  have h1 := parse_runP M ei eo [] (fun _ => []) B A [] none
  have h2 := move_runP M ei eo (A.reverse ++ []) (fun _ => []) B [] (some false)
  have h3 := buf_runP M ei eo (A.reverse ++ []) (B.reverse ++ []) (fun _ => []) none
  have hmid : Function.update (fun _ => []) M.k₀
      (((B.reverse ++ []).map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
        Function.update (fun _ => []) M.k₀ sB := by
    congr 1
    simp [hsB, ei, List.map_reverse]
  rw [hmid, initList_eq_update] at h3
  have h4 : ∃ n ≤ H.time.eval B.length,
      (flip bind N.step)^[n] (some (liftCfgP M (A.reverse ++ []) (initList M sB))) =
      some (cfgP M 3 none [] (A.reverse ++ []) [] (haltList M outM).stk) := by
    obtain ⟨⟨nM, hnM⟩, hleM⟩ := hr
    exact ⟨nM, hleM, run_liftP M ei eo _ nM _ _ hnM⟩
  have h5 := rIn_single (step3 M ei eo none (A.reverse ++ []) (haltList M outM).stk)
  rw [haltList_stk_k₁] at h5
  have hS : ∀ k, k ≠ M.k₁ → (haltList M outM).stk k = [] := by
    intro k hk; simp [haltList, hk]
  have h6 : ∃ n ≤ (A.reverse ++ []).length + 1, (flip bind N.step)^[n]
      (some (cfgP M 4 none [] (A.reverse ++ []) []
        (Function.update (haltList M outM).stk M.k₁ (eo false :: outM)))) =
      some (haltList N (show List (M.Γ M.k₁) from
        ((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM)) := by
    obtain ⟨n6, hn6, he6⟩ := out_runP M ei eo (A.reverse ++ [])
      (Function.update (haltList M outM).stk M.k₁ (eo false :: outM)) none
    rw [Function.update_idem, Function.update_self] at he6
    exact ⟨n6, hn6, he6.trans (congrArg some (haltList_pmr M ei eo _ hS _))⟩
  have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5) h6
  rw [← initList_pmr] at hall
  have hout : (((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM) =
      List.map H.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := α × γ)).encode (p.1, g p.2)) := by
    show _ = List.map H.outputAlphabet.invFun (delimit A ++ _)
    rw [delimit_eq_flatMap]
    simp [houtM, eo, List.map_flatMap]
    rfl
  rw [hout] at hall
  have hn : ((BitstringEncoding.toEncoding (α := α × β)).encode p).length =
      2 * A.length + 1 + B.length := by
    rw [henc]; simp [length_delimit]
  have hb : A.length + 1 + (B.length + 1) + ((B.reverse ++ []).length + 1) +
      H.time.eval B.length + 1 + ((A.reverse ++ []).length + 1) ≤
      T.eval ((BitstringEncoding.toEncoding (α := α × β)).encode p).length := by
    rw [hn]
    have hTm := eval_mono H.time (show B.length ≤ 2 * A.length + 1 + B.length by omega)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, List.length_append, List.length_reverse, List.length_nil]
    omega
  have key : ∀ l : List Bool, l = delimit A ++ B →
      TM2OutputsInTime N l (some (List.map H.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := α × γ)).encode (p.1, g p.2))))
        (T.eval ((BitstringEncoding.toEncoding (α := α × β)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hall hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin


/- ### Counted iteration -/

section IT

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : M.Γ M.k₁ → Bool)

/-- 0: parse the value into the stash (reversed). -/
def it0 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) := pmr0 M

/-- 1: consume one unary tick (three bits), or finish. -/
def it1 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.pop (Sum.inl 0) (fun v o => (v.1, o)) <| .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
        .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inr 4)

/-- 2: load the stash into `M`'s input, then run `M`. -/
def it2 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₀) (fun v => ei (v.2.getD false)) <| .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inl M.main)

/-- 3: unload `M`'s output into the stash (reversed), then the next tick. -/
def it3 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inr M.k₁) (fun v o => (v.1, o.map eo)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 1) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 3)
      (.goto fun _ => Sum.inr 1)

/-- 4: move the stash to the output stack. -/
def it4 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 2) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 4)
      .halt

def itProg : pmrΛ M → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .inl l => liftP M (M.m l)
  | .inr p =>
    if p = 0 then it0 M else if p = 1 then it1 M else if p = 2 then it2 M ei
    else if p = 3 then it3 M eo else it4 M

def itTM : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Fin 3 ⊕ M.K
    k₀ := Sum.inl 0
    k₁ := Sum.inl 2
    Γ := pmrΓ M
    Λ := pmrΛ M
    main := Sum.inr 0
    σ := pmrσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := itProg M ei eo }

def cfgI (p : Fin 5) (o : Option Bool) (i st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨some (Sum.inr p), (M.initialState, o), pmrStk M i st out S⟩

def liftCfgI (i : List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨c.l.elim (some (Sum.inr 3)) (fun l => some (Sum.inl l)), (c.var, none), pmrStk M i [] [] c.stk⟩

lemma stepAux_liftI (i : List Bool) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftP M q) (v, none) (pmrStk M i [] [] S) = liftCfgI M i (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M i [] [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | peek k f q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M i [] [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | load a q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftP, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftI (i : List Bool) (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (liftCfgI M i ⟨some l, v, S⟩) =
      some (liftCfgI M i (TM2.stepAux (M.m l) v S)) := by
  show some (TM2.stepAux (liftP M (M.m l)) (v, none) (pmrStk M i [] [] S)) = _
  rw [stepAux_liftI]

lemma run_liftI (i : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
      (flip bind (itTM M ei eo).step)^[n] (some (liftCfgI M i c)) = some (liftCfgI M i d) := by
  induction n with
  | zero => intro c d h; cases Option.some.inj h; rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some d at h
      change (flip bind (itTM M ei eo).step)^[n]
        ((itTM M ei eo).step (liftCfgI M i ⟨some l, v, S⟩)) = _
      rw [step_liftI]
      exact ih _ _ h

lemma it0_true (o : Option Bool) (x : Bool) (rest st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 0 o (true :: x :: rest) st out S) =
      some (cfgI M 0 (some x) rest (x :: st) out S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, cfgI]

lemma it0_false (o : Option Bool) (rest st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 0 o (false :: rest) st out S) =
      some (cfgI M 1 (some false) rest st out S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it1_tick (o : Option Bool) (b : Bool) (rest st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 1 o (true :: b :: false :: rest) st [] S) =
      some (cfgI M 2 (some false) rest st [] S) := by
  change some (TM2.stepAux (it1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it1_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 1 o [] st [] S) = some (cfgI M 4 none [] st [] S) := by
  change some (TM2.stepAux (it1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it2_cons (o : Option Bool) (x : Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 2 o i (x :: st) [] S) =
      some (cfgI M 2 (some x) i st [] (Function.update S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (it2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it2, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_inr, cfgI]

lemma it2_nil (o : Option Bool) (i : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 2 o i [] [] S) =
      some (liftCfgI M i ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (it2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it2, TM2.stepAux, pmrStk, pmrStk_update_1, liftCfgI]

lemma it3_cons (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k))
    (x : M.Γ M.k₁) (t : List (M.Γ M.k₁)) (h : S M.k₁ = x :: t) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) =
      some (cfgI M 3 (some (eo x)) i (eo x :: st) [] (Function.update S M.k₁ t)) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp [pmrStk, pmrStk_update_1, cfgI]

lemma it3_nil (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) (h : S M.k₁ = []) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) = some (cfgI M 1 none i st [] S) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
  rw [← h, Function.update_eq_self]
  rfl

lemma it4_cons (o : Option Bool) (x : Bool) (st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 4 o [] (x :: st) out S) =
      some (cfgI M 4 (some x) [] st (x :: out) S) := by
  change some (TM2.stepAux (it4 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it4, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_2, cfgI]

lemma it4_nil (o : Option Bool) (out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 4 o [] [] out S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] out S⟩ := by
  change some (TM2.stepAux (it4 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it4, TM2.stepAux, pmrStk, pmrStk_update_1]
  rfl

end IT


section ITRuns

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : M.Γ M.k₁ → Bool)

lemma parse_runI (S : ∀ k, List (M.Γ k)) (rest : List Bool) (A : List Bool) :
    ∀ (st : List Bool) (o : Option Bool),
      ∃ n ≤ A.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 0 o (delimit A ++ rest) st [] S)) =
        some (cfgI M 1 (some false) rest (A.reverse ++ st) [] S) := by
  induction A with
  | nil => intro st o; exact rIn_single (it0_false M ei eo o rest st [] S)
  | cons x A ih =>
    intro st o
    obtain ⟨n, hn, he⟩ := rIn_trans
      (rIn_single (it0_true M ei eo o x (delimit A ++ rest) st [] S)) (ih (x :: st) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma load_runI (i : List Bool) (st : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ st.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 2 o i st [] S)) =
        some (liftCfgI M i ⟨some M.main, M.initialState,
          Function.update S M.k₀ ((st.map ei).reverse ++ S M.k₀)⟩) := by
  induction st with
  | nil =>
    intro S o
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (it2_nil M ei eo o i S)
  | cons x st ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it2_cons M ei eo o x i st S))
      (ih (Function.update S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma unload_runI (i : List Bool) (out : List (M.Γ M.k₁)) :
    ∀ (o : Option Bool) (S : ∀ k, List (M.Γ k)) (st : List Bool), S M.k₁ = out →
      ∃ n ≤ out.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 3 o i st [] S)) =
        some (cfgI M 1 none i ((out.map eo).reverse ++ st) [] (Function.update S M.k₁ [])) := by
  induction out with
  | nil =>
    intro o S st h
    have h' : Function.update S M.k₁ [] = S := by rw [← h, Function.update_eq_self]
    rw [h']
    exact rIn_single (it3_nil M ei eo o i st S h)
  | cons x t ih =>
    intro o S st h
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it3_cons M ei eo o i st S x t h))
      (ih (some (eo x)) (Function.update S M.k₁ t) (eo x :: st) (by simp))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 2
    · simp
    · exact Function.update_idem _ _ _

lemma finish_runI (S : ∀ k, List (M.Γ k)) (st : List Bool) :
    ∀ (o : Option Bool) (out : List Bool),
      ∃ n ≤ st.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 4 o [] st out S)) =
        some ⟨none, (M.initialState, none), pmrStk M [] [] (st.reverse ++ out) S⟩ := by
  induction st with
  | nil => intro o out; exact rIn_single (it4_nil M ei eo o out S)
  | cons x st ih =>
    intro o out
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it4_cons M ei eo o x st out S))
      (ih (some x) (x :: out))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    simp

lemma initList_it (l : List Bool) :
    initList (itTM M ei eo) l = cfgI M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgI]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, itTM] <;> rfl
  · simp [pmrStk, itTM]

lemma haltList_it (out : List Bool) :
    (⟨none, (M.initialState, none), pmrStk M [] [] out (fun _ => [])⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) = haltList (itTM M ei eo) out := by
  simp only [haltList]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, itTM] <;> rfl
  · simp [pmrStk, itTM]

end ITRuns

/-- The encoding of a unary counter. -/
lemma bitEncode_list_bool_cons (b : Bool) (u : List Bool) :
    bitEncode (b :: u) = true :: b :: false :: bitEncode u := rfl

theorem isPolyTime_iterate {α : Type} [BitstringEncoding α] (s : α → α) (hs : IsPolyTime s)
    (c : ℕ) (hc : ∀ a, (bitEncode (s a)).length ≤ (bitEncode a).length + c) :
    IsPolyTime (fun p : α × List Bool => s^[p.2.length] p.1) := by
  classical
  obtain ⟨H⟩ := hs
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : M.Γ M.k₁ → Bool := H.outputAlphabet
  let N := itTM M ei eo
  have hrunM : ∀ a : α, TM2OutputsInTime M (List.map H.inputAlphabet.invFun (bitEncode a))
      (some (List.map H.outputAlphabet.invFun (bitEncode (s a))))
      (H.time.eval (bitEncode a).length) := fun a => H.outputsFun a
  -- the main loop
  have loop : ∀ (u : List Bool) (a : α) (Lb : ℕ) (o : Option Bool),
      (bitEncode a).length + c * u.length ≤ Lb →
      ∃ n ≤ u.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2),
        (flip bind N.step)^[n] (some (cfgI M 1 o (bitEncode u) (bitEncode a).reverse [] fun _ => [])) =
        some (haltList N (bitEncode (s^[u.length] a))) := by
    intro u
    induction u with
    | nil =>
      intro a Lb o hL
      have h1 := rIn_single (it1_nil M ei eo o (bitEncode a).reverse (fun _ => []))
      have h2 := finish_runI M ei eo (fun _ => []) (bitEncode a).reverse none []
      obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
      refine ⟨n, ?_, he.trans ?_⟩
      · simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.zero_add,
          List.length_reverse] at hn hL ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (bitEncode a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have hcu : c * (b :: u).length = c * u.length + c := by simp [Nat.mul_succ]
      have hsa : (bitEncode (s a)).length + c * u.length ≤ Lb := by
        have := hc a; omega
      have h1 := rIn_single (it1_tick M ei eo o b (bitEncode u) (bitEncode a).reverse
        (fun _ => []))
      have h2 := load_runI M ei eo (bitEncode u) (bitEncode a).reverse (fun _ => []) (some false)
      have hmid : Function.update (fun _ => []) M.k₀
          (((bitEncode a).reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
            Function.update (fun _ => []) M.k₀ (List.map H.inputAlphabet.invFun (bitEncode a)) := by
        congr 1; simp [ei, List.map_reverse]
      rw [hmid, initList_eq_update] at h2
      have h3 : ∃ n ≤ H.time.eval (bitEncode a).length,
          (flip bind N.step)^[n] (some (liftCfgI M (bitEncode u)
            (initList M (List.map H.inputAlphabet.invFun (bitEncode a))))) =
          some (cfgI M 3 none (bitEncode u) [] []
            (haltList M (List.map H.outputAlphabet.invFun (bitEncode (s a)))).stk) := by
        obtain ⟨⟨nM, hnM⟩, hleM⟩ := hrunM a
        exact ⟨nM, hleM, run_liftI M ei eo _ nM _ _ hnM⟩
      have h4 := unload_runI M ei eo (bitEncode u)
        (List.map H.outputAlphabet.invFun (bitEncode (s a))) none _ [] (haltList_stk_k₁ _ _)
      rw [haltList_update_k₁] at h4
      have hout : ((List.map H.outputAlphabet.invFun (bitEncode (s a))).map eo).reverse ++ [] =
          (bitEncode (s a)).reverse := by
        simp [eo, List.map_map]
      rw [hout] at h4
      have h5 := ih (s a) Lb none hsa
      rw [← Function.iterate_succ_apply] at h5
      have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5
      refine rIn_mono hall ?_
      have hTa : H.time.eval (bitEncode a).length ≤ H.time.eval Lb := eval_mono _ (by omega)
      have hsa' : (bitEncode (s a)).length ≤ Lb := by omega
      have ha' : (bitEncode a).length ≤ Lb := by omega
      have e1 : (bitEncode a).reverse.length = (bitEncode a).length := List.length_reverse
      have e2 : (List.map H.outputAlphabet.invFun (bitEncode (s a))).length =
          (bitEncode (s a)).length := List.length_map _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) := Nat.succ_mul _ _
      rw [List.length_cons, e4]
      omega
  refine ⟨⟨⟨N, Equiv.refl Bool, Equiv.refl Bool⟩, ?_, fun p => ?_⟩⟩
  · exact Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
      H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
      Polynomial.C (1 + c) * Polynomial.X + 2
  · set A := bitEncode p.1 with hA
    set U := bitEncode p.2 with hU
    have henc : (BitstringEncoding.toEncoding (α := α × List Bool)).encode p = delimit A ++ U := rfl
    have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
        ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p) = delimit A ++ U := by
      rw [henc]; exact List.map_id _
    have hUlen : p.2.length ≤ U.length := by
      rw [hU]
      clear hU hin henc
      induction p.2 with
      | nil => simp
      | cons b u ih => rw [bitEncode_list_bool_cons]; simp only [List.length_cons]; omega
    set n := ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p).length with hn
    have hn' : n = 2 * A.length + 1 + U.length := by rw [hn, henc]; simp [length_delimit]
    set Lb := (1 + c) * n with hLb
    have hL : A.length + c * p.2.length ≤ Lb := by
      rw [hLb, Nat.add_mul, Nat.one_mul]
      have : c * p.2.length ≤ c * n := Nat.mul_le_mul_left _ (by omega)
      omega
    have h1 := parse_runI M ei eo (fun _ => []) U A [] none
    have h2 := loop p.2 p.1 Lb (some false) hL
    simp only [List.append_nil] at h1
    have hall := rIn_trans h1 h2
    rw [← initList_it] at hall
    have hb : A.length + 1 + (p.2.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
        (Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
          H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
          Polynomial.C (1 + c) * Polynomial.X + 2).eval n := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp]
      rw [← hLb]
      have hk : p.2.length * (2 * Lb + 3 + H.time.eval Lb) ≤ n * (2 * Lb + 3 + H.time.eval Lb) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have key : ∀ l : List Bool, l = delimit A ++ U →
        TM2OutputsInTime N l (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := α)).encode (s^[p.2.length] p.1))))
          ((Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
            H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
            Polynomial.C (1 + c) * Polynomial.X + 2).eval n) := by
      rintro l rfl
      exact Classical.choice (by
        obtain ⟨m, hle, he⟩ := rIn_mono hall hb
        refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
        rw [Option.map_some]
        congr 2
        exact (List.map_id _).symm)
    exact key _ hin

end OMA.PolyTimeLib

/- Proof of `isPolyTime_const` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_const (b : β) : IsPolyTime (fun _ : α => b) := by
  let pushRev : List Bool →
      TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) →
      TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) :=
    fun l q => l.foldr (fun x acc => .push () (fun _ => x) acc) q
  let target : List Bool := bitEncode b
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .pop () (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.load (fun _ => none) <| .goto fun _ => ())
        (pushRev target.reverse (.load (fun _ => none) .halt))
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have stepAux_pushRev (l : List Bool)
      (q : TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool))
      (v : Option Bool) (st : List Bool) :
      TM2.stepAux (pushRev l q) v (fun _ => st) =
        TM2.stepAux q v (fun _ => l.reverse ++ st) := by
    induction l generalizing st with
    | nil => rfl
    | cons x xs ih =>
      show TM2.stepAux (.push () (fun _ => x) (pushRev xs q)) v (fun _ => st) = _
      simp only [TM2.stepAux]
      have hupd : Function.update (fun _ : Unit => st) () (x :: st) = (fun _ : Unit => x :: st) := by
        funext k; cases k; rfl
      rw [hupd, ih (x :: st)]
      simp [List.reverse_cons, List.append_assoc]
  have step_cons (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
    rfl
  have step_nil :
      N.step (cfg (some ()) []) = some (cfg none target) := by
    show some (TM2.stepAux (prog ()) none (fun _ => [])) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
    have hupd : Function.update (fun _ : Unit => ([] : List Bool)) () [] = (fun _ : Unit => []) := by
      funext k; cases k; rfl
    rw [hupd, stepAux_pushRev]
    simp only [TM2.stepAux, List.reverse_reverse, List.append_nil, cfg]
    rfl
  have run_all (s : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) s)) =
        some (cfg none target) := by
    induction s with
    | nil => exact rIn_single step_nil
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step_cons c s)) ih
      simpa [Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun a => ?_ }⟩
  set s := bitEncode a
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode a) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun ((toEncoding (α := β)).encode b) = target := by
    change List.map id target = target; simp
  have hb : s.length + 1 ≤
      (Polynomial.X + 1 : Polynomial ℕ).eval ((toEncoding (α := α)).encode a).length := by
    change s.length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval s.length
    simp
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (run_all s) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_snd` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_snd : IsPolyTime (Prod.snd : α × β → β) := by
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .pop () (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop () (fun _ _ => none) <| .goto fun _ => ())
        (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have step_true (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (true :: c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => true :: c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply, beq_self_eq_true,
      Bool.cond_true]
    rfl
  have step_false (rest : List Bool) :
      N.step (cfg (some ()) (false :: rest)) = some (cfg none rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => false :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply]
    rfl
  have run_delimit (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) (delimit s ++ t))) =
        some (cfg none t) := by
    induction s with
    | nil => exact rIn_single (step_false t)
    | cons c s ih =>
      have h1 := rIn_single (step_true c (delimit s ++ t))
      have h := rIn_trans h1 ih
      simpa [delimit, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X
            outputsFun := fun p => ?_ }⟩
  set s := bitEncode p.1
  set t := bitEncode p.2
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit s ++ t := by
    change List.map id (delimit s ++ t) = _
    simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := β)).encode p.2) = t := by
    change List.map id t = t
    simp
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * s.length + 1 + t.length := by
    change (delimit s ++ t).length = _
    simp [length_delimit]
  have hb : s.length + 1 ≤
      (Polynomial.X : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (run_delimit s t) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_dup` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_dup : IsPolyTime (fun a : α => (a, a)) := by
  let prog : Fin 3 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 3) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false) <|
            .push 2 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.push 0 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 2)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 3)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2⟩
  have step0_cons (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (c :: rest) s1 s2) =
        some (cfg (some 0) rest (c :: s1) (c :: s2)) := by
    show some (TM2.stepAux (prog 0) none (mk (c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, upd2, cfg]; rfl
  have step0_nil (s1 s2 : List Bool) :
      N.step (cfg (some 0) [] s1 s2) = some (cfg (some 1) [] s1 s2) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1) s2) = some (cfg (some 1) (c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 s2 : List Bool) :
      N.step (cfg (some 1) s0 [] s2) = some (cfg (some 2) (false :: s0) [] s2) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_cons (s0 s1 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 2) s0 s1 (c :: s2)) =
        some (cfg (some 2) (true :: c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 s1 (c :: s2))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step2_nil (s0 s1 : List Bool) :
      N.step (cfg (some 2) s0 s1 []) = some (cfg none s0 s1 []) := by
    show some (TM2.stepAux (prog 2) none (mk s0 s1 [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have run0 (a s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg (some 0) a s1 s2)) =
        some (cfg (some 1) [] (a.reverse ++ s1) (a.reverse ++ s2)) := by
    induction a generalizing s1 s2 with
    | nil => exact rIn_single (step0_nil s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_cons c a s1 s2)) (ih (c :: s1) (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (u a r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 2) (delimit u ++ a) [] r)) =
        some (cfg none (delimit (r.reverse ++ u) ++ a) [] []) := by
    induction r generalizing u with
    | nil => exact rIn_single (step2_nil (delimit u ++ a) [])
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons (delimit u ++ a) [] c r)) (ih (c :: u))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 3 * Polynomial.X + 3
            outputsFun := fun x => ?_ }⟩
  set a := bitEncode x
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode x) = a := by
    change List.map id a = a; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × α)).encode (x, x)) = delimit a ++ a := by
    change List.map id (delimit a ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (a.length + 1) + (a.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) a [] [])) =
        some (cfg none (delimit a ++ a) [] []) := by
    have h0 := run0 a [] []
    have h1 := run1 [] a.reverse a.reverse
    have h2 := run2 [] a a.reverse
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hb : (a.length + 1) + (a.length + 1) + (a.length + 1) ≤
      (3 * Polynomial.X + 3 : Polynomial ℕ).eval ((toEncoding (α := α)).encode x).length := by
    change _ ≤ (3 * Polynomial.X + 3 : Polynomial ℕ).eval a.length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_swap` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_swap : IsPolyTime (Prod.swap : α × β → β × α) := by
  let prog : Fin 4 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 4) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ o => o) <|
            .push 1 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 2 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.push 0 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 3)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 4)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2⟩
  have step0_true (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (true :: c :: rest) s1 s2) = some (cfg (some 0) rest (c :: s1) s2) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2) = some (cfg (some 1) rest s1 s2) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 1) (c :: rest) s1 s2) = some (cfg (some 1) rest s1 (c :: s2)) := by
    show some (TM2.stepAux (prog 1) none (mk (c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step1_nil (s1 s2 : List Bool) :
      N.step (cfg (some 1) [] s1 s2) = some (cfg (some 2) [] s1 s2) := by
    show some (TM2.stepAux (prog 1) none (mk [] s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 2) s0 (c :: s1) s2) = some (cfg (some 2) (c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_nil (s0 s2 : List Bool) :
      N.step (cfg (some 2) s0 [] s2) = some (cfg (some 3) (false :: s0) [] s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step3_cons (s0 s1 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 3) s0 s1 (c :: s2)) =
        some (cfg (some 3) (true :: c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 (c :: s2))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step3_nil (s0 s1 : List Bool) :
      N.step (cfg (some 3) s0 s1 []) = some (cfg none s0 s1 []) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have run0 (a rest s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit a ++ rest) s1 s2)) =
        some (cfg (some 1) rest (a.reverse ++ s1) s2) := by
    induction a generalizing s1 with
    | nil => exact rIn_single (step0_false rest s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_true c (delimit a ++ rest) s1 s2)) (ih (c :: s1))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (b s1 s2 : List Bool) :
      ∃ n ≤ b.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) b s1 s2)) =
        some (cfg (some 2) [] s1 (b.reverse ++ s2)) := by
    induction b generalizing s2 with
    | nil => exact rIn_single (step1_nil s1 s2)
    | cons c b ih =>
      have h := rIn_trans (rIn_single (step1_cons c b s1 s2)) (ih (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) s0 r s2)) =
        some (cfg (some 3) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step2_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons s0 c r s2)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run3 (u a r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 3) (delimit u ++ a) [] r)) =
        some (cfg none (delimit (r.reverse ++ u) ++ a) [] []) := by
    induction r generalizing u with
    | nil => exact rIn_single (step3_nil (delimit u ++ a) [])
    | cons c r ih =>
      have h1 := rIn_single (step3_cons (delimit u ++ a) [] c r)
      have h2 := ih (c :: u)
      have h := rIn_trans h1 h2
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  set a := bitEncode p.1
  set b := bitEncode p.2
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit a ++ b := by
    change List.map id (delimit a ++ b) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := β × α)).encode p.swap) = delimit b ++ a := by
    change List.map id (delimit b ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) (delimit a ++ b) [] [])) =
        some (cfg none (delimit b ++ a) [] []) := by
    have h0 := run0 a b [] []
    have h1 := run1 b a.reverse []
    have h2 := run2 [] a.reverse b.reverse
    have h3 := run3 [] a b.reverse
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2 h3
    exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1) ≤
      (2 * Polynomial.X + 4 : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_select` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_select :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  let prog : Fin 5 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 5) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ _ => none) <|
        .pop 0 (fun _ o => o) <|
        .pop 0 (fun v _ => v) <|
        .branch (fun v => v == some true)
          (.load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 4)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ o => o) <|
            .push 1 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) <| .goto fun _ => 3)
    else if q = 3 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) .halt)
    else
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ _ => none) <| .goto fun _ => 4)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 5)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (rest : List Bool) :
      N.step (cfg (some 0) (true :: true :: false :: rest) []) =
        some (cfg (some 1) rest []) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: true :: false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step0_false (rest : List Bool) :
      N.step (cfg (some 0) (true :: false :: false :: rest) []) =
        some (cfg (some 4) rest []) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: false :: false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_true (c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 1) (true :: c :: rest) s1) = some (cfg (some 1) rest (c :: s1)) := by
    show some (TM2.stepAux (prog 1) none (mk (true :: c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_false (rest s1 : List Bool) :
      N.step (cfg (some 1) (false :: rest) s1) = some (cfg (some 2) rest s1) := by
    show some (TM2.stepAux (prog 1) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 2) (c :: rest) s1) = some (cfg (some 2) rest s1) := by
    show some (TM2.stepAux (prog 2) none (mk (c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_nil (s1 : List Bool) :
      N.step (cfg (some 2) [] s1) = some (cfg (some 3) [] s1) := by
    show some (TM2.stepAux (prog 2) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step3_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 3) s0 (c :: s1)) = some (cfg (some 3) (c :: s0) s1) := by
    show some (TM2.stepAux (prog 3) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step3_nil (s0 : List Bool) :
      N.step (cfg (some 3) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 3) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step4_true (c : Bool) (rest : List Bool) :
      N.step (cfg (some 4) (true :: c :: rest) []) = some (cfg (some 4) rest []) := by
    show some (TM2.stepAux (prog 4) none (mk (true :: c :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step4_false (rest : List Bool) :
      N.step (cfg (some 4) (false :: rest) []) = some (cfg none rest []) := by
    show some (TM2.stepAux (prog 4) none (mk (false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have run1 (s rest s1 : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (delimit s ++ rest) s1)) =
        some (cfg (some 2) rest (s.reverse ++ s1)) := by
    induction s generalizing s1 with
    | nil => exact rIn_single (step1_false rest s1)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step1_true c (delimit s ++ rest) s1)) (ih (c :: s1))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (t s1 : List Bool) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) t s1)) =
        some (cfg (some 3) [] s1) := by
    induction t with
    | nil => exact rIn_single (step2_nil s1)
    | cons c t ih =>
      have h := rIn_trans (rIn_single (step2_cons c t s1)) ih
      simpa [Nat.add_comm] using h
  have run3 (s0 r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 3) s0 r)) =
        some (cfg none (r.reverse ++ s0) []) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step3_nil s0)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step3_cons s0 c r)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run4 (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) (delimit s ++ t) [])) =
        some (cfg none t []) := by
    induction s with
    | nil => exact rIn_single (step4_false t)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step4_true c (delimit s ++ t))) ih
      simpa [delimit, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨b, x, y⟩
  set s := bitEncode x
  set t := bitEncode y
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))) =
      true :: b :: false :: (delimit s ++ t) := by
    change List.map id (true :: b :: false :: (delimit s ++ t)) = _
    simp
  have hlen : ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))).length =
      2 * s.length + t.length + 4 := by
    change (true :: b :: false :: (delimit s ++ t)).length = _
    simp [length_delimit]; omega
  cases b with
  | true =>
    have hout : List.map (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if true then x else y)) = s := by
      change List.map id s = s; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1) + (t.length + 1) + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: true :: false :: (delimit s ++ t)) [])) =
          some (cfg none s []) := by
      have h0 := rIn_single (step0_true (delimit s ++ t))
      have h1 := run1 s t []
      have h2 := run2 t s.reverse
      have h3 := run3 [] s.reverse
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3
      exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
    have hb : 1 + (s.length + 1) + (t.length + 1) + (s.length + 1) ≤
        (Polynomial.X : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (true, (x, y))).length := by
      rw [hlen, Polynomial.eval_X]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  | false =>
    have hout : List.map (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if false then x else y)) = t := by
      change List.map id t = t; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: false :: false :: (delimit s ++ t)) [])) =
          some (cfg none t []) :=
      rIn_trans (rIn_single (step0_false (delimit s ++ t))) (run4 s t)
    have hb : 1 + (s.length + 1) ≤
        (Polynomial.X : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (false, (x, y))).length := by
      rw [hlen, Polynomial.eval_X]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natSucc` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natSucc_incBits : List Bool → List Bool
  | [] => [true]
  | false :: rest => true :: rest
  | true :: rest => false :: isPolyTime_natSucc_incBits rest

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_natSucc : IsPolyTime Nat.succ := by
  have incBits_encodePosNum (p : PosNum) :
      isPolyTime_natSucc_incBits (Computability.encodePosNum p) =
        Computability.encodePosNum (PosNum.succ p) := by
    induction p with
    | one => rfl
    | bit0 p _ => rfl
    | bit1 p ih =>
      simp only [Computability.encodePosNum, PosNum.succ, isPolyTime_natSucc_incBits, ih]
  have incBits_encodeNat (n : ℕ) :
      isPolyTime_natSucc_incBits (Computability.encodeNat n) =
        Computability.encodeNat (Nat.succ n) := by
    unfold Computability.encodeNat
    have hsucc : ((Nat.succ n : ℕ) : Num) = Num.succ (n : Num) := by
      apply Num.to_nat_inj.1
      simp [Num.cast_succ]
    rw [hsucc]
    cases h : (n : Num) with
    | zero => rfl
    | pos p =>
      simp only [Computability.encodeNum, Num.succ, Num.succ']
      exact incBits_encodePosNum p
  let prog : Fin 2 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 2) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.push 1 (fun _ => false) <| .load (fun _ => none) <| .goto fun _ => 0)
          (.push 0 (fun _ => true) <| .load (fun _ => none) <| .goto fun _ => 1)
    else
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <| .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (rest s1 : List Bool) :
      N.step (cfg (some 0) (true :: rest) s1) = some (cfg (some 0) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1) = some (cfg (some 1) (true :: rest) s1) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step0_nil (s1 : List Bool) :
      N.step (cfg (some 0) [] s1) = some (cfg (some 1) [true] s1) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1)) = some (cfg (some 1) (c :: s0) s1) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 : List Bool) :
      N.step (cfg (some 1) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have run1 (s0 r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r)) =
        some (cfg none (r.reverse ++ s0) []) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step1_nil s0)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run0 (s s1 : List Bool) :
      ∃ n ≤ 2 * s.length + s1.length + 2, (flip bind N.step)^[n] (some (cfg (some 0) s s1)) =
        some (cfg none (s1.reverse ++ isPolyTime_natSucc_incBits s) []) := by
    induction s generalizing s1 with
    | nil =>
      have h := rIn_trans (rIn_single (step0_nil s1)) (run1 [true] s1)
      exact rIn_mono h (by simp; omega)
    | cons c rest ih =>
      cases c with
      | false =>
        have h := rIn_trans (rIn_single (step0_false rest s1)) (run1 (true :: rest) s1)
        exact rIn_mono h (by simp; omega)
      | true =>
        have h := rIn_trans (rIn_single (step0_true rest s1)) (ih (false :: s1))
        have h' : (false :: s1).reverse ++ isPolyTime_natSucc_incBits rest =
            s1.reverse ++ isPolyTime_natSucc_incBits (true :: rest) := by
          simp [isPolyTime_natSucc_incBits, List.reverse_cons, List.append_assoc]
        rw [h'] at h
        exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 2
            outputsFun := fun n => ?_ }⟩
  set s := Computability.encodeNat n
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := ℕ)).encode n) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ)).encode (Nat.succ n)) = isPolyTime_natSucc_incBits s := by
    change List.map id (Computability.encodeNat (Nat.succ n)) = _
    rw [List.map_id, incBits_encodeNat]
  have hrun := run0 s []
  simp only [List.length_nil, List.reverse_nil, List.nil_append, add_zero] at hrun
  have hb : 2 * s.length + 2 ≤
      (2 * Polynomial.X + 2 : Polynomial ℕ).eval ((toEncoding (α := ℕ)).encode n).length := by
    change 2 * s.length + 2 ≤ (2 * Polynomial.X + 2 : Polynomial ℕ).eval s.length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨m, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natLt` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natLt_cmpBits (acc : Bool) : List Bool → List Bool → Bool
  | [], [] => acc
  | [], _ :: _ => true
  | _ :: _, [] => false
  | ba :: sa, bb :: sb =>
      isPolyTime_natLt_cmpBits (if ba == bb then acc else bb) sa sb

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_natLt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have hone : ((PosNum.one : PosNum) : ℕ) = 1 := rfl
  have pos_pos : ∀ p : PosNum, 0 < (p : ℕ) := by
    intro p
    induction p with
    | one => decide
    | bit0 p ih => simp only [PosNum.cast_bit0]; omega
    | bit1 p ih => simp only [PosNum.cast_bit1]; omega
  have cmp_pos (p q : PosNum) (acc : Bool) :
      isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p) (Computability.encodePosNum q) =
        if (p : ℕ) < (q : ℕ) then true else if (p : ℕ) = (q : ℕ) then acc else false := by
    induction p generalizing q acc with
    | one =>
      cases q with
      | one => simp [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
      | bit0 q' =>
        have hq := pos_pos q'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum q' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit0]
          split_ifs <;> first | rfl | omega
      | bit1 q' =>
        have hq := pos_pos q'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum q' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit1]
          split_ifs <;> first | rfl | omega
    | bit0 p' ih =>
      cases q with
      | one =>
        have hp := pos_pos p'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum p' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit0]
          split_ifs <;> first | rfl | omega
      | bit0 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit0 p'))
            (Computability.encodePosNum (PosNum.bit0 q')) =
            isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' acc]
        simp only [PosNum.cast_bit0]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' < q' + q' by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' < q' + q') by omega,
            show (p' : ℕ) + p' ≠ q' + q' by omega]
      | bit1 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit0 p'))
            (Computability.encodePosNum (PosNum.bit1 q')) =
            isPolyTime_natLt_cmpBits true (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' true]
        simp only [PosNum.cast_bit0, PosNum.cast_bit1]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' < q' + q' + 1 by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' < q' + q' + 1) by omega,
            show (p' : ℕ) + p' ≠ q' + q' + 1 by omega]
    | bit1 p' ih =>
      cases q with
      | one =>
        have hp := pos_pos p'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum p' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit1]
          split_ifs <;> first | rfl | omega
      | bit0 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit1 p'))
            (Computability.encodePosNum (PosNum.bit0 q')) =
            isPolyTime_natLt_cmpBits false (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' false]
        simp only [PosNum.cast_bit1, PosNum.cast_bit0]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' + 1 < q' + q' by omega]
        · simp [h, show ¬((q' : ℕ) + q' + 1 < q' + q') by omega]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' + 1 < q' + q') by omega,
            show (p' : ℕ) + p' + 1 ≠ q' + q' by omega]
      | bit1 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit1 p'))
            (Computability.encodePosNum (PosNum.bit1 q')) =
            isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' acc]
        simp only [PosNum.cast_bit1]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' + 1 < q' + q' + 1 by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' + 1 < q' + q' + 1) by omega,
            show (p' : ℕ) + p' ≠ q' + q' by omega]
  have cmp_nat (m n : ℕ) :
      isPolyTime_natLt_cmpBits false (Computability.encodeNat m) (Computability.encodeNat n) =
        decide (m < n) := by
    unfold Computability.encodeNat
    cases hm : (m : Num) with
    | zero =>
      have hm0 : m = 0 := by have := congrArg ((↑) : Num → ℕ) hm; simpa using this
      cases hn : (n : Num) with
      | zero =>
        have hn0 : n = 0 := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        subst hm0; subst hn0; rfl
      | pos q =>
        have hnq : n = (q : ℕ) := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        have hq := pos_pos q
        simp only [Computability.encodeNum]
        cases h : Computability.encodePosNum q with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q)
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hm0, hnq]
          exact (decide_eq_true hq).symm
    | pos p =>
      have hmp : m = (p : ℕ) := by have := congrArg ((↑) : Num → ℕ) hm; simpa using this
      have hp := pos_pos p
      cases hn : (n : Num) with
      | zero =>
        have hn0 : n = 0 := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        simp only [Computability.encodeNum]
        cases h : Computability.encodePosNum p with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p)
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hmp, hn0]
          exact (decide_eq_false (by omega)).symm
      | pos q =>
        have hnq : n = (q : ℕ) := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        simp only [Computability.encodeNum, cmp_pos p q false, hmp, hnq]
        by_cases hlt : (p : ℕ) < (q : ℕ)
        · simp [hlt]
        · simp [hlt]
  let cmpStmt (acc : Bool) :
      TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 6) (Option Bool × Option Bool) :=
    .pop 2 (fun _ o => (o, none)) <|
      .pop 0 (fun v o => (v.1, o)) <|
      .branch (fun v => v.1.isSome)
        (.branch (fun v => v.2.isSome)
          (.branch (fun v => if v.1 == v.2 then acc else v.2.getD false)
            (.load (fun _ => (none, none)) <| .goto fun _ => 3)
            (.load (fun _ => (none, none)) <| .goto fun _ => 2))
          (.load (fun _ => (none, none)) <| .goto fun _ => 4))
        (.branch (fun v => v.2.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 5)
          (.push 0 (fun _ => acc) <| .load (fun _ => (none, none)) .halt))
  let prog : Fin 6 →
      TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 6) (Option Bool × Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => (o, none)) <|
        .branch (fun v => v.1 == some true)
          (.pop 0 (fun _ o => (o, none)) <|
            .push 1 (fun v => v.1.getD false) <|
            .load (fun _ => (none, none)) <| .goto fun _ => 0)
          (.load (fun _ => (none, none)) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 1 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false) <|
            .load (fun _ => (none, none)) <| .goto fun _ => 1)
          (.load (fun _ => (none, none)) <| .goto fun _ => 2)
    else if q = 2 then
      cmpStmt false
    else if q = 3 then
      cmpStmt true
    else if q = 4 then
      .pop 2 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 4)
          (.push 0 (fun _ => false) <| .load (fun _ => (none, none)) .halt)
    else
      .pop 0 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 5)
          (.push 0 (fun _ => true) <| .load (fun _ => (none, none)) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 6
      main := 0
      σ := Option Bool × Option Bool
      initialState := (none, none)
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 6)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, (none, none), mk s0 s1 s2⟩
  let accLab (acc : Bool) : Fin 6 := if acc then 3 else 2
  have step0_true (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (true :: c :: rest) s1 s2) = some (cfg (some 0) rest (c :: s1) s2) := by
    show some (TM2.stepAux (prog 0) (none, none) (mk (true :: c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2) = some (cfg (some 1) rest s1 s2) := by
    show some (TM2.stepAux (prog 0) (none, none) (mk (false :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1) s2) = some (cfg (some 1) s0 s1 (c :: s2)) := by
    show some (TM2.stepAux (prog 1) (none, none) (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd1, upd2, cfg]; rfl
  have step1_nil (s0 s2 : List Bool) :
      N.step (cfg (some 1) s0 [] s2) = some (cfg (some 2) s0 [] s2) := by
    show some (TM2.stepAux (prog 1) (none, none) (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step4_cons (c : Bool) (sa : List Bool) :
      N.step (cfg (some 4) [] [] (c :: sa)) = some (cfg (some 4) [] [] sa) := by
    show some (TM2.stepAux (prog 4) (none, none) (mk [] [] (c :: sa))) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have step4_nil :
      N.step (cfg (some 4) [] [] []) = some (cfg none [false] [] []) := by
    show some (TM2.stepAux (prog 4) (none, none) (mk [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step5_cons (c : Bool) (sb : List Bool) :
      N.step (cfg (some 5) (c :: sb) [] []) = some (cfg (some 5) sb [] []) := by
    show some (TM2.stepAux (prog 5) (none, none) (mk (c :: sb) [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step5_nil :
      N.step (cfg (some 5) [] [] []) = some (cfg none [true] [] []) := by
    show some (TM2.stepAux (prog 5) (none, none) (mk [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_nil_nil (acc : Bool) :
      N.step (cfg (some (accLab acc)) [] [] []) = some (cfg none [acc] [] []) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk [] [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk [] [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_nil_cons (acc bb : Bool) (sb : List Bool) :
      N.step (cfg (some (accLab acc)) (bb :: sb) [] []) = some (cfg (some 5) sb [] []) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk (bb :: sb) [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk (bb :: sb) [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_cons_nil (acc ba : Bool) (sa : List Bool) :
      N.step (cfg (some (accLab acc)) [] [] (ba :: sa)) = some (cfg (some 4) [] [] sa) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk [] [] (ba :: sa))) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk [] [] (ba :: sa))) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_cons_cons (acc ba bb : Bool) (sa sb : List Bool) :
      N.step (cfg (some (accLab acc)) (bb :: sb) [] (ba :: sa)) =
        some (cfg (some (accLab (if ba == bb then acc else bb))) sb [] sa) := by
    cases acc <;> cases ba <;> cases bb <;> (
      dsimp only [accLab, cfg]
      simp [N, FinTM2.step, TM2.step, prog, cmpStmt, TM2.stepAux, mk]
      congr 2; funext k; fin_cases k <;> rfl)
  have run0 (a rest s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit a ++ rest) s1 s2)) =
        some (cfg (some 1) rest (a.reverse ++ s1) s2) := by
    induction a generalizing s1 with
    | nil => exact rIn_single (step0_false rest s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_true c (delimit a ++ rest) s1 s2)) (ih (c :: s1))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) s0 [] (r.reverse ++ s2)) := by
    induction r generalizing s2 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run4 (sa : List Bool) :
      ∃ n ≤ sa.length + 1, (flip bind N.step)^[n] (some (cfg (some 4) [] [] sa)) =
        some (cfg none [false] [] []) := by
    induction sa with
    | nil => exact rIn_single step4_nil
    | cons c sa ih =>
      have h := rIn_trans (rIn_single (step4_cons c sa)) ih
      simpa [Nat.add_comm] using h
  have run5 (sb : List Bool) :
      ∃ n ≤ sb.length + 1, (flip bind N.step)^[n] (some (cfg (some 5) sb [] [])) =
        some (cfg none [true] [] []) := by
    induction sb with
    | nil => exact rIn_single step5_nil
    | cons c sb ih =>
      have h := rIn_trans (rIn_single (step5_cons c sb)) ih
      simpa [Nat.add_comm] using h
  have run_cmp (sa sb : List Bool) (acc : Bool) :
      ∃ n ≤ sa.length + sb.length + 2,
        (flip bind N.step)^[n] (some (cfg (some (accLab acc)) sb [] sa)) =
          some (cfg none [isPolyTime_natLt_cmpBits acc sa sb] [] []) := by
    induction sa generalizing sb acc with
    | nil =>
      cases sb with
      | nil => exact rIn_mono (rIn_single (step_cmp_nil_nil acc)) (by omega)
      | cons bb sb =>
        have h := rIn_trans (rIn_single (step_cmp_nil_cons acc bb sb)) (run5 sb)
        exact rIn_mono h (by simp; omega)
    | cons ba sa ih =>
      cases sb with
      | nil =>
        have h := rIn_trans (rIn_single (step_cmp_cons_nil acc ba sa)) (run4 sa)
        exact rIn_mono h (by simp; omega)
      | cons bb sb =>
        have h := rIn_trans (rIn_single (step_cmp_cons_cons acc ba bb sa sb))
          (ih sb (if ba == bb then acc else bb))
        exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨m, n⟩
  set a := Computability.encodeNat m
  set b := Computability.encodeNat n
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ × ℕ)).encode (m, n)) = delimit a ++ b := by
    change List.map id (delimit a ++ b) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := Bool)).encode (decide (m < n))) =
      [isPolyTime_natLt_cmpBits false a b] := by
    change List.map id [decide (m < n)] = _
    rw [List.map_id, cmp_nat m n]
  have hrun : ∃ k ≤ (a.length + 1) + (a.length + 1) + (a.length + b.length + 2),
      (flip bind N.step)^[k] (some (cfg (some 0) (delimit a ++ b) [] [])) =
        some (cfg none [isPolyTime_natLt_cmpBits false a b] [] []) := by
    have h0 := run0 a b [] []
    have h1 := run1 b a.reverse []
    have h2 := run_cmp a b false
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := ℕ × ℕ)).encode (m, n)).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (a.length + 1) + (a.length + b.length + 2) ≤
      (2 * Polynomial.X + 4 : Polynomial ℕ).eval ((toEncoding (α := ℕ × ℕ)).encode (m, n)).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨k, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨k, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

theorem isPolyTime_fst : IsPolyTime (Prod.fst : α × β → α) := by
  simpa [Function.comp_def] using
    (isPolyTime_comp (isPolyTime_swap (α := α) (β := β))
      (isPolyTime_snd (α := β) (β := α)))

theorem isPolyTime_comp' {f : α → β} {g : β → γ} (hg : IsPolyTime g) (hf : IsPolyTime f) :
    IsPolyTime (fun x => g (f x)) := isPolyTime_comp hf hg

theorem isPolyTime_prodMap_left {f : α → γ} (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × β => (f p.1, p.2)) := by
  have h := isPolyTime_comp' (isPolyTime_swap (α := β) (β := γ))
    (isPolyTime_comp' (isPolyTime_prodMap_right (α := β) hf) (isPolyTime_swap (α := α) (β := β)))
  exact h

theorem isPolyTime_pair {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) := by
  have h := isPolyTime_comp' (isPolyTime_prodMap_left (β := γ) hf)
    (isPolyTime_comp' (isPolyTime_prodMap_right (α := α) hg) (isPolyTime_dup (α := α)))
  exact h

theorem isPolyTime_ite {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => if c x then f x else g x) :=
  isPolyTime_comp' (isPolyTime_select (β := β)) (isPolyTime_pair hc (isPolyTime_pair hf hg))

/- ## Assembly of H2 -/

lemma length_encodePosNum_succ (p : PosNum) :
    (Computability.encodePosNum (PosNum.succ p)).length ≤
      (Computability.encodePosNum p).length + 1 := by
  induction p with
  | one => simp [PosNum.succ, Computability.encodePosNum]
  | bit0 p _ => simp [PosNum.succ, Computability.encodePosNum]
  | bit1 p ih => simp [PosNum.succ, Computability.encodePosNum]; omega

lemma length_encodeNat_succ (n : ℕ) :
    (Computability.encodeNat (n + 1)).length ≤ (Computability.encodeNat n).length + 1 := by
  unfold Computability.encodeNat
  have : ((n + 1 : ℕ) : Num) = Num.succ (n : Num) := by
    apply Num.to_nat_inj.1; simp [Num.cast_succ]
  rw [this]
  cases h : (n : Num) with
  | zero => simp [Num.succ, Num.succ', Computability.encodeNum, Computability.encodePosNum]
  | pos p =>
    simpa [Num.succ, Num.succ', Computability.encodeNum] using length_encodePosNum_succ p

end OMA.PolyTimeLib


namespace BoundedWitness

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib Turing

theorem isPolyTime_not : IsPolyTime Bool.not := by
  obtain ⟨M⟩ := isPolyTime_id (α := Bool)
  refine ⟨{ M with
    outputAlphabet := M.outputAlphabet.trans Equiv.boolNot
    outputsFun := fun a => ?_ }⟩
  convert M.outputsFun a using 1
  cases a <;> simp [Equiv.boolNot, BitstringEncoding.toEncoding]

private theorem iterate_succ_zero (n : ℕ) : Nat.succ^[n] 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]

/-- Compute a bit-list length as a binary natural via a counted loop. -/
theorem time_length : IsPolyTime (List.length : List Bool → ℕ) := by
  have size (n : ℕ) : (bitEncode n.succ).length ≤ (bitEncode n).length + 1 :=
    length_encodeNat_succ n
  have iterate := isPolyTime_iterate Nat.succ isPolyTime_natSucc 1 size
  have length : IsPolyTime (fun xs : List Bool => Nat.succ^[xs.length] 0) :=
    isPolyTime_comp' iterate (isPolyTime_pair (isPolyTime_const (0 : ℕ)) isPolyTime_id)
  simpa only [iterate_succ_zero] using length

end BoundedWitness


/- A linear-time machine for appending two lists in the pinned encoding. -/

namespace PnpBitLists

open ComplexityTheory BitstringEncoding Turing StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono)

private abbrev Stacks := Fin 2
private abbrev Label := Fin 3
private abbrev Register := Option Bool
private abbrev Statement := TM2.Stmt (fun _ : Stacks => Bool) Label Register

private def program (label : Label) : Statement :=
  if label = 0 then
    -- A first-component bit has the form true,true,true,b,true,false.
    .pop 0 (fun _ bit => bit) <|
      .branch (· == some true)
        (.pop 0 (fun s _ => s) <|
         .pop 0 (fun s _ => s) <|
         .pop 0 (fun _ bit => bit) <|
         .pop 0 (fun s _ => s) <|
         .pop 0 (fun s _ => s) <|
         .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 0))
        (.load (fun _ => none) <| .goto (fun _ => 1))
  else if label = 1 then
    -- A second-component bit has the form true,b,false.
    .pop 0 (fun _ bit => bit) <|
      .branch Option.isSome
        (.pop 0 (fun _ bit => bit) <|
         .pop 0 (fun s _ => s) <|
         .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 1))
        (.load (fun _ => none) <| .goto (fun _ => 2))
  else
    -- The buffer holds the concatenation in reverse order. Frame each bit on the way back.
    .pop 1 (fun _ bit => bit) <|
      .branch Option.isSome
        (.push 0 (fun _ => false) <| .push 0 (·.getD false) <| .push 0 (fun _ => true) <|
          .load (fun _ => none) <| .goto (fun _ => 2))
        (.load (fun _ => none) .halt)

private abbrev machine : FinTM2 where
  K := Stacks
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Bool
  Λ := Label
  main := 0
  σ := Register
  initialState := none
  m := program

private def stackLists (input buffer : List Bool) : Stacks → List Bool :=
  fun k => if k = 0 then input else buffer

private theorem update_input (input buffer next : List Bool) :
    Function.update (stackLists input buffer) 0 next = stackLists next buffer := by
  funext k
  fin_cases k <;> rfl

private theorem update_buffer (input buffer next : List Bool) :
    Function.update (stackLists input buffer) 1 next = stackLists input next := by
  funext k
  fin_cases k <;> rfl

private def config (label : Option Label) (input buffer : List Bool) : machine.Cfg :=
  ⟨label, none, stackLists input buffer⟩

private theorem step_first (b : Bool) (rest buffer : List Bool) :
    machine.step (config (some 0) (true :: true :: true :: b :: true :: false :: rest) buffer) =
      some (config (some 0) rest (b :: buffer)) := by
  change some (TM2.stepAux (program 0) none
    (stackLists (true :: true :: true :: b :: true :: false :: rest) buffer)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_input, update_buffer, config]
  all_goals rfl

private theorem step_separator (rest buffer : List Bool) :
    machine.step (config (some 0) (false :: rest) buffer) = some (config (some 1) rest buffer) := by
  change some (TM2.stepAux (program 0) none (stackLists (false :: rest) buffer)) = _
  simp [program, TM2.stepAux, stackLists, update_input, config]; rfl

private theorem step_second (b : Bool) (rest buffer : List Bool) :
    machine.step (config (some 1) (true :: b :: false :: rest) buffer) =
      some (config (some 1) rest (b :: buffer)) := by
  change some (TM2.stepAux (program 1) none (stackLists (true :: b :: false :: rest) buffer)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_input, update_buffer, config]
  all_goals rfl

private theorem step_second_done (buffer : List Bool) :
    machine.step (config (some 1) [] buffer) = some (config (some 2) [] buffer) := by
  change some (TM2.stepAux (program 1) none (stackLists [] buffer)) = _
  simp [program, TM2.stepAux, stackLists, update_input, config]; rfl

private theorem step_return (b : Bool) (output buffer : List Bool) :
    machine.step (config (some 2) output (b :: buffer)) =
      some (config (some 2) (true :: b :: false :: output) buffer) := by
  change some (TM2.stepAux (program 2) none (stackLists output (b :: buffer))) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_input, update_buffer, config]
  all_goals rfl

private theorem step_halt (output : List Bool) :
    machine.step (config (some 2) output []) = some (config none output []) := by
  change some (TM2.stepAux (program 2) none (stackLists output [])) = _
  simp [program, TM2.stepAux, stackLists, update_buffer, config]; rfl

private theorem encode_cons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl

private theorem encode_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [encode_cons, ih]

private theorem encode_length (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [encode_cons, ih]; omega

private theorem run_first (xs rest buffer : List Bool) :
    ∃ n ≤ xs.length + 1, (flip bind machine.step)^[n]
      (some (config (some 0) (delimit (bitEncode xs) ++ rest) buffer)) =
        some (config (some 1) rest (xs.reverse ++ buffer)) := by
  induction xs generalizing buffer with
  | nil => exact rIn_single (step_separator rest buffer)
  | cons b xs ih =>
    have next := step_first b (delimit (bitEncode xs) ++ rest) buffer
    have run := rIn_trans (rIn_single next) (ih (b :: buffer))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)

private theorem run_second (ys buffer : List Bool) :
    ∃ n ≤ ys.length + 1, (flip bind machine.step)^[n]
      (some (config (some 1) (bitEncode ys) buffer)) =
        some (config (some 2) [] (ys.reverse ++ buffer)) := by
  induction ys generalizing buffer with
  | nil => exact rIn_single (step_second_done buffer)
  | cons b ys ih =>
    have run := rIn_trans (rIn_single (step_second b (bitEncode ys) buffer)) (ih (b :: buffer))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)

private theorem run_return (buffer output : List Bool) :
    ∃ n ≤ buffer.length + 1, (flip bind machine.step)^[n]
      (some (config (some 2) output buffer)) =
        some (config none (bitEncode buffer.reverse ++ output) []) := by
  induction buffer generalizing output with
  | nil => exact rIn_single (step_halt output)
  | cons b buffer ih =>
    have run := rIn_trans (rIn_single (step_return b output buffer)) (ih (true :: b :: false :: output))
    simp only [List.reverse_cons, encode_append, encode_cons, List.append_assoc]
    exact rIn_mono run (by simp; omega)

/-- Concatenation preserves every payload bit and runs in linear time in the
canonical input size. It gives the snoc operation used by the witness finder. -/
theorem isPolyTime_append :
    IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 3
            outputsFun := fun (x,y) => ?_ }⟩
  have first := run_first x (bitEncode y) []
  simp only [List.append_nil] at first
  have run := rIn_trans (rIn_trans first (run_second y x.reverse))
    (run_return (y.reverse ++ x.reverse) [])
  let n := Classical.choose run
  have hn : n ≤ (x.length+1) + (y.length+1) + ((y.reverse ++ x.reverse).length+1) :=
    (Classical.choose_spec run).1
  have path := (Classical.choose_spec run).2
  refine { steps := n, evals_in_steps := ?_, steps_le_m := ?_ }
  · change (flip bind machine.step)^[n]
        (some (initList machine (List.map id (delimit (bitEncode x) ++ bitEncode y)))) =
      some (haltList machine (List.map id (bitEncode (x ++ y))))
    have init_eq (l : List Bool) : initList machine l = config (some 0) l [] := by
      simp only [initList, config, machine]
      rfl
    have halt_eq (l : List Bool) : haltList machine l = config none l [] := by
      simp only [haltList, config, machine]
      rfl
    rw [List.map_id, List.map_id, init_eq, halt_eq]
    dsimp only [n]
    simpa only [List.reverse_append, List.reverse_reverse, List.append_nil] using path
  · change n ≤ (Polynomial.X + 3 : Polynomial ℕ).eval
      (delimit (bitEncode x) ++ bitEncode y).length
    simp only [List.length_append, List.length_reverse] at hn
    simp [encode_length]
    omega


end PnpBitLists


/- A linear-time parser for a triple-framed bit-list field and its raw suffix. -/




/- Canonical bit-list operations used by bounded witness search. -/

namespace WitnessMachinePrimitives

open ComplexityTheory BitstringEncoding Turing StateTransition Function

/-- A Boolean followed by a bit list has the same encoding as their cons. -/
theorem isPolyTime_cons : IsPolyTime (fun p : Bool × List Bool => p.1 :: p.2) := by
  let machine := idComputableInPolyTime (bitEncode : Bool × List Bool → List Bool)
  exact ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := machine.outputsFun }⟩

private def block (expand : Bool) (bit : Bool) : List Bool :=
  if expand then [false, bit, true] else [bit]

private def pushEncoded (read : Option Bool → Bool)
    (next : TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)) :
    TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool) :=
  .push true (fun _ => false) (.push true read (.push true (fun _ => true) next))

private abbrev blockMachine (expand : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ :=
    .pop false (fun _ bit => bit) <|
      .branch Option.isSome
        (.pop false (fun _ bit => bit) <|
          .pop false (fun old _ => old) <|
            if expand then
              pushEncoded (fun _ => true) <|
                pushEncoded (fun bit => bit.getD false) <|
                  pushEncoded (fun _ => false) (.goto fun _ => ())
            else
              pushEncoded (fun bit => bit.getD false) (.goto fun _ => ()))
        .halt

private def blockCfg (expand : Bool) (label : Option Unit) (bit : Option Bool)
    (input output : List Bool) : (blockMachine expand).Cfg :=
  ⟨label, bit, fun stack => if stack then output else input⟩

private theorem blockCfg_ext (expand : Bool) {left right : (blockMachine expand).Cfg}
    (hLabel : left.l = right.l) (hState : left.var = right.var)
    (hStack : ∀ stack, left.stk stack = right.stk stack) : left = right := by
  cases left
  cases right
  cases hLabel
  cases hState
  congr 1
  exact funext hStack

private theorem blockStep (expand bit : Bool) (rest output : List Bool) (state : Option Bool) :
    (blockMachine expand).step (blockCfg expand (some ()) state (bitEncode (bit :: rest)) output) =
      some (blockCfg expand (some ()) (some bit) (bitEncode rest)
        (bitEncode (block expand bit) ++ output)) := by
  cases expand <;> apply congrArg some <;> apply blockCfg_ext <;>
    first | rfl | (intro stack; cases stack <;> rfl)

private theorem blockStop (expand : Bool) (output : List Bool) (state : Option Bool) :
    (blockMachine expand).step (blockCfg expand (some ()) state [] output) =
      some (blockCfg expand none none [] output) := by
  apply congrArg some
  apply blockCfg_ext
  · rfl
  · rfl
  · intro stack
    cases stack <;> rfl

private theorem bitEncode_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change true :: x :: false :: bitEncode (tail ++ ys) =
      (true :: x :: false :: bitEncode tail) ++ bitEncode ys
    rw [ih]
    rfl

private theorem blockRun (expand : Bool) (input output : List Bool) (state : Option Bool) :
    (flip bind (blockMachine expand).step)^[input.length + 1]
        (some (blockCfg expand (some ()) state (bitEncode input) output)) =
      some (blockCfg expand none none [] (bitEncode (input.reverse.flatMap (block expand)) ++ output)) := by
  induction input generalizing output state with
  | nil => exact blockStop expand output state
  | cons bit rest ih =>
    rw [List.length_cons, iterate_succ_apply]
    change (flip bind (blockMachine expand).step)^[rest.length + 1]
      ((blockMachine expand).step (blockCfg expand (some ()) state (bitEncode (bit :: rest)) output)) = _
    rw [blockStep, ih, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      bitEncode_append, List.append_assoc]

/-- Reversing input order and optionally expanding each bit takes one transition per input element. -/
private theorem isPolyTime_block (expand : Bool) :
    IsPolyTime (fun input : List Bool => input.reverse.flatMap (block expand)) := by
  refine ⟨{
    tm := blockMachine expand
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime (blockMachine expand) (List.map id (bitEncode input))
    (some (List.map id (bitEncode (input.reverse.flatMap (block expand))))) _
  simp only [List.map_id]
  refine ⟨⟨input.length + 1, ?_⟩, ?_⟩
  · have hInit : initList (blockMachine expand) (bitEncode input) =
        blockCfg expand (some ()) none (bitEncode input) [] := by
      unfold initList blockCfg
      congr 1
      funext stack
      cases stack <;> rfl
    have hHalt (output : List Bool) : haltList (blockMachine expand) output =
        blockCfg expand none none [] output := rfl
    change (flip bind (blockMachine expand).step)^[input.length + 1]
      (some (initList (blockMachine expand) (bitEncode input))) =
      some (haltList (blockMachine expand) (bitEncode (input.reverse.flatMap (block expand))))
    rw [hInit, hHalt]
    simpa only [List.append_nil] using blockRun expand input [] none
  · change input.length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hSize (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
      induction xs with
      | nil => rfl
      | cons bit tail ih =>
        change (true :: bit :: false :: bitEncode tail).length = 3 * (bit :: tail).length
        simp only [List.length_cons, ih]
        omega
    rw [hSize]
    omega

/-- Reversing an ordinary bit list is polynomial-time under the canonical encoding. -/
theorem isPolyTime_reverse : IsPolyTime (List.reverse : List Bool → List Bool) := by
  have h (xs : List Bool) : xs.flatMap (block false) = xs := by
    induction xs with
    | nil => rfl
    | cons b rest ih => simp [block, ih]
  simpa only [h] using isPolyTime_block false

/-- Reframing a bit list as data, with reversed output order. -/
theorem isPolyTime_reverse_bitEncode :
    IsPolyTime (fun input : List Bool => (bitEncode input).reverse) := by
  have h (input : List Bool) : input.reverse.flatMap (block true) = (bitEncode input).reverse := by
    induction input with
    | nil => rfl
    | cons bit rest ih =>
      change (bit :: rest).reverse.flatMap (block true) =
        (true :: bit :: false :: bitEncode rest).reverse
      rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, ih]
      simp only [block, if_true, List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl
  simpa only [h] using isPolyTime_block true


end WitnessMachinePrimitives


/- Binary addressing in the lexicographic truth-table stream. -/




/- A linear-time TM2 for the numeric value of a big-endian Boolean address. -/




/- A linear-time transducer from canonical naturals to big-endian bit lists. -/

namespace CounterMachine

open ComplexityTheory BitstringEncoding Computability Turing StateTransition Function

private abbrev tailMachine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := .pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) .halt))

private theorem tail_step (input : List Bool) :
    tailMachine.step (initList tailMachine (bitEncode input)) =
      some (haltList tailMachine (bitEncode input.tail)) := by
  cases input with
  | nil => rfl
  | cons b rest => rfl

/-- Drop a tagged bit from a canonically encoded list in one transition. -/
theorem isPolyTime_tail : IsPolyTime (List.tail : List Bool → List Bool) := by
  refine ⟨{
    tm := tailMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime tailMachine (List.map id (bitEncode input))
    (some (List.map id (bitEncode input.tail))) _
  simp only [List.map_id, Polynomial.eval_one]
  refine ⟨⟨1, tail_step input⟩, Nat.le_refl 1⟩


end CounterMachine


/- A total, polynomial-time codec for three raw bit-list fields. -/

namespace StreamingPayload

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open PnpBitLists WitnessMachinePrimitives

theorem bitEncode_length (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons head rest ih =>
    rw [bitEncode_list_bool_cons]
    simp only [List.length_cons, ih]
    omega

theorem isPolyTime_nonempty : IsPolyTime (fun l : List Bool => !l.isEmpty) := by
  have h := isPolyTime_comp' isPolyTime_natLt
    (isPolyTime_pair (isPolyTime_const (0 : ℕ)) BoundedWitness.time_length)
  convert h using 1
  funext l
  cases l <;> simp


end StreamingPayload


/- Polynomial-time numerical and Boolean wrappers for streaming witness search. -/

namespace StreamingNumbers

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib

theorem time_length : IsPolyTime (List.length : List Bool → ℕ) := BoundedWitness.time_length

theorem time_not : IsPolyTime Bool.not := BoundedWitness.isPolyTime_not

theorem time_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have time := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_const false)
  convert time using 1
  funext p
  rcases p with ⟨a, b⟩
  cases a <;> rfl

theorem time_bool_eq : IsPolyTime (fun p : Bool × Bool => p.1 == p.2) := by
  have time := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_comp' time_not isPolyTime_snd)
  convert time using 1
  funext p
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem time_nat_eq : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have notLess : IsPolyTime (fun p : ℕ × ℕ => !decide (p.1 < p.2)) :=
    isPolyTime_comp' time_not isPolyTime_natLt
  have notGreater : IsPolyTime (fun p : ℕ × ℕ => !decide (p.2 < p.1)) :=
    isPolyTime_comp' (f := Prod.swap) (g := fun p : ℕ × ℕ => !decide (p.1 < p.2))
      notLess isPolyTime_swap
  have both := isPolyTime_comp' time_and (isPolyTime_pair notLess notGreater)
  convert both using 1
  funext p
  rcases p with ⟨a, b⟩
  rcases lt_trichotomy a b with left | equal | right
  · simp [left, left.ne]
  · subst b
    simp
  · simp [right, right.ne.symm]

end StreamingNumbers

/- From GapHashAmplification. -/

/- Concentration for independent bounded samples, as an amplification input. -/

namespace GapHashAmplification
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Independent centered `[0,1]` samples have exponentially small probability
of exceeding their aggregate expectation by at least one sixth per sample. -/
theorem centered_upper_tail (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (meas : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (independent : iIndepFun (fun i ω => X i ω - μ[X i]) μ) :
    μ.real {ω | (n : ℝ)/6 ≤ ∑ i : Fin n, (X i ω - μ[X i])} ≤ Real.exp (-(n : ℝ)/18) := by
  have subg : ∀ i : Fin n, HasSubgaussianMGF (fun ω => X i ω - μ[X i]) (1/4 : ℝ≥0) μ := by
    intro i
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := (0 : ℝ)) (b := 1) (meas i) (bounded i)
    convert h using 1 <;> norm_num
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun independent
    (s := (Finset.univ : Finset (Fin n))) (c := fun _ => (1/4 : ℝ≥0))
    (fun i _ => subg i) (show (0 : ℝ) ≤ (n : ℝ)/6 by positivity)
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have exponent : -((n : ℝ)/6)^2 / (2 * ((∑ _i : Fin n, (1/4 : ℝ≥0)) : ℝ)) = -(n : ℝ)/18 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_ofNat]
    norm_num
    field_simp
    ring
  simp only [NNReal.coe_sum] at h
  exact h.trans_eq (congrArg Real.exp exponent)

/-- If each independent bad-event indicator has mean at most one third,
the probability that at least half the samples are bad is exponentially small. -/
theorem half_bad_upper_tail (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (meas : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (means : ∀ i, μ[X i] ≤ 1/3)
    (independent : iIndepFun (fun i ω => X i ω - μ[X i]) μ) :
    μ.real {ω | (n : ℝ)/2 ≤ ∑ i : Fin n, X i ω} ≤ Real.exp (-(n : ℝ)/18) := by
  have sumMeans : (∑ i : Fin n, μ[X i]) ≤ (n : ℝ)/3 := by
    calc
      _ ≤ ∑ _i : Fin n, (1/3 : ℝ) := Finset.sum_le_sum (fun i _ => means i)
      _ = _ := by simp; ring
  apply (measureReal_mono (μ := μ) ?_).trans (centered_upper_tail μ n hn X meas bounded independent)
  intro ω hω
  change (n : ℝ)/2 ≤ ∑ i : Fin n, X i ω at hω
  change (n : ℝ)/6 ≤ ∑ i : Fin n, (X i ω - μ[X i])
  rw [Finset.sum_sub_distrib]
  linarith

/-- A finite union bound converts per-predicate failure estimates into one
sample which avoids every bad event. -/
theorem exists_avoids_all {ι : Type} [Fintype ι] (bad : ι → Set Ω) (ε : ℝ)
    (each : ∀ i, μ.real (bad i) ≤ ε) (budget : (Fintype.card ι : ℝ)*ε < 1) :
    ∃ ω, ∀ i, ω ∉ bad i := by
  classical
  have h : μ.real (⋃ i, bad i) < 1 := by
    calc
      _ ≤ ∑ i, μ.real (bad i) := measureReal_iUnion_fintype_le bad
      _ ≤ ∑ _i : ι, ε := Finset.sum_le_sum (fun i _ => each i)
      _ = (Fintype.card ι : ℝ)*ε := by simp
      _ < 1 := budget
  by_contra! none
  have all : (⋃ i, bad i) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact none ω
  rw [all, probReal_univ] at h
  exact (lt_irrefl (1 : ℝ)) h

/-- For uniform independent draws from a finite nonempty seed space, a bad
subset of measure at most one third appears in at least half the positions
with probability at most `exp (-n/18)`. -/
theorem uniform_half_bad {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] [MeasurableSpace D]
    [DiscreteMeasurableSpace D] (n : ℕ) (hn : 0 < n) (B : Finset D)
    (rare : (uniformOn (Set.univ : Set D)).real (B : Set D) ≤ 1/3) :
    let ν : Measure (Fin n → D) := Measure.pi (fun _ => uniformOn (Set.univ : Set D))
    ν.real {sample | (n : ℝ)/2 ≤ ∑ i : Fin n, if sample i ∈ B then (1 : ℝ) else 0} ≤
      Real.exp (-(n : ℝ)/18) := by
  classical
  dsimp only
  let μ₀ : Measure D := uniformOn Set.univ
  let ν : Measure (Fin n → D) := Measure.pi (fun _ => μ₀)
  let f : D → ℝ := fun d => if d ∈ B then 1 else 0
  let X : Fin n → (Fin n → D) → ℝ := fun i sample => f (sample i)
  have fm : Measurable f := Measurable.of_discrete
  have xm : ∀ i, Measurable (X i) := fun i => fm.comp (measurable_pi_apply i)
  have bounded : ∀ i, ∀ᵐ sample ∂ν, X i sample ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    filter_upwards with sample
    simp only [X, f, Set.mem_Icc]
    split <;> norm_num
  have mean : ∀ i, ν[X i] ≤ 1/3 := by
    intro i
    have hm : ν[X i] = μ₀[f] := by
      change (∫ sample : Fin n → D, f (sample i) ∂(Measure.pi (fun _ : Fin n => μ₀))) = _
      exact integral_comp_eval (μ := fun _ : Fin n => μ₀) (i := i) fm.aestronglyMeasurable
    rw [hm]
    have hf : f = (B : Set D).indicator (fun _ => (1 : ℝ)) := by
      funext d; simp [f, Set.indicator]
    rw [hf]
    change (∫ x : D, (B : Set D).indicator (1 : D → ℝ) x ∂μ₀) ≤ _
    rw [integral_indicator_one B.measurableSet]
    exact rare
  have indep : iIndepFun X ν := by
    exact iIndepFun_pi (fun _ => fm.aemeasurable)
  have center : iIndepFun (fun i sample => X i sample - ν[X i]) ν := by
    have hc := indep.comp (fun i x => x - ν[X i]) (fun _ => measurable_id.sub_const _)
    exact hc
  exact half_bad_upper_tail ν n hn X (fun i => (xm i).aemeasurable) bounded mean center

theorem uniform_rare_of_card {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    [MeasurableSpace D] [DiscreteMeasurableSpace D] (B : Finset D)
    (rare : 3*B.card ≤ Fintype.card D) :
    (uniformOn (Set.univ : Set D)).real (B : Set D) ≤ 1/3 := by
  have h := uniformOn_apply_finset (s := (Finset.univ : Finset D)) (t := B)
  have measure : uniformOn (Set.univ : Set D) (B : Set D) =
      (B.card : ℝ≥0∞) / Fintype.card D := by simpa using h
  change (uniformOn (Set.univ : Set D) (B : Set D)).toReal ≤ 1/3
  rw [measure, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  have positive : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ positive).mpr
  have hc : (3 : ℝ)*(B.card : ℝ) ≤ Fintype.card D := by exact_mod_cast rare
  linarith

/-- One independently sampled tuple works simultaneously for a finite family
of bad sets whenever the explicit union-bound budget is below one. -/
theorem uniform_simultaneous {D I : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    [MeasurableSpace D] [DiscreteMeasurableSpace D] [Fintype I]
    (n : ℕ) (hn : 0 < n) (bad : I → Finset D)
    (rare : ∀ i, 3*(bad i).card ≤ Fintype.card D)
    (budget : (Fintype.card I : ℝ)*Real.exp (-(n : ℝ)/18) < 1) :
    ∃ sample : Fin n → D, ∀ i : I,
      2*((univ : Finset (Fin n)).filter (fun j => sample j ∈ bad i)).card < n := by
  classical
  let ν : Measure (Fin n → D) := Measure.pi (fun _ => uniformOn (Set.univ : Set D))
  let events (i : I) : Set (Fin n → D) :=
    {sample | (n : ℝ)/2 ≤ ∑ j : Fin n, if sample j ∈ bad i then (1 : ℝ) else 0}
  have each (i : I) : ν.real (events i) ≤ Real.exp (-(n : ℝ)/18) :=
    uniform_half_bad n hn (bad i) (uniform_rare_of_card (bad i) (rare i))
  obtain ⟨sample, hsample⟩ := exists_avoids_all ν events _ each budget
  refine ⟨sample,fun i => ?_⟩
  have h := hsample i
  change ¬ (n : ℝ)/2 ≤ ∑ j : Fin n, if sample j ∈ bad i then (1 : ℝ) else 0 at h
  have heq : (∑ j : Fin n, if sample j ∈ bad i then (1 : ℝ) else 0) =
      (((univ : Finset (Fin n)).filter (fun j => sample j ∈ bad i)).card : ℝ) := by
    simp
  rw [heq] at h
  have hr : (2 : ℝ)*(((univ : Finset (Fin n)).filter (fun j => sample j ∈ bad i)).card : ℝ) < n := by linarith
  exact_mod_cast hr

/-- A logarithmic sample count suffices for the union-bound budget. -/
theorem logarithmic_budget (N n : ℕ)
    (h : Real.log ((N : ℝ)+1) < (n : ℝ)/18) :
    (N : ℝ)*Real.exp (-(n : ℝ)/18) < 1 := by
  have p : (0 : ℝ) < (N : ℝ)+1 := by positivity
  have hsmall : Real.exp (Real.log ((N : ℝ)+1) - (n : ℝ)/18) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    linarith
  rw [Real.exp_sub, Real.exp_log p] at hsmall
  have heq : -(n : ℝ)/18 = -((n : ℝ)/18) := by ring
  rw [heq, Real.exp_neg, div_eq_mul_inv] at *
  have hn : 0 < Real.exp ((n : ℝ)/18) := Real.exp_pos _
  simp only [div_eq_mul_inv] at hsmall hn ⊢
  nlinarith [inv_pos.mpr hn]

end GapHashAmplification

/- From GapAffineHash. -/

/- Exact pairwise bucket counts for random affine maps on bitvectors. -/

namespace OMA.GapAffineHash

open scoped BigOperators

abbrev Bit := ZMod 2
abbrev Word (width : ℕ) := Fin width → Bit
abbrev Row (width : ℕ) := Word width × Bit
abbrev Seed (width buckets : ℕ) := Fin buckets → Row width

def rowValue {width : ℕ} (row : Row width) (x : Word width) : Bit :=
  (∑ i, row.1 i * x i) + row.2

/-- A seed contains one coefficient row and one offset per output bit. -/
def hash {width buckets : ℕ} (seed : Seed width buckets) (x : Word width) : Word buckets :=
  fun j => rowValue (seed j) x

private theorem hash_add {width buckets : ℕ} (seed other : Seed width buckets) (x : Word width) :
    hash (seed+other) x = hash seed x + hash other x := by
  funext j
  simp only [hash, rowValue, Pi.add_apply, Prod.fst_add, Prod.snd_add,
    add_mul, Finset.sum_add_distrib]
  ring

def readPair {width buckets : ℕ} (x y : Word width) (seed : Seed width buckets) :
    Word buckets × Word buckets := (hash seed x,hash seed y)

private theorem read_add {width buckets : ℕ} (x y : Word width) (s t : Seed width buckets) :
    readPair x y (s+t) = readPair x y s + readPair x y t :=
  Prod.ext (hash_add s t x) (hash_add s t y)

private def liftRow {width : ℕ} (x y : Word width) (j : Fin width) (u v : Bit) : Row width :=
  let coeff := (v-u)/(y j-x j)
  (fun i => if i=j then coeff else 0, u-coeff*x j)

private theorem dot_supported {width : ℕ} (j : Fin width) (coeff : Bit) (z : Word width) :
    (∑ i : Fin width, (if i=j then coeff else 0)*z i) = coeff*z j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [h]
  · simp

private theorem liftRow_values {width : ℕ} (x y : Word width) (j : Fin width)
    (distinct : x j ≠ y j) (u v : Bit) :
    rowValue (liftRow x y j u v) x = u ∧ rowValue (liftRow x y j u v) y = v := by
  let coeff : Bit := (v-u)/(y j-x j)
  have nonzero : y j-x j ≠ 0 := sub_ne_zero.mpr distinct.symm
  have mulEq : coeff*(y j-x j) = v-u := div_mul_cancel₀ _ nonzero
  constructor
  · change (∑ i, (if i=j then coeff else 0)*x i) + (u-coeff*x j) = u
    rw [dot_supported]
    ring
  · change (∑ i, (if i=j then coeff else 0)*y i) + (u-coeff*x j) = v
    rw [dot_supported]
    calc
      _ = u + coeff*(y j-x j) := by ring
      _ = v := by rw [mulEq]; ring

/-- A separating input coordinate together with the offset solves any two bucket constraints. -/
theorem exists_pair_section {width buckets : ℕ} (x y : Word width) (distinct : x ≠ y) :
    ∃ lift : (Word buckets × Word buckets) → Seed width buckets,
      ∀ p, readPair x y (lift p) = p := by
  have separator : ∃ j, x j ≠ y j := by
    by_contra! all
    exact distinct (funext all)
  obtain ⟨j, different⟩ := separator
  refine ⟨fun p i => liftRow x y j (p.1 i) (p.2 i), ?_⟩
  intro p
  apply Prod.ext <;> funext i
  · exact (liftRow_values x y j different (p.1 i) (p.2 i)).1
  · exact (liftRow_values x y j different (p.1 i) (p.2 i)).2

private def fiberEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (read : A → B) (add : ∀ s t, read (s+t) = read s + read t)
    (lift : B → A) (hlift : ∀ p, read (lift p) = p) (target : B) :
    A ≃ {s : A // read s = target} × B := by
  have sub (s t : A) : read (s-t) = read s - read t := by
    apply eq_sub_iff_add_eq.mpr
    rw [← add, sub_add_cancel]
  have intoFiber (s : A) : read (s-lift (read s)+lift target) = target := by
    rw [add, sub, hlift, hlift, sub_self, zero_add]
  refine
    { toFun := fun s => (⟨s-lift (read s)+lift target, intoFiber s⟩,read s)
      invFun := fun p => p.1.val-lift target+lift p.2
      left_inv := ?_
      right_inv := ?_ }
  · intro s
    change s-lift (read s)+lift target-lift target+lift (read s) = s
    abel
  · rintro ⟨⟨s, h⟩,p⟩
    change read s = target at h
    have reads : read (s-lift target+lift p) = p := by
      rw [add, sub, hlift, hlift, h, sub_self, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change s-lift target+lift p-lift (read (s-lift target+lift p))+lift target = s
      rw [reads]
      abel
    · exact reads

/-- The seed space is equivalent to any prescribed pair's fibre times all output pairs. -/
noncomputable def pairFiberEquiv {width buckets : ℕ} (x y : Word width) (distinct : x ≠ y)
    (target : Word buckets × Word buckets) :
    Seed width buckets ≃ {s : Seed width buckets // readPair x y s = target} ×
      (Word buckets × Word buckets) :=
  let sectionExists := exists_pair_section (buckets := buckets) x y distinct
  fiberEquiv (readPair x y) (read_add x y) (Classical.choose sectionExists)
    (Classical.choose_spec sectionExists) target

theorem card_word (width : ℕ) : Fintype.card (Word width) = 2^width := by
  simp [Word, Bit, ZMod.card]

theorem card_seed (width buckets : ℕ) : Fintype.card (Seed width buckets) = 2^((width+1)*buckets) := by
  simp only [Seed, Row, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Bit, ZMod.card]
  rw [pow_mul, pow_succ]

/-- Every bucket has the same number of seeds at a fixed witness. -/
theorem uniform_single {width buckets : ℕ} (x : Word width) (u : Word buckets) :
    Fintype.card {s : Seed width buckets // hash s x = u} * 2^buckets =
      Fintype.card (Seed width buckets) := by
  classical
  let offset (v : Word buckets) : Seed width buckets := fun i => (0,v i)
  have reads (v : Word buckets) : hash (offset v) x = v := by
    funext i
    simp [hash, rowValue, offset]
  have counts := Fintype.card_congr
    (fiberEquiv (fun s => hash s x) (fun s t => hash_add s t x) offset reads u)
  simpa only [Fintype.card_prod, card_word] using counts.symm

/-- An exact finite counting statement of uniformity for two distinct witnesses. -/
theorem uniform_pair {width buckets : ℕ} (x y : Word width) (distinct : x ≠ y)
    (u v : Word buckets) :
    Fintype.card {s : Seed width buckets // hash s x = u ∧ hash s y = v} *
      (2^buckets * 2^buckets) = Fintype.card (Seed width buckets) := by
  classical
  have sizes := Fintype.card_congr (pairFiberEquiv x y distinct (u,v))
  have eq : {s : Seed width buckets // readPair x y s = (u,v)} ≃
      {s : Seed width buckets // hash s x = u ∧ hash s y = v} :=
    Equiv.subtypeEquivRight (by intro s; simp [readPair])
  have counted : Fintype.card (Seed width buckets) =
      Fintype.card {s : Seed width buckets // readPair x y s = (u,v)} *
        (2^buckets * 2^buckets) := by
    simpa only [Fintype.card_prod, card_word] using sizes
  rw [Fintype.card_congr eq] at counted
  exact counted.symm

end OMA.GapAffineHash

/- From GapHashOccupancy. -/

/- A second-moment bound on the seeds for which a hash bucket has a witness. -/

namespace OMA.GapHashOccupancy

open Finset
open scoped BigOperators

def hit {Seed : Type} (seeds : Finset Seed) (count : Seed → ℕ) : Finset Seed :=
  seeds.filter (fun j => 0 < count j)

private theorem sum_over_hit {Seed : Type} (seeds : Finset Seed) (count : Seed → ℕ) :
    ∑ j ∈ hit seeds count, (count j : ℚ) = ∑ j ∈ seeds, (count j : ℚ) := by
  rw [hit, sum_filter]
  apply sum_congr rfl
  intro j _
  split
  · rfl
  · rename_i h
    simp [show count j = 0 by omega]

theorem few_hits {Seed : Type} (seeds : Finset Seed) (count : Seed → ℕ)
    (small : ∑ j ∈ seeds, (count j : ℚ) ≤ (seeds.card : ℚ)/4) :
    4*((hit seeds count).card : ℚ) ≤ seeds.card := by
  have lower : ((hit seeds count).card : ℚ) ≤ ∑ j ∈ hit seeds count, (count j : ℚ) := by
    rw [← show (∑ j ∈ hit seeds count, (1 : ℚ)) = ((hit seeds count).card : ℚ) by simp]
    apply sum_le_sum
    intro j hj
    exact_mod_cast (mem_filter.mp hj).2
  rw [sum_over_hit] at lower
  linarith

theorem many_hits {Seed : Type} (seeds : Finset Seed) (count : Seed → ℕ)
    (μ : ℚ) (large : 2 ≤ μ) (nonempty : seeds.Nonempty)
    (first : ∑ j ∈ seeds, (count j : ℚ) = (seeds.card : ℚ)*μ)
    (second : ∑ j ∈ seeds, (count j : ℚ)^2 ≤ (seeds.card : ℚ)*(μ+μ^2)) :
    2*(seeds.card : ℚ) ≤ 3*((hit seeds count).card : ℚ) := by
  let E := (seeds.card : ℚ)
  let H := ((hit seeds count).card : ℚ)
  have hE : 0 < E := by
    change (0 : ℚ) < seeds.card
    exact_mod_cast nonempty.card_pos
  have hH : 0 ≤ H := by positivity
  have moment := sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun j => 0 < count j) seeds)
    (f := fun j => (count j : ℚ)^2) (by intros; positivity)
  have bound := sq_sum_le_card_mul_sum_sq (s := hit seeds count) (f := fun j => (count j : ℚ))
  rw [sum_over_hit, first] at bound
  have scale : (E*μ)^2 ≤ H*(E*(μ+μ^2)) :=
    bound.trans (mul_le_mul_of_nonneg_left (moment.trans second) hH)
  have reduced : E*μ^2 ≤ H*(μ+μ^2) := by
    apply le_of_mul_le_mul_left _ hE
    calc
      E*(E*μ^2) = (E*μ)^2 := by ring
      _ ≤ H*(E*(μ+μ^2)) := scale
      _ = E*(H*(μ+μ^2)) := by ring
  by_contra! low
  change 3*H < 2*E at low
  have hμ : 0 < μ+μ^2 := by nlinarith
  have lt := mul_lt_mul_of_pos_right low hμ
  have compare : 2*(μ+μ^2) ≤ 3*μ^2 := by
    nlinarith [mul_nonneg (show 0 ≤ μ by linarith) (show 0 ≤ μ-2 by linarith)]
  have le := mul_le_mul_of_nonneg_left compare hE.le
  linarith [show 3*(E*μ^2) ≤ 3*(H*(μ+μ^2)) by linarith,
    show 2*E*(μ+μ^2) ≤ 3*(E*μ^2) by linarith]

/-- The collision bound only needs one- and two-witness bucket marginals. -/
theorem bucket_moments {Seed Witness : Type} [DecidableEq Witness]
    (seeds : Finset Seed) (witnesses : Finset Witness) (bit : Seed → Witness → ℚ)
    (p : ℚ) (idempotent : ∀ j w, bit j w * bit j w = bit j w)
    (single : ∀ w ∈ witnesses, ∑ j ∈ seeds, bit j w = (seeds.card : ℚ)*p)
    (pair : ∀ v ∈ witnesses, ∀ w ∈ witnesses, v ≠ w →
      ∑ j ∈ seeds, bit j v * bit j w ≤ (seeds.card : ℚ)*p^2) :
    let μ := (witnesses.card : ℚ)*p
    (∑ j ∈ seeds, ∑ w ∈ witnesses, bit j w) = (seeds.card : ℚ)*μ ∧
    (∑ j ∈ seeds, (∑ w ∈ witnesses, bit j w)^2) ≤ (seeds.card : ℚ)*(μ+μ^2) := by
  classical
  dsimp only
  set E := (seeds.card : ℚ)
  set r := (witnesses.card : ℚ)
  constructor
  · rw [sum_comm]
    calc
      _ = ∑ w ∈ witnesses, E*p := sum_congr rfl single
      _ = E*(r*p) := by simp [sum_const, nsmul_eq_mul, r]; ring
  · have expand :
        (∑ j ∈ seeds, (∑ w ∈ witnesses, bit j w)^2) =
          ∑ v ∈ witnesses, ∑ w ∈ witnesses, ∑ j ∈ seeds, bit j v * bit j w := by
      simp_rw [pow_two, sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
    rw [expand]
    calc
      _ ≤ ∑ v ∈ witnesses, ∑ w ∈ witnesses,
          ((if w = v then E*p else 0) + E*p^2) := by
        apply sum_le_sum
        intro v hv
        apply sum_le_sum
        intro w hw
        by_cases h : w = v
        · subst w
          simp only [if_true, idempotent, single v hv]
          exact le_add_of_nonneg_right (by positivity)
        · simpa [h] using pair v hv w hw (Ne.symm h)
      _ = E*(r*p+(r*p)^2) := by
        simp only [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul]
        simp only [Finset.sum_congr rfl (fun v hv => if_pos hv), sum_const, nsmul_eq_mul]
        dsimp [r]
        ring

end OMA.GapHashOccupancy

/- From GapHashThreshold. -/

/- A hash-bucket hit test separates two ranges of witness counts. -/

namespace OMA.GapHashThreshold

open Finset
open scoped BigOperators

def bucketCount {Seed Witness : Type} (witnesses : Finset Witness)
    (lands : Seed → Witness → Bool) (j : Seed) : ℕ :=
  (witnesses.filter (fun w => lands j w)).card

theorem count_eq_sum {Seed Witness : Type} (witnesses : Finset Witness)
    (lands : Seed → Witness → Bool) (j : Seed) :
    (bucketCount witnesses lands j : ℚ) =
      ∑ w ∈ witnesses, (if lands j w then (1 : ℚ) else 0) := by
  rw [bucketCount, Finset.card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro w _
  cases lands j w <;> simp

theorem test_bounds {Seed Witness : Type} [DecidableEq Witness]
    (seeds : Finset Seed) (witnesses : Finset Witness) (lands : Seed → Witness → Bool)
    (width : ℕ) (nonempty : seeds.Nonempty)
    (single : ∀ w ∈ witnesses,
      ∑ j ∈ seeds, (if lands j w then (1 : ℚ) else 0) =
        (seeds.card : ℚ)/2^width)
    (pair : ∀ v ∈ witnesses, ∀ w ∈ witnesses, v ≠ w →
      ∑ j ∈ seeds, (if lands j v && lands j w then (1 : ℚ) else 0) ≤
        (seeds.card : ℚ)/(2^width)^2) :
    let hits := GapHashOccupancy.hit seeds (bucketCount witnesses lands)
    (4*witnesses.card ≤ 2^width → 4*(hits.card : ℚ) ≤ seeds.card) ∧
    (2*2^width ≤ witnesses.card → 2*(seeds.card : ℚ) ≤ 3*(hits.card : ℚ)) := by
  let p : ℚ := 1/2^width
  let μ : ℚ := (witnesses.card : ℚ)*p
  let b : Seed → Witness → ℚ := fun j w => if lands j w then 1 else 0
  have idempotent : ∀ j w, b j w * b j w = b j w := by
    intro j w
    cases e : lands j w <;> simp [b,e]
  have single' : ∀ w ∈ witnesses, ∑ j ∈ seeds, b j w = (seeds.card : ℚ)*p := by
    intro w hw
    simpa [b,p,div_eq_mul_inv] using single w hw
  have pair' : ∀ v ∈ witnesses, ∀ w ∈ witnesses, v ≠ w →
      ∑ j ∈ seeds, b j v * b j w ≤ (seeds.card : ℚ)*p^2 := by
    intro v hv w hw distinct
    have mulBits (j : Seed) : b j v * b j w =
        if lands j v && lands j w then 1 else 0 := by
      cases a : lands j v <;> cases c : lands j w <;> simp [b,a,c]
    simp_rw [mulBits]
    simpa [p, div_pow, div_eq_mul_inv] using pair v hv w hw distinct
  obtain ⟨first, second⟩ :=
    GapHashOccupancy.bucket_moments seeds witnesses b p idempotent single' pair'
  have eq : ∀ j, (bucketCount witnesses lands j : ℚ) = ∑ w ∈ witnesses, b j w :=
    count_eq_sum witnesses lands
  simp_rw [← eq] at first second
  have first' : ∑ j ∈ seeds, (bucketCount witnesses lands j : ℚ) = (seeds.card : ℚ)*μ := first
  have sw : (0 : ℚ) < 2^width := by positivity
  have ratio : μ = (witnesses.card : ℚ)/2^width := by simp [μ,p,div_eq_mul_inv]
  constructor
  · intro low
    have lc : (4 : ℚ)*(witnesses.card : ℚ) ≤ 2^width := by exact_mod_cast low
    have lm : μ ≤ 1/4 := by
      rw [ratio, div_le_iff₀ sw]
      linarith
    apply GapHashOccupancy.few_hits
    rw [first']
    calc
      _ ≤ (seeds.card : ℚ)*(1/4) := mul_le_mul_of_nonneg_left lm (by positivity)
      _ = _ := by ring
  · intro high
    have hc : (2 : ℚ)*2^width ≤ (witnesses.card : ℚ) := by exact_mod_cast high
    have hm : 2 ≤ μ := by rwa [ratio, le_div_iff₀ sw]
    exact GapHashOccupancy.many_hits seeds _ μ hm nonempty first' second

end OMA.GapHashThreshold

/- From GapAffineThreshold. -/

/- Exact occupancy thresholds for the affine-hash family. -/

namespace OMA.GapAffineThreshold

open Finset GapAffineHash

def lands {width buckets : ℕ} (seed : Seed width buckets) (w : Word width) : Bool :=
  decide (hash seed w = 0)

private theorem sum_indicator {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ j : α, (if p j then (1 : ℚ) else 0)) = (Fintype.card {j // p j} : ℚ) := by
  rw [Fintype.card_of_subtype (univ.filter p) (by simp)]
  rw [Finset.card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : p j <;> simp [h]

theorem thresholds {width buckets : ℕ} (witnesses : Finset (Word width)) :
    let seeds : Finset (Seed width buckets) := univ
    let hits := GapHashOccupancy.hit seeds (GapHashThreshold.bucketCount witnesses lands)
    (4*witnesses.card ≤ 2^buckets → 4*(hits.card : ℚ) ≤ seeds.card) ∧
    (2*2^buckets ≤ witnesses.card → 2*(seeds.card : ℚ) ≤ 3*(hits.card : ℚ)) := by
  classical
  apply GapHashThreshold.test_bounds _ witnesses lands buckets (by simp)
  · intro w _
    simp only [lands, decide_eq_true_eq]
    rw [sum_indicator, card_univ]
    apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast uniform_single w (0 : Word buckets)
  · intro v _ w _ distinct
    simp only [lands, Bool.and_eq_true, decide_eq_true_eq]
    rw [sum_indicator, card_univ]
    apply le_of_eq
    apply (eq_div_iff (by positivity)).mpr
    rw [pow_two]
    exact_mod_cast uniform_pair v w distinct (0 : Word buckets) 0

end OMA.GapAffineThreshold

/- From GapThresholdSamples. -/

/- A single nonuniform repetition sample amplifies all promised hash tests. -/

namespace OMA.GapThresholdSamples
open Finset OMA.GapAffineHash OMA.GapAffineThreshold

def hits {width buckets : ℕ} (F : Finset (Word width)) : Finset (Seed width buckets) :=
  OMA.GapHashOccupancy.hit univ (OMA.GapHashThreshold.bucketCount F lands)

theorem samples {I : Type} [Fintype I] (width buckets R : ℕ) (hR : 0 < R)
    (F : I → Finset (Word width))
    (budget : (Fintype.card I : ℝ)*Real.exp (-(R : ℝ)/18) < 1) :
    ∃ sample : Fin R → Seed width buckets, ∀ i,
      (4*(F i).card ≤ 2^buckets →
        2*((univ : Finset (Fin R)).filter (fun j => sample j ∈ hits (buckets := buckets) (F i))).card < R) ∧
      (2*2^buckets ≤ (F i).card →
        R < 2*((univ : Finset (Fin R)).filter (fun j => sample j ∈ hits (buckets := buckets) (F i))).card) := by
  classical
  letI : MeasurableSpace (Seed width buckets) := ⊤
  letI : DiscreteMeasurableSpace (Seed width buckets) := ⟨fun _ => trivial⟩
  let bad (i : I) : Finset (Seed width buckets) :=
    if 4*(F i).card ≤ 2^buckets then hits (buckets := buckets) (F i)
    else if 2*2^buckets ≤ (F i).card then (hits (buckets := buckets) (F i))ᶜ else ∅
  have rare (i : I) : 3*(bad i).card ≤ Fintype.card (Seed width buckets) := by
    have h := thresholds (buckets := buckets) (F i)
    by_cases low : 4*(F i).card ≤ 2^buckets
    · have hr : 4*((hits (buckets := buckets) (F i)).card : ℚ) ≤ Fintype.card (Seed width buckets) := by
        simpa [hits] using h.1 low
      have hn : 4*(hits (buckets := buckets) (F i)).card ≤ Fintype.card (Seed width buckets) := by exact_mod_cast hr
      simp only [bad, low, ↓reduceIte]
      omega
    · by_cases high : 2*2^buckets ≤ (F i).card
      · have hr : 2*(Fintype.card (Seed width buckets) : ℚ) ≤ 3*((hits (buckets := buckets) (F i)).card : ℚ) := by
          simpa [hits] using h.2 high
        have hn : 2*Fintype.card (Seed width buckets) ≤ 3*(hits (buckets := buckets) (F i)).card := by exact_mod_cast hr
        simp only [bad, low, high, ↓reduceIte, Finset.card_compl]
        have le := Finset.card_le_univ (hits (buckets := buckets) (F i))
        omega
      · simp [bad, low, high]
  obtain ⟨sample,good⟩ := GapHashAmplification.uniform_simultaneous R hR bad rare budget
  refine ⟨sample,fun i => ⟨?_,?_⟩⟩
  · intro low
    simpa [bad, low] using good i
  · intro high
    have lowFalse : ¬ 4*(F i).card ≤ 2^buckets := by
      have pos : 0 < 2^buckets := by positivity
      omega
    have h := good i
    simp only [bad, lowFalse, high, ↓reduceIte, Finset.mem_compl] at h
    have counts := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin R))) (fun j => sample j ∈ hits (buckets := buckets) (F i))
    simp only [Finset.card_univ, Fintype.card_fin] at counts
    omega

end OMA.GapThresholdSamples

/- From GapWitnessEncoding. -/

/- Exact unary encoding of arbitrary backward-wire binary Boolean circuits. -/

namespace GapWitnessEncoding

abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
abbrev Circuit := List Gate × ℕ

def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

def readUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (readUnary rest).map (fun p => (p.1+1,p.2))

theorem readUnary_unary (n : ℕ) (rest : List Bool) :
    readUnary (unary n ++ rest) = some (n,rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [unary, readUnary, List.replicate_succ, List.cons_append] using ih

def table (f : Bool → Bool → Bool) : List Bool :=
  [f false false, f false true, f true false, f true true]

def fromTable (a b c d : Bool) : Bool → Bool → Bool :=
  fun x y => if x then (if y then d else c) else (if y then b else a)

theorem fromTable_table (f : Bool → Bool → Bool) :
    fromTable (f false false) (f false true) (f true false) (f true true) = f := by
  funext x y
  cases x <;> cases y <;> rfl

def encodeGate (g : Gate) : List Bool := table g.1 ++ unary g.2.1 ++ unary g.2.2

def readGate : List Bool → Option (Gate × List Bool)
  | a :: b :: c :: d :: rest => do
      let (i, rest) ← readUnary rest
      let (j, rest) ← readUnary rest
      some ((fromTable a b c d, i, j), rest)
  | _ => none

theorem readGate_encodeGate (g : Gate) (rest : List Bool) :
    readGate (encodeGate g ++ rest) = some (g,rest) := by
  rcases g with ⟨f,i,j⟩
  simp [encodeGate, table, List.append_assoc, readGate, readUnary_unary, fromTable_table]

def encodeGates (gates : List Gate) : List Bool := gates.flatMap encodeGate

def readGates : ℕ → List Bool → Option (List Gate × List Bool)
  | 0, rest => some ([],rest)
  | n+1, input => do
      let (g,rest) ← readGate input
      let (gs,rest) ← readGates n rest
      some (g::gs,rest)

theorem readGates_encodeGates (gs : List Gate) (rest : List Bool) :
    readGates gs.length (encodeGates gs ++ rest) = some (gs,rest) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change readGates gs.length (gs.flatMap encodeGate ++ rest) = _ at ih
    simp [encodeGates, readGates, List.append_assoc, readGate_encodeGate, ih]

def encode (c : Circuit) : List Bool :=
  unary c.1.length ++ encodeGates c.1 ++ unary c.2

def decode (input : List Bool) : Option Circuit := do
  let (count, rest) ← readUnary input
  let (gs, rest) ← readGates count rest
  let (out, rest) ← readUnary rest
  if rest = [] then some (gs,out) else none

theorem decode_encode (c : Circuit) : decode (encode c) = some c := by
  rcases c with ⟨gs,out⟩
  have hu : readUnary (unary out) = some (out,[]) := by
    simpa using readUnary_unary out []
  simp [encode, decode, List.append_assoc, readUnary_unary, readGates_encodeGates, hu]

theorem unary_length (n : ℕ) : (unary n).length = n+1 := by simp [unary]

theorem encodeGate_length (g : Gate) :
    (encodeGate g).length = 6+g.2.1+g.2.2 := by
  simp [encodeGate, table, unary_length]; omega

theorem encodeGates_length_bound (gs : List Gate) (B : ℕ)
    (h : ∀ g ∈ gs, g.2.1 < B ∧ g.2.2 < B) :
    (encodeGates gs).length ≤ gs.length*(6+2*B) := by
  induction gs with
  | nil => simp [encodeGates]
  | cons g gs ih =>
    have hg := h g (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    simp only [encodeGates, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.succ_mul, encodeGate_length] at *
    omega

/-- The exact target circuit validity predicate. -/
def valid (n : ℕ) (c : Circuit) : Prop :=
  c.2 < n+c.1.length ∧ ∀ i (hi : i < c.1.length),
    let g := c.1[i]
    g.2.1 < n+i ∧ g.2.2 < n+i

theorem encode_size (n s : ℕ) (c : Circuit) (hv : valid n c) (hs : c.1.length ≤ s) :
    (encode c).length ≤ (n+s+3)^3 := by
  have all : ∀ g ∈ c.1, g.2.1 < n+s ∧ g.2.2 < n+s := by
    intro g hg
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hg
    have h := hv.2 i hi
    rw [he] at h
    constructor <;> omega
  have hg := encodeGates_length_bound c.1 (n+s) all
  have ho := hv.1
  simp only [encode, List.length_append, unary_length]
  have hmul : c.1.length*(6+2*(n+s)) ≤ s*(6+2*(n+s)) :=
    Nat.mul_le_mul_right _ hs
  have hsq : (n+s+3)^2 ≥ n+s+3 := by nlinarith
  nlinarith

/-- The input frame carries the three parameters in unary before sample data. -/
def frame (n s t : ℕ) (samples : List Bool) : List Bool :=
  unary n ++ unary s ++ unary t ++ samples

theorem frame_length (n s t : ℕ) (samples : List Bool) :
    (frame n s t samples).length = n+s+t+3+samples.length := by
  simp only [frame, List.length_append, unary_length]
  omega

/-- Syntactic decoding and topological validity are both explicit: malformed,
ill-wired, or oversized witnesses do not satisfy this contract. -/
def isWitness (n s : ℕ) (w : List Bool) : Prop :=
  ∃ c : Circuit, decode w = some c ∧ valid n c ∧ c.1.length ≤ s

theorem witness_exact (n s t : ℕ) (samples : List Bool) :
    (∃ c : Circuit, valid n c ∧ c.1.length ≤ s) ↔
      ∃ w : List Bool, w.length ≤ (frame n s t samples).length^3 ∧ isWitness n s w := by
  constructor
  · rintro ⟨c,hv,hs⟩
    refine ⟨encode c, ?_, c, decode_encode c, hv, hs⟩
    apply (encode_size n s c hv hs).trans
    apply Nat.pow_le_pow_left
    rw [frame_length]
    omega
  · rintro ⟨w,_,c,_,hv,hs⟩
    exact ⟨c,hv,hs⟩

/-- The same witness encoding preserves any semantic requirement on the
decoded circuit, including matching each labeled sample. -/
theorem witness_exact_for (n s t : ℕ) (samples : List Bool) (P : Circuit → Prop) :
    (∃ c : Circuit, valid n c ∧ c.1.length ≤ s ∧ P c) ↔
      ∃ w : List Bool, w.length ≤ (frame n s t samples).length^3 ∧
        ∃ c : Circuit, decode w = some c ∧ valid n c ∧ c.1.length ≤ s ∧ P c := by
  constructor
  · rintro ⟨c,hv,hs,hP⟩
    refine ⟨encode c, ?_, c, decode_encode c, hv, hs, hP⟩
    apply (encode_size n s c hv hs).trans
    apply Nat.pow_le_pow_left
    rw [frame_length]
    omega
  · rintro ⟨_,_,c,_,hv,hs,hP⟩
    exact ⟨c,hv,hs,hP⟩


end GapWitnessEncoding

/- From R1RawEncodingMachine. -/

/- Linear-time bridges between canonical typed inputs and raw Boolean frames. -/

namespace OMA.R1RawEncodingMachine

open Turing BitstringEncoding ComplexityTheory Function
open OMA.PolyTimeLib

private abbrev Stack := Fin 3
private abbrev Label := Bool
private abbrev Register := Option Bool
private abbrev Command := TM2.Stmt (fun _ : Stack => Bool) Label Register

def repr (framed : Bool) (bits : List Bool) : List Bool := if framed then bitEncode bits else bits

private def collect : Command :=
  .push 1 (·.getD false) (.load (fun _ => none) (.goto (fun _ => false)))

private def emit (framed : Bool) : Command :=
  let jump : Command := .load (fun _ => none) (.goto (fun _ => true))
  if framed then
    .push 2 (fun _ => false) (.push 2 (·.getD false) (.push 2 (fun _ => true) jump))
  else .push 2 (·.getD false) jump

private def program (framedInput phase : Bool) : Command :=
  if phase then
    .pop 1 (fun _ b => b) (.branch Option.isSome (emit (!framedInput)) (.load (fun _ => none) .halt))
  else
    .pop 0 (fun _ b => b) (.branch Option.isSome
      (if framedInput then .pop 0 (fun _ b => b) (.pop 0 (fun v _ => v) collect) else collect)
      (.load (fun _ => none) (.goto (fun _ => true))))

private abbrev machine (framed : Bool) : FinTM2 where
  K := Stack
  k₀ := 0
  k₁ := 2
  Γ := fun _ => Bool
  Λ := Label
  main := false
  σ := Register
  initialState := none
  m := program framed

private def stackData (input scratch output : List Bool) : Stack → List Bool :=
  fun k => if k = 0 then input else if k = 1 then scratch else output

private theorem upd0 (a b c x : List Bool) :
    Function.update (stackData a b c) 0 x = stackData x b c := by
  funext k
  fin_cases k <;> rfl

private theorem upd1 (a b c x : List Bool) :
    Function.update (stackData a b c) 1 x = stackData a x c := by
  funext k
  fin_cases k <;> rfl

private theorem upd2 (a b c x : List Bool) :
    Function.update (stackData a b c) 2 x = stackData a b x := by
  funext k
  fin_cases k <;> rfl

private def cfg (framed : Bool) (phase : Option Label) (input scratch output : List Bool) :
    (machine framed).Cfg := ⟨phase, none, stackData input scratch output⟩

private theorem step_read (framed b : Bool) (xs scratch output : List Bool) :
    (machine framed).step (cfg framed (some false) (repr framed (b::xs)) scratch output) =
      some (cfg framed (some false) (repr framed xs) (b::scratch) output) := by
  change some (TM2.stepAux (program framed false) none (stackData _ _ _)) = _
  cases framed <;> cases b <;>
    simp [program, cfg, repr, collect, stackData, upd0, upd1] <;> rfl

private theorem step_read_end (framed : Bool) (scratch output : List Bool) :
    (machine framed).step (cfg framed (some false) [] scratch output) =
      some (cfg framed (some true) [] scratch output) := by
  change some (TM2.stepAux (program framed false) none (stackData _ _ _)) = _
  cases framed <;> simp [program, cfg, stackData, upd0] <;> rfl

private theorem step_write (framed b : Bool) (xs output : List Bool) :
    (machine framed).step (cfg framed (some true) [] (b::xs) output) =
      some (cfg framed (some true) [] xs (repr (!framed) [b] ++ output)) := by
  change some (TM2.stepAux (program framed true) none (stackData _ _ _)) = _
  cases framed <;> cases b <;>
    simp [program, cfg, repr, emit, stackData, upd1, upd2] <;> rfl

private theorem step_write_end (framed : Bool) (output : List Bool) :
    (machine framed).step (cfg framed (some true) [] [] output) =
      some (cfg framed none [] [] output) := by
  change some (TM2.stepAux (program framed true) none (stackData _ _ _)) = _
  cases framed <;> simp [program, cfg, stackData, upd1] <;> rfl

private theorem repr_nil (framed : Bool) : repr framed [] = [] := by cases framed <;> rfl

private theorem repr_append (b : Bool) (xs ys : List Bool) :
    repr b (xs++ys) = repr b xs ++ repr b ys := by
  cases b
  · rfl
  · induction xs with
    | nil => rfl
    | cons x xs ih =>
      change true :: x :: false :: bitEncode (xs++ys) =
        (true :: x :: false :: bitEncode xs) ++ bitEncode ys
      exact congrArg (fun bits => true :: x :: false :: bits) ih

private theorem read_run (framed : Bool) (xs scratch output : List Bool) :
    (flip bind (machine framed).step)^[xs.length+1]
       (some (cfg framed (some false) (repr framed xs) scratch output)) =
      some (cfg framed (some true) [] (xs.reverse++scratch) output) := by
  induction xs generalizing scratch with
  | nil =>
    simp only [repr_nil, List.length_nil, Nat.zero_add, Function.iterate_one, List.reverse_nil,
      List.nil_append]
    exact step_read_end framed scratch output
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind (machine framed).step)^[xs.length+1]
      ((machine framed).step (cfg framed (some false) (repr framed (b::xs)) scratch output)) = _
    rw [step_read, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem write_run (framed : Bool) (xs output : List Bool) :
    (flip bind (machine framed).step)^[xs.length+1]
       (some (cfg framed (some true) [] xs output)) =
      some (cfg framed none [] [] (repr (!framed) xs.reverse ++ output)) := by
  induction xs generalizing output with
  | nil =>
    simp only [repr_nil, List.length_nil, Nat.zero_add, Function.iterate_one, List.reverse_nil,
      List.nil_append]
    exact step_write_end framed output
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind (machine framed).step)^[xs.length+1]
      ((machine framed).step (cfg framed (some true) [] (b::xs) output)) = _
    rw [step_write, ih, List.reverse_cons, repr_append, List.append_assoc]

private theorem repr_length (framed : Bool) (xs : List Bool) : xs.length ≤ (repr framed xs).length := by
  cases framed
  · rfl
  · induction xs with
    | nil => decide
    | cons b xs ih =>
      change (b::xs).length ≤ (true::b::false::bitEncode xs).length
      change xs.length ≤ (bitEncode xs).length at ih
      simp only [List.length_cons] at *
      omega

noncomputable def reframe (framed : Bool) : TM2ComputableInPolyTime (repr framed) (repr (!framed)) (id : List Bool → List Bool) where
  tm := machine framed
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2*Polynomial.X+2
  outputsFun := fun xs => by
    have hi : initList (machine framed) (repr framed xs) = cfg framed (some false) (repr framed xs) [] [] := by
      simp only [initList, cfg, machine]
      congr 1
      funext k
      fin_cases k <;> rfl
    have ho : haltList (machine framed) (repr (!framed) xs) = cfg framed none [] [] (repr (!framed) xs) := by
      simp only [haltList, cfg, machine]
      congr 1
      funext k
      fin_cases k <;> rfl
    change TM2OutputsInTime (machine framed) (List.map id (repr framed xs))
      (some (List.map id (repr (!framed) xs))) _
    simp only [List.map_id]
    refine ⟨⟨(xs.length+1)+(xs.length+1), ?_⟩, ?_⟩
    · change (flip bind (machine framed).step)^[(xs.length+1)+(xs.length+1)]
        (some (initList (machine framed) (repr framed xs))) =
        some (haltList (machine framed) (repr (!framed) xs))
      rw [hi, ho, Function.iterate_add_apply, read_run, List.append_nil]
      simpa only [List.length_reverse, List.reverse_reverse, List.append_nil] using
        write_run framed xs.reverse []
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      have length := repr_length framed xs
      omega

theorem isPolyTime_encode (α : Type) [BitstringEncoding α] :
    IsPolyTime (bitEncode : α → List Bool) := by
  let wrap := reframe false
  refine ⟨{
    tm := wrap.tm
    inputAlphabet := wrap.inputAlphabet
    outputAlphabet := wrap.outputAlphabet
    time := wrap.time
    outputsFun := ?_ }⟩
  intro a
  exact wrap.outputsFun (bitEncode a)

/-- A transform on canonical bytes can be lifted to the corresponding typed function. -/
theorem typed_of_raw {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) (transform : List Bool → List Bool) (timed : IsPolyTime transform)
    (correct : ∀ a, transform (bitEncode a) = bitEncode (f a)) : IsPolyTime f := by
  obtain ⟨wrap⟩ := isPolyTime_encode α
  obtain ⟨compute⟩ := timed
  obtain ⟨comp⟩ := tm2_comp wrap compute
  obtain ⟨raw⟩ := tm2_comp comp (reframe true)
  refine ⟨{
    tm := raw.tm
    inputAlphabet := raw.inputAlphabet
    outputAlphabet := raw.outputAlphabet
    time := raw.time
    outputsFun := ?_ }⟩
  intro a
  change TM2OutputsInTime raw.tm (List.map raw.inputAlphabet.invFun (bitEncode a))
    (some (List.map raw.outputAlphabet.invFun (bitEncode (f a))))
    (raw.time.eval (bitEncode a).length)
  have h := raw.outputsFun a
  change TM2OutputsInTime raw.tm (List.map raw.inputAlphabet.invFun (bitEncode a))
    (some (List.map raw.outputAlphabet.invFun (transform (bitEncode a))))
    (raw.time.eval (bitEncode a).length) at h
  rwa [correct a] at h

private structure Raw where
  bits : List Bool

private instance : BitstringEncoding Raw where
  encode := Raw.bits
  decode := fun bits => some ⟨bits⟩
  decode_encode x := by cases x; rfl

private theorem pack_raw : IsPolyTime (Raw.mk : List Bool → Raw) := by
  let machine := reframe true
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := fun bits => ?_ }⟩
  exact machine.outputsFun bits

theorem isPolyTime_delimit : IsPolyTime delimit := by
  have pair : IsPolyTime (fun payload : Raw => (payload, ([] : List Bool))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const [])
  have h := isPolyTime_comp' (isPolyTime_encode (Raw × List Bool))
    (isPolyTime_comp' pair pack_raw)
  convert h using 1
  funext bits
  change delimit bits = delimit bits ++ []
  exact (List.append_nil _).symm

end OMA.R1RawEncodingMachine

/- From R1CanonicalSplitMachine. -/

/- Strict parsing of a `BitstringEncoding.delimit` field. -/

namespace R1CanonicalSplitMachine
open ComplexityTheory BitstringEncoding Turing StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono)

/-- An empty first output means failure; true followed by a payload means success. -/
def split (raw : List Bool) : List Bool × List Bool :=
  match undelimit raw with
  | none => ([],[])
  | some (payload,rest) => (true :: payload,rest)

theorem split_delimit (payload rest : List Bool) :
    split (delimit payload ++ rest) = (true :: payload,rest) := by
  simp [split]

theorem split_success (raw payload rest : List Bool) :
    split raw = (true :: payload,rest) ↔ undelimit raw = some (payload,rest) := by
  cases h : undelimit raw with
  | none => simp [split,h]
  | some p => rcases p with ⟨a,b⟩; simp [split,h]

theorem split_failure (raw : List Bool) : split raw = ([],[]) ↔ undelimit raw = none := by
  cases h : undelimit raw with
  | none => simp [split,h]
  | some p => rcases p with ⟨a,b⟩; simp [split,h]

private abbrev State := Option Bool
private abbrev Mark := Fin 3
private abbrev Tape := Fin 2
private abbrev Cmd := TM2.Stmt (fun _ : Tape => Bool) Mark State
private def error : Cmd := .load (fun _ => none) <| .goto (fun _ => 2)
private def separator : Cmd :=
  .push 0 (fun _ => false) <| .load (fun _ => none) <| .goto (fun _ => 1)
private def program (label : Mark) : Cmd :=
  if label = 0 then
    .pop 0 (fun _ v => v) <| .branch Option.isSome
      (.pop 0 (fun _ v => v) <| .pop 0 (fun old _ => old) <|
       .branch (· == some true)
         (.pop 0 (fun _ v => v) <| .branch Option.isSome
           (.pop 0 (fun _ v => v) <| .pop 0 (fun old _ => old) <|
            .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 0))
           error)
         separator)
      error
  else if label = 1 then
    .pop 1 (fun _ v => v) <| .branch Option.isSome
      (.push 0 (fun _ => false) <| .push 0 (fun _ => true) <|
       .push 0 (·.getD false) <| .push 0 (fun _ => true) <|
       .push 0 (fun _ => true) <| .push 0 (fun _ => true) <|
       .load (fun _ => none) <| .goto (fun _ => 1))
      (.push 0 (fun _ => false) <| .push 0 (fun _ => true) <|
       .push 0 (fun _ => true) <| .push 0 (fun _ => true) <|
       .push 0 (fun _ => true) <| .push 0 (fun _ => true) <|
       .load (fun _ => none) .halt)
  else
    .pop 1 (fun _ v => v) <| .branch Option.isSome
      (.load (fun _ => none) <| .goto (fun _ => 2))
      (.push 0 (fun _ => false) <| .load (fun _ => none) .halt)

private abbrev machine : FinTM2 where
  K := Tape
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Bool
  Λ := Mark
  main := 0
  σ := State
  initialState := none
  m := program

private def stackLists (input buffer : List Bool) : Tape → List Bool :=
  fun k => if k = 0 then input else buffer
private theorem update_zero (input buffer next : List Bool) :
    Function.update (stackLists input buffer) 0 next = stackLists next buffer := by
  funext k; fin_cases k <;> rfl
private theorem update_one (input buffer next : List Bool) :
    Function.update (stackLists input buffer) 1 next = stackLists input next := by
  funext k; fin_cases k <;> rfl
private def cfg (label : Option Mark) (input buffer : List Bool) : machine.Cfg :=
  ⟨label, none, stackLists input buffer⟩
private theorem encode_cons (b : Bool) (xs : List Bool) :
    bitEncode (b::xs) = true :: b :: false :: bitEncode xs := rfl

private theorem step_next (b : Bool) (rest buffer : List Bool) :
    machine.step (cfg (some 0) (bitEncode (true :: b :: rest)) buffer) =
      some (cfg (some 0) (bitEncode rest) (b :: buffer)) := by
  change some (TM2.stepAux (program 0) none (stackLists _ _)) = _
  cases b <;> simp [encode_cons, program, error, separator, TM2.stepAux,
    stackLists, update_zero, update_one, cfg]
  all_goals rfl
private theorem step_empty (buffer : List Bool) :
    machine.step (cfg (some 0) [] buffer) = some (cfg (some 2) [] buffer) := by
  change some (TM2.stepAux (program 0) none (stackLists [] buffer)) = _
  simp [program, error, TM2.stepAux, stackLists, update_zero, cfg]; rfl
private theorem step_short (buffer : List Bool) :
    machine.step (cfg (some 0) (bitEncode [true]) buffer) = some (cfg (some 2) [] buffer) := by
  change some (TM2.stepAux (program 0) none (stackLists (bitEncode [true]) buffer)) = _
  simp [encode_cons, program, error, TM2.stepAux, stackLists, update_zero, cfg]; rfl
private theorem step_separator (rest buffer : List Bool) :
    machine.step (cfg (some 0) (bitEncode (false::rest)) buffer) =
      some (cfg (some 1) (false :: bitEncode rest) buffer) := by
  change some (TM2.stepAux (program 0) none (stackLists _ _)) = _
  simp [encode_cons, program, separator, TM2.stepAux, stackLists, update_zero, cfg]; rfl

private theorem step_emit (b : Bool) (output buffer : List Bool) :
    machine.step (cfg (some 1) output (b::buffer)) =
      some (cfg (some 1) (true::true::true::b::true::false::output) buffer) := by
  change some (TM2.stepAux (program 1) none (stackLists _ _)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_zero, update_one, cfg]
  all_goals rfl
private theorem step_success (output : List Bool) :
    machine.step (cfg (some 1) output []) =
      some (cfg none (true::true::true::true::true::false::output) []) := by
  change some (TM2.stepAux (program 1) none (stackLists _ _)) = _
  simp [program, TM2.stepAux, stackLists, update_zero, update_one, cfg]; rfl
private theorem step_discard (b : Bool) (buffer : List Bool) :
    machine.step (cfg (some 2) [] (b::buffer)) = some (cfg (some 2) [] buffer) := by
  change some (TM2.stepAux (program 2) none (stackLists _ _)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_one, cfg]
  all_goals rfl
private theorem step_failure : machine.step (cfg (some 2) [] []) = some (cfg none [false] []) := by
  change some (TM2.stepAux (program 2) none (stackLists _ _)) = _
  simp [program, TM2.stepAux, stackLists, update_zero, update_one, cfg]; rfl

private theorem run_discard (buffer : List Bool) :
    ∃ t ≤ buffer.length+1, (flip bind machine.step)^[t]
      (some (cfg (some 2) [] buffer)) = some (cfg none [false] []) := by
  induction buffer with
  | nil => exact rIn_single step_failure
  | cons b buffer ih =>
    exact rIn_mono (rIn_trans (rIn_single (step_discard b buffer)) ih) (by simp; omega)

private theorem run_emit (buffer suffix out : List Bool) :
    ∃ t ≤ buffer.length+1, (flip bind machine.step)^[t]
      (some (cfg (some 1) (delimit (bitEncode out) ++ suffix) buffer)) =
      some (cfg none (delimit (bitEncode (true :: (buffer.reverse ++ out))) ++ suffix) []) := by
  induction buffer generalizing out with
  | nil =>
    have h := step_success (delimit (bitEncode out) ++ suffix)
    change machine.step (cfg (some 1) (delimit (bitEncode out) ++ suffix) []) =
      some (cfg none (delimit (bitEncode (true::out)) ++ suffix) []) at h
    simpa using rIn_single h
  | cons b buffer ih =>
    have h := step_emit b (delimit (bitEncode out) ++ suffix) buffer
    change machine.step (cfg (some 1) (delimit (bitEncode out) ++ suffix) (b::buffer)) =
      some (cfg (some 1) (delimit (bitEncode (b::out)) ++ suffix) buffer) at h
    have run := rIn_trans (rIn_single h) (ih (b::out))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)

private theorem run_from (raw buffer : List Bool) :
    ∃ t ≤ raw.length+buffer.length+3, (flip bind machine.step)^[t]
      (some (cfg (some 0) (bitEncode raw) buffer)) =
      some (cfg none (match undelimit raw with
        | none => [false]
        | some (payload,rest) => delimit (bitEncode (true::(buffer.reverse ++ payload))) ++ bitEncode rest) []) := by
  match raw with
  | [] =>
    have run := rIn_trans (rIn_single (step_empty buffer)) (run_discard buffer)
    have h := rIn_mono run (show 1+(buffer.length+1) ≤ buffer.length+3 by omega)
    simpa [undelimit, bitEncode, BitstringEncoding.toEncoding] using h
  | false :: rest =>
    have run := rIn_trans (rIn_single (step_separator rest buffer))
      (run_emit buffer (bitEncode rest) [])
    have h := rIn_mono run (show 1+(buffer.length+1) ≤ (false::rest).length+buffer.length+3 by simp; omega)
    simp only [undelimit, List.append_nil, List.length_cons]
    simpa using h
  | [true] =>
    have run := rIn_trans (rIn_single (step_short buffer)) (run_discard buffer)
    simp only [undelimit, List.length_cons, List.length_nil]
    exact rIn_mono run (by omega)
  | true :: b :: rest =>
    have run := rIn_trans (rIn_single (step_next b rest buffer)) (run_from rest (b::buffer))
    cases hu : undelimit rest with
    | none =>
      simp only [undelimit, hu, Option.map_none, List.length_cons] at *
      exact rIn_mono run (by omega)
    | some p =>
      rcases p with ⟨payload,suffix⟩
      simp only [undelimit, hu, Option.map_some, List.length_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] at *
      exact rIn_mono run (by omega)
termination_by raw.length

/-- Strict delimiter splitting is linear-time in the canonical encoding of
the raw Boolean input. -/
theorem isPolyTime_split : IsPolyTime split := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X+3
            outputsFun := fun raw => ?_ }⟩
  exact Classical.choice (by
    have h := run_from raw []
    obtain ⟨t, ht, run⟩ := h
    refine ⟨⟨⟨t, ?_⟩, ?_⟩⟩
    · have hi (l : List Bool) : initList machine l = cfg (some 0) l [] := by
        simp only [initList, cfg, machine]; rfl
      have ho (l : List Bool) : haltList machine l = cfg none l [] := by
        simp only [haltList, cfg, machine]; rfl
      change (flip bind machine.step)^[t] (some (initList machine (List.map id (bitEncode raw)))) =
        some (haltList machine (List.map id (bitEncode (split raw))))
      rw [List.map_id, List.map_id, hi, ho]
      cases hu : undelimit raw with
      | none => simpa [split, hu, bitEncode, BitstringEncoding.toEncoding, delimit] using run
      | some p =>
        rcases p with ⟨payload,rest⟩
        simpa [split, hu, bitEncode, BitstringEncoding.toEncoding] using run
    · change t ≤ (Polynomial.X+3 : Polynomial ℕ).eval (bitEncode raw).length
      have size : ∀ xs : List Bool, xs.length ≤ (bitEncode xs).length := by
        intro xs
        induction xs with
        | nil => simp [bitEncode, BitstringEncoding.toEncoding]
        | cons b xs ih => simp only [encode_cons, List.length_cons]; omega
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
      simp only [List.length_nil, Nat.add_zero] at ht
      have hsize := size raw
      omega)


end R1CanonicalSplitMachine

/- From R1BoundedIteration. -/

/- A finite-state TM2 loop with a polynomial bound on every intermediate encoding.
The machine and its simulation lemmas come from the Apache-2.0 Left to Solve
proofs for ComplexityTheory.P_eq_BPP.R1.H2.
-/

namespace OMA.R1BoundedIteration

open ComplexityTheory BitstringEncoding Turing Function
open OMA.PolyTimeLib
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono eval_mono)

theorem isPolyTime_iterate_bounded {α : Type} [BitstringEncoding α] (s : α → α) (hs : IsPolyTime s)
    (bound : Polynomial ℕ) (sizes : ∀ p : α × List Bool, ∀ i ≤ p.2.length,
      (bitEncode (s^[i] p.1)).length ≤ bound.eval (bitEncode p).length) :
    IsPolyTime (fun p : α × List Bool => s^[p.2.length] p.1) := by
  classical
  obtain ⟨H⟩ := hs
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : M.Γ M.k₁ → Bool := H.outputAlphabet
  let N := itTM M ei eo
  have hrunM : ∀ a : α, TM2OutputsInTime M (List.map H.inputAlphabet.invFun (bitEncode a))
      (some (List.map H.outputAlphabet.invFun (bitEncode (s a))))
      (H.time.eval (bitEncode a).length) := fun a => H.outputsFun a
  -- the main loop
  have loop : ∀ (u : List Bool) (a : α) (Lb : ℕ) (o : Option Bool),
      (∀ i ≤ u.length, (bitEncode (s^[i] a)).length ≤ Lb) →
      ∃ n ≤ u.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2),
        (flip bind N.step)^[n] (some (cfgI M 1 o (bitEncode u) (bitEncode a).reverse [] fun _ => [])) =
        some (haltList N (bitEncode (s^[u.length] a))) := by
    intro u
    induction u with
    | nil =>
      intro a Lb o hL
      have size := hL 0 (by simp)
      have h1 := rIn_single (it1_nil M ei eo o (bitEncode a).reverse (fun _ => []))
      have h2 := finish_runI M ei eo (fun _ => []) (bitEncode a).reverse none []
      obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
      refine ⟨n, ?_, he.trans ?_⟩
      · simp only [List.length_nil, Nat.zero_mul, Nat.zero_add,
          List.length_reverse, Function.iterate_zero_apply] at hn size ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (bitEncode a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have hsa : ∀ i ≤ u.length, (bitEncode (s^[i] (s a))).length ≤ Lb := by
        intro i hi
        simpa only [Function.iterate_succ_apply] using hL (i+1) (by simpa using hi)
      have ha' : (bitEncode a).length ≤ Lb := by
        simpa only [Function.iterate_zero_apply] using hL 0 (Nat.zero_le _)
      have hsa' : (bitEncode (s a)).length ≤ Lb := by
        simpa only [Function.iterate_zero_apply] using hsa 0 (Nat.zero_le _)
      have h1 := rIn_single (it1_tick M ei eo o b (bitEncode u) (bitEncode a).reverse
        (fun _ => []))
      have h2 := load_runI M ei eo (bitEncode u) (bitEncode a).reverse (fun _ => []) (some false)
      have hmid : Function.update (fun _ => []) M.k₀
          (((bitEncode a).reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
            Function.update (fun _ => []) M.k₀ (List.map H.inputAlphabet.invFun (bitEncode a)) := by
        congr 1; simp [ei, List.map_reverse]
      rw [hmid, initList_eq_update] at h2
      have h3 : ∃ n ≤ H.time.eval (bitEncode a).length,
          (flip bind N.step)^[n] (some (liftCfgI M (bitEncode u)
            (initList M (List.map H.inputAlphabet.invFun (bitEncode a))))) =
          some (cfgI M 3 none (bitEncode u) [] []
            (haltList M (List.map H.outputAlphabet.invFun (bitEncode (s a)))).stk) := by
        obtain ⟨⟨nM, hnM⟩, hleM⟩ := hrunM a
        exact ⟨nM, hleM, run_liftI M ei eo _ nM _ _ hnM⟩
      have h4 := unload_runI M ei eo (bitEncode u)
        (List.map H.outputAlphabet.invFun (bitEncode (s a))) none _ [] (haltList_stk_k₁ _ _)
      rw [haltList_update_k₁] at h4
      have hout : ((List.map H.outputAlphabet.invFun (bitEncode (s a))).map eo).reverse ++ [] =
          (bitEncode (s a)).reverse := by
        simp [eo, List.map_map]
      rw [hout] at h4
      have h5 := ih (s a) Lb none hsa
      rw [← Function.iterate_succ_apply] at h5
      have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5
      refine rIn_mono hall ?_
      have hTa : H.time.eval (bitEncode a).length ≤ H.time.eval Lb := eval_mono _ (by omega)
      have e1 : (bitEncode a).reverse.length = (bitEncode a).length := List.length_reverse
      have e2 : (List.map H.outputAlphabet.invFun (bitEncode (s a))).length =
          (bitEncode (s a)).length := List.length_map _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) := Nat.succ_mul _ _
      rw [List.length_cons, e4]
      omega
  refine ⟨⟨⟨N, Equiv.refl Bool, Equiv.refl Bool⟩, ?_, fun p => ?_⟩⟩
  · exact Polynomial.X + 1 + Polynomial.X * (2 * bound + 3 +
      H.time.comp bound) +
      bound + 2
  · set A := bitEncode p.1 with hA
    set U := bitEncode p.2 with hU
    have henc : (BitstringEncoding.toEncoding (α := α × List Bool)).encode p = delimit A ++ U := rfl
    have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
        ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p) = delimit A ++ U := by
      rw [henc]; exact List.map_id _
    have hUlen : p.2.length ≤ U.length := by
      rw [hU]
      clear hU hin henc
      induction p.2 with
      | nil => simp
      | cons b u ih => rw [bitEncode_list_bool_cons]; simp only [List.length_cons]; omega
    set n := ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p).length with hn
    have hn' : n = 2 * A.length + 1 + U.length := by rw [hn, henc]; simp [length_delimit]
    set Lb := bound.eval n with hLb
    have hL : ∀ i ≤ p.2.length, (bitEncode (s^[i] p.1)).length ≤ Lb := sizes p
    have h1 := parse_runI M ei eo (fun _ => []) U A [] none
    have h2 := loop p.2 p.1 Lb (some false) hL
    simp only [List.append_nil] at h1
    have hall := rIn_trans h1 h2
    rw [← initList_it] at hall
    have hb : A.length + 1 + (p.2.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
        (Polynomial.X + 1 + Polynomial.X * (2 * bound + 3 +
          H.time.comp bound) +
          bound + 2).eval n := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp]
      rw [← hLb]
      have hk : p.2.length * (2 * Lb + 3 + H.time.eval Lb) ≤ n * (2 * Lb + 3 + H.time.eval Lb) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have key : ∀ l : List Bool, l = delimit A ++ U →
        TM2OutputsInTime N l (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := α)).encode (s^[p.2.length] p.1))))
          ((Polynomial.X + 1 + Polynomial.X * (2 * bound + 3 +
            H.time.comp bound) +
            bound + 2).eval n) := by
      rintro l rfl
      exact Classical.choice (by
        obtain ⟨m, hle, he⟩ := rIn_mono hall hb
        refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
        rw [Option.map_some]
        congr 2
        exact (List.map_id _).symm)
    exact key _ hin

end OMA.R1BoundedIteration

/- From R1TypedLists. -/

/- TM2 operations on lists of arbitrary canonically encoded elements. -/

namespace OMA.R1TypedLists

open ComplexityTheory BitstringEncoding Function
open OMA.PolyTimeLib OMA.R1RawEncodingMachine OMA.R1BoundedIteration
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (eval_mono)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

theorem code_cons (a : α) (xs : List α) :
    bitEncode (a::xs) = delimit (bitEncode a) ++ bitEncode xs := rfl

theorem code_nil : bitEncode ([] : List α) = [] := rfl

theorem code_append (xs ys : List α) : bitEncode (xs++ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, code_cons, ih, List.append_assoc]

theorem length_le_code (xs : List α) : xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [code_cons, List.length_cons, List.length_append, length_delimit]; omega

theorem isPolyTime_cons : IsPolyTime (fun p : α × List α => p.1 :: p.2) := by
  exact typed_of_raw _ id isPolyTime_id (by rintro ⟨a,xs⟩; rfl)

private theorem time_append_bits {D : Type} [BitstringEncoding D] {f g : D → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun z => f z ++ g z) :=
  isPolyTime_comp' PnpBitLists.isPolyTime_append (isPolyTime_pair hf hg)

theorem isPolyTime_append : IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  let split := R1CanonicalSplitMachine.split
  let transform := fun raw => (split raw).1.tail ++ (split raw).2
  have all := R1CanonicalSplitMachine.isPolyTime_split
  have tagged := isPolyTime_comp' isPolyTime_fst all
  have a := isPolyTime_comp' CounterMachine.isPolyTime_tail tagged
  have b := isPolyTime_comp' isPolyTime_snd all
  have timed : IsPolyTime transform := time_append_bits a b
  apply typed_of_raw _ transform timed
  rintro ⟨xs,ys⟩
  change ((split (delimit (bitEncode xs) ++ bitEncode ys)).1.tail ++
    (split (delimit (bitEncode xs) ++ bitEncode ys)).2) = bitEncode (xs++ys)
  rw [show split (delimit (bitEncode xs) ++ bitEncode ys) = (true::bitEncode xs,bitEncode ys)
    from R1CanonicalSplitMachine.split_delimit _ _, code_append]
  rfl

def headTail (default : α) : List α → α × List α
  | [] => (default,[])
  | a::xs => (a,xs)

theorem isPolyTime_headTail (default : α) : IsPolyTime (headTail default) := by
  let split := R1CanonicalSplitMachine.split
  let transform := fun raw =>
    if !(split raw).1.isEmpty then delimit (split raw).1.tail ++ (split raw).2
    else bitEncode (default, ([] : List α))
  have h := R1CanonicalSplitMachine.isPolyTime_split
  have a := isPolyTime_comp' isPolyTime_fst h
  have tail := isPolyTime_comp' CounterMachine.isPolyTime_tail a
  have delim := isPolyTime_comp' isPolyTime_delimit tail
  have rest := isPolyTime_comp' isPolyTime_snd h
  have tag := isPolyTime_comp' (f := fun raw => (split raw).1) StreamingPayload.isPolyTime_nonempty a
  have yes := time_append_bits delim rest
  have valid : IsPolyTime transform := isPolyTime_ite tag yes (isPolyTime_const _)
  apply typed_of_raw _ transform valid
  intro xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [code_cons]
    simp [transform, split, R1CanonicalSplitMachine.split_delimit, headTail]
    rfl

theorem isPolyTime_nonempty : IsPolyTime (fun xs : List α => !xs.isEmpty) := by
  have h := isPolyTime_comp' StreamingPayload.isPolyTime_nonempty (isPolyTime_encode (List α))
  convert h using 1
  funext xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [code_cons]
    cases bitEncode x <;> rfl

def foldStep (f : β × α → β) (p : β × List α) : β × List α :=
  match p.2 with
  | [] => p
  | a::xs => (f (p.1,a),xs)

private theorem time_foldStep (f : β × α → β) (hf : IsPolyTime f) (default : α) :
    IsPolyTime (foldStep f) := by
  have hd : IsPolyTime (fun p : β × List α => headTail default p.2) :=
    isPolyTime_comp' (isPolyTime_headTail default) isPolyTime_snd
  have a := isPolyTime_comp' isPolyTime_fst hd
  have xs := isPolyTime_comp' isPolyTime_snd hd
  have step := isPolyTime_comp' hf (isPolyTime_pair isPolyTime_fst a)
  have tag := isPolyTime_comp' (f := fun p : β × List α => p.2) isPolyTime_nonempty isPolyTime_snd
  have timed := isPolyTime_ite tag (isPolyTime_pair step xs) isPolyTime_id
  convert timed using 1
  funext p
  rcases p with ⟨b,xs⟩
  cases xs <;> rfl

theorem foldStep_iterate (f : β × α → β) (p : β × List α) (i : ℕ) :
    (foldStep f)^[i] p = ((p.2.take i).foldl (fun b a => f (b,a)) p.1,p.2.drop i) := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih =>
    rcases p with ⟨b,xs⟩
    cases xs with
    | nil => rw [Function.iterate_succ_apply]; simp [foldStep, ih]
    | cons a xs => rw [Function.iterate_succ_apply]; simp [foldStep, ih]

theorem foldl_bound_from_prefix (f : β × α → β) (hf : IsPolyTime f) (default : α)
    (bound : Polynomial ℕ) (sizes : ∀ p : β × List α, ∀ i : ℕ,
      (bitEncode ((p.2.take i).foldl (fun b a => f (b,a)) p.1)).length ≤ bound.eval (bitEncode p).length) :
    IsPolyTime (fun p : β × List α => p.2.foldl (fun b a => f (b,a)) p.1) := by
  let shape : Polynomial ℕ := 2*bound+1+Polynomial.X
  have iterated := isPolyTime_iterate_bounded (foldStep f) (time_foldStep f hf default) shape (by
    intro p n _
    rw [foldStep_iterate]
    let a := (p.1.2.take n).foldl (fun b x => f (b,x)) p.1.1
    let xs := p.1.2
    let k := (bitEncode p).length
    have hsize : (bitEncode p.1).length ≤ k := by
      change (bitEncode p.1).length ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp only [List.length_append, length_delimit]
      omega
    have acc : (bitEncode a).length ≤ bound.eval k := (sizes p.1 n).trans (eval_mono _ hsize)
    have tail : (bitEncode (xs.drop n)).length ≤ k := by
      have e := code_append (xs.take n) (xs.drop n)
      rw [List.take_append_drop] at e
      change (bitEncode (xs.drop n)).length ≤ k
      have hh : (bitEncode xs).length ≤ (bitEncode p.1).length := by
        change _ ≤ (delimit (bitEncode p.1.1) ++ bitEncode xs).length
        simp
      simp only [e, List.length_append] at hh
      omega
    change (delimit (bitEncode a) ++ bitEncode (xs.drop n)).length ≤ shape.eval k
    simp only [List.length_append, length_delimit, shape, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    omega)
  have counter : IsPolyTime (fun p : β × List α => bitEncode p.2) :=
    isPolyTime_comp' (isPolyTime_encode (List α)) isPolyTime_snd
  have run := isPolyTime_comp' iterated (isPolyTime_pair isPolyTime_id counter)
  have verdict := isPolyTime_comp' isPolyTime_fst run
  convert verdict using 1
  funext p
  change p.2.foldl (fun b a => f (b,a)) p.1 = ((foldStep f)^[(bitEncode p.2).length] p).1
  rw [foldStep_iterate, List.take_of_length_le (length_le_code p.2)]

end OMA.R1TypedLists

/- From GapUnaryReaderTime. -/

/- A unary reader built from the shared bounded fold. -/

namespace GapUnaryReaderTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists

def read (raw : List Bool) : Bool × ℕ × List Bool :=
  match GapWitnessEncoding.readUnary raw with
  | none => (false,0,[])
  | some (n,rest) => (true,n,rest)

private abbrev State := Bool × ℕ × List Bool

private def unaryStep (p : State × Bool) : State :=
  if p.1.1 then (true,p.1.2.1,p.1.2.2++[p.2])
  else if p.2 then (false,p.1.2.1+1,p.1.2.2) else (true,p.1.2.1,p.1.2.2)

private theorem stepTime : IsPolyTime unaryStep := by
  have state : IsPolyTime (fun p : State × Bool => p.1) := isPolyTime_fst
  have bit : IsPolyTime (fun p : State × Bool => p.2) := isPolyTime_snd
  have seen := isPolyTime_comp' isPolyTime_fst state
  have args := isPolyTime_comp' isPolyTime_snd state
  have k := isPolyTime_comp' isPolyTime_fst args
  have tail := isPolyTime_comp' isPolyTime_snd args
  have single := isPolyTime_comp' (isPolyTime_cons (α := Bool)) (isPolyTime_pair bit (isPolyTime_const []))
  have more := isPolyTime_comp' (isPolyTime_append (α := Bool)) (isPolyTime_pair tail single)
  exact isPolyTime_ite seen (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair k more))
    (isPolyTime_ite bit (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_natSucc k) tail))
      (isPolyTime_pair (isPolyTime_const true) args))

private theorem seenFold (xs : List Bool) (k : ℕ) (old : List Bool) :
    xs.foldl (fun a b => unaryStep (a,b)) (true,k,old) = (true,k,old++xs) := by
  induction xs generalizing old with
  | nil => simp
  | cons b bs ih =>
    change bs.foldl (fun a b => unaryStep (a,b)) (true,k,old++[b]) = _
    rw [ih]
    simp [List.append_assoc]

private theorem unseenFold (xs : List Bool) (k : ℕ) (old : List Bool) :
    xs.foldl (fun a b => unaryStep (a,b)) (false,k,old) =
      match GapWitnessEncoding.readUnary xs with
      | none => (false,k+xs.length,old)
      | some (n,rest) => (true,k+n,old++rest) := by
  induction xs generalizing k with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · exact seenFold bs k old
    · change bs.foldl (fun a b => unaryStep (a,b)) (false,k+1,old) = _
      rw [ih]
      cases h : GapWitnessEncoding.readUnary bs with
      | none => simp [GapWitnessEncoding.readUnary,h,Nat.add_assoc,Nat.add_comm 1]
      | some found =>
        rcases found with ⟨n,rest⟩
        simp [GapWitnessEncoding.readUnary,h,Nat.add_assoc,Nat.add_comm 1]

private theorem stepSize (p : State) (b : Bool) :
    (bitEncode (unaryStep (p,b)).2.1).length ≤ (bitEncode p.2.1).length+1 ∧
      (unaryStep (p,b)).2.2.length ≤ p.2.2.length+1 := by
  rcases p with ⟨ok,k,old⟩
  have inc := length_encodeNat_succ k
  change (bitEncode (k+1)).length ≤ (bitEncode k).length+1 at inc
  cases ok <;> cases b <;> simp [unaryStep,inc]

private theorem stateSize (xs : List Bool) (p : State) :
    let q := xs.foldl (fun a b => unaryStep (a,b)) p
    (bitEncode q.2.1).length ≤ (bitEncode p.2.1).length+xs.length ∧
      q.2.2.length ≤ p.2.2.length+xs.length := by
  induction xs generalizing p with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons,List.length_cons]
    obtain ⟨lenCode,lenList⟩ := ih (unaryStep (p,b))
    obtain ⟨codeStep,listStep⟩ := stepSize p b
    constructor <;> omega

private theorem boolSize (xs : List Bool) : (bitEncode xs).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change (true::b::false::bitEncode bs).length = _
    simp only [List.length_cons,ih]
    omega

private theorem codeState (p : State) :
    (bitEncode p).length = 4+2*(bitEncode p.2.1).length+3*p.2.2.length := by
  rcases p with ⟨ok,k,tail⟩
  change (delimit (bitEncode ok) ++ delimit (bitEncode k) ++ bitEncode tail).length = _
  have hb : (bitEncode ok).length = 1 := by cases ok <;> rfl
  simp only [List.length_append,length_delimit,hb,boolSize]
  omega

theorem isPolyTime_read : IsPolyTime read := by
  have loop := foldl_bound_from_prefix unaryStep stepTime false (6*Polynomial.X) (by
    intro p i
    have bound := stateSize (p.2.take i) p.1
    have bulk : (p.2.take i).length ≤ p.2.length := by simp
    rw [codeState]
    change _ ≤ (6*Polynomial.X : Polynomial ℕ).eval
      (delimit (bitEncode p.1) ++ bitEncode p.2).length
    simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,List.length_append,
      length_delimit,boolSize,codeState]
    exact by omega)
  have put : IsPolyTime (fun raw : List Bool => (((false,0,[]) : State),raw)) :=
    isPolyTime_pair (isPolyTime_const (false,0,[])) isPolyTime_id
  have run := isPolyTime_comp' loop put
  have found := isPolyTime_comp' isPolyTime_fst run
  convert isPolyTime_ite found run (isPolyTime_const (false,0,[])) using 1
  funext xs
  change read xs = if (xs.foldl _ (false,0,[])).1 then xs.foldl _ (false,0,[]) else _
  rw [unseenFold]
  cases h : GapWitnessEncoding.readUnary xs with
  | none => simp [read,h]
  | some p => rcases p with ⟨n,rest⟩; simp [read,h]

def readTwo (raw : List Bool) : Bool × ℕ × ℕ × List Bool :=
  let first := read raw
  let second := read first.2.2
  if first.1 then
    if second.1 then (true,first.2.1,second.2.1,second.2.2) else (false,0,0,[])
  else (false,0,0,[])

theorem readTwo_encoded (a b : ℕ) (rest : List Bool) :
    readTwo (GapWitnessEncoding.unary a ++ GapWitnessEncoding.unary b ++ rest) =
      (true,a,b,rest) := by
  simp [readTwo,read,List.append_assoc,GapWitnessEncoding.readUnary_unary]

theorem isPolyTime_readTwo : IsPolyTime readTwo := by
  have first := isPolyTime_read
  have firstData := isPolyTime_comp' isPolyTime_snd first
  have second := isPolyTime_comp' isPolyTime_read (isPolyTime_comp' isPolyTime_snd firstData)
  have secondData := isPolyTime_comp' isPolyTime_snd second
  have yes := isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair
    (isPolyTime_comp' isPolyTime_fst firstData) secondData)
  have no : IsPolyTime (fun _ : List Bool => (false,0,0,([] : List Bool))) := isPolyTime_const _
  exact isPolyTime_ite (isPolyTime_comp' isPolyTime_fst first)
    (isPolyTime_ite (isPolyTime_comp' isPolyTime_fst second) yes no) no

end GapUnaryReaderTime

/- From R1ListMapTime. -/

/- Polynomial-time maps on canonically encoded lists. -/

namespace OMA.R1ListMapTime

open ComplexityTheory BitstringEncoding Turing
open OMA.PolyTimeLib OMA.R1TypedLists
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (eval_mono)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

theorem encoded_output_bound (g : α → β) (ht : IsPolyTime g) :
    ∃ bound : Polynomial ℕ, ∀ x, (bitEncode (g x)).length ≤ bound.eval (bitEncode x).length := by
  obtain ⟨m⟩ := ht
  refine ⟨Polynomial.X + Polynomial.C (maxPushes m.tm)*m.time, ?_⟩
  intro x
  have h := output_length_le m.tm (m.outputsFun x)
  simpa only [List.length_map, bitEncode, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C] using h

theorem code_mem_le (xs : List α) (x : α) (hx : x ∈ xs) :
    (bitEncode x).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    simp only [code_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp hx with rfl | hxs
    · omega
    · have h := ih hxs
      omega

theorem map_bound (g : α → β) (dst : ℕ) (xs : List α)
    (h : ∀ x ∈ xs, (bitEncode (g x)).length ≤ dst) :
    (bitEncode (xs.map g)).length ≤ xs.length*(2*dst+1) := by
  induction xs with
  | nil => simp [code_nil]
  | cons x xs ih =>
    have one := h x List.mem_cons_self
    have more := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, code_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def pushMap (g : α → β) (p : List β × α) : List β := p.1 ++ [g p.2]

private theorem fold_map (g : α → β) (base : List β) (xs : List α) :
    xs.foldl (fun acc a => pushMap g (acc,a)) base = base ++ xs.map g := by
  induction xs generalizing base with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih]
    simp only [pushMap, List.map_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_map (g : α → β) (time : IsPolyTime g) (default : α) :
    IsPolyTime (List.map g) := by
  have mapped : IsPolyTime (fun p : List β × α => g p.2) := isPolyTime_comp' time isPolyTime_snd
  have singleton : IsPolyTime (fun p : List β × α => [g p.2]) :=
    isPolyTime_comp' (isPolyTime_cons (α := β))
    (isPolyTime_pair mapped (isPolyTime_const []))
  have first : IsPolyTime (fun p : List β × α => p.1) := isPolyTime_fst
  have push : IsPolyTime (pushMap g) := by
    unfold pushMap
    exact isPolyTime_comp' (isPolyTime_append (α := β)) (isPolyTime_pair first singleton)
  obtain ⟨r,hr⟩ := encoded_output_bound g time
  let bound : Polynomial ℕ := Polynomial.X + Polynomial.X*(2*r+1)
  have fold := foldl_bound_from_prefix (pushMap g) push default bound (by
    intro p i
    rw [fold_map, code_append, List.length_append]
    let n := (bitEncode p).length
    have accLen : (bitEncode p.1).length ≤ n := by
      change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp only [List.length_append, length_delimit]
      omega
    have inLen : (bitEncode p.2).length ≤ n := by
      change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp
    have count : (p.2.take i).length ≤ n := by
      rw [List.length_take]
      exact (Nat.min_le_right _ _).trans ((length_le_code p.2).trans inLen)
    have hl : ∀ x ∈ p.2.take i, (bitEncode (g x)).length ≤ r.eval n := by
      intro x hx
      exact (hr x).trans (eval_mono _ ((code_mem_le p.2 x (List.mem_of_mem_take hx)).trans inLen))
    have out := (map_bound g _ _ hl).trans (Nat.mul_le_mul_right (2*r.eval n+1) count)
    change _ ≤ bound.eval n
    simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    omega)
  have h := isPolyTime_comp' fold (isPolyTime_pair (isPolyTime_const []) isPolyTime_id)
  convert h using 1
  funext xs
  simpa using (fold_map g [] xs).symm

end OMA.R1ListMapTime

/- From GapFixedWitness. -/

/- Fixed-width witnesses with a unique terminator and polynomial-time unpadding. -/

namespace OMA.GapFixedWitness

open ComplexityTheory OMA.PolyTimeLib

def pad (width : ℕ) (raw : List Bool) : List Bool :=
  raw ++ [true] ++ List.replicate (width-(raw.length+1)) false

def unpad (bits : List Bool) : Bool × List Bool :=
  let p := GapUnaryReaderTime.read ((bits.reverse).map (!·))
  (p.1,(p.2.2.map (!·)).reverse)

theorem pad_length (width : ℕ) (raw : List Bool) (fits : raw.length < width) :
    (pad width raw).length = width := by
  simp only [pad, List.length_append, List.length_singleton, List.length_replicate]
  omega

theorem unpad_pad (width : ℕ) (raw : List Bool) : unpad (pad width raw) = (true,raw) := by
  have invol (xs : List Bool) : (xs.map (!·)).map (!·) = xs := by
    induction xs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [ih]
  have representation : ((pad width raw).reverse).map (!·) =
      GapWitnessEncoding.unary (width-(raw.length+1)) ++ raw.reverse.map (!·) := by
    simp [pad, GapWitnessEncoding.unary, List.reverse_append, List.map_append, List.append_assoc]
  unfold unpad
  rw [representation]
  simp [GapUnaryReaderTime.read, GapWitnessEncoding.readUnary_unary, invol]

theorem pad_injective (width : ℕ) : Function.Injective (pad width) := by
  intro a b h
  simpa only [unpad_pad, Prod.mk.injEq, true_and] using congrArg unpad h

theorem isPolyTime_unpad : IsPolyTime unpad := by
  have neg := R1ListMapTime.isPolyTime_map Bool.not StreamingNumbers.time_not false
  have rev := WitnessMachinePrimitives.isPolyTime_reverse
  have parsed := isPolyTime_comp' GapUnaryReaderTime.isPolyTime_read (isPolyTime_comp' neg rev)
  have flag := isPolyTime_comp' isPolyTime_fst parsed
  have suffix := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd parsed)
  exact isPolyTime_pair flag (isPolyTime_comp' rev (isPolyTime_comp' neg suffix))

theorem witnessFitsStrict (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hwidth : n+3 ≤ 2^(m-1))
    (c : GapWitnessEncoding.Circuit) (hv : GapWitnessEncoding.valid n c)
    (hsize : c.1.length ≤ 2^m/(10*n)) :
    (GapWitnessEncoding.encode c).length < 2^(3*m) := by
  have powSplit : 2^m = 2^(m-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have small : 2^m/(10*n) < 2^(m-1) := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 10*n)).mpr
    rw [powSplit]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hnsize : n+2^m/(10*n)+3 < 2^m := by omega
  calc
    _ ≤ (n + 2^m/(10*n) + 3)^3 := GapWitnessEncoding.encode_size n _ c hv hsize
    _ < (2^m)^3 := by exact Nat.pow_lt_pow_left hnsize (by decide)
    _ = _ := by rw [← pow_mul, Nat.mul_comm m 3]

end OMA.GapFixedWitness

/- From R1BoundedUnary. -/

/- Time-safe conversion of a binary variable index to bounded unary. -/

namespace OMA.R1BoundedUnary

open BitstringEncoding ComplexityTheory Function OMA.PolyTimeLib

def fill (p : ℕ × List Bool) : ℕ × List Bool :=
  if decide (p.2.length < p.1) then (p.1,p.2++[true]) else p

private theorem fill_time : IsPolyTime fill := by
  have size : IsPolyTime (fun p : ℕ × List Bool => p.2.length) :=
    isPolyTime_comp' StreamingNumbers.time_length isPolyTime_snd
  have first : IsPolyTime (fun p : ℕ × List Bool => p.1) := isPolyTime_fst
  have guard := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair size first)
  have more : IsPolyTime (fun p : ℕ × List Bool => p.2 ++ [true]) :=
    isPolyTime_comp' PnpBitLists.isPolyTime_append (isPolyTime_pair isPolyTime_snd (isPolyTime_const [true]))
  exact isPolyTime_ite guard (isPolyTime_pair first more) isPolyTime_id

private theorem code_pair_length (p : ℕ × List Bool) :
    (bitEncode p).length = 2*(bitEncode p.1).length+1+3*p.2.length := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  simp only [List.length_append, length_delimit, StreamingPayload.bitEncode_length]

private theorem fill_size (p : ℕ × List Bool) : (bitEncode (fill p)).length ≤ (bitEncode p).length+3 := by
  unfold fill
  split
  · simp only [code_pair_length, List.length_append, List.length_singleton]
    omega
  · omega

theorem fill_run (n rounds : ℕ) : fill^[rounds] (n,[]) = (n,List.replicate (min n rounds) true) := by
  induction rounds with
  | zero => simp
  | succ rounds ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : rounds < n
    · simp [fill, min_eq_right h.le, h, List.replicate_succ']
    · have hle : n ≤ rounds := by omega
      simp [fill, min_eq_left hle, min_eq_left (show n ≤ rounds+1 by omega)]

/-- Produce the unary index, clipped to a supplied list length on every input. -/
def writeUnary (p : ℕ × List Bool) : List Bool := List.replicate (min p.1 p.2.length) true

theorem isPolyTime_writeUnary : IsPolyTime writeUnary := by
  have start : IsPolyTime (fun p : ℕ × List Bool => ((p.1, ([] : List Bool)),p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [])) isPolyTime_snd
  have run := isPolyTime_comp' (isPolyTime_iterate fill fill_time 3 fill_size) start
  have result := isPolyTime_comp' isPolyTime_snd run
  convert result using 1
  funext p
  exact (congrArg Prod.snd (fill_run p.1 p.2.length)).symm

theorem writeUnary_exact (i : ℕ) (budget : List Bool) (covers : i ≤ budget.length) :
    writeUnary (i,budget) = List.replicate i true := by simp [writeUnary, min_eq_left covers]

end OMA.R1BoundedUnary

/- From GapRecordReaderTime. -/

/- A bounded sequence of records, with exact rejection for incomplete input. -/

namespace OMA.GapRecordReaderTime

open ComplexityTheory BitstringEncoding Function
open OMA.PolyTimeLib OMA.R1TypedLists OMA.R1BoundedIteration
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (eval_mono)

variable {κ α : Type}

abbrev Reader (κ α : Type) := κ × List Bool → Bool × α × List Bool
abbrev State (κ α : Type) := κ × Bool × List α × List Bool

def step (read : Reader κ α) (p : State κ α) : State κ α :=
  let q := read (p.1,p.2.2.2)
  if p.2.1 then
    if q.1 then (p.1,true,p.2.2.1++[q.2.1],q.2.2)
    else (p.1,false,p.2.2.1,p.2.2.2)
  else p

def records (read : Reader κ α) (key : κ) : ℕ → List Bool → Option (List α × List Bool)
  | 0, bits => some ([],bits)
  | i+1, bits =>
    let p := read (key,bits)
    if p.1 then (records read key i p.2.2).map (fun v => (p.2.1 :: v.1,v.2))
    else none

def result (p : State κ α) : Bool × List α × List Bool :=
  if p.2.1 then p.2 else (false,[],[])

def run (read : Reader κ α) (p : κ × ℕ × List Bool) : Bool × List α × List Bool :=
  if p.2.1 ≤ p.2.2.length then
    result ((step read)^[(R1BoundedUnary.writeUnary p.2).length] (p.1,true,[],p.2.2))
  else (false,[],[])

private theorem failure_iterate (read : Reader κ α) (key : κ) (out : List α)
    (raw : List Bool) (i : ℕ) : (step read)^[i] (key,false,out,raw) = (key,false,out,raw) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem result_iterate (read : Reader κ α) (key : κ) (i : ℕ)
    (out : List α) (raw : List Bool) :
    result ((step read)^[i] (key,true,out,raw)) =
      match records read key i raw with
      | none => (false,[],[])
      | some (found,rest) => (true,out++found,rest) := by
  induction i generalizing out raw with
  | zero => simp [records, result]
  | succ i ih =>
    rw [Function.iterate_succ_apply, records]
    rcases h : read (key,raw) with ⟨ok, a, rest⟩
    cases ok with
    | false =>
      simp [step,h,failure_iterate,result]
    | true =>
      simp only [step,h,if_true]
      rw [ih]
      cases records read key i rest <;> simp [List.append_assoc]

theorem records_count_le (read : Reader κ α)
    (consumes : ∀ p, (read p).1 = true → (read p).2.2.length < p.2.length)
    (key : κ) (i : ℕ) (raw : List Bool) (v : List α × List Bool)
    (h : records read key i raw = some v) : i ≤ raw.length := by
  induction i generalizing raw v with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [records] at h
    split at h
    · rename_i yes
      cases e : records read key i (read (key,raw)).2.2 with
      | none => simp [e] at h
      | some x =>
        have less := consumes (key,raw) yes
        have le := ih _ _ e
        exact lt_of_le_of_lt le less
    · contradiction

theorem run_exact (read : Reader κ α)
    (consumes : ∀ p, (read p).1 = true → (read p).2.2.length < p.2.length)
    (p : κ × ℕ × List Bool) : run read p =
      match records read p.1 p.2.1 p.2.2 with
      | none => (false,[],[])
      | some (xs,rest) => (true,xs,rest) := by
  rcases p with ⟨key,i,raw⟩
  by_cases h : i ≤ raw.length
  · simp only [run, h, if_true, R1BoundedUnary.writeUnary_exact _ _ h, List.length_replicate]
    rw [result_iterate]
    cases records read key i raw <;> rfl
  · simp only [run, h, if_false]
    cases e : records read key i raw with
    | none => rfl
    | some v => exact False.elim (h (records_count_le read consumes key i raw v e))

variable [BitstringEncoding κ] [BitstringEncoding α]

private theorem pair_size {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ]
    (a : β) (b : γ) : (bitEncode (a,b)).length = 2*(bitEncode a).length+1+(bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

private theorem bool_list_size (raw : List Bool) : (bitEncode raw).length = 3*raw.length := by
  induction raw with
  | nil => rfl
  | cons b bs ih =>
    change (true :: b :: false :: bitEncode bs).length = 3*(b::bs).length
    simp only [List.length_cons, ih]
    omega

private theorem single_size (a : α) : (bitEncode [a]).length = 2*(bitEncode a).length+1 := by
  simp only [code_cons, code_nil, List.length_append, length_delimit, List.length_nil, Nat.add_zero]

private theorem state_size (p : State κ α) :
    (bitEncode p).length = 2*(bitEncode p.1).length+5+
      2*(bitEncode p.2.2.1).length+3*p.2.2.2.length := by
  rcases p with ⟨key,live,out,bits⟩
  have flag : (bitEncode live).length = 1 := by cases live <;> rfl
  simp only [pair_size, flag, bool_list_size, Prod.fst, Prod.snd]
  omega

private theorem isPolyTime_step (read : Reader κ α) (time : IsPolyTime read) :
    IsPolyTime (step read) := by
  let D := State κ α
  have key : IsPolyTime (fun p : D => p.1) := isPolyTime_fst
  have state : IsPolyTime (fun p : D => p.2) := isPolyTime_snd
  have live := isPolyTime_comp' isPolyTime_fst state
  have lists := isPolyTime_comp' isPolyTime_snd state
  have out := isPolyTime_comp' isPolyTime_fst lists
  have raw := isPolyTime_comp' isPolyTime_snd lists
  have parsed := isPolyTime_comp' time (isPolyTime_pair key raw)
  have yes := isPolyTime_comp' isPolyTime_fst parsed
  have payload := isPolyTime_comp' isPolyTime_snd parsed
  have value := isPolyTime_comp' isPolyTime_fst payload
  have suffix := isPolyTime_comp' isPolyTime_snd payload
  have one := isPolyTime_comp' (isPolyTime_cons (α := α))
    (isPolyTime_pair value (isPolyTime_const []))
  have more := isPolyTime_comp' (isPolyTime_append (α := α)) (isPolyTime_pair out one)
  have advance := isPolyTime_pair key
    (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair more suffix))
  have fail := isPolyTime_pair key
    (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair out raw))
  exact isPolyTime_ite live (isPolyTime_ite yes advance fail) isPolyTime_id

private theorem iterate_size (read : Reader κ α) (r : Polynomial ℕ)
    (bounded : ∀ p, (bitEncode (read p)).length ≤ r.eval (bitEncode p).length)
    (consumes : ∀ p, (read p).1 = true → (read p).2.2.length < p.2.length)
    (p : State κ α) (N i : ℕ) (input : (bitEncode p).length ≤ N) :
    let q := (step read)^[i] p
    q.1 = p.1 ∧ q.2.2.2.length ≤ p.2.2.2.length ∧
      (bitEncode q.2.2.1).length ≤ (bitEncode p.2.2.1).length + i*(2*r.eval N+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    let q := (step read)^[i] p
    obtain ⟨key,raw,out⟩ := ih
    change q.1 = p.1 at key
    change q.2.2.2.length ≤ p.2.2.2.length at raw
    change (bitEncode q.2.2.1).length ≤ _ at out
    have size : (bitEncode (q.1,q.2.2.2)).length ≤ N := by
      rw [pair_size, key, bool_list_size]
      rw [state_size] at input
      omega
    let found := read (q.1,q.2.2.2)
    have valueSize : (bitEncode found.2.1).length ≤ r.eval N := by
      have whole := (bounded (q.1,q.2.2.2)).trans (eval_mono _ size)
      change (bitEncode found).length ≤ _ at whole
      rcases found with ⟨ok,v,bits⟩
      simp only [pair_size] at whole
      change (bitEncode v).length ≤ _
      exact by omega
    change (step read q).1 = p.1 ∧ (step read q).2.2.2.length ≤ _ ∧ _
    change _ ∧ _ ∧ (bitEncode (step read q).2.2.1).length ≤ _
    rw [step]
    split
    · split
      · rename_i yes
        have shorter := consumes (q.1,q.2.2.2) yes
        refine ⟨key, (Nat.le_of_lt shorter).trans raw, ?_⟩
        change (bitEncode (q.2.2.1 ++ [found.2.1])).length ≤
          (bitEncode p.2.2.1).length + (i+1)*(2*r.eval N+1)
        rw [code_append, List.length_append, single_size, Nat.add_mul, Nat.one_mul]
        omega
      · exact ⟨key,raw,out.trans (by simp only [Nat.succ_mul]; omega)⟩
    · exact ⟨key,raw,out.trans (by simp only [Nat.succ_mul]; omega)⟩

theorem isPolyTime_run (read : Reader κ α) (time : IsPolyTime read)
    (consumes : ∀ p, (read p).1 = true → (read p).2.2.length < p.2.length) :
    IsPolyTime (run read) := by
  obtain ⟨r,bounded⟩ := R1ListMapTime.encoded_output_bound read time
  let D := State κ α
  have loop := isPolyTime_iterate_bounded (step read) (isPolyTime_step read time)
    (Polynomial.X + 2*Polynomial.X*(2*r+1)) (by
      intro p i hi
      let N := (bitEncode p).length
      have hn : (bitEncode p.1).length ≤ N := by
        dsimp [N]
        rw [pair_size p.1 p.2]
        omega
      have count : i ≤ N := by
        dsimp [N]
        rw [pair_size p.1 p.2, bool_list_size]
        omega
      let q := (step read)^[i] p.1
      have ⟨same,suffix,output⟩ := iterate_size read r bounded consumes p.1 N i hn
      change q.1 = p.1.1 at same
      change q.2.2.2.length ≤ p.1.2.2.2.length at suffix
      change (bitEncode q.2.2.1).length ≤ _ at output
      have product := Nat.mul_le_mul_right (2*r.eval N+1) count
      have stateSize : (bitEncode q).length ≤ (bitEncode p.1).length + 2*(i*(2*r.eval N+1)) := by
        rw [state_size q, state_size p.1, same]
        omega
      change (bitEncode q).length ≤ _
      change _ ≤ (Polynomial.X + 2*Polynomial.X*(2*r+1)).eval N
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      rw [Nat.mul_assoc 2]
      omega)
  let Input := κ × ℕ × List Bool
  have key : IsPolyTime (fun p : Input => p.1) := isPolyTime_fst
  have data : IsPolyTime (fun p : Input => p.2) := isPolyTime_snd
  have count := isPolyTime_comp' isPolyTime_fst data
  have raw := isPolyTime_comp' isPolyTime_snd data
  have length := isPolyTime_comp' StreamingNumbers.time_length raw
  have exceeds := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair length count)
  have enough := isPolyTime_comp' StreamingNumbers.time_not exceeds
  have start := isPolyTime_pair key (isPolyTime_pair (isPolyTime_const true)
    (isPolyTime_pair (isPolyTime_const ([] : List α)) raw))
  have fuel := isPolyTime_comp' R1BoundedUnary.isPolyTime_writeUnary data
  have process := isPolyTime_comp' loop (isPolyTime_pair start fuel)
  have finish : IsPolyTime (result (κ := κ) (α := α)) := by
    have tail : IsPolyTime (fun p : D => p.2) := isPolyTime_snd
    exact isPolyTime_ite (isPolyTime_comp' isPolyTime_fst tail) tail (isPolyTime_const (false,[],[]))
  have composed := isPolyTime_ite enough (isPolyTime_comp' finish process)
    (isPolyTime_const (false,[],[]))
  convert composed using 1
  funext p
  by_cases h : p.2.1 ≤ p.2.2.length
  · simp [run,h, Nat.not_lt.mpr h]
  · simp [run,h, Nat.lt_of_not_ge h]

end OMA.GapRecordReaderTime

/- From R1ListEnumerate. -/

/- Number a list in polynomial time without expanding arbitrary integers in unary. -/

namespace OMA.R1ListEnumerate

open ComplexityTheory BitstringEncoding Function
open OMA.PolyTimeLib OMA.R1TypedLists OMA.R1BoundedIteration

def tick (p : ℕ × List ℕ) : ℕ × List ℕ := (p.1+1,p.2++[p.1])

private theorem tick_time : IsPolyTime tick := by
  have n : IsPolyTime (fun p : ℕ × List ℕ => p.1) := isPolyTime_fst
  have xs : IsPolyTime (fun p : ℕ × List ℕ => p.2) := isPolyTime_snd
  have singleton : IsPolyTime (fun p : ℕ × List ℕ => [p.1]) :=
    isPolyTime_comp' (isPolyTime_cons (α := ℕ)) (isPolyTime_pair n (isPolyTime_const []))
  have emit : IsPolyTime (fun p : ℕ × List ℕ => p.2 ++ [p.1]) :=
    isPolyTime_comp' (isPolyTime_append (α := ℕ)) (isPolyTime_pair xs singleton)
  exact isPolyTime_pair (isPolyTime_comp' isPolyTime_natSucc n) emit

theorem tick_iterate (n rounds : ℕ) (xs : List ℕ) :
    tick^[rounds] (n,xs) = (n+rounds,xs++List.range' n rounds) := by
  induction rounds with
  | zero => simp
  | succ rounds ih =>
    rw [Function.iterate_succ_apply', ih, tick, List.range'_1_concat, List.append_assoc, Nat.add_succ]
    simp [Nat.add_assoc]

private theorem nat_size_add (n k : ℕ) : (bitEncode (n+k)).length ≤ (bitEncode n).length + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := length_encodeNat_succ (n+k)
    change (bitEncode (n+k+1)).length ≤ (bitEncode (n+k)).length+1 at h
    rw [← Nat.add_assoc]
    omega

private theorem code_list_bound (xs : List ℕ) (bound : ℕ)
    (sizes : ∀ x ∈ xs, (bitEncode x).length ≤ bound) :
    (bitEncode xs).length ≤ xs.length*(2*bound+1) := by
  induction xs with
  | nil => simp [code_nil]
  | cons x xs ih =>
    have h := sizes x List.mem_cons_self
    have ht := ih (fun y hy => sizes y (List.mem_cons_of_mem _ hy))
    simp only [code_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem tick_bound (p : (ℕ × List ℕ) × List Bool) (i : ℕ) (hi : i ≤ p.2.length) :
    (bitEncode (tick^[i] p.1)).length ≤
      (Polynomial.X*(4*Polynomial.X+1)+5*Polynomial.X+1 : Polynomial ℕ).eval (bitEncode p).length := by
  rcases p with ⟨⟨n,xs⟩,fuel⟩
  change i ≤ fuel.length at hi
  let N := (bitEncode ((n,xs),fuel)).length
  have hN : N = 2*(2*(bitEncode n).length+1+(bitEncode xs).length)+1+(bitEncode fuel).length := by
    change (delimit (delimit (bitEncode n) ++ bitEncode xs) ++ bitEncode fuel).length = _
    simp only [List.length_append, length_delimit]
  have hf := length_le_code fuel
  have hiN : i ≤ N := by omega
  have ha : (bitEncode (n+i)).length ≤ 2*N := by
    have h := nat_size_add n i
    omega
  have hall : ∀ v ∈ List.range' n i, (bitEncode v).length ≤ 2*N := by
    intro v hv
    have ⟨lower,upper⟩ := List.mem_range'_1.mp hv
    have h := nat_size_add n (v-n)
    rw [Nat.add_sub_cancel' lower] at h
    omega
  have hlen := code_list_bound (List.range' n i) (2*N) hall
  simp only [List.length_range'] at hlen
  rw [show 2*(2*N) = 4*N by omega] at hlen
  have hb := Nat.mul_le_mul_right (4*N+1) hiN
  rw [tick_iterate]
  change (delimit (bitEncode (n+i)) ++ bitEncode (xs ++ List.range' n i)).length ≤ _
  simp only [code_append, List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  change 2*(bitEncode (n+i)).length+1+((bitEncode xs).length+(bitEncode (List.range' n i)).length) ≤
    N*(4*N+1)+5*N+1
  omega

private theorem range_zero (i : ℕ) : List.range' 0 i = List.range i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.range'_1_concat, List.range_succ, ih, Nat.zero_add]

theorem isPolyTime_range_of_length : IsPolyTime (fun fuel : List Bool => List.range fuel.length) := by
  have loop := isPolyTime_iterate_bounded tick tick_time _ tick_bound
  have start : IsPolyTime (fun fuel : List Bool => (((0 : ℕ), ([] : List ℕ)),fuel)) :=
    isPolyTime_pair (isPolyTime_const (0,[])) isPolyTime_id
  have h := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd loop) start
  convert h using 1
  funext fuel
  change List.range fuel.length = ((tick^[fuel.length]) (0,[])).2
  rw [tick_iterate, List.nil_append, range_zero]

theorem isPolyTime_range_of_typed_length {α : Type} [BitstringEncoding α] (default : α) :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  have mask := OMA.R1ListMapTime.isPolyTime_map (fun _ : α => false) (isPolyTime_const false) default
  have result := isPolyTime_comp' isPolyTime_range_of_length mask
  simpa only [List.length_map] using result

end OMA.R1ListEnumerate

/- From R1ListFilterTime. -/

/- A polynomial-time list filter with a shared read-only parameter. -/

namespace OMA.R1ListFilterTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists

variable {α κ : Type} [BitstringEncoding α] [BitstringEncoding κ]

theorem code_filter_le (test : α → Bool) (xs : List α) :
    (bitEncode (xs.filter test)).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases yes : test x = true
    · simp only [yes, if_true, code_cons, List.length_append]
      exact Nat.add_le_add_left ih _
    · rw [if_neg yes, code_cons, List.length_append]
      omega

private theorem code_take_le (xs : List α) (i : ℕ) :
    (bitEncode (xs.take i)).length ≤ (bitEncode xs).length := by
  have h := code_append (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at h
  simp only [h, List.length_append]
  omega

def keep (test : κ × α → Bool) (p : (κ × List α) × α) : κ × List α :=
  if test (p.1.1,p.2) then (p.1.1,p.1.2++[p.2]) else p.1

private theorem fold_keep (test : κ × α → Bool) (k : κ) (base xs : List α) :
    xs.foldl (fun acc x => keep test (acc,x)) (k,base) =
      (k,base ++ xs.filter (fun x => test (k,x))) := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.filter_cons]
    by_cases h : test (k,x) = true
    · have hk : keep test ((k,base),x) = (k,base++[x]) := if_pos h
      rw [hk, ih, if_pos h, List.append_assoc, List.singleton_append]
    · have hk : keep test ((k,base),x) = (k,base) := if_neg h
      rw [hk, if_neg h]
      exact ih base

theorem isPolyTime_filterWith (test : κ × α → Bool) (time : IsPolyTime test) (default : α) :
    IsPolyTime (fun p : κ × List α => p.2.filter (fun x => test (p.1,x))) := by
  let D := (κ × List α) × α
  have orig : IsPolyTime (fun p : D => p.1) := isPolyTime_fst
  have key : IsPolyTime (fun p : D => p.1.1) := isPolyTime_comp' isPolyTime_fst orig
  have base : IsPolyTime (fun p : D => p.1.2) := isPolyTime_comp' isPolyTime_snd orig
  have one : IsPolyTime (fun p : D => [p.2]) := isPolyTime_comp' (isPolyTime_cons (α := α))
    (isPolyTime_pair isPolyTime_snd (isPolyTime_const []))
  have next : IsPolyTime (fun p : D => p.1.2++[p.2]) :=
    isPolyTime_comp' (isPolyTime_append (α := α)) (isPolyTime_pair base one)
  have choose := isPolyTime_comp' time (isPolyTime_pair key isPolyTime_snd)
  have step : IsPolyTime (keep test) := isPolyTime_ite choose (isPolyTime_pair key next) orig
  have fold := foldl_bound_from_prefix (keep test) step default Polynomial.X (by
    rintro ⟨⟨k,base⟩,xs⟩ i
    rw [fold_keep]
    change (delimit (bitEncode k) ++ bitEncode (base ++ (xs.take i).filter (fun x => test (k,x)))).length ≤
      Polynomial.X.eval (delimit (delimit (bitEncode k) ++ bitEncode base) ++ bitEncode xs).length
    have hl := (code_filter_le (fun x => test (k,x)) (xs.take i)).trans (code_take_le xs i)
    simp only [Polynomial.eval_X, code_append, List.length_append, length_delimit]
    omega)
  have start : IsPolyTime (fun p : κ × List α => ((p.1,([] : List α)),p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [])) isPolyTime_snd
  have run := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd fold) start
  convert run using 1
  funext p
  change _ = (List.foldl (fun acc x => keep test (acc,x)) (p.1,[]) p.2).2
  rw [fold_keep, List.nil_append]

end OMA.R1ListFilterTime

/- From R1ListLookupTime. -/

/- Polynomial-time typed list lookup, with numerical indices clipped to the input. -/

namespace OMA.R1ListLookupTime

open ComplexityTheory BitstringEncoding Function
open OMA.PolyTimeLib OMA.R1TypedLists OMA.R1RawEncodingMachine OMA.R1BoundedUnary

variable {α : Type} [BitstringEncoding α]

private theorem tailCode (xs : List α) : (bitEncode xs.tail).length ≤ (bitEncode xs).length := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change (bitEncode xs).length ≤ (delimit (bitEncode x) ++ bitEncode xs).length
    simp

private theorem tail_iterate (xs : List α) (i : ℕ) : (List.tail^[i]) xs = xs.drop i := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    cases xs <;> simp

theorem isPolyTime_drop (default : α) : IsPolyTime (fun p : ℕ × List α => p.2.drop p.1) := by
  have h := isPolyTime_comp' isPolyTime_snd (isPolyTime_headTail default)
  have tail : IsPolyTime (List.tail : List α → List α) := by
    convert h using 1
    funext xs
    cases xs <;> rfl
  have loop := isPolyTime_iterate _ tail 0 (by intro xs; simpa only [Nat.add_zero] using tailCode xs)
  have code : IsPolyTime (fun p : ℕ × List α => bitEncode p.2) :=
    isPolyTime_comp' (isPolyTime_encode (List α)) isPolyTime_snd
  have fuel := isPolyTime_comp' isPolyTime_writeUnary (isPolyTime_pair isPolyTime_fst code)
  have applied := isPolyTime_comp' loop (isPolyTime_pair isPolyTime_snd fuel)
  convert applied using 1
  funext p
  change p.2.drop p.1 = (List.tail^[(writeUnary (p.1,bitEncode p.2)).length]) p.2
  rw [tail_iterate, writeUnary, List.length_replicate]
  by_cases h : p.1 ≤ (bitEncode p.2).length
  · rw [min_eq_left h]
  · have e1 : p.2.drop p.1 = [] := List.drop_eq_nil_of_le ((length_le_code p.2).trans (by omega))
    have e2 : p.2.drop (min p.1 (bitEncode p.2).length) = [] :=
      List.drop_eq_nil_of_le (le_min ((length_le_code p.2).trans (by omega)) (length_le_code p.2))
    rw [e1,e2]

theorem isPolyTime_getD (default : α) :
    IsPolyTime (fun p : ℕ × List α => p.2[p.1]?.getD default) := by
  have h := isPolyTime_comp' isPolyTime_fst (isPolyTime_headTail default)
  have first : IsPolyTime (fun xs : List α => xs.head?.getD default) := by
    convert h using 1
    funext xs
    cases xs <;> rfl
  have result := isPolyTime_comp' first (isPolyTime_drop default)
  convert result using 1
  funext p
  simp [List.head?_eq_getElem?]

end OMA.R1ListLookupTime

/- From R1ListMapWithTime. -/

/- A polynomial-time map with one shared input parameter. -/

namespace OMA.R1ListMapWithTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists OMA.R1ListMapTime
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (eval_mono)

variable {α β κ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding κ]

def appendMapped (g : κ × α → β) (u : (κ × List β) × α) : κ × List β :=
  (u.1.1,u.1.2 ++ [g (u.1.1,u.2)])

private theorem fold_mapWith (g : κ × α → β) (key : κ) (out : List β) (xs : List α) :
    xs.foldl (fun acc a => appendMapped g (acc,a)) (key,out) = (key,out++xs.map (fun a => g (key,a))) := by
  induction xs generalizing out with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons]
    change xs.foldl (fun acc a => appendMapped g (acc,a)) (key,out++[g (key,a)]) = _
    rw [ih]
    simp only [List.append_assoc, List.singleton_append, List.map_cons]

private theorem stepTime (g : κ × α → β) (time : IsPolyTime g) : IsPolyTime (appendMapped g) := by
  have saved : IsPolyTime (fun p : (κ × List β) × α => p.1) := isPolyTime_fst
  have key := isPolyTime_comp' isPolyTime_fst saved
  have out := isPolyTime_comp' isPolyTime_snd saved
  have elem := isPolyTime_comp' time (isPolyTime_pair key isPolyTime_snd)
  have single := isPolyTime_comp' (isPolyTime_cons (α := β))
    (isPolyTime_pair elem (isPolyTime_const []))
  have more := isPolyTime_comp' (isPolyTime_append (α := β)) (isPolyTime_pair out single)
  exact isPolyTime_pair key more

theorem isPolyTime_mapWith (g : κ × α → β) (time : IsPolyTime g) (default : α) :
    IsPolyTime (fun p : κ × List α => p.2.map (fun a => g (p.1,a))) := by
  obtain ⟨r, hr⟩ := encoded_output_bound g time
  let q : Polynomial ℕ := r.comp (3*Polynomial.X+1)
  let bound : Polynomial ℕ := Polynomial.X + Polynomial.X*(2*q+1)
  have timed := foldl_bound_from_prefix (appendMapped g) (stepTime g time) default bound (by
    rintro ⟨⟨key,out⟩,xs⟩ i
    rw [fold_mapWith]
    let k := (bitEncode ((key,out),xs)).length
    have input : k = 2*(2*(bitEncode key).length+1+(bitEncode out).length)+1+(bitEncode xs).length := by
      change (delimit (delimit (bitEncode key) ++ bitEncode out) ++ bitEncode xs).length = _
      simp only [List.length_append, length_delimit]
    have values : ∀ a ∈ xs.take i, (bitEncode (g (key,a))).length ≤ r.eval (3*k+1) := by
      intro a ha
      have he := code_mem_le xs a (List.mem_of_mem_take ha)
      have size : (bitEncode (key,a)).length ≤ 3*k+1 := by
        change (delimit (bitEncode key) ++ bitEncode a).length ≤ _
        simp only [List.length_append, length_delimit]
        omega
      exact (hr (key,a)).trans (eval_mono _ size)
    have part := map_bound (fun a => g (key,a)) (r.eval (3*k+1)) (xs.take i) values
    have count := length_le_code xs
    have hk : (xs.take i).length ≤ k := by rw [List.length_take]; omega
    have most := part.trans (Nat.mul_le_mul_right (2*r.eval (3*k+1)+1) hk)
    change (delimit (bitEncode key) ++ bitEncode (out ++ (xs.take i).map (fun a => g (key,a)))).length ≤ bound.eval k
    simp only [code_append, List.length_append, length_delimit, bound, q, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    omega)
  have setup : IsPolyTime (fun p : κ × List α => ((p.1,([] : List β)),p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [])) isPolyTime_snd
  have run := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd timed) setup
  convert run using 1
  funext p
  change _ = (p.2.foldl (fun acc a => appendMapped g (acc,a)) (p.1,[])).2
  rw [fold_mapWith, List.nil_append]

end OMA.R1ListMapWithTime

/- From GapListTakeTime. -/

/- A prefix bounded by the input list, even when the requested length is binary. -/

namespace OMA.GapListTakeTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib

private theorem filter_range_lt (k n : ℕ) :
    (List.range n).filter (fun i => decide (i < k)) = List.range (min k n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < k
    · rw [Nat.min_eq_right (by omega : n ≤ k), Nat.min_eq_right (by omega : n+1 ≤ k),
        List.range_succ]
      simp [h]
    · rw [Nat.min_eq_left (by omega : k ≤ n), Nat.min_eq_left (by omega : k ≤ n+1)]
      simp [h]

private theorem take_as_lookup {α : Type} (default : α) (xs : List α) (k : ℕ) :
    ((List.range (min k xs.length)).map (fun i => xs[i]?.getD default)) = xs.take k := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.length_take] at hj
    have hxs : i < xs.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
    simp only [List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem?_eq_getElem hxs, Option.getD_some]

theorem isPolyTime_take {α : Type} [BitstringEncoding α] (default : α) :
    IsPolyTime (fun p : ℕ × List α => p.2.take p.1) := by
  let small : ℕ × ℕ → Bool := fun p => decide (p.2 < p.1)
  have swap : IsPolyTime (fun p : ℕ × ℕ => (p.2,p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have smallTime : IsPolyTime small := isPolyTime_comp' isPolyTime_natLt swap
  have range := isPolyTime_comp' (R1ListEnumerate.isPolyTime_range_of_typed_length default)
    (isPolyTime_snd (α := ℕ) (β := List α))
  have indices := isPolyTime_comp' (R1ListFilterTime.isPolyTime_filterWith small smallTime 0)
    (isPolyTime_pair isPolyTime_fst range)
  let read : List α × ℕ → α := fun p => p.1[p.2]?.getD default
  have readTime : IsPolyTime read :=
    isPolyTime_comp' (R1ListLookupTime.isPolyTime_getD default)
      (isPolyTime_pair isPolyTime_snd isPolyTime_fst)
  have composed := isPolyTime_comp' (R1ListMapWithTime.isPolyTime_mapWith read readTime 0)
    (isPolyTime_pair isPolyTime_snd indices)
  convert composed using 1
  funext p
  symm
  change ((List.range p.2.length).filter (fun i => decide (i < p.1))).map
    (fun i => p.2[i]?.getD default) = p.2.take p.1
  rw [filter_range_lt]
  exact take_as_lookup default p.2 p.1

end OMA.GapListTakeTime

/- From OMAReductions.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1. -/

/-
# Shared circuit wiring from lookup and insertion

A lookup circuit reads a truth table followed by an address. An insertion
wires a single-output circuit into the inputs and outputs of a multi-output
circuit, keeping all previous outputs. Repeated insertion computes all
sample labels and then evaluates the succinct consistency circuit.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1

/-- The selector tree needs at most three binary gates per internal vertex. -/
def H1 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  ∀ n : ℕ, 0 < n → ∃ c : Circuit, valid (2^n+n) c ∧ c.1.length ≤ 3*(2^n-1) ∧
    ∀ table addr : List Bool, table.length = 2^n → addr.length = n →
      run c (table ++ addr) = (table[addr.foldl (fun j b => 2*j + cond b 1 0) 0]?).getD false

/-- Insert a circuit with a static port list and retain all earlier outputs.
A left port selects an external input. A right port selects an earlier output. -/
def H2 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let validMulti := fun (n : ℕ) (g : MultiCircuit) =>
    (∀ output ∈ g.2, output < n + g.1.length) ∧ ∀ i (hi : i < g.1.length),
      let gate := g.1[i]
      gate.2.1 < n+i ∧ gate.2.2 < n+i
  let runMulti := fun (g : MultiCircuit) (table : List Bool) =>
    let wires := g.1.foldl (fun (w : List Bool) gate =>
      w ++ [gate.1 (w[gate.2.1]?.getD false) (w[gate.2.2]?.getD false)]) table
    g.2.map (fun j => wires[j]?.getD false)
  ∀ n : ℕ, ∀ g : MultiCircuit, validMulti n g →
    ∀ (ports : List (ℕ ⊕ ℕ)) (v : Circuit), valid ports.length v →
      (∀ i, Sum.inl i ∈ ports → i < n) →
      (∀ i, Sum.inr i ∈ ports → i < g.2.length) →
      ∃ joined : MultiCircuit, validMulti n joined ∧
        joined.1.length ≤ g.1.length + v.1.length ∧ joined.2.length = g.2.length + 1 ∧
        ∀ table : List Bool, table.length = n →
          runMulti joined table = runMulti g table ++ [run v (ports.map (fun port =>
            match port with
            | .inl i => table[i]?.getD false
            | .inr i => (runMulti g table)[i]?.getD false))]

private theorem nat_map_get (xs : List Bool) :
    (List.range xs.length).map (fun i => xs[i]?.getD false) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem?_eq_getElem hj]

private theorem nat_ofFn (n : ℕ) (f : ℕ → Bool) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1.H3 := by
  intro lookup insert n t hn ht g v hg hgLen hv
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let MultiCircuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × List ℕ
  let validMulti := fun (n : ℕ) (g : MultiCircuit) =>
    (∀ output ∈ g.2, output < n + g.1.length) ∧ ∀ i (hi : i < g.1.length),
      let gate := g.1[i]
      gate.2.1 < n+i ∧ gate.2.2 < n+i
  let runMulti := fun (g : MultiCircuit) (table : List Bool) =>
    let wires := g.1.foldl (fun (w : List Bool) gate =>
      w ++ [gate.1 (w[gate.2.1]?.getD false) (w[gate.2.2]?.getD false)]) table
    g.2.map (fun j => wires[j]?.getD false)
  let N := 2^n
  let addr := fun (g : MultiCircuit) (table : List Bool) (i : ℕ) =>
    List.ofFn (fun a : Fin n => (runMulti g table)[i*n+a.val]?.getD false)
  let label := fun (table : List Bool) (a : List Bool) =>
    (table[a.foldl (fun j b => 2*j + cond b 1 0) 0]?).getD false
  let labels := fun (table : List Bool) (j : ℕ) =>
    (List.range j).map (fun i => label table (addr g table i))
  let addrPorts := fun i : ℕ => (List.range n).map (fun p => (Sum.inr (i*n+p) : ℕ ⊕ ℕ))
  let portValues := fun (x out : List Bool) (ports : List (ℕ ⊕ ℕ)) =>
    ports.map (fun port => match port with
      | .inl i => x[i]?.getD false
      | .inr i => out[i]?.getD false)
  obtain ⟨mux, hMuxValid, hMuxSize, hMux⟩ := lookup n hn
  have readAddr (out extra x : List Bool) (i : ℕ) (hi : i < t) (hLen : out.length = t*n) :
      portValues x (out ++ extra) (addrPorts i) =
        List.ofFn (fun a : Fin n => out[i*n+a.val]?.getD false) := by
    have hIndex (p : ℕ) (hp : p < n) : i*n+p < out.length := by
      have := Nat.mul_le_mul_right n (show i+1 ≤ t by omega)
      rw [Nat.add_mul] at this
      omega
    apply List.ext_getElem
    · simp [portValues, addrPorts]
    · intro p hp hright
      have hp' : p < n := by simpa [portValues, addrPorts] using hp
      simp [portValues, addrPorts, List.getElem?_append_left (hIndex p hp')]
  have hBuild (j : ℕ) (hj : j ≤ t) :
      ∃ acc : MultiCircuit, validMulti N acc ∧
        acc.1.length ≤ g.1.length + j*(3*(N-1)) ∧
        acc.2.length = t*n+j ∧
        ∀ table : List Bool, table.length = N →
          runMulti acc table = runMulti g table ++ labels table j := by
    induction j with
    | zero =>
      exact ⟨g, hg, by simp, by simpa using hgLen, fun table _ => by simp [labels]⟩
    | succ j ih =>
      have hjt : j < t := by omega
      obtain ⟨acc, hAcc, hSize, hOutputs, hRun⟩ := ih (by omega)
      let ports := (List.range N).map (Sum.inl : ℕ → ℕ ⊕ ℕ) ++ addrPorts j
      have hPortLen : ports.length = N+n := by simp [ports, addrPorts]
      have hLeft (i : ℕ) (h : Sum.inl i ∈ ports) : i < N := by
        simp only [ports, addrPorts, List.mem_append, List.mem_map] at h
        rcases h with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
        · cases he
          exact List.mem_range.mp hk
        · contradiction
      have hRight (i : ℕ) (h : Sum.inr i ∈ ports) : i < acc.2.length := by
        simp only [ports, addrPorts, List.mem_append, List.mem_map] at h
        rcases h with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
        · contradiction
        · cases he
          have hk' := List.mem_range.mp hk
          have := Nat.mul_le_mul_right n (show j+1 ≤ t by omega)
          rw [Nat.add_mul] at this
          omega
      obtain ⟨next,hNext,hNextSize,hNextOutputs,hNextRun⟩ :=
        insert N acc hAcc ports mux (hPortLen.symm ▸ hMuxValid) hLeft hRight
      refine ⟨next,hNext,?_,by omega,?_⟩
      · have hx : (j+1)*(3*(N-1)) = j*(3*(N-1)) + 3*(N-1) := by simp [Nat.add_mul]
        rw [hx]
        have hCost := hNextSize.trans (Nat.add_le_add hSize hMuxSize)
        change next.1.length ≤ g.1.length + j*(3*(N-1)) + 3*(N-1) at hCost
        omega
      · intro table hTable
        have outLen : (runMulti g table).length = t*n := by simpa [runMulti] using hgLen
        have route : portValues table (runMulti acc table) ports = table ++ addr g table j := by
          rw [hRun table hTable]
          have addrRoute := readAddr (runMulti g table) (labels table j) table j hjt outLen
          have inputRoute : portValues table (runMulti g table ++ labels table j)
              ((List.range N).map (Sum.inl : ℕ → ℕ ⊕ ℕ)) = table := by
            simp only [portValues, List.map_map]
            rw [← hTable]
            exact nat_map_get table
          unfold ports
          change _ = _
          simp only [portValues, List.map_append] at inputRoute ⊢
          rw [inputRoute]
          exact congrArg (table ++ ·) addrRoute
        have outNext := hNextRun table hTable
        change runMulti next table = runMulti acc table ++ [run mux (portValues table (runMulti acc table) ports)] at outNext
        have hMuxOutput : run mux (table ++ addr g table j) = label table (addr g table j) :=
          hMux table (addr g table j) hTable (by simp [addr])
        rw [outNext, route, hRun table hTable, hMuxOutput]
        simp [labels, List.range_succ, List.append_assoc, label]
  obtain ⟨acc, hAcc, hCost, hAccLen, hAccRun⟩ := hBuild t (le_refl _)
  let finalPorts := (List.range t).flatMap (fun i =>
    addrPorts i ++ [Sum.inr (t*n+i)])
  have finalLen : finalPorts.length = t*(n+1) := by
    have h (is : List ℕ) :
        (is.flatMap (fun i => addrPorts i ++ [Sum.inr (t*n+i)])).length = is.length*(n+1) := by
      induction is with
      | nil => simp
      | cons i is ih => simp [addrPorts, Nat.succ_mul, Nat.add_assoc, Nat.add_comm]
    simpa [finalPorts] using h (List.range t)
  have finalLeft (i : ℕ) (h : Sum.inl i ∈ finalPorts) : i < N := by
    simp only [finalPorts, List.mem_flatMap, List.mem_append, List.mem_singleton,
      addrPorts, List.mem_map] at h
    rcases h with ⟨j, _, ⟨p, _, hp⟩ | hp⟩ <;> contradiction
  have finalRight (i : ℕ) (h : Sum.inr i ∈ finalPorts) : i < acc.2.length := by
    simp only [finalPorts, List.mem_flatMap, List.mem_append, List.mem_singleton,
      addrPorts, List.mem_map] at h
    rcases h with ⟨j, hj, ⟨p, hp, he⟩ | he⟩
    · cases he
      have hj' := List.mem_range.mp hj
      have hp' := List.mem_range.mp hp
      have := Nat.mul_le_mul_right n (show j+1 ≤ t by omega)
      rw [Nat.add_mul] at this
      omega
    · cases he
      have hj' := List.mem_range.mp hj
      omega
  obtain ⟨done,hDone,hDoneCost,hDoneLen,hDoneRun⟩ :=
    insert N acc hAcc finalPorts v (finalLen.symm ▸ hv) finalLeft finalRight
  have lastIn : acc.2.length < done.2.length := by omega
  let c : Circuit := (done.1, done.2[acc.2.length])
  refine ⟨c, ⟨hDone.1 _ (List.getElem_mem _), hDone.2⟩, ?_, ?_⟩
  · change done.1.length ≤ g.1.length + v.1.length + 3*t*(N-1)
    have h := hDoneCost.trans (Nat.add_le_add_right hCost v.1.length)
    calc
      _ ≤ g.1.length + t*(3*(N-1)) + v.1.length := h
      _ = _ := by ring
  · intro table hTable
    have outLen : (runMulti g table).length = t*n := by simpa [runMulti] using hgLen
    have accOutLen : (runMulti acc table).length = acc.2.length := by simp [runMulti]
    have composed (i : ℕ) (hi : i < t) :
        portValues table (runMulti acc table) (addrPorts i ++ [Sum.inr (t*n+i)]) =
          addr g table i ++ [label table (addr g table i)] := by
      rw [hAccRun table hTable]
      have ra := readAddr (runMulti g table) (labels table t) table i hi outLen
      have hLabel : (runMulti g table ++ labels table t)[t*n+i]?.getD false =
          label table (addr g table i) := by
        rw [List.getElem?_append_right (by omega : (runMulti g table).length ≤ t*n+i)]
        have hSub : t*n+i-(runMulti g table).length = i := by omega
        simp [hSub, labels, hi]
      have hAppend : portValues table (runMulti g table ++ labels table t)
          (addrPorts i ++ [Sum.inr (t*n+i)]) =
        portValues table (runMulti g table ++ labels table t) (addrPorts i) ++
          [(runMulti g table ++ labels table t)[t*n+i]?.getD false] := by
        simp [portValues]
      rw [hAppend, hLabel]
      exact congrArg (· ++ [label table (addr g table i)]) ra
    have payload : portValues table (runMulti acc table) finalPorts =
        ((List.range t).map (addr g table)).flatMap (fun a => a ++ [label table a]) := by
      dsimp only [portValues, finalPorts]
      rw [List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr
      intro i hi
      exact composed i (List.mem_range.mp hi)
    have hRun := hDoneRun table hTable
    change runMulti done table = runMulti acc table ++
      [run v (portValues table (runMulti acc table) finalPorts)] at hRun
    have hSelect : (runMulti done table)[acc.2.length]? = some (run c table) := by
      simp [runMulti, run, c, lastIn]
    rw [hRun, List.getElem?_append_right (by omega : (runMulti acc table).length ≤ acc.2.length)] at hSelect
    simp only [accOutLen, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hSelect
    change run c table = run v (((List.range t).map (addr g table)).flatMap (fun a => a ++ [label table a]))
    exact hSelect.symm.trans (congrArg (run v) payload)

end OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1

/- From GapLocalCompiler. -/

/- Compile bounded-arity Boolean functions by wiring constants into a lookup circuit. -/

namespace OMA.GapLocalCompiler

abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
abbrev Circuit := List Gate × ℕ
abbrev MultiCircuit := List Gate × List ℕ
abbrev Port := ℕ ⊕ ℕ

def gatesValid (n : ℕ) (gates : List Gate) : Prop :=
  ∀ i (hi : i < gates.length),
    let g := gates[i]
    g.2.1 < n+i ∧ g.2.2 < n+i

def valid (n : ℕ) (c : Circuit) : Prop :=
  c.2 < n + c.1.length ∧ gatesValid n c.1

def validMulti (n : ℕ) (g : MultiCircuit) : Prop :=
  (∀ output ∈ g.2, output < n + g.1.length) ∧ gatesValid n g.1

def runGates (gates : List Gate) (x : List Bool) : List Bool :=
  gates.foldl (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x

def run (c : Circuit) (x : List Bool) : Bool :=
  (runGates c.1 x)[c.2]?.getD false

def runMulti (g : MultiCircuit) (x : List Bool) : List Bool :=
  g.2.map (fun i => (runGates g.1 x)[i]?.getD false)

def readPort (x y : List Bool) : Port → Bool
  | .inl i => x[i]?.getD false
  | .inr i => y[i]?.getD false

def validPorts (n outputs : ℕ) (ports : List Port) : Prop :=
  (∀ i, Sum.inl i ∈ ports → i < n) ∧ (∀ i, Sum.inr i ∈ ports → i < outputs)

def rank (bits : List Bool) : ℕ := bits.foldl (fun j bit => 2*j + cond bit 1 0) 0

private theorem rank_snoc (bits : List Bool) (bit : Bool) :
    rank (bits ++ [bit]) = 2 * rank bits + cond bit 1 0 := by
  simp [rank, List.foldl_append]

theorem rank_lt (bits : List Bool) : rank bits < 2^bits.length := by
  induction bits using List.reverseRecOn with
  | nil => decide
  | append_singleton bits bit ih =>
    rw [rank_snoc, List.length_append, List.length_singleton, pow_succ]
    cases bit <;> simp <;> omega

theorem rank_inj {a b : List Bool} (hlen : a.length = b.length)
    (hrank : rank a = rank b) : a = b := by
  induction a using List.reverseRecOn generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | append_singleton a bit ih =>
    induction b using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton b bit' _ =>
      have hlen' : a.length = b.length := by simpa using hlen
      rw [rank_snoc, rank_snoc] at hrank
      have h : rank a = rank b ∧ bit = bit' := by
        cases bit <;> cases bit' <;> simp at hrank ⊢ <;> omega
      rw [ih hlen' h.1, h.2]

theorem truthTable (k : ℕ) (f : List Bool → Bool) :
    ∃ table : List Bool, table.length = 2^k ∧
      ∀ bits, bits.length = k → table[rank bits]?.getD false = f bits := by
  classical
  let lookup (i : Fin (2^k)) : Bool :=
    if h : ∃ bits : List Bool, bits.length = k ∧ rank bits = i.val then
      f (Classical.choose h)
    else false
  refine ⟨List.ofFn lookup, by simp, ?_⟩
  intro bits hlen
  have hlt : rank bits < 2^k := hlen ▸ rank_lt bits
  have h : ∃ xs : List Bool, xs.length = k ∧ rank xs = rank bits := ⟨bits, hlen, rfl⟩
  have ht : rank bits < (List.ofFn lookup).length := by simpa using hlt
  rw [List.getElem?_eq_getElem ht, Option.getD_some, List.getElem_ofFn]
  change (if h : ∃ xs : List Bool, xs.length = k ∧ rank xs = rank bits then
    f (Classical.choose h) else false) = f bits
  rw [dif_pos h]
  exact congrArg f (rank_inj ((Classical.choose_spec h).1.trans hlen.symm)
    (Classical.choose_spec h).2)

open OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1 (H1 H2)

theorem appendCircuit (insert : H2) {n : ℕ} {g : MultiCircuit} (hg : validMulti n g)
    {ports : List Port} (hp : validPorts n g.2.length ports)
    {v : Circuit} (hv : valid ports.length v) :
    ∃ joined : MultiCircuit, validMulti n joined ∧
      joined.1.length ≤ g.1.length + v.1.length ∧ joined.2.length = g.2.length + 1 ∧
      ∀ x : List Bool, x.length = n →
        runMulti joined x = runMulti g x ++ [run v (ports.map (readPort x (runMulti g x)))] := by
  exact insert n g hg ports v hv hp.1 hp.2

theorem appendBooleanFunction (lookup : H1) (insert : H2)
    {n : ℕ} {g : MultiCircuit} (hg : validMulti n g) (hslots : 2 ≤ g.2.length)
    (hconstants : ∀ x, x.length = n → (runMulti g x)[0]?.getD false = false ∧
      (runMulti g x)[1]?.getD false = true)
    {args : List Port} (hargs : validPorts n g.2.length args) (f : List Bool → Bool) :
    ∃ joined : MultiCircuit, validMulti n joined ∧
      joined.1.length ≤ g.1.length + 3*(2^(args.length+1)-1) ∧
      joined.2.length = g.2.length + 1 ∧
      ∀ x : List Bool, x.length = n →
        runMulti joined x = runMulti g x ++ [f (args.map (readPort x (runMulti g x)))] := by
  have hlookup : ∀ k : ℕ, 0 < k → ∃ v : Circuit, valid (2^k+k) v ∧
      v.1.length ≤ 3*(2^k-1) ∧
      ∀ table addr : List Bool, table.length = 2^k → addr.length = k →
        run v (table ++ addr) = table[rank addr]?.getD false := lookup
  let k := args.length + 1
  obtain ⟨v, hv, hvsize, hvresult⟩ := hlookup k (by dsimp [k]; omega)
  obtain ⟨table, tableLength, tableResult⟩ := truthTable k (fun bits => f bits.tail)
  let constPort : Bool → Port := fun b => .inr (cond b 1 0)
  let ports := table.map constPort ++ Sum.inr 0 :: args
  have pLen : ports.length = 2^k+k := by simp [ports, tableLength, k]
  have vp : validPorts n g.2.length ports := by
    constructor
    · intro i hi
      simp only [ports, List.mem_append, List.mem_map, List.mem_cons] at hi
      rcases hi with ⟨b, _, hb⟩ | hb | h
      · simp [constPort] at hb
      · cases hb
      · exact hargs.1 i h
    · intro i hi
      simp only [ports, List.mem_append, List.mem_map, List.mem_cons] at hi
      rcases hi with ⟨b, _, hb⟩ | hb | h
      · cases b <;> simp [constPort] at hb <;> omega
      · cases hb; omega
      · exact hargs.2 i h
  obtain ⟨joined, hj, hjSize, hjSlots, hjResult⟩ :=
    appendCircuit insert hg vp (pLen.symm ▸ hv)
  refine ⟨joined, hj, hjSize.trans (Nat.add_le_add_left hvsize _), hjSlots, ?_⟩
  intro x hx
  have hc := hconstants x hx
  have data : (table.map constPort).map (readPort x (runMulti g x)) = table := by
    calc
      _ = table.map id := by
        rw [List.map_map]
        apply List.map_congr_left
        intro b _
        cases b <;> simp [constPort, readPort, hc.1, hc.2]
      _ = table := List.map_id table
  let addr := false :: args.map (readPort x (runMulti g x))
  have haddr : addr.length = k := by simp [addr, k]
  have hports : ports.map (readPort x (runMulti g x)) = table ++ addr := by
    simp [ports, data, addr, readPort, hc.1]
  rw [hjResult x hx, hports, hvresult table addr tableLength haddr, tableResult addr haddr]
  rfl

theorem length_runMulti (g : MultiCircuit) (x : List Bool) :
    (runMulti g x).length = g.2.length := by simp [runMulti]

private theorem readPort_append {n o : ℕ} {ports : List Port} (hp : validPorts n o ports)
    {x old extra : List Bool} (hold : old.length = o) :
    ports.map (readPort x (old ++ extra)) = ports.map (readPort x old) := by
  apply List.map_congr_left
  intro p hp'
  cases p with
  | inl _ => rfl
  | inr j =>
    change (old ++ extra)[j]?.getD false = old[j]?.getD false
    rw [List.getElem?_append_left (by rw [hold]; exact hp.2 j hp')]

abbrev Spec := List Port × (List Bool → Bool)

theorem appendBatch (lookup : H1) (insert : H2) (n k : ℕ) (specs : List Spec)
    (g : MultiCircuit) (hg : validMulti n g) (hslots : 2 ≤ g.2.length)
    (hconstants : ∀ x, x.length = n → (runMulti g x)[0]?.getD false = false ∧
      (runMulti g x)[1]?.getD false = true)
    (hspecs : ∀ spec ∈ specs, spec.1.length ≤ k ∧ validPorts n g.2.length spec.1) :
    ∃ joined : MultiCircuit, validMulti n joined ∧
      joined.1.length ≤ g.1.length + specs.length * (3*(2^(k+1)-1)) ∧
      joined.2.length = g.2.length + specs.length ∧
      ∀ x : List Bool, x.length = n → runMulti joined x = runMulti g x ++
        specs.map (fun spec => spec.2 (spec.1.map (readPort x (runMulti g x)))) := by
  induction specs generalizing g with
  | nil => exact ⟨g, hg, by simp, by simp, by simp⟩
  | cons spec specs ih =>
    obtain ⟨headArity, headPorts⟩ := hspecs spec (by simp)
    obtain ⟨mid, hv, hsize, hout, heval⟩ :=
      appendBooleanFunction lookup insert hg hslots hconstants headPorts spec.2
    have hmidSlots : 2 ≤ mid.2.length := by omega
    have hmidConstants : ∀ x, x.length = n → (runMulti mid x)[0]?.getD false = false ∧
        (runMulti mid x)[1]?.getD false = true := by
      intro x hx
      have hlen := length_runMulti g x
      rw [heval x hx, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact hconstants x hx
    have tailSpecs : ∀ s ∈ specs, s.1.length ≤ k ∧ validPorts n mid.2.length s.1 := by
      intro s hs
      obtain ⟨hcost, hin, hout'⟩ := hspecs s (List.mem_cons_of_mem _ hs)
      exact ⟨hcost, hin, fun i hi => by have := hout' i hi; omega⟩
    obtain ⟨out, hvalid, hgate, houtput, hrun⟩ := ih mid hv hmidSlots hmidConstants tailSpecs
    refine ⟨out, hvalid, ?_, by simp; omega, ?_⟩
    · have hcost : 3*(2^(spec.1.length+1)-1) ≤ 3*(2^(k+1)-1) := by
        have hpow : 2^(spec.1.length+1) ≤ 2^(k+1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · intro x hx
      rw [hrun x hx, heval x hx]
      have hmap : specs.map (fun s => s.2 (s.1.map (readPort x
          (runMulti g x ++ [spec.2 (spec.1.map (readPort x (runMulti g x)))])))) =
          specs.map (fun s => s.2 (s.1.map (readPort x (runMulti g x)))) := by
        apply List.map_congr_left
        intro s hs
        rw [readPort_append (hspecs s (List.mem_cons_of_mem _ hs)).2 (length_runMulti g x)]
      rw [hmap, List.map_cons, List.append_assoc, List.singleton_append]

end OMA.GapLocalCompiler

/- From GapConsistencyLanguage. -/

/- The framed sample-consistency language has an unambiguous meaning. -/

namespace OMA.GapConsistencyLanguage

open ComplexityTheory OMA.GapLocalCompiler

abbrev Sample := List Bool × Bool

def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

def header (n s t : ℕ) : List Bool := unary n ++ unary s ++ unary t

def payload (samples : List Sample) : List Bool :=
  samples.flatMap (fun p => p.1 ++ [p.2])

def frame (n s t : ℕ) (samples : List Sample) : List Bool := header n s t ++ payload samples

def shape (n t : ℕ) (samples : List Sample) : Prop :=
  samples.length = t ∧ ∀ x ∈ samples, x.1.length = n

def consistent (n s : ℕ) (samples : List Sample) : Prop :=
  ∃ c : Circuit, valid n c ∧ c.1.length ≤ s ∧ ∀ p ∈ samples, run c p.1 = p.2

theorem header_length (n s t : ℕ) : (header n s t).length = n+s+t+3 := by
  simp [header, unary]
  omega

theorem payload_length (n t : ℕ) (samples : List Sample) (h : shape n t samples) :
    (payload samples).length = t*(n+1) := by
  rw [← h.1]
  have hs := h.2
  clear h t
  induction samples with
  | nil => simp [payload]
  | cons p ps ih =>
    have hp := hs p (by simp)
    have ht (q : Sample) (hq : q ∈ ps) : q.1.length = n := hs q (List.mem_cons_of_mem _ hq)
    change ((p.1 ++ [p.2]) ++ payload ps).length = (ps.length+1)*(n+1)
    rw [List.length_append, List.length_append, List.length_singleton, hp, ih ht,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem frame_length (n s t : ℕ) (samples : List Sample) (h : shape n t samples) :
    (frame n s t samples).length = n+s+t+3+t*(n+1) := by
  simp [frame, header_length, payload_length n t samples h]

private theorem unary_append_injective {n m : ℕ} {xs ys : List Bool}
    (e : unary n ++ xs = unary m ++ ys) : n = m ∧ xs = ys := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl, by simpa [unary] using e⟩
    | succ m => simp [unary, List.replicate_succ] at e
  | succ n ih =>
    cases m with
    | zero => simp [unary, List.replicate_succ] at e
    | succ m =>
      have es : unary n ++ xs = unary m ++ ys := by
        simpa [unary, List.replicate_succ] using e
      obtain ⟨h1, h2⟩ := ih es
      exact ⟨congrArg Nat.succ h1, h2⟩

private theorem payload_injective {n : ℕ} {xs ys : List Sample}
    (hx : ∀ x ∈ xs, x.1.length = n) (hy : ∀ y ∈ ys, y.1.length = n)
    (h : payload xs = payload ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons q qs =>
      have hd := congrArg List.length h
      simp [payload] at hd
  | cons p ps ih =>
    cases ys with
    | nil =>
      have hd := congrArg List.length h
      simp [payload] at hd
    | cons q qs =>
      have hlen := (hx p (by simp)).trans (hy q (by simp)).symm
      change (p.1 ++ [p.2]) ++ payload ps = (q.1 ++ [q.2]) ++ payload qs at h
      obtain ⟨hhead, htail⟩ := List.append_inj h (by simp [hlen])
      obtain ⟨hbits, hlabel⟩ := List.append_inj hhead hlen
      have hpq : p = q := Prod.ext hbits (by simpa using hlabel)
      have hs := ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun a ha => hy a (List.mem_cons_of_mem _ ha)) htail
      rw [hpq, hs]

theorem frame_injective {n s t n' s' t' : ℕ} {xs ys : List Sample}
    (hx : shape n t xs) (hy : shape n' t' ys)
    (h : frame n s t xs = frame n' s' t' ys) : n = n' ∧ s = s' ∧ t = t' ∧ xs = ys := by
  simp only [frame, header, List.append_assoc] at h
  obtain ⟨hn, restN⟩ := unary_append_injective h
  obtain ⟨hs, restS⟩ := unary_append_injective restN
  obtain ⟨ht, restT⟩ := unary_append_injective restS
  subst n'
  subst s'
  subst t'
  exact ⟨rfl, rfl, rfl, payload_injective hx.2 hy.2 restT⟩

noncomputable def language : DecisionProblem := by
  classical
  exact fun x => decide (∃ n s t : ℕ, 0 < n ∧ 0 < t ∧ ∃ samples : List Sample,
    shape n t samples ∧ frame n s t samples = x ∧ consistent n s samples)

theorem language_exact (n s t : ℕ) (hn : 0 < n) (ht : 0 < t) (samples : List Sample)
    (h : shape n t samples) : language (frame n s t samples) = true ↔ consistent n s samples := by
  simp only [language, decide_eq_true_eq]
  constructor
  · rintro ⟨n', s', t', _, _, samples', hs', he, hc⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := frame_injective hs' h he
    exact hc
  · exact fun hc => ⟨n, s, t, hn, ht, samples, h, rfl, hc⟩

end OMA.GapConsistencyLanguage

/- From GapSampleParser. -/

/- Executable parsing of framed sample-consistency instances. -/

namespace GapSampleParser

open OMA.GapConsistencyLanguage
open GapWitnessEncoding (readUnary)

/-- Read a fixed-width sample and its label, retaining the remaining bits. -/
def readSample (n : ℕ) (bits : List Bool) : Option (Sample × List Bool) :=
  match bits.drop n with
  | [] => none
  | label :: rest => some ((bits.take n, label), rest)

theorem readSample_exact (n : ℕ) (bits : List Bool) (sample : Sample) (rest : List Bool) :
    readSample n bits = some (sample, rest) ↔
      sample.1.length = n ∧ bits = (sample.1 ++ [sample.2]) ++ rest := by
  rcases sample with ⟨sample, label⟩
  constructor
  · intro parsed
    cases h : bits.drop n with
    | nil => simp [readSample, h] at parsed
    | cons bit tail =>
      have eq : ((bits.take n, bit), tail) = ((sample, label), rest) :=
        Option.some.inj (by simpa only [readSample, h] using parsed)
      cases eq
      have lengthDrop := congrArg List.length h
      simp only [List.length_drop, List.length_cons] at lengthDrop
      refine ⟨by rw [List.length_take, Nat.min_eq_left (by omega)], ?_⟩
      have split := List.take_append_drop n bits
      rw [h] at split
      simpa only [List.append_assoc, List.singleton_append] using split.symm
  · rintro ⟨width, rfl⟩
    rw [List.append_assoc]
    change (match (sample ++ (label :: rest)).drop n with
      | [] => none
      | b :: bs => some (((sample ++ (label :: rest)).take n, b), bs)) = _
    rw [List.drop_left' width, List.take_left' width]

/-- Reject missing records and reject trailing bits. -/
def readSamples (n : ℕ) : ℕ → List Bool → Option (List Sample)
  | 0, [] => some []
  | 0, _ :: _ => none
  | t+1, bits =>
    (readSample n bits).bind (fun p =>
      (readSamples n t p.2).map (fun rest => p.1 :: rest))

theorem readSamples_exact (n t : ℕ) (bits : List Bool) (samples : List Sample) :
    readSamples n t bits = some samples ↔ shape n t samples ∧ bits = payload samples := by
  induction t generalizing bits samples with
  | zero =>
    cases bits <;> cases samples <;> simp [readSamples, shape, payload]
  | succ t ih =>
    constructor
    · intro parsed
      have hBind : (readSample n bits).bind
          (fun p => (readSamples n t p.2).map (fun rest => p.1 :: rest)) = some samples := by
        simpa only [readSamples] using parsed
      obtain ⟨⟨sample, rest⟩, hSample, hTail⟩ := Option.bind_eq_some_iff.mp hBind
      obtain ⟨hWidth, hBits⟩ := (readSample_exact n bits sample rest).mp hSample
      cases hRead : readSamples n t rest with
      | none => simp [hRead] at hTail
      | some tail =>
        have hs : sample :: tail = samples := Option.some.inj (by simpa [hRead] using hTail)
        subst samples
        obtain ⟨⟨count, widths⟩, hRest⟩ := (ih rest tail).mp hRead
        refine ⟨⟨by simp [count], ?_⟩, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hWidth
          · exact widths p hp
        · change bits = (sample.1 ++ [sample.2]) ++ payload tail
          rw [hBits, hRest]
    · rintro ⟨⟨count, widths⟩, rfl⟩
      cases samples with
      | nil => simp at count
      | cons sample tail =>
        have hWidth := widths sample (by simp)
        have hShape : shape n t tail :=
          ⟨by simpa using count, fun a ha => widths a (List.mem_cons_of_mem _ ha)⟩
        have hHead := (readSample_exact n (payload (sample :: tail)) sample (payload tail)).mpr
          ⟨hWidth, rfl⟩
        have hTail := (ih (payload tail) tail).mpr ⟨hShape, rfl⟩
        simp [readSamples, hHead, hTail]

/-- Successful unary decoding determines all consumed bits. -/
theorem readUnary_exact (bits : List Bool) (n : ℕ) (rest : List Bool) :
    readUnary bits = some (n, rest) ↔ bits = unary n ++ rest := by
  constructor
  · intro parsed
    induction bits generalizing n rest with
    | nil => simp [readUnary] at parsed
    | cons b bits ih =>
      cases b with
      | false =>
        have same : (0, bits) = (n, rest) := Option.some.inj (by simpa only [readUnary] using parsed)
        cases same
        rfl
      | true =>
        cases hr : readUnary bits with
        | none => simp [readUnary, hr] at parsed
        | some data =>
          rcases data with ⟨count, tail⟩
          have same : (count+1, tail) = (n, rest) := Option.some.inj (by
            simpa only [readUnary, hr, Option.map_some] using parsed)
          have hBits := ih count tail hr
          cases same
          rw [hBits]
          simp [unary, List.replicate_succ]
  · rintro rfl
    exact GapWitnessEncoding.readUnary_unary n rest

/-- Decode the unary header and require positive arity and sample count. -/
def parseFrame (bits : List Bool) : Option (ℕ × ℕ × ℕ × List Sample) :=
  (readUnary bits).bind (fun first =>
    (readUnary first.2).bind (fun second =>
      (readUnary second.2).bind (fun third =>
        if 0 < first.1 ∧ 0 < third.1 then
          (readSamples first.1 third.1 third.2).map
            (fun samples => (first.1, second.1, third.1, samples))
        else none)))

theorem parseFrame_exact (bits : List Bool) (n s t : ℕ) (samples : List Sample) :
    parseFrame bits = some (n, s, t, samples) ↔
      0 < n ∧ 0 < t ∧ shape n t samples ∧ bits = frame n s t samples := by
  constructor
  · intro parsed
    unfold parseFrame at parsed
    obtain ⟨⟨n', a⟩, hn, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    dsimp only at parsed
    obtain ⟨⟨s', b⟩, hs, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    dsimp only at parsed
    obtain ⟨⟨t', rest⟩, ht, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    dsimp only at parsed
    split at parsed
    · rename_i positive
      cases hSamples : readSamples n' t' rest with
      | none => simp [hSamples] at parsed
      | some found =>
        have same : (n', s', t', found) = (n,s,t,samples) :=
          Option.some.inj (by simpa only [hSamples, Option.map_some] using parsed)
        cases same
        have hn' := (readUnary_exact bits _ _).mp hn
        have hs' := (readUnary_exact a _ _).mp hs
        have ht' := (readUnary_exact b _ _).mp ht
        obtain ⟨wellShaped, hPayload⟩ := (readSamples_exact _ _ _ _).mp hSamples
        refine ⟨positive.1, positive.2, wellShaped, ?_⟩
        rw [hn', hs', ht', hPayload]
        simp [frame, header, List.append_assoc]
    · contradiction
  · rintro ⟨hn, ht, wellShaped, rfl⟩
    have payloadParsed := (readSamples_exact n t (payload samples) samples).mpr ⟨wellShaped, rfl⟩
    simp only [parseFrame, frame, header, List.append_assoc]
    change (readUnary (GapWitnessEncoding.unary n ++ (GapWitnessEncoding.unary s ++
       (GapWitnessEncoding.unary t ++ payload samples)))).bind _ = _
    simp [GapWitnessEncoding.readUnary_unary, hn, ht, payloadParsed]

end GapSampleParser

/- From GapExecutableCircuit. -/

/- Executable checks for the exact fan-in-two sample-consistency relation. -/

namespace OMA.GapExecutableCircuit

open OMA.GapLocalCompiler OMA.GapConsistencyLanguage

def validFrom : ℕ → List Gate → Bool
  | _, [] => true
  | live, g :: rest => decide (g.2.1 < live) && decide (g.2.2 < live) && validFrom (live+1) rest

theorem validFrom_exact (live : ℕ) (gates : List Gate) :
    validFrom live gates = true ↔ gatesValid live gates := by
  induction gates generalizing live with
  | nil => simp [validFrom, gatesValid]
  | cons g gs ih =>
    simp only [validFrom, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨⟨left, right⟩, tail⟩ i hi
      cases i with
      | zero => simpa using And.intro left right
      | succ i =>
        have h : i < gs.length := by simpa using hi
        change gs[i].2.1 < live+i.succ ∧ gs[i].2.2 < live+i.succ
        rw [show live+i.succ = live+1+i by omega]
        exact tail i h
    · intro all
      have first := all 0 (by simp)
      refine ⟨by simpa using first, ?_⟩
      intro i hi
      have h := all i.succ (by simpa using hi)
      change gs[i].2.1 < live+i.succ ∧ gs[i].2.2 < live+i.succ at h
      rwa [show live+i.succ = live+1+i by omega] at h

def wellFormed (n limit : ℕ) (c : Circuit) : Bool :=
  decide (c.1.length ≤ limit) && decide (c.2 < n+c.1.length) && validFrom n c.1

theorem wellFormed_exact (n limit : ℕ) (c : Circuit) :
    wellFormed n limit c = true ↔ valid n c ∧ c.1.length ≤ limit := by
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq, validFrom_exact, valid]
  tauto

def labeledSamples (c : Circuit) (samples : List Sample) : Bool :=
  samples.all (fun p => run c p.1 == p.2)

theorem labeledSamples_exact (c : Circuit) (samples : List Sample) :
    labeledSamples c samples = true ↔ ∀ p ∈ samples, run c p.1 = p.2 := by
  simp [labeledSamples, List.all_eq_true]

def checkWitness (n limit : ℕ) (samples : List Sample) (w : List Bool) : Bool :=
  match GapWitnessEncoding.decode w with
  | none => false
  | some c => wellFormed n limit c && labeledSamples c samples

theorem checkWitness_exact (n limit : ℕ) (samples : List Sample) (w : List Bool) :
    checkWitness n limit samples w = true ↔
      ∃ c : Circuit, GapWitnessEncoding.decode w = some c ∧ valid n c ∧
        c.1.length ≤ limit ∧ ∀ p ∈ samples, run c p.1 = p.2 := by
  cases h : GapWitnessEncoding.decode w with
  | none => simp [checkWitness, h]
  | some c =>
    simp only [checkWitness, h, Bool.and_eq_true, wellFormed_exact, labeledSamples_exact,
      Option.some.injEq, and_assoc]
    exact ⟨fun hc => ⟨c, rfl, hc⟩, by rintro ⟨_, rfl, hc⟩; exact hc⟩

end OMA.GapExecutableCircuit

/- From GapInsertionProof. -/

/- Local circuit-insertion lemmas. -/

namespace GapInsertion

abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ

def evalGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]

def rename (f : ℕ → ℕ) (g : Gate) : Gate :=
  (g.1, f g.2.1, f g.2.2)

theorem evalGate_length (w : List Bool) (g : Gate) :
    (evalGate w g).length = w.length + 1 := by simp [evalGate]

theorem evalGate_preserves (w : List Bool) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (evalGate w g)[i]?.getD false = w[i]?.getD false := by
  simp [evalGate, List.getElem?_append_left hi]

theorem evalGate_last (w : List Bool) (g : Gate) :
    (evalGate w g)[w.length]?.getD false =
      g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false) := by
  simp [evalGate]

theorem evalFold_length (gates : List Gate) (w : List Bool) :
    (gates.foldl evalGate w).length = w.length + gates.length := by
  induction gates generalizing w with
  | nil => simp
  | cons gate rest ih => simp only [List.foldl_cons, ih, evalGate_length, List.length_cons]; omega

/-- A relabeled gate preserves all existing wires and computes the same new bit,
provided its two input ports were already related. -/
theorem evalGate_rename (a b : List Bool) (g : Gate) (f : ℕ → ℕ)
    (h : ∀ i < b.length, f i < a.length ∧ a[f i]?.getD false = b[i]?.getD false)
    (hleft : g.2.1 < b.length) (hright : g.2.2 < b.length)
    (hnext : f b.length = a.length) :
    ∀ i < (evalGate b g).length,
      f i < (evalGate a (rename f g)).length ∧
        (evalGate a (rename f g))[f i]?.getD false = (evalGate b g)[i]?.getD false := by
  intro i hi
  rw [evalGate_length] at hi
  by_cases old : i < b.length
  · obtain ⟨bound, eq⟩ := h i old
    refine ⟨by rw [evalGate_length]; omega, ?_⟩
    rw [evalGate_preserves _ _ _ bound, evalGate_preserves _ _ _ old, eq]
  · have last : i = b.length := by omega
    subst i
    rw [hnext, evalGate_length, evalGate_last, evalGate_last]
    refine ⟨by omega, ?_⟩
    simp only [rename]
    rw [(h _ hleft).2, (h _ hright).2]

/-- The invariant is propagated through every gate in a topological list. -/
theorem evalFold_rename (gates : List Gate) (a b : List Bool) (f : ℕ → ℕ)
    (m base : ℕ) (hbase : b.length ≥ m) (hwidth : a.length = base + (b.length-m))
    (haf : ∀ i, m ≤ i → f i = base + (i-m))
    (hrel : ∀ i < b.length, f i < a.length ∧ a[f i]?.getD false = b[i]?.getD false)
    (hgate : ∀ j (hj : j < gates.length),
      let g := gates[j]; g.2.1 < b.length+j ∧ g.2.2 < b.length+j) :
    ∀ i < (gates.foldl evalGate b).length,
      f i < ((gates.map (rename f)).foldl evalGate a).length ∧
      ((gates.map (rename f)).foldl evalGate a)[f i]?.getD false =
        (gates.foldl evalGate b)[i]?.getD false := by
  induction gates generalizing a b with
  | nil => simpa using hrel
  | cons gate rest ih =>
    have first := hgate 0 (by simp)
    have hl : gate.2.1 < b.length := by simpa using first.1
    have hr : gate.2.2 < b.length := by simpa using first.2
    have next : f b.length = a.length := (haf b.length hbase).trans hwidth.symm
    have newrel := evalGate_rename a b gate f hrel hl hr next
    have newbase : m ≤ (evalGate b gate).length := by rw [evalGate_length]; omega
    have newwidth : (evalGate a (rename f gate)).length =
        base + ((evalGate b gate).length-m) := by
      simp only [evalGate_length]; omega
    have restgate : ∀ j (hj : j < rest.length),
        let g := rest[j]; g.2.1 < (evalGate b gate).length+j ∧
          g.2.2 < (evalGate b gate).length+j := by
      intro j hj
      have hg := hgate (j+1) (by simp; omega)
      simpa [evalGate_length, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hg
    simpa only [List.map_cons, List.foldl_cons] using
      ih (evalGate a (rename f gate)) (evalGate b gate) newbase newwidth newrel restgate

theorem rename_index_bound (m base s i : ℕ) (f : ℕ → ℕ)
    (ports : ∀ i < m, f i < base)
    (internal : ∀ i, m ≤ i → f i = base + (i-m))
    (hi : i < m+s) : f i < base+s := by
  by_cases h : i < m
  · have := ports i h; omega
  · rw [internal i (by omega)]; omega

theorem rename_gates_valid (gates : List Gate) (m base : ℕ) (f : ℕ → ℕ)
    (ports : ∀ i < m, f i < base)
    (internal : ∀ i, m ≤ i → f i = base + (i-m))
    (valid : ∀ i (hi : i < gates.length),
      let g := gates[i]; g.2.1 < m+i ∧ g.2.2 < m+i) :
    ∀ i (hi : i < (gates.map (rename f)).length),
      let g := (gates.map (rename f))[i]
      g.2.1 < base+i ∧ g.2.2 < base+i := by
  intro i hi
  have hg := valid i (by simpa using hi)
  simp only [List.getElem_map, rename]
  exact ⟨rename_index_bound m base i _ f ports internal hg.1,
    rename_index_bound m base i _ f ports internal hg.2⟩

theorem fold_preserves (gates : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gates.foldl evalGate w)[i]?.getD false = w[i]?.getD false := by
  induction gates generalizing w with
  | nil => rfl
  | cons gate rest ih =>
    rw [List.foldl_cons, ih (evalGate w gate) (by simp [evalGate_length]; omega),
      evalGate_preserves _ _ _ hi]

theorem solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1.H2 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H3_R1.H2
  dsimp only
  intro n g hg ports v hv left right
  let m := ports.length
  let base := n + g.1.length
  let f : ℕ → ℕ := fun i => if i < m then
    match ports[i]? with
    | some (.inl j) => j
    | some (.inr j) => (g.2[j]?).getD 0
    | none => 0
    else base + (i-m)
  have internal : ∀ i, m ≤ i → f i = base+(i-m) := by
    intro i hi; simp [f, Nat.not_lt.mpr hi]
  have portbound : ∀ i < m, f i < base := by
    intro i hi
    have hp : i < ports.length := hi
    have hm : ports[i] ∈ ports := List.getElem_mem _
    cases hpv : ports[i] with
    | inl j =>
      have h := left j (hpv ▸ hm)
      simp only [f, hi, ↓reduceIte, List.getElem?_eq_getElem hp, hpv, Option.getD_some]
      dsimp [base]; omega
    | inr j =>
      have h := right j (hpv ▸ hm)
      have hm' : g.2[j] ∈ g.2 := List.getElem_mem _
      have ho := hg.1 _ hm'
      simp only [f, hi, ↓reduceIte, List.getElem?_eq_getElem hp, hpv, Option.getD_some,
        List.getElem?_eq_getElem h]
      exact ho
  let gates := v.1.map (rename f)
  let joined := (g.1 ++ gates, g.2 ++ [f v.2])
  have vgate := hv.2
  have vren := rename_gates_valid v.1 m base f portbound internal vgate
  have outBound : f v.2 < base+v.1.length :=
    rename_index_bound m base v.1.length v.2 f portbound internal hv.1
  refine ⟨joined, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i hi
      simp only [joined, List.mem_append, List.mem_singleton] at hi
      rcases hi with old | rfl
      · have := hg.1 i old
        simp only [joined, List.length_append, gates, List.length_map]
        omega
      · simp only [joined, List.length_append, gates, List.length_map]
        dsimp [base] at outBound
        omega
    · intro i hi
      simp only [joined, List.length_append] at hi
      by_cases h : i < g.1.length
      · have hold := hg.2 i h
        simp only [joined, List.getElem_append_left h]
        exact hold
      · have index : i-g.1.length < gates.length := by omega
        have hv' := vren (i-g.1.length) (by simpa [gates] using index)
        simp only [joined, List.getElem_append_right (Nat.le_of_not_gt h)]
        dsimp [gates] at *
        dsimp [base] at hv'
        have heq : g.1.length + (i-g.1.length) = i := Nat.add_sub_of_le (Nat.le_of_not_gt h)
        omega
  · simp [joined, gates]
  · simp [joined]
  · intro table htable
    let old := g.1.foldl evalGate table
    let values := ports.map (fun port => match port with
      | .inl i => table[i]?.getD false
      | .inr i => (g.2.map fun j => old[j]?.getD false)[i]?.getD false)
    have oldlen : old.length = base := by simp [old, evalFold_length, htable, base]
    have valuelen : values.length = m := by simp [values, m]
    have portrel : ∀ i < values.length,
        f i < old.length ∧ old[f i]?.getD false = values[i]?.getD false := by
      intro i hi
      have hp : i < ports.length := by simpa [valuelen, m] using hi
      have hm : ports[i] ∈ ports := List.getElem_mem _
      refine ⟨by rw [oldlen]; exact portbound i hp, ?_⟩
      cases hpv : ports[i] with
      | inl j =>
        have hj := left j (hpv ▸ hm)
        have hold : old[j]?.getD false = table[j]?.getD false :=
          fold_preserves g.1 table j (by omega)
        simp [f, m, hp, hpv, values, old, hold]
      | inr j =>
        have hj := right j (hpv ▸ hm)
        simp [f, m, hp, hpv, values, hj]
    have rel := evalFold_rename v.1 old values f m base (by simp [valuelen])
      (by simp [oldlen, valuelen]) internal portrel (by simpa [valuelen] using vgate)
    have outputRel := (rel v.2 (by rw [evalFold_length, valuelen]; exact hv.1)).2
    have old_preserve (i : ℕ) (hi : i ∈ g.2) :
        (gates.foldl evalGate old)[i]?.getD false = old[i]?.getD false :=
      fold_preserves gates old i (by rw [oldlen]; exact hg.1 i hi)
    simp only [joined, List.foldl_append, List.map_append, List.map_singleton]
    change g.2.map (fun j => (gates.foldl evalGate old)[j]?.getD false) ++
      [(gates.foldl evalGate old)[f v.2]?.getD false] = _
    have eqOld : g.2.map (fun j => (gates.foldl evalGate old)[j]?.getD false) =
        g.2.map (fun j => old[j]?.getD false) := by
      apply List.map_congr_left
      intro i hi
      exact old_preserve i hi
    rw [eqOld]
    congr 1
    exact congrArg (fun x : Bool => [x]) outputRel

end GapInsertion

/- From GapConsistencyRestriction. -/

/- Fix a unary header to obtain the succinct consistency circuits used by magnification. -/

namespace GapConsistencyRestriction

open ComplexityTheory GapInsertion

abbrev Circuit := List Gate × ℕ

def valid (n : ℕ) (c : Circuit) : Prop :=
  c.2 < n+c.1.length ∧ ∀ i (hi : i < c.1.length),
    let g := c.1[i]
    g.2.1 < n+i ∧ g.2.2 < n+i

def run (c : Circuit) (x : List Bool) : Bool :=
  (c.1.foldl evalGate x)[c.2]?.getD false

private def constants : List Gate := [(fun _ _ => false,0,0), (fun _ _ => true,0,0)]

/-- Replace header input wires with two shared 0/1 gates. The free input is nonempty. -/
theorem restrict_header (header : List Bool) (n : ℕ) (hn : 0 < n)
    (c : Circuit) (hc : valid (header.length+n) c) :
    ∃ d : Circuit, valid n d ∧ d.1.length = c.1.length+2 ∧
      ∀ input : List Bool, input.length = n → run d input = run c (header++input) := by
  let m := header.length+n
  let base := n+2
  let f := fun i : ℕ =>
    if i < header.length then (if header[i]?.getD false then n+1 else n)
    else if i < m then i-header.length else base+(i-m)
  have portbound : ∀ i < m, f i < base := by
    intro i hi
    by_cases hh : i < header.length
    · simp only [f, hh, ↓reduceIte]
      split <;> dsimp [base] <;> omega
    · simp only [f, hh, hi, ↓reduceIte]
      dsimp [m, base] at *
      omega
  have internal : ∀ i, m ≤ i → f i = base+(i-m) := by
    intro i hi
    have hHead : ¬ i < header.length := by dsimp [m] at hi; omega
    simp [f, hHead, Nat.not_lt.mpr hi]
  let gates := c.1.map (rename f)
  let d : Circuit := (constants ++ gates, f c.2)
  have hr := rename_gates_valid c.1 m base f portbound internal hc.2
  refine ⟨d, ?_, ?_, ?_⟩
  · constructor
    · have h := rename_index_bound m base c.1.length c.2 f portbound internal hc.1
      change f c.2 < n+(constants++gates).length
      simp [constants, gates, base] at h ⊢
      omega
    · intro i hi
      change i < (constants++gates).length at hi
      change (constants++gates)[i].2.1 < n+i ∧ (constants++gates)[i].2.2 < n+i
      by_cases h : i < constants.length
      · rw [List.getElem_append_left h]
        have h2 : i < 2 := h
        interval_cases i <;> simp [constants, hn]
      · rw [List.getElem_append_right (Nat.le_of_not_gt h)]
        have hIndex : i-constants.length < gates.length := by simp at hi; omega
        have hGate := hr (i-constants.length) hIndex
        change gates[i-constants.length].2.1 < base+(i-constants.length) ∧
          gates[i-constants.length].2.2 < base+(i-constants.length) at hGate
        have h2 : 2 ≤ i := Nat.le_of_not_gt h
        change gates[i-2].2.1 < n+2+(i-2) ∧ gates[i-2].2.2 < n+2+(i-2) at hGate
        have he : n+2+(i-2) = n+i := by omega
        rw [he] at hGate
        exact hGate
  · simp [d, gates, constants, Nat.add_comm]
    omega
  · intro input hi
    let old := header ++ input
    let source := constants.foldl evalGate input
    have oldLen : old.length = m := by simp [old, m, hi]
    have sourceForm : source = input ++ [false,true] := by
      simp [source, constants, evalGate, List.append_assoc]
    have sourceLen : source.length = base := by simp [sourceForm, base, hi]
    have relation : ∀ i < old.length, f i < source.length ∧
        source[f i]?.getD false = old[i]?.getD false := by
      intro i hOld
      have hi' : i < m := by simpa only [oldLen] using hOld
      refine ⟨by rw [sourceLen]; exact portbound i hi', ?_⟩
      rw [sourceForm]
      by_cases hHead : i < header.length
      · have hold : old[i]?.getD false = header[i]?.getD false := by
          simp [old, List.getElem?_append_left hHead]
        rw [hold]
        simp only [f, hHead, ↓reduceIte]
        cases hBit : header[i]?.getD false
        · simp [hi]
        · simp [hi]
      · have hShift : i-header.length < input.length := by dsimp [m] at hi'; omega
        have ho : header.length ≤ i := by omega
        simp [f, hHead, hi', old, List.getElem?_append_left hShift, List.getElem?_append_right ho]
    have rel := evalFold_rename c.1 source old f m base (by omega)
      (by rw [sourceLen, oldLen, Nat.sub_self, Nat.add_zero])
      internal relation (by simpa only [oldLen] using hc.2)
    have output : c.2 < (c.1.foldl evalGate old).length := by
      rw [evalFold_length, oldLen]
      exact hc.1
    unfold run
    simpa only [d, List.foldl_append] using (rel c.2 output).2

abbrev Sample := List Bool × Bool

def payload (samples : List Sample) : List Bool :=
  samples.flatMap (fun sample => sample.1 ++ [sample.2])

/-- The three unary fields are terminated separately. -/
def header (n s t : ℕ) : List Bool :=
  List.replicate n true ++ [false] ++ List.replicate s true ++ [false] ++
    List.replicate t true ++ [false]

def framed (n s t : ℕ) (samples : List Sample) : List Bool :=
  header n s t ++ payload samples

def consistent (n s : ℕ) (samples : List Sample) : Prop :=
  ∃ c : Circuit, valid n c ∧ c.1.length ≤ s ∧
    ∀ sample ∈ samples, run c sample.1 = sample.2

theorem header_length (n s t : ℕ) : (header n s t).length = n+s+t+3 := by
  simp [header]
  omega

theorem payload_length (n : ℕ) (samples : List Sample)
    (width : ∀ sample ∈ samples, sample.1.length = n) :
    (payload samples).length = samples.length*(n+1) := by
  induction samples with
  | nil => simp [payload]
  | cons sample rest ih =>
    have hHead := width sample (by simp)
    have hTail : ∀ sample' ∈ rest, sample'.1.length = n :=
      fun sample' h => width sample' (List.mem_cons_of_mem _ h)
    change ((sample.1 ++ [sample.2]) ++ payload rest).length = (sample :: rest).length*(n+1)
    simp only [List.length_append, hHead, List.length_cons, List.length_nil, Nat.succ_mul, ih hTail]
    omega

set_option maxHeartbeats 1200000 in
/-- Conditional on one NP language agreeing on well-framed samples, derive
the exact succinct-consistency step from the parent's NP circuit premise. -/
theorem of_language (L : DecisionProblem) (hL : L ∈ NP)
    (agreement : ∀ n s t : ℕ, 0 < n → 0 < t → ∀ samples : List Sample, samples.length = t →
      (∀ sample ∈ samples, sample.1.length = n) →
        (L (framed n s t samples) = true ↔ consistent n s samples)) :
    OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1.H2 := by
  intro np
  obtain ⟨A,d,atLength⟩ := np L hL
  refine ⟨A+2,d,?_⟩
  intro n s t hn ht
  let m := t*(n+1)
  let h := header n s t
  have hm : 0 < m := Nat.mul_pos ht (by omega)
  obtain ⟨c,hValid,hSize,hRun⟩ := atLength (h.length+m) (by omega)
  obtain ⟨v,hv,hCount,hRestrict⟩ := restrict_header h m hm c hValid
  have hLen : h.length = n+s+t+3 := header_length n s t
  refine ⟨v,hv,?_ ,?_⟩
  · calc
      v.1.length = c.1.length+2 := hCount
      _ ≤ A*(h.length+m+1)^d+2 := Nat.add_le_add_right hSize 2
      _ ≤ (A+2)*(h.length+m+1)^d := by
        have hpos : 1 ≤ (h.length+m+1)^d := one_le_pow₀ (by omega)
        rw [Nat.add_mul]
        omega
      _ = _ := by rw [hLen]
  · intro samples hSamples hWidth
    have hp : (payload samples).length = m := by rw [payload_length n samples hWidth, hSamples]
    have hf : (h ++ payload samples).length = h.length+m := by simp [hp]
    change run v (payload samples) = true ↔ consistent n s samples
    rw [hRestrict (payload samples) hp]
    have hEval : run c (h++payload samples) = L (h++payload samples) := hRun _ hf
    rw [hEval]
    exact agreement n s t hn ht samples hSamples hWidth

end GapConsistencyRestriction

/- From GapConsistencyBridge. -/

/- The exact verifier whose polynomial-time implementation suffices for H2. -/

namespace OMA.GapConsistencyLanguage

open ComplexityTheory OMA.GapLocalCompiler

noncomputable def verifier (xw : List Bool × List Bool) : Bool := by
  classical
  exact decide (∃ n s t : ℕ, 0 < n ∧ 0 < t ∧ ∃ samples : List Sample,
    shape n t samples ∧ frame n s t samples = xw.1 ∧
    ∃ c : Circuit, GapWitnessEncoding.decode xw.2 = some c ∧
      valid n c ∧ c.1.length ≤ s ∧ ∀ p ∈ samples, run c p.1 = p.2)

theorem verifier_exact (x : List Bool) : language x = true ↔
    ∃ w : List Bool, w.length ≤ x.length^3 ∧ verifier (x,w) = true := by
  simp only [language, verifier, decide_eq_true_eq]
  constructor
  · rintro ⟨n, s, t, hn, ht, samples, hshape, hframe, c, hv, hsize, hmatches⟩
    have hxLen : n+s+3 ≤ x.length := by
      rw [← hframe, frame_length n s t samples hshape]
      omega
    refine ⟨GapWitnessEncoding.encode c, ?_, n, s, t, hn, ht, samples,
      hshape, hframe, c, GapWitnessEncoding.decode_encode c, hv, hsize, hmatches⟩
    exact (GapWitnessEncoding.encode_size n s c hv hsize).trans (Nat.pow_le_pow_left hxLen 3)
  · rintro ⟨_, _, n, s, t, hn, ht, samples, hshape, hframe, c, _, hv, hsize, hmatches⟩
    exact ⟨n, s, t, hn, ht, samples, hshape, hframe, c, hv, hsize, hmatches⟩

theorem np_of_verifier (h : IsPolyTime verifier) : language ∈ NP := by
  refine ⟨Polynomial.X^3, verifier, h, ?_⟩
  intro x
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using verifier_exact x

theorem exact_H2_from_verifier (h : IsPolyTime verifier) :
    OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1.H2 := by
  apply GapConsistencyRestriction.of_language language (np_of_verifier h)
  intro n s t hn ht samples hLen hWidth
  have gate : GapInsertion.evalGate = fun w g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)] := rfl
  simpa only [frame, header, unary, payload, GapConsistencyRestriction.framed,
    GapConsistencyRestriction.header, GapConsistencyRestriction.payload, List.append_assoc,
    consistent, GapConsistencyRestriction.consistent, valid, gatesValid,
    GapConsistencyRestriction.valid, run, runGates, GapConsistencyRestriction.run, gate] using
    language_exact n s t hn ht samples ⟨hLen, hWidth⟩

end OMA.GapConsistencyLanguage

/- From GapExecutableVerifier. -/

/- A deterministic implementation of the sample-consistency verifier. -/

namespace OMA.GapExecutableVerifier

open ComplexityTheory OMA.GapConsistencyLanguage OMA.GapExecutableCircuit
open GapSampleParser

def execVerifier (u : List Bool × List Bool) : Bool :=
  match parseFrame u.1 with
  | none => false
  | some (n, s, _, samples) => checkWitness n s samples u.2

theorem execVerifier_exact (u : List Bool × List Bool) :
    execVerifier u = verifier u := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [verifier, decide_eq_true_eq]
  constructor
  · intro h
    cases hp : parseFrame u.1 with
    | none => simp [execVerifier, hp] at h
    | some data =>
      obtain ⟨n, s, t, samples⟩ := data
      obtain ⟨hn, ht, hs, hf⟩ := (parseFrame_exact u.1 n s t samples).mp hp
      have hw : checkWitness n s samples u.2 = true := by simpa only [execVerifier, hp] using h
      exact ⟨n, s, t, hn, ht, samples, hs, hf.symm, (checkWitness_exact n s samples u.2).mp hw⟩
  · rintro ⟨n, s, t, hn, ht, samples, hs, hf, hw⟩
    have hp := (parseFrame_exact u.1 n s t samples).mpr ⟨hn, ht, hs, hf.symm⟩
    simpa only [execVerifier, hp] using (checkWitness_exact n s samples u.2).mpr hw

theorem H2_of_polytime (h : IsPolyTime execVerifier) :
    OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1.H2 := by
  apply exact_H2_from_verifier
  rwa [← funext execVerifier_exact]

end OMA.GapExecutableVerifier

/- From GapSampleReaderTime. -/

/- Timed parsing of one sample and its label. -/

namespace OMA.GapSampleReaderTime

open ComplexityTheory OMA.PolyTimeLib OMA.GapConsistencyLanguage OMA.R1TypedLists

def read (p : ℕ × List Bool) : Bool × Sample × List Bool :=
  let tail := p.2.drop p.1
  if tail.isEmpty then (false,([],false),[]) else
    (true,(p.2.take p.1,(headTail false tail).1),(headTail false tail).2)

theorem read_exact (p : ℕ × List Bool) : read p =
    match GapSampleParser.readSample p.1 p.2 with
    | none => (false,([],false),[])
    | some (sample,rest) => (true,sample,rest) := by
  cases h : p.2.drop p.1 <;> simp [read, GapSampleParser.readSample, h, headTail]

theorem consumes (p : ℕ × List Bool) (h : (read p).1 = true) :
    (read p).2.2.length < p.2.length := by
  cases hd : p.2.drop p.1 with
  | nil => simp [read, hd] at h
  | cons label rest =>
    have hs := congrArg List.length hd
    simp only [List.length_drop, List.length_cons] at hs
    simp only [read, hd, List.isEmpty_cons, Bool.false_eq_true, if_false, headTail]
    omega

theorem isPolyTime_read : IsPolyTime read := by
  have drop := R1ListLookupTime.isPolyTime_drop false
  have take := GapListTakeTime.isPolyTime_take false
  have nonempty := isPolyTime_comp' isPolyTime_nonempty drop
  have split := isPolyTime_comp' (isPolyTime_headTail false) drop
  have label := isPolyTime_comp' isPolyTime_fst split
  have rest := isPolyTime_comp' isPolyTime_snd split
  have yes := isPolyTime_pair (isPolyTime_const true)
    (isPolyTime_pair (isPolyTime_pair take label) rest)
  have no : IsPolyTime (fun _ : ℕ × List Bool => (false,(([],false) : Sample),([] : List Bool))) :=
    isPolyTime_const _
  convert isPolyTime_ite nonempty yes no using 1
  funext p
  cases h : p.2.drop p.1 <;> simp [read,h,headTail]

end OMA.GapSampleReaderTime

/- From GapFrameTime. -/

/- Timed parsing of the exact consistency frame and all of its sample records. -/

namespace OMA.GapFrameTime

open ComplexityTheory OMA.PolyTimeLib OMA.GapConsistencyLanguage
open OMA.R1TypedLists OMA.GapRecordReaderTime

private theorem samples_via_records (n t : ℕ) (bits : List Bool) :
    GapSampleParser.readSamples n t bits =
      (records GapSampleReaderTime.read n t bits).bind (fun v =>
        if v.2.isEmpty then some v.1 else none) := by
  induction t generalizing bits with
  | zero => cases bits <;> rfl
  | succ t ih =>
    rw [GapSampleParser.readSamples, records, GapSampleReaderTime.read_exact]
    cases e : GapSampleParser.readSample n bits with
    | none => rfl
    | some v =>
      rcases v with ⟨sample,rest⟩
      simp only [Option.bind, if_true]
      rw [ih]
      cases e : records GapSampleReaderTime.read n t rest with
      | none => rfl
      | some v =>
        rcases v with ⟨found,suffix⟩
        cases suffix <;> rfl

def readSamples (p : ℕ × ℕ × List Bool) : Bool × List Sample :=
  let v := run GapSampleReaderTime.read p
  if v.1 then
    if v.2.2.isEmpty then (true,v.2.1) else (false,[])
  else (false,[])

theorem readSamples_exact (p : ℕ × ℕ × List Bool) : readSamples p =
    match GapSampleParser.readSamples p.1 p.2.1 p.2.2 with
    | none => (false,[])
    | some samples => (true,samples) := by
  rw [readSamples, run_exact _ GapSampleReaderTime.consumes, samples_via_records]
  cases records GapSampleReaderTime.read p.1 p.2.1 p.2.2 with
  | none => rfl
  | some v =>
    rcases v with ⟨found,suffix⟩
    cases suffix <;> rfl

theorem isPolyTime_readSamples : IsPolyTime readSamples := by
  have parsed := isPolyTime_run GapSampleReaderTime.read GapSampleReaderTime.isPolyTime_read
    GapSampleReaderTime.consumes
  have ok := isPolyTime_comp' isPolyTime_fst parsed
  have data := isPolyTime_comp' isPolyTime_snd parsed
  have samples := isPolyTime_comp' isPolyTime_fst data
  have rem := isPolyTime_comp' isPolyTime_snd data
  have empty := isPolyTime_comp' StreamingNumbers.time_not (isPolyTime_comp' isPolyTime_nonempty rem)
  have yes := isPolyTime_pair (isPolyTime_const true) samples
  have no : IsPolyTime (fun _ : ℕ × ℕ × List Bool => (false,([] : List Sample))) :=
    isPolyTime_const _
  convert isPolyTime_ite ok (isPolyTime_ite empty yes no) no using 1
  funext p
  rcases h : run GapSampleReaderTime.read p with ⟨success,found,suffix⟩
  cases success <;> cases suffix <;> simp [readSamples,h]

abbrev Frame := Bool × ℕ × ℕ × ℕ × List Sample

def read (raw : List Bool) : Frame :=
  let n := GapUnaryReaderTime.read raw
  let s := GapUnaryReaderTime.read n.2.2
  let t := GapUnaryReaderTime.read s.2.2
  let parsed := readSamples (n.2.1,t.2.1,t.2.2)
  if n.1 && s.1 && t.1 && decide (0 < n.2.1) && decide (0 < t.2.1) && parsed.1 then
    (true,n.2.1,s.2.1,t.2.1,parsed.2)
  else (false,0,0,0,[])

theorem read_exact (raw : List Bool) : read raw =
    match GapSampleParser.parseFrame raw with
    | none => (false,0,0,0,[])
    | some (n,s,t,samples) => (true,n,s,t,samples) := by
  unfold read GapSampleParser.parseFrame GapUnaryReaderTime.read
  rcases en : GapWitnessEncoding.readUnary raw with _ | ⟨n,a⟩
  · rfl
  simp only [Option.bind, Bool.true_and]
  rcases es : GapWitnessEncoding.readUnary a with _ | ⟨s,b⟩
  · rfl
  simp only [Option.bind, Bool.true_and]
  rcases et : GapWitnessEncoding.readUnary b with _ | ⟨t,bits⟩
  · rfl
  simp only [Option.bind, Bool.true_and]
  rw [readSamples_exact]
  by_cases hn : 0 < n <;> by_cases ht : 0 < t <;>
    cases e : GapSampleParser.readSamples n t bits <;> simp [hn,ht,e]

private theorem andTime {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x && g x) :=
  isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair hf hg)

theorem isPolyTime_read : IsPolyTime read := by
  have n := GapUnaryReaderTime.isPolyTime_read
  have nData := isPolyTime_comp' isPolyTime_snd n
  have s := isPolyTime_comp' GapUnaryReaderTime.isPolyTime_read
    (isPolyTime_comp' isPolyTime_snd nData)
  have sData := isPolyTime_comp' isPolyTime_snd s
  have t := isPolyTime_comp' GapUnaryReaderTime.isPolyTime_read
    (isPolyTime_comp' isPolyTime_snd sData)
  have tData := isPolyTime_comp' isPolyTime_snd t
  have argN := isPolyTime_comp' isPolyTime_fst nData
  have argT := isPolyTime_comp' isPolyTime_fst tData
  have parsed := isPolyTime_comp' isPolyTime_readSamples (isPolyTime_pair argN tData)
  have positiveN := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair (isPolyTime_const 0) argN)
  have positiveT := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair (isPolyTime_const 0) argT)
  have ok := andTime (andTime (andTime (andTime (andTime (isPolyTime_comp' isPolyTime_fst n)
    (isPolyTime_comp' isPolyTime_fst s)) (isPolyTime_comp' isPolyTime_fst t)) positiveN) positiveT)
    (isPolyTime_comp' isPolyTime_fst parsed)
  have yes := isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair argN
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst sData)
      (isPolyTime_pair argT (isPolyTime_comp' isPolyTime_snd parsed))))
  exact isPolyTime_ite ok yes (isPolyTime_const (false,0,0,0,[]))

end OMA.GapFrameTime

/- From GapCodedEvaluator. -/

/- Polynomial-time evaluation of binary Boolean circuits with coded truth tables. -/

namespace OMA.GapCodedEvaluator

open ComplexityTheory BitstringEncoding
open OMA.PolyTimeLib OMA.R1TypedLists OMA.R1ListLookupTime
open GapWitnessEncoding (fromTable fromTable_table)

abbrev TruthTable := Bool × Bool × Bool × Bool
abbrev CodedGate := TruthTable × ℕ × ℕ
abbrev CodedCircuit := List CodedGate × ℕ

def tableValue (p : TruthTable × Bool × Bool) : Bool :=
  fromTable p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2

def decodeGate (g : CodedGate) : GapLocalCompiler.Gate :=
  (fromTable g.1.1 g.1.2.1 g.1.2.2.1 g.1.2.2.2, g.2)

def decodeCircuit (c : CodedCircuit) : GapLocalCompiler.Circuit := (c.1.map decodeGate, c.2)

def encodeGate (g : GapLocalCompiler.Gate) : CodedGate :=
  ((g.1 false false, g.1 false true, g.1 true false, g.1 true true), g.2)

def encodeCircuit (c : GapLocalCompiler.Circuit) : CodedCircuit := (c.1.map encodeGate, c.2)

@[simp] theorem decode_encodeGate (g : GapLocalCompiler.Gate) : decodeGate (encodeGate g) = g := by
  simp [decodeGate, encodeGate, fromTable_table]

@[simp] theorem decode_encodeCircuit (c : GapLocalCompiler.Circuit) :
    decodeCircuit (encodeCircuit c) = c := by
  simp [decodeCircuit, encodeCircuit, List.map_map, Function.comp_def]

def step (p : List Bool × CodedGate) : List Bool :=
  p.1 ++ [tableValue (p.2.1, p.1[p.2.2.1]?.getD false, p.1[p.2.2.2]?.getD false)]

def eval (input : CodedCircuit × List Bool) : Bool :=
  let wires := input.1.1.foldl (fun w g => step (w,g)) input.2
  wires[input.1.2]?.getD false

private theorem time_tableValue : IsPolyTime tableValue := by
  have table : IsPolyTime (fun p : TruthTable × Bool × Bool => p.1) := isPolyTime_fst
  have second : IsPolyTime (fun p : TruthTable × Bool × Bool => p.1.2) :=
    isPolyTime_comp' isPolyTime_snd table
  have last : IsPolyTime (fun p : TruthTable × Bool × Bool => p.1.2.2) :=
    isPolyTime_comp' isPolyTime_snd second
  have a : IsPolyTime (fun p : TruthTable × Bool × Bool => p.1.1) :=
    isPolyTime_comp' isPolyTime_fst table
  have b : IsPolyTime (fun p : TruthTable × Bool × Bool => p.1.2.1) :=
    isPolyTime_comp' isPolyTime_fst second
  have c : IsPolyTime (fun p : TruthTable × Bool × Bool => p.1.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst last
  have d : IsPolyTime (fun p : TruthTable × Bool × Bool => p.1.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd last
  have x : IsPolyTime (fun p : TruthTable × Bool × Bool => p.2.1) :=
    isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have y : IsPolyTime (fun p : TruthTable × Bool × Bool => p.2.2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  exact isPolyTime_ite x (isPolyTime_ite y d c) (isPolyTime_ite y b a)

private theorem time_step : IsPolyTime step := by
  have wires : IsPolyTime (fun p : List Bool × CodedGate => p.1) := isPolyTime_fst
  have table : IsPolyTime (fun p : List Bool × CodedGate => p.2.1) :=
    isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have indices : IsPolyTime (fun p : List Bool × CodedGate => p.2.2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have first := isPolyTime_comp' isPolyTime_fst indices
  have second := isPolyTime_comp' isPolyTime_snd indices
  have x := isPolyTime_comp' (isPolyTime_getD false) (isPolyTime_pair first wires)
  have y := isPolyTime_comp' (isPolyTime_getD false) (isPolyTime_pair second wires)
  have bit := isPolyTime_comp' time_tableValue (isPolyTime_pair table (isPolyTime_pair x y))
  have singleton : IsPolyTime (fun p : List Bool × CodedGate =>
      [tableValue (p.2.1, p.1[p.2.2.1]?.getD false, p.1[p.2.2.2]?.getD false)]) :=
    isPolyTime_comp' OMA.R1TypedLists.isPolyTime_cons (isPolyTime_pair bit (isPolyTime_const []))
  have combined := isPolyTime_comp' OMA.R1TypedLists.isPolyTime_append (isPolyTime_pair wires singleton)
  exact combined

private theorem wire_count (gates : List CodedGate) (wires : List Bool) :
    (gates.foldl (fun w g => step (w,g)) wires).length = wires.length + gates.length := by
  induction gates generalizing wires with
  | nil => rfl
  | cons g gates ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [step, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem bool_code_len (xs : List Bool) : (bitEncode xs).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (true :: b :: false :: bitEncode xs).length = 3*(b::xs).length
    simp only [List.length_cons, ih]
    omega

private theorem time_fold :
    IsPolyTime (fun p : List Bool × List CodedGate => p.2.foldl (fun w g => step (w,g)) p.1) := by
  refine foldl_bound_from_prefix step time_step ((false,false,false,false),0,0) (3*Polynomial.X) ?_
  intro p i
  rw [bool_code_len, wire_count]
  have ht : (p.2.take i).length ≤ p.2.length := by simp
  have hg := length_le_code p.2
  have hp : (bitEncode p).length = 2*(bitEncode p.1).length + 1 + (bitEncode p.2).length := by
    change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
    rw [List.length_append, length_delimit]
  rw [hp, bool_code_len] at *
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

/-- The gate list is traversed once, with polynomial-time lookups on the current wires. -/
theorem isPolyTime_eval : IsPolyTime eval := by
  have circuit : IsPolyTime (fun p : CodedCircuit × List Bool => p.1) := isPolyTime_fst
  have gates : IsPolyTime (fun p : CodedCircuit × List Bool => p.1.1) :=
    isPolyTime_comp' isPolyTime_fst circuit
  have output : IsPolyTime (fun p : CodedCircuit × List Bool => p.1.2) :=
    isPolyTime_comp' isPolyTime_snd circuit
  have wires := isPolyTime_comp' time_fold (isPolyTime_pair isPolyTime_snd gates)
  have result := isPolyTime_comp' (isPolyTime_getD false) (isPolyTime_pair output wires)
  exact result

private theorem fold_eq (gates : List CodedGate) (x : List Bool) :
    gates.foldl (fun w g => step (w,g)) x = GapLocalCompiler.runGates (gates.map decodeGate) x := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gates ih => exact ih (step (x,g))

/-- The evaluator uses the same default-false semantics as the existing circuit model. -/
theorem eval_eq_run (c : CodedCircuit) (x : List Bool) :
    eval (c,x) = GapLocalCompiler.run (decodeCircuit c) x := by
  change (c.1.foldl (fun w g => step (w,g)) x)[c.2]?.getD false =
    (GapLocalCompiler.runGates (c.1.map decodeGate) x)[c.2]?.getD false
  rw [fold_eq]

theorem eval_encodeCircuit (c : GapLocalCompiler.Circuit) (x : List Bool) :
    eval (encodeCircuit c, x) = GapLocalCompiler.run c x := by
  rw [eval_eq_run, decode_encodeCircuit]

end OMA.GapCodedEvaluator

/- From GapGateReaderTime. -/

/- Timed reader for a truth table and two unary gate indices. -/

namespace GapGateReaderTime
open ComplexityTheory OMA.PolyTimeLib OMA.GapCodedEvaluator
open GapUnaryReaderTime OMA.R1ListLookupTime CounterMachine

def fallback : CodedGate := ((false,false,false,false),0,0)

def read (raw : List Bool) : Bool × CodedGate × List Bool :=
  let fields := readTwo (raw.drop 4)
  if 4 ≤ raw.length ∧ fields.1 then
    (true, ((raw[0]?.getD false, raw[1]?.getD false,
      raw[2]?.getD false, raw[3]?.getD false), fields.2.1,fields.2.2.1), fields.2.2.2)
  else (false,fallback,[])

theorem isPolyTime_read : IsPolyTime read := by
  have l : IsPolyTime (List.length : List Bool → ℕ) := StreamingNumbers.time_length
  have enough : IsPolyTime (fun xs : List Bool => decide (3 < xs.length)) :=
    isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair (isPolyTime_const 3) l)
  have tail1 := isPolyTime_tail
  have tail2 := isPolyTime_comp' isPolyTime_tail tail1
  have tail3 := isPolyTime_comp' isPolyTime_tail tail2
  have tail4 := isPolyTime_comp' isPolyTime_tail tail3
  have drop4 : IsPolyTime (fun xs : List Bool => xs.drop 4) := by
    convert tail4 using 1
    funext xs
    rw [← List.tail_iterate]
    rfl
  have fields := isPolyTime_comp' isPolyTime_readTwo drop4
  have flag := isPolyTime_comp' isPolyTime_fst fields
  have t1 := isPolyTime_comp' isPolyTime_snd fields
  have i := isPolyTime_comp' isPolyTime_fst t1
  have t2 := isPolyTime_comp' isPolyTime_snd t1
  have j := isPolyTime_comp' isPolyTime_fst t2
  have rest := isPolyTime_comp' isPolyTime_snd t2
  have bit (n : ℕ) : IsPolyTime (fun xs : List Bool => xs[n]?.getD false) :=
    isPolyTime_comp' (isPolyTime_getD false) (isPolyTime_pair (isPolyTime_const n) isPolyTime_id)
  have table := isPolyTime_pair (bit 0) (isPolyTime_pair (bit 1) (isPolyTime_pair (bit 2) (bit 3)))
  have output := isPolyTime_pair (isPolyTime_const true)
    (isPolyTime_pair (isPolyTime_pair table (isPolyTime_pair i j)) rest)
  have fail : IsPolyTime (fun _ : List Bool => (false,fallback,([] : List Bool))) := isPolyTime_const _
  have result := isPolyTime_ite enough (isPolyTime_ite flag output fail) fail
  convert result using 1
  funext xs
  simp only [read, show (4 ≤ xs.length) ↔ 3 < xs.length by omega, decide_eq_true_eq]
  split <;> simp_all

theorem read_unary (a b c d : Bool) (i j : ℕ) (rest : List Bool) :
    read ([a,b,c,d] ++ GapWitnessEncoding.unary i ++ GapWitnessEncoding.unary j ++ rest) =
      (true,((a,b,c,d),i,j),rest) := by
  have h := readTwo_encoded i j rest
  simp only [List.append_assoc] at h
  simp [read, List.append_assoc, h]

theorem read_exact (raw : List Bool) :
    GapWitnessEncoding.readGate raw =
      if (read raw).1 then some (decodeGate (read raw).2.1,(read raw).2.2) else none := by
  rcases raw with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals try (simp [read, GapWitnessEncoding.readGate])
  cases h1 : GapWitnessEncoding.readUnary rest with
  | none => simp [GapWitnessEncoding.readGate, read, readTwo, GapUnaryReaderTime.read, h1]
  | some p =>
    rcases p with ⟨i,suffix⟩
    cases h2 : GapWitnessEncoding.readUnary suffix with
    | none => simp [GapWitnessEncoding.readGate, read, readTwo, GapUnaryReaderTime.read, h1, h2]
    | some p =>
      rcases p with ⟨j,tail⟩
      simp [GapWitnessEncoding.readGate, read, readTwo, GapUnaryReaderTime.read, h1, h2, decodeGate]

private theorem unary_reconstruct (raw : List Bool) (n : ℕ) (rest : List Bool)
    (h : GapWitnessEncoding.readUnary raw = some (n,rest)) :
    raw = GapWitnessEncoding.unary n ++ rest := by
  induction raw generalizing n with
  | nil => simp [GapWitnessEncoding.readUnary] at h
  | cons bit raw ih =>
    cases bit with
    | false =>
      simp [GapWitnessEncoding.readUnary] at h
      rcases h with ⟨rfl,rfl⟩
      rfl
    | true =>
      cases hr : GapWitnessEncoding.readUnary raw with
      | none => simp [GapWitnessEncoding.readUnary, hr] at h
      | some p =>
        rcases p with ⟨k,tail⟩
        simp [GapWitnessEncoding.readUnary, hr] at h
        rcases h with ⟨rfl,rfl⟩
        rw [ih k hr]
        simp [GapWitnessEncoding.unary, List.replicate_succ]

theorem read_progress (raw : List Bool) :
    (read raw).2.2.length ≤ raw.length ∧
      ((read raw).1 = true → (read raw).2.2.length < raw.length) := by
  rcases raw with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals try (simp [read])
  cases h1 : GapWitnessEncoding.readUnary rest with
  | none => simp [read, readTwo, GapUnaryReaderTime.read, h1]
  | some p =>
    rcases p with ⟨i,suffix⟩
    have he1 := unary_reconstruct rest i suffix h1
    cases h2 : GapWitnessEncoding.readUnary suffix with
    | none => simp [read, readTwo, GapUnaryReaderTime.read, h1, h2]
    | some p =>
      rcases p with ⟨j,tail⟩
      have he2 := unary_reconstruct suffix j tail h2
      simp [read, readTwo, GapUnaryReaderTime.read, h1, h2]
      have len1 := congrArg List.length he1
      have len2 := congrArg List.length he2
      simp [GapWitnessEncoding.unary] at len1 len2
      omega

end GapGateReaderTime

/- From GapCircuitDecoderTime. -/

/- Timed exact decoding of the complete circuit witness format. -/

namespace GapCircuitDecoderTime
open ComplexityTheory OMA.PolyTimeLib OMA.GapCodedEvaluator OMA.GapRecordReaderTime

def gateReader : Reader Bool CodedGate := fun p => GapGateReaderTime.read p.2

theorem gateReader_time : IsPolyTime gateReader := by
  change IsPolyTime (fun p : Bool × List Bool => GapGateReaderTime.read p.2)
  exact isPolyTime_comp' GapGateReaderTime.isPolyTime_read isPolyTime_snd

theorem gateReader_consumes : ∀ p, (gateReader p).1 = true →
    (gateReader p).2.2.length < p.2.length := by
  intro p h
  exact (GapGateReaderTime.read_progress p.2).2 h

def readGates (n : ℕ) (raw : List Bool) : Bool × List CodedGate × List Bool :=
  run gateReader (false,n,raw)

theorem readGates_time : IsPolyTime (fun p : ℕ × List Bool => readGates p.1 p.2) := by
  have start : IsPolyTime (fun p : ℕ × List Bool => (false,p.1,p.2)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  exact isPolyTime_comp' (isPolyTime_run gateReader gateReader_time gateReader_consumes) start

private theorem records_exact (n : ℕ) (raw : List Bool) :
    GapWitnessEncoding.readGates n raw =
      (records gateReader false n raw).map (fun p => (p.1.map decodeGate,p.2)) := by
  induction n generalizing raw with
  | zero => rfl
  | succ n ih =>
    rw [GapWitnessEncoding.readGates, records]
    have h := GapGateReaderTime.read_exact raw
    rcases r : GapGateReaderTime.read raw with ⟨ok, gate, rest⟩
    cases ok with
    | false =>
      simp only [r, Prod.fst, Prod.snd, Bool.false_eq_true, ↓reduceIte] at h
      simp [gateReader, r, h]
    | true =>
      simp only [r, Prod.fst, Prod.snd, Bool.true_eq, ↓reduceIte] at h
      simp only [gateReader, r, Prod.fst, Prod.snd, ↓reduceIte]
      simp [h, ih]
      cases records gateReader false n rest <;> simp

/-- Total decoder: false and defaults on malformed witness or trailing data. -/
def decode (raw : List Bool) : Bool × CodedCircuit :=
  let count := GapUnaryReaderTime.read raw
  let gates := readGates count.2.1 count.2.2
  let output := GapUnaryReaderTime.read gates.2.2
  if count.1 ∧ gates.1 ∧ output.1 ∧ output.2.2.isEmpty then
    (true,(gates.2.1,output.2.1))
  else (false,([],0))

theorem isPolyTime_decode : IsPolyTime decode := by
  have count := GapUnaryReaderTime.isPolyTime_read
  have countNum := isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd count)
  have countRest := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd count)
  have gates := isPolyTime_comp' readGates_time (isPolyTime_pair countNum countRest)
  have gatesRest := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd gates)
  have output := isPolyTime_comp' GapUnaryReaderTime.isPolyTime_read gatesRest
  have cflag := isPolyTime_comp' isPolyTime_fst count
  have gflag := isPolyTime_comp' isPolyTime_fst gates
  have oflag := isPolyTime_comp' isPolyTime_fst output
  have remain := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd output)
  have nonempty := isPolyTime_comp' StreamingPayload.isPolyTime_nonempty remain
  have empty := isPolyTime_comp' BoundedWitness.isPolyTime_not nonempty
  have gs := isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd gates)
  have out := isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd output)
  have yes := isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair gs out)
  have no : IsPolyTime (fun _ : List Bool => (false,(([] : List CodedGate),0))) := isPolyTime_const _
  have result := isPolyTime_ite cflag (isPolyTime_ite gflag
    (isPolyTime_ite oflag (isPolyTime_ite empty yes no) no) no) no
  convert result using 1
  funext raw
  simp [decode, Bool.not_not]
  split <;> simp_all

/-- On every raw input, the success flag and decoded circuit coincide with the
original witness codec, including malformed and trailing-bit cases. -/
theorem decode_exact (raw : List Bool) :
    GapWitnessEncoding.decode raw =
      if (decode raw).1 then some (decodeCircuit (decode raw).2) else none := by
  have gates n bits := records_exact n bits
  have timed n bits := run_exact gateReader gateReader_consumes (false,n,bits)
  cases hcount : GapWitnessEncoding.readUnary raw with
  | none =>
    simp [GapWitnessEncoding.decode, hcount, decode, GapUnaryReaderTime.read]
  | some p =>
    rcases p with ⟨n,bits⟩
    cases hgs : records gateReader false n bits with
    | none =>
      have hg := gates n bits
      have ht := timed n bits
      simp [hgs] at hg ht
      simp [GapWitnessEncoding.decode, hcount, hg, decode, GapUnaryReaderTime.read,
        readGates, ht]
    | some p =>
      rcases p with ⟨gs,rest⟩
      have hg := gates n bits
      have ht := timed n bits
      simp [hgs] at hg ht
      cases hout : GapWitnessEncoding.readUnary rest with
      | none =>
        simp [GapWitnessEncoding.decode, hcount, hg, hout, decode, GapUnaryReaderTime.read,
          readGates, ht]
      | some p =>
        rcases p with ⟨out,tail⟩
        by_cases hempty : tail = []
        · subst tail
          simp [GapWitnessEncoding.decode, hcount, hg, hout, decode, GapUnaryReaderTime.read,
            readGates, ht, decodeCircuit]
        · have hne : tail.isEmpty = false := by cases tail <;> simp_all
          simp [GapWitnessEncoding.decode, hcount, hg, hout, decode, GapUnaryReaderTime.read,
            readGates, ht, hempty, hne]

end GapCircuitDecoderTime

/- From GapCodedWellFormed. -/

/- Timed checking of the circuit size and both backward-wire bounds. -/

namespace OMA.GapCodedWellFormed

open ComplexityTheory BitstringEncoding
open OMA.GapCodedEvaluator OMA.PolyTimeLib OMA.R1TypedLists
open OMA.GapExecutableCircuit (validFrom wellFormed)

abbrev State := ℕ × ℕ × Bool

/-- The state records the number of available wires, gate count, and validity so far. -/
def advance (p : State × CodedGate) : State :=
  let (live, count, ok) := p.1
  (live+1, count+1, ok && (decide (p.2.2.1 < live) && decide (p.2.2.2 < live)))

def check (p : (ℕ × ℕ) × CodedCircuit) : Bool :=
  let (live, count, ok) := p.2.1.foldl (fun st g => advance (st,g)) (p.1.1,0,true)
  decide (count ≤ p.1.2) && decide (p.2.2 < live) && ok

private theorem time_advance : IsPolyTime advance := by
  have st : IsPolyTime (fun p : State × CodedGate => p.1) := isPolyTime_fst
  have stTail := isPolyTime_comp' isPolyTime_snd st
  have live := isPolyTime_comp' isPolyTime_fst st
  have count := isPolyTime_comp' isPolyTime_fst stTail
  have ok := isPolyTime_comp' isPolyTime_snd stTail
  have gate : IsPolyTime (fun p : State × CodedGate => p.2) := isPolyTime_snd
  have indices := isPolyTime_comp' isPolyTime_snd gate
  have left := isPolyTime_comp' isPolyTime_fst indices
  have right := isPolyTime_comp' isPolyTime_snd indices
  have left_ok := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair left live)
  have right_ok := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair right live)
  have both := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair left_ok right_ok)
  have all := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair ok both)
  have result := isPolyTime_pair (isPolyTime_comp' isPolyTime_natSucc live)
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_natSucc count) all)
  exact result

private theorem fold_eq (gates : List CodedGate) (live count : ℕ) (ok : Bool) :
    gates.foldl (fun st g => advance (st,g)) (live,count,ok) =
      (live+gates.length,count+gates.length,ok && validFrom live (gates.map decodeGate)) := by
  induction gates generalizing live count ok with
  | nil => simp [validFrom]
  | cons g gates ih =>
    simp only [List.foldl_cons]
    change List.foldl (fun st g => advance (st,g))
      (live+1,count+1,ok && (decide (g.2.1 < live) && decide (g.2.2 < live))) gates = _
    rw [ih]
    simp only [List.map_cons, validFrom, decodeGate, List.length_cons, Bool.and_assoc]
    rw [show live+1+gates.length = live+(gates.length+1) by omega,
      show count+1+gates.length = count+(gates.length+1) by omega]

private theorem nat_size_add (n k : ℕ) : (bitEncode (n+k)).length ≤ (bitEncode n).length + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := length_encodeNat_succ (n+k)
    change (bitEncode (n+k+1)).length ≤ (bitEncode (n+k)).length+1 at h
    rw [← Nat.add_assoc]
    omega

private theorem state_size (s : State) :
    (bitEncode s).length = 2*(bitEncode s.1).length + 2*(bitEncode s.2.1).length + 3 := by
  rcases s with ⟨live, count, ok⟩
  change (delimit (bitEncode live) ++ (delimit (bitEncode count) ++ bitEncode ok)).length = _
  have h : (bitEncode ok).length = 1 := by cases ok <;> rfl
  simp only [List.length_append, length_delimit, h]
  omega

private theorem time_fold :
    IsPolyTime (fun p : State × List CodedGate => p.2.foldl (fun st g => advance (st,g)) p.1) := by
  refine foldl_bound_from_prefix advance time_advance ((false,false,false,false),0,0) (5*Polynomial.X) ?_
  rintro ⟨⟨live,count,ok⟩,gates⟩ i
  rw [fold_eq, state_size]
  have hLen : (gates.take i).length ≤ gates.length := by simp
  have sizes := length_le_code gates
  have hLive := nat_size_add live (gates.take i).length
  have hCount := nat_size_add count (gates.take i).length
  have hCode : (bitEncode ((live,count,ok),gates)).length =
      2*(bitEncode (live,count,ok)).length + 1 + (bitEncode gates).length := by
    change (delimit (bitEncode (live,count,ok)) ++ bitEncode gates).length = _
    rw [List.length_append, length_delimit]
  rw [hCode, state_size]
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

private theorem time_natLe : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  have h := isPolyTime_comp' StreamingNumbers.time_not (isPolyTime_comp' isPolyTime_natLt
    (isPolyTime_swap : IsPolyTime (Prod.swap : ℕ × ℕ → ℕ × ℕ)))
  convert h using 1
  funext p
  change decide (p.1 ≤ p.2) = !decide (p.2 < p.1)
  by_cases within : p.1 ≤ p.2
  · simp [within, Nat.not_lt.mpr within]
  · simp [within, Nat.lt_of_not_ge within]

theorem isPolyTime_check : IsPolyTime check := by
  let Input := (ℕ × ℕ) × CodedCircuit
  have bounds : IsPolyTime (fun p : Input => p.1) := isPolyTime_fst
  have init := isPolyTime_comp' isPolyTime_fst bounds
  have limit := isPolyTime_comp' isPolyTime_snd bounds
  have circuit : IsPolyTime (fun p : Input => p.2) := isPolyTime_snd
  have gates := isPolyTime_comp' isPolyTime_fst circuit
  have output := isPolyTime_comp' isPolyTime_snd circuit
  have state := isPolyTime_pair init
    (isPolyTime_pair (isPolyTime_const (0 : ℕ)) (isPolyTime_const true))
  have folded := isPolyTime_comp' time_fold (isPolyTime_pair state gates)
  have live := isPolyTime_comp' isPolyTime_fst folded
  have tail := isPolyTime_comp' isPolyTime_snd folded
  have count := isPolyTime_comp' isPolyTime_fst tail
  have ok := isPolyTime_comp' isPolyTime_snd tail
  have within := isPolyTime_comp' time_natLe (isPolyTime_pair count limit)
  have outOk := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair output live)
  have boundsOk := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair within outOk)
  have result := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair boundsOk ok)
  exact result

theorem check_eq_wellFormed (n limit : ℕ) (c : CodedCircuit) :
    check ((n,limit),c) = wellFormed n limit (decodeCircuit c) := by
  unfold check
  rw [fold_eq]
  simp [wellFormed, decodeCircuit]

end OMA.GapCodedWellFormed

/- From GapCodedSamples. -/

/- Polynomial-time checking of a coded circuit against labeled samples. -/

namespace OMA.GapCodedSamples

open ComplexityTheory BitstringEncoding
open OMA.GapCodedEvaluator
open OMA.GapConsistencyLanguage (Sample)
open OMA.PolyTimeLib OMA.R1TypedLists OMA.R1ListMapWithTime

def agrees (p : CodedCircuit × Sample) : Bool := eval (p.1,p.2.1) == p.2.2

def check (p : CodedCircuit × List Sample) : Bool :=
  p.2.all (fun sample => agrees (p.1,sample))

private theorem time_agrees : IsPolyTime agrees := by
  have circuit : IsPolyTime (fun p : CodedCircuit × Sample => p.1) := isPolyTime_fst
  have sample : IsPolyTime (fun p : CodedCircuit × Sample => p.2) := isPolyTime_snd
  have bits := isPolyTime_comp' isPolyTime_fst sample
  have label := isPolyTime_comp' isPolyTime_snd sample
  have actual := isPolyTime_comp' isPolyTime_eval (isPolyTime_pair circuit bits)
  have result := isPolyTime_comp' StreamingNumbers.time_bool_eq (isPolyTime_pair actual label)
  exact result

private theorem conjunction_exact (xs : List Bool) (ok : Bool) :
    xs.foldl (fun a b => a && b) ok = (ok && xs.all id) := by
  induction xs generalizing ok with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.and_assoc]

private theorem time_all : IsPolyTime (fun xs : List Bool => xs.all id) := by
  have fold := foldl_bound_from_prefix (fun p : Bool × Bool => p.1 && p.2)
    StreamingNumbers.time_and false (Polynomial.C 1) (by
      intro p i
      generalize (p.2.take i).foldl (fun b a => b && a) p.1 = value
      cases value <;> simp <;> decide)
  have combined := isPolyTime_comp' fold (isPolyTime_pair (isPolyTime_const true) isPolyTime_id)
  convert combined using 1
  funext xs
  simpa using (conjunction_exact xs true).symm

theorem isPolyTime_check : IsPolyTime check := by
  have mapped := isPolyTime_mapWith agrees time_agrees (([],false) : Sample)
  have result := isPolyTime_comp' time_all mapped
  convert result using 1
  funext p
  simp [check, List.all_map]

theorem check_eq_labeledSamples (c : CodedCircuit) (samples : List Sample) :
    check (c,samples) = GapExecutableCircuit.labeledSamples (decodeCircuit c) samples := by
  simp [check, agrees, GapExecutableCircuit.labeledSamples, eval_eq_run]

end OMA.GapCodedSamples

/- From GapVerifierPolyTime. -/

/- A polynomial-time verifier for the exact framed circuit-consistency language. -/

namespace OMA.GapVerifierPolyTime

open ComplexityTheory OMA.PolyTimeLib

def verify (p : List Bool × List Bool) : Bool :=
  let frame := GapFrameTime.read p.1
  let cert := GapCircuitDecoderTime.decode p.2
  if frame.1 && cert.1 then
    GapCodedWellFormed.check ((frame.2.1,frame.2.2.1),cert.2) &&
      GapCodedSamples.check (cert.2,frame.2.2.2.2)
  else false

theorem verify_exact (p : List Bool × List Bool) :
    verify p = GapExecutableVerifier.execVerifier p := by
  unfold verify GapExecutableVerifier.execVerifier
  rw [GapFrameTime.read_exact]
  cases hf : GapSampleParser.parseFrame p.1 with
  | none => rfl
  | some f =>
    rcases f with ⟨n,s,t,samples⟩
    unfold GapExecutableCircuit.checkWitness
    rw [GapCircuitDecoderTime.decode_exact]
    rcases GapCircuitDecoderTime.decode p.2 with ⟨ok,c⟩
    cases ok <;> simp [GapCodedWellFormed.check_eq_wellFormed,
      GapCodedSamples.check_eq_labeledSamples]

theorem isPolyTime_verify : IsPolyTime verify := by
  have frame := isPolyTime_comp' GapFrameTime.isPolyTime_read
    (isPolyTime_fst (α := List Bool) (β := List Bool))
  have cert := isPolyTime_comp' GapCircuitDecoderTime.isPolyTime_decode
    (isPolyTime_snd (α := List Bool) (β := List Bool))
  have info := isPolyTime_comp' isPolyTime_snd frame
  have n := isPolyTime_comp' isPolyTime_fst info
  have tail := isPolyTime_comp' isPolyTime_snd info
  have s := isPolyTime_comp' isPolyTime_fst tail
  have samples := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd tail)
  have circuit := isPolyTime_comp' isPolyTime_snd cert
  have valid := isPolyTime_comp' GapCodedWellFormed.isPolyTime_check
    (isPolyTime_pair (isPolyTime_pair n s) circuit)
  have labeled := isPolyTime_comp' GapCodedSamples.isPolyTime_check (isPolyTime_pair circuit samples)
  have ready := isPolyTime_comp' StreamingNumbers.time_and
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst frame) (isPolyTime_comp' isPolyTime_fst cert))
  have pass := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair valid labeled)
  exact isPolyTime_ite ready pass (isPolyTime_const false)

theorem exact_H2 : R_ComplexityTheory_P_ne_NP_R3_H2_R1.H2 :=
  GapExecutableVerifier.H2_of_polytime (funext verify_exact ▸ isPolyTime_verify)

end OMA.GapVerifierPolyTime

/- From GapTensorWitness. -/

/- A timed verifier for an exact concatenation of fixed-width witnesses. -/

namespace OMA.GapTensorWitness

open ComplexityTheory OMA.PolyTimeLib
open OMA.R1TypedLists OMA.GapRecordReaderTime

def readBlock (p : ℕ × List Bool) : Bool × List Bool × List Bool :=
  if 0 < p.1 && p.1 ≤ p.2.length then
    (true,p.2.take p.1,p.2.drop p.1)
  else (false,[],[])

theorem readBlock_consumes (p : ℕ × List Bool) (h : (readBlock p).1 = true) :
    (readBlock p).2.2.length < p.2.length := by
  unfold readBlock at h ⊢
  split at h <;> rename_i cond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
    simp [cond.1,cond.2, List.length_drop]
    omega
  · contradiction

private theorem andTime {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x && g x) :=
  isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair hf hg)

theorem isPolyTime_readBlock : IsPolyTime readBlock := by
  let Input := ℕ × List Bool
  have width : IsPolyTime (fun p : Input => p.1) := isPolyTime_fst
  have length := isPolyTime_comp' StreamingNumbers.time_length
    (isPolyTime_snd (α := ℕ) (β := List Bool))
  have nonzero := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair (isPolyTime_const 0) width)
  have exceeds := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair length width)
  have fits := isPolyTime_comp' StreamingNumbers.time_not exceeds
  have good := isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair
    (GapListTakeTime.isPolyTime_take false) (R1ListLookupTime.isPolyTime_drop false))
  convert isPolyTime_ite (andTime nonzero fits) good (isPolyTime_const (false,[],[])) using 1
  funext p
  by_cases h : p.1 ≤ p.2.length <;> simp [readBlock,h, Nat.not_lt.mpr, Nat.lt_of_not_ge]

def checkBlock (p : List Bool × List Bool) : Bool :=
  let w := GapFixedWitness.unpad p.2
  w.1 && GapVerifierPolyTime.verify (p.1,w.2)

theorem isPolyTime_checkBlock : IsPolyTime checkBlock := by
  have frame : IsPolyTime (fun p : List Bool × List Bool => p.1) := isPolyTime_fst
  have w := isPolyTime_comp' GapFixedWitness.isPolyTime_unpad
    (isPolyTime_snd (α := List Bool) (β := List Bool))
  have good := isPolyTime_comp' GapVerifierPolyTime.isPolyTime_verify
    (isPolyTime_pair frame (isPolyTime_comp' isPolyTime_snd w))
  exact andTime (isPolyTime_comp' isPolyTime_fst w) good

abbrev Input := List Bool × ℕ × ℕ × List Bool

def check (p : Input) : Bool :=
  let parsed := run readBlock p.2
  parsed.1 && parsed.2.2.isEmpty && (parsed.2.1.map (fun w => checkBlock (p.1,w))).all id

theorem isPolyTime_check : IsPolyTime check := by
  have frame : IsPolyTime (fun p : Input => p.1) := isPolyTime_fst
  have args : IsPolyTime (fun p : Input => p.2) := isPolyTime_snd
  have parsed := isPolyTime_comp' (isPolyTime_run readBlock isPolyTime_readBlock readBlock_consumes) args
  have ok := isPolyTime_comp' isPolyTime_fst parsed
  have lists := isPolyTime_comp' isPolyTime_snd parsed
  have blocks := isPolyTime_comp' isPolyTime_fst lists
  have rem := isPolyTime_comp' isPolyTime_snd lists
  have empty := isPolyTime_comp' StreamingNumbers.time_not (isPolyTime_comp' isPolyTime_nonempty rem)
  have values := isPolyTime_comp' (R1ListMapWithTime.isPolyTime_mapWith checkBlock isPolyTime_checkBlock [])
    (isPolyTime_pair frame blocks)
  have all : IsPolyTime (fun xs : List Bool => xs.all id) := by
    have step : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := StreamingNumbers.time_and
    have fold := foldl_bound_from_prefix (fun p : Bool × Bool => p.1 && p.2) step false 1 (by
      intro p i
      change (BitstringEncoding.bitEncode
        ((p.2.take i).foldl (fun a b => a && b) p.1)).length ≤ _
      generalize ((p.2.take i).foldl (fun a b => a && b) p.1) = result
      cases result <;> rw [Polynomial.eval_one] <;> decide)
    have runFold := isPolyTime_comp' fold (isPolyTime_pair (isPolyTime_const true) isPolyTime_id)
    convert runFold using 1
    funext xs
    have eq (b : Bool) : xs.foldl (fun a c => a && c) b = (b && xs.all id) := by
      induction xs generalizing b with
      | nil => cases b <;> rfl
      | cons x xs ih => simp [ih, Bool.and_assoc]
    simp [eq]
  convert andTime (andTime ok empty) (isPolyTime_comp' all values) using 1
  funext p
  simp [check]

theorem records_exact (width count : ℕ) (hw : 0 < width) (bits : List Bool)
    (blocks : List (List Bool)) (rest : List Bool) :
    records readBlock width count bits = some (blocks,rest) ↔
      blocks.length = count ∧ (∀ b ∈ blocks, b.length = width) ∧
        bits = blocks.flatten ++ rest := by
  induction count generalizing bits blocks rest with
  | zero =>
    cases blocks <;> simp [records, eq_comm]
  | succ n ih =>
    constructor
    · intro h
      by_cases fits : width ≤ bits.length
      · simp only [records, readBlock, hw, fits, decide_true, Bool.true_and, if_true] at h
        cases e : records readBlock width n (bits.drop width) with
        | none => simp [e] at h
        | some u =>
          rcases u with ⟨bs, tail⟩
          have eq : (bits.take width :: bs,tail) = (blocks,rest) := by
            simpa [e] using h
          rcases Prod.mk.inj eq with ⟨rfl,rfl⟩
          obtain ⟨len,shape,suffix⟩ := (ih _ _ _).mp e
          refine ⟨by simp [len], ?_, ?_⟩
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · simp [List.length_take,Nat.min_eq_left fits]
            · exact shape b hb
          · simp only [List.flatten_cons,List.append_assoc,← suffix,List.take_append_drop]
      · simp [records,readBlock,hw,fits] at h
    · rintro ⟨len,shape,rfl⟩
      cases blocks with
      | nil => simp at len
      | cons b bs =>
        have bw : b.length = width := shape _ (by simp)
        have tail : bs.length = n := by simpa using len
        have ok : records readBlock width n (bs.flatten++rest) = some (bs,rest) :=
          (ih _ _ _).mpr ⟨tail,fun u hu => shape u (List.mem_cons_of_mem _ hu),rfl⟩
        have read : readBlock (width,b++(bs.flatten++rest)) =
            (true,b,bs.flatten++rest) := by
          simp [readBlock,hw,bw,List.take_left' bw,List.drop_left' bw]
        simp [records,List.flatten_cons,List.append_assoc,read,ok]

theorem check_exact (frame : List Bool) (width count : ℕ) (hw : 0 < width) (bits : List Bool) :
    check (frame,width,count,bits) = true ↔
      ∃ bs : List (List Bool), bs.length = count ∧
        (∀ b ∈ bs, b.length = width ∧ checkBlock (frame,b) = true) ∧ bits = bs.flatten := by
  unfold check
  rw [run_exact _ readBlock_consumes]
  cases h : records readBlock width count bits with
  | none =>
    simp only [Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨bs,len,sh,eq⟩
    have ok := (records_exact width count hw bits bs []).mpr
      ⟨len, fun b hb => (sh b hb).1, by simpa using eq⟩
    rw [h] at ok
    contradiction
  | some p =>
    rcases p with ⟨bs,tail⟩
    constructor
    · intro yes
      simp only [Bool.true_and, Bool.and_eq_true] at yes
      have htail : tail = [] := by simpa using yes.1
      subst tail
      obtain ⟨len,sh,eq⟩ := (records_exact width count hw bits bs []).mp h
      refine ⟨bs,len,fun b hb => ⟨sh b hb,?_⟩, by simpa using eq⟩
      have all := yes.2
      simpa using (List.all_eq_true.mp all) (checkBlock (frame,b)) (List.mem_map_of_mem hb)
    · rintro ⟨vs,len,sh,eq⟩
      have ok := (records_exact width count hw bits vs []).mpr
        ⟨len,fun b hb => (sh b hb).1,by simpa using eq⟩
      have same : (bs,tail) = (vs,[]) := Option.some.inj (h.symm.trans ok)
      rcases Prod.mk.inj same with ⟨rfl,rfl⟩
      simp_all [List.all_eq_true]

end OMA.GapTensorWitness

/- From GapAffineHashTime. -/

/- Polynomial-time affine hash evaluation on ordinary lists of Boolean rows. -/

namespace OMA.GapAffineHashTime

open ComplexityTheory BitstringEncoding
open OMA.PolyTimeLib OMA.R1TypedLists OMA.R1ListMapWithTime
open scoped BigOperators

abbrev ListRow := List Bool × Bool
abbrev ListSeed := List ListRow
abbrev DotState := List Bool × Bool

/-- Consume one input bit and add its product with the coefficient to the
running parity. Missing input bits are read as false. -/
def dotStep (p : DotState × Bool) : DotState :=
  let head := headTail false p.1.1
  (head.2, !(p.1.2 == (p.2 && head.1)))

def rowList (p : List Bool × ListRow) : Bool :=
  (p.2.1.foldl (fun st c => dotStep (st,c)) (p.1,p.2.2)).2

def hashList (p : ListSeed × List Bool) : List Bool :=
  p.1.map (fun row => rowList (p.2,row))

private theorem time_dotStep : IsPolyTime dotStep := by
  have state : IsPolyTime (fun p : DotState × Bool => p.1) := isPolyTime_fst
  have word := isPolyTime_comp' isPolyTime_fst state
  have parity := isPolyTime_comp' isPolyTime_snd state
  have headTailTime := isPolyTime_comp' (isPolyTime_headTail false) word
  have head := isPolyTime_comp' isPolyTime_fst headTailTime
  have tail := isPolyTime_comp' isPolyTime_snd headTailTime
  have coefficient : IsPolyTime (fun p : DotState × Bool => p.2) := isPolyTime_snd
  have product := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair coefficient head)
  have eq := isPolyTime_comp' StreamingNumbers.time_bool_eq (isPolyTime_pair parity product)
  have result := isPolyTime_pair tail (isPolyTime_comp' StreamingNumbers.time_not eq)
  exact result

private theorem dotFold_length_le (coeffs : List Bool) (st : DotState) :
    ((coeffs.foldl (fun acc c => dotStep (acc,c)) st).1).length ≤ st.1.length := by
  induction coeffs generalizing st with
  | nil => simp
  | cons coeff coeffs ih =>
    simp only [List.foldl_cons]
    apply (ih (dotStep (st,coeff))).trans
    rcases st with ⟨word, parity⟩
    cases word <;> simp [dotStep, headTail]

private theorem bit_code_length (b : Bool) : (bitEncode b).length = 1 := by
  cases b <;> rfl

private theorem bits_code_length (bits : List Bool) : (bitEncode bits).length = 3*bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    rw [code_cons, List.length_append, length_delimit, bit_code_length, ih, List.length_cons]
    omega

private theorem state_code_length (st : DotState) :
    (bitEncode st).length = 6*st.1.length+2 := by
  change (delimit (bitEncode st.1) ++ bitEncode st.2).length = _
  rw [List.length_append, length_delimit, bits_code_length, bit_code_length]
  omega

private theorem time_dotFold : IsPolyTime (fun p : DotState × List Bool =>
    p.2.foldl (fun st c => dotStep (st,c)) p.1) := by
  refine foldl_bound_from_prefix dotStep time_dotStep false Polynomial.X ?_
  intro p n
  have len := dotFold_length_le (p.2.take n) p.1
  have envelope : (bitEncode p.1).length ≤ (bitEncode p).length := by
    change (bitEncode p.1).length ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
    simp only [List.length_append, length_delimit]
    omega
  simp only [Polynomial.eval_X]
  apply le_trans _ envelope
  rw [state_code_length, state_code_length]
  omega

theorem isPolyTime_rowList : IsPolyTime rowList := by
  have word : IsPolyTime (fun p : List Bool × ListRow => p.1) := isPolyTime_fst
  have row : IsPolyTime (fun p : List Bool × ListRow => p.2) := isPolyTime_snd
  have coeffs := isPolyTime_comp' isPolyTime_fst row
  have offset := isPolyTime_comp' isPolyTime_snd row
  have setup := isPolyTime_pair (isPolyTime_pair word offset) coeffs
  have fold := isPolyTime_comp' time_dotFold setup
  have result := isPolyTime_comp' isPolyTime_snd fold
  exact result

/-- Evaluation is polynomial in the two ordinary list encodings. -/
theorem isPolyTime_hashList : IsPolyTime hashList := by
  have map := isPolyTime_mapWith rowList isPolyTime_rowList (([],false) : ListRow)
  have swap : IsPolyTime (Prod.swap : ListSeed × List Bool → List Bool × ListSeed) := isPolyTime_swap
  have result := isPolyTime_comp' map swap
  exact result

def toBool (b : GapAffineHash.Bit) : Bool := decide (b = 1)

def ofBool (b : Bool) : GapAffineHash.Bit := if b then 1 else 0

@[simp] theorem ofBool_toBool (b : GapAffineHash.Bit) : ofBool (toBool b) = b := by
  fin_cases b
  · change ofBool (toBool (0 : GapAffineHash.Bit)) = 0
    decide
  · change ofBool (toBool (1 : GapAffineHash.Bit)) = 1
    decide

@[simp] theorem toBool_ofBool (b : Bool) : toBool (ofBool b) = b := by
  cases b <;> decide

private theorem parity_eq (a b c : Bool) :
    ofBool (!(a == (b && c))) = ofBool b * ofBool c + ofBool a := by
  cases a <;> cases b <;> cases c <;> decide

/-- A finite field word becomes the list of its coordinates in index order. -/
def encodeWord {n : ℕ} (x : GapAffineHash.Word n) : List Bool :=
  List.ofFn (fun i => toBool (x i))

def encodeSeed {width buckets : ℕ} (s : GapAffineHash.Seed width buckets) : ListSeed :=
  List.ofFn (fun i => (encodeWord (s i).1, toBool (s i).2))

private theorem dotFold_ofFn (n : ℕ) (coeffs word : Fin n → Bool) (a : Bool) :
    ofBool ((List.ofFn coeffs).foldl (fun st c => dotStep (st,c)) (List.ofFn word,a)).2 =
      (∑ i, ofBool (coeffs i)*ofBool (word i)) + ofBool a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.foldl_cons]
    change ofBool ((List.ofFn (fun i : Fin n => coeffs i.succ)).foldl
      (fun st c => dotStep (st,c))
      (List.ofFn (fun i : Fin n => word i.succ), !(a == (coeffs 0 && word 0)))).2 = _
    rw [ih, parity_eq, Fin.sum_univ_succ]
    ring

/-- On rows of the specified common width, the list evaluator gives the
same output as the finite-field affine map. -/
theorem hashList_encode {width buckets : ℕ} (s : GapAffineHash.Seed width buckets)
    (x : GapAffineHash.Word width) :
    hashList (encodeSeed s, encodeWord x) = encodeWord (GapAffineHash.hash s x) := by
  unfold hashList encodeSeed encodeWord
  rw [List.map_ofFn]
  congr 1
  funext i
  have h := dotFold_ofFn width (fun j => toBool ((s i).1 j)) (fun j => toBool (x j)) (toBool (s i).2)
  simp only [ofBool_toBool] at h
  change rowList (encodeWord x, (encodeWord (s i).1, toBool (s i).2)) =
    toBool (GapAffineHash.rowValue (s i) x)
  exact (toBool_ofBool _).symm.trans (congrArg toBool h)

end OMA.GapAffineHashTime

/- From GapTensorCardinality. -/

/- Exact enumeration of accepted tensor witnesses by independent blocks. -/

namespace OMA.GapTensorCardinality

open OMA.GapTensorWitness

abbrev Block (frame : List Bool) (width : ℕ) :=
  {b : List Bool // b.length = width ∧ checkBlock (frame,b) = true}

abbrev Accepted (frame : List Bool) (width count : ℕ) :=
  {bits : List Bool // check (frame,width,count,bits) = true}

def encode (frame : List Bool) (width count : ℕ) (hw : 0 < width)
    (blocks : Fin count → Block frame width) : Accepted frame width count := by
  let bs := List.ofFn (fun i => (blocks i).1)
  refine ⟨bs.flatten,(check_exact frame width count hw _).mpr ⟨bs,by simp [bs],?_,rfl⟩⟩
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  exact (blocks i).2

theorem encode_injective (frame : List Bool) (width count : ℕ) (hw : 0 < width) :
    Function.Injective (encode frame width count hw) := by
  intro a b eq
  let as := List.ofFn (fun i => (a i).1)
  let bs := List.ofFn (fun i => (b i).1)
  have flat : as.flatten = bs.flatten := congrArg Subtype.val eq
  have lengthAll (f : Fin count → Block frame width) :
      ∀ x ∈ List.ofFn (fun i => (f i).1), x.length = width := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (f i).2.1
  have ha := (records_exact width count hw as.flatten as []).mpr
    ⟨by simp [as],lengthAll a,by simp⟩
  have hb := (records_exact width count hw bs.flatten bs []).mpr
    ⟨by simp [bs],lengthAll b,by simp⟩
  rw [flat,hb] at ha
  have same : bs = as := congrArg Prod.fst (Option.some.inj ha)
  funext i
  apply Subtype.ext
  have values := congrArg (fun xs : List (List Bool) => xs[i.val]?) same
  simpa [as,bs,i.isLt, List.getElem?_eq_getElem] using values.symm

theorem encode_surjective (frame : List Bool) (width count : ℕ) (hw : 0 < width) :
    Function.Surjective (encode frame width count hw) := by
  intro bits
  obtain ⟨bs,len,sh,eq⟩ := (check_exact frame width count hw _).mp bits.2
  let blocks (i : Fin count) : Block frame width :=
    ⟨bs[i.val]'(by omega), sh _ (List.getElem_mem _)⟩
  refine ⟨blocks, Subtype.ext ?_⟩
  change (List.ofFn (fun i => (blocks i).1)).flatten = bits.1
  rw [eq]
  congr 1
  apply List.ext_getElem
  · simp [len]
  · intro i hi hj
    simp [blocks]

noncomputable def blocksEquiv (frame : List Bool) (width count : ℕ) (hw : 0 < width) :
    (Fin count → Block frame width) ≃ Accepted frame width count :=
  Equiv.ofBijective _ ⟨encode_injective frame width count hw,encode_surjective frame width count hw⟩

theorem card_accepted (frame : List Bool) (width count : ℕ) (hw : 0 < width)
    [Fintype (Block frame width)] [Fintype (Accepted frame width count)] :
    Fintype.card (Accepted frame width count) = Fintype.card (Block frame width)^count := by
  rw [← Fintype.card_congr (blocksEquiv frame width count hw), Fintype.card_fun, Fintype.card_fin]

theorem accepted_length (frame : List Bool) (width count : ℕ) (hw : 0 < width)
    (bits : Accepted frame width count) : bits.1.length = width*count := by
  obtain ⟨bs,len,sh,eq⟩ := (check_exact frame width count hw bits.1).mp bits.2
  have all : bs.flatten.length = width*bs.length := by
    clear len eq
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [List.flatten_cons,List.length_append,(sh b (by simp)).1,
        ih (fun v hv => sh v (List.mem_cons_of_mem b hv))]
      simp [Nat.mul_succ,Nat.add_comm]
  rw [eq,all,len]

end OMA.GapTensorCardinality

/- From GapHashQueryTime. -/

/- A typed query for tensor witnesses that hash to the all-false bucket. -/

namespace OMA.GapHashQueryTime

open ComplexityTheory BitstringEncoding
open OMA.PolyTimeLib OMA.R1TypedLists OMA.GapAffineHashTime

/-- Frame, unary width lane, unary tuple-count lane, and affine seed.
Only each unary lane's length is used. -/
abbrev Query := List Bool × List Bool × List Bool × ListSeed
abbrev Input := Query × List Bool

def zeroBucket (bits : List Bool) : Bool := bits.all Bool.not

def verify (p : Input) : Bool :=
  let (frame, widthLane, countLane, seed) := p.1
  !widthLane.isEmpty &&
    GapTensorWitness.check (frame, widthLane.length, countLane.length, p.2) &&
    zeroBucket (hashList (seed,p.2))

private theorem conjunction_exact (bits : List Bool) (ok : Bool) :
    bits.foldl (fun acc bit => acc && !bit) ok = (ok && zeroBucket bits) := by
  induction bits generalizing ok with
  | nil => simp [zeroBucket]
  | cons b bs ih =>
    simp only [List.foldl_cons, ih, zeroBucket, List.all_cons, Bool.and_assoc]

private theorem zeroStepTime : IsPolyTime (fun p : Bool × Bool => p.1 && !p.2) := by
  have h := isPolyTime_comp' StreamingNumbers.time_not
    (isPolyTime_snd (α := Bool) (β := Bool))
  exact isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair isPolyTime_fst h)

theorem isPolyTime_zeroBucket : IsPolyTime zeroBucket := by
  have fold := foldl_bound_from_prefix (fun p : Bool × Bool => p.1 && !p.2) zeroStepTime false 1 (by
    intro p n
    generalize (p.2.take n).foldl (fun acc bit => acc && !bit) p.1 = result
    cases result <;> rw [Polynomial.eval_one] <;> decide)
  have run := isPolyTime_comp' fold (isPolyTime_pair (isPolyTime_const true) isPolyTime_id)
  convert run using 1
  funext bits
  simpa using (conjunction_exact bits true).symm

theorem isPolyTime_verify : IsPolyTime verify := by
  have q : IsPolyTime (fun p : Input => p.1) := isPolyTime_fst
  have witness : IsPolyTime (fun p : Input => p.2) := isPolyTime_snd
  have frame := isPolyTime_comp' isPolyTime_fst q
  have lanes := isPolyTime_comp' isPolyTime_snd q
  have widthLane := isPolyTime_comp' isPolyTime_fst lanes
  have tail := isPolyTime_comp' isPolyTime_snd lanes
  have countLane := isPolyTime_comp' isPolyTime_fst tail
  have seed := isPolyTime_comp' isPolyTime_snd tail
  have width := isPolyTime_comp' StreamingNumbers.time_length widthLane
  have count := isPolyTime_comp' StreamingNumbers.time_length countLane
  have positive := isPolyTime_comp' isPolyTime_nonempty widthLane
  have tensor := isPolyTime_comp' GapTensorWitness.isPolyTime_check
    (isPolyTime_pair frame (isPolyTime_pair width (isPolyTime_pair count witness)))
  have bucket := isPolyTime_comp' isPolyTime_zeroBucket
    (isPolyTime_comp' isPolyTime_hashList (isPolyTime_pair seed witness))
  have validTensor := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair positive tensor)
  have result := isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair validTensor bucket)
  exact result

theorem zeroBucket_exact (bits : List Bool) :
    zeroBucket bits = true ↔ ∀ b ∈ bits, b = false := by
  simp [zeroBucket, List.all_eq_true]

theorem verify_exact (frame widthLane countLane : List Bool) (seed : ListSeed)
    (witness : List Bool) :
    verify ((frame,widthLane,countLane,seed),witness) = true ↔
      (0 < widthLane.length ∧
        ∃ blocks : List (List Bool), blocks.length = countLane.length ∧
          (∀ b ∈ blocks, b.length = widthLane.length ∧ GapTensorWitness.checkBlock (frame,b) = true) ∧
          witness = blocks.flatten) ∧
        (∀ b ∈ hashList (seed,witness), b = false) := by
  have positive : (!widthLane.isEmpty) = true ↔ 0 < widthLane.length := by
    cases widthLane <;> simp
  simp only [verify, Bool.and_eq_true, zeroBucket_exact]
  rw [positive]
  exact and_congr (and_congr_right fun hp =>
    GapTensorWitness.check_exact frame widthLane.length countLane.length hp witness) Iff.rfl

private theorem fixed_flatten_length (blocks : List (List Bool)) (width : ℕ)
    (lengths : ∀ b ∈ blocks, b.length = width) :
    blocks.flatten.length = width * blocks.length := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatten_cons, List.length_append, lengths b (by simp),
      ih (fun block h => lengths block (List.mem_cons_of_mem _ h)), List.length_cons, Nat.mul_succ]
    exact Nat.add_comm _ _

/-- Every accepted witness has exactly the declared tensor length. -/
theorem accepted_length (p : Input) (h : verify p = true) :
    p.2.length = p.1.2.1.length * p.1.2.2.1.length := by
  rcases p with ⟨⟨frame,widthLane,countLane,seed⟩,witness⟩
  obtain ⟨⟨_,blocks,count,each,rfl⟩,_⟩ :=
    (verify_exact frame widthLane countLane seed witness).mp h
  change blocks.flatten.length = widthLane.length * countLane.length
  rw [fixed_flatten_length blocks widthLane.length (fun b hb => (each b hb).1), count]

end OMA.GapHashQueryTime

/- From GapRawHashQuery. -/

/- Exact raw decoding and NP membership for affine tensor-witness queries. -/

namespace OMA.GapRawHashQuery

open ComplexityTheory BitstringEncoding
open OMA.PolyTimeLib OMA.R1TypedLists OMA.GapRecordReaderTime
open OMA.GapHashQueryTime (Query zeroBucket zeroBucket_exact isPolyTime_zeroBucket)
open OMA.GapAffineHashTime (ListRow ListSeed)

def encodeRow (row : ListRow) : List Bool := delimit row.1 ++ [row.2]

def encodeRows (rows : ListSeed) : List Bool := rows.flatMap encodeRow

def encode (q : Query) : List Bool :=
  delimit q.1 ++ delimit q.2.1 ++ delimit q.2.2.1 ++
    delimit (List.replicate q.2.2.2.length false) ++ encodeRows q.2.2.2

private theorem andTime {α : Type} [BitstringEncoding α] {f g : α → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x && g x) :=
  isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair hf hg)

private theorem undelimit_sound (raw payload rest : List Bool)
    (h : undelimit raw = some (payload,rest)) : raw = delimit payload ++ rest := by
  match raw with
  | [] => simp [undelimit] at h
  | false :: raw =>
    simp [undelimit] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | [true] => simp [undelimit] at h
  | true :: b :: raw =>
    cases eq : undelimit raw with
    | none => simp [undelimit, eq] at h
    | some p =>
      rcases p with ⟨bs,tail⟩
      simp [undelimit, eq] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [undelimit_sound raw bs tail eq]
      rfl
termination_by raw.length

def readField (raw : List Bool) : Bool × List Bool × List Bool :=
  let p := R1CanonicalSplitMachine.split raw
  (!p.1.isEmpty,p.1.tail,p.2)

theorem isPolyTime_readField : IsPolyTime readField := by
  have first := isPolyTime_comp' isPolyTime_fst R1CanonicalSplitMachine.isPolyTime_split
  have rest := isPolyTime_comp' isPolyTime_snd R1CanonicalSplitMachine.isPolyTime_split
  have present := isPolyTime_comp' isPolyTime_nonempty first
  have payload := isPolyTime_comp' CounterMachine.isPolyTime_tail first
  have result := isPolyTime_pair present (isPolyTime_pair payload rest)
  exact result

theorem readField_exact (raw payload rest : List Bool) :
    readField raw = (true,payload,rest) ↔ raw = delimit payload ++ rest := by
  constructor
  · intro h
    cases eq : undelimit raw with
    | none => simp [readField, R1CanonicalSplitMachine.split, eq] at h
    | some p =>
      rcases p with ⟨xs,tail⟩
      simp [readField, R1CanonicalSplitMachine.split, eq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact undelimit_sound _ _ _ eq
  · rintro rfl
    simp [readField, R1CanonicalSplitMachine.split_delimit]

def readRow : Reader Bool ListRow := fun p =>
  let field := readField p.2
  let last := headTail false field.2.2
  if field.1 && !field.2.2.isEmpty then
    (true,(field.2.1,last.1),last.2)
  else (false,([],false),[])

theorem isPolyTime_readRow : IsPolyTime readRow := by
  have f := isPolyTime_comp' isPolyTime_readField (isPolyTime_snd (α := Bool) (β := List Bool))
  have valid := isPolyTime_comp' isPolyTime_fst f
  have fields := isPolyTime_comp' isPolyTime_snd f
  have coeff := isPolyTime_comp' isPolyTime_fst fields
  have rest := isPolyTime_comp' isPolyTime_snd fields
  have hasBit := isPolyTime_comp' isPolyTime_nonempty rest
  have last := isPolyTime_comp' (isPolyTime_headTail false) rest
  have yes := isPolyTime_pair (isPolyTime_const true)
    (isPolyTime_pair (isPolyTime_pair coeff (isPolyTime_comp' isPolyTime_fst last))
      (isPolyTime_comp' isPolyTime_snd last))
  have result := isPolyTime_ite (andTime valid hasBit) yes (isPolyTime_const (false,([],false),[]))
  exact result

theorem readRow_exact (key : Bool) (raw : List Bool) (row : ListRow) (rest : List Bool) :
    readRow (key,raw) = (true,row,rest) ↔ raw = encodeRow row ++ rest := by
  constructor
  · intro h
    rcases eq : readField raw with ⟨flag,coeff,tail⟩
    cases flag with
    | false => simp [readRow, eq] at h
    | true =>
      cases tail with
      | nil => simp [readRow, eq] at h
      | cons b tail =>
        simp [readRow, eq, headTail] at h
        obtain ⟨rfl,rfl⟩ := h
        simpa [encodeRow, List.append_assoc] using (readField_exact raw coeff (b::tail)).mp eq
  · rintro rfl
    have field := (readField_exact _ row.1 (row.2::rest)).mpr rfl
    simp [readRow, encodeRow, List.append_assoc, field, headTail]

theorem readRow_consumes (p : Bool × List Bool) (h : (readRow p).1 = true) :
    (readRow p).2.2.length < p.2.length := by
  rcases p with ⟨key,raw⟩
  rcases eq : readRow (key,raw) with ⟨ok,row,rest⟩
  simp only [eq] at h ⊢
  subst ok
  rw [(readRow_exact key raw row rest).mp eq]
  simp only [encodeRow, List.length_append, List.length_cons, List.length_nil]
  omega

theorem records_exact (n : ℕ) (raw : List Bool) (rows : ListSeed) (rest : List Bool) :
    records readRow false n raw = some (rows,rest) ↔
      rows.length = n ∧ raw = encodeRows rows ++ rest := by
  induction n generalizing raw rows rest with
  | zero => cases rows <;> simp [records, encodeRows]
  | succ n ih =>
    constructor
    · intro h
      rcases eq : readRow (false,raw) with ⟨ok,row,tail⟩
      cases ok with
      | false => simp [records, eq] at h
      | true =>
        cases next : records readRow false n tail with
        | none => simp [records, eq, next] at h
        | some p =>
          rcases p with ⟨rs,suffix⟩
          simp [records, eq, next] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨len,e⟩ := (ih tail rs suffix).mp next
          refine ⟨by simp [len], ?_⟩
          rw [(readRow_exact false raw row tail).mp eq, e]
          simp [encodeRows, List.append_assoc]
    · rintro ⟨len,rfl⟩
      cases rows with
      | nil => simp at len
      | cons row rs =>
        have count : rs.length = n := by simpa using len
        have head := (readRow_exact false (encodeRows (row::rs) ++ rest) row
          (encodeRows rs ++ rest)).mpr (by simp [encodeRows, List.append_assoc])
        have tail := (ih (encodeRows rs ++ rest) rs rest).mpr ⟨count,rfl⟩
        simp [records, head, tail]

theorem readRows_exact (n : ℕ) (raw : List Bool) (rows : ListSeed) (rest : List Bool) :
    run readRow (false,n,raw) = (true,rows,rest) ↔
      rows.length = n ∧ raw = encodeRows rows ++ rest := by
  rw [run_exact readRow readRow_consumes]
  rw [← records_exact n raw rows rest]
  cases records readRow false n raw with
  | none => simp
  | some p => rcases p with ⟨rows,rest⟩; simp

def fallback : Query := ([],[],[],[])

/-- The fourth field has one false bit per row. Trailing data is rejected. -/
def parse (raw : List Bool) : Bool × Query :=
  let f := readField raw
  let w := readField f.2.2
  let c := readField w.2.2
  let k := readField c.2.2
  let rs := run readRow (false,k.2.1.length,k.2.2)
  if f.1 && (w.1 && (c.1 && (k.1 && (zeroBucket k.2.1 && (rs.1 && rs.2.2.isEmpty))))) then
    (true,(f.2.1,w.2.1,c.2.1,rs.2.1))
  else (false,fallback)

theorem isPolyTime_parse : IsPolyTime parse := by
  have frame := isPolyTime_readField
  have frameParts := isPolyTime_comp' isPolyTime_snd frame
  have frameBits := isPolyTime_comp' isPolyTime_fst frameParts
  have width := isPolyTime_comp' isPolyTime_readField (isPolyTime_comp' isPolyTime_snd frameParts)
  have widthParts := isPolyTime_comp' isPolyTime_snd width
  have widthBits := isPolyTime_comp' isPolyTime_fst widthParts
  have count := isPolyTime_comp' isPolyTime_readField (isPolyTime_comp' isPolyTime_snd widthParts)
  have countParts := isPolyTime_comp' isPolyTime_snd count
  have countBits := isPolyTime_comp' isPolyTime_fst countParts
  have rowCount := isPolyTime_comp' isPolyTime_readField (isPolyTime_comp' isPolyTime_snd countParts)
  have rowCountParts := isPolyTime_comp' isPolyTime_snd rowCount
  have rowLane := isPolyTime_comp' isPolyTime_fst rowCountParts
  have rowLength := isPolyTime_comp' StreamingNumbers.time_length rowLane
  have rowRaw := isPolyTime_comp' isPolyTime_snd rowCountParts
  have rows := isPolyTime_comp' (isPolyTime_run readRow isPolyTime_readRow readRow_consumes)
    (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair rowLength rowRaw))
  have rowParts := isPolyTime_comp' isPolyTime_snd rows
  have rowList := isPolyTime_comp' isPolyTime_fst rowParts
  have leftover := isPolyTime_comp' isPolyTime_snd rowParts
  have empty := isPolyTime_comp' StreamingNumbers.time_not (isPolyTime_comp' isPolyTime_nonempty leftover)
  have rowOK := andTime (isPolyTime_comp' isPolyTime_fst rows) empty
  have countOK := andTime (isPolyTime_comp' isPolyTime_fst rowCount)
    (andTime (isPolyTime_comp' isPolyTime_zeroBucket rowLane) rowOK)
  have fieldsOK := andTime (isPolyTime_comp' isPolyTime_fst frame)
    (andTime (isPolyTime_comp' isPolyTime_fst width)
      (andTime (isPolyTime_comp' isPolyTime_fst count) countOK))
  have yes := isPolyTime_pair (isPolyTime_const true)
    (isPolyTime_pair frameBits (isPolyTime_pair widthBits (isPolyTime_pair countBits rowList)))
  have result := isPolyTime_ite fieldsOK yes (isPolyTime_const (false,fallback))
  convert result using 1
  funext raw
  simp [parse, Bool.not_not]

private theorem readField_progress (raw : List Bool) (h : (readField raw).1 = true) :
    raw = delimit (readField raw).2.1 ++ (readField raw).2.2 := by
  apply (readField_exact raw _ _).mp
  rw [← h]

private theorem readField_encoded (payload rest : List Bool) :
    readField (delimit payload ++ rest) = (true,payload,rest) :=
  (readField_exact _ _ _).mpr rfl

/-- On every input, the parser accepts exactly the encodings of the returned query. -/
theorem parse_exact (raw : List Bool) (q : Query) : parse raw = (true,q) ↔ raw = encode q := by
  constructor
  · intro h
    let f := readField raw
    let w := readField f.2.2
    let c := readField w.2.2
    let k := readField c.2.2
    let rs := run readRow (false,k.2.1.length,k.2.2)
    change (if f.1 && (w.1 && (c.1 && (k.1 && (zeroBucket k.2.1 && (rs.1 && rs.2.2.isEmpty)))))
      then (true,(f.2.1,w.2.1,c.2.1,rs.2.1)) else (false,fallback)) = (true,q) at h
    split at h
    · rename_i all
      have hq := (Prod.mk.inj h).2
      subst q
      simp only [Bool.and_eq_true] at all
      obtain ⟨hf, hw, hc, hk, hzeros, hrs, hrest⟩ := all
      have endOfInput : rs.2.2 = [] := List.isEmpty_iff.mp hrest
      have rowsOk : rs = (true,rs.2.1,[]) := by rw [← hrs, ← endOfInput]
      obtain ⟨len,rowsEq⟩ := (readRows_exact k.2.1.length k.2.2 rs.2.1 []).mp rowsOk
      have canonical : k.2.1 = List.replicate rs.2.1.length false := by
        rw [len]
        exact List.eq_replicate_of_mem ((zeroBucket_exact _).mp hzeros)
      have first : raw = delimit f.2.1 ++ f.2.2 := readField_progress raw hf
      have second : f.2.2 = delimit w.2.1 ++ w.2.2 := readField_progress _ hw
      have third : w.2.2 = delimit c.2.1 ++ c.2.2 := readField_progress _ hc
      have fourth : c.2.2 = delimit k.2.1 ++ k.2.2 := readField_progress _ hk
      rw [first, second, third, fourth, canonical, rowsEq]
      simp [encode, List.append_assoc]
    · simp at h
  · rintro rfl
    rcases q with ⟨frame,width,count,seed⟩
    have rows : run readRow (false,seed.length,encodeRows seed) = (true,seed,[]) :=
      (readRows_exact _ _ _ _).mpr ⟨rfl,by simp⟩
    have zeros : zeroBucket (List.replicate seed.length false) = true :=
      (zeroBucket_exact _).mpr (by simp)
    simp [parse, encode, List.append_assoc, readField_encoded, zeros, rows]

def verify (p : List Bool × List Bool) : Bool :=
  let q := parse p.1
  q.1 && GapHashQueryTime.verify (q.2,p.2)

theorem isPolyTime_verify : IsPolyTime verify := by
  have input : IsPolyTime (fun p : List Bool × List Bool => p.1) := isPolyTime_fst
  have witness : IsPolyTime (fun p : List Bool × List Bool => p.2) := isPolyTime_snd
  have parsed := isPolyTime_comp' isPolyTime_parse input
  have ok := isPolyTime_comp' isPolyTime_fst parsed
  have query := isPolyTime_comp' isPolyTime_snd parsed
  have typed := isPolyTime_comp' GapHashQueryTime.isPolyTime_verify (isPolyTime_pair query witness)
  have result := andTime ok typed
  exact result

theorem verify_encode (q : Query) (w : List Bool) :
    verify (encode q,w) = GapHashQueryTime.verify (q,w) := by
  simp [verify, (parse_exact (encode q) q).mpr rfl]

theorem accepted_length_le (raw w : List Bool) (h : verify (raw,w) = true) :
    w.length ≤ raw.length^2 := by
  rcases eq : parse raw with ⟨ok,q⟩
  cases ok with
  | false => simp [verify, eq] at h
  | true =>
    have hw : GapHashQueryTime.verify (q,w) = true := by simpa [verify, eq] using h
    have length := GapHashQueryTime.accepted_length (q,w) hw
    have encoding := (parse_exact raw q).mp eq
    have width : q.2.1.length ≤ raw.length := by
      rw [encoding]
      simp only [encode, List.length_append, length_delimit]
      omega
    have count : q.2.2.1.length ≤ raw.length := by
      rw [encoding]
      simp only [encode, List.length_append, length_delimit]
      omega
    change w.length = q.2.1.length * q.2.2.1.length at length
    rw [length, pow_two]
    exact Nat.mul_le_mul width count

noncomputable def language : DecisionProblem := fun raw => by
  classical
  exact decide (∃ w : List Bool, verify (raw,w) = true)

theorem language_mem_NP : language ∈ NP := by
  refine ⟨Polynomial.X^2,verify,isPolyTime_verify,?_⟩
  intro raw
  simp only [language, decide_eq_true_eq, Polynomial.eval_pow, Polynomial.eval_X]
  exact ⟨fun ⟨w,h⟩ => ⟨w,accepted_length_le raw w h,h⟩, fun ⟨w,_,h⟩ => ⟨w,h⟩⟩

theorem language_encode (q : Query) :
    language (encode q) = true ↔ ∃ w : List Bool, GapHashQueryTime.verify (q,w) = true := by
  simp only [language, decide_eq_true_eq, verify_encode]

end OMA.GapRawHashQuery

/- From GapTensorHash. -/

/- The finite-field witnesses match the raw tensor verifier and its oracle query. -/

namespace OMA.GapTensorHash

open Finset GapAffineHash GapAffineHashTime GapTensorWitness GapTensorCardinality

def wordEquiv (w : ℕ) : Word w ≃ {bits : List Bool // bits.length = w} where
  toFun x := ⟨encodeWord x, List.length_ofFn⟩
  invFun b i := ofBool (b.1[i.val]'(by rw [b.2]; exact i.isLt))
  left_inv x := by funext i; simp [encodeWord]
  right_inv b := by
    apply Subtype.ext
    apply List.ext_getElem
    · simpa [encodeWord] using b.2.symm
    · intro i hi hj
      simp [encodeWord]

noncomputable def base (frame : List Bool) (width : ℕ) : Finset (Word width) := by
  classical
  exact univ.filter (fun w => checkBlock (frame,encodeWord w) = true)

noncomputable def tensor (frame : List Bool) (width count : ℕ) : Finset (Word (width*count)) := by
  classical
  exact univ.filter (fun w => check (frame,width,count,encodeWord w) = true)

private theorem card_base (frame : List Bool) (width : ℕ) [Fintype (Block frame width)] :
    (base frame width).card = Fintype.card (Block frame width) := by
  classical
  let eq : {x : Word width // x ∈ base frame width} ≃ Block frame width := {
    toFun x := ⟨encodeWord x.1,List.length_ofFn,by simpa [base] using x.2⟩
    invFun b := ⟨(wordEquiv width).symm ⟨b.1,b.2.1⟩,by
      have roundTrip := congrArg Subtype.val ((wordEquiv width).apply_symm_apply ⟨b.1,b.2.1⟩)
      change encodeWord ((wordEquiv width).symm ⟨b.1,_⟩) = b.1 at roundTrip
      simpa [base,roundTrip] using b.2.2⟩
    left_inv x := by
      apply Subtype.ext
      exact (wordEquiv width).symm_apply_apply x.1
    right_inv b := by
      apply Subtype.ext
      exact congrArg (fun x : {bits : List Bool // bits.length = width} => x.1)
        ((wordEquiv width).apply_symm_apply ⟨b.1,b.2.1⟩) }
  exact (Fintype.card_coe _).symm.trans (Fintype.card_congr eq)

private theorem card_tensor (frame : List Bool) (width count : ℕ) (hw : 0 < width)
    [Fintype (Accepted frame width count)] :
    (tensor frame width count).card = Fintype.card (Accepted frame width count) := by
  classical
  let eq : {x : Word (width*count) // x ∈ tensor frame width count} ≃
      Accepted frame width count := {
    toFun x := ⟨encodeWord x.1,by simpa [tensor] using x.2⟩
    invFun b := ⟨(wordEquiv (width*count)).symm ⟨b.1,accepted_length frame width count hw b⟩,by
      have roundTrip := congrArg Subtype.val ((wordEquiv (width*count)).apply_symm_apply
        ⟨b.1,accepted_length frame width count hw b⟩)
      change encodeWord ((wordEquiv (width*count)).symm ⟨b.1,_⟩) = b.1 at roundTrip
      simpa [tensor,roundTrip] using b.2⟩
    left_inv x := by
      apply Subtype.ext
      exact (wordEquiv (width*count)).symm_apply_apply x.1
    right_inv b := by
      apply Subtype.ext
      exact congrArg (fun x : {bits : List Bool // bits.length = width*count} => x.1)
        ((wordEquiv (width*count)).apply_symm_apply ⟨b.1,accepted_length frame width count hw b⟩) }
  exact (Fintype.card_coe _).symm.trans (Fintype.card_congr eq)

theorem tensor_card (frame : List Bool) (width count : ℕ) (hw : 0 < width) :
    (tensor frame width count).card = (base frame width).card^count := by
  classical
  letI : Finite (Block frame width) :=
    Finite.of_injective (fun b : Block frame width => (wordEquiv width).symm ⟨b.1,b.2.1⟩)
      (fun a b h => Subtype.ext (congrArg (fun x : {bits : List Bool // bits.length = width} => x.1)
        ((wordEquiv width).symm.injective h)))
  letI : Fintype (Block frame width) := Fintype.ofFinite _
  letI : Fintype (Accepted frame width count) := Fintype.ofEquiv _ (blocksEquiv frame width count hw)
  rw [card_tensor frame width count hw,card_accepted frame width count hw,card_base]

private theorem zeroBucket_word {n : ℕ} (word : Word n) :
    GapHashQueryTime.zeroBucket (encodeWord word) = true ↔ word = 0 := by
  rw [GapHashQueryTime.zeroBucket_exact]
  constructor
  · intro h
    funext i
    have hz : toBool (word i) = false := h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have h' := congrArg ofBool hz
    calc
      word i = ofBool false := by simpa only [ofBool_toBool] using h'
      _ = (0 : Word n) i := rfl
  · rintro rfl b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    change toBool (0 : Bit) = false
    decide

def query (frame : List Bool) (width count : ℕ) {buckets : ℕ}
    (seed : Seed (width*count) buckets) : GapHashQueryTime.Query :=
  (frame,List.replicate width false,List.replicate count false,encodeSeed seed)

theorem query_correct (frame : List Bool) (width count : ℕ) (hw : 0 < width) {buckets : ℕ}
    (seed : Seed (width*count) buckets) :
    GapRawHashQuery.language (GapRawHashQuery.encode (query frame width count seed)) = true ↔
      ∃ w ∈ tensor frame width count, hash seed w = 0 := by
  rw [GapRawHashQuery.language_encode]
  constructor
  · rintro ⟨raw,h⟩
    have checked : check (frame,width,count,raw) = true := by
      have h' := h
      simp only [GapHashQueryTime.verify, query, List.length_replicate, Bool.and_eq_true] at h'
      exact h'.1.2
    let a : Accepted frame width count := ⟨raw,checked⟩
    have len := accepted_length frame width count hw a
    let w := (wordEquiv (width*count)).symm ⟨raw,len⟩
    have encode : encodeWord w = raw :=
      congrArg Subtype.val ((wordEquiv (width*count)).apply_symm_apply ⟨raw,len⟩)
    refine ⟨w,by simp [tensor,encode,checked],?_⟩
    have zero : GapHashQueryTime.zeroBucket (hashList (encodeSeed seed,raw)) = true := by
      simp only [GapHashQueryTime.verify,query,List.length_replicate,Bool.and_eq_true] at h
      exact h.2
    rwa [← encode,hashList_encode,zeroBucket_word] at zero
  · rintro ⟨w,mem,zero⟩
    have checked : check (frame,width,count,encodeWord w) = true := by simpa [tensor] using mem
    refine ⟨encodeWord w,?_⟩
    have nonempty : (List.replicate width false).isEmpty = false := by
      cases width <;> simp_all
    simp [GapHashQueryTime.verify,query,checked,nonempty,hashList_encode,zeroBucket_word,zero]

end OMA.GapTensorHash

/- From GapFrameThresholdSamples. -/

/- One fixed seed tuple amplifies the tensor hash test for every input frame. -/

namespace OMA.GapFrameThresholdSamples
open Finset OMA.GapAffineHash OMA.GapThresholdSamples

theorem repetition_budget (M : ℕ) :
    (Fintype.card (Fin M → Bool) : ℝ) * Real.exp (-((18*(M+1) : ℕ) : ℝ)/18) < 1 := by
  apply GapHashAmplification.logarithmic_budget
  have hpow : (1 : ℝ) ≤ 2^M := one_le_pow₀ (by norm_num)
  have hle : (2 : ℝ)^M + 1 ≤ 2^(M+1) := by rw [pow_succ]; nlinarith
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ)^M+1) hle
  rw [Real.log_pow] at hl
  have lt : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  have hm : (0 : ℝ) < M+1 := by positivity
  have mul := mul_lt_mul_of_pos_left lt hm
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at ⊢
  push_cast at hl
  nlinarith

theorem samples (M W count K : ℕ) :
    ∃ sample : Fin (18*(M+1)) → Seed (W*count) K, ∀ frame : Fin M → Bool,
      let F := OMA.GapTensorHash.tensor (List.ofFn frame) W count
      (4*F.card ≤ 2^K →
        2*((univ : Finset (Fin (18*(M+1)))).filter (fun j => sample j ∈ hits F)).card < 18*(M+1)) ∧
      (2*2^K ≤ F.card →
        18*(M+1) < 2*((univ : Finset (Fin (18*(M+1)))).filter (fun j => sample j ∈ hits F)).card) := by
  have h := OMA.GapThresholdSamples.samples (I := Fin M → Bool) (W*count) K (18*(M+1))
    (by positivity) (fun frame => OMA.GapTensorHash.tensor (List.ofFn frame) W count)
    (repetition_budget M)
  exact h

end OMA.GapFrameThresholdSamples

/- From GapRawQueryCircuit. -/

/- Fix the auxiliary fields of an affine hash query using two constant gates. -/

namespace OMA.GapRawQueryCircuit

open ComplexityTheory BitstringEncoding OMA.GapLocalCompiler
open OMA.GapAffineHashTime (ListSeed)

def trailer (widthLane countLane : List Bool) (seed : ListSeed) : List Bool :=
  delimit widthLane ++ delimit countLane ++
    delimit (List.replicate seed.length false) ++ GapRawHashQuery.encodeRows seed

def rawLength (M : ℕ) (widthLane countLane : List Bool) (seed : ListSeed) : ℕ :=
  2*M+1+(trailer widthLane countLane seed).length

theorem encode_length (frame widthLane countLane : List Bool) (seed : ListSeed) :
    (GapRawHashQuery.encode (frame,widthLane,countLane,seed)).length =
      rawLength frame.length widthLane countLane seed := by
  simp [GapRawHashQuery.encode, trailer, rawLength, List.length_append, length_delimit, Nat.add_assoc]

private theorem encodeRows_length_uniform (seed : ListSeed) (W : ℕ)
    (shape : ∀ row ∈ seed, row.1.length = W) :
    (GapRawHashQuery.encodeRows seed).length = seed.length*(2*W+2) := by
  induction seed with
  | nil => simp [GapRawHashQuery.encodeRows]
  | cons row rest ih =>
    have head := shape row List.mem_cons_self
    have tail := ih (fun r h => shape r (List.mem_cons_of_mem _ h))
    change (GapRawHashQuery.encodeRow row ++ GapRawHashQuery.encodeRows rest).length =
      (row::rest).length*(2*W+2)
    simp only [GapRawHashQuery.encodeRow, List.length_append, length_delimit,
      List.length_cons, List.length_nil, head, tail, Nat.succ_mul]
    omega

/-- The raw arity depends only on the lane lengths and the dimensions of a uniform seed. -/
theorem rawLength_uniform (M : ℕ) (widthLane countLane : List Bool) (seed : ListSeed)
    (W : ℕ) (shape : ∀ row ∈ seed, row.1.length = W) :
    rawLength M widthLane countLane seed =
      2*M + 2*widthLane.length + 2*countLane.length + 4 + seed.length*(2*W+4) := by
  simp only [rawLength, trailer, List.length_append, length_delimit, List.length_replicate,
    encodeRows_length_uniform seed W shape]
  simp only [Nat.mul_add]
  omega

private def constPort (b : Bool) : Port := .inr (if b then 1 else 0)

private def ports (M : ℕ) (widthLane countLane : List Bool) (seed : ListSeed) : List Port :=
  (List.range M).flatMap (fun i => [constPort true, .inl i]) ++
  [constPort false] ++ (trailer widthLane countLane seed).map constPort

private theorem ports_valid (M : ℕ) (widthLane countLane : List Bool) (seed : ListSeed) :
    validPorts M 2 (ports M widthLane countLane seed) := by
  constructor
  · intro i hi
    simp only [ports, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at hi
    rcases hi with (⟨j,hj,he⟩ | he) | ⟨b,_,he⟩
    · simp [constPort] at he
      simpa [he] using List.mem_range.mp hj
    · simp [constPort] at he
    · simp [constPort] at he
  · intro i hi
    simp only [ports, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at hi
    rcases hi with (⟨j,_,he⟩ | he) | ⟨b,_,he⟩
    · simp [constPort] at he
      omega
    · simp [constPort] at he
      omega
    · cases b <;> simp [constPort] at he <;> omega

private theorem ports_length (M : ℕ) (widthLane countLane : List Bool) (seed : ListSeed) :
    (ports M widthLane countLane seed).length = rawLength M widthLane countLane seed := by
  simp [ports, rawLength]
  omega

private theorem delimiter_form (x : List Bool) : delimit x = x.flatMap (fun b => [true,b]) ++ [false] := by
  induction x with
  | nil => rfl
  | cons b rest ih => simp [delimit, ih]

private theorem map_indices (x : List Bool) :
    (List.range x.length).map (fun i => x[i]?.getD false) = x := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem?_eq_getElem hj]

private theorem ports_run (x widthLane countLane : List Bool) (seed : ListSeed) :
    (ports x.length widthLane countLane seed).map (readPort x [false,true]) =
      GapRawHashQuery.encode (x,widthLane,countLane,seed) := by
  have val (b : Bool) : readPort x [false,true] (constPort b) = b := by cases b <;> rfl
  have tail : ((trailer widthLane countLane seed).map constPort).map (readPort x [false,true]) =
      trailer widthLane countLane seed := by
    simp [List.map_map, Function.comp_def, val]
  have bits : ((List.range x.length).flatMap (fun i => [constPort true, .inl i])).map
      (readPort x [false,true]) = x.flatMap (fun b => [true,b]) := by
    calc
      _ = (List.range x.length).flatMap (fun i => [true,x[i]?.getD false]) := by
        simp [List.map_flatMap, readPort, constPort]
      _ = ((List.range x.length).map (fun i => x[i]?.getD false)).flatMap
          (fun b => [true,b]) := by rw [List.flatMap_map]
      _ = _ := by rw [map_indices]
  simp only [ports, List.map_append, List.map_cons, List.map_nil, val, bits, tail]
  rw [← delimiter_form x]
  simp [GapRawHashQuery.encode, trailer, List.append_assoc]

private def constants (M : ℕ) : MultiCircuit :=
  ([(fun _ _ => false,0,0),(fun _ _ => true,0,0)], [M,M+1])

private theorem constants_valid (M : ℕ) (hM : 0 < M) : validMulti M (constants M) := by
  constructor
  · intro i hi
    simp [constants] at hi ⊢
    rcases hi with rfl | rfl <;> omega
  · intro i hi
    have bound : i < 2 := hi
    interval_cases i <;> simp [constants, hM]

private theorem constants_run (x : List Bool) :
    runMulti (constants x.length) x = [false,true] := by
  simp [constants, runMulti, runGates, List.append_assoc]

/-- Restrict any circuit at the raw query arity to its varying frame field. -/
theorem restrict (M : ℕ) (hM : 0 < M) (widthLane countLane : List Bool) (seed : ListSeed)
    (c : Circuit) (hc : valid (rawLength M widthLane countLane seed) c) :
    ∃ d : Circuit, valid M d ∧ d.1.length ≤ 2+c.1.length ∧
      ∀ x : List Bool, x.length = M →
        run d x = run c (GapRawHashQuery.encode (x,widthLane,countLane,seed)) := by
  let ps := ports M widthLane countLane seed
  have validP : validPorts M (constants M).2.length ps := ports_valid M widthLane countLane seed
  have validC : valid ps.length c := (ports_length M widthLane countLane seed).symm ▸ hc
  obtain ⟨joined, hj, hsize, houtputs, hrun⟩ :=
    appendCircuit GapInsertion.solution (constants_valid M hM) validP validC
  have atLast : 2 < joined.2.length := by change joined.2.length = 2+1 at houtputs; omega
  let d : Circuit := (joined.1,joined.2[2])
  refine ⟨d,⟨hj.1 _ (List.getElem_mem _),hj.2⟩,hsize,?_⟩
  intro x hx
  have hcs : runMulti (constants M) x = [false,true] := hx ▸ constants_run x
  have evalPorts : ps.map (readPort x [false,true]) =
      GapRawHashQuery.encode (x,widthLane,countLane,seed) := by
    simpa only [ps, hx] using ports_run x widthLane countLane seed
  have output : (runMulti joined x)[2]? = some (run d x) := by
    simp [runMulti, run, d, atLast]
  rw [hrun x hx, hcs, evalPorts] at output
  simpa using output.symm

abbrev NPPoly : Prop :=
  ∀ L : DecisionProblem, L ∈ NP →
    ∃ A d : ℕ, ∀ n : ℕ, 0 < n →
      ∃ c : Circuit, valid n c ∧ c.1.length ≤ A*(n+1)^d ∧
        ∀ x : List Bool, x.length = n → run c x = L x

/-- A deterministic decision procedure is an NP verifier with the empty witness. -/
theorem np_of_polytime (L : DecisionProblem) (timed : IsPolyTime L) : L ∈ NP := by
  let verify : List Bool × List Bool → Bool := fun p => L p.1
  have verifyTime : IsPolyTime verify :=
    OMA.PolyTimeLib.isPolyTime_comp' timed OMA.PolyTimeLib.isPolyTime_fst
  refine ⟨0,verify,verifyTime,fun x => ?_⟩
  constructor
  · intro yes
    exact ⟨[],by simp,yes⟩
  · rintro ⟨_,_,yes⟩
    exact yes

/-- An NP circuit family supplies a separate bounded frame circuit for any
fixed width lane, tuple-count lane, and affine seed. -/
theorem of_npPoly (np : NPPoly) :
    ∃ A d : ℕ, ∀ M : ℕ, 0 < M → ∀ (widthLane countLane : List Bool) (seed : ListSeed),
      ∃ c : Circuit, valid M c ∧
        c.1.length ≤ 2+A*(rawLength M widthLane countLane seed+1)^d ∧
        ∀ x : List Bool, x.length = M →
          run c x = GapRawHashQuery.language (GapRawHashQuery.encode (x,widthLane,countLane,seed)) := by
  obtain ⟨A,d,family⟩ := np GapRawHashQuery.language GapRawHashQuery.language_mem_NP
  refine ⟨A,d,?_⟩
  intro M hM widthLane countLane seed
  have positive : 0 < rawLength M widthLane countLane seed := by simp [rawLength]
  obtain ⟨raw,hraw,rawSize,rawRun⟩ := family _ positive
  obtain ⟨c,hc,size,correct⟩ := restrict M hM widthLane countLane seed raw hraw
  refine ⟨c,hc,size.trans (Nat.add_le_add_left rawSize _),?_⟩
  intro x hx
  have codeLength : (GapRawHashQuery.encode (x,widthLane,countLane,seed)).length =
      rawLength M widthLane countLane seed := by rw [encode_length,hx]
  exact (correct x hx).trans (rawRun _ codeLength)

end OMA.GapRawQueryCircuit

/- From GapMajorityCircuit. -/

/- Threshold recurrence for a polynomial-size majority-circuit construction. -/

namespace GapMajorityCircuit
open ComplexityTheory OMA.PolyTimeLib

/-- The count of true bits among a finite input prefix. -/
def trueCount (xs : List Bool) : ℕ := (xs.filter id).length

/-- The indicator that at least `j` bits of the prefix are true. -/
def threshold (xs : List Bool) (j : ℕ) : Bool := decide (j ≤ trueCount xs)

theorem count_snoc (xs : List Bool) (b : Bool) :
    trueCount (xs ++ [b]) = trueCount xs + if b then 1 else 0 := by
  cases b <;> simp [trueCount]

/-- A new counter column depends only on the old same and preceding thresholds
and the incoming bit. Threshold zero is separately always true. -/
theorem threshold_snoc (xs : List Bool) (b : Bool) (j : ℕ) (hj : 0 < j) :
    threshold (xs ++ [b]) j = (threshold xs j || (b && threshold xs (j-1))) := by
  rw [threshold, count_snoc]
  cases b with
  | false => simp [threshold]
  | true =>
    simp only [Bool.true_eq, ↓reduceIte, Bool.true_and]
    simp only [threshold, Bool.or_eq_true, decide_eq_true_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.or_eq_true]
    omega

theorem threshold_zero (xs : List Bool) : threshold xs 0 = true := by simp [threshold]

/-- Strict majority is the threshold one above half the input length. -/
theorem majority_threshold (xs : List Bool) :
    threshold xs (xs.length/2+1) = decide (xs.length/2 < trueCount xs) := by
  simp [threshold, Nat.succ_le_iff]

/-- Strict majority, stated without division for the polynomial-time test. -/
def majority (xs : List Bool) : Bool := decide (xs.length < 2 * trueCount xs)

theorem majority_exact (xs : List Bool) :
    majority xs = decide (xs.length/2 < trueCount xs) := by
  unfold majority
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem isPolyTime_trueCount : IsPolyTime trueCount := by
  have choose : IsPolyTime (fun p : Bool × Bool => p.2) := isPolyTime_snd
  have filtered := OMA.R1ListFilterTime.isPolyTime_filterWith (fun p : Bool × Bool => p.2) choose false
  have input : IsPolyTime (fun xs : List Bool => (false,xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have f := isPolyTime_comp' filtered input
  have count := isPolyTime_comp' StreamingNumbers.time_length f
  change IsPolyTime (fun xs : List Bool => (xs.filter id).length)
  exact count

theorem isPolyTime_majority : IsPolyTime majority := by
  have neg := OMA.R1ListMapTime.isPolyTime_map Bool.not StreamingNumbers.time_not false
  have opposite := isPolyTime_comp' isPolyTime_trueCount neg
  have lt := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair opposite isPolyTime_trueCount)
  convert lt using 1
  funext xs
  have split : trueCount (xs.map Bool.not) + trueCount xs = xs.length := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      cases b <;> simp [trueCount] at * <;> omega
  change decide (xs.length < 2*trueCount xs) =
    decide (trueCount (xs.map Bool.not) < trueCount xs)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- The NP circuit assumption gives polynomial-size strict majority circuits at every positive arity. -/
theorem majority_circuit (np : OMA.GapRawQueryCircuit.NPPoly) :
    ∃ A d : ℕ, ∀ k : ℕ, 0 < k →
      ∃ c : OMA.GapLocalCompiler.Circuit,
        OMA.GapLocalCompiler.valid k c ∧ c.1.length ≤ A*(k+1)^d ∧
        ∀ xs : List Bool, xs.length = k →
          OMA.GapLocalCompiler.run c xs = decide (k/2 < trueCount xs) := by
  obtain ⟨A,d,h⟩ := np majority (OMA.GapRawQueryCircuit.np_of_polytime majority isPolyTime_majority)
  refine ⟨A,d,fun k hk => ?_⟩
  obtain ⟨c,valid,size,run⟩ := h k hk
  refine ⟨c,valid,size,fun xs hx => ?_⟩
  simpa [majority_exact, hx] using run xs hx

end GapMajorityCircuit

/- From GapMajorityCompose. -/

/- Shared-input circuit batches and strict-majority output composition. -/

namespace GapMajorityCompose
open OMA.GapLocalCompiler

private theorem inputPorts (n : ℕ) (x : List Bool) (hx : x.length = n) (out : List Bool) :
    ((List.range n).map (Sum.inl : ℕ → Port)).map (readPort x out) = x := by
  simp only [List.map_map, Function.comp_def, readPort]
  rw [← hx]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem?_eq_getElem hj]

private theorem outputPorts (x out : List Bool) :
    ((List.range out.length).map (Sum.inr : ℕ → Port)).map (readPort x out) = out := by
  simp only [List.map_map, Function.comp_def, readPort]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem?_eq_getElem hj]

/-- Collect the outputs of arbitrary valid circuits over the same input. -/
theorem batch (n s : ℕ) (cs : List Circuit)
    (validAll : ∀ c ∈ cs, valid n c)
    (sizeAll : ∀ c ∈ cs, c.1.length ≤ s) :
    ∃ g : MultiCircuit, validMulti n g ∧ g.1.length ≤ cs.length*s ∧
      g.2.length = cs.length ∧
      ∀ x : List Bool, x.length = n → runMulti g x = cs.map (fun c => run c x) := by
  induction cs with
  | nil => exact ⟨([],[]), by simp [validMulti,gatesValid], by simp, by simp, by simp [runMulti]⟩
  | cons c cs ih =>
    have tailValid : ∀ d ∈ cs, valid n d := fun d hd => validAll d (by simp [hd])
    have tailSize : ∀ d ∈ cs, d.1.length ≤ s := fun d hd => sizeAll d (by simp [hd])
    obtain ⟨g,hg,hsize,hcount,hrun⟩ := ih tailValid tailSize
    let ports := (List.range n).map (Sum.inl : ℕ → Port)
    have hports : validPorts n g.2.length ports := by
      constructor
      · intro i hi
        simp only [ports, List.mem_map] at hi
        obtain ⟨j,hj,he⟩ := hi
        cases he
        exact List.mem_range.mp hj
      · intro i hi
        simp [ports] at hi
    have hportlen : ports.length = n := by simp [ports]
    obtain ⟨joined,hvalid,hcost,houtput,hcorrect⟩ :=
      appendCircuit GapInsertion.solution hg hports (hportlen.symm ▸ validAll c (by simp))
    let reordered : MultiCircuit := (joined.1, joined.2.drop g.2.length ++ joined.2.take g.2.length)
    have hro : ∀ x, x.length = n → runMulti reordered x = run c x :: cs.map (fun c => run c x) := by
      intro x hx
      have hc := hcorrect x hx
      have ht := hrun x hx
      have hlen : (runMulti g x).length = g.2.length := length_runMulti g x
      have hp : ports.map (readPort x (runMulti g x)) = x := inputPorts n x hx _
      rw [hp] at hc
      simp only [runMulti, reordered, List.map_append, List.map_drop, List.map_take]
      change (runMulti joined x).drop g.2.length ++ (runMulti joined x).take g.2.length = _
      rw [hc, hlen.symm]
      simp [ht]
    refine ⟨reordered, ?_, ?_, ?_, hro⟩
    · constructor
      · intro o ho
        have hm : o ∈ joined.2 := by
          simp only [reordered, List.mem_append] at ho
          rcases ho with h | h
          · exact List.mem_of_mem_drop h
          · exact List.mem_of_mem_take h
        exact hvalid.1 o hm
      · exact hvalid.2
    · have hc := sizeAll c (by simp)
      simp only [reordered, List.length_cons, Nat.succ_mul]
      omega
    · simp only [reordered, List.length_append, List.length_drop, List.length_take]
      rw [Nat.min_eq_left (by omega : g.2.length ≤ joined.2.length)]
      simp only [List.length_cons]
      omega

/-- Connect an arbitrary final circuit to the outputs of a shared-input batch. -/
theorem compose (n s : ℕ) (cs : List Circuit) (majority : Circuit)
    (validAll : ∀ c ∈ cs, valid n c)
    (sizeAll : ∀ c ∈ cs, c.1.length ≤ s)
    (validMajority : valid cs.length majority) :
    ∃ result : Circuit, valid n result ∧
      result.1.length ≤ cs.length*s + majority.1.length ∧
      ∀ x : List Bool, x.length = n →
        run result x = run majority (cs.map (fun c => run c x)) := by
  obtain ⟨g,hg,hsize,hcount,hrun⟩ := batch n s cs validAll sizeAll
  let ports := (List.range cs.length).map (Sum.inr : ℕ → Port)
  have hports : validPorts n g.2.length ports := by
    constructor
    · intro i hi; simp [ports] at hi
    · intro i hi
      simp only [ports, List.mem_map] at hi
      obtain ⟨j,hj,he⟩ := hi
      cases he
      have := List.mem_range.mp hj
      omega
  have hportlen : ports.length = cs.length := by simp [ports]
  obtain ⟨joined,hvalid,hcost,houtput,hcorrect⟩ :=
    appendCircuit GapInsertion.solution hg hports (hportlen.symm ▸ validMajority)
  have hlast : g.2.length < joined.2.length := by omega
  let result : Circuit := (joined.1,joined.2[g.2.length])
  refine ⟨result, ⟨hvalid.1 _ (List.getElem_mem _), hvalid.2⟩, ?_, ?_⟩
  · exact hcost.trans (Nat.add_le_add_right hsize _)
  · intro x hx
    have hlen : (runMulti g x).length = g.2.length := length_runMulti g x
    have route : ports.map (readPort x (runMulti g x)) = cs.map (fun c => run c x) := by
      rw [← hrun x hx]
      have h := outputPorts x (runMulti g x)
      rw [hlen,hcount] at h
      simpa [ports, readPort] using h
    have hselected : (runMulti joined x)[g.2.length]? = some (run result x) := by
      simp [runMulti, run, result, hlast]
    rw [hcorrect x hx, List.getElem?_append_right (by omega : (runMulti g x).length ≤ g.2.length)] at hselected
    simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hselected
    exact hselected.symm.trans (congrArg (run majority) route)

/-- A majority circuit on the collected outputs gives strict majority without
duplicating input wires or adding gates beyond those in the source circuits. -/
theorem compose_majority (n s : ℕ) (cs : List Circuit) (majority : Circuit)
    (count : cs.length = n)
    (validAll : ∀ c ∈ cs, valid n c)
    (sizeAll : ∀ c ∈ cs, c.1.length ≤ s)
    (validMajority : valid n majority)
    (correct : ∀ bits : List Bool, bits.length = n →
      run majority bits = decide (n/2 < (bits.filter id).length)) :
    ∃ result : Circuit, valid n result ∧
      result.1.length ≤ n*s + majority.1.length ∧
      ∀ x : List Bool, x.length = n →
        run result x = decide (n/2 < ((cs.map (fun c => run c x)).filter id).length) := by
  obtain ⟨result,hvalid,hsize,hresult⟩ :=
    compose n s cs majority validAll sizeAll (count.symm ▸ validMajority)
  refine ⟨result,hvalid,?_,fun x hx => ?_⟩
  · simpa [count] using hsize
  · rw [hresult x hx, correct _ (by simp [count])]


end GapMajorityCompose

/- From GapThresholdCircuit. -/

/- Strict majority of affine tensor-bucket tests on a common frame input. -/

namespace OMA.GapThresholdCircuit

open OMA.GapLocalCompiler OMA.GapAffineHash
open OMA.GapRawQueryCircuit (NPPoly rawLength rawLength_uniform)
open OMA.GapAffineHashTime (encodeSeed encodeWord)
open OMA.GapTensorHash (tensor query query_correct)

def rawSize (M width count buckets : ℕ) : ℕ :=
  2*M + 2*width + 2*count + 4 + buckets*(2*(width*count)+4)

theorem query_rawLength (M width count buckets : ℕ) (s : Seed (width*count) buckets) :
    rawLength M (List.replicate width false) (List.replicate count false) (encodeSeed s) =
      rawSize M width count buckets := by
  have shape : ∀ row ∈ encodeSeed s, row.1.length = width*count := by
    intro row hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    simp [encodeWord]
  rw [rawLength_uniform _ _ _ _ (width*count) shape]
  simp [rawSize, encodeSeed]

noncomputable def hit (frame : List Bool) (width count : ℕ) {buckets : ℕ}
    (s : Seed (width*count) buckets) : Bool := by
  classical
  exact decide (∃ w ∈ tensor frame width count, hash s w = 0)

theorem hit_exact (frame : List Bool) (width count : ℕ) {buckets : ℕ}
    (s : Seed (width*count) buckets) :
    hit frame width count s = true ↔ ∃ w ∈ tensor frame width count, hash s w = 0 := by
  simp only [hit, decide_eq_true_eq]

noncomputable def hitCount (frame : List Bool) (width count : ℕ) {buckets rounds : ℕ}
    (sample : Fin rounds → Seed (width*count) buckets) : ℕ :=
  ((List.ofFn (fun i => hit frame width count (sample i))).filter id).length

theorem hit_mem_occupancy (frame : List Bool) (width count : ℕ) {buckets : ℕ}
    (s : Seed (width*count) buckets) :
    hit frame width count s = true ↔ s ∈ GapHashOccupancy.hit Finset.univ
      (GapHashThreshold.bucketCount (tensor frame width count) GapAffineThreshold.lands) := by
  rw [hit_exact]
  simp [GapHashOccupancy.hit, GapHashThreshold.bucketCount, GapAffineThreshold.lands,
    Finset.card_pos, Finset.Nonempty]

/-- Count sample positions landing in the occupancy set, with repetition preserved. -/
theorem hitCount_card (frame : List Bool) (width count : ℕ) {buckets rounds : ℕ}
    (sample : Fin rounds → Seed (width*count) buckets) :
    hitCount frame width count sample =
      ((Finset.univ : Finset (Fin rounds)).filter (fun i =>
        sample i ∈ GapHashOccupancy.hit Finset.univ
          (GapHashThreshold.bucketCount (tensor frame width count) GapAffineThreshold.lands))).card := by
  let test (i : Fin rounds) := hit frame width count (sample i)
  have mapped : List.ofFn test = (List.finRange rounds).map test := by
    rw [← List.ofFn_id, List.map_ofFn]
    rfl
  change ((List.ofFn test).filter id).length = _
  rw [mapped, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange rounds).filter (id ∘ test)),
    List.toFinset_filter, List.toFinset_finRange]
  congr 1
  ext i
  simp [test, hit_mem_occupancy]

private theorem query_hit (frame : List Bool) (width count : ℕ) (hw : 0 < width)
    {buckets : ℕ} (s : Seed (width*count) buckets) :
    GapRawHashQuery.language (GapRawHashQuery.encode (query frame width count s)) =
      hit frame width count s :=
  Bool.eq_iff_iff.mpr ((query_correct frame width count hw s).trans (hit_exact frame width count s).symm)

/-- For a supplied family of independently chosen or repeated seeds, the
same circuit tests their strict majority on every frame of the given width. -/
theorem of_npPoly (np : NPPoly) :
    ∃ A d B e : ℕ, ∀ M width count buckets rounds : ℕ, 0 < M → 0 < width → 0 < rounds →
      ∀ sample : Fin rounds → Seed (width*count) buckets,
        ∃ c : Circuit, valid M c ∧
          c.1.length ≤ rounds*(2+A*(rawSize M width count buckets+1)^d)+B*(rounds+1)^e ∧
          ∀ frame : List Bool, frame.length = M →
            run c frame = decide (rounds/2 < hitCount frame width count sample) := by
  obtain ⟨A,d,queryCircuits⟩ := GapRawQueryCircuit.of_npPoly np
  obtain ⟨B,e,majorityCircuits⟩ := GapMajorityCircuit.majority_circuit np
  refine ⟨A,d,B,e,?_⟩
  intro M width count buckets rounds hM hw hRounds sample
  let cap := 2+A*(rawSize M width count buckets+1)^d
  have perSeed (i : Fin rounds) : ∃ c : Circuit, valid M c ∧ c.1.length ≤ cap ∧
      ∀ frame : List Bool, frame.length = M → run c frame = hit frame width count (sample i) := by
    obtain ⟨c,validC,sizeC,runC⟩ := queryCircuits M hM (List.replicate width false)
      (List.replicate count false) (encodeSeed (sample i))
    rw [query_rawLength M width count buckets (sample i)] at sizeC
    refine ⟨c,validC,sizeC,?_⟩
    intro frame hf
    exact (runC frame hf).trans (query_hit frame width count hw (sample i))
  choose c validC sizeC runC using perSeed
  let circuits : List Circuit := List.ofFn c
  have allValid : ∀ v ∈ circuits, valid M v := by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact validC i
  have allSize : ∀ v ∈ circuits, v.1.length ≤ cap := by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact sizeC i
  have nCircuits : circuits.length = rounds := List.length_ofFn
  obtain ⟨majority,validMaj,sizeMaj,runMaj⟩ := majorityCircuits rounds hRounds
  obtain ⟨g,validG,sizeG,runG⟩ := GapMajorityCompose.compose M cap circuits majority
    allValid allSize (nCircuits.symm ▸ validMaj)
  refine ⟨g,validG,?_,?_⟩
  · rw [nCircuits] at sizeG
    exact sizeG.trans (Nat.add_le_add_left sizeMaj _)
  · intro frame hf
    rw [runG frame hf, runMaj _ (by simp [nCircuits])]
    have votes : circuits.map (fun v => run v frame) =
        List.ofFn (fun i => hit frame width count (sample i)) := by
      rw [show circuits = List.ofFn c from rfl, List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      exact runC i frame hf
    rw [votes]
    rfl

end OMA.GapThresholdCircuit

/- From GapScorePanel. -/

/- A panel of nonuniform affine-hash threshold circuits on fixed-width frames. -/

namespace OMA.GapScorePanel
open OMA.GapLocalCompiler OMA.GapAffineHash OMA.GapThresholdCircuit
open OMA.GapRawQueryCircuit (NPPoly)

private theorem ofFn_get (M : ℕ) (raw : List Bool) (h : raw.length = M) :
    List.ofFn (fun i : Fin M => raw[i.val]?.getD false) = raw := by
  apply List.ext_getElem
  · simpa using h.symm
  · intro i hi hj
    simp [List.getElem?_eq_getElem hj]

/-- For every bucket width, one fixed circuit has the simultaneous low/high
threshold guarantees on all `M`-bit frames. Middle inputs are unrestricted. -/
theorem panel (np : NPPoly) :
    ∃ A d B e : ℕ, ∀ M width count K : ℕ, 0 < M → 0 < width →
      ∃ c : Circuit, valid M c ∧
        c.1.length ≤ (18*(M+1))*(2+A*(rawSize M width count K+1)^d) +
          B*(18*(M+1)+1)^e ∧
        ∀ frame : List Bool, frame.length = M →
          let F := OMA.GapTensorHash.tensor frame width count
          (4*F.card ≤ 2^K → run c frame = false) ∧
          (2*2^K ≤ F.card → run c frame = true) := by
  obtain ⟨A,d,B,e,circuit⟩ := of_npPoly np
  refine ⟨A,d,B,e,?_⟩
  intro M width count K hM hw
  obtain ⟨sample,hsample⟩ := OMA.GapFrameThresholdSamples.samples M width count K
  obtain ⟨c,hvalid,hsize,hrun⟩ := circuit M width count K (18*(M+1)) hM hw (by positivity) sample
  refine ⟨c,hvalid,hsize,?_⟩
  intro frame hf
  let f : Fin M → Bool := fun i => frame[i.val]?.getD false
  have hfn : List.ofFn f = frame := ofFn_get M frame hf
  have bounds := hsample f
  rw [hfn] at bounds
  have hcount := hitCount_card frame width count sample
  change _ ∧ _
  constructor
  · intro low
    have hlow := bounds.1 low
    change 2*((Finset.univ : Finset (Fin (18*(M+1)))).filter
      (fun j => sample j ∈ OMA.GapThresholdSamples.hits (buckets := K)
        (OMA.GapTensorHash.tensor frame width count))).card < 18*(M+1) at hlow
    rw [hrun frame hf, decide_eq_false_iff_not]
    rw [hcount]
    change ¬ 18*(M+1)/2 < ((Finset.univ : Finset (Fin (18*(M+1)))).filter
      (fun j => sample j ∈ OMA.GapThresholdSamples.hits (buckets := K)
        (OMA.GapTensorHash.tensor frame width count))).card
    omega
  · intro high
    have hhigh := bounds.2 high
    change 18*(M+1) < 2*((Finset.univ : Finset (Fin (18*(M+1)))).filter
      (fun j => sample j ∈ OMA.GapThresholdSamples.hits (buckets := K)
        (OMA.GapTensorHash.tensor frame width count))).card at hhigh
    rw [hrun frame hf, decide_eq_true_eq]
    rw [hcount]
    change 18*(M+1)/2 < ((Finset.univ : Finset (Fin (18*(M+1)))).filter
      (fun j => sample j ∈ OMA.GapThresholdSamples.hits (buckets := K)
        (OMA.GapTensorHash.tensor frame width count))).card
    omega

/-- With zero hash rows, the test is exact nonemptiness of the tensor witness
set, including the one-witness case omitted by a high-threshold promise. -/
theorem zeroBucket (np : NPPoly) :
    ∃ A d B e : ℕ, ∀ M width count : ℕ, 0 < M → 0 < width →
      ∃ c : Circuit, valid M c ∧
        c.1.length ≤ 1*(2+A*(rawSize M width count 0+1)^d) + B*(1+1)^e ∧
        ∀ frame : List Bool, frame.length = M →
          (run c frame = true ↔ (OMA.GapTensorHash.tensor frame width count).Nonempty) := by
  obtain ⟨A,d,B,e,circuit⟩ := of_npPoly np
  refine ⟨A,d,B,e,?_⟩
  intro M width count hM hw
  let sample : Fin 1 → Seed (width*count) 0 := fun _ => 0
  obtain ⟨c,hvalid,hsize,hrun⟩ := circuit M width count 0 1 hM hw (by decide) sample
  refine ⟨c,hvalid,hsize,fun frame hf => ?_⟩
  rw [hrun frame hf]
  have hzero (seed : Seed (width*count) 0) (w : Word (width*count)) : hash seed w = 0 :=
    Subsingleton.elim _ _
  simp [hitCount, List.ofFn_succ, hit_exact, hzero, Finset.Nonempty]

end OMA.GapScorePanel

/- From GapDyadicScores. -/

/- Approximate comparison from dyadic occupancy tests on tensor powers. -/

namespace OMA.GapDyadicScores

theorem last_positive (count limit : ℕ) (pass : ℕ → Bool)
    (initial : pass 0 = true) (limitRejects : 4*count ≤ 2^limit)
    (reject : ∀ i, 4*count ≤ 2^i → pass i = false)
    (accept : ∀ i, 2*2^i ≤ count → pass i = true) :
    let k := Nat.findGreatest (fun i => pass i = true) limit
    2^k < 4*count ∧ count < 4*2^k := by
  dsimp only
  let k := Nat.findGreatest (fun i => pass i = true) limit
  have yes : pass k = true := Nat.findGreatest_spec
    (P := fun i => pass i = true) (Nat.zero_le limit) initial
  have below : k ≤ limit := Nat.findGreatest_le (P := fun i => pass i = true) limit
  have strict : k < limit := by
    by_contra! h
    rw [Nat.le_antisymm below h, reject limit limitRejects] at yes
    contradiction
  refine ⟨?_,?_⟩
  · by_contra! h
    rw [reject k h] at yes
    contradiction
  · by_contra! h
    change 4*2^k ≤ count at h
    have next : pass (k+1) = true := by
      apply accept
      rw [pow_succ]
      omega
    have contradiction := Nat.le_findGreatest (P := fun i => pass i = true)
      (show k+1 ≤ limit by omega) next
    change k+1 ≤ k at contradiction
    omega

/-- Comparing the score of powered counts needs no root extraction. -/
theorem ordered_counts (k small large a b : ℕ) (hk : 0 < k)
    (left : large^(5*k) < 4*a) (right : b < 4*small^(5*k))
    (scores : a ≤ b) : (large : ℚ) < (1+1/(k : ℚ))*(small : ℚ) := by
  by_contra! separated
  have h := GapCountingAmplification.power_separation k 5 hk (small : ℚ) (large : ℚ)
    (by positivity) separated
  have h' : 32*small^(5*k) ≤ large^(5*k) := by
    norm_num at h
    exact_mod_cast h
  omega

/-- An ordering accurate to the stated multiplicative factor preserves enough
of the best candidate's decrease to run the greedy cutoff proof. -/
theorem contracts (n old good picked : ℕ) (hn : 0 < n)
    (best : (good : ℚ) ≤ (1-2*(1/(4*(n : ℚ))))*(old : ℚ))
    (nearBest : (picked : ℚ) ≤ (1+1/(8*(n : ℚ)))*(good : ℚ)) :
    (picked : ℚ) ≤ (1-1/(4*(n : ℚ)))*(old : ℚ) := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  let δ : ℚ := 1/(8*(n : ℚ))
  have pos : 0 ≤ δ := by positivity
  have e1 : 1/(4*(n : ℚ)) = 2*δ := by dsimp [δ]; field_simp; ring
  rw [e1] at best ⊢
  have bound : (1+δ)*(1-2*(2*δ)) ≤ 1-2*δ := by
    nlinarith [sq_nonneg δ]
  calc
    _ ≤ (1+δ)*(good : ℚ) := nearBest
    _ ≤ (1+δ)*((1-2*(2*δ))*(old : ℚ)) := mul_le_mul_of_nonneg_left best (by linarith)
    _ = ((1+δ)*(1-2*(2*δ)))*(old : ℚ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (by positivity)

/-- Zero is scored separately using exact witness existence. -/
def ScoreFits (k count score : ℕ) : Prop :=
  if count = 0 then score = 0 else count^(5*k) < 4*score ∧ score < 4*count^(5*k)

theorem select_contract (n old good picked goodScore pickedScore : ℕ) (hn : 0 < n)
    (goodFit : ScoreFits (8*n) good goodScore) (pickedFit : ScoreFits (8*n) picked pickedScore)
    (minimum : pickedScore ≤ goodScore)
    (best : (good : ℚ) ≤ (1-2*(1/(4*(n : ℚ))))*(old : ℚ)) :
    (picked : ℚ) ≤ (1-1/(4*(n : ℚ)))*(old : ℚ) := by
  apply contracts n old good picked hn best
  by_cases hz : picked = 0
  · subst picked
    positivity
  have pickPositive := (show picked^(5*(8*n)) < 4*pickedScore ∧
      pickedScore < 4*picked^(5*(8*n)) from by simpa [ScoreFits,hz] using pickedFit)
  have hg : good ≠ 0 := by
    intro h
    have zero : goodScore = 0 := by simpa [ScoreFits,h] using goodFit
    omega
  have goodPositive := (show good^(5*(8*n)) < 4*goodScore ∧
      goodScore < 4*good^(5*(8*n)) from by simpa [ScoreFits,hg] using goodFit)
  have h := ordered_counts (8*n) good picked pickedScore goodScore (by omega)
    pickPositive.1 goodPositive.2 minimum
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.le

/-- Zero and positive dyadic scores can both be ordered using a bounded index. -/
def weight (index : ℕ) : ℕ :=
  if index = 0 then 0 else 2^(index-1)

theorem weight_monotone : Monotone weight := by
  intro a b h
  by_cases ha : a = 0
  · simp [weight,ha]
  have hb : b ≠ 0 := by omega
  simp only [weight,ha,hb,if_false]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def rank (hasWitness : Bool) (limit : ℕ) (pass : ℕ → Bool) : ℕ :=
  if hasWitness then Nat.findGreatest (fun i => pass i = true) limit + 1 else 0

theorem rank_le (hasWitness : Bool) (limit : ℕ) (pass : ℕ → Bool) :
    rank hasWitness limit pass ≤ limit+1 := by
  cases hasWitness with
  | false => simp [rank]
  | true => simpa [rank] using Nat.findGreatest_le (P := fun i => pass i = true) limit

theorem rank_fits (k count width : ℕ) (hasWitness : Bool) (pass : ℕ → Bool)
    (covered : count ≤ 2^width) (found : hasWitness = true ↔ count ≠ 0)
    (initial : hasWitness = true → pass 0 = true)
    (reject : ∀ i, 4*count^(5*k) ≤ 2^i → pass i = false)
    (accept : ∀ i, 2*2^i ≤ count^(5*k) → pass i = true) :
    ScoreFits k count (weight (rank hasWitness (width*(5*k)+2) pass)) := by
  by_cases zero : count = 0
  · have none : hasWitness = false := by
      cases hasWitness <;> simp_all
    simp [ScoreFits,zero,rank,none,weight]
  have yes := found.mpr zero
  have bound : 4*count^(5*k) ≤ 2^(width*(5*k)+2) := by
    calc
      _ ≤ 4*(2^width)^(5*k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left covered _)
      _ = _ := by rw [pow_add,pow_mul (2 : ℕ) width (5*k)]; ring
  have good := last_positive (count^(5*k)) (width*(5*k)+2)
    pass (initial yes) bound reject accept
  simpa [ScoreFits,zero,rank,yes,weight] using And.intro good.2 good.1

end OMA.GapDyadicScores

/- From GapRankCompare. -/

/- A streaming comparison of two scores stored as flags in ascending order. -/

namespace OMA.GapRankCompare

open ComplexityTheory OMA.PolyTimeLib OMA.R1TypedLists

def update (old left right : Bool) : Bool :=
  if right then true else if left then false else old

/-- The state records whether the next bit is a right flag, the last left
flag, and the comparison after the completed pairs. -/
def step (p : (Bool × Bool × Bool) × Bool) : Bool × Bool × Bool :=
  if p.1.1 then (false,false,update p.1.2.2 p.1.2.1 p.2) else (true,p.2,p.1.2.2)

def compare (raw : List Bool) : Bool :=
  (raw.foldl (fun state bit => step (state,bit)) (false,false,true)).2.2

def flags (pairs : List (Bool × Bool)) : List Bool :=
  pairs.flatMap (fun p => [p.1,p.2])

private theorem isPolyTime_step : IsPolyTime step := by
  let D := (Bool × Bool × Bool) × Bool
  have state : IsPolyTime (fun p : D => p.1) := isPolyTime_fst
  have bit : IsPolyTime (fun p : D => p.2) := isPolyTime_snd
  have phase := isPolyTime_comp' isPolyTime_fst state
  have data := isPolyTime_comp' isPolyTime_snd state
  have left := isPolyTime_comp' isPolyTime_fst data
  have old := isPolyTime_comp' isPolyTime_snd data
  have result := isPolyTime_ite bit (isPolyTime_const true)
    (isPolyTime_ite left (isPolyTime_const false) old)
  exact isPolyTime_ite phase
    (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair (isPolyTime_const false) result))
    (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair bit old))

theorem isPolyTime_compare : IsPolyTime compare := by
  have fold := foldl_bound_from_prefix step isPolyTime_step false 7 (by
    intro p i
    rcases (p.2.take i).foldl (fun a b => step (a,b)) p.1 with ⟨u,v,w⟩
    cases u <;> cases v <;> cases w <;> norm_num <;> decide)
  have start : IsPolyTime (fun x : List Bool => ((false,false,true),x)) :=
    isPolyTime_pair (isPolyTime_const (false,false,true)) isPolyTime_id
  have run := isPolyTime_comp' fold start
  have tail := isPolyTime_comp' isPolyTime_snd run
  unfold compare
  exact isPolyTime_comp' isPolyTime_snd tail

def lastStep (p : ℕ × ℕ) (bit : Bool) : ℕ × ℕ :=
  (p.1+1,if bit then p.1+1 else p.2)

def last (xs : List Bool) : ℕ := (xs.foldl lastStep (0,0)).2

private theorem counter (xs : List Bool) (p : ℕ × ℕ) :
    (xs.foldl lastStep p).1 = p.1+xs.length := by
  induction xs generalizing p with
  | nil => simp
  | cons b xs ih => simp [List.foldl_cons,ih,lastStep,Nat.add_comm,Nat.add_left_comm]

theorem last_snoc (xs : List Bool) (b : Bool) :
    last (xs++[b]) = if b then xs.length+1 else last xs := by
  simp [last,List.foldl_append,lastStep,counter]

theorem last_le (xs : List Bool) : last xs ≤ xs.length := by
  induction xs using List.reverseRecOn with
  | nil => decide
  | append_singleton xs b ih =>
    cases b <;> simp [last_snoc] <;> omega

theorem last_le_iff (xs : List Bool) (cap : ℕ) :
    last xs ≤ cap ↔ ∀ i : ℕ, xs[i]? = some true → i+1 ≤ cap := by
  induction xs using List.reverseRecOn with
  | nil => simp [last]
  | append_singleton xs b ih =>
    rw [last_snoc]
    constructor
    · intro upper i yes
      by_cases h : i < xs.length
      · rw [List.getElem?_append_left h] at yes
        have bound : last xs ≤ cap := by
          cases b
          · simpa using upper
          · have := last_le xs
            simp only [if_true] at upper
            omega
        exact ih.mp bound i yes
      · rw [List.getElem?_append_right (Nat.le_of_not_gt h)] at yes
        have eq : i = xs.length := by
          by_contra! ne
          have large : 0 < i-xs.length := by omega
          cases d : i-xs.length <;> simp_all
        subst i
        have hb : b = true := by simpa using yes
        simpa [hb] using upper
    · intro bound
      cases b
      · simp only [Bool.false_eq_true, if_false]
        exact ih.mpr (fun i yes => bound i (by
          have hi := List.getElem?_eq_some_iff.mp yes |>.1
          rwa [List.getElem?_append_left hi]))
      · simp only [if_true]
        apply bound xs.length
        simp

theorem last_flags_rank (hasWitness : Bool) (limit : ℕ) (pass : ℕ → Bool)
    (initial : hasWitness = true → pass 0 = true)
    (none : hasWitness = false → ∀ i ≤ limit, pass i = false) :
    last (List.ofFn (fun i : Fin (limit+1) => pass i.val)) =
      GapDyadicScores.rank hasWitness limit pass := by
  let flags := List.ofFn (fun i : Fin (limit+1) => pass i.val)
  have yesIff (i : ℕ) : flags[i]? = some true ↔ i ≤ limit ∧ pass i = true := by
    by_cases h : i < limit+1
    · have hi : i < flags.length := by simpa [flags] using h
      have entry : flags[i] = pass i := by
        unfold flags
        rw [List.getElem_ofFn]
      simp only [List.getElem?_eq_getElem hi]
      simp [entry,show i ≤ limit by omega]
    · have hi : flags.length ≤ i := by simpa [flags] using (Nat.le_of_not_gt h)
      rw [List.getElem?_eq_none hi]
      simp [show ¬i ≤ limit by omega]
  change last flags = _
  cases hasWitness
  · suffices last flags ≤ 0 by simpa [GapDyadicScores.rank] using this
    apply (last_le_iff flags 0).mpr
    intro i hi
    obtain ⟨le,yes⟩ := (yesIff i).mp hi
    rw [none rfl i le] at yes
    contradiction
  · let k := Nat.findGreatest (fun i => pass i = true) limit
    change last flags = k+1
    have kpass : pass k = true := Nat.findGreatest_spec
      (P := fun i => pass i = true) (Nat.zero_le limit) (initial rfl)
    apply Nat.le_antisymm
    · apply (last_le_iff flags _).mpr
      intro i hi
      obtain ⟨le,yes⟩ := (yesIff i).mp hi
      exact Nat.succ_le_succ (Nat.le_findGreatest (P := fun j => pass j = true) le yes)
    · have le : k ≤ limit := Nat.findGreatest_le (P := fun i => pass i = true) limit
      exact (last_le_iff flags _).mp le_rfl k ((yesIff k).mpr ⟨le,kpass⟩)

theorem compare_exact (pairs : List (Bool × Bool)) :
    compare (flags pairs) = decide (last (pairs.map Prod.fst) ≤ last (pairs.map Prod.snd)) := by
  have run : (List.foldl (fun state bit => step (state,bit)) (false,false,true) (flags pairs)) =
      (false,false,decide (last (pairs.map Prod.fst) ≤ last (pairs.map Prod.snd))) := by
    induction pairs using List.reverseRecOn with
    | nil => rfl
    | append_singleton ps p ih =>
      rcases p with ⟨l,r⟩
      rw [flags, List.flatMap_append]
      change (List.foldl _ _ (flags ps ++ [l,r])) = _
      rw [List.foldl_append, ih]
      have ll := last_le (ps.map Prod.fst)
      have lr := last_le (ps.map Prod.snd)
      cases l <;> cases r <;>
        simp [step,update,last_snoc] at * <;> omega
  unfold compare
  rw [run]

end OMA.GapRankCompare

/- From GapFrameScore. -/

/- Ordered circuit flags for a dyadic consistency score on a fixed-width frame. -/

namespace OMA.GapFrameScore

open OMA.GapLocalCompiler OMA.GapTensorHash OMA.GapDyadicScores
open OMA.GapRawQueryCircuit (NPPoly)
open OMA.GapThresholdCircuit (rawSize)

def copies (n : ℕ) : ℕ := 40*n

def lastWidth (W n : ℕ) : ℕ := W*copies n+2

def gateCap (A d B e M W n : ℕ) : ℕ :=
  (18*(M+1))*(2+A*(rawSize M W (copies n) (lastWidth W n)+1)^d) +
    B*(18*(M+1)+1)^e

private theorem rawSize_mono (M W count : ℕ) : Monotone (rawSize M W count) := by
  intro left right order
  unfold rawSize
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ order) _

private theorem fits_cap (M W n K R A d B e A' d' B' e' : ℕ)
    (hK : K ≤ lastWidth W n) (hR : R ≤ 18*(M+1))
    (hA : A' ≤ A) (hd : d' ≤ d) (hB : B' ≤ B) (he : e' ≤ e) :
    R*(2+A'*(rawSize M W (copies n) K+1)^d')+B'*(R+1)^e' ≤ gateCap A d B e M W n := by
  have base : rawSize M W (copies n) K+1 ≤ rawSize M W (copies n) (lastWidth W n)+1 :=
    Nat.add_le_add_right (rawSize_mono M W (copies n) hK) 1
  have hpow : (rawSize M W (copies n) K+1)^d' ≤
      (rawSize M W (copies n) (lastWidth W n)+1)^d :=
    (Nat.pow_le_pow_left base _).trans (Nat.pow_le_pow_right (by omega) hd)
  have repeatPow : (R+1)^e' ≤ (18*(M+1)+1)^e :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right hR 1) _).trans
      (Nat.pow_le_pow_right (by omega) he)
  exact Nat.add_le_add (Nat.mul_le_mul hR (Nat.add_le_add_left (Nat.mul_le_mul hA hpow) 2))
    (Nat.mul_le_mul hB repeatPow)

private theorem threshold_score (frame : List Bool) (W n : ℕ) (hW : 0 < W) (hn : 0 < n)
    (pass : ℕ → Bool) (zeroCorrect : pass 0 = true ↔ (tensor frame W (copies n)).Nonempty)
    (positiveCorrect : ∀ K, 0 < K →
      (4*(tensor frame W (copies n)).card ≤ 2^K → pass K = false) ∧
      (2*2^K ≤ (tensor frame W (copies n)).card → pass K = true)) :
    ScoreFits (8*n) (base frame W).card
      (weight (GapRankCompare.last (List.ofFn (fun i : Fin (lastWidth W n+1) => pass i.val)))) := by
  let count := (base frame W).card
  have hcard : (tensor frame W (copies n)).card = count^(copies n) :=
    tensor_card frame W (copies n) hW
  have positive : 0 < copies n := by dsimp [copies]; omega
  have existsExactly : pass 0 = true ↔ count ≠ 0 := by
    rw [zeroCorrect, ← Finset.card_pos, hcard]
    constructor
    · intro h hz
      simp [hz, Nat.ne_of_gt positive] at h
    · intro hz
      exact Nat.pow_pos (Nat.pos_of_ne_zero hz)
  have low (K : ℕ) (h : 4*count^(copies n) ≤ 2^K) : pass K = false := by
    cases K with
    | zero =>
      have hz : count = 0 := by
        by_contra hc
        have pos : 0 < count^(copies n) := Nat.pow_pos (Nat.pos_of_ne_zero hc)
        simp only [pow_zero] at h
        omega
      cases b : pass 0 with
      | true => exact ((existsExactly.mp b) hz).elim
      | false => rfl
    | succ K =>
      apply (positiveCorrect _ (by omega)).1
      rwa [hcard]
  have high (K : ℕ) (h : 2*2^K ≤ count^(copies n)) : pass K = true := by
    cases K with
    | zero =>
      apply existsExactly.mpr
      intro hz
      simp [hz, Nat.ne_of_gt positive] at h
    | succ K =>
      apply (positiveCorrect _ (by omega)).2
      rwa [hcard]
  have noPass (h : pass 0 = false) (K : ℕ) (_ : K ≤ lastWidth W n) : pass K = false := by
    have hz : count = 0 := by
      by_contra hc
      have yes := existsExactly.mpr hc
      rw [h] at yes
      contradiction
    apply low K
    simp [hz, Nat.ne_of_gt positive]
  have covered : count ≤ 2^W :=
    (Finset.card_le_univ (base frame W)).trans_eq (GapAffineHash.card_word W)
  rw [GapRankCompare.last_flags_rank (pass 0) (lastWidth W n) pass id noPass]
  have exponent : 5*(8*n) = copies n := by simp [copies, ← Nat.mul_assoc]
  have hf := rank_fits (8*n) count W (pass 0) pass covered existsExactly id
  rw [exponent] at hf
  exact hf low high

/-- Choose one fixed set of scoring circuits for each frame width. The first
flag tests exact nonemptiness, and later flags are in increasing hash width. -/
theorem of_npPoly (np : NPPoly) :
    ∃ A d B e : ℕ, ∀ M W n : ℕ, 0 < M → 0 < W → 0 < n →
      ∃ scoring : List Circuit,
        scoring.length = lastWidth W n+1 ∧
        (∀ c ∈ scoring, valid M c) ∧ (∀ c ∈ scoring, c.1.length ≤ gateCap A d B e M W n) ∧
        ∀ frame : List Bool, frame.length = M →
          ScoreFits (8*n) (base frame W).card
            (weight (GapRankCompare.last (scoring.map (fun c => run c frame)))) := by
  obtain ⟨A₁,d₁,B₁,e₁,panel⟩ := GapScorePanel.panel np
  obtain ⟨A₀,d₀,B₀,e₀,zero⟩ := GapScorePanel.zeroBucket np
  let A := max A₀ A₁
  let d := max d₀ d₁
  let B := max B₀ B₁
  let e := max e₀ e₁
  refine ⟨A,d,B,e,?_⟩
  intro M W n hM hW hn
  obtain ⟨emptyTest,zeroValid,zeroSize,zeroRun⟩ := zero M W (copies n) hM hW
  choose threshold good size semantics using fun K => panel M W (copies n) K hM hW
  let circuit (K : ℕ) := if K=0 then emptyTest else threshold K
  let scoring : List Circuit := List.ofFn (fun i : Fin (lastWidth W n+1) => circuit i.val)
  refine ⟨scoring,List.length_ofFn,?_,?_,?_⟩
  · intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    by_cases h : i.val = 0
    · simpa [circuit,h] using zeroValid
    · simpa [circuit,h] using good i.val
  · intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    by_cases h : i.val = 0
    · simp only [circuit, h, if_true]
      apply zeroSize.trans
      exact fits_cap M W n 0 1 A d B e A₀ d₀ B₀ e₀ (Nat.zero_le _)
        (by omega) (le_max_left ..) (le_max_left ..) (le_max_left ..) (le_max_left ..)
    · simp only [circuit, h, if_false]
      apply (size i.val).trans
      exact fits_cap M W n i.val (18*(M+1)) A d B e A₁ d₁ B₁ e₁
        (Nat.lt_succ_iff.mp i.isLt) le_rfl (le_max_right ..) (le_max_right ..) (le_max_right ..) (le_max_right ..)
  · intro frame hframe
    let pass (K : ℕ) := run (circuit K) frame
    have z : pass 0 = true ↔ (tensor frame W (copies n)).Nonempty := by
      simpa [pass,circuit] using zeroRun frame hframe
    have p (K : ℕ) (hk : 0 < K) :=
      show (4*(tensor frame W (copies n)).card ≤ 2^K → pass K = false) ∧
          (2*2^K ≤ (tensor frame W (copies n)).card → pass K = true) from by
        simpa [pass,circuit,Nat.ne_of_gt hk] using semantics K frame hframe
    have flags : scoring.map (fun c => run c frame) =
        List.ofFn (fun i : Fin (lastWidth W n+1) => pass i.val) := by
      rw [show scoring = List.ofFn _ from rfl, List.map_ofFn]
      rfl
    rw [flags]
    exact threshold_score frame W n hW hn pass z p

def gateExponent (A d B e : ℕ) : ℕ :=
  max (A+27*d+34) (B+33*e)+1

/-- Under the scaled bounds, every flag has at most an exponential number
of gates with a fixed exponent coefficient independent of the frame. -/
theorem gateCap_exp (A d B e M W n m : ℕ) (hm : 0 < m) (hW : 0 < W)
    (Mbound : M ≤ 2^(15*m)) (Wbound : W ≤ 2^(3*m)) (nbound : n ≤ 2^m) :
    gateCap A d B e M W n ≤ 2^(gateExponent A d B e*m) := by
  let R := 18*(M+1)
  let Q := W*copies n
  let raw := rawSize M W (copies n) (lastWidth W n)
  let a := A+27*d
  let b := B+33*e
  let peak := max (a+34) b
  have powLe {i j : ℕ} (h : i ≤ j) : (2 : ℕ)^i ≤ 2^j :=
    Nat.pow_le_pow_right (by decide) h
  have Qbound : Q ≤ 2^(10*m) :=
    GapHashResourceBounds.tensor_width_bound n W m hm nbound Wbound
  have width : W ≤ 2^(10*m) := Wbound.trans (powLe (by omega))
  have count : copies n ≤ 2^(10*m) := by
    apply le_trans _ Qbound
    simpa [Q] using Nat.mul_le_mul_right (copies n) (show 1 ≤ W by omega)
  have rawBound : raw ≤ 2^(26*m) := by
    have estimate := GapHashResourceBounds.query_size_bound M W (copies n) Q (lastWidth W n) m hm
      Mbound width count Qbound (by rfl)
    apply le_trans _ estimate
    dsimp [raw, rawSize, Q]
    simp only [Nat.mul_add]
    omega
  have Rbound : R ≤ 2^(32*m) := by
    calc
      R = R*1 := (Nat.mul_one _).symm
      _ ≤ R*(Q+3) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := GapHashResourceBounds.sample_panel_bound M Q m hm Mbound Qbound
  have termA : A*(raw+1)^d ≤ 2^(a*m) :=
    GapHashResourceBounds.absorb_polynomial A d raw 26 m hm rawBound
  have termB : B*(R+1)^e ≤ 2^(b*m) :=
    GapHashResourceBounds.absorb_polynomial B e R 32 m hm Rbound
  have withConstants : 2+A*(raw+1)^d ≤ 2^((a+2)*m) := by
    have hpos : 0 < (2 : ℕ)^(a*m) := by positivity
    calc
      _ ≤ 4*(2 : ℕ)^(a*m) := by omega
      _ = 2^(2+a*m) := by rw [pow_add]; rfl
      _ ≤ _ := powLe (by rw [show (a+2)*m = a*m+2*m by ring]; omega)
  have first : R*(2+A*(raw+1)^d) ≤ 2^((a+34)*m) := by
    calc
      _ ≤ (2 : ℕ)^(32*m)*2^((a+2)*m) := Nat.mul_le_mul Rbound withConstants
      _ = _ := by rw [← pow_add]; congr 1; ring
  have hfirst : R*(2+A*(raw+1)^d) ≤ 2^(peak*m) :=
    first.trans (powLe (Nat.mul_le_mul_right _ (le_max_left _ _)))
  have hsecond : B*(R+1)^e ≤ 2^(peak*m) :=
    termB.trans (powLe (Nat.mul_le_mul_right _ (le_max_right _ _)))
  change R*(2+A*(raw+1)^d)+B*(R+1)^e ≤ 2^((peak+1)*m)
  calc
    _ ≤ 2*(2 : ℕ)^(peak*m) := by omega
    _ = 2^(peak*m+1) := (pow_succ' _ _).symm
    _ ≤ _ := powLe (by rw [Nat.add_mul,Nat.one_mul]; omega)

theorem of_npPoly_exp (np : NPPoly) :
    ∃ k : ℕ, ∀ M W n m : ℕ, 0 < M → 0 < W → 0 < n → 0 < m →
      M ≤ 2^(15*m) → W ≤ 2^(3*m) → n ≤ 2^m →
      ∃ scoring : List Circuit,
        scoring.length = lastWidth W n+1 ∧
        (∀ c ∈ scoring, valid M c) ∧ (∀ c ∈ scoring, c.1.length ≤ 2^(k*m)) ∧
        ∀ frame : List Bool, frame.length = M →
          ScoreFits (8*n) (base frame W).card
            (weight (GapRankCompare.last (scoring.map (fun c => run c frame)))) := by
  obtain ⟨A,d,B,e,construct⟩ := of_npPoly np
  refine ⟨gateExponent A d B e,?_⟩
  intro M W n m hM hW hn hm Mbound Wbound nbound
  obtain ⟨scoring,length,valid,size,fit⟩ := construct M W n hM hW hn
  exact ⟨scoring,length,valid,fun c hc =>
    (size c hc).trans (gateCap_exp A d B e M W n m hm hW Mbound Wbound nbound),fit⟩

end OMA.GapFrameScore

/- Construct the prepared score circuits and cover all short circuit descriptions. -/

namespace OMA.GapAnticheckerProducer

open GapLocalCompiler GapConsistencyLanguage GapHashResourceBounds
open GapAffineHash (Word)
open GapAffineHashTime (ofBool toBool encodeWord)

private def boolWord (W : ℕ) : (Fin W → Bool) ≃ Word W where
  toFun bits i := ofBool (bits i)
  invFun word i := toBool (word i)
  left_inv bits := by funext i; simp
  right_inv word := by funext i; simp

private def fieldDecode {W : ℕ} (w : Word W) : Option Circuit :=
  let raw := GapFixedWitness.unpad (encodeWord w)
  if raw.1 then GapWitnessEncoding.decode raw.2 else none

def decode (W : ℕ) (bits : Fin W → Bool) : Option Circuit :=
  fieldDecode (boolWord W bits)

private noncomputable def survivorSet (n s W : ℕ) (ps : List Sample) : Finset (Fin W → Bool) := by
  exact @Finset.filter (Fin W → Bool) (fun w =>
    ∃ c : Circuit, decode W w = some c ∧ valid n c ∧ c.1.length ≤ s ∧
      ∀ p ∈ ps, run c p.1 = p.2) (fun _ => Classical.propDecidable _) Finset.univ

private theorem mem_base_iff (n s W t : ℕ) (hn : 0 < n) (ht : 0 < t)
    (ps : List Sample) (sh : shape n t ps) (w : Word W) :
    w ∈ GapTensorHash.base (frame n s t ps) W ↔
      ∃ c : Circuit, fieldDecode w = some c ∧ valid n c ∧ c.1.length ≤ s ∧
        ∀ p ∈ ps, run c p.1 = p.2 := by
  classical
  simp only [GapTensorHash.base,Finset.mem_filter,Finset.mem_univ,true_and,
    GapTensorWitness.checkBlock,Bool.and_eq_true,GapVerifierPolyTime.verify_exact]
  have parsed := (GapSampleParser.parseFrame_exact _ n s t ps).mpr ⟨hn,ht,sh,rfl⟩
  simp only [GapExecutableVerifier.execVerifier,parsed,GapExecutableCircuit.checkWitness_exact]
  unfold fieldDecode
  by_cases ok : (GapFixedWitness.unpad (encodeWord w)).1 = true <;> simp [ok]

private theorem survivor_card (n s W t : ℕ) (hn : 0 < n) (ht : 0 < t)
    (ps : List Sample) (sh : shape n t ps) :
    (survivorSet n s W ps).card = (GapTensorHash.base (frame n s t ps) W).card := by
  classical
  let equiv := boolWord W
  have transported (b : Fin W → Bool) : b ∈ survivorSet n s W ps ↔
      equiv b ∈ GapTensorHash.base (frame n s t ps) W := by
    rw [mem_base_iff n s W t hn ht ps sh]
    simp [survivorSet, decode, equiv]
  have eq : (survivorSet n s W ps).map equiv.toEmbedding =
      GapTensorHash.base (frame n s t ps) W := by
    ext w
    rw [Finset.mem_map]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact (transported b).mp hb
    · intro h
      refine ⟨equiv.symm w,(transported _).mpr ?_,equiv.apply_symm_apply w⟩
      simpa using h
  rw [← eq, Finset.card_map]

private theorem decode_covers (W : ℕ) (c : Circuit) (fits : (GapWitnessEncoding.encode c).length < W) :
    ∃ bits, decode W bits = some c := by
  let bits := GapFixedWitness.pad W (GapWitnessEncoding.encode c)
  have len : bits.length = W := GapFixedWitness.pad_length _ _ fits
  let w := (GapTensorHash.wordEquiv W).symm ⟨bits,len⟩
  have encoded : encodeWord w = bits :=
    congrArg Subtype.val ((GapTensorHash.wordEquiv W).apply_symm_apply ⟨bits,len⟩)
  refine ⟨(boolWord W).symm w,?_⟩
  rw [decode, (boolWord W).apply_symm_apply]
  simp [fieldDecode,encoded,bits,GapFixedWitness.unpad_pad,GapWitnessEncoding.decode_encode]

/-- The compact producer interface delegates majority and comparator construction
to a separate hypothesis and supplies only the score panel and decoder coverage. -/
theorem exactCompact_H1 : OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H1_R1.H1 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H1_R1.H1
  dsimp only
  intro np
  obtain ⟨ks,scoringFamily⟩ := GapFrameScore.of_npPoly_exp np
  refine ⟨decode,ks,?_⟩
  intro q hq
  obtain ⟨start,ready⟩ := Filter.eventually_atTop.mp
    (GapAnticheckerBudget.eventually_witness_width q)
  refine ⟨max start 1,le_max_right _ _,?_⟩
  intro m hm
  let n := q*m
  let s := 2^m/(10*n)
  let W := 2^(3*m)
  have hmPos : 0 < m := by omega
  have hn : 0 < n := Nat.mul_pos (by omega) hmPos
  have hW : 0 < W := by dsimp [W]; positivity
  have width : n+3 ≤ 2^(m-1) := ready m (by omega)
  have nBound : n ≤ 2^m :=
    (show n ≤ 2^(m-1) by omega).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have sBound : s ≤ 2^m := Nat.div_le_self _ _
  constructor
  · intro c hc hcSize
    exact decode_covers W c (GapFixedWitness.witnessFitsStrict n m hn hmPos width c hc hcSize)
  · intro i hi
    let M := n+s+(i+1)+3+(i+1)*(n+1)
    have Mpos : 0 < M := by simp [M]
    have Mbound : M ≤ 2^(15*m) := frame_bound n s (i+1) m hmPos nBound sBound (by omega)
    obtain ⟨scoring,blen,sv,ss,sf⟩ := scoringFamily M W n m Mpos hW hn hmPos Mbound le_rfl nBound
    have exactLen : scoring.length = W*(40*n)+3 := by
      simpa [GapFrameScore.lastWidth,GapFrameScore.copies,Nat.mul_assoc,Nat.add_assoc] using blen
    refine ⟨scoring,exactLen,fun c hc => ⟨sv c hc,ss c hc⟩,?_⟩
    intro ps length widths
    have sh : shape n (i+1) ps := ⟨length,widths⟩
    have fit := sf (frame n s (i+1) ps) (frame_length n s (i+1) ps sh)
    rw [← survivor_card n s W (i+1) hn (by omega) ps sh] at fit
    unfold GapDyadicScores.ScoreFits at fit
    rw [show 5*(8*n) = 40*n by ring] at fit
    exact fit

end OMA.GapAnticheckerProducer

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1_H1_R1.H1 :=
  OMA.GapAnticheckerProducer.exactCompact_H1

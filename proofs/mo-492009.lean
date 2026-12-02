import OMAStatements.S_mo_492009
import Mathlib

namespace OMA.S_mo_492009

open FirstOrder Language

private def relE (M : Type) [S : lang.Structure M] (a b : M) : Prop :=
  S.RelMap (n := 2) MemRel.mem ![a, b]

private def memF {α : Type} (a b : α) : lang.Formula α :=
  BoundedFormula.rel MemRel.mem ![Term.var (Sum.inl a), Term.var (Sum.inl b)]

private def eqF {α : Type} (a b : α) : lang.Formula α :=
  BoundedFormula.equal (Term.var (Sum.inl a)) (Term.var (Sum.inl b))

private noncomputable def forall1 {α : Type} (θ : lang.Formula (α ⊕ Unit)) : lang.Formula α :=
  Formula.iAlls Unit θ

private noncomputable def exists1 {α : Type} (θ : lang.Formula (α ⊕ Unit)) : lang.Formula α :=
  Formula.iExs Unit θ

private lemma realize_memF {M : Type} [S : lang.Structure M] {α : Type} (a b : α) (v : α → M) :
    (memF a b).Realize v ↔ relE M (v a) (v b) := by
  change S.RelMap (n := 2) MemRel.mem
    (fun i : Fin 2 => (![Term.var (Sum.inl a), Term.var (Sum.inl b)] i :
      lang.Term (α ⊕ Fin 0)).realize (Sum.elim v default)) ↔ relE M (v a) (v b)
  unfold relE
  have h : (fun i : Fin 2 => (![Term.var (Sum.inl a), Term.var (Sum.inl b)] i :
      lang.Term (α ⊕ Fin 0)).realize (Sum.elim v default)) = ![v a, v b] := by
    ext i; fin_cases i <;> rfl
  rw [h]

private lemma realize_eqF {M : Type} [lang.Structure M] {α : Type} (a b : α) (v : α → M) :
    (eqF a b).Realize v ↔ v a = v b :=
  Iff.rfl

private lemma realize_forall1 {M : Type} [lang.Structure M] {α : Type}
    (θ : lang.Formula (α ⊕ Unit)) (v : α → M) :
    (forall1 θ).Realize v ↔ ∀ x : M, θ.Realize (Sum.elim v (fun _ => x)) := by
  rw [forall1, Formula.realize_iAlls]
  constructor
  · intro h x; exact h (fun _ => x)
  · intro h f
    have hf : f = fun _ => f () := by funext u; cases u; rfl
    rw [hf]; exact h (f ())

private lemma realize_exists1 {M : Type} [lang.Structure M] {α : Type}
    (θ : lang.Formula (α ⊕ Unit)) (v : α → M) :
    (exists1 θ).Realize v ↔ ∃ x : M, θ.Realize (Sum.elim v (fun _ => x)) := by
  rw [exists1, Formula.realize_iExs]
  constructor
  · rintro ⟨f, hf⟩
    have hf' : f = fun _ => f () := by funext u; cases u; rfl
    rw [hf'] at hf
    exact ⟨f (), hf⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun _ => x, hx⟩

private noncomputable def atLevelF : ℕ → ∀ {α : Type}, α → lang.Formula α
  | 0, _, x => forall1 (BoundedFormula.not (memF (Sum.inr ()) (Sum.inl x)))
  | n + 1, _, x =>
      exists1 ((atLevelF n (Sum.inr ())) ⊓
        (forall1 (BoundedFormula.iff
          (memF (Sum.inr ()) (Sum.inl (Sum.inl x)))
          (forall1 (BoundedFormula.imp
            (memF (Sum.inr ()) (Sum.inl (Sum.inr ())))
            (memF (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ())))))))))

private lemma realize_atLevelF {M : Type} [lang.Structure M] (n : ℕ) :
    ∀ {α : Type} (x : α) (v : α → M),
      (atLevelF n x).Realize v ↔ atLevel (relE M) n (v x) := by
  induction n with
  | zero =>
    intro α x v
    rw [atLevelF, atLevel, realize_forall1]
    refine forall_congr' fun y => ?_
    rw [Formula.Realize, BoundedFormula.realize_not]
    exact not_congr (realize_memF _ _ _)
  | succ n ih =>
    intro α x v
    rw [atLevelF, atLevel, realize_exists1]
    refine exists_congr fun z => ?_
    rw [Formula.Realize, BoundedFormula.realize_inf]
    refine and_congr (ih _ _) ?_
    change (forall1 _).Realize _ ↔ _
    rw [realize_forall1]
    refine forall_congr' fun y => ?_
    rw [Formula.Realize, BoundedFormula.realize_iff]
    refine iff_congr (realize_memF _ _ _) ?_
    change (forall1 _).Realize _ ↔ _
    rw [realize_forall1]
    refine forall_congr' fun t => ?_
    rw [Formula.Realize, BoundedFormula.realize_imp]
    exact imp_congr (realize_memF _ _ _) (realize_memF _ _ _)

private noncomputable def closeAll (θ : lang.Formula ℕ) : lang.Sentence :=
  Formula.iAlls θ.freeVarFinset
    (BoundedFormula.restrictFreeVar θ (fun x => (Sum.inr x : Empty ⊕ θ.freeVarFinset)))

private lemma realize_closeAll {M : Type} [lang.Structure M] [Nonempty M] (θ : lang.Formula ℕ) :
    (closeAll θ).Realize M ↔ ∀ v : ℕ → M, θ.Realize v := by
  rw [Sentence.Realize, closeAll, Formula.realize_iAlls]
  constructor
  · intro h v
    have h1 := h (fun x : θ.freeVarFinset => v x.1)
    have hiff := BoundedFormula.realize_restrictFreeVar (φ := θ) (f := fun x : θ.freeVarFinset =>
      (Sum.inr x : Empty ⊕ θ.freeVarFinset))
      (v := Sum.elim (default : Empty → M) (fun x : θ.freeVarFinset => v x.1))
      (v' := v) (xs := default) (by intro a; rfl)
    exact hiff.mp h1
  · intro h w
    classical
    obtain ⟨m₀⟩ := ‹Nonempty M›
    let v : ℕ → M := fun n => if hn : n ∈ θ.freeVarFinset then w ⟨n, hn⟩ else m₀
    have hiff := BoundedFormula.realize_restrictFreeVar (φ := θ) (f := fun x : θ.freeVarFinset =>
      (Sum.inr x : Empty ⊕ θ.freeVarFinset))
      (v := Sum.elim (default : Empty → M) w)
      (v' := v) (xs := default) (by intro a; simp [v, a.2])
    exact hiff.mpr (h v)

private noncomputable def extSentence : lang.Sentence :=
  forall1 (forall1
    (BoundedFormula.imp
      (forall1 (BoundedFormula.iff
        (memF (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))))
        (memF (Sum.inr ()) (Sum.inl (Sum.inr ())))))
      (eqF (Sum.inl (Sum.inr ())) (Sum.inr ()))))

private lemma realize_extSentence {M : Type} [lang.Structure M] :
    extSentence.Realize M ↔ ∀ x y : M, (∀ z : M, relE M z x ↔ relE M z y) → x = y := by
  rw [Sentence.Realize, extSentence, realize_forall1]
  refine forall_congr' fun x => ?_
  rw [realize_forall1]
  refine forall_congr' fun y => ?_
  rw [Formula.Realize, BoundedFormula.realize_imp]
  refine imp_congr ?_ (realize_eqF _ _ _)
  change (forall1 _).Realize _ ↔ _
  rw [realize_forall1]
  refine forall_congr' fun z => ?_
  rw [Formula.Realize, BoundedFormula.realize_iff]
  exact iff_congr (realize_memF _ _ _) (realize_memF _ _ _)

private noncomputable def finFormula (n : ℕ) (φ : lang.Formula ℕ) : lang.Formula ℕ :=
  exists1 (exists1
    ((atLevelF n (Sum.inl (Sum.inr ()))) ⊓
      (forall1 (BoundedFormula.iff
        (memF (Sum.inr ()) (Sum.inl (Sum.inr ())))
        ((memF (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ())))) ⊓
          (Formula.relabel (fun k => match k with
            | 0 => Sum.inr ()
            | 1 => Sum.inl (Sum.inl (Sum.inr ()))
            | m + 2 => Sum.inl (Sum.inl (Sum.inl m))) φ))))))

private lemma realize_finFormula {M : Type} [lang.Structure M]
    (n : ℕ) (φ : lang.Formula ℕ) (v : ℕ → M) :
    (finFormula n φ).Realize v ↔
      ∃ x s : M, atLevel (relE M) n x ∧ ∀ y : M, relE M y s ↔ relE M y x ∧ φ.Realize (args y x v) := by
  rw [finFormula, realize_exists1]
  refine exists_congr fun x => ?_
  rw [realize_exists1]
  refine exists_congr fun s => ?_
  rw [Formula.Realize, BoundedFormula.realize_inf]
  refine and_congr (realize_atLevelF n _ _) ?_
  change (forall1 _).Realize _ ↔ _
  rw [realize_forall1]
  refine forall_congr' fun y => ?_
  rw [Formula.Realize, BoundedFormula.realize_iff]
  refine iff_congr (realize_memF _ _ _) ?_
  rw [BoundedFormula.realize_inf]
  refine and_congr (realize_memF _ _ _) ?_
  change (Formula.relabel _ φ).Realize _ ↔ _
  rw [Formula.realize_relabel]
  refine iff_of_eq (congr_arg φ.Realize ?_)
  funext k
  cases k with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ m => rfl

private noncomputable def infFormula (φ : lang.Formula (Fin 1)) (ψ : lang.Formula ℕ) :
    lang.Formula ℕ :=
  let irrefl : lang.Formula ℕ :=
    forall1 (BoundedFormula.not (Formula.relabel (fun k => match k with
      | 0 => Sum.inr ()
      | 1 => Sum.inr ()
      | m + 2 => Sum.inl m) ψ))
  let trans : lang.Formula ℕ :=
    forall1 (forall1 (forall1
      (BoundedFormula.imp
        (Formula.relabel (fun k => match k with
          | 0 => Sum.inl (Sum.inl (Sum.inr ()))
          | 1 => Sum.inl (Sum.inr ())
          | m + 2 => Sum.inl (Sum.inl (Sum.inl m))) ψ)
        (BoundedFormula.imp
          (Formula.relabel (fun k => match k with
            | 0 => Sum.inl (Sum.inr ())
            | 1 => Sum.inr ()
            | m + 2 => Sum.inl (Sum.inl (Sum.inl m))) ψ)
          (Formula.relabel (fun k => match k with
            | 0 => Sum.inl (Sum.inl (Sum.inr ()))
            | 1 => Sum.inr ()
            | m + 2 => Sum.inl (Sum.inl (Sum.inl m))) ψ)))))
  let noMax : lang.Formula ℕ :=
    forall1 (BoundedFormula.imp
      (Formula.relabel (fun _ => Sum.inr ()) φ)
      (exists1 ((Formula.relabel (fun _ => Sum.inr ()) φ) ⊓
        (Formula.relabel (fun k => match k with
          | 0 => Sum.inl (Sum.inr ())
          | 1 => Sum.inr ()
          | m + 2 => Sum.inl (Sum.inl m)) ψ))))
  let concl : lang.Formula ℕ :=
    exists1 (forall1 (BoundedFormula.iff
      (memF (Sum.inr ()) (Sum.inl (Sum.inr ())))
      ((Formula.relabel (fun _ => Sum.inr ()) φ) ⊓
        (BoundedFormula.not (eqF (Sum.inr ()) (Sum.inl (Sum.inr ())))))))
  BoundedFormula.imp ((irrefl ⊓ trans) ⊓ noMax) concl

private lemma realize_infFormula {M : Type} [lang.Structure M]
    (φ : lang.Formula (Fin 1)) (ψ : lang.Formula ℕ) (v : ℕ → M) :
    (infFormula φ ψ).Realize v ↔
      ((∀ a : M, ¬ ψ.Realize (args a a v)) →
       (∀ a b c : M, ψ.Realize (args a b v) → ψ.Realize (args b c v) → ψ.Realize (args a c v)) →
       (∀ a : M, φ.Realize (fun _ => a) → ∃ b : M, φ.Realize (fun _ => b) ∧ ψ.Realize (args a b v)) →
       ∃ x : M, ∀ y : M, relE M y x ↔ φ.Realize (fun _ => y) ∧ y ≠ x) := by
  have hr : ∀ {α β : Type} (g : α → β) (θ : lang.Formula α) (w : β → M),
      BoundedFormula.Realize (Formula.relabel g θ) w default ↔ θ.Realize (w ∘ g) :=
    fun g θ w => Formula.realize_relabel
  rw [infFormula, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_inf, and_imp, and_imp]
  refine imp_congr ?_ (imp_congr ?_ (imp_congr ?_ ?_))
  · change (forall1 _).Realize _ ↔ _
    rw [realize_forall1]
    refine forall_congr' fun a => ?_
    rw [Formula.Realize, BoundedFormula.realize_not, hr]
    refine not_congr (iff_of_eq (congr_arg ψ.Realize ?_))
    funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ m => rfl
  · change (forall1 _).Realize _ ↔ _
    rw [realize_forall1]; refine forall_congr' fun a => ?_
    rw [realize_forall1]; refine forall_congr' fun b => ?_
    rw [realize_forall1]; refine forall_congr' fun c => ?_
    rw [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_imp, hr, hr, hr]
    refine imp_congr (iff_of_eq (congr_arg ψ.Realize ?_))
      (imp_congr (iff_of_eq (congr_arg ψ.Realize ?_)) (iff_of_eq (congr_arg ψ.Realize ?_)))
    · funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ m => rfl
    · funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ m => rfl
    · funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ m => rfl
  · change (forall1 _).Realize _ ↔ _
    rw [realize_forall1]; refine forall_congr' fun a => ?_
    rw [Formula.Realize, BoundedFormula.realize_imp, hr]
    refine imp_congr Iff.rfl ?_
    change (exists1 _).Realize _ ↔ _
    rw [realize_exists1]; refine exists_congr fun b => ?_
    rw [Formula.Realize, BoundedFormula.realize_inf, hr, hr]
    refine and_congr Iff.rfl (iff_of_eq (congr_arg ψ.Realize ?_))
    funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ m => rfl
  · change (exists1 _).Realize _ ↔ _
    rw [realize_exists1]; refine exists_congr fun x => ?_
    rw [realize_forall1]; refine forall_congr' fun y => ?_
    rw [Formula.Realize, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, hr]
    refine iff_congr (realize_memF _ _ _) (and_congr Iff.rfl (not_congr (realize_eqF _ _ _)))

private def tower : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ tower n

private lemma tower_mono {a b : ℕ} (h : a ≤ b) : tower a ≤ tower b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    calc tower a ≤ tower _ := ih
      _ ≤ 2 ^ tower _ := Nat.le_of_lt Nat.lt_two_pow_self

private lemma tower_strictMono {a b : ℕ} (h : a < b) : tower a < tower b := by
  induction h with
  | refl => exact Nat.lt_two_pow_self
  | step _ ih => exact lt_trans ih Nat.lt_two_pow_self

private lemma tower_pos (n : ℕ) : 0 < tower (n + 1) :=
  Nat.pow_pos (by omega)

private lemma testBit_two_pow_sub_one (k i : ℕ) :
    (2 ^ k - 1).testBit i = decide (i < k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have h1 : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ]; omega
    cases i with
    | zero =>
      rw [h1]
      simp [Nat.testBit_zero]
    | succ i =>
      rw [h1, Nat.testBit_succ]
      have hdiv : (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 := by omega
      rw [hdiv, ih i]
      simp

private lemma lt_two_pow_iff_forall_testBit (x k : ℕ) :
    x < 2 ^ k ↔ ∀ t : ℕ, x.testBit t = true → t < k := by
  induction k generalizing x with
  | zero =>
    constructor
    · intro hx t ht
      have hx0 : x = 0 := by omega
      subst hx0
      simp at ht
    · intro h
      have hx0 : x = 0 := by
        apply Nat.eq_of_testBit_eq
        intro t
        rw [Nat.zero_testBit]
        cases hv : x.testBit t
        · rfl
        · exact absurd (h t hv) (by omega)
      omega
  | succ k ih =>
    constructor
    · intro hx t ht
      cases t with
      | zero => omega
      | succ t =>
        rw [Nat.testBit_succ] at ht
        have hdiv : x / 2 < 2 ^ k := by rw [pow_succ] at hx; omega
        have := (ih (x / 2)).mp hdiv t ht
        omega
    · intro h
      have hdiv : x / 2 < 2 ^ k := by
        rw [ih]
        intro t ht
        have := h (t + 1) (by rw [Nat.testBit_succ]; exact ht)
        omega
      rw [pow_succ]
      omega

private lemma sum_two_pow_lt {s : Finset ℕ} {k : ℕ} (hs : ∀ i ∈ s, i < k) :
    ∑ i ∈ s, 2 ^ i < 2 ^ k := by
  have hsub : s ⊆ Finset.range k := fun i hi => Finset.mem_range.mpr (hs i hi)
  have hle : ∑ i ∈ s, 2 ^ i ≤ ∑ i ∈ Finset.range k, 2 ^ i :=
    Finset.sum_le_sum_of_subset hsub
  have hgeom : ∀ m, ∑ i ∈ Finset.range m, 2 ^ i + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := hgeom k
  omega

private lemma testBit_two_pow_add_of_false :
    ∀ (a m i : ℕ), m.testBit a = false →
      (2 ^ a + m).testBit i = (decide (i = a) || m.testBit i) := by
  intro a
  induction a with
  | zero =>
    intro m i hm
    have hmod : m % 2 = 0 := by
      simp [Nat.testBit_zero] at hm
      omega
    cases i with
    | zero =>
      simp only [pow_zero, Nat.testBit_zero, decide_true, Bool.true_or, decide_eq_true_eq]
      omega
    | succ i =>
      rw [pow_zero, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (1 + m) / 2 = m / 2 := by omega
      rw [hdiv]
      simp
  | succ a ih =>
    intro m i hm
    rw [Nat.testBit_succ] at hm
    cases i with
    | zero =>
      have : (2 ^ (a + 1) + m) % 2 = m % 2 := by
        rw [pow_succ]; omega
      simp [Nat.testBit_zero, this]
    | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (2 ^ (a + 1) + m) / 2 = 2 ^ a + m / 2 := by
        rw [pow_succ]; omega
      rw [hdiv, ih (m / 2) i hm]
      simp

private lemma testBit_sum_two_pow (s : Finset ℕ) (i : ℕ) :
    (∑ j ∈ s, 2 ^ j).testBit i = decide (i ∈ s) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfalse : (∑ j ∈ s, 2 ^ j).testBit a = false := by
      rw [ih a]; simp [ha]
    rw [testBit_two_pow_add_of_false a _ i hfalse, ih i]
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia]

private def ackRel (N : ℕ) (a b : Fin (tower (N + 2))) : Prop :=
  b.1.testBit a.1 = true

private lemma ack_ext (N : ℕ) :
    ∀ x y : Fin (tower (N + 2)), (∀ z : Fin (tower (N + 2)), ackRel N z x ↔ ackRel N z y) → x = y := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < tower (N + 2)
  · have := h ⟨k, hk⟩
    simpa [ackRel] using this
  · push Not at hk
    have hx : x.1 < 2 ^ k := lt_trans x.2 (lt_of_le_of_lt hk Nat.lt_two_pow_self)
    have hy : y.1 < 2 ^ k := lt_trans y.2 (lt_of_le_of_lt hk Nat.lt_two_pow_self)
    rw [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy]

private lemma ack_atLevel (N : ℕ) : ∀ n : ℕ, n ≤ N →
    ∃ hlt : tower (n + 1) - 1 < tower (N + 2),
      atLevel (ackRel N) n ⟨tower (n + 1) - 1, hlt⟩ := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨by change 0 < tower (N + 2); exact tower_pos (N + 1), ?_⟩
    intro y
    simp [ackRel, tower]
  | succ n ih =>
    intro hle
    obtain ⟨hlt_prev, hprev⟩ := ih (Nat.le_of_succ_le hle)
    have hlt : tower (n + 2) - 1 < tower (N + 2) := by
      have hpos : 0 < tower (n + 2) := tower_pos (n + 1)
      have hmono : tower (n + 2) ≤ tower (N + 2) := tower_mono (by omega)
      omega
    refine ⟨hlt, ⟨⟨tower (n + 1) - 1, hlt_prev⟩, hprev, ?_⟩⟩
    intro y
    change (2 ^ tower (n + 1) - 1).testBit y.1 = true ↔
      ∀ t : Fin (tower (N + 2)), y.1.testBit t.1 = true → (2 ^ tower n - 1).testBit t.1 = true
    rw [testBit_two_pow_sub_one]
    simp only [decide_eq_true_eq]
    rw [show tower (n + 1) = 2 ^ tower n from rfl, lt_two_pow_iff_forall_testBit]
    constructor
    · intro h t ht
      rw [testBit_two_pow_sub_one, decide_eq_true_eq]
      exact h t.1 ht
    · intro h t ht
      have htlt : t < tower (N + 2) := by
        have h1 : t < 2 ^ t := Nat.lt_two_pow_self
        have h2 : 2 ^ t ≤ y.1 := Nat.ge_two_pow_of_testBit ht
        omega
      have := h ⟨t, htlt⟩ ht
      rw [testBit_two_pow_sub_one, decide_eq_true_eq] at this
      exact this

private lemma ack_fin_comp (N n : ℕ) (hn : n ≤ N) (Q : Fin (tower (N + 2)) → Prop) :
    ∃ x s : Fin (tower (N + 2)), atLevel (ackRel N) n x ∧
      ∀ y : Fin (tower (N + 2)), ackRel N y s ↔ ackRel N y x ∧ Q y := by
  obtain ⟨hlt, hat⟩ := ack_atLevel N n hn
  classical
  have htn_lt : tower n < tower (N + 2) := tower_strictMono (by omega)
  let S : Finset ℕ := (Finset.range (tower n)).filter (fun i =>
    if hi : i < tower (N + 2) then Q ⟨i, hi⟩ else False)
  have hSlt : ∑ i ∈ S, 2 ^ i < 2 ^ tower n := by
    apply sum_two_pow_lt
    intro i hi
    exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hSltN : ∑ i ∈ S, 2 ^ i < tower (N + 2) := by
    have h1 : 2 ^ tower n = tower (n + 1) := rfl
    have h2 : tower (n + 1) < tower (N + 2) := tower_strictMono (by omega)
    omega
  refine ⟨⟨tower (n + 1) - 1, hlt⟩, ⟨∑ i ∈ S, 2 ^ i, hSltN⟩, hat, ?_⟩
  intro y
  change (∑ i ∈ S, 2 ^ i).testBit y.1 = true ↔
    (2 ^ tower n - 1).testBit y.1 = true ∧ Q y
  rw [testBit_sum_two_pow, testBit_two_pow_sub_one]
  simp [S, y.2]

private lemma finite_noMax_empty {M : Type} [Finite M] (P : M → Prop) (R : M → M → Prop)
    (hirr : ∀ a, ¬ R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hnoMax : ∀ a, P a → ∃ b, P b ∧ R a b) : ∀ a, ¬ P a := by
  intro a ha
  classical
  let next : {x : M // P x} → {x : M // P x} := fun x =>
    ⟨Classical.choose (hnoMax x.1 x.2), (Classical.choose_spec (hnoMax x.1 x.2)).1⟩
  have hnextR : ∀ x : {x : M // P x}, R x.1 (next x).1 := fun x =>
    (Classical.choose_spec (hnoMax x.1 x.2)).2
  let seq : ℕ → {x : M // P x} := Nat.rec ⟨a, ha⟩ (fun _ cur => next cur)
  have hseq_succ : ∀ k, seq (k + 1) = next (seq k) := fun _ => rfl
  have hR_lt : ∀ i j : ℕ, i < j → R (seq i).1 (seq j).1 := by
    intro i j hij
    induction hij with
    | refl => rw [hseq_succ]; exact hnextR (seq i)
    | step _ ih => rw [hseq_succ]; exact htrans _ _ _ ih (hnextR _)
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  rcases lt_or_gt_of_ne hij with h | h
  · have := hR_lt i j h; rw [heq] at this; exact hirr _ this
  · have := hR_lt j i h; rw [heq] at this; exact hirr _ this

private lemma ack_inf (N : ℕ) (P : Fin (tower (N + 2)) → Prop)
    (R : Fin (tower (N + 2)) → Fin (tower (N + 2)) → Prop)
    (hirr : ∀ a, ¬ R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hnoMax : ∀ a, P a → ∃ b, P b ∧ R a b) :
    ∃ x : Fin (tower (N + 2)), ∀ y, ackRel N y x ↔ P y ∧ y ≠ x := by
  have hempty := finite_noMax_empty P R hirr htrans hnoMax
  refine ⟨⟨0, tower_pos (N + 1)⟩, fun y => ?_⟩
  simp [ackRel, hempty y]

private noncomputable def T : lang.Theory :=
  {extSentence} ∪
  {s | ∃ n φ, s = closeAll (finFormula n φ)} ∪
  {s | ∃ φ ψ, s = closeAll (infFormula φ ψ)}

private lemma T_finitely_satisfiable : T.IsFinitelySatisfiable := by
  intro T₀ hT₀
  classical
  let levelOf : lang.Sentence → ℕ := fun s =>
    if h : ∃ n φ, s = closeAll (finFormula n φ) then Classical.choose h else 0
  let N : ℕ := T₀.sup levelOf
  let M := Fin (tower (N + 2))
  let _ : lang.Structure M := membershipStructure (ackRel N)
  have _ : Nonempty M := ⟨⟨0, tower_pos (N + 1)⟩⟩
  have hrelE : @relE M (membershipStructure (ackRel N)) = ackRel N := rfl
  have hmod : M ⊨ (T₀ : lang.Theory) := by
    rw [Theory.model_iff]
    intro s hs
    have hsT : s ∈ T := hT₀ hs
    rcases hsT with (hs1 | ⟨n, φ, rfl⟩) | ⟨φ, ψ, rfl⟩
    · have hs' : s = extSentence := hs1
      subst hs'
      rw [realize_extSentence, hrelE]
      exact ack_ext N
    · have hex : ∃ n' φ', closeAll (finFormula n φ) = closeAll (finFormula n' φ') := ⟨n, φ, rfl⟩
      have hspec : ∃ φ', closeAll (finFormula n φ) =
          closeAll (finFormula (Classical.choose hex) φ') := Classical.choose_spec hex
      rcases hspec with ⟨φ', hEq⟩
      have hle : Classical.choose hex ≤ N := by
        have : levelOf (closeAll (finFormula n φ)) ≤ N := Finset.le_sup hs
        simpa [levelOf, hex] using this
      rw [hEq, realize_closeAll]
      intro w
      rw [realize_finFormula, hrelE]
      obtain ⟨hlt, hat⟩ := ack_atLevel N (Classical.choose hex) hle
      let x₀ : M := ⟨tower (Classical.choose hex + 1) - 1, hlt⟩
      obtain ⟨x, s, hatx, hsprop⟩ := ack_fin_comp N (Classical.choose hex) hle
        (fun y => φ'.Realize (args y x₀ w))
      have hxx : x = x₀ := by
        have huniq : ∀ m a b, atLevel (ackRel N) m a → atLevel (ackRel N) m b → a = b := by
          intro m
          induction m with
          | zero =>
            intro a b ha hb
            exact ack_ext N a b (fun z => by simp [ha z, hb z])
          | succ m ihm =>
            intro a b ⟨za, hza, ha⟩ ⟨zb, hzb, hb⟩
            have hzab : za = zb := ihm za zb hza hzb
            subst hzab
            exact ack_ext N a b (fun z => by rw [ha z, hb z])
        exact huniq _ x x₀ hatx hat
      rw [hxx] at hatx hsprop
      exact ⟨x₀, s, hatx, hsprop⟩
    · rw [realize_closeAll]
      intro v
      rw [realize_infFormula, hrelE]
      exact ack_inf N (fun y : M => φ.Realize (fun _ => y))
        (fun a b : M => ψ.Realize (args a b v))
  exact ⟨Theory.ModelType.of (T₀ : lang.Theory) M⟩

private lemma struct_eq_membership {M : Type} (S : lang.Structure M) :
    membershipStructure (@relE M S) = S := by
  cases S with
  | mk fMap rMap =>
    unfold membershipStructure
    congr 1
    · funext n f; exact nomatch f
    · funext n r t
      cases r with
      | mem =>
        have ht : ![t 0, t 1] = t := by
          ext i; fin_cases i <;> rfl
        simp [relE, ht]

private theorem w_main : type_of% @OMA.S_mo_492009.main := by
  intro hinc
  have hsat : T.IsSatisfiable :=
    Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr T_finitely_satisfiable
  obtain ⟨M⟩ := hsat
  let E : M → M → Prop := @relE M M.struc
  have hstruc : membershipStructure E = M.struc := struct_eq_membership M.struc
  have hMmod : ∀ s ∈ T, M ⊨ s := fun s hs => (Theory.model_iff (T := T) (M := M)).mp M.is_model s hs
  apply hinc
  refine ⟨M, E, inferInstance, ?_⟩
  unfold ModelsConstruction
  rw [hstruc]
  refine ⟨?_, ?_, ?_⟩
  · exact realize_extSentence.mp (hMmod extSentence (Or.inl (Or.inl rfl)))
  · intro n φ v
    have h2 : M ⊨ closeAll (finFormula n φ) := hMmod _ (Or.inl (Or.inr ⟨n, φ, rfl⟩))
    rw [realize_closeAll] at h2
    exact (realize_finFormula n φ v).mp (h2 v)
  · intro φ ψ v
    have h3 : M ⊨ closeAll (infFormula φ ψ) := hMmod _ (Or.inr ⟨φ, ψ, rfl⟩)
    rw [realize_closeAll] at h3
    exact (realize_infFormula φ ψ v).mp (h3 v)

end OMA.S_mo_492009

theorem OMA.solution : type_of% @OMA.S_mo_492009.main := OMA.S_mo_492009.w_main

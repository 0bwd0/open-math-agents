import OMAStatements.S_mo_474446

namespace OMA.P_mo_474446

open FirstOrder Language OMA.S_mo_474446

/-- The sum language. -/
abbrev L2 : Language := Language.ring.sum unaryLang

/-- The unary relation symbol, in the sum language. -/
def rsym : L2.Relations 1 := Sum.inr UnaryRel.r

/-- The atomic formula R(t), for a ring term t. -/
def rel {n : ℕ} (t : Language.ring.Term (Empty ⊕ Fin n)) : L2.BoundedFormula Empty n :=
  Relations.boundedFormula₁ rsym (LHom.sumInl.onTerm t)

/-- Conjunction of the nine field axioms (in the ring language). -/
def fieldConj : Language.ring.Sentence :=
  FirstOrder.Field.FieldAxiom.addAssoc.toSentence ⊓ FirstOrder.Field.FieldAxiom.zeroAdd.toSentence ⊓
  FirstOrder.Field.FieldAxiom.negAddCancel.toSentence ⊓ FirstOrder.Field.FieldAxiom.mulAssoc.toSentence ⊓
  FirstOrder.Field.FieldAxiom.mulComm.toSentence ⊓ FirstOrder.Field.FieldAxiom.oneMul.toSentence ⊓
  FirstOrder.Field.FieldAxiom.existsInv.toSentence ⊓ FirstOrder.Field.FieldAxiom.leftDistrib.toSentence ⊓
  FirstOrder.Field.FieldAxiom.existsPairNE.toSentence

/-- R(0), and R is closed under successor, and no successor of an element of R is zero. -/
def succPart : L2.Sentence :=
  rel 0 ⊓ BoundedFormula.all
    ((rel (Term.var (Sum.inr 0))).imp
      (rel (Term.var (Sum.inr 0) + 1) ⊓
        BoundedFormula.not (Term.bdEqual
          (LHom.sumInl.onTerm (Term.var (Sum.inr 0) + 1 : Language.ring.Term (Empty ⊕ Fin 1)))
          (LHom.sumInl.onTerm (0 : Language.ring.Term (Empty ⊕ Fin 1))))))

/-- The sentence. -/
def phi : L2.Sentence := LHom.sumInl.onSentence fieldConj ⊓ succPart

theorem fieldConj_iff (M : Type) [Language.ring.Structure M] :
    M ⊨ fieldConj ↔ M ⊨ Theory.field := by
  rw [Theory.model_iff]
  simp only [fieldConj, Sentence.Realize, Formula.realize_inf, Theory.field, Set.forall_mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ a
    cases a <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h _, h _⟩, h _⟩, h _⟩, h _⟩, h _⟩, h _⟩, h _⟩, h _⟩

theorem succPart_iff (M : Type) [Field M] [Ring.CompatibleRing M]
    (S : Set M) :
    (letI : unaryLang.Structure M := setStructure S; M ⊨ succPart) ↔
      ((0 : M) ∈ S ∧ ∀ x ∈ S, x + 1 ∈ S ∧ x + 1 ≠ 0) := by
  letI : unaryLang.Structure M := setStructure S
  have hr : ∀ xs : Fin 1 → M,
      Structure.RelMap rsym xs ↔ xs 0 ∈ S := fun xs => Iff.rfl
  simp only [succPart, rel, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₁, LHom.realize_onTerm, hr,
    Matrix.cons_val_zero, Ring.realize_add, Ring.realize_zero, Ring.realize_one,
    Term.realize_var, Sum.elim_inr, Fin.snoc]
  simp

end OMA.P_mo_474446

open FirstOrder Language OMA.S_mo_474446 OMA.P_mo_474446 in
theorem OMA.solution : type_of% @OMA.S_mo_474446.main := by
  refine ⟨phi, fun M _ => ?_⟩
  have key : ∀ S : Set M, (letI : unaryLang.Structure M := setStructure S; M ⊨ phi) ↔
      (M ⊨ Theory.field ∧ (letI : unaryLang.Structure M := setStructure S; M ⊨ succPart)) := by
    intro S
    letI : unaryLang.Structure M := setStructure S
    show M ⊨ (LHom.sumInl.onSentence fieldConj ⊓ succPart) ↔ _
    rw [Sentence.Realize, Formula.realize_inf]
    exact and_congr ((LHom.realize_onSentence M _ _).trans (fieldConj_iff M)) Iff.rfl
  simp only [key]
  constructor
  · rintro ⟨S, hF, hS⟩
    letI := FirstOrder.Field.fieldOfModelField M
    letI := FirstOrder.Field.compatibleRingOfModelField M
    replace hS := (succPart_iff M S).1 hS
    have hmem : ∀ n : ℕ, (n : M) ∈ S := by
      intro n
      induction n with
      | zero => simpa using hS.1
      | succ k ih => simpa using (hS.2 _ ih).1
    have : CharZero M := charZero_of_inj_zero (by
      intro n hn
      cases n with
      | zero => rfl
      | succ k => exact absurd (by simpa using hn) (hS.2 _ (hmem k)).2)
    exact (FirstOrder.Field.charP_iff_model_fieldOfChar (K := M) (p := 0)).2 (CharP.ofCharZero M)
  · intro h
    have hF : M ⊨ Theory.field := Theory.Model.mono h Set.subset_union_left
    letI := FirstOrder.Field.fieldOfModelField M
    letI := FirstOrder.Field.compatibleRingOfModelField M
    have : CharP M 0 := (FirstOrder.Field.charP_iff_model_fieldOfChar (K := M) (p := 0)).1 h
    have : CharZero M := CharP.charP_to_charZero M
    refine ⟨Set.range (Nat.cast : ℕ → M), hF, ?_⟩
    refine (succPart_iff M _).2 ⟨⟨0, Nat.cast_zero⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨⟨n + 1, by push_cast; rfl⟩, by exact_mod_cast Nat.succ_ne_zero n⟩

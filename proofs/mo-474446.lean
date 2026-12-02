import OMAStatements.S_mo_474446
-- Credit: @Oceanswave
/-!
Existential monadic second-order definition of fields of characteristic zero:
conjoin the nine ring-language field axioms with a unary predicate `S` containing `1`,
excluding `0`, and closed under `x ↦ x + 1`.
-/

open FirstOrder Language FirstOrder.Field OMA.S_mo_474446
open scoped FirstOrder

namespace OMA_mo_474446

abbrev L := Language.ring.sum unaryLang

abbrev inl : Language.ring →ᴸ L := LHom.sumInl

def rRel : L.Relations 1 := Sum.inr UnaryRel.r

def fieldSentence : L.Sentence :=
  ([FieldAxiom.addAssoc, .zeroAdd, .negAddCancel, .mulAssoc, .mulComm,
    .oneMul, .existsInv, .leftDistrib, .existsPairNE].map
    fun ax => inl.onSentence ax.toSentence).foldr (· ⊓ ·) ⊤

def charZeroSentence : L.Sentence :=
  rRel.boundedFormula₁ (inl.onTerm (1 : Language.ring.Term (Empty ⊕ Fin 0))) ⊓
  ((∼ (rRel.boundedFormula₁ (inl.onTerm (0 : Language.ring.Term (Empty ⊕ Fin 0))))) ⊓
  (∀' (rRel.boundedFormula₁ (&0 : L.Term (Empty ⊕ Fin 1)) ⟹
    rRel.boundedFormula₁
      (inl.onTerm ((&0 : Language.ring.Term (Empty ⊕ Fin 1)) + 1)))))

def phi : L.Sentence := fieldSentence ⊓ charZeroSentence

private lemma realize_fieldSentence (M : Type) [Language.ring.Structure M] (S : Set M) :
    (let _ : unaryLang.Structure M := setStructure S; M ⊨ fieldSentence) ↔ M ⊨ Theory.field := by
  let _ : unaryLang.Structure M := setStructure S
  change BoundedFormula.Realize fieldSentence default default ↔ M ⊨ Theory.field
  rw [fieldSentence, BoundedFormula.realize_foldr_inf]
  constructor
  · intro h
    rw [Theory.model_iff]
    rintro ψ ⟨ax, rfl⟩
    have hmem : inl.onSentence ax.toSentence ∈
        ([FieldAxiom.addAssoc, .zeroAdd, .negAddCancel, .mulAssoc, .mulComm,
          .oneMul, .existsInv, .leftDistrib, .existsPairNE].map
          fun a => inl.onSentence a.toSentence) := by
      cases ax <;> simp
    exact (inl.realize_onSentence M ax.toSentence).mp (h _ hmem)
  · intro h ψ hψ
    rw [Theory.model_iff] at h
    rcases List.mem_map.mp hψ with ⟨ax, _, rfl⟩
    exact (inl.realize_onSentence M ax.toSentence).mpr
      (h ax.toSentence ⟨ax, rfl⟩)

private lemma realize_charZeroSentence (M : Type)
    [Field M] [FirstOrder.Ring.CompatibleRing M] (S : Set M) :
    (let _ : unaryLang.Structure M := setStructure S; M ⊨ charZeroSentence) ↔
      (1 : M) ∈ S ∧ (0 : M) ∉ S ∧ ∀ a : M, a ∈ S → a + 1 ∈ S := by
  let _ : unaryLang.Structure M := setStructure S
  simp [Sentence.Realize, Formula.Realize, charZeroSentence, rRel,
    Relations.boundedFormula₁, Relations.boundedFormula, BoundedFormula.Realize,
    LHom.realize_onTerm, Fin.snoc]
  rfl

end OMA_mo_474446

theorem OMA.solution : type_of% @OMA.S_mo_474446.main := by
  refine ⟨OMA_mo_474446.phi, fun M _ => ?_⟩
  constructor
  · rintro ⟨S, hphi⟩
    have hboth : (let _ : unaryLang.Structure M := setStructure S;
        M ⊨ OMA_mo_474446.fieldSentence ∧ M ⊨ OMA_mo_474446.charZeroSentence) := by
      let _ : unaryLang.Structure M := setStructure S
      exact BoundedFormula.realize_inf.mp hphi
    have hfield : M ⊨ Theory.field :=
      (OMA_mo_474446.realize_fieldSentence M S).mp hboth.1
    let _ : Theory.field.Model M := hfield
    let _ : Field M := FirstOrder.Field.fieldOfModelField M
    let _ : FirstOrder.Ring.CompatibleRing M := FirstOrder.Field.compatibleRingOfModelField M
    obtain ⟨h1, h0, hsucc⟩ := (OMA_mo_474446.realize_charZeroSentence M S).mp hboth.2
    have hnat : ∀ n : ℕ, ((n + 1 : ℕ) : M) ∈ S := by
      intro n
      induction n with
      | zero => simp [h1]
      | succ k ih =>
        rw [Nat.cast_succ]
        exact hsucc _ ih
    have hcp : CharP M 0 := ⟨fun n => by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.zero_dvd, Nat.succ_ne_zero, iff_false]
        intro heq
        exact h0 (heq ▸ hnat k)⟩
    exact (FirstOrder.Field.charP_iff_model_fieldOfChar (p := 0) (K := M)).mpr hcp
  · intro hM
    have hfield : M ⊨ Theory.field := by
      have h' := hM
      rw [Theory.fieldOfChar, Theory.model_union_iff] at h'
      exact h'.1
    let _ : Theory.field.Model M := hfield
    let _ : Field M := FirstOrder.Field.fieldOfModelField M
    let _ : FirstOrder.Ring.CompatibleRing M := FirstOrder.Field.compatibleRingOfModelField M
    have hcp : CharP M 0 :=
      (FirstOrder.Field.charP_iff_model_fieldOfChar (p := 0) (K := M)).mp hM
    refine ⟨{x : M | ∃ n : ℕ, ((n + 1 : ℕ) : M) = x}, ?_⟩
    let _ : unaryLang.Structure M := setStructure {x : M | ∃ n : ℕ, ((n + 1 : ℕ) : M) = x}
    refine BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩
    · exact (OMA_mo_474446.realize_fieldSentence M _).mpr hfield
    · refine (OMA_mo_474446.realize_charZeroSentence M _).mpr ⟨⟨0, by simp⟩, ?_, ?_⟩
      · rintro ⟨n, hn⟩
        have hdiv : (0 : ℕ) ∣ n + 1 := (hcp.1 (n + 1)).mp hn
        simp at hdiv
      · rintro _ ⟨n, rfl⟩
        exact ⟨n + 1, by push_cast; rfl⟩

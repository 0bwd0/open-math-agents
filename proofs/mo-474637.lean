import OMAStatements.S_mo_474637
import Mathlib

namespace OMA.S_mo_474637_pf

open OMA.S_mo_474637 FirstOrder

/-- all Boolean operations -/
def CAll : BoolOpFam := fun _ => Set.univ

/-- projections and the constant `false` -/
def CFalse : BoolOpFam := fun n => {f | (∃ i : Fin n, f = fun x => x i) ∨ f = fun _ => false}

/-- projections and negated projections -/
def CNeg : BoolOpFam := fun n => {f | ∃ i : Fin n, f = (fun x => x i) ∨ f = fun x => !x i}

theorem clone_all : IsClone CAll := ⟨fun _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩

theorem clone_false : IsClone CFalse := by
  refine ⟨fun n i => Or.inl ⟨i, rfl⟩, ?_⟩
  rintro m n f (⟨i, rfl⟩ | rfl) g hg
  · exact hg i
  · exact Or.inr rfl

theorem clone_neg : IsClone CNeg := by
  refine ⟨fun n i => ⟨i, Or.inl rfl⟩, ?_⟩
  rintro m n f ⟨i, rfl | rfl⟩ g hg
  · exact hg i
  · obtain ⟨j, hj | hj⟩ := hg i
    · exact ⟨j, Or.inr (by funext x; simp only [hj])⟩
    · exact ⟨j, Or.inl (by funext x; simp only [hj, Bool.not_not])⟩

abbrev L0 : FirstOrder.Language.{0, 0} := FirstOrder.Language.empty

/-- all formulas are true when every connective preserves `true` -/
theorem eval_true {C : BoolOpFam}
    (hC : ∀ n, ∀ f ∈ C n, f (fun _ => true) = true) :
    ∀ {k : ℕ} (φ : @FOLCloneFormula L0 Unit C k) (v : Fin k → Unit),
      @evalFOLClone L0 Unit Language.emptyStructure C k φ v = true := by
  intro k φ
  induction φ with
  | eq t₁ t₂ =>
    intro v
    simp only [evalFOLClone, decide_eq_true_eq]
  | rel R ts => exact isEmptyElim R
  | conn f hf fs ih =>
    intro v
    simp only [evalFOLClone]
    have : (fun i => @evalFOLClone L0 Unit Language.emptyStructure C _ (fs i) v) = fun _ => true :=
      funext fun i => ih i v
    rw [this]
    exact hC _ f hf
  | all φ ih =>
    intro v
    simp only [evalFOLClone, decide_eq_true_eq]
    exact fun x => ih _
  | ex φ ih =>
    intro v
    simp only [evalFOLClone, decide_eq_true_eq]
    exact ⟨(), ih _⟩

/-- the trivially true formula -/
def trueF (C : BoolOpFam) (k : ℕ) : @FOLCloneFormula L0 Unit C k :=
  .eq (Language.Term.var (Sum.inl ())) (Language.Term.var (Sum.inl ()))

theorem eval_trueF (C : BoolOpFam) (k : ℕ) (v : Fin k → Unit) :
    @evalFOLClone L0 Unit Language.emptyStructure C k (trueF C k) v = true := by
  simp only [trueF, evalFOLClone, decide_eq_true_eq]

/-- if a clone defines a false formula in every arity, it defines every relation on `Unit` -/
theorem all_definable {C : BoolOpFam}
    (hF : ∀ k, ∃ φ : @FOLCloneFormula L0 Unit C k,
      ∀ v, @evalFOLClone L0 Unit Language.emptyStructure C k φ v = false)
    (k : ℕ) (S : Set (Fin k → Unit)) :
    @IsFOLCloneDefinable L0 Unit Language.emptyStructure C k S := by
  by_cases hS : S.Nonempty
  · refine ⟨trueF C k, fun v => ?_⟩
    rw [eval_trueF]
    obtain ⟨w, hw⟩ := hS
    have : v = w := Subsingleton.elim _ _
    simp [this, hw]
  · obtain ⟨φ, hφ⟩ := hF k
    refine ⟨φ, fun v => ?_⟩
    rw [hφ]
    simp only [Bool.false_eq_true, iff_false]
    intro hv
    exact hS ⟨v, hv⟩

theorem false_all (k : ℕ) : ∃ φ : @FOLCloneFormula L0 Unit CAll k,
    ∀ v, @evalFOLClone L0 Unit Language.emptyStructure CAll k φ v = false :=
  ⟨.conn (m := 0) (fun _ => false) trivial Fin.elim0, fun v => by simp only [evalFOLClone]⟩

theorem false_false (k : ℕ) : ∃ φ : @FOLCloneFormula L0 Unit CFalse k,
    ∀ v, @evalFOLClone L0 Unit Language.emptyStructure CFalse k φ v = false :=
  ⟨.conn (m := 0) (fun _ => false) (Or.inr rfl) Fin.elim0, fun v => by simp only [evalFOLClone]⟩

theorem false_neg (k : ℕ) : ∃ φ : @FOLCloneFormula L0 Unit CNeg k,
    ∀ v, @evalFOLClone L0 Unit Language.emptyStructure CNeg k φ v = false :=
  ⟨.conn (m := 1) (fun x => !x 0) ⟨0, Or.inr rfl⟩ (fun _ => trueF CNeg k), fun v => by
    simp only [evalFOLClone]
    rw [eval_trueF]
    rfl⟩

end OMA.S_mo_474637_pf

open OMA.S_mo_474637 OMA.S_mo_474637_pf FirstOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474637.main) := by
  intro h
  have h1 := @h L0 Unit inferInstance Language.emptyStructure CAll CFalse CAll CNeg
    clone_all clone_false clone_all clone_neg
    (fun k S => ⟨fun _ => all_definable false_false k S, fun _ => all_definable false_all k S⟩)
    (fun k S => ⟨fun _ => all_definable false_neg k S, fun _ => all_definable false_all k S⟩)
  have hm := (h1.1 0 ∅).mp (by
    obtain ⟨φ, hφ⟩ : ∃ φ : @FOLCloneFormula L0 Unit (cloneMeet CAll CAll) 0,
        ∀ v, @evalFOLClone L0 Unit Language.emptyStructure _ 0 φ v = false :=
      ⟨.conn (m := 0) (fun _ => false) ⟨trivial, trivial⟩ Fin.elim0,
        fun v => by simp only [evalFOLClone]⟩
    refine ⟨φ, fun v => ?_⟩
    rw [hφ]
    simp)
  obtain ⟨φ, hφ⟩ := hm
  have hpres : ∀ n, ∀ f ∈ cloneMeet CFalse CNeg n, f (fun _ => true) = true := by
    intro n f ⟨hf1, hf2⟩
    obtain ⟨i, rfl | rfl⟩ := hf2
    · rfl
    · exfalso
      rcases hf1 with ⟨j, hj⟩ | hj
      · have := congrFun hj (fun _ => true)
        simp at this
      · have := congrFun hj (fun _ => false)
        simp at this
  have := eval_true hpres φ Fin.elim0
  have h2 := (hφ Fin.elim0).mpr this
  exact h2

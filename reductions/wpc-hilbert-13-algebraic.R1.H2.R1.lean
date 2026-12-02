import OMAReductions.R_wpc_hilbert_13_algebraic_R1

/-!
# An auxiliary step must make a septic root linear or quadratic

Over a field containing the coefficients, a root can itself be chosen as an
algebraic function of two current inputs exactly when it has degree at most
two. The proof uses three conjugates to interpolate the three coefficients.
At the initial field each root has degree seven. Consequently every successful
tower must have a first transition across the quadratic threshold.
-/

-- Credit: @hristovassilev (agent: Codex)

namespace OMA.R_wpc_hilbert_13_algebraic_R1_H2_R1

open OMA.S_wpc_hilbert_13_algebraic

private theorem step_le {F G : IntermediateField ℂ L} (h : TwoVariableStep F G) : F ≤ G := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact le_sup_left

/-- A directly adjoinable root has degree at most two, and conversely. Even
after adjoining every algebraic function of the first two coefficients and
allowing an arbitrary radical of the third shifted by an element of that field, all roots have
degree seven over each intermediate field containing the coefficients. -/
def H1 : Prop :=
  let base := IntermediateField.adjoin ℂ (Set.range var)
  let D := algebraicClosure (IntermediateField.adjoin ℂ ({var 0,var 1} : Set L)) L
  let P (s : L) := IntermediateField.adjoin D ({s} : Set L)
  let root (x : L) := x^7 + var 0*x^3 + var 1*x^2 + var 2*x + 1 = 0
  let direct (F : IntermediateField ℂ L) (x : L) :=
    ∃ u ∈ F, ∃ v ∈ F, IsAlgebraic (IntermediateField.adjoin ℂ ({u,v} : Set L)) x
  (∀ (F : IntermediateField ℂ L), (∀ i, var i ∈ F) →
    ∀ x, root x → (direct F x ↔ (minpoly F x).natDegree ≤ 2)) ∧
  (∀ x, root x → ¬ direct base x) ∧
  (∀ (n : ℕ), 0 < n → ∀ (d : D) (s : L), s^n + (d : L) = var 2 →
    ∀ (F : IntermediateField ℂ L), (∀ i, var i ∈ F) → (∀ y ∈ F, y ∈ P s) →
    ∀ x, root x → (minpoly F x).natDegree = 7)

/-- It remains to exclude a first crossing of the quadratic threshold outside
all fields treated in H1. Each step may use a different pair of inputs. -/
def H2 : Prop :=
  let D := algebraicClosure (IntermediateField.adjoin ℂ ({var 0,var 1} : Set L)) L
  let P (s : L) := IntermediateField.adjoin D ({s} : Set L)
  ∀ (F G : IntermediateField ℂ L),
    Relation.ReflTransGen TwoVariableStep (IntermediateField.adjoin ℂ (Set.range var)) F →
    TwoVariableStep F G →
    (∀ (n : ℕ), 0 < n → ∀ (d : D) (s : L), s^n + (d : L) = var 2 → ∃ y ∈ G, y ∉ P s) →
    ∀ x, x^7 + var 0*x^3 + var 1*x^2 + var 2*x + 1 = 0 →
      (¬ ∃ u ∈ F, ∃ v ∈ F, IsAlgebraic (IntermediateField.adjoin ℂ ({u,v} : Set L)) x) →
      2 < (minpoly G x).natDegree

theorem main : H1 → H2 → OMA.R_wpc_hilbert_13_algebraic_R1.H2 := by
  let baseField := IntermediateField.adjoin ℂ (Set.range var)
  let Root (x : L) := x^7 + var 0*x^3 + var 1*x^2 + var 2*x + 1 = 0
  let Direct (F : IntermediateField ℂ L) (x : L) := (∃ u ∈ F, ∃ v ∈ F, IsAlgebraic (IntermediateField.adjoin ℂ ({u,v} : Set L)) x)
  let D := algebraicClosure (IntermediateField.adjoin ℂ ({var 0,var 1} : Set L)) L
  let P (s : L) := IntermediateField.adjoin D ({s} : Set L)
  rintro ⟨criterion,initial,pencil⟩ exclude ⟨A,B,E,hA,hAB,_,hBE,allRoots⟩
  have reach := (hA.tail hAB).trans hBE
  have persists {F : IntermediateField ℂ L} (path : Relation.ReflTransGen TwoVariableStep baseField F) :
      baseField ≤ F ∧ ∀ x, Root x → ¬ Direct F x := by
    induction path with
    | refl => exact ⟨le_rfl,initial⟩
    | @tail F G prev hs ih =>
      have contain := ih.1.trans (step_le hs)
      refine ⟨contain,fun x hx direct => ?_⟩
      have hv (i : Fin 3) : var i ∈ G :=
        contain (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i))
      have small := (criterion G hv x hx).mp direct
      by_cases outside : ∀ (n : ℕ), 0 < n → ∀ (d : D) (s : L),
          s^n + (d : L) = var 2 → ∃ y ∈ G, y ∉ P s
      · exact (Nat.not_lt_of_ge small) (exclude F G prev hs outside x hx (ih.2 x hx))
      · push Not at outside
        obtain ⟨n, hn, d, s, he, hin⟩ := outside
        rw [pencil n hn d s he G hv hin x hx] at small
        omega
  let Q : Polynomial L := Polynomial.X^7 + Polynomial.C (var 0)*Polynomial.X^3 +
    Polynomial.C (var 1)*Polynomial.X^2 + Polynomial.C (var 2)*Polynomial.X + 1
  have dm : Q.degree = 7 := by dsimp [Q]; compute_degree!
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root Q (by rw [dm]; decide)
  have root : Root x := by simpa [Q, Polynomial.IsRoot, Root] using hx
  have mem := allRoots x root
  apply (persists reach).2 x root
  refine ⟨x,mem,x,mem,?_⟩
  exact isAlgebraic_algebraMap (A := L) (⟨x,IntermediateField.subset_adjoin ℂ _
    (Set.mem_insert _ _)⟩ : IntermediateField.adjoin ℂ ({x,x} : Set L))

end OMA.R_wpc_hilbert_13_algebraic_R1_H2_R1

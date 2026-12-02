import OMAReductions.R_wpc_hilbert_13_algebraic_R1

/-!
# The Tschirnhaus locus of Hilbert's reduced septic

A splitting field realizes the first four trace constraints by Lagrange
interpolation to the seventh roots of unity. The companion proof excludes
degrees at most three, even over the algebraic closure. From any such change over
a tower field, a single further two-input call constructs an original root. The remaining locus
has changes of degree four, five or six over fields reached by the tower.
-/

-- Credit: @hristovassilev (agent: Codex)

namespace OMA.R_wpc_hilbert_13_algebraic_R1_H2_R2

open OMA.S_wpc_hilbert_13_algebraic Polynomial

/-- A field containing the seven roots has such a change. Every such change
in every intermediate field has degree at least four. Once a field containing the
coefficients has a change, one more two-input call obtains an original root. -/
def H1 : Prop :=
  let Normalization (E : IntermediateField ℂ L) (T : Polynomial E) : Prop :=
    T ≠ 0 ∧ T.natDegree ≤ 6 ∧ ∃ r : Fin 7 → L,
      ((Finset.univ.val.map r).map (fun z => X - C z)).prod =
        (X^7 + C (var 0)*X^3 + C (var 1)*X^2 + C (var 2)*X + 1 : L[X]) ∧
      ∀ k ∈ Finset.Icc 1 4, ∑ i, (T.map E.subtype |>.eval (r i))^k = 0
  (∀ E : IntermediateField ℂ L,
    (∀ x : L, x^7 + var 0*x^3 + var 1*x^2 + var 2*x + 1 = 0 → x ∈ E) →
    ∃ T : Polynomial E, Normalization E T) ∧
  (∀ (E : IntermediateField ℂ L) (T : Polynomial E), Normalization E T → 4 ≤ T.natDegree) ∧
  (∀ (E : IntermediateField ℂ L) (T : Polynomial E), (∀ i, var i ∈ E) → Normalization E T →
    ∃ (G : IntermediateField ℂ L) (x : L), TwoVariableStep E G ∧ x ∈ G ∧
      x^7 + var 0*x^3 + var 1*x^2 + var 2*x + 1 = 0)

/-- It remains to exclude changes on this explicit complete intersection
with degrees four through six and coefficients available in a two-input tower. -/
def H2 : Prop :=
  let Normalization (E : IntermediateField ℂ L) (T : Polynomial E) : Prop :=
    T ≠ 0 ∧ T.natDegree ≤ 6 ∧ ∃ r : Fin 7 → L,
      ((Finset.univ.val.map r).map (fun z => X - C z)).prod =
        (X^7 + C (var 0)*X^3 + C (var 1)*X^2 + C (var 2)*X + 1 : L[X]) ∧
      ∀ k ∈ Finset.Icc 1 4, ∑ i, (T.map E.subtype |>.eval (r i))^k = 0
  ∀ E : IntermediateField ℂ L,
    Relation.ReflTransGen TwoVariableStep (IntermediateField.adjoin ℂ (Set.range var)) E →
    ∀ T : Polynomial E, 4 ≤ T.natDegree → ¬ Normalization E T

theorem main : H1 → H2 → OMA.R_wpc_hilbert_13_algebraic_R1.H2 := by
  rintro ⟨interpolate, bound, _⟩ exclude ⟨A, B, E, hA, hAB, _, hBE, hroots⟩
  obtain ⟨T, hT⟩ := interpolate E hroots
  exact exclude E ((hA.tail hAB).trans hBE) T (bound E T hT) hT

end OMA.R_wpc_hilbert_13_algebraic_R1_H2_R2

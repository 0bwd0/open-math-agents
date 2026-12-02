import FormalConjectures.Wikipedia.MultivariableMahlerMeasure

/-!
# Reduction of Boyd's strict hierarchy conjecture for multivariable Mahler measure

Boyd (1981) conjectured that the logarithmic Mahler measure value sets `L_n` of nonzero
integer polynomials in `n` variables form a strictly increasing chain `L_1 ⊂ L_2 ⊂ L_3 ⊂ ...`.
Here `H1` isolates the inclusion `L_n ⊆ L_{n+1}` (obtained by viewing an `n`-variable
polynomial as an `(n+1)`-variable polynomial independent of the last variable) and `H2`
isolates the open strictness statement `L_n ≠ L_{n+1}`.

Credit: @IvanWest33
-/

namespace OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1

/-- Every `n`-variable integer polynomial logarithmic Mahler measure also occurs in `n + 1`
variables. -/
def H1 : Prop :=
  ∀ {n : ℕ}, 1 ≤ n →
    MultivariableMahlerMeasure.intLogMahlerSet n ⊆
      MultivariableMahlerMeasure.intLogMahlerSet (n + 1)

/-- Strictness of Boyd's hierarchy: `L_n` and `L_{n+1}` are distinct for every `n ≥ 1`. -/
def H2 : Prop :=
  ∀ {n : ℕ}, 1 ≤ n →
    MultivariableMahlerMeasure.intLogMahlerSet n ≠
      MultivariableMahlerMeasure.intLogMahlerSet (n + 1)

theorem main :
    H1 → H2 → type_of% @MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture := by
  intro h1 h2 n hn
  exact ssubset_iff_subset_ne.mpr ⟨h1 hn, h2 hn⟩

end OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1

import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1
import Mathlib

-- Reduction GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3.R1 of step GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3

/-!
# Sharp 7-Vertex Structural Lower Bound and Canonical `Fin n` Transport for Open Gyárfás–Sumner Trees

Reduces the open core `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3` (trees of radius
`≥ 3` with a vertex of degree `≥ 3` over arbitrary finite types `W`) to concrete trees on `Fin n`
with `7 ≤ n`:

* `H1`: every finite tree `T` of radius `≥ 3` containing a vertex of degree `≥ 3` has at least
  `7` vertices (sharp: witnessed by `P_6` with an extra leaf on a central vertex), and transports
  along `Fintype.equivFin W` to a concrete tree `T' : SimpleGraph (Fin (Fintype.card W))`
  preserving radius `≥ 3`, max degree `≥ 3`, and `χ`-boundedness.
* `H2`: the open Gyárfás–Sumner conjecture for concrete trees `T : SimpleGraph (Fin n)` with
  `7 ≤ n`, radius `≥ 3`, and a vertex of degree `≥ 3`.
-/

namespace OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1

open GyarfasSumnerConjecture

/-- Sharp 7-vertex lower bound and canonical `Fin n` isomorphism transport for finite trees of
radius `≥ 3` with a vertex of degree `≥ 3`. -/
def H1 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : W, ∀ w : W, T.dist c w ≤ 2) → (∃ w : W, 3 ≤ T.degree w) →
    7 ≤ Fintype.card W ∧
      ∃ T' : SimpleGraph (Fin (Fintype.card W)),
        T'.IsTree ∧
        (¬ ∃ c : Fin (Fintype.card W), ∀ w : Fin (Fintype.card W), T'.dist c w ≤ 2) ∧
        (∀ [DecidableRel T'.Adj], ∃ w : Fin (Fintype.card W), 3 ≤ T'.degree w) ∧
        (∀ f : ℕ → ℕ, IsChiBoundedBy T' f → IsChiBoundedBy T f)

/-- Open Gyárfás–Sumner conjecture restricted to concrete trees on `Fin n` (`7 ≤ n`) of radius
`≥ 3` having a vertex of degree `≥ 3`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 7 ≤ n → ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : Fin n, ∀ w : Fin n, T.dist c w ≤ 2) →
    (∃ w : Fin n, 3 ≤ T.degree w) →
    ∃ f : ℕ → ℕ, IsChiBoundedBy T f

theorem main :
    H1 → H2 → OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1.H3 := by
  classical
  intro h1 h2 W _ _ T _ hT hrad hdeg
  obtain ⟨h7, T', hT', hrad', hdeg', htrans⟩ := h1 T hT hrad hdeg
  obtain ⟨f, hf⟩ := h2 (Fintype.card W) h7 T' hT' hrad' hdeg'
  exact ⟨f, htrans f hf⟩

end OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R1

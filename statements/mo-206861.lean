import Mathlib

/-! # Independent symmetric 3-valued random variables in Lp
https://mathoverflow.net/questions/206861

Finite probability-space formulation. The tensor test identity expresses joint
independence (take indicators for the tests). The last equality gives the
isometry on all atomwise constant functions, modulo functions of norm zero.
-/
namespace OMA.S_mo_206861

abbrev Atom (n : ℕ) := Fin n → Fin 3

def val (a : ℝ) (k : Fin 3) : ℝ := if k = 0 then -a else if k = 1 then 0 else a

noncomputable def mass (q : ℝ) (k : Fin 3) : ℝ := if k = 1 then 1-q else q/2

theorem main : ∀ (p w : ℝ), 1 < p → p < 2 → 0 < w → w ≤ 1 → ∀ n : ℕ, 0 < n →
    ∃ (a q : ℝ) (P : Atom n → ℝ), 0 < a ∧ 0 < q ∧ q ≤ 1 ∧
    (∀ x, 0 ≤ P x) ∧ (∑ x, P x) = 1 ∧
    (∀ g : Fin n → ℝ → ℝ, (∑ x, P x * ∏ j, g j (val a (x j))) =
      ∏ j, ∑ k, mass q k * g j (val a k)) ∧
    (∀ j : Fin n, (∑ x, P x * |val a (x j)| ^ p) = 1 ∧
      (∑ x, P x * |val a (x j)| ^ (2:ℝ)) = (1/w)^2) ∧
    Fintype.card (Atom n) = 3^n ∧
    ∃ T : (Atom n → ℝ) →ₗ[ℝ] (Atom n → ℝ), ∀ h,
      (∑ x, |T h x| ^ p) = ∑ x, P x * |h x| ^ p := by sorry

end OMA.S_mo_206861

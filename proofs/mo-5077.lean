import OMAStatements.S_mo_5077
import Mathlib

namespace MO5077
abbrev G := Multiplicative ℚ
abbrev L := Matrix.GeneralLinearGroup (Fin 1) ℂ
noncomputable def f (q : G) : ℂ := (Real.exp (q.toAdd : ℝ) : ℝ)
noncomputable def r : G →* L where
  toFun q := Units.map (Matrix.scalar (Fin 1) : ℂ →+* _).toMonoidHom (Units.mk0 (f q) (by simp [f]))
  map_one' := by ext i j; simp [f]
  map_mul' a b := by
    simp only [← map_mul]; congr 1; apply Units.ext; simp [f, Real.exp_add]

lemma cont : Continuous r := by
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun q : G => Matrix.scalar (Fin 1) (f q))
    apply continuous_pi; intro i; apply continuous_pi; intro j
    obtain rfl := Subsingleton.elim i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, if_true, eq_self]
    change Continuous (fun q : ℚ => (Real.exp (q : ℝ) : ℂ))
    fun_prop
  · change Continuous (fun q : G => Matrix.scalar (Fin 1) ((f q)⁻¹))
    apply continuous_pi; intro i; apply continuous_pi; intro j
    obtain rfl := Subsingleton.elim i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, if_true, eq_self]
    change Continuous (fun q : ℚ => (Real.exp (q : ℝ) : ℂ)⁻¹)
    fun_prop (disch := simp)
end MO5077

open MO5077 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_5077.main) := by
  intro h
  have hc := h G 1 (by decide) r cont
  have ho : IsOpen (r ⁻¹' ({1} : Set L)) := @Continuous.isOpen_preimage G L _ ⊥ r hc _ (by trivial)
  have he : r ⁻¹' ({1} : Set L) = ({1} : Set G) := by
    ext q
    change r q = 1 ↔ q = 1
    constructor
    · intro e
      have hh := congrArg (fun u : L => u.val 0 0) e
      have eqn : (Real.exp (q.toAdd : ℝ) : ℂ) = 1 := by simpa [r, f, Matrix.scalar_apply] using hh
      have eqr : Real.exp (q.toAdd : ℝ) = 1 := by exact_mod_cast eqn
      change q.toAdd = 0
      exact_mod_cast (Real.exp_eq_one_iff _).mp eqr
    · rintro rfl; exact map_one r
  rw [he] at ho
  exact not_isOpen_singleton (0 : ℚ) ho

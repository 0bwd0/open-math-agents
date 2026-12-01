import OMAStatements.S_mo_107828
import Mathlib
open Polynomial OMA.S_mo_107828
private theorem valProd {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : IsPrimitiveRoot w p) (f : ℚ[X]) :
  aeval w (productPoly p f) = ((‖aeval w f‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := hw.pow_eq_one
  have hn := hw.norm'_eq_one hp.ne_zero
  have hs : starRingEnd ℂ w * w = 1 := by rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hn]; norm_num
  have he : w^(p-1) = starRingEnd ℂ w := by
    apply mul_right_cancel₀ (hw.ne_zero hp.ne_zero) (b := w)
    rw [hs, ← pow_succ, Nat.sub_add_cancel hp.pos, h1]
  rw [productPoly, map_mul, aeval_comp, aeval_X_pow, he, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]
  exact congrArg (· * aeval w f) (aeval_algHom_apply (Complex.conjAe.restrictScalars ℚ) w f)
theorem OMA.solution : type_of% @OMA.S_mo_107828.main := by
  intro p hp ζ hz f k hk
  haveI : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.ne_zero⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have test {w : ℂ} (hw : IsPrimitiveRoot w p) (q : ℚ[X]) : cyclotomic p ℚ ∣ q ↔ aeval w q = 0 := by
    rw [hw.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp.pos)]
    constructor
    · rintro ⟨a,rfl⟩; simp [minpoly.aeval]
    · exact minpoly.dvd ℚ w
  constructor
  · constructor
    · intro h i hi hc
      rw [test hz, map_sub, sub_eq_zero, aeval_comp, aeval_X_pow, valProd hp (hz.pow_of_coprime i hc), valProd hp hz, h _ (hz.pow_of_coprime i hc)]
    · intro h w hw
      obtain ⟨i,hi,hc,rfl⟩ := hz.isPrimitiveRoot_iff.mp hw
      have hh := (test hz _).mp (h i hi hc)
      rw [map_sub, sub_eq_zero, aeval_comp, aeval_X_pow, valProd hp (hz.pow_of_coprime i hc), valProd hp hz] at hh
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective hh)
  · have hc : (((k : ℝ)*p+1 : ℝ) : ℂ) = algebraMap ℚ ℂ ((k : ℚ)*p+1) := by push_cast; rfl
    constructor
    · intro h
      rw [test hz, map_sub, sub_eq_zero, valProd hp hz, h _ hz, aeval_C, hc]
    · intro h w hw
      have hh := (test hw _).mp h
      rw [map_sub, sub_eq_zero, valProd hp hw, aeval_C, ← hc] at hh
      exact Complex.ofReal_injective hh

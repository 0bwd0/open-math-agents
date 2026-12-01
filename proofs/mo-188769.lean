import OMAStatements.S_mo_188769
import Mathlib
open OMA.S_mo_188769
open Matrix
private def d (i : Fin 3) : ℂ := if i = 2 then -2 else 1
private noncomputable def trEquiv : M ≃ₗ[ℂ] M where
  toFun := Matrix.transpose
  invFun := Matrix.transpose
  left_inv := Matrix.transpose_transpose
  right_inv := Matrix.transpose_transpose
  map_add' := Matrix.transpose_add
  map_smul' := by intros; rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188769.main) := by
  intro h
  let H : M := diagonal d
  let K : M := diagonal (-d)
  have h0 : (0 : Fin 3) ≠ 2 := by decide
  have h1 : (1 : Fin 3) ≠ 2 := by decide
  have hH : H.trace = 0 := by norm_num [H, trace_diagonal, Fin.sum_univ_three, d, h0, h1]
  have hK : K.trace = 0 := by norm_num [K, trace_diagonal, Fin.sum_univ_three, d, h0, h1]
  have sH : Semisimple H := ⟨1, d, by simp [H]⟩
  have sK : Semisimple K := ⟨1, -d, by simp [K]⟩
  have hA : ∀ X : M, trEquiv (adOp H X) = adOp K (trEquiv X) := by
    intro X
    change (H * X - X * H).transpose = K * X.transpose - X.transpose * K
    ext i j
    simp only [H, K, transpose_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, Pi.neg_apply]
    ring
  obtain ⟨B, hB⟩ := h H K hH hK sH sK ⟨trEquiv, hA⟩
  have hz : (B : M) = 0 := by
    ext i j
    have e := congrArg (fun Y : M => Y i j) hB
    change ((B : M) * diagonal d) i j = (diagonal (-d) * (B : M)) i j at e
    rw [mul_diagonal, diagonal_mul] at e
    have f : (B : M) i j * (d j + d i) = 0 := by
      simp only [Pi.neg_apply] at e
      linear_combination e
    have hn : d j + d i ≠ 0 := by
      by_cases hi : i = 2 <;> by_cases hj : j = 2 <;> norm_num [d, hi, hj]
    exact (mul_eq_zero.mp f).resolve_right hn
  exact B.ne_zero hz

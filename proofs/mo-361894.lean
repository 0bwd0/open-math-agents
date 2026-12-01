import OMAStatements.S_mo_361894
import Mathlib

open Matrix Filter Topology
open scoped Matrix
open OMA.S_mo_361894

private lemma outer {n : ℕ} (u : Fin n → ℝ) : (Matrix.of fun i j => u i * u j).PosSemidef := by
  simpa [vecMulVec, star_trivial] using posSemidef_vecMulVec_self_star u

private lemma geometric {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (hb : ∀ i j, ‖A i j‖ < 1) : (Matrix.of fun i j => (1 - A i j)⁻¹).PosSemidef := by
  let P (k : ℕ) := Matrix.of fun i j => A i j ^ k
  have hp (k : ℕ) : (P k).PosSemidef := by
    induction k with
    | zero => simpa [P] using outer (n := n) (fun _ => 1)
    | succ k ih => simpa [P, hadamard, pow_succ] using ih.hadamard hA
  let S (k : ℕ) := ∑ l ∈ Finset.range k, P l
  have hs (k : ℕ) : (S k).PosSemidef := by
    induction k with
    | zero => simpa [S] using (PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
    | succ k ih => simpa [S, Finset.sum_range_succ] using ih.add (hp k)
  have ht (i j : Fin n) : Tendsto (fun k => S k i j) atTop (𝓝 (1-A i j)⁻¹) := by
    simpa [S, P, Matrix.sum_apply] using (hasSum_geometric_of_norm_lt_one (hb i j)).tendsto_sum_nat
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply IsHermitian.ext
    intro i j
    have hij := hA.isHermitian.apply i j
    simp only [star_trivial] at hij
    simp [hij]
  · intro v
    apply ge_of_tendsto' (x := atTop) (f := fun k => star v ⬝ᵥ (S k) *ᵥ v)
    · unfold Matrix.mulVec dotProduct
      apply tendsto_finsetSum
      intro i _
      apply Tendsto.const_mul
      apply tendsto_finsetSum
      intro j _
      exact (ht i j).mul_const _
    · intro k
      exact (posSemidef_iff_dotProduct_mulVec.mp (hs k)).2 v

private lemma algebra1 (a b : ℝ) (ha : 0<a) (hb : 0<b) : a*b/(a+b)^2 = 2*a/(a+1)^2*(2*b/(b+1)^2)*(1-(a-1)/(a+1)*((b-1)/(b+1)))⁻¹*(1-(a-1)/(a+1)*((b-1)/(b+1)))⁻¹ := by
  have hx : (a+1)*(b+1) - (a-1)*(b-1) ≠ 0 := by nlinarith
  field_simp <;> first | positivity | ring

private lemma algebra2 (a b : ℝ) (ha : 0<a) (hb : 0<b) : a^2*b^2*(a+b)^2/(256*(a^2+a*b+b^2)^3) = 1/256*(a*b/(a+b)^2*(a*b/(a+b)^2)*(1-a*b/(a+b)^2)⁻¹*(1-a*b/(a+b)^2)⁻¹*(1-a*b/(a+b)^2)⁻¹) := by
  have hx : (a+b)^2 - a*b ≠ 0 := by nlinarith [mul_pos ha hb, sq_nonneg a, sq_nonneg b]
  field_simp <;> first | positivity | ring

theorem OMA.solution : type_of% @OMA.S_mo_361894.main := by
  intro n x
  let a (i : Fin n) : ℝ := ((x i : ℕ) : ℝ)
  have ha (i : Fin n) : 0 < a i := by dsimp [a]; exact_mod_cast (x i).property
  let u (i : Fin n) := (a i - 1) / (a i + 1)
  have hu (i : Fin n) : |u i| < 1 := by
    rw [abs_lt]
    have hp : 0 < a i + 1 := by linarith [ha i]
    exact ⟨(lt_div_iff₀ hp).2 (by linarith [ha i]), (div_lt_iff₀ hp).2 (by linarith)⟩
  let G := Matrix.of fun i j => (1-u i*u j)⁻¹
  have hG : G.PosSemidef := geometric _ (outer u) (by
    intro i j
    simp only [of_apply, Real.norm_eq_abs, abs_mul]
    simpa using mul_lt_mul_of_nonneg_of_pos (hu i) (hu j).le (abs_nonneg _) zero_lt_one)
  let r (i : Fin n) := 2*a i / (a i+1)^2
  let Q := Matrix.of fun i j => a i*a j / (a i+a j)^2
  have hQ : Q.PosSemidef := by
    have he : Q = ((Matrix.of fun i j => r i*r j) ⊙ G) ⊙ G := by
      apply Matrix.ext
      intro i j
      exact algebra1 _ _ (ha i) (ha j)
    rw [he]
    exact ((outer r).hadamard hG).hadamard hG
  let R := Matrix.of fun i j => (1-Q i j)⁻¹
  have hR : R.PosSemidef := geometric Q hQ (by
    intro i j
    have hi := ha i
    have hj := ha j
    change ‖a i*a j / (a i+a j)^2‖ < 1
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a i - a j)])
  have he : (Matrix.of fun i j => invJ (x i) (x j)) = (1/256 : ℝ) • ((((Q ⊙ Q) ⊙ R) ⊙ R) ⊙ R) := by
    apply Matrix.ext
    intro i j
    exact algebra2 _ _ (ha i) (ha j)
  rw [he]
  exact ((((hQ.hadamard hQ).hadamard hR).hadamard hR).hadamard hR).smul (by norm_num)

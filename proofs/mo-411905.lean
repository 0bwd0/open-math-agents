import OMAStatements.S_mo_411905
import Mathlib
open scoped BigOperators
private theorem weighted {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) (a : ℝ)
    (hv : v ≠ 0) (he : A.mulVec v = a • v) (hw : ∀ i, 0 < w i) :
    ∃ i, |a - A i i| * w i ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * w j := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, v t ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |v j| / w j) ⟨t, Finset.mem_univ _⟩
  let r := |v i| / w i
  have hr : 0 < r := lt_of_lt_of_le (div_pos (abs_pos.mpr ht) (hw t)) (hi t (Finset.mem_univ _))
  have hb (j) : |v j| ≤ w j * r := by
    rw [mul_comm]; exact (div_le_iff₀ (hw j)).mp (hi j (Finset.mem_univ _))
  have hri : w i * r = |v i| := by dsimp [r]; field_simp [(hw i).ne']
  have e : (∑ j, A i j * v j) = a * v i := congrFun he i
  have e' := Finset.sum_erase_add Finset.univ (fun j => A i j * v j) (Finset.mem_univ i)
  have eqn : (a - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by linarith [e']
  refine ⟨i, (mul_le_mul_iff_left₀ hr).mp ?_⟩
  calc
    |a - A i i| * w i * r = |(a - A i i) * v i| := by rw [mul_assoc, hri, abs_mul]
    _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j * v j| := by rw [eqn]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, (|A i j| * w j) * r := by
      apply Finset.sum_le_sum; intro j _; rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  intro n _ A hA ⟨w, hw, hd⟩ k
  let v := (hA.eigenvectorBasis k).ofLp
  have hv : v ≠ 0 := fun h => hA.eigenvectorBasis.toBasis.ne_zero k ((WithLp.ofLp_eq_zero _).mp h)
  have he := hA.mulVec_eigenvectorBasis k
  obtain ⟨i, hi⟩ := weighted A v w _ hv he hw
  obtain ⟨j, hj⟩ := weighted A v (fun _ => 1) _ hv he (fun _ => zero_lt_one)
  refine ⟨?_, j, by simpa using hj⟩
  have hl := (mul_lt_mul_iff_left₀ (hw i)).mp (hi.trans_lt (hd i))
  have := (abs_lt.mp hl).1
  linarith

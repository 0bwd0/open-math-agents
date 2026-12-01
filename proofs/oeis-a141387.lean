import OMAStatements.S_oeis_a141387
import Mathlib

open OMA.S_oeis_a141387

private lemma sqRaise (n : ℕ) (i j : Fin (n+1)) : raising n i j ^ 2 = if i.val = j.val+1 then (((n-j.val)*(j.val+1) : ℕ) : ℂ) else 0 := by
  unfold raising
  split <;> rename_i h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_cast
  · norm_num

private lemma downSum (n : ℕ) (k : Fin (n+1)) : (∑ j, raising n k j ^ 2) = (((n-k.val+1)*k.val : ℕ) : ℂ) := by
  simp only [sqRaise]
  by_cases h : k.val = 0
  · simp [h]
  · let p : Fin (n+1) := ⟨k.val-1, by have := k.isLt; omega⟩
    have hp : p.val+1 = k.val := by dsimp [p]; omega
    have eqv (j : Fin (n+1)) : k.val = j.val+1 ↔ j = p := by
      constructor
      · intro e; apply Fin.ext; omega
      · rintro rfl; omega
    simp only [eqv, Finset.sum_ite_eq', Finset.mem_univ, if_true, hp]
    have e : n-p.val = n-k.val+1 := by have := k.isLt; omega
    rw [e]

private lemma upSum (n : ℕ) (k : Fin (n+1)) : (∑ j, raising n j k ^ 2) = (((n-k.val)*(k.val+1) : ℕ) : ℂ) := by
  simp only [sqRaise]
  by_cases h : k.val < n
  · let p : Fin (n+1) := ⟨k.val+1, by omega⟩
    have eqv (j : Fin (n+1)) : j.val = k.val+1 ↔ j = p := by
      constructor
      · intro e; exact Fin.ext e
      · rintro rfl; rfl
    simp [eqv]
  · have e : n-k.val = 0 := by omega
    simp [e]

private lemma entries (n : ℕ) (k j : Fin (n+1)) :
    J₁ n k j * J₁ n j k = (raising n k j ^ 2 + raising n j k ^ 2)/4 ∧
    J₂ n k j * J₂ n j k = (raising n k j ^ 2 + raising n j k ^ 2)/4 := by
  simp only [J₁, J₂, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
  have hz : raising n k j = 0 ∨ raising n j k = 0 := by
    by_cases h : k.val = j.val+1
    · right; have e : j.val ≠ k.val+1 := by omega
      simp [raising,e]
    · left; simp [raising,h]
  rcases hz with h|h <;> rw [h] <;> constructor <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a141387.main := by
  intro n k
  have he : (∑ j, (raising n k j ^ 2 + raising n j k ^ 2)/4) = (triangle n k.val : ℂ)/4 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, downSum, upSum]
    unfold triangle
    push_cast
    have h : ((n-k.val : ℕ) : ℂ) = (n : ℂ) - k.val := Nat.cast_sub (by have := k.isLt; omega)
    rw [h]; ring
  constructor
  · simpa only [Matrix.mul_apply, fun j => (entries n k j).1] using he
  · simpa only [Matrix.mul_apply, fun j => (entries n k j).2] using he

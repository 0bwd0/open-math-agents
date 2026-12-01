import OMAStatements.S_mo_114530
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_114530.main := by
  classical
  intro n hn
  constructor
  · intro x
    constructor
    · intro h
      let b : Fin n → Bool := fun i => decide (0 ≤ x i)
      have he (i : Fin n) : (if b i then x i else -x i) = |x i| := by
        by_cases hi : 0 ≤ x i
        · simp [b, hi, abs_of_nonneg hi]
        · simp [b, hi, abs_of_neg (lt_of_not_ge hi)]
      exact ⟨b, fun i => (he i).symm ▸ abs_nonneg _, by simpa only [he] using h⟩
    · rintro ⟨b, hb, h⟩
      have he (i : Fin n) : (if b i then x i else -x i) = |x i| := by
        have hi := hb i
        cases e : b i <;> simp [e] at hi ⊢
        · exact (abs_of_nonpos hi).symm
        · exact (abs_of_nonneg hi).symm
      simpa only [he] using h
  · intro hc
    let j : Fin n := ⟨0, by omega⟩
    let e : Fin n → ℝ := fun i => if i = j then 1 else 0
    have hp : e ∈ {x : Fin n → ℝ | ∑ i, |x i| = 1} := by simp [e, abs_ite]
    have hm : -e ∈ {x : Fin n → ℝ | ∑ i, |x i| = 1} := by simpa using hp
    have h := hc hp hm (a := (1/2 : ℝ)) (b := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simpa using h

import OMAReductions.R_mo_514678_R1

/-! Synchronize the signs on the even and the odd index chains independently.
A positive choice of discriminant prescribes opposite signs two positions apart.
Credit: @RGerhardt-Pressmind. -/

namespace SignChain
private noncomputable def direction (b : ℕ → ℤ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | i + 2 => by
    classical
    exact if IsSquare (b (i+1)^2 - 4*b i*b (i+2)) then direction b i else !(direction b i)

private def signed (b : ℕ → ℤ) (i : ℕ) (d : Bool) : ℤ := if d then b i else -b i

theorem solve : OMA.R_mo_514678_R1.H2 := by
  classical
  intro n b h
  refine ⟨fun i => signed b i (direction b i), ?_, ?_⟩
  · intro i
    change signed b i (direction b i) = b i ∨ signed b i (direction b i) = -b i
    cases direction b i <;> simp [signed]
  intro i hi
  change IsSquare ((signed b (i+1) (direction b (i+1)))^2 -
    4 * signed b i (direction b i) * signed b (i+2) (direction b (i+2)))
  by_cases hm : IsSquare (b (i+1)^2 - 4*b i*b (i+2))
  · have link : direction b (i+2) = direction b i := by rw [direction, if_pos hm]
    rw [link]
    cases direction b i <;> cases direction b (i+1) <;>
      simp only [signed, Bool.false_eq_true, if_false, if_true] <;> convert hm using 1 <;> ring
  · have hp := (h i hi).resolve_left hm
    have link : direction b (i+2) = !(direction b i) := by rw [direction, if_neg hm]
    rw [link]
    cases direction b i <;> cases direction b (i+1) <;>
      simp only [signed, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true] <;>
      convert hp using 1 <;> ring
end SignChain

theorem OMA.solution : OMA.R_mo_514678_R1.H2 := SignChain.solve

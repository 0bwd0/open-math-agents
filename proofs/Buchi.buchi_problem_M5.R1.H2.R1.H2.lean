import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1
import Mathlib

/-!
For a final gap b and a positive drop t in consecutive gaps, the last
second-difference equation gives t * (2*y₂+t) = 2*(b²-1).
This bounds the drop by 2*b, and determines y₂ and y₃ after doubling.
Each possible pair can thus be checked by two integer square roots.
-/

namespace BuchiBoundedFinalGap

private def excludedPair (b t : ℤ) : Bool :=
  let u := 2 * (b ^ 2 - 1)
  if 3 ≤ b ∧ 0 < t ∧ u % t = 0 then
    let d := u / t
    if t ≤ d then
      let w₂ := d - t
      let w₃ := d + t + 2 * b
      let a := 8 + 2 * w₂ ^ 2 - w₃ ^ 2
      let c := 8 + 2 * a - w₂ ^ 2
      decide (Int.sqrt a * Int.sqrt a ≠ a ∨ Int.sqrt c * Int.sqrt c ≠ c)
    else true
  else true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checks (block : Fin 32) :
    ∀ j ∈ List.range 32, ∀ t ∈ List.range (2 * (32 * block.val + j) + 1),
      excludedPair (32 * block.val + j : ℕ) t = true := by
  fin_cases block <;> decide +kernel

private theorem checked (b t : ℕ) (hb : b < 1024) (ht : t ≤ 2*b) :
    excludedPair b t = true := by
  let block : Fin 32 := ⟨b / 32, by omega⟩
  have h := checks block (b % 32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have idx : 32 * block.val + b % 32 = b := by
    change 32 * (b / 32) + b % 32 = b
    omega
  rw [idx] at h
  exact h t (List.mem_range.mpr (by omega))

theorem eliminate :
    ∀ y0 y1 y2 y3 y4 : ℤ, 0 ≤ y0 → 0 ≤ y1 → 0 ≤ y2 →
      y2^2-2*y1^2+y0^2=2 → y3^2-2*y2^2+y1^2=2 → y4^2-2*y3^2+y2^2=2 →
      3 ≤ y4-y3 → y4-y3 ≤ 1023 → y4-y3 < y3-y2 → False := by
  intro y0 y1 y2 y3 y4 _ _ hy2 h12 h23 h34 hb hlo hdrop
  let b := y4-y3
  let t := y3-y2-b
  have hb' : 3 ≤ b := hb
  have hlo' : b ≤ 1023 := hlo
  have ht : 0 < t := by dsimp [t,b]; omega
  have hmul : 2 * (b^2-1) = t * (2*y2+t) := by
    dsimp [t,b]
    nlinarith only [h34]
  have bound : t ≤ 2*b := by
    by_contra! he
    have hprod : 0 ≤ (t-2*b)*(t+2*b) := mul_nonneg (by omega) (by omega)
    nlinarith only [hmul, hprod, sq_nonneg b, mul_nonneg ht.le hy2]
  have hmod : 2*(b^2-1)%t = 0 :=
    Int.emod_eq_zero_of_dvd ⟨2*y2+t, hmul⟩
  have hdiv : 2*(b^2-1)/t = 2*y2+t := by
    rw [hmul, Int.mul_ediv_cancel_left _ ht.ne']
  have cert := checked b.toNat t.toNat (by omega) (by omega)
  rw [Int.toNat_of_nonneg (show 0 ≤ b by omega), Int.toNat_of_nonneg ht.le] at cert
  have hge : t ≤ 2*y2+t := by omega
  have hw₂ : 2*y2+t-t = 2*y2 := by ring
  have hw₃ : 2*y2+t+t+2*b = 2*y3 := by dsimp [t]; ring
  have ha : 8+2*(2*y2)^2-(2*y3)^2 = (2*y1)*(2*y1) := by nlinarith only [h23]
  have hc : 8+2*((2*y1)*(2*y1))-(2*y2)^2 = (2*y0)*(2*y0) := by nlinarith only [h12]
  have square (x : ℤ) : Int.sqrt (x*x) * Int.sqrt (x*x) = x*x :=
    (Int.exists_mul_self _).mp ⟨x, rfl⟩
  simp [excludedPair, hb', ht, hmod, hdiv, hge, hw₂, hw₃, ha, hc, square] at cert

end BuchiBoundedFinalGap

theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H2 :=
  BuchiBoundedFinalGap.eliminate

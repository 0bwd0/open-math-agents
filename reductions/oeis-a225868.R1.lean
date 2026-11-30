import OMAStatements.S_oeis_a225868
import Mathlib.Tactic

namespace OMA.R_oeis_a225868_R1
open OMA.S_oeis_a225868

/-- A uniform exclusion for every possible exception identified in the OEIS entry. -/
theorem obstruction (t : ℕ) : ¬ InSeq ((60*t+37)^3-2) := by
  let m := (60*t+37)^3-2
  let a := 20*t+13
  let b := 1200*t^2+1440*t+433
  have hm : m = 216000*t^3+399600*t^2+246420*t+50651 := by
    dsimp [m]; have : (60*t+37)^3 = 216000*t^3+399600*t^2+246420*t+50653 := by ring
    omega
  have hfac : m+10 = 9*a*b := by rw [hm]; dsimp [a,b]; ring
  have hb : 3 < b := by dsimp [b]; omega
  have ha : 3 < a := by dsimp [a]; omega
  have hab : a < b := by dsimp [a,b]; omega
  let s : Finset ℕ := {9, 3*a, 3*b, a*b}
  have h12 : 9 < 3*a := by omega
  have h23 : 3*a < 3*b := by omega
  have h34 : 3*b < a*b := Nat.mul_lt_mul_of_pos_right ha (by omega)
  have hs : s.card = 4 := by
    dsimp [s]; simp [ne_of_lt h12, ne_of_lt h23, ne_of_lt h34,
      ne_of_lt (h12.trans h23), ne_of_lt (h23.trans h34), ne_of_lt ((h12.trans h23).trans h34)]
  have hsub : s ⊆ (m+10).divisors.filter (fun d => 1 < d ∧ 10 ∣ m+d) := by
    intro d hd
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hd
    have test (d : ℕ) (h : d ∣ 9*a*b) (hd : 1 < d) (hres : 10 ∣ m+d) :
        d ∈ (m+10).divisors.filter (fun x => 1 < x ∧ 10 ∣ m+x) := by
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfac ▸ h, by omega⟩, hd, hres⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact test _ ⟨a*b, by ring⟩ (by omega) (by
        rw [hm]; exact ⟨21600*t^3+39960*t^2+24642*t+5066, by ring⟩)
    · exact test _ ⟨3*b, by ring⟩ (by omega) (by
        rw [hm]; dsimp [a]; exact ⟨21600*t^3+39960*t^2+24648*t+5069, by ring⟩)
    · exact test _ ⟨3*a, by ring⟩ (by omega) (by
        rw [hm]; dsimp [b]; exact ⟨21600*t^3+40320*t^2+25074*t+5195, by ring⟩)
    · exact test _ ⟨9, by ring⟩ (by omega) (by
        rw [hm]; dsimp [a,b]; exact ⟨24000*t^3+44400*t^2+27380*t+5628, by ring⟩)
  have hc : 4 ≤ cnt m 10 := hs ▸ Finset.card_le_card hsub
  have hk : 10 ∈ Finset.Icc 2 ((m-2)/2) := by rw [hm]; simp; omega
  have hf : cnt m 10 ≤ f m := Finset.le_sup (f := cnt m) hk
  change f m ≠ 3
  omega

/-- The divisor-count classification at `k = 2` from Shevelev's OEIS comment. -/
def H1 : Prop := ∀ m : ℕ, InSeq m → m.Prime →
    (m + 2).Prime ∨ (m + 2).primeFactorsList.length = 2 ∨
      ∃ q : ℕ, q.Prime ∧ m + 2 = q^3

/-- The remaining congruence in the cube case, also recorded in the OEIS entry. -/
def H2 : Prop := ∀ m q : ℕ, InSeq m → m.Prime → q.Prime → m + 2 = q^3 → q % 60 = 37

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225868.main := by
  intro h₁ h₂ m hm hp
  rcases h₁ m hm hp with h | h | ⟨q, hq, heq⟩
  · exact Or.inl h
  · exact Or.inr h
  · have hmod := h₂ m q hm hp hq heq
    have hqform : q = 60*(q/60)+37 := by omega
    have he : m = (60*(q/60)+37)^3-2 := by rw [← hqform, ← heq]; omega
    exact False.elim (obstruction (q/60) (he ▸ hm))

end OMA.R_oeis_a225868_R1

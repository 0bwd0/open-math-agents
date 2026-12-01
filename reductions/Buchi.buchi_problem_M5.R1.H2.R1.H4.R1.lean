import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1
import Mathlib

/-!
The three normalized gap drops a, b, c and their polynomial relation come
from the merged parent reduction by @avatarneil (PR 122316).
For 7 through 32 as the smallest drop, the degree-six expression never
lies in (0,d²] when d is positive. The square of gcd(d,n) must lie
in this interval. The residual cases distinguish the 3-part of d.
-/

namespace OMA.R_Buchi_buchi_problem_M5_R1_H2_R1_H4_R1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checks (i : Fin 26) :
    ∀ b ∈ List.range (4 * (i.val + 7)), i.val + 7 < b →
    ∀ a ∈ List.range (9*b+1), b < a →
    let A : ℤ := a
    let B : ℤ := b
    let C : ℤ := (i.val + 7 : ℕ)
    let d := (4*C-B)*A-B*(2*B+C)
    let t := (B-C)*A+(2*B+C)*(B+C)
    let n := (A-B)*t
    let F := n^2-2*A*B*d^2-6*A*B*t*d
    0<d → F≤0 ∨ d^2<F := by
  fin_cases i <;> decide +kernel

private theorem separate (a b c : ℕ) (hlo : 7≤c) (hhi : c≤32)
    (hcb : c<b) (hbc : b<4*c) (hba : b<a) (hab : a≤9*b) :
    let A : ℤ := a
    let B : ℤ := b
    let C : ℤ := c
    let d := (4*C-B)*A-B*(2*B+C)
    let t := (B-C)*A+(2*B+C)*(B+C)
    let n := (A-B)*t
    let F := n^2-2*A*B*d^2-6*A*B*t*d
    0<d → F≤0 ∨ d^2<F := by
  let i : Fin 26 := ⟨c-7, by omega⟩
  have hi : i.val + 7 = c := by change c-7+7=c; omega
  have h := checks i
  rw [hi] at h
  exact h b (List.mem_range.mpr hbc) hcb a (List.mem_range.mpr (by omega)) hba

def H1 : Prop := ∀ a b c : ℤ, 32<c → c<b → b<a → a≤9*b → b<4*c →
  Int.gcd a (Int.gcd b c) = 1 →
  let d := (4*c-b)*a-b*(2*b+c)
  let t := (b-c)*a+(2*b+c)*(b+c)
  let n := (a-b)*t
  let h : ℤ := Int.gcd d n
  (3 : ℤ) ∣ d → 0<d → h ∣ 6*b*c*(b-c)*(b+2*c)*(2*b+c) →
  n^2-2*a*b*d^2-6*a*b*t*d=h^2 →
  ∀ g q u x : ℤ, 0<g → d=g*h → n=q*h → Odd q →
  let p := q+2*g*a
  let s := q-2*g*(b+c)
  1023<s → 2*g*a*u=q^2+2*g*a*q+2*g^2*a^2-1 →
  2*x+1=p*(2*u-p) → 10^6<x → 0≤u-p → (u-p)^7≤15*(x+4)^4 →
  (100800 : ℤ) ∣ (u-p)^2-x^2 → False

def H2 : Prop := ∀ a b c : ℤ, 32<c → c<b → b<a → a≤9*b → b<4*c →
  Int.gcd a (Int.gcd b c) = 1 →
  let d := (4*c-b)*a-b*(2*b+c)
  let t := (b-c)*a+(2*b+c)*(b+c)
  let n := (a-b)*t
  let h : ℤ := Int.gcd d n
  ¬ (3 : ℤ) ∣ d → 0<d → h ∣ 6*b*c*(b-c)*(b+2*c)*(2*b+c) →
  n^2-2*a*b*d^2-6*a*b*t*d=h^2 →
  ∀ g q u x : ℤ, 0<g → d=g*h → n=q*h → Odd q →
  let p := q+2*g*a
  let s := q-2*g*(b+c)
  1023<s → 2*g*a*u=q^2+2*g*a*q+2*g^2*a^2-1 →
  2*x+1=p*(2*u-p) → 10^6<x → 0≤u-p → (u-p)^7≤15*(x+4)^4 →
  (100800 : ℤ) ∣ (u-p)^2-x^2 → False

theorem main : H1 → H2 → OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H4 := by
  intro h1 h2
  dsimp only [OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H4]
  intro a b c hc hcb hba hab hbc hprim hd hdiv heq
  let d := (4*c-b)*a-b*(2*b+c)
  let t := (b-c)*a+(2*b+c)*(b+c)
  let n := (a-b)*t
  let F := n^2-2*a*b*d^2-6*a*b*t*d
  change 0 < d at hd
  change F = (Int.gcd d n : ℤ)^2 at heq
  by_cases small : c ≤ 32
  · exfalso
    have hs := separate a.toNat b.toNat c.toNat (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_of_nonneg (show 0 ≤ a by omega),
      Int.toNat_of_nonneg (show 0 ≤ b by omega),
      Int.toNat_of_nonneg (show 0 ≤ c by omega)] at hs
    change (0 < d → F ≤ 0 ∨ d^2 < F) at hs
    have hpos : 0 < (Int.gcd d n : ℤ) := by
      exact_mod_cast Int.gcd_pos_of_ne_zero_left n hd.ne'
    have hle : (Int.gcd d n : ℤ) ≤ d := Int.le_of_dvd hd (Int.gcd_dvd_left d n)
    rcases hs hd with hlo | hhi
    · nlinarith only [heq, hlo, mul_pos hpos hpos]
    · nlinarith only [heq, hhi, mul_nonneg (sub_nonneg.mpr hle)
        (show 0 ≤ d + (Int.gcd d n : ℤ) by omega)]
  · by_cases h3 : (3 : ℤ) ∣ d
    · exact h1 a b c (by omega) hcb hba hab hbc hprim h3 hd hdiv heq
    · exact h2 a b c (by omega) hcb hba hab hbc hprim h3 hd hdiv heq

end OMA.R_Buchi_buchi_problem_M5_R1_H2_R1_H4_R1

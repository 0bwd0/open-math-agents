import OMAStatements.S_mo_501888

/-! The residue-spacing obstruction is due to @Lavi246. We formalize it via the square-zero
increments in the cyclic base-five orbit. The earlier finite reduction R1 considered n ≤ 1000. -/
-- Credit: @n1stal

namespace OMA.R_mo_501888_R2

open Finset

private def word (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 5 * word a k + a (k+1)

private lemma word_eq (a : ℕ → ℕ) (N : ℕ) :
    word a N = ∑ i ∈ Icc 1 N, a i * 5^(N-i) := by
  induction N with
  | zero => simp [word]
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N+1), word, ih, Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have le := (mem_Icc.mp hi).2
    rw [show N+1-i=(N-i)+1 by omega, pow_succ]
    ring

private lemma word_div (a : ℕ → ℕ) (N : ℕ) (ha : ∀ i ∈ Icc 1 N, a i ≤ 4) (j s : ℕ) (le : j+s≤N) :
    word a (j+s) / 5^s = word a j := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hd := ha (j+s+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [Nat.pow_succ', ←Nat.div_div_eq_div_mul, show j+(s+1) = j+s+1 by omega, word,
      Nat.mul_add_div (by decide : 0<5), Nat.div_eq_of_lt (by omega : a (j+s+1)<5), add_zero]
    exact ih (by omega)

private lemma orbit_digits (N n : ℕ) (a : ℕ → ℕ) (hN : 0<N) (hn : 2≤n)
    (ha : ∀ i ∈ Icc 1 N, a i = 0 ∨ a i = 4) (eqn : 5^N-1 = n^2*word a N) :
    ∀ j : ℕ, 5*(5^j % n^2) < n^2 ∨ 4*n^2 ≤ 5*(5^j % n^2) := by
  let m := n^2
  have hm : 4 ≤ m := by dsimp [m]; nlinarith
  have hpos : 0 < 5^N := by positivity
  have hbase : 5^N = m*word a N+1 := by dsimp [m]; omega
  have digits (j : ℕ) (le : j≤N) : 5^j/m = word a j := by
    have top : 5^N / m = word a N := by
      rw [hbase, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : 1<m), add_zero]
    have hj : j+(N-j)=N := by omega
    have wd := word_div a N (fun i hi => by rcases ha i hi with h|h <;> omega) j (N-j) (by omega)
    have hp : 5^N = 5^j*5^(N-j) := (congrArg (5^·) hj.symm).trans (pow_add 5 j (N-j))
    rw [hj, ←top, Nat.div_div_eq_div_mul, Nat.mul_comm m, ←Nat.div_div_eq_div_mul,
      hp, Nat.mul_div_cancel _ (by positivity : 0 < 5^(N-j))] at wd
    exact wd
  have finite (j : ℕ) (hj : j<N) : 5*(5^j % m)<m ∨ 4*m≤5*(5^j % m) := by
    have a1 := Nat.mod_add_div (5^j) m
    have a2 := Nat.mod_add_div (5^(j+1)) m
    rw [digits j (by omega)] at a1
    rw [digits (j+1) (by omega), word] at a2
    have rem := Nat.mod_lt (5^(j+1)) (by omega : 0<m)
    have ident : 5*(5^j%m) = m*a (j+1) + 5^(j+1)%m := by
      nlinarith [congrArg (fun x : ℕ => 5*x) a1, pow_succ 5 j]
    rcases ha (j+1) (mem_Icc.mpr ⟨by omega,by omega⟩) with h|h
    · left; simpa [h] using ident.trans_lt (by simpa [h] using rem)
    · right; rw [ident,h]; omega
  have per : 5 ^ N ≡ 1 [MOD m] := by simp [Nat.ModEq, hbase, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1<m)]
  intro j
  have hj : 5^j ≡ 5^(j%N) [MOD m] := by
    calc 5^j = 5^(j%N+N*(j/N)) := congrArg (5^·) (Nat.mod_add_div j N).symm
      _ = 5^(j%N) * (5^N)^(j/N) := by rw [pow_add,pow_mul]
      _ ≡ 5^(j%N)*1^(j/N) [MOD m] := Nat.ModEq.mul_left _ (per.pow _)
      _ = _ := by simp
  change 5*(5^j%m)<m ∨ 4*m≤5*(5^j%m)
  rw [show 5^j%m = 5^(j%N)%m from hj]
  exact finite _ (Nat.mod_lt j hN)

private lemma maximal_word (a : ℕ → ℕ) (N : ℕ) (digits : ∀ i ∈ Icc 1 N, a i=0 ∨ a i=4)
    (eqn : word a N + 1 = 5^N) : ∀ i ∈ Icc 1 N, a i=4 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [word,pow_succ] at eqn
    have last := digits (N+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    have hl : a (N+1) = 4 := by omega
    have prev := ih (fun i hi => digits i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩)) (by omega)
    intro i hi
    by_cases h : i=N+1
    · simpa [h] using hl
    · exact prev _ (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,by have := (mem_Icc.mp hi).2; omega⟩)

/-- A nontrivial square-zero increment in the power orbit forces a visit to its middle three fifths. -/
def H1 : Prop := ∀ m : ℕ, 4≤m →
  (∀ j : ℕ, 5*(5^j%m)<m ∨ 4*m≤5*(5^j%m)) →
  ∀ t d : ℕ, 5^t ≡ 1+d [MOD m] → m ∣ d^2 → m ∣ d

/-- Only denominators for which the period stays the same on deleting any prime divisor of n
from the modulus n² remain. The first premise is the period supplied by the digit word. -/
def H2 : Prop := ∀ n : ℕ, 2≤n →
  (∃ N : ℕ, 0<N ∧ n^2 ∣ 5^N-1) →
  (∀ p : ℕ, p.Prime → p ∣ n → ∀ t : ℕ, n^2/p ∣ 5^t-1 → n^2 ∣ 5^t-1) →
  ∃ j : ℕ, n^2 ≤ 5*(5^j % n^2) ∧ 5*(5^j % n^2) < 4*n^2

theorem main : H1 → H2 → type_of% @OMA.S_mo_501888.main := by
  intro lift residual N n a hN hn ha eqn
  rw [←word_eq] at eqn
  by_cases small : n=1
  · subst n
    simp only [one_pow,one_mul] at eqn
    have hpos : 0<5^N := by positivity
    exact ⟨rfl,maximal_word a N ha (by omega)⟩
  · have two : 2≤n := by omega
    have avoid := orbit_digits N n a hN two ha eqn
    have bound := lift (n^2) (by nlinarith) avoid
    have stable (p : ℕ) (hp : p.Prime) (hd : p ∣ n) (t : ℕ) (hdiv : n^2/p ∣ 5^t-1) : n^2 ∣ 5^t-1 := by
      have pos : 0<5^t := by positivity
      apply bound t (5^t-1) (by rw [show 1+(5^t-1)=5^t by omega])
      obtain ⟨q,hq⟩ := hd
      obtain ⟨c,hc⟩ := hdiv
      have eq : n^2/p = p*q^2 := by
        rw [hq,show (p*q)^2=p*(p*q^2) by ring, Nat.mul_div_cancel_left _ hp.pos]
      refine ⟨q^2*c^2,?_⟩
      rw [hc,eq,hq]
      ring
    obtain ⟨j,lo,hi⟩ := residual n two ⟨N,hN,word a N,eqn⟩ stable
    rcases avoid j with h|h <;> omega

end OMA.R_mo_501888_R2

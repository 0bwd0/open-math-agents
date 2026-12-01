import OMAStatements.S_oeis_a308643
import Mathlib
open OMA.S_oeis_a308643

private theorem ident {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) : third p q + p + q = p*q := by
  have a := Nat.sub_add_cancel (show 1 ≤ p by omega)
  have b := Nat.sub_add_cancel (show 1 ≤ q by omega)
  have c := Nat.sub_add_cancel (one_le_mul_of_one_le_of_one_le (show 1 ≤ p-1 by omega) (show 1 ≤ q-1 by omega))
  unfold third
  nlinarith [congrArg₂ (· * ·) a b]

private theorem inclusion (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q) (hn : p ≠ q) (hr : (third p q).Prime) : term (p*q*third p q) := by
  have hp3 : 3 ≤ p := by obtain ⟨k,h⟩ := op; have := hp.two_le; omega
  have hq3 : 3 ≤ q := by obtain ⟨k,h⟩ := oq; have := hq.two_le; omega
  let r := third p q
  have e : r + p + q = p*q := ident hp3 hq3
  have m : (p-3+3)*(q-3+3) = p*q := by rw [Nat.sub_add_cancel hp3,Nat.sub_add_cancel hq3]
  have pa := Nat.sub_add_cancel hp3
  have qa := Nat.sub_add_cancel hq3
  have hpos : 0 < (p-3)+(q-3) := by omega
  have hpr : p < r := by nlinarith [Nat.zero_le ((p-3)*(q-3))]
  have hqr : q < r := by nlinarith [Nat.zero_le ((p-3)*(q-3))]
  have hr' : r.Prime := hr
  change Odd (p*q*r) ∧ _
  refine ⟨(op.mul oq).mul (hr'.odd_of_ne_two (by omega)), by nlinarith [Nat.mul_le_mul_left p hq3, Nat.mul_le_mul_left (p*q) hr'.one_lt.le], Nat.not_prime_mul (by nlinarith [Nat.mul_le_mul_left p hq3]) hr'.ne_one, ?_, ?_⟩
  · rw [Nat.squarefree_mul (Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_primes hp hr').mpr hpr.ne,(Nat.coprime_primes hq hr').mpr hqr.ne⟩), Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hn)]
    exact ⟨⟨hp.prime.squarefree,hq.prime.squarefree⟩,hr'.prime.squarefree⟩
  · change (∑ t ∈ (p*q*r).primeFactors, t) ∣ p*q*r
    rw [Nat.primeFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr'.ne_zero, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, hr'.primeFactors]
    simpa [Finset.union_assoc, hn, hpr.ne, hqr.ne, ← e, add_comm, add_left_comm, add_assoc] using (dvd_mul_right (p*q) r)

theorem OMA.solution : type_of% @OMA.S_oeis_a308643.main := by
  refine ⟨inclusion, ?_⟩
  intro D p hp op B
  have p3 : 3 ≤ p := by obtain ⟨k,h⟩ := op; have := hp.two_le; omega
  obtain ⟨q,hq,qp,rp⟩ := D 1 0 (p-1) (-p) (by decide) (by omega) (by
    intro l hl; use 1; simp; intro h
    rw [show (p:ℤ)-1 + -p = -1 by ring, dvd_neg] at h
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) h; have := hl.two_le; omega) (B+p)
  simp at qp
  have oq := qp.odd_of_ne_two (by omega)
  have e := ident p3 (show 3 ≤ q by omega)
  have e' : (third p q : ℤ) + p + q = (p:ℤ)*q := by exact_mod_cast e
  have he : ((p:ℤ)-1)*q + (-p) = (third p q : ℤ) := by linarith
  rw [he, Int.toNat_natCast] at rp
  refine ⟨q,qp,oq,by omega,rp,?_,inclusion _ _ hp qp op oq (by omega) rp⟩
  have := Nat.mul_le_mul_right q (show 1 ≤ p by omega); have := Nat.mul_le_mul_left (p*q) rp.pos; simp at *; omega

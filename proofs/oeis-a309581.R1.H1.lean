import OMAReductions.R_oeis_a309581_R1

/-!
Pell periods for primes congruent to 3 modulo 8.
Uses the defining Pell recurrence, the supplementary quadratic reciprocity law for 2,
and the matrix A = [[2,1],[1,0]]. This proof does not establish the density statement.
Known mathematical result recorded at https://oeis.org/A309581/internal.
Related source: Jianing Song, Entry points and periods of Lucas sequences,
https://oeis.org/A053027/a053027_1.pdf, Sections 1 and 2 (Proposition 2.1).
This file supplies a direct matrix proof of that existing fact, not a new density result.
Statement credit: Sudharsan Rajendiran; reduction credit: @kaitsbox37-pixel.
-/

open Matrix OMA.S_oeis_a309581
namespace PellPeriod

def A (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![2,1;1,0]

theorem two_pow_half {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    (2 : ZMod p) ^ (p / 2) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hn : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    simp [hp8]
  have hl : legendreSym p 2 = -1 := (legendreSym.eq_neg_one_iff' p).2 hn
  have he := legendreSym.eq_pow p 2
  simpa [hl] using he.symm

theorem A_pow_prime_add_one {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    A p ^ (p + 1) = -1 := by
  let B : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1,1;1,-1]
  have hA : A p = 1 + B := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.one_apply]
  have hB : B ^ 2 = (2 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hpodd : p = 2 * (p / 2) + 1 := by omega
  have hBp : B ^ p = -B := by
    calc
      B ^ p = B ^ (2 * (p / 2) + 1) := by rw [← hpodd]
      _ = (B ^ 2) ^ (p / 2) * B := by rw [pow_add, pow_mul, pow_one]
      _ = -B := by rw [hB, smul_pow, one_pow, two_pow_half hp8]; simp
  have hAp : A p ^ p = 1 - B := by
    rw [hA, add_pow_char_of_commute p (Commute.one_left B), one_pow, hBp]
    simp only [sub_eq_add_neg]
  rw [pow_succ, hAp, hA]
  calc
    (1 - B) * (1 + B) = 1 - B ^ 2 := by noncomm_ring
    _ = -1 := by rw [hB]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

theorem A_pow_scalar_eq_one_or_neg_one {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3)
    (n : ℕ) (c : ZMod p) (hc : A p ^ n = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    A p ^ n = 1 ∨ A p ^ n = -1 := by
  have hdet : (A p).det = -1 := by norm_num [A, Matrix.det_fin_two]
  have he : c ^ 2 = (-1 : ZMod p) ^ n := by
    have h := congrArg Matrix.det hc
    simpa [Matrix.det_pow, Matrix.det_smul, hdet] using h.symm
  have hn : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have heone : c ^ 2 = 1 := by
    rw [neg_one_pow_eq_ite] at he
    split_ifs at he with hne
    · exact he
    · exact (hn ⟨c, by simpa [pow_two] using he.symm⟩).elim
  obtain rfl | rfl := sq_eq_one_iff.mp heone
  · exact Or.inl (by simpa using hc)
  · exact Or.inr (by simpa using hc)

lemma pell_matrix (p n : ℕ) :
    A p ^ n = !![(pell (n+1) : ZMod p), pell n;
      pell n, (pell (n+1) : ZMod p) - 2 * pell n] := by
  induction n with
  | zero =>
    norm_num [A, pell]
    exact Matrix.one_fin_two
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, pell, Nat.cast_add, Nat.cast_mul] <;> ring

lemma pow_eq_one_iff (p n : ℕ) :
    A p ^ n = 1 ↔ p ∣ pell n ∧ pell (n+1) % p = 1 % p := by
  rw [pell_matrix]
  constructor
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_eq] at h01 h00
    exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp h01,
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h00)⟩
  · rintro ⟨hz, h1⟩
    have hz' : (pell n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hz
    have h1' : (pell (n+1) : ZMod p) = 1 :=
      by simpa using (ZMod.natCast_eq_natCast_iff (pell (n+1)) 1 p).mpr h1
    simp [hz', h1', Matrix.one_fin_two]

lemma period_eq_order (p : ℕ) (h : IsOfFinOrder (A p)) :
    period p = orderOf (A p) := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨h.orderOf_pos, (pow_eq_one_iff p _).mp (pow_orderOf_eq_one _)⟩
  · intro n hn
    exact orderOf_le_of_pow_eq_one hn.1 ((pow_eq_one_iff p n).mpr hn.2)

lemma zero_iff_scalar (p n : ℕ) :
    p ∣ pell n ↔ ∃ c : ZMod p, A p ^ n = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [pell_matrix]
  constructor
  · intro hz
    have hz' : (pell n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hz
    refine ⟨pell (n+1), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hz', Matrix.one_fin_two]
  · rintro ⟨c, hc⟩
    have h01 := congr_fun (congr_fun hc 0) 1
    have hz : (pell n : ZMod p) = 0 := by simpa [Matrix.smul_apply] using h01
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz


/-- In a positive finite period, the identity and a distinct power each occur once. -/
lemma count_two_powers {M : Type*} [Monoid M] (a b : M)
    (ha : 0 < orderOf a) (hb : b ≠ 1) (hex : ∃ m : ℕ, a ^ m = b)
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k : ℕ, P k ↔ a ^ k = 1 ∨ a ^ k = b) :
    ((Finset.range (orderOf a)).filter P).card = 2 := by
  classical
  obtain ⟨m, hm⟩ := hex
  let r := m % orderOf a
  have hr : r < orderOf a := Nat.mod_lt m ha
  have hp : a ^ r = b := (pow_mod_orderOf a m).trans hm
  have hr0 : r ≠ 0 := by
    intro h
    apply hb
    simpa [h] using hp.symm
  have heq : (Finset.range (orderOf a)).filter P = {0, r} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, hP]
    constructor
    · rintro ⟨hk, h | h⟩
      · exact Or.inl (pow_injOn_Iio_orderOf hk ha (by simpa using h))
      · exact Or.inr (pow_injOn_Iio_orderOf hk hr (h.trans hp.symm))
    · rintro (rfl | rfl)
      · exact ⟨ha, Or.inl (pow_zero a)⟩
      · exact ⟨hr, Or.inr hp⟩
  rw [heq]
  simp [hr0.symm]

end PellPeriod

open PellPeriod in
theorem OMA.solution : OMA.R_oeis_a309581_R1.H1 := by
  intro p hp hp8
  letI : Fact p.Prime := ⟨hp⟩
  have hneg : A p ^ (p + 1) = -1 := A_pow_prime_add_one hp8
  have hfin : IsOfFinOrder (A p) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨(p + 1) * 2, by omega, ?_⟩
    rw [pow_mul, hneg]
    simp
  have hminus : (-1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠ 1 := by
    intro h
    have he : (-1 : ZMod p) = 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 0 0) h
    have htwo : (2 : ZMod p) = 0 := by linear_combination -he
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using htwo)
    have hp_le := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hzero (n : ℕ) : p ∣ pell n ↔ A p ^ n = 1 ∨ A p ^ n = -1 := by
    rw [zero_iff_scalar]
    constructor
    · rintro ⟨c, hc⟩
      exact A_pow_scalar_eq_one_or_neg_one hp8 n c hc
    · rintro (h | h)
      · exact ⟨1, by simpa using h⟩
      · exact ⟨-1, by simpa using h⟩
  unfold zeros
  rw [period_eq_order p hfin]
  exact count_two_powers (A p) (-1) hfin.orderOf_pos hminus
    ⟨p+1, hneg⟩ (fun n => p ∣ pell n) hzero

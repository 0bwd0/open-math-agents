import OMAReductions.R_oeis_a309581_R1

/-!
Residue-class obstruction for two zeros in a fundamental Pell period.
The prime 2 has one zero; primes 7 modulo 8 also have one zero, while primes
5 modulo 8 have at least four. Thus exactly two zeros require 1 or 3 modulo 8.
Source: https://oeis.org/A309581/internal.
Related source: Jianing Song, Entry points and periods of Lucas sequences,
https://oeis.org/A053027/a053027_1.pdf, Sections 1 and 2 (Proposition 2.1).
This proves only the existing leaf, not the conjectured density 5/12.
Registered Lean statement credit: Sudharsan Rajendiran; OEIS entry: Jianing Song.
Reduction credit: @kaitsbox37-pixel.
-/

open Matrix OMA.S_oeis_a309581
namespace PellPeriod

def A (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![2,1;1,0]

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



lemma zeros_two : zeros 2 = 1 := by
  have hsq : A 2 ^ 2 = 1 := by decide
  have hne : A 2 ≠ 1 := by decide
  have ho : orderOf (A 2) = 2 := by
    apply (orderOf_eq_iff (by decide : 0 < 2)).mpr
    refine ⟨hsq, ?_⟩
    intro m hm hm0
    have he : m = 1 := by omega
    simpa [he] using hne
  have hf : IsOfFinOrder (A 2) := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hsq⟩
  unfold zeros
  rw [period_eq_order 2 hf, ho]
  decide


lemma scalar_order_le_zeros (p n : ℕ) (hf : IsOfFinOrder (A p))
    (c : ZMod p) (hc : A p ^ n = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    orderOf c ≤ zeros p := by
  unfold zeros
  rw [period_eq_order p hf]
  apply Finset.le_card_of_inj_on_range (fun i => (n*i) % orderOf (A p))
  · intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hf.orderOf_pos), ?_⟩
    rw [zero_iff_scalar]
    refine ⟨c ^ i, ?_⟩
    rw [pow_mod_orderOf, pow_mul, hc, smul_pow, one_pow]
  · intro i hi j hj hij
    apply pow_injOn_Iio_orderOf hi hj
    have he := congrArg (fun k => A p ^ k) hij
    simp only [pow_mod_orderOf, pow_mul, hc, smul_pow, one_pow] at he
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 0 0) he

lemma scalar_order_four {p : ℕ} (hp : 2 < p) (c : ZMod p) (hc : c ^ 2 = -1) :
    orderOf c = 4 := by
  have hminus : (-1 : ZMod p) ≠ 1 := by
    intro h
    have htwo : (2 : ZMod p) = 0 := by linear_combination -h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using htwo)
    have hp_le := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hnot : c ^ 2 ^ 1 ≠ 1 := by simpa [hc] using hminus
  have hfin : c ^ 2 ^ (1+1) = 1 := by
    change c ^ (2*2) = 1
    rw [pow_mul, hc]
    simp
  exact orderOf_eq_prime_pow (p := 2) (n := 1) hnot hfin

theorem two_pow_half_five {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    (2 : ZMod p) ^ (p / 2) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hn : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    simp [hp8]
  have hl : legendreSym p 2 = -1 := (legendreSym.eq_neg_one_iff' p).2 hn
  have he := legendreSym.eq_pow p 2
  simpa [hl] using he.symm

theorem A_pow_prime_add_one_five {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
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
      _ = -B := by rw [hB, smul_pow, one_pow, two_pow_half_five hp8]; simp
  have hAp : A p ^ p = 1 - B := by
    rw [hA, add_pow_char_of_commute p (Commute.one_left B), one_pow, hBp]
    simp only [sub_eq_add_neg]
  rw [pow_succ, hAp, hA]
  calc
    (1 - B) * (1 + B) = 1 - B ^ 2 := by noncomm_ring
    _ = -1 := by rw [hB]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

theorem scalar_of_sq_neg_one_det_neg_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) K) (hsq : M ^ 2 = -1) (hdet : M.det = -1) :
    ∃ c : K, M = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have hCH : M ^ 2 + M.det • (1 : Matrix (Fin 2) (Fin 2) K) = M.trace • M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Matrix.det_fin_two, Matrix.trace,
        Matrix.diag, Fin.sum_univ_two, Matrix.one_apply] <;> ring
  rw [hsq, hdet] at hCH
  have ht : M.trace ≠ 0 := by
    intro ht
    have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) K => N 0 0) hCH
    simp [ht] at h
    exact h2 (by linear_combination -h)
  refine ⟨(-2) / M.trace, ?_⟩
  ext i j
  apply mul_left_cancel₀ ht
  have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) K => N i j) hCH
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
  calc
    M.trace * M i j = (-2) * (1 : Matrix (Fin 2) (Fin 2) K) i j := by
      linear_combination -h
    _ = M.trace * ((-2 / M.trace) * (1 : Matrix (Fin 2) (Fin 2) K) i j) := by
      field_simp

theorem A_pow_half_prime_add_one_scalar {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    ∃ c : ZMod p, c ^ 2 = -1 ∧
      A p ^ ((p + 1) / 2) = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hp_le := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hm : (p + 1) / 2 * 2 = p + 1 := by omega
  have hmod : (p + 1) / 2 % 2 = 1 := by omega
  have hodd : Odd ((p + 1) / 2) := Nat.odd_iff.mpr hmod
  have hsq : (A p ^ ((p + 1) / 2)) ^ 2 = -1 := by
    rw [← pow_mul, hm, A_pow_prime_add_one_five hp8]
  have hdet : (A p ^ ((p + 1) / 2)).det = -1 := by
    rw [Matrix.det_pow]
    have hd : (A p).det = -1 := by norm_num [A, Matrix.det_fin_two]
    rw [hd, hodd.neg_one_pow]
  obtain ⟨c, hc⟩ := scalar_of_sq_neg_one_det_neg_one h2 _ hsq hdet
  refine ⟨c, ?_, hc⟩
  rw [hc, smul_pow, one_pow] at hsq
  simpa using congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod p) => N 0 0) hsq


lemma two_pow_half_of_mod_eight_eq_seven {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 7) : (2 : ZMod p) ^ (p / 2) = 1 := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hp_le := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hs : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inr hp8)
  have hl : legendreSym p 2 = 1 := (legendreSym.eq_one_iff' p h2).2 hs
  have he := legendreSym.eq_pow p 2
  simpa [hl] using he.symm

lemma A_pow_prime_sub_one {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 7) :
    A p ^ (p - 1) = 1 := by
  let B : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1,1;1,-1]
  let C : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0,1;1,-2]
  have hA : A p = 1 + B := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.one_apply]
  have hB : B ^ 2 = (2 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hAC : A p * C = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, C, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hpodd : p = 2 * (p / 2) + 1 := by omega
  have hBp : B ^ p = B := by
    calc
      B ^ p = B ^ (2 * (p / 2) + 1) := by rw [← hpodd]
      _ = (B ^ 2) ^ (p / 2) * B := by rw [pow_add, pow_mul, pow_one]
      _ = B := by rw [hB, smul_pow, one_pow, two_pow_half_of_mod_eight_eq_seven hp8]; simp
  have hAp : A p ^ p = A p := by
    rw [hA, add_pow_char_of_commute p (Commute.one_left B), one_pow, hBp]
  calc
    A p ^ (p - 1) = A p ^ (p - 1) * (A p * C) := by rw [hAC, mul_one]
    _ = (A p ^ (p - 1) * A p) * C := by rw [mul_assoc]
    _ = A p ^ p * C := by rw [← pow_succ]; congr 2; omega
    _ = 1 := by rw [hAp, hAC]

lemma neg_one_ne_one_of_mod_eight_eq_seven {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 7) : (-1 : ZMod p) ≠ 1 := by
  intro h
  have htwo : (2 : ZMod p) = 0 := by linear_combination -h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using htwo)
  have hp_le := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

lemma A_pow_ne_neg_one_of_mod_eight_eq_seven {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 7) (n : ℕ) : A p ^ n ≠ -1 := by
  intro hn
  have hdet : (A p).det = -1 := by norm_num [A, Matrix.det_fin_two]
  have he : (-1 : ZMod p) ^ n = 1 := by
    simpa [Matrix.det_pow, hdet, Matrix.det_fin_two] using congrArg Matrix.det hn
  have heven : Even n :=
    (neg_one_pow_eq_one_iff_even (neg_one_ne_one_of_mod_eight_eq_seven hp8)).mp he
  obtain ⟨j, hj⟩ := even_iff_two_dvd.mp heven
  let q := (p - 1) / 2
  have hq : Odd q := by
    refine ⟨2 * (p / 8) + 1, ?_⟩
    dsimp [q]
    omega
  have hmult : n * q = (p - 1) * j := by
    have hpq : 2 * q = p - 1 := by dsimp [q]; omega
    rw [hj]
    nlinarith
  have heq : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = -1 := by
    calc
      1 = (A p ^ (p - 1)) ^ j := by rw [A_pow_prime_sub_one hp8, one_pow]
      _ = (A p ^ n) ^ q := by rw [← pow_mul, ← pow_mul, hmult]
      _ = -1 := by rw [hn, hq.neg_one_pow]
  apply neg_one_ne_one_of_mod_eight_eq_seven hp8
  simpa using (congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 0 0) heq).symm

lemma zeros_eq_one_of_mod_eight_eq_seven {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 7) : OMA.S_oeis_a309581.zeros p = 1 := by
  classical
  have hfin : IsOfFinOrder (A p) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨p - 1, by omega, A_pow_prime_sub_one hp8⟩
  have hz (n : ℕ) : p ∣ OMA.S_oeis_a309581.pell n ↔ A p ^ n = 1 := by
    rw [zero_iff_scalar]
    constructor
    · rintro ⟨c, hc⟩
      have hdet : (A p).det = -1 := by norm_num [A, Matrix.det_fin_two]
      have he : c ^ 2 = (-1 : ZMod p) ^ n := by
        simpa [Matrix.det_pow, Matrix.det_smul, hdet] using (congrArg Matrix.det hc).symm
      have hn : ¬ IsSquare (-1 : ZMod p) := by
        rw [ZMod.exists_sq_eq_neg_one_iff]
        omega
      have heone : c ^ 2 = 1 := by
        rw [neg_one_pow_eq_ite] at he
        split_ifs at he with hne
        · exact he
        · exact (hn ⟨c, by simpa [pow_two] using he.symm⟩).elim
      obtain rfl | rfl := sq_eq_one_iff.mp heone
      · simpa using hc
      · exact (A_pow_ne_neg_one_of_mod_eight_eq_seven hp8 n (by simpa using hc)).elim
    · intro h
      exact ⟨1, by simpa using h⟩
  unfold OMA.S_oeis_a309581.zeros
  rw [period_eq_order p hfin]
  have heq : (Finset.range (orderOf (A p))).filter
      (fun n => p ∣ OMA.S_oeis_a309581.pell n) = {0} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hz]
    constructor
    · rintro ⟨hn, he⟩
      exact pow_injOn_Iio_orderOf hn hfin.orderOf_pos (by simpa using he)
    · rintro rfl
      exact ⟨hfin.orderOf_pos, pow_zero _⟩
  rw [heq, Finset.card_singleton]



lemma zeros_four_le_of_mod_eight_eq_five {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 5) : 4 ≤ zeros p := by
  have hfin : IsOfFinOrder (A p) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨(p+1)*2, by omega, ?_⟩
    rw [pow_mul, A_pow_prime_add_one_five hp8]
    simp
  obtain ⟨c, hc, hA⟩ := A_pow_half_prime_add_one_scalar hp8
  have h := scalar_order_le_zeros p ((p+1)/2) hfin c hA
  rwa [scalar_order_four (by omega) c hc] at h

end PellPeriod

open PellPeriod in
theorem OMA.solution : OMA.R_oeis_a309581_R1.H2 := by
  intro p hp hz
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst p
    rw [zeros_two] at hz
    omega
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hpmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hpmod with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have hh := zeros_four_le_of_mod_eight_eq_five h
    omega
  · have hh := zeros_eq_one_of_mod_eight_eq_seven h
    omega

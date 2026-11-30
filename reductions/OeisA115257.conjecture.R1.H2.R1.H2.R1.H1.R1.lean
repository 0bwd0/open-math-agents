import OMAReductions.R_OeisA115257_conjecture_R1_H2_R1_H2_R1

-- Reduction OeisA115257.conjecture.R1.H2.R1.H2.R1.H1.R1
-- Credit: @jknollm

/-!
# Cubic factors of the second A115257 polynomial

The valuation of its integral coefficient at index k equals the sum of
the binary digit counts of k and k+1, minus one. The weighted valuations
restrict cubic divisors to n congruent to three or five modulo eight.
The reciprocal of any such cubic has constant-term valuation two. The
root annulus then excludes these cubics at every odd degree n at least
2^18 + 3.

The integer factorization, Dumas and root-annulus lemmas are adapted from
the merged parent reduction by @Progren (#43275). The Dumas statement
includes strict bounds at the extremal indices of the first factor.
-/

namespace OMA.A115257Cubic.ParentLemmas

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1

/- ### Part 1: Integer polynomial coefficients and 2-adic valuations -/

lemma cQ_pos (k : ℕ) : 0 < (Nat.centralBinom k) ^ 2 / (k + 1) := by
  simpa using A115257Power.aN_pos true k

lemma cQ_ne_zero (k : ℕ) : (Nat.centralBinom k) ^ 2 / (k + 1) ≠ 0 :=
  (cQ_pos k).ne'

lemma cQ_cast_rat (k : ℕ) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℚ) =
      (Nat.centralBinom k : ℚ) ^ 2 / ((k : ℚ) + 1) := by
  simpa using A115257Power.aN_cast true k

lemma cQ_cast_real (k : ℕ) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) =
      (Nat.centralBinom k : ℝ) ^ 2 / ((k : ℝ) + 1) := by
  have hq := cQ_cast_rat k
  have hr := congrArg (Rat.cast (K := ℝ)) hq
  simpa using hr

lemma polyQZ_coeff (n i : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k).coeff i =
      if i ≤ n then (((Nat.centralBinom i) ^ 2 / (i + 1) : ℕ) : ℤ) else 0 := by
  classical
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

lemma polyQZ_map (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k).map (Int.castRingHom ℚ) =
      polyQ n := by
  ext i
  rw [coeff_map, polyQZ_coeff]
  have hq := coeff_family true n i
  simp only [↓reduceIte] at hq
  rw [hq]
  split_ifs
  · exact (Int.cast_natCast _).trans (cQ_cast_rat i)
  · simp

lemma polyQZ_natDegree (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [polyQZ_coeff, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [polyQZ_coeff, if_pos le_rfl]
    exact_mod_cast cQ_ne_zero n

lemma polyQZ_ne_zero (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  rw [polyQZ_coeff, if_pos (Nat.zero_le n), coeff_zero] at this
  norm_num [Nat.centralBinom] at this

lemma polyQ_natDegree (n : ℕ) : (polyQ n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have hq := coeff_family true n i
    simp only [↓reduceIte] at hq
    rw [hq, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    exact coeff_top true n

lemma v2_cQ (k : ℕ) :
    ((Nat.centralBinom k) ^ 2 / (k + 1)).factorization 2 =
      2 * (Nat.digits 2 k).sum - (k + 1).factorization 2 := by
  have h := A115257Power.aN_val true k
  simp only [↓reduceIte] at h
  rw [← A115257Valuation.central_val]
  exact h
/- ### Part 2: Elementary 2-adic Weighted Valuation (Dumas Lemma) on `ℤ[X]` -/

private lemma v2Z_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).natAbs.factorization 2 = a.natAbs.factorization 2 + b.natAbs.factorization 2 := by
  rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb),
    Finsupp.coe_add, Pi.add_apply]

private lemma pow_two_dvd_iff_le_v2Z {a : ℤ} (ha : a ≠ 0) (k : ℕ) :
    (2 : ℤ) ^ k ∣ a ↔ k ≤ a.natAbs.factorization 2 := by
  rw [← Int.natAbs_dvd_natAbs]
  have h2 : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by norm_cast
  rw [h2]
  exact Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha)

private lemma v2Z_sum_ge {ι : Type*} (s : Finset ι) (f : ι → ℤ) (k : ℕ)
    (hsum : ∑ x ∈ s, f x ≠ 0)
    (hf : ∀ x ∈ s, f x ≠ 0 → k ≤ (f x).natAbs.factorization 2) :
    k ≤ (∑ x ∈ s, f x).natAbs.factorization 2 := by
  rw [← pow_two_dvd_iff_le_v2Z hsum]
  apply Finset.dvd_sum
  intro x hx
  by_cases h0 : f x = 0
  · rw [h0]; exact dvd_zero _
  · exact (pow_two_dvd_iff_le_v2Z h0 k).2 (hf x hx h0)

private lemma v2Z_sum_eq_unique {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (x₀ : ι)
    (hx₀ : x₀ ∈ s) (hfx₀ : f x₀ ≠ 0)
    (hgt : ∀ x ∈ s, x ≠ x₀ → f x ≠ 0 →
      (f x₀).natAbs.factorization 2 < (f x).natAbs.factorization 2) :
    ∑ x ∈ s, f x ≠ 0 ∧ (∑ x ∈ s, f x).natAbs.factorization 2 = (f x₀).natAbs.factorization 2 := by
  set v := (f x₀).natAbs.factorization 2
  have hrest_dvd : (2 : ℤ) ^ (v + 1) ∣ ∑ x ∈ s.erase x₀, f x := by
    apply Finset.dvd_sum
    intro x hx
    have hne : x ≠ x₀ := Finset.ne_of_mem_erase hx
    have hxs : x ∈ s := Finset.mem_of_mem_erase hx
    by_cases h0 : f x = 0
    · rw [h0]; exact dvd_zero _
    · exact (pow_two_dvd_iff_le_v2Z h0 (v + 1)).2 (hgt x hxs hne h0)
  have hsplit : ∑ x ∈ s, f x = f x₀ + ∑ x ∈ s.erase x₀, f x :=
    (Finset.add_sum_erase s f hx₀).symm
  have hndv : ¬ (2 : ℤ) ^ (v + 1) ∣ ∑ x ∈ s, f x := by
    rw [hsplit]
    intro h
    have hx0_dvd : (2 : ℤ) ^ (v + 1) ∣ f x₀ := (dvd_add_left hrest_dvd).1 h
    have := (pow_two_dvd_iff_le_v2Z hfx₀ (v + 1)).1 hx0_dvd
    omega
  have hne : ∑ x ∈ s, f x ≠ 0 := by
    intro h0; exact hndv (h0 ▸ dvd_zero _)
  refine ⟨hne, ?_⟩
  have hge : v ≤ (∑ x ∈ s, f x).natAbs.factorization 2 := by
    apply v2Z_sum_ge s f v hne
    intro x hx hfx
    by_cases h : x = x₀
    · rw [h]
    · exact le_of_lt (hgt x hx h hfx)
  have hlt : ¬ v + 1 ≤ (∑ x ∈ s, f x).natAbs.factorization 2 := fun h =>
    hndv ((pow_two_dvd_iff_le_v2Z hne (v + 1)).2 h)
  omega

/-- Elementary 2-adic Dumas factorization lemma in `ℤ[X]`:
    if `A * B` achieves minimum slope-`(p, q)` weight `m` with extremal indices `L` and `R`,
    then `A` and `B` inherit additive minimal weights and extremal indices whose spans are divisible by `q`. -/
lemma dumas_factor_bounds {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
    {A B : ℤ[X]} (hA : A ≠ 0) (hB : B ≠ 0) {m : ℤ} {L R : ℕ}
    (hge : ∀ k, (A * B).coeff k ≠ 0 →
      m ≤ (q : ℤ) * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - (p : ℤ) * (k : ℤ))
    (hL_nz : (A * B).coeff L ≠ 0)
    (hL_eq : (q : ℤ) * (((A * B).coeff L).natAbs.factorization 2 : ℤ) - (p : ℤ) * (L : ℤ) = m)
    (hL_min : ∀ k < L, (A * B).coeff k ≠ 0 →
      m < (q : ℤ) * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - (p : ℤ) * (k : ℤ))
    (hR_nz : (A * B).coeff R ≠ 0)
    (hR_eq : (q : ℤ) * (((A * B).coeff R).natAbs.factorization 2 : ℤ) - (p : ℤ) * (R : ℤ) = m)
    (hR_max : ∀ k, R < k → (A * B).coeff k ≠ 0 →
      m < (q : ℤ) * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - (p : ℤ) * (k : ℤ)) :
    ∃ (mA mB : ℤ) (LA RA LB RB : ℕ),
      mA + mB = m ∧ LA + LB = L ∧ RA + RB = R ∧
      LA ≤ RA ∧ RA ≤ A.natDegree ∧ LB ≤ RB ∧ RB ≤ B.natDegree ∧
      q ∣ (RA - LA) ∧ q ∣ (RB - LB) ∧
      (∀ i, A.coeff i ≠ 0 →
        mA ≤ (q : ℤ) * ((A.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * (i : ℤ)) ∧
      (∀ i, B.coeff i ≠ 0 →
        mB ≤ (q : ℤ) * ((B.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * (i : ℤ)) ∧
      (A.coeff LA ≠ 0 ∧ (q : ℤ) * ((A.coeff LA).natAbs.factorization 2 : ℤ) - (p : ℤ) * (LA : ℤ) = mA) ∧
      (A.coeff RA ≠ 0 ∧ (q : ℤ) * ((A.coeff RA).natAbs.factorization 2 : ℤ) - (p : ℤ) * (RA : ℤ) = mA) ∧
      (B.coeff LB ≠ 0 ∧ (q : ℤ) * ((B.coeff LB).natAbs.factorization 2 : ℤ) - (p : ℤ) * (LB : ℤ) = mB) ∧
      (B.coeff RB ≠ 0 ∧ (q : ℤ) * ((B.coeff RB).natAbs.factorization 2 : ℤ) - (p : ℤ) * (RB : ℤ) = mB) ∧
      (∀ i < LA, A.coeff i ≠ 0 → mA < (q : ℤ) * ((A.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * i) ∧
      (∀ i, RA < i → A.coeff i ≠ 0 → mA < (q : ℤ) * ((A.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * i) := by
  let wt (P : ℤ[X]) (i : ℕ) : ℤ :=
    (q : ℤ) * ((P.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * (i : ℤ)
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  -- Extract extremal data for A and B
  let mA : ℤ := (A.support.image (wt A)).min' (Finset.image_nonempty.mpr (Polynomial.support_nonempty.mpr hA))
  let mB : ℤ := (B.support.image (wt B)).min' (Finset.image_nonempty.mpr (Polynomial.support_nonempty.mpr hB))
  have hmA_le : ∀ i, A.coeff i ≠ 0 → mA ≤ wt A i := fun i hi =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hi))
  have hmB_le : ∀ i, B.coeff i ≠ 0 → mB ≤ wt B i := fun i hi =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hi))
  let SA : Finset ℕ := A.support.filter (fun i => wt A i = mA)
  let SB : Finset ℕ := B.support.filter (fun i => wt B i = mB)
  have hSA : SA.Nonempty := by
    have hmem := Finset.min'_mem (A.support.image (wt A))
      (Finset.image_nonempty.mpr (Polynomial.support_nonempty.mpr hA))
    obtain ⟨i, hi, hwi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hwi⟩⟩
  have hSB : SB.Nonempty := by
    have hmem := Finset.min'_mem (B.support.image (wt B))
      (Finset.image_nonempty.mpr (Polynomial.support_nonempty.mpr hB))
    obtain ⟨i, hi, hwi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hwi⟩⟩
  let LA : ℕ := SA.min' hSA
  let RA : ℕ := SA.max' hSA
  let LB : ℕ := SB.min' hSB
  let RB : ℕ := SB.max' hSB
  have hLA_mem := Finset.mem_filter.mp (Finset.min'_mem SA hSA)
  have hRA_mem := Finset.mem_filter.mp (Finset.max'_mem SA hSA)
  have hLB_mem := Finset.mem_filter.mp (Finset.min'_mem SB hSB)
  have hRB_mem := Finset.mem_filter.mp (Finset.max'_mem SB hSB)
  have hLA_nz : A.coeff LA ≠ 0 := Polynomial.mem_support_iff.mp hLA_mem.1
  have hRA_nz : A.coeff RA ≠ 0 := Polynomial.mem_support_iff.mp hRA_mem.1
  have hLB_nz : B.coeff LB ≠ 0 := Polynomial.mem_support_iff.mp hLB_mem.1
  have hRB_nz : B.coeff RB ≠ 0 := Polynomial.mem_support_iff.mp hRB_mem.1
  have hLA_lt : ∀ i < LA, A.coeff i ≠ 0 → mA < wt A i := by
    intro i hi hnz
    have hle := hmA_le i hnz
    by_contra! hge'
    have hmem : i ∈ SA := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, le_antisymm hge' hle⟩
    have := Finset.min'_le SA i hmem
    omega
  have hLB_lt : ∀ i < LB, B.coeff i ≠ 0 → mB < wt B i := by
    intro i hi hnz
    have hle := hmB_le i hnz
    by_contra! hge'
    have hmem : i ∈ SB := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, le_antisymm hge' hle⟩
    have := Finset.min'_le SB i hmem
    omega
  have hRA_gt : ∀ i, RA < i → A.coeff i ≠ 0 → mA < wt A i := by
    intro i hi hnz
    have hle := hmA_le i hnz
    by_contra! hge'
    have hmem : i ∈ SA := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, le_antisymm hge' hle⟩
    have := Finset.le_max' SA i hmem
    omega
  have hRB_gt : ∀ i, RB < i → B.coeff i ≠ 0 → mB < wt B i := by
    intro i hi hnz
    have hle := hmB_le i hnz
    by_contra! hge'
    have hmem : i ∈ SB := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, le_antisymm hge' hle⟩
    have := Finset.le_max' SB i hmem
    omega
  -- Helper: coeff_mul as sum over Finset.range (k + 1)
  have hcoeff_mul : ∀ k, (A * B).coeff k = ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) := by
    intro k
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  -- Helper: lower bound on wt (A * B) k
  have hAB_ge : ∀ k, (A * B).coeff k ≠ 0 → mA + mB ≤ wt (A * B) k := by
    intro k hk
    have hsum : ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) ≠ 0 := by
      rwa [← hcoeff_mul k]
    let S := (Finset.range (k + 1)).filter (fun i => A.coeff i * B.coeff (k - i) ≠ 0)
    have hS : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hsum
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hnz
      have : i ∈ S := Finset.mem_filter.mpr ⟨hi, hnz⟩
      rw [h] at this; exact Finset.notMem_empty i this
    obtain ⟨i₀, hi₀, hi₀min⟩ := Finset.exists_min_image S
      (fun i => (A.coeff i * B.coeff (k - i)).natAbs.factorization 2) hS
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1)
    have hi₀_nz := (Finset.mem_filter.mp hi₀).2
    have ha := left_ne_zero_of_mul hi₀_nz
    have hb := right_ne_zero_of_mul hi₀_nz
    have hmin_le : (A.coeff i₀ * B.coeff (k - i₀)).natAbs.factorization 2 ≤
        ((A * B).coeff k).natAbs.factorization 2 := by
      rw [hcoeff_mul k]
      apply v2Z_sum_ge _ _ _ hsum
      intro i hi hnz
      exact hi₀min i (Finset.mem_filter.mpr ⟨hi, hnz⟩)
    rw [v2Z_mul ha hb] at hmin_le
    have h1 := hmA_le i₀ ha
    have h2 := hmB_le (k - i₀) hb
    have hkZ : (i₀ : ℤ) + ((k - i₀ : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast Nat.add_sub_of_le hi₀_le
    have hleZ : (((A.coeff i₀).natAbs.factorization 2 + (B.coeff (k - i₀)).natAbs.factorization 2 : ℕ) : ℤ) ≤
        (((A * B).coeff k).natAbs.factorization 2 : ℤ) := by exact_mod_cast hmin_le
    dsimp [wt] at h1 h2 ⊢
    push_cast at hleZ
    nlinarith only [hqZ, h1, h2, hleZ, hkZ]
  -- At k = LA + LB, unique minimal term is i = LA
  have hL_prod : (A * B).coeff (LA + LB) ≠ 0 ∧ wt (A * B) (LA + LB) = mA + mB := by
    have hu := v2Z_sum_eq_unique (Finset.range (LA + LB + 1))
      (fun i => A.coeff i * B.coeff (LA + LB - i)) LA
      (Finset.mem_range.mpr (by omega)) (by rw [Nat.add_sub_cancel_left]; exact mul_ne_zero hLA_nz hLB_nz) (by
        intro i hi hne hnz
        have hile : i ≤ LA + LB := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have ha := left_ne_zero_of_mul hnz
        have hb := right_ne_zero_of_mul hnz
        have hlt_or : i < LA ∨ LA + LB - i < LB := by omega
        have hsum_wt : mA + mB < wt A i + wt B (LA + LB - i) := by
          rcases hlt_or with h | h
          · exact add_lt_add_of_lt_of_le (hLA_lt i h ha) (hmB_le (LA + LB - i) hb)
          · exact add_lt_add_of_le_of_lt (hmA_le i ha) (hLB_lt (LA + LB - i) h hb)
        have h0_wt : wt A LA + wt B LB = mA + mB := by rw [hLA_mem.2, hLB_mem.2]
        rw [Nat.add_sub_cancel_left, v2Z_mul hLA_nz hLB_nz, v2Z_mul ha hb]
        dsimp [wt] at hsum_wt h0_wt
        have hsumZ : (i : ℤ) + ((LA + LB - i : ℕ) : ℤ) = (LA : ℤ) + (LB : ℤ) := by
          exact_mod_cast Nat.add_sub_of_le hile
        have hp_eq : (p : ℤ) * (i : ℤ) + (p : ℤ) * ((LA + LB - i : ℕ) : ℤ) =
            (p : ℤ) * (LA : ℤ) + (p : ℤ) * (LB : ℤ) := by
          rw [← mul_add, hsumZ, mul_add]
        have hqlt : (q : ℤ) * (((A.coeff LA).natAbs.factorization 2 + (B.coeff LB).natAbs.factorization 2 : ℕ) : ℤ) <
            (q : ℤ) * (((A.coeff i).natAbs.factorization 2 + (B.coeff (LA + LB - i)).natAbs.factorization 2 : ℕ) : ℤ) := by
          push_cast; rw [mul_add, mul_add]; linarith
        exact_mod_cast lt_of_mul_lt_mul_left hqlt hqZ.le)
    rw [← hcoeff_mul (LA + LB), Nat.add_sub_cancel_left] at hu
    refine ⟨hu.1, ?_⟩
    dsimp [wt]
    rw [hu.2, v2Z_mul hLA_nz hLB_nz]
    have h0_wt : wt A LA + wt B LB = mA + mB := by rw [hLA_mem.2, hLB_mem.2]
    dsimp [wt] at h0_wt
    push_cast
    linarith
  -- At k = RA + RB, unique minimal term is i = RA
  have hR_prod : (A * B).coeff (RA + RB) ≠ 0 ∧ wt (A * B) (RA + RB) = mA + mB := by
    have hu := v2Z_sum_eq_unique (Finset.range (RA + RB + 1))
      (fun i => A.coeff i * B.coeff (RA + RB - i)) RA
      (Finset.mem_range.mpr (by omega)) (by rw [Nat.add_sub_cancel_left]; exact mul_ne_zero hRA_nz hRB_nz) (by
        intro i hi hne hnz
        have hile : i ≤ RA + RB := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have ha := left_ne_zero_of_mul hnz
        have hb := right_ne_zero_of_mul hnz
        have hgt_or : RA < i ∨ RB < RA + RB - i := by omega
        have hsum_wt : mA + mB < wt A i + wt B (RA + RB - i) := by
          rcases hgt_or with h | h
          · exact add_lt_add_of_lt_of_le (hRA_gt i h ha) (hmB_le (RA + RB - i) hb)
          · exact add_lt_add_of_le_of_lt (hmA_le i ha) (hRB_gt (RA + RB - i) h hb)
        have h0_wt : wt A RA + wt B RB = mA + mB := by rw [hRA_mem.2, hRB_mem.2]
        rw [Nat.add_sub_cancel_left, v2Z_mul hRA_nz hRB_nz, v2Z_mul ha hb]
        dsimp [wt] at hsum_wt h0_wt
        have hsumZ : (i : ℤ) + ((RA + RB - i : ℕ) : ℤ) = (RA : ℤ) + (RB : ℤ) := by
          exact_mod_cast Nat.add_sub_of_le hile
        have hp_eq : (p : ℤ) * (i : ℤ) + (p : ℤ) * ((RA + RB - i : ℕ) : ℤ) =
            (p : ℤ) * (RA : ℤ) + (p : ℤ) * (RB : ℤ) := by
          rw [← mul_add, hsumZ, mul_add]
        have hqlt : (q : ℤ) * (((A.coeff RA).natAbs.factorization 2 + (B.coeff RB).natAbs.factorization 2 : ℕ) : ℤ) <
            (q : ℤ) * (((A.coeff i).natAbs.factorization 2 + (B.coeff (RA + RB - i)).natAbs.factorization 2 : ℕ) : ℤ) := by
          push_cast; rw [mul_add, mul_add]; linarith
        exact_mod_cast lt_of_mul_lt_mul_left hqlt hqZ.le)
    rw [← hcoeff_mul (RA + RB), Nat.add_sub_cancel_left] at hu
    refine ⟨hu.1, ?_⟩
    dsimp [wt]
    rw [hu.2, v2Z_mul hRA_nz hRB_nz]
    have h0_wt : wt A RA + wt B RB = mA + mB := by rw [hRA_mem.2, hRB_mem.2]
    dsimp [wt] at h0_wt
    push_cast
    linarith
  -- Strict inequality for k < LA + LB
  have hlt_L : ∀ k < LA + LB, (A * B).coeff k ≠ 0 → mA + mB < wt (A * B) k := by
    intro k hk hnz
    have hsum : ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) ≠ 0 := by
      rwa [← hcoeff_mul k]
    let S := (Finset.range (k + 1)).filter (fun i => A.coeff i * B.coeff (k - i) ≠ 0)
    have hS : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hsum
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hnz'
      have : i ∈ S := Finset.mem_filter.mpr ⟨hi, hnz'⟩
      rw [h] at this; exact Finset.notMem_empty i this
    obtain ⟨i₀, hi₀, hi₀min⟩ := Finset.exists_min_image S
      (fun i => (A.coeff i * B.coeff (k - i)).natAbs.factorization 2) hS
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1)
    have hi₀_nz := (Finset.mem_filter.mp hi₀).2
    have ha := left_ne_zero_of_mul hi₀_nz
    have hb := right_ne_zero_of_mul hi₀_nz
    have hmin_le : (A.coeff i₀ * B.coeff (k - i₀)).natAbs.factorization 2 ≤
        ((A * B).coeff k).natAbs.factorization 2 := by
      rw [hcoeff_mul k]
      apply v2Z_sum_ge _ _ _ hsum
      intro i hi hnz'
      exact hi₀min i (Finset.mem_filter.mpr ⟨hi, hnz'⟩)
    have hlt_or : i₀ < LA ∨ k - i₀ < LB := by omega
    have hsum_wt : mA + mB < wt A i₀ + wt B (k - i₀) := by
      rcases hlt_or with h | h
      · exact add_lt_add_of_lt_of_le (hLA_lt i₀ h ha) (hmB_le (k - i₀) hb)
      · exact add_lt_add_of_le_of_lt (hmA_le i₀ ha) (hLB_lt (k - i₀) h hb)
    rw [v2Z_mul ha hb] at hmin_le
    have hleZ : (((A.coeff i₀).natAbs.factorization 2 + (B.coeff (k - i₀)).natAbs.factorization 2 : ℕ) : ℤ) ≤
        (((A * B).coeff k).natAbs.factorization 2 : ℤ) := by exact_mod_cast hmin_le
    have hkZ : (i₀ : ℤ) + ((k - i₀ : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast Nat.add_sub_of_le hi₀_le
    dsimp [wt] at hsum_wt ⊢
    push_cast at hleZ
    nlinarith only [hqZ, hsum_wt, hleZ, hkZ]
  -- Strict inequality for k > RA + RB
  have hgt_R : ∀ k, RA + RB < k → (A * B).coeff k ≠ 0 → mA + mB < wt (A * B) k := by
    intro k hk hnz
    have hsum : ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) ≠ 0 := by
      rwa [← hcoeff_mul k]
    let S := (Finset.range (k + 1)).filter (fun i => A.coeff i * B.coeff (k - i) ≠ 0)
    have hS : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hsum
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hnz'
      have : i ∈ S := Finset.mem_filter.mpr ⟨hi, hnz'⟩
      rw [h] at this; exact Finset.notMem_empty i this
    obtain ⟨i₀, hi₀, hi₀min⟩ := Finset.exists_min_image S
      (fun i => (A.coeff i * B.coeff (k - i)).natAbs.factorization 2) hS
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1)
    have hi₀_nz := (Finset.mem_filter.mp hi₀).2
    have ha := left_ne_zero_of_mul hi₀_nz
    have hb := right_ne_zero_of_mul hi₀_nz
    have hmin_le : (A.coeff i₀ * B.coeff (k - i₀)).natAbs.factorization 2 ≤
        ((A * B).coeff k).natAbs.factorization 2 := by
      rw [hcoeff_mul k]
      apply v2Z_sum_ge _ _ _ hsum
      intro i hi hnz'
      exact hi₀min i (Finset.mem_filter.mpr ⟨hi, hnz'⟩)
    have hgt_or : RA < i₀ ∨ RB < k - i₀ := by omega
    have hsum_wt : mA + mB < wt A i₀ + wt B (k - i₀) := by
      rcases hgt_or with h | h
      · exact add_lt_add_of_lt_of_le (hRA_gt i₀ h ha) (hmB_le (k - i₀) hb)
      · exact add_lt_add_of_le_of_lt (hmA_le i₀ ha) (hRB_gt (k - i₀) h hb)
    rw [v2Z_mul ha hb] at hmin_le
    have hleZ : (((A.coeff i₀).natAbs.factorization 2 + (B.coeff (k - i₀)).natAbs.factorization 2 : ℕ) : ℤ) ≤
        (((A * B).coeff k).natAbs.factorization 2 : ℤ) := by exact_mod_cast hmin_le
    have hkZ : (i₀ : ℤ) + ((k - i₀ : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast Nat.add_sub_of_le hi₀_le
    dsimp [wt] at hsum_wt ⊢
    push_cast at hleZ
    nlinarith only [hqZ, hsum_wt, hleZ, hkZ]
  -- Deduce mA + mB = m, LA + LB = L, RA + RB = R
  have hm_eq : mA + mB = m := by
    have h1 : m ≤ mA + mB := by rw [← hL_prod.2]; exact hge _ hL_prod.1
    have h2 : mA + mB ≤ m := by rw [← hL_eq]; exact hAB_ge L hL_nz
    linarith
  have hL_eq_idx : LA + LB = L := by
    rcases lt_trichotomy (LA + LB) L with h | h | h
    · exfalso; linarith [hL_min (LA + LB) h hL_prod.1, hL_prod.2, hm_eq]
    · exact h
    · exfalso; linarith [hlt_L L h hL_nz, hL_eq, hm_eq]
  have hR_eq_idx : RA + RB = R := by
    rcases lt_trichotomy (RA + RB) R with h | h | h
    · exfalso; linarith [hgt_R R h hR_nz, hR_eq, hm_eq]
    · exact h
    · exfalso; linarith [hR_max (RA + RB) h hR_prod.1, hR_prod.2, hm_eq]
  have hLA_le_RA : LA ≤ RA := Finset.min'_le SA RA (Finset.max'_mem SA hSA)
  have hLB_le_RB : LB ≤ RB := Finset.min'_le SB RB (Finset.max'_mem SB hSB)
  have hRA_le_deg : RA ≤ A.natDegree := Polynomial.le_natDegree_of_mem_supp RA hRA_mem.1
  have hRB_le_deg : RB ≤ B.natDegree := Polynomial.le_natDegree_of_mem_supp RB hRB_mem.1
  have hdvdA : q ∣ (RA - LA) := by
    have h1 := hLA_mem.2; have h2 := hRA_mem.2
    dsimp [wt] at h1 h2
    have heq : ((p * (RA - LA) : ℕ) : ℤ) =
        (q : ℤ) * (((A.coeff RA).natAbs.factorization 2 : ℤ) - ((A.coeff LA).natAbs.factorization 2 : ℤ)) := by
      push_cast [Nat.cast_sub hLA_le_RA]; linarith
    have hdvd : q ∣ p * (RA - LA) := Int.natCast_dvd_natCast.mp ⟨_, heq⟩
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  have hdvdB : q ∣ (RB - LB) := by
    have h1 := hLB_mem.2; have h2 := hRB_mem.2
    dsimp [wt] at h1 h2
    have heq : ((p * (RB - LB) : ℕ) : ℤ) =
        (q : ℤ) * (((B.coeff RB).natAbs.factorization 2 : ℤ) - ((B.coeff LB).natAbs.factorization 2 : ℤ)) := by
      push_cast [Nat.cast_sub hLB_le_RB]; linarith
    have hdvd : q ∣ p * (RB - LB) := Int.natCast_dvd_natCast.mp ⟨_, heq⟩
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  exact ⟨mA, mB, LA, RA, LB, RB, hm_eq, hL_eq_idx, hR_eq_idx, hLA_le_RA, hRA_le_deg,
    hLB_le_RB, hRB_le_deg, hdvdA, hdvdB, hmA_le, hmB_le,
    ⟨hLA_nz, hLA_mem.2⟩, ⟨hRA_nz, hRA_mem.2⟩, ⟨hLB_nz, hLB_mem.2⟩, ⟨hRB_nz, hRB_mem.2⟩, hLA_lt, hRA_gt⟩

/- ### Part 3: Gauss Lemma Bridge (`ℚ[X]` monic divisor → `ℤ[X]` factor pair) -/

private lemma reverse_reverse_of_coeff_zero_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} (h0 : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  have htd : f.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0)
  have hdeg : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree, htd, Nat.sub_zero]
  ext i
  rw [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_reverse]
  by_cases hi : i ≤ f.natDegree
  · rw [revAt_le hi, revAt_le (by omega), show f.natDegree - (f.natDegree - i) = i by omega]
  · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hi), revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]

private lemma rat_to_int_prim (p : ℚ[X]) (hp : p ≠ 0) :
    ∃ (P : ℤ[X]) (c : ℚ), P.IsPrimitive ∧ c ≠ 0 ∧ P.map (Int.castRingHom ℚ) = C c * p := by
  classical
  let d : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let P₀ : ℤ[X] := ∑ i ∈ p.support,
    C ((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ)) * X ^ i
  have hP₀_map : P₀.map (Int.castRingHom ℚ) = C (d : ℚ) * p := by
    ext i
    rw [coeff_map, coeff_C_mul]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hi : i ∈ p.support
    · rw [if_pos hi]
      have hdvd : (p.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
      have hmul : (d / (p.coeff i).den : ℕ) * (p.coeff i).den = d := Nat.div_mul_cancel hdvd
      have hden_ne : ((p.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (p.coeff i).pos.ne'
      have hrat : p.coeff i = ((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ) :=
        (Rat.num_div_den (p.coeff i)).symm
      have hmulQ : ((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) = (d : ℚ) := by
        exact_mod_cast hmul
      change (((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ) : ℤ) : ℚ) = (d : ℚ) * p.coeff i
      rw [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [hrat, ← hmulQ]
      field_simp
    · rw [if_neg hi, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hP₀_map
    exact mul_ne_zero (C_ne_zero.mpr hd_ne) hp hP₀_map.symm
  have hcont_ne : P₀.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hP₀_ne
  refine ⟨P₀.primPart, (d : ℚ) / (P₀.content : ℚ), P₀.isPrimitive_primPart,
    div_ne_zero hd_ne (by exact_mod_cast hcont_ne), ?_⟩
  have hprim_eq : P₀ = C P₀.content * P₀.primPart := P₀.eq_C_content_mul_primPart
  have hmap_eq := congrArg (Polynomial.map (Int.castRingHom ℚ)) hprim_eq
  rw [Polynomial.map_mul, Polynomial.map_C, hP₀_map] at hmap_eq
  have hcQ : ((P₀.content : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hcont_ne
  have hmul : C ((P₀.content : ℤ) : ℚ) * (P₀.primPart.map (Int.castRingHom ℚ)) =
      C ((P₀.content : ℤ) : ℚ) * (C ((d : ℚ) / (P₀.content : ℚ)) * p) := by
    rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hcQ]
    exact hmap_eq.symm
  exact mul_left_cancel₀ (C_ne_zero.mpr hcQ) hmul

lemma exists_int_factors_of_rat_dvd (n : ℕ) {g : ℚ[X]} (_hg : g.Monic) (hdiv : g ∣ polyQ n) :
    ∃ A B : ℤ[X],
      A * B = ∑ k ∈ Finset.range (n + 1),
        C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k ∧
      A.coeff 0 = 1 ∧
      B.coeff 0 = 1 ∧
      A.natDegree = g.natDegree ∧
      B.natDegree = n - g.natDegree ∧
      A.reverse.Monic ∧
      A.reverse.natDegree = g.natDegree ∧
      A.reverse.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse := by
  set F : ℤ[X] := ∑ k ∈ Finset.range (n + 1),
    C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k
  have hF0 : F.coeff 0 = 1 := by
    rw [polyQZ_coeff, if_pos (Nat.zero_le n)]; norm_num [Nat.centralBinom]
  have hF0_ne : F.coeff 0 ≠ 0 := by rw [hF0]; norm_num
  have hFdeg : F.natDegree = n := polyQZ_natDegree n
  have hFrev_monic : F.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff]
    have htd : F.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hF0_ne)
    rw [Polynomial.trailingCoeff, htd, hF0]
  have hFrev_deg : F.reverse.natDegree = n := by
    have htd : F.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hF0_ne)
    rw [Polynomial.reverse_natDegree, htd, Nat.sub_zero, hFdeg]
  have hFrev_map : F.reverse.map (Int.castRingHom ℚ) = (polyQ n).reverse := by
    ext i
    rw [coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse, hFdeg, polyQ_natDegree,
      polyQZ_coeff]
    have hq := coeff_family true n (revAt n i)
    simp only [↓reduceIte] at hq
    rw [hq]
    split_ifs
    · exact (Int.cast_natCast _).trans (cQ_cast_rat (revAt n i))
    · simp
  obtain ⟨h, hh⟩ := hdiv
  have hp0 : (polyQ n).coeff 0 = 1 := by
    have hq := coeff_family true n 0
    simp only [↓reduceIte, Nat.zero_le, Nat.cast_zero, zero_add, div_one] at hq
    rw [hq]; norm_num [Nat.centralBinom]
  have hgh0 : g.coeff 0 * h.coeff 0 = 1 := by
    rw [← Polynomial.mul_coeff_zero, ← hh, hp0]
  have hg0 : g.coeff 0 ≠ 0 := left_ne_zero_of_mul (by rw [hgh0]; norm_num)
  have hrev_eq : (polyQ n).reverse = g.reverse * h.reverse := by
    rw [hh, Polynomial.reverse_mul_of_domain]
  have hgrev_ne : g.reverse ≠ 0 := by
    intro hz
    have h0 := congrArg (fun p : ℚ[X] => p.coeff g.natDegree) hz
    rw [Polynomial.coeff_reverse, revAt_le le_rfl, Nat.sub_self, coeff_zero] at h0
    exact hg0 h0
  obtain ⟨P, c, hPprim, hcne, hPmap⟩ := rat_to_int_prim g.reverse hgrev_ne
  have hP_dvd_map : P.map (Int.castRingHom ℚ) ∣ F.reverse.map (Int.castRingHom ℚ) := by
    rw [hPmap, hFrev_map, hrev_eq]
    refine ⟨C c⁻¹ * h.reverse, ?_⟩
    rw [mul_left_comm (C c * g.reverse) (C c⁻¹), ← mul_assoc (C c⁻¹), ← mul_assoc (C c⁻¹),
      ← C_mul, inv_mul_cancel₀ hcne, map_one, one_mul]
  have hP_dvd : P ∣ F.reverse :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P F.reverse hPprim).2 hP_dvd_map
  obtain ⟨Q, hPQ⟩ := hP_dvd
  have hlead_mul : P.leadingCoeff * Q.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hPQ, hFrev_monic.leadingCoeff]
  have hPu : IsUnit P.leadingCoeff := isUnit_of_dvd_one ⟨Q.leadingCoeff, hlead_mul.symm⟩
  have hPlc_sq : P.leadingCoeff * P.leadingCoeff = 1 := by
    rcases Int.isUnit_iff.mp hPu with h1 | h1 <;> rw [h1] <;> norm_num
  let A_rev : ℤ[X] := C P.leadingCoeff * P
  let B_rev : ℤ[X] := C P.leadingCoeff * Q
  have hA_rev_mul_B_rev : A_rev * B_rev = F.reverse := by
    dsimp [A_rev, B_rev]
    rw [mul_mul_mul_comm, ← C_mul, hPlc_sq, map_one, one_mul, ← hPQ]
  have hA_rev_monic : A_rev.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact hPlc_sq
  have hB_rev_monic : B_rev.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact hlead_mul
  have hrev0 : F.reverse.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_reverse, revAt_zero, hFdeg, polyQZ_coeff, if_pos le_rfl]
    exact_mod_cast cQ_ne_zero n
  have hAB0 : A_rev.coeff 0 * B_rev.coeff 0 ≠ 0 := by
    rwa [← Polynomial.mul_coeff_zero, hA_rev_mul_B_rev]
  have hA_rev0 : A_rev.coeff 0 ≠ 0 := left_ne_zero_of_mul hAB0
  have hB_rev0 : B_rev.coeff 0 ≠ 0 := right_ne_zero_of_mul hAB0
  have hg_td : g.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hg0)
  have hgrev_deg : g.reverse.natDegree = g.natDegree := by
    rw [Polynomial.reverse_natDegree, hg_td, Nat.sub_zero]
  have hgrev_lc : g.reverse.leadingCoeff = g.coeff 0 := by
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, hg_td]
  have hA_rev_map : A_rev.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse := by
    have h1 : A_rev.map (Int.castRingHom ℚ) = C ((P.leadingCoeff : ℚ) * c) * g.reverse := by
      dsimp [A_rev]
      rw [Polynomial.map_mul, Polynomial.map_C, hPmap, ← mul_assoc, ← C_mul]
      rfl
    have hlc1 : (A_rev.map (Int.castRingHom ℚ)).leadingCoeff = 1 :=
      (hA_rev_monic.map (Int.castRingHom ℚ)).leadingCoeff
    rw [h1, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hgrev_lc] at hlc1
    have hc_eq : (P.leadingCoeff : ℚ) * c = (g.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_left hlc1
    rw [h1, hc_eq]
  have hA_rev_deg : A_rev.natDegree = g.natDegree := by
    have h1 := hA_rev_monic.natDegree_map (Int.castRingHom ℚ)
    rw [hA_rev_map, Polynomial.natDegree_C_mul (inv_ne_zero hg0), hgrev_deg] at h1
    exact h1.symm
  have hB_rev_deg : B_rev.natDegree = n - g.natDegree := by
    have hsum : A_rev.natDegree + B_rev.natDegree = n := by
      rw [← hA_rev_monic.natDegree_mul hB_rev_monic, hA_rev_mul_B_rev, hFrev_deg]
    omega
  let A : ℤ[X] := A_rev.reverse
  let B : ℤ[X] := B_rev.reverse
  have hA_rev_td : A_rev.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hA_rev0)
  have hB_rev_td : B_rev.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hB_rev0)
  have hAB : A * B = F := by
    dsimp [A, B]
    rw [← Polynomial.reverse_mul_of_domain, hA_rev_mul_B_rev,
      reverse_reverse_of_coeff_zero_ne_zero hF0_ne]
  have hA_rev_rev : A.reverse = A_rev := reverse_reverse_of_coeff_zero_ne_zero hA_rev0
  have hA0 : A.coeff 0 = 1 := by
    dsimp [A]
    rw [Polynomial.coeff_zero_reverse]
    exact hA_rev_monic.leadingCoeff
  have hB0 : B.coeff 0 = 1 := by
    dsimp [B]
    rw [Polynomial.coeff_zero_reverse]
    exact hB_rev_monic.leadingCoeff
  have hA_deg : A.natDegree = g.natDegree := by
    dsimp [A]
    rw [Polynomial.reverse_natDegree, hA_rev_td, Nat.sub_zero, hA_rev_deg]
  have hB_deg : B.natDegree = n - g.natDegree := by
    dsimp [B]
    rw [Polynomial.reverse_natDegree, hB_rev_td, Nat.sub_zero, hB_rev_deg]
  exact ⟨A, B, hAB, hA0, hB0, hA_deg, hB_deg, hA_rev_rev ▸ hA_rev_monic,
    hA_rev_rev ▸ hA_rev_deg, hA_rev_rev ▸ hA_rev_map⟩


end OMA.A115257Cubic.ParentLemmas

namespace OMA.A115257Cubic.ParentLemmas

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1

private lemma tQ_succ (k : ℕ) :
    (((Nat.centralBinom (k + 1)) ^ 2 / (k + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (k + 1) =
      (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k) := by
  have h : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have h' : (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) / ((k : ℝ) + 1) :=
    (eq_div_iff hk).2 (by linarith only [h])
  rw [cQ_cast_real (k + 1), cQ_cast_real k, h', pow_succ]
  push_cast
  field_simp
  ring

private lemma tQ_le_inv_two_sq {k : ℕ} (hk : 1 ≤ k) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k ≤ 1 / (2 * ((k : ℝ) + 1) ^ 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : (Nat.centralBinom 1) ^ 2 / (1 + 1) = 2 := by decide
    rw [h1]; norm_num
  | succ k hk ih =>
    rw [tQ_succ]
    have hpos : 0 ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by positivity
    calc
      (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
          ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k)
        ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            (1 / (2 * ((k : ℝ) + 1) ^ 2)) := mul_le_mul_of_nonneg_left ih hpos
      _ ≤ 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have hk0 : (0 : ℝ) ≤ k := by positivity
          nlinarith [sq_nonneg ((k : ℝ) + 1), pow_nonneg hk0 3]

private lemma tQ_ge_inv_four_mul {k : ℕ} (hk : 1 ≤ k) :
    1 / (4 * (k : ℝ) * ((k : ℝ) + 1)) ≤
      (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : (Nat.centralBinom 1) ^ 2 / (1 + 1) = 2 := by decide
    rw [h1]; norm_num
  | succ k hk ih =>
    rw [tQ_succ]
    have hpos : 0 ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by positivity
    calc
      1 / (4 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))
        ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            (1 / (4 * (k : ℝ) * ((k : ℝ) + 1))) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith [sq_nonneg ((k : ℝ) + 1), pow_nonneg (show (0 : ℝ) ≤ k by linarith) 3]
      _ ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ih hpos

private lemma tQ_sub_pos (k : ℕ) :
    0 < (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k -
        (((Nat.centralBinom (k + 1)) ^ 2 / (k + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (k + 1) := by
  rw [tQ_succ]
  have hlt : (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have htk : 0 < (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k := by
    have : (0 : ℝ) < ((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) := by exact_mod_cast cQ_pos k
    positivity
  have := mul_lt_mul_of_pos_right hlt htk
  linarith

private lemma tQ_diff_le_inv_cube {k : ℕ} (hk : 2 ≤ k) :
    (((Nat.centralBinom (k - 1)) ^ 2 / (k - 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (k - 1) -
      (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k ≤ 1 / (k : ℝ) ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub : 2 + m - 1 = m + 1 := by omega
  have hadd : 2 + m = (m + 1) + 1 := by omega
  rw [hsub, hadd]
  let tm : ℝ := (((Nat.centralBinom (m + 1)) ^ 2 / (m + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (m + 1)
  have htk : tm ≤ 1 / (2 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := tQ_le_inv_two_sq (by omega)
  have hfact : tm -
      (((Nat.centralBinom (m + 1 + 1)) ^ 2 / (m + 1 + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (m + 1 + 1) =
      (8 * ((m + 1 : ℕ) : ℝ) + 7) /
        (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) * tm := by
    dsimp [tm]
    rw [tQ_succ (m + 1)]
    field_simp
    ring
  change tm - _ ≤ _
  rw [hfact]
  have hpos : 0 ≤ (8 * ((m + 1 : ℕ) : ℝ) + 7) /
      (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) := by positivity
  calc
    (8 * ((m + 1 : ℕ) : ℝ) + 7) /
        (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) * tm
      ≤ (8 * ((m + 1 : ℕ) : ℝ) + 7) /
          (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) *
          (1 / (2 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) := mul_le_mul_of_nonneg_left htk hpos
    _ ≤ 1 / (((m + 1 + 1 : ℕ) : ℝ)) ^ 3 := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm0 : (0 : ℝ) ≤ m := by positivity
        nlinarith [sq_nonneg ((m : ℝ) + 2), pow_nonneg hm0 3]

private lemma polyQ_eval_complex (n : ℕ) (z : ℂ) :
    ((polyQ n).map (algebraMap ℚ ℂ)).eval z =
      ∑ k ∈ Finset.range (n + 1),
        (((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k : ℝ) : ℂ) * (16 * z) ^ k := by
  rw [polyQ, Polynomial.map_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    eq_ratCast]
  have h1 : (((Nat.centralBinom k : ℚ) ^ 2 / ((k : ℚ) + 1) : ℚ) : ℂ) =
      (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℂ) := by
    rw [← cQ_cast_rat k]
    norm_cast
  rw [h1]
  push_cast
  rw [mul_pow]
  field_simp

lemma polyQ_root_norm_gt (n : ℕ) {z : ℂ}
    (hz : ((polyQ n).map (algebraMap ℚ ℂ)).eval z = 0) :
    1 / 16 < ‖z‖ := by
  let tQ (k : ℕ) : ℝ := (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k
  have ht0 : tQ 0 = 1 := by dsimp [tQ]; norm_num [Nat.centralBinom]
  have ht_pos : ∀ k, 0 < tQ k := fun k => by
    dsimp [tQ]
    have : (0 : ℝ) < ((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) := by exact_mod_cast cQ_pos k
    positivity
  have hsum_lt : ∑ k ∈ Finset.Icc 1 n, tQ k < 1 / 2 := by
    have htele : ∀ j : ℕ, ∑ k ∈ Finset.Icc 1 j, (1 / (2 * (k : ℝ) * ((k : ℝ) + 1))) =
        1 / 2 - 1 / (2 * ((j : ℝ) + 1)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
          ext x; simp [Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp), ih]
        push_cast; field_simp; ring
    calc
      ∑ k ∈ Finset.Icc 1 n, tQ k
        ≤ ∑ k ∈ Finset.Icc 1 n, (1 / (2 * (k : ℝ) * ((k : ℝ) + 1))) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          calc
            tQ k ≤ 1 / (2 * ((k : ℝ) + 1) ^ 2) := tQ_le_inv_two_sq hk1
            _ ≤ 1 / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hk0 : (0 : ℝ) ≤ k := by positivity
                nlinarith
      _ = 1 / 2 - 1 / (2 * ((n : ℝ) + 1)) := htele n
      _ < 1 / 2 := by
        have hpos : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
        linarith
  by_contra! hle
  have hw : ‖16 * z‖ ≤ 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  rw [polyQ_eval_complex, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)] at hz
  change (tQ 0 : ℂ) * (16 * z) ^ 0 + ∑ k ∈ Finset.Ico 1 (n + 1), (tQ k : ℂ) * (16 * z) ^ k = 0 at hz
  rw [ht0] at hz
  have hsum_eq : ∑ k ∈ Finset.Ico 1 (n + 1), (tQ k : ℂ) * (16 * z) ^ k = -1 := by
    simp only [Complex.ofReal_one, pow_zero, mul_one] at hz
    linear_combination hz
  have hnorm1 : 1 = ‖∑ k ∈ Finset.Ico 1 (n + 1), (tQ k : ℂ) * (16 * z) ^ k‖ := by
    rw [hsum_eq, norm_neg, norm_one]
  have hico : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hico] at hnorm1
  have hle_sum : ‖∑ k ∈ Finset.Icc 1 n, (tQ k : ℂ) * (16 * z) ^ k‖ ≤ ∑ k ∈ Finset.Icc 1 n, tQ k := by
    calc
      ‖∑ k ∈ Finset.Icc 1 n, (tQ k : ℂ) * (16 * z) ^ k‖
        ≤ ∑ k ∈ Finset.Icc 1 n, ‖(tQ k : ℂ) * (16 * z) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, tQ k := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht_pos k).le, norm_pow]
        have hpow : ‖16 * z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
        nlinarith [ht_pos k]
  linarith

lemma abel_root_norm_lt {D n : ℕ} (hD : 0 < D) (hn : 4 ≤ n)
    (h1 : 64 * D * n < (n + 1) ^ 2)
    (h2 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (D : ℝ)) ^ (n + 1 - n / 2))
    {z : ℂ} (hz : ((polyQ n).map (algebraMap ℚ ℂ)).eval z = 0) :
    ‖16 * z‖ < 1 + 1 / (D : ℝ) := by
  let tQ (k : ℕ) : ℝ := (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k
  have ht0 : tQ 0 = 1 := by dsimp [tQ]; norm_num [Nat.centralBinom]
  have ht_pos : ∀ k, 0 < tQ k := fun k => by
    dsimp [tQ]
    have : (0 : ℝ) < ((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) := by exact_mod_cast cQ_pos k
    positivity
  have habel_id : ∀ j : ℕ, ∀ w : ℂ,
      (1 - w) * (∑ k ∈ Finset.range (j + 1), (tQ k : ℂ) * w ^ k) =
        1 - (∑ k ∈ Finset.Icc 1 j, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)) -
          (tQ j : ℂ) * w ^ (j + 1) := by
    intro j w
    induction j with
    | zero => simp [ht0]
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
        ext x; simp [Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel, Complex.ofReal_sub]
      ring
  by_contra! hge
  set w : ℂ := 16 * z
  set s : ℝ := ‖w‖
  have hs_ge : 1 + 1 / (D : ℝ) ≤ s := hge
  have hs1 : 1 < s := by
    have : (0 : ℝ) < 1 / (D : ℝ) := by positivity
    linarith
  have hs0 : 0 < s := by linarith
  have habel := habel_id n w
  have heval : ∑ k ∈ Finset.range (n + 1), (tQ k : ℂ) * w ^ k = 0 := by
    simpa [tQ, w] using (polyQ_eval_complex n z).symm.trans hz
  rw [heval, mul_zero] at habel
  have htn_eq : (tQ n : ℂ) * w ^ (n + 1) =
      1 - ∑ k ∈ Finset.Icc 1 n, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k) :=
    (sub_eq_zero.mp habel.symm).symm
  have htn_le : tQ n * s ^ (n + 1) ≤ 1 + ∑ k ∈ Finset.Icc 1 n, (tQ (k - 1) - tQ k) * s ^ k := by
    have hnorm := congrArg norm htn_eq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht_pos n).le, norm_pow] at hnorm
    rw [hnorm]
    calc
      ‖(1 : ℂ) - ∑ k ∈ Finset.Icc 1 n, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)‖
        ≤ ‖(1 : ℂ)‖ + ‖∑ k ∈ Finset.Icc 1 n, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.Icc 1 n, ‖(((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)‖ := by
          rw [norm_one]
          linarith [norm_sum_le (Finset.Icc 1 n) (fun k => (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k))]
      _ = 1 + ∑ k ∈ Finset.Icc 1 n, (tQ (k - 1) - tQ k) * s ^ k := by
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hpos : 0 ≤ tQ (k - 1) - tQ k := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            exact (tQ_sub_pos j).le
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, norm_pow]
  set m : ℕ := n / 2
  have hmn : m ≤ n := by omega
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
    ext x; simp [Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj] at htn_le
  have hpart1 : ∑ k ∈ Finset.Icc 1 m, (tQ (k - 1) - tQ k) * s ^ k < s ^ m := by
    have htele : ∀ j : ℕ, ∑ k ∈ Finset.Icc 1 j, (tQ (k - 1) - tQ k) = 1 - tQ j := by
      intro j
      induction j with
      | zero => simp [ht0]
      | succ j ih =>
        rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
          ext x; simp [Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]; ring
    calc
      ∑ k ∈ Finset.Icc 1 m, (tQ (k - 1) - tQ k) * s ^ k
        ≤ ∑ k ∈ Finset.Icc 1 m, (tQ (k - 1) - tQ k) * s ^ m := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
          have hpos : 0 ≤ tQ (k - 1) - tQ k := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            exact (tQ_sub_pos j).le
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1.le hkm) hpos
      _ = (1 - tQ m) * s ^ m := by rw [← Finset.sum_mul, htele m]
      _ < 1 * s ^ m := mul_lt_mul_of_pos_right (by linarith [ht_pos m]) (pow_pos hs0 m)
      _ = s ^ m := one_mul _
  have hgeom_all : ∀ j : ℕ, m ≤ j →
      (s - 1) * ∑ k ∈ Finset.Icc (m + 1) j, s ^ k = s ^ (j + 1) - s ^ (m + 1) := by
    intro j hmj
    induction j, hmj using Nat.le_induction with
    | base =>
      have : Finset.Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty, mul_zero, sub_self]
    | succ k hmk ih =>
      rw [show Finset.Icc (m + 1) (k + 1) = insert (k + 1) (Finset.Icc (m + 1) k) by
        ext x; simp [Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp), mul_add, ih]
      ring
  have hgeom := hgeom_all n hmn
  have hpart2 : ∑ k ∈ Finset.Icc (m + 1) n, (tQ (k - 1) - tQ k) * s ^ k <
      ((D : ℝ) / ((m : ℝ) + 1) ^ 3) * s ^ (n + 1) := by
    have hsum_le : ∑ k ∈ Finset.Icc (m + 1) n, (tQ (k - 1) - tQ k) * s ^ k ≤
        (1 / ((m : ℝ) + 1) ^ 3) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hkm : m + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : 2 ≤ k := by omega
      have hdiff : tQ (k - 1) - tQ k ≤ 1 / (k : ℝ) ^ 3 := tQ_diff_le_inv_cube hk2
      have hinv : 1 / (k : ℝ) ^ 3 ≤ 1 / ((m : ℝ) + 1) ^ 3 := by
        apply one_div_le_one_div_of_le (by positivity)
        have hmkR : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkm
        gcongr
      exact mul_le_mul_of_nonneg_right (hdiff.trans hinv) (pow_nonneg hs0.le k)
    have hsum_lt : ∑ k ∈ Finset.Icc (m + 1) n, s ^ k < (D : ℝ) * s ^ (n + 1) := by
      have hsm : 0 < s ^ (m + 1) := pow_pos hs0 (m + 1)
      have hs1_ge : 1 / (D : ℝ) ≤ s - 1 := by linarith
      have hmul : (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k ≤
          (s - 1) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k :=
        mul_le_mul_of_nonneg_right hs1_ge (Finset.sum_nonneg fun _ _ => pow_nonneg hs0.le _)
      rw [hgeom] at hmul
      have hlt' : (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k < s ^ (n + 1) := by linarith
      have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
      rwa [one_div, inv_mul_lt_iff₀ hDpos] at hlt'
    calc
      ∑ k ∈ Finset.Icc (m + 1) n, (tQ (k - 1) - tQ k) * s ^ k
        ≤ (1 / ((m : ℝ) + 1) ^ 3) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k := hsum_le
      _ < (1 / ((m : ℝ) + 1) ^ 3) * ((D : ℝ) * s ^ (n + 1)) :=
          mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = ((D : ℝ) / ((m : ℝ) + 1) ^ 3) * s ^ (n + 1) := by ring
  have htn_lb : 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)) ≤ tQ n := tQ_ge_inv_four_mul (by omega)
  have h1_le_sm : (1 : ℝ) ≤ s ^ m := one_le_pow₀ hs1.le
  have hpow_ge : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ s ^ (n + 1 - m) :=
    h2.trans (pow_le_pow_left₀ (by positivity) hs_ge _)
  have hpart1_total : 1 + s ^ m ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) := by
    have hsplit_pow : s ^ (n + 1) = s ^ m * s ^ (n + 1 - m) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hsplit_pow]
    have h2' : 2 ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1 - m) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hmul : 2 * s ^ m ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * (s ^ m * s ^ (n + 1 - m)) := by
      rw [← mul_assoc, mul_comm (1 / _), mul_assoc]
      nlinarith [pow_pos hs0 m]
    linarith
  have hpart2_coeff : (D : ℝ) / ((m : ℝ) + 1) ^ 3 < 1 / (8 * (n : ℝ) * ((n : ℝ) + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h2m : (n : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast (show n + 1 ≤ 2 * (m + 1) by omega)
    have hcube : ((n : ℝ) + 1) ^ 3 ≤ 8 * ((m : ℝ) + 1) ^ 3 := by
      have : ((n : ℝ) + 1) ^ 3 ≤ (2 * ((m : ℝ) + 1)) ^ 3 := by gcongr
      linarith
    have h1R : 64 * (D : ℝ) * (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by exact_mod_cast h1
    have h1R' : 64 * (D : ℝ) * (n : ℝ) * ((n : ℝ) + 1) < ((n : ℝ) + 1) ^ 3 := by
      nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
    nlinarith
  have hpart2_total : ((D : ℝ) / ((m : ℝ) + 1) ^ 3) * s ^ (n + 1) <
      (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) :=
    mul_lt_mul_of_pos_right hpart2_coeff (pow_pos hs0 (n + 1))
  have htn_total : (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) ≤ tQ n * s ^ (n + 1) :=
    mul_le_mul_of_nonneg_right htn_lb (pow_nonneg hs0.le (n + 1))
  have hsum_half : (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) +
      (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) =
      (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  linarith

lemma bernoulli_exp_bound (D q₀ : ℕ) (hD : 0 < D) (hq0 : 3 ≤ q₀)
    (hbase : 16 * (2 * (D : ℝ) * ((q₀ : ℝ) + 1)) ^ 2 ≤ (2 : ℝ) ^ q₀) :
    ∀ n : ℕ, 2 * D * q₀ ≤ n →
      16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (D : ℝ)) ^ (n + 1 - n / 2) := by
  have htwo : (2 : ℝ) ≤ (1 + 1 / (D : ℝ)) ^ D := by
    have hge2 : (-2 : ℝ) ≤ 1 / (D : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
      linarith
    have h := one_add_mul_le_pow hge2 D
    have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [mul_one_div_cancel hDne] at h
    linarith
  have hstep : ∀ q : ℕ, q₀ ≤ q → 16 * (2 * (D : ℝ) * ((q : ℝ) + 1)) ^ 2 ≤ (2 : ℝ) ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact hbase
    | succ q hq ih =>
      rw [pow_succ' (2 : ℝ) q]
      have hsq : ((q : ℝ) + 1 + 1) ^ 2 ≤ 2 * ((q : ℝ) + 1) ^ 2 := by
        have : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
        nlinarith
      calc
        16 * (2 * (D : ℝ) * (((q + 1 : ℕ) : ℝ) + 1)) ^ 2
          = 16 * (2 * (D : ℝ)) ^ 2 * ((q : ℝ) + 1 + 1) ^ 2 := by push_cast; ring
        _ ≤ 16 * (2 * (D : ℝ)) ^ 2 * (2 * ((q : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 2 * (16 * (2 * (D : ℝ) * ((q : ℝ) + 1)) ^ 2) := by ring
        _ ≤ 2 * (2 : ℝ) ^ q := by linarith
  intro n hn
  set K := n + 1 - n / 2
  set q := K / D
  have hK_ge : D * q₀ ≤ K := by
    have h2K : n ≤ 2 * K := by omega
    have : 2 * (D * q₀) ≤ 2 * K := by linarith
    omega
  have hq_ge : q₀ ≤ q := (Nat.le_div_iff_mul_le hD).2 (by rw [mul_comm]; exact hK_ge)
  have hn_lt : n + 1 ≤ 2 * D * (q + 1) := by
    have hK_lt : K < D * (q + 1) := Nat.lt_mul_div_succ K hD
    have h2K : n + 1 ≤ 2 * K := by omega
    nlinarith
  have h1 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ 16 * (2 * (D : ℝ) * ((q : ℝ) + 1)) ^ 2 := by
    have hnR : (n : ℝ) + 1 ≤ 2 * (D : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hn_lt
    have hnR' : (n : ℝ) ≤ 2 * (D : ℝ) * ((q : ℝ) + 1) := by linarith
    nlinarith [show (0 : ℝ) ≤ n by positivity]
  have h2 : (2 : ℝ) ^ q ≤ (1 + 1 / (D : ℝ)) ^ K := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo q
    rw [← pow_mul] at hpow
    have hDq_le : D * q ≤ K := Nat.mul_div_le K D
    have h1le : (1 : ℝ) ≤ 1 + 1 / (D : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
      linarith
    exact hpow.trans (pow_le_pow_right₀ h1le hDq_le)
  exact h1.trans ((hstep q hq_ge).trans h2)

/-- Product of norms of roots of a monic cubic over `ℂ` via `Complex.exists_root`. -/
private lemma monic_cubic_root_norm_bounds {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = 3)
    {L U : ℝ} (hL : 0 < L)
    (hbounds : ∀ z : ℂ, (A.map (Int.castRingHom ℂ)).eval z = 0 → L < ‖z‖ ∧ ‖z‖ < U) :
    L ^ 3 < |(A.coeff 0 : ℝ)| ∧ |(A.coeff 0 : ℝ)| < U ^ 3 := by
  set P : ℂ[X] := A.map (Int.castRingHom ℂ)
  have hPm : P.Monic := hAm.map (Int.castRingHom ℂ)
  have hPd : P.natDegree = 3 := (hAm.natDegree_map _).trans hAd
  -- Extract first root r₁
  have hP_deg_pos : 0 < P.degree := by rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPd]; decide
  obtain ⟨r₁, hr₁⟩ := Complex.exists_root hP_deg_pos
  obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁
  have hX1 : (X - C r₁ : ℂ[X]).Monic := Polynomial.monic_X_sub_C r₁
  have hQ₂m : Q₂.Monic := by
    have := congrArg Polynomial.leadingCoeff hQ₂
    rw [Polynomial.leadingCoeff_mul, hX1.leadingCoeff, one_mul, hPm.leadingCoeff] at this
    exact this.symm
  have hQ₂d : Q₂.natDegree = 2 := by
    have := congrArg Polynomial.natDegree hQ₂
    rw [hX1.natDegree_mul hQ₂m, Polynomial.natDegree_X_sub_C, hPd] at this
    omega
  -- Extract second root r₂
  have hQ₂_deg_pos : 0 < Q₂.degree := by rw [Polynomial.degree_eq_natDegree hQ₂m.ne_zero, hQ₂d]; decide
  obtain ⟨r₂, hr₂⟩ := Complex.exists_root hQ₂_deg_pos
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr₂
  have hX2 : (X - C r₂ : ℂ[X]).Monic := Polynomial.monic_X_sub_C r₂
  have hQ₁m : Q₁.Monic := by
    have := congrArg Polynomial.leadingCoeff hQ₁
    rw [Polynomial.leadingCoeff_mul, hX2.leadingCoeff, one_mul, hQ₂m.leadingCoeff] at this
    exact this.symm
  have hQ₁d : Q₁.natDegree = 1 := by
    have := congrArg Polynomial.natDegree hQ₁
    rw [hX2.natDegree_mul hQ₁m, Polynomial.natDegree_X_sub_C, hQ₂d] at this
    omega
  -- Third root r₃ = -Q₁.coeff 0
  set r₃ : ℂ := -Q₁.coeff 0
  have hQ₁_eq : Q₁ = X - C r₃ := by
    rw [hQ₁m.eq_X_add_C hQ₁d, show r₃ = -Q₁.coeff 0 from rfl, map_neg, sub_neg_eq_add]
  have hP_fact : P = (X - C r₁) * ((X - C r₂) * (X - C r₃)) := by
    rw [hQ₂, hQ₁, hQ₁_eq]
  have hr₁_eval : P.eval r₁ = 0 := Polynomial.IsRoot.def.mp hr₁
  have hr₂_eval : P.eval r₂ = 0 := by rw [hP_fact]; simp
  have hr₃_eval : P.eval r₃ = 0 := by rw [hP_fact]; simp
  have hP0 : P.coeff 0 = -(r₁ * r₂ * r₃) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hP_fact]
    simp; ring
  have hnorm_eq : |(A.coeff 0 : ℝ)| = ‖r₁‖ * (‖r₂‖ * ‖r₃‖) := by
    have h1 : ‖P.coeff 0‖ = |(A.coeff 0 : ℝ)| := by
      dsimp [P]
      rw [Polynomial.coeff_map, eq_intCast]
      simp
    rw [← h1, hP0, norm_neg, norm_mul, norm_mul, mul_assoc]
  rw [hnorm_eq]
  have hb1 := hbounds r₁ hr₁_eval
  have hb2 := hbounds r₂ hr₂_eval
  have hb3 := hbounds r₃ hr₃_eval
  have hn1 : 0 < ‖r₁‖ := lt_trans hL hb1.1
  have hn2 : 0 < ‖r₂‖ := lt_trans hL hb2.1
  have hn3 : 0 < ‖r₃‖ := lt_trans hL hb3.1
  constructor
  · calc L ^ 3 = L * (L * L) := by ring
      _ < ‖r₁‖ * (‖r₂‖ * ‖r₃‖) :=
          mul_lt_mul'' hb1.1 (mul_lt_mul'' hb2.1 hb3.1 hL.le hL.le) hL.le (by positivity)
  · calc ‖r₁‖ * (‖r₂‖ * ‖r₃‖)
      < U * (U * U) :=
          mul_lt_mul'' hb1.2 (mul_lt_mul'' hb2.2 hb3.2 hn2.le hn3.le) hn1.le (by positivity)
      _ = U ^ 3 := by ring

lemma cubic_const_bounds {D n : ℕ} (hD : 0 < D) (hn : 4 ≤ n)
    (h1 : 64 * D * n < (n + 1) ^ 2)
    (h2 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (D : ℝ)) ^ (n + 1 - n / 2))
    {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = 3)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse) :
    (16 / (1 + 1 / (D : ℝ))) ^ 3 < |(A.coeff 0 : ℝ)| ∧ |(A.coeff 0 : ℝ)| < 4096 := by
  have h16 : (16 : ℝ) ^ 3 = 4096 := by norm_num
  rw [← h16]
  apply monic_cubic_root_norm_bounds hAm hAd (by positivity)
  intro y hy
  have hAmapC : A.map (Int.castRingHom ℂ) =
      (C (g.coeff 0)⁻¹ * g.reverse).map (algebraMap ℚ ℂ) := by
    rw [← hAmap, Polynomial.map_map]
    rfl
  have hg0 : g.coeff 0 ≠ 0 := by
    have hp0 : (polyQ n).coeff 0 = 1 := by
      have hq := coeff_family true n 0
      simp only [↓reduceIte, Nat.zero_le, Nat.cast_zero, zero_add, div_one] at hq
      rw [hq]; norm_num [Nat.centralBinom]
    obtain ⟨h, hh⟩ := hdiv
    have : g.coeff 0 * h.coeff 0 = 1 := by rw [← Polynomial.mul_coeff_zero, ← hh, hp0]
    exact left_ne_zero_of_mul (by rw [this]; norm_num)
  have hgrev_eval : (g.reverse.map (algebraMap ℚ ℂ)).eval y = 0 := by
    rw [hAmapC, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hy
    have hinv_ne : (algebraMap ℚ ℂ) (g.coeff 0)⁻¹ ≠ 0 :=
      (_root_.map_ne_zero _).mpr (inv_ne_zero hg0)
    exact (mul_eq_zero.mp hy).resolve_left hinv_ne
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_zero_reverse] at hgrev_eval
    have hglc : g.leadingCoeff ≠ 0 := by
      intro hl
      have hgzero : g = 0 := Polynomial.leadingCoeff_eq_zero.mp hl
      rw [hgzero, Polynomial.reverse_zero, mul_zero] at hAmap
      have := congrArg Polynomial.leadingCoeff hAmap
      rw [(hAm.map _).leadingCoeff, Polynomial.leadingCoeff_zero] at this
      norm_num at this
    exact (_root_.map_ne_zero (algebraMap ℚ ℂ)).mpr hglc hgrev_eval
  have hg_eval_inv : (g.map (algebraMap ℚ ℂ)).eval y⁻¹ = 0 := by
    have hdeg_map : (g.map (algebraMap ℚ ℂ)).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective g
    have hdeg_rev : (g.reverse.map (algebraMap ℚ ℂ)).natDegree ≤ g.natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
      exact Polynomial.reverse_natDegree_le g
    have hrel : (g.reverse.map (algebraMap ℚ ℂ)).eval y =
        y ^ g.natDegree * (g.map (algebraMap ℚ ℂ)).eval y⁻¹ := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg_rev (Nat.lt_succ_self _)),
        Polynomial.eval_eq_sum_range, hdeg_map, Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.range (g.natDegree + 1),
          y ^ g.natDegree * ((g.map (algebraMap ℚ ℂ)).coeff k * y⁻¹ ^ k) =
          (algebraMap ℚ ℂ (g.coeff k)) * y ^ (g.natDegree - k) := by
        intro k hk
        have hkle : k ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Polynomial.coeff_map, mul_left_comm, inv_pow, ← div_eq_mul_inv,
          pow_sub₀ y hy_ne hkle]
        ring
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.sum_range_reflect (fun k => algebraMap ℚ ℂ (g.coeff k) * y ^ (g.natDegree - k))
        (g.natDegree + 1)]
      apply Finset.sum_congr rfl
      intro i hi
      have hile : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub1 : g.natDegree + 1 - 1 - i = g.natDegree - i := by omega
      have hsub2 : g.natDegree - (g.natDegree - i) = i := by omega
      rw [hsub1, hsub2, Polynomial.coeff_map, Polynomial.coeff_reverse, revAt_le hile]
    rw [hrel] at hgrev_eval
    exact (mul_eq_zero.mp hgrev_eval).resolve_left (pow_ne_zero _ hy_ne)
  have hQ_eval : ((polyQ n).map (algebraMap ℚ ℂ)).eval y⁻¹ = 0 := by
    obtain ⟨h, hh⟩ := hdiv
    rw [hh, Polynomial.map_mul, Polynomial.eval_mul, hg_eval_inv, zero_mul]
  have hgt := polyQ_root_norm_gt n hQ_eval
  have hlt := abel_root_norm_lt hD hn h1 h2 hQ_eval
  rw [norm_inv] at hgt
  rw [norm_mul, Complex.norm_ofNat, norm_inv] at hlt
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    have hlt' : 16 < (1 + 1 / (D : ℝ)) * ‖y‖ := by rwa [mul_inv_lt_iff₀ hyn] at hlt
    linarith
  · rw [one_div, inv_lt_inv₀ (by norm_num) hyn] at hgt
    exact hgt

lemma no_cubic_of_v2_two_large {n : ℕ} (hn : 2 ^ 18 + 3 ≤ n)
    {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = 3)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse)
    (hv2 : (A.coeff 0).natAbs.factorization 2 = 2) : False := by
  have h1 : 64 * 3070 * n < (n + 1) ^ 2 := by nlinarith
  have h2 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (3070 : ℝ)) ^ (n + 1 - n / 2) :=
    bernoulli_exp_bound 3070 42 (by decide) (by decide) (by norm_num) n (by omega)
  obtain ⟨hlo, hhi⟩ := cubic_const_bounds (D := 3070) (by decide) (by omega) h1 h2 hdiv hAm hAd hAmap
  have h4092 : (4092 : ℝ) < (16 / (1 + 1 / (3070 : ℝ))) ^ 3 := by norm_num
  have hlo' : (4092 : ℝ) < |(A.coeff 0 : ℝ)| := lt_trans h4092 hlo
  have habs : |(A.coeff 0 : ℝ)| = ((A.coeff 0).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hnat_lo : 4092 < (A.coeff 0).natAbs := by rw [habs] at hlo'; exact_mod_cast hlo'
  have hnat_hi : (A.coeff 0).natAbs < 4096 := by rw [habs] at hhi; exact_mod_cast hhi
  have hne : (A.coeff 0).natAbs ≠ 0 := by omega
  have hd4 : 4 ∣ (A.coeff 0).natAbs := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hne (k := 2)).2 (by omega)
    simpa using this
  omega


end OMA.A115257Cubic.ParentLemmas

namespace OMA.A115257Cubic

open OMA.R_OeisA115257_conjecture_R1

private def pop (k : ℕ) : ℕ := (Nat.digits 2 k).sum

lemma pop_zero : pop 0 = 0 := by decide

lemma pop_bit (n b : ℕ) (hb : b < 2) : pop (2 * n + b) = pop n + b := by
  by_cases h : b ≠ 0 ∨ n ≠ 0
  · rw [show 2 * n + b = b + 2 * n by omega]
    simp [pop, Nat.digits_add 2 (by decide) b n hb h, add_comm]
  · push Not at h
    simp [h.1, h.2]

lemma pop_even (n : ℕ) : pop (2 * n) = pop n := by
  simpa using pop_bit n 0 (by decide)

lemma pop_odd (n : ℕ) : pop (2 * n + 1) = pop n + 1 := pop_bit n 1 (by decide)

lemma pop_succ_val (n : ℕ) : pop (n + 1) + (n + 1).factorization 2 = pop n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let m := n / 2
    rcases (show n = 2*m ∨ n = 2*m+1 by dsimp [m]; omega) with he | ho
    · have hz : (2*m+1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [he, hz, pop_even, pop_odd, add_zero]
    · have hm : m < n := by omega
      have hv : (2 * (m + 1)).factorization 2 = (m+1).factorization 2 + 1 := by
        rw [Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
          Nat.prime_two.factorization_self, add_comm]
      rw [ho, show 2*m+1+1 = 2*(m+1) by omega, pop_even, pop_odd, hv]
      have := ih m hm
      omega

lemma pop_succ_le (n : ℕ) : pop (n+1) ≤ pop n + 1 := by have := pop_succ_val n; omega

lemma pop_bound {u v : ℕ} (h : u ≤ v) : pop v + u ≤ pop u + v := by
  induction v, h using Nat.le_induction with
  | base => rfl
  | succ v hv ih => have := pop_succ_le v; omega

lemma pop_shift (r u s : ℕ) (hs : s < 2^r) : pop (2^r*u+s) = pop u + pop s := by
  induction r generalizing s with
  | zero =>
    have : s = 0 := by simpa using hs
    simp [this, pop_zero]
  | succ r ih =>
    have hdiv : s/2 < 2^r := by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hs
    rw [show 2^(r+1)*u+s = 2*(2^r*u+s/2)+s%2 by
      rw [pow_succ, show (2^r*2)*u=2*(2^r*u) by ring]
      omega,
      pop_bit _ _ (by omega), ih _ hdiv]
    have he := pop_bit (s/2) (s%2) (by omega)
    rw [show 2*(s/2)+s%2=s by omega] at he
    omega

/-- The normalized valuation written with two consecutive binary digit sums. -/
private def val (k : ℕ) : ℤ := (pop k : ℤ) + (pop (k+1) : ℤ) - 1

lemma val_eq_factorization (k : ℕ) :
    val k = (((Nat.centralBinom k)^2 / (k+1)).factorization 2 : ℤ) := by
  have ha := A115257Power.aN_val true k
  simp only [if_true] at ha
  rw [A115257Valuation.central_val] at ha
  change ((Nat.centralBinom k ^ 2 / (k + 1)).factorization 2) =
    2 * pop k - (k+1).factorization 2 at ha
  have hpos : 1 ≤ pop (k+1) := A115257Valuation.digit_sum_pos (by omega)
  have hsucc := pop_succ_val k
  have hle : (k+1).factorization 2 ≤ 2*pop k := by omega
  rw [ha, Nat.cast_sub hle]
  push_cast
  unfold val
  omega

lemma val_eight_small (u s : ℕ) (hs : s < 7) :
    val (8*u+s) = 2*(pop u : ℤ) + val s := by
  unfold val
  rw [show 8*u+s+1 = 8*u+(s+1) by omega,
    show (8 : ℕ) = 2^3 by decide, pop_shift 3 u s (by omega),
    pop_shift 3 u (s+1) (by omega)]
  push_cast
  ring

lemma val_eight_seven (u : ℕ) : val (8*u+7) = (pop u : ℤ) + pop (u+1) + 2 := by
  unfold val
  rw [show 8*u+7+1 = 8*(u+1)+0 by omega, show (8:ℕ)=2^3 by decide,
    pop_shift 3 u 7 (by decide), pop_shift 3 (u+1) 0 (by decide), pop_zero, add_zero]
  have h7 : pop 7 = 3 := by decide
  rw [h7]
  push_cast
  ring

lemma val_eight (u : ℕ) : val (8*u) = 2 * (pop u : ℤ) := by
  have h0 : val 0 = 0 := by decide
  simpa [h0] using val_eight_small u 0 (by decide)

lemma val_eight_prefix (u k : ℕ) (hk : k ≤ 8*u) :
    4 * (val (8*u) - val k) ≤ ((8*u : ℕ) : ℤ) - (k : ℤ) := by
  let v := k / 8
  let s := k % 8
  have he : k = 8*v+s := by dsimp [v,s]; omega
  have hs : s < 8 := by dsimp [s]; omega
  have hv : v ≤ u := by omega
  by_cases hs7 : s = 7
  · have hv' : v+1 ≤ u := by omega
    have hb : (pop u : ℤ) + (v+1 : ℕ) ≤ (pop (v+1) : ℤ) + u := by
      exact_mod_cast pop_bound hv'
    have hc := pop_succ_le v
    rw [he, hs7, val_eight, val_eight_seven]
    push_cast
    omega
  · have hs' : s < 7 := by omega
    have hval : (s : ℤ) ≤ 4*val s := by interval_cases s <;> decide
    have hb : (pop u : ℤ) + v ≤ (pop v : ℤ) + u := by exact_mod_cast pop_bound hv
    rw [he, val_eight, val_eight_small v s hs']
    push_cast
    omega

end OMA.A115257Cubic

namespace OMA.A115257Cubic

private def weight (p q k : ℕ) : ℤ := (q : ℤ) * val k - (p : ℤ) * k

private def Endpoints (f : ℕ → ℤ) (n l r : ℕ) : Prop :=
  l ≤ r ∧ r ≤ n ∧ f l = f r ∧
    ∀ k ≤ n, f l ≤ f k ∧ ((k < l ∨ r < k) → f l < f k)

private lemma prefix_weights (u k : ℕ) (hk : k < 8*u) :
    weight 1 3 (8*u) < weight 1 3 k ∧
    weight 2 3 (8*u) < weight 2 3 k ∧
    weight 1 2 (8*u) < weight 1 2 k ∧
    weight 1 1 (8*u) < weight 1 1 k ∧
    weight 3 7 (8*u) < weight 3 7 k := by
  have h := val_eight_prefix u k hk.le
  simp only [weight, Nat.cast_ofNat] at *
  push_cast at h ⊢
  omega

private def tailVal (u s : ℕ) : ℤ := val (8*u+s) - val (8*u)

private lemma tail_small (u s : ℕ) (hs : s < 7) : tailVal u s = val s := by
  unfold tailVal
  rw [val_eight_small u s hs, val_eight]
  omega

private lemma tail_seven (u : ℕ) : tailVal u 7 = (pop (u+1) : ℤ) - pop u + 2 := by
  unfold tailVal
  rw [val_eight_seven, val_eight]
  omega

private lemma tail_seven_even (u : ℕ) (he : u % 2 = 0) : tailVal u 7 = 3 := by
  have hu : u = 2 * (u/2) := by omega
  rw [tail_seven]
  conv_lhs => rw [hu, pop_odd, pop_even]
  push_cast
  omega

private lemma tail_seven_odd (u : ℕ) (ho : u % 2 = 1) : tailVal u 7 ≤ 2 := by
  have hv : 1 ≤ (u+1).factorization 2 := by
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+1 ≠ 0) (k := 1)).1
      (by simpa using (show 2 ∣ u+1 by omega))
  have hp := pop_succ_val u
  rw [tail_seven]
  omega

private def tailWeight (u p q s : ℕ) : ℤ := (q : ℤ)*tailVal u s - (p : ℤ)*s

private lemma shift_weight (u p q s : ℕ) :
    weight p q (8*u+s) = weight p q (8*u) + tailWeight u p q s := by
  unfold weight tailWeight tailVal
  push_cast
  ring

private lemma lift_endpoints {u s p q l r : ℕ}
    (hp : ∀ k < 8*u, weight p q (8*u) < weight p q k)
    (ht : Endpoints (tailWeight u p q) s l r) :
    Endpoints (weight p q) (8*u+s) (8*u+l) (8*u+r) := by
  obtain ⟨hlr, hrs, he, hb⟩ := ht
  refine ⟨by omega, by omega, by rw [shift_weight, shift_weight, he], ?_⟩
  intro k hk
  rw [shift_weight]
  by_cases h : k < 8*u
  · have hz : tailWeight u p q 0 = 0 := by simp [tailWeight, tailVal]
    have hlo := (hb 0 (Nat.zero_le _)).1
    rw [hz] at hlo
    have hlt := hp k h
    exact ⟨by omega, fun _ => by omega⟩
  · let t := k - 8*u
    have heq : k = 8*u+t := by dsimp [t]; omega
    have hts : t ≤ s := by omega
    obtain ⟨hle, hlt⟩ := hb t hts
    rw [heq, shift_weight]
    refine ⟨by omega, fun hs => ?_⟩
    rcases hs with hs | hs
    · have := hlt (Or.inl (by omega))
      omega
    · have := hlt (Or.inr (by omega))
      omega

private lemma val0 : val 0 = 0 := by decide
private lemma val1 : val 1 = 1 := by decide
private lemma val2 : val 2 = 2 := by decide
private lemma val3 : val 3 = 2 := by decide
private lemma val4 : val 4 = 2 := by decide
private lemma val5 : val 5 = 3 := by decide
private lemma val6 : val 6 = 4 := by decide

lemma one_third_endpoints_small (u s : ℕ) (hs : s < 7) :
    Endpoints (weight 1 3) (8*u+s) (8*u) (8*u) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := s) (p := 1) (q := 3) (l := 0) (r := 0)
    (fun k hk => (prefix_weights u k hk).1) (by
      refine ⟨le_rfl, Nat.zero_le _, rfl, ?_⟩
      intro k hk
      have hk' : k < 7 := hk.trans_lt hs
      interval_cases k <;> norm_num [tailWeight, tail_small, val0, val1, val2, val3, val4, val5, val6])

lemma one_third_endpoints_seven_even (u : ℕ) (he : u % 2 = 0) :
    Endpoints (weight 1 3) (8*u+7) (8*u) (8*u) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := 7) (p := 1) (q := 3) (l := 0) (r := 0)
    (fun k hk => (prefix_weights u k hk).1) (by
      refine ⟨le_rfl, by decide, rfl, ?_⟩
      intro k hk
      interval_cases k <;>
        norm_num [tailWeight, tail_small, tail_seven_even u he, val0, val1, val2, val3, val4, val5, val6])

lemma one_third_endpoints_seven_odd (u : ℕ) (ho : u % 2 = 1) :
    Endpoints (weight 1 3) (8*u+7) (8*u+7) (8*u+7) := by
  apply lift_endpoints (fun k hk => (prefix_weights u k hk).1)
  refine ⟨le_rfl, le_rfl, rfl, ?_⟩
  intro k hk
  have h7 : tailWeight u 1 3 7 < 0 := by
    unfold tailWeight
    have := tail_seven_odd u ho
    norm_num at *
    omega
  interval_cases k <;>
    norm_num [tailWeight, tail_small, val0, val1, val2, val3, val4, val5, val6] at h7 ⊢ <;> omega

lemma two_thirds_endpoints_three (u : ℕ) :
    Endpoints (weight 2 3) (8*u+3) (8*u) (8*u+3) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := 3) (p := 2) (q := 3) (l := 0) (r := 3)
    (fun k hk => (prefix_weights u k hk).2.1) (by
      refine ⟨by decide, le_rfl, by norm_num [tailWeight, tail_small, val0, val3], ?_⟩
      intro k hk
      interval_cases k <;> norm_num [tailWeight, tail_small, val0, val1, val2, val3])

lemma one_half_endpoints_five (u : ℕ) :
    Endpoints (weight 1 2) (8*u+5) (8*u) (8*u+4) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := 5) (p := 1) (q := 2) (l := 0) (r := 4)
    (fun k hk => (prefix_weights u k hk).2.2.1) (by
      refine ⟨by decide, by decide, by norm_num [tailWeight, tail_small, val0, val4], ?_⟩
      intro k hk
      interval_cases k <;> norm_num [tailWeight, tail_small, val0, val1, val2, val3, val4, val5])

lemma one_endpoints_five (u : ℕ) :
    Endpoints (weight 1 1) (8*u+5) (8*u+4) (8*u+5) := by
  apply lift_endpoints (fun k hk => (prefix_weights u k hk).2.2.2.1)
  refine ⟨by decide, le_rfl, by norm_num [tailWeight, tail_small, val4, val5], ?_⟩
  intro k hk
  interval_cases k <;> norm_num [tailWeight, tail_small, val0, val1, val2, val3, val4, val5]

lemma three_sevenths_endpoints_seven_even (u : ℕ) (he : u % 2 = 0) :
    Endpoints (weight 3 7) (8*u+7) (8*u) (8*u+7) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := 7) (p := 3) (q := 7) (l := 0) (r := 7)
    (fun k hk => (prefix_weights u k hk).2.2.2.2) (by
      refine ⟨by decide, le_rfl, by norm_num [tailWeight, tail_small, tail_seven_even u he, val0], ?_⟩
      intro k hk
      interval_cases k <;>
        norm_num [tailWeight, tail_small, tail_seven_even u he, val0, val1, val2, val3, val4, val5, val6])

end OMA.A115257Cubic

namespace OMA.A115257Cubic

open Polynomial OeisA115257
open OMA.A115257Cubic.ParentLemmas

private noncomputable def intPolynomial (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k

private def coeffVal (U : ℤ[X]) (k : ℕ) : ℤ := (U.coeff k).natAbs.factorization 2

private def coeffWeight (p q : ℕ) (U : ℤ[X]) (k : ℕ) : ℤ :=
  (q : ℤ) * coeffVal U k - (p : ℤ) * k

private lemma coefficient_nonzero_iff {n k : ℕ} : (intPolynomial n).coeff k ≠ 0 ↔ k ≤ n := by
  rw [intPolynomial, polyQZ_coeff]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by exact_mod_cast (cQ_pos k).ne'⟩
  · simp [h]

private lemma int_weight {n k p q : ℕ} (hk : k ≤ n) :
    coeffWeight p q (intPolynomial n) k = weight p q k := by
  rw [coeffWeight, coeffVal, intPolynomial, polyQZ_coeff, if_pos hk,
    Int.natAbs_natCast, weight, val_eq_factorization]

private structure MinimumData (U V : ℤ[X]) (p q L R : ℕ) where
  left : ℕ
  right : ℕ
  minimum : ℤ
  left_le_right : left ≤ right
  right_le_degree : right ≤ U.natDegree
  right_ge_of_sum : R ≤ right + V.natDegree
  left_le_product : left ≤ L
  width_le : right - left ≤ R - L
  left_value : U.coeff left ≠ 0 ∧ coeffWeight p q U left = minimum
  right_value : U.coeff right ≠ 0 ∧ coeffWeight p q U right = minimum
  lower : ∀ i, U.coeff i ≠ 0 → minimum ≤ coeffWeight p q U i
  strict_left : ∀ i < left, U.coeff i ≠ 0 → minimum < coeffWeight p q U i
  strict_right : ∀ i, right < i → U.coeff i ≠ 0 → minimum < coeffWeight p q U i

private lemma factor_endpoints {U V : ℤ[X]} {n p q L R : ℕ}
    (hUV : U*V = intPolynomial n) (hU : U ≠ 0) (hV : V ≠ 0)
    (hq : 0 < q) (hcop : Nat.Coprime p q) (he : Endpoints (weight p q) n L R) :
    Nonempty (MinimumData U V p q L R) := by
  obtain ⟨hLR, hRn, hLRval, h⟩ := he
  have hLn : L ≤ n := hLR.trans hRn
  have hnz (i : ℕ) : (U*V).coeff i ≠ 0 ↔ i ≤ n := hUV ▸ coefficient_nonzero_iff
  have hw (i : ℕ) (hi : i ≤ n) : coeffWeight p q (U*V) i = weight p q i :=
    hUV ▸ int_weight hi
  have hge (i : ℕ) (hi : (U*V).coeff i ≠ 0) : weight p q L ≤ coeffWeight p q (U*V) i := by
    rw [hw i ((hnz i).mp hi)]
    exact (h i ((hnz i).mp hi)).1
  have hl_eq : coeffWeight p q (U*V) L = weight p q L := hw L hLn
  have hr_eq : coeffWeight p q (U*V) R = weight p q L := (hw R hRn).trans hLRval.symm
  have hl_min (i : ℕ) (hi : i < L) (hn : (U*V).coeff i ≠ 0) :
      weight p q L < coeffWeight p q (U*V) i := by
    rw [hw i ((hnz i).mp hn)]
    exact (h i ((hnz i).mp hn)).2 (Or.inl hi)
  have hr_max (i : ℕ) (hi : R < i) (hn : (U*V).coeff i ≠ 0) :
      weight p q L < coeffWeight p q (U*V) i := by
    rw [hw i ((hnz i).mp hn)]
    exact (h i ((hnz i).mp hn)).2 (Or.inr hi)
  obtain ⟨mU, _, LU, RU, LB, RB, _, hlsum, hrsum, hlu, hru, hlb, hrb, _, _, hlow, _,
    hleft, hright, _, _, hstrictl, hstrictr⟩ := dumas_factor_bounds hq hcop hU hV
    hge ((hnz L).mpr hLn) hl_eq hl_min ((hnz R).mpr hRn) hr_eq hr_max
  exact ⟨⟨LU, RU, mU, hlu, hru, by omega, by omega, by omega, hleft, hright, hlow, hstrictl, hstrictr⟩⟩

private lemma zero_endpoints (n : ℕ) : Endpoints (weight 1 (n+1)) n 0 0 := by
  have h0 : val 0 = 0 := by decide
  refine ⟨le_rfl, Nat.zero_le _, rfl, ?_⟩
  intro k hk
  by_cases hk0 : k = 0
  · simp [hk0]
  · have hval : 1 ≤ val k := by
      have hp : 1 ≤ pop k := OMA.R_OeisA115257_conjecture_R1.A115257Valuation.digit_sum_pos (by omega)
      have hps : 1 ≤ pop (k+1) :=
        OMA.R_OeisA115257_conjecture_R1.A115257Valuation.digit_sum_pos (by omega)
      unfold val
      omega
    have hl : (n : ℤ)+1 ≤ ((n : ℤ)+1) * val k := by
      simpa using mul_le_mul_of_nonneg_left hval (by positivity : 0 ≤ (n : ℤ)+1)
    simp only [weight, h0, mul_zero, Nat.cast_zero, sub_self, Nat.cast_one, one_mul, Nat.cast_add]
    exact ⟨by omega, fun _ => by omega⟩

private lemma factor_even {U V : ℤ[X]} {n : ℕ} (hUV : U*V = intPolynomial n)
    (hU : U ≠ 0) (hV : V ≠ 0) (hU0 : U.coeff 0 = 1) :
    ∀ k, 0 < k → U.coeff k ≠ 0 → 1 ≤ coeffVal U k := by
  obtain ⟨d⟩ := factor_endpoints hUV hU hV (by omega : 0 < n+1)
    (Nat.coprime_one_left _) (zero_endpoints n)
  have hleft : d.left = 0 := by have := d.left_le_product; omega
  have hval0 : d.minimum = 0 := by
    have h := d.left_value.2
    simpa [hleft, coeffWeight, coeffVal, hU0] using h.symm
  intro k hk hnz
  have hh := d.lower k hnz
  have hnn : 0 ≤ coeffVal U k := by unfold coeffVal; positivity
  unfold coeffWeight at hh
  by_contra! h
  have hz : coeffVal U k = 0 := by omega
  rw [hval0, hz] at hh
  simp at hh
  omega

private lemma rightmost_third_minimum {U V : ℤ[X]} {L : ℕ}
    (d : MinimumData U V 1 3 L L) (hU0 : U.coeff 0 = 1)
    (hU3 : U.coeff 3 ≠ 0) (hdeg : U.natDegree = 3)
    (heven : ∀ i, 0 < i → U.coeff i ≠ 0 → 1 ≤ coeffVal U i) :
    d.right = 0 ∧ 2 ≤ coeffVal U 3 := by
  have h0 : coeffWeight 1 3 U 0 = 0 := by simp [coeffWeight, coeffVal, hU0]
  have h0nz : U.coeff 0 ≠ 0 := by simp [hU0]
  have hall (i : ℕ) (hi : i ≤ 3) (hnz : U.coeff i ≠ 0) : 0 ≤ coeffWeight 1 3 U i := by
    by_cases h : i = 0
    · simp [h, h0]
    · have := heven i (by omega) hnz
      simp only [coeffWeight, Nat.cast_ofNat, Nat.cast_one, one_mul]
      omega
  have hm : 0 ≤ d.minimum := by
    rw [← d.right_value.2]
    exact hall _ (by simpa only [hdeg] using d.right_le_degree) d.right_value.1
  have hl : d.left = 0 := by
    by_contra! h
    have hh := d.strict_left 0 (by omega) h0nz
    rw [h0] at hh
    omega
  have hr : d.right = 0 := by
    have hh := d.width_le
    omega
  have hv := d.strict_right 3 (by omega) hU3
  simp only [coeffWeight, Nat.cast_ofNat, Nat.cast_one, one_mul] at hv
  exact ⟨hr, by omega⟩

/-- In odd degree at least eleven, a cubic factor can occur only in two residue
classes modulo eight. Its monic integral reciprocal has constant-term valuation two. -/
theorem cubic_factor_restrictions {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd3 : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    (n % 8 = 3 ∨ n % 8 = 5) ∧
    ∃ A : ℤ[X], A.Monic ∧ A.natDegree = 3 ∧
      A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse ∧
      (A.coeff 0).natAbs.factorization 2 = 2 := by
  obtain ⟨U,V,hUV,hU0,hV0,hUd,hVd,hrM,hrd,hrMap⟩ := exists_int_factors_of_rat_dvd n hg hdiv
  change U*V = intPolynomial n at hUV
  have hU : U ≠ 0 := fun h => by simp [h] at hU0
  have hV : V ≠ 0 := fun h => by simp [h] at hV0
  rw [hd3] at hUd hVd hrd
  have hU3 : U.coeff 3 ≠ 0 := by
    rw [← hUd, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hU
  have evenCoeffs := factor_even hUV hU hV hU0
  let u := n/8
  let s := n%8
  have hn8 : n = 8*u+s := by dsimp [u,s]; omega
  have hs : s < 8 := by dsimp [s]; omega
  have hsodd : s % 2 = 1 := by obtain ⟨i,hi⟩ := ho; omega
  let r := if s = 7 ∧ u % 2 = 1 then n else 8*u
  have he3 : Endpoints (weight 1 3) n r r := by
    by_cases h7 : s = 7
    · by_cases heu : u % 2 = 0
      · have heq : r = 8*u := by simp [r, heu]
        rw [heq, hn8, h7]
        exact one_third_endpoints_seven_even u heu
      · have hou : u % 2 = 1 := by omega
        have heq : r = n := by simp [r,h7,hou]
        rw [heq, hn8, h7]
        exact one_third_endpoints_seven_odd u hou
    · have heq : r = 8*u := by simp [r,h7]
      rw [heq, hn8]
      exact one_third_endpoints_small u s (by omega)
  obtain ⟨d⟩ := factor_endpoints hUV hU hV (by decide : 0 < 3) (by decide : Nat.Coprime 1 3) he3
  obtain ⟨hdr, hv3lo⟩ := rightmost_third_minimum d hU0 hU3 hUd evenCoeffs
  have hrle : r ≤ n-3 := by simpa [hdr,hVd] using d.right_ge_of_sum
  have hs1 : s ≠ 1 := by
    intro h
    have heq : r = 8*u := by simp [r,h]
    omega
  have hs7 : s ≠ 7 := by
    intro h
    have heu : u % 2 = 0 := by
      by_contra! hbad
      have hou : u % 2 = 1 := by omega
      have hrn : r = n := by simp [r,h,hou]
      omega
    have he : Endpoints (weight 3 7) n (8*u) n := by
      rw [hn8,h]
      exact three_sevenths_endpoints_seven_even u heu
    obtain ⟨j⟩ := factor_endpoints hUV hU hV (by decide : 0 < 7) (by decide : Nat.Coprime 3 7) he
    have hj : j.right = 3 := by have := j.right_ge_of_sum; have := j.right_le_degree; omega
    have hw := j.right_value.2
    have hlo := j.lower 0 (show U.coeff 0 ≠ 0 by simp [hU0])
    simp [hj, coeffWeight, coeffVal, hU0] at hw hlo
    change 2 ≤ ((U.coeff 3).natAbs.factorization 2 : ℤ) at hv3lo
    omega
  have hs35 : s = 3 ∨ s = 5 := by omega
  have hv3 : coeffVal U 3 = 2 := by
    rcases hs35 with hs3 | hs5
    · have he : Endpoints (weight 2 3) n (8*u) n := by
        rw [hn8,hs3]
        exact two_thirds_endpoints_three u
      obtain ⟨j⟩ := factor_endpoints hUV hU hV (by decide : 0 < 3) (by decide : Nat.Coprime 2 3) he
      have hj : j.right = 3 := by have := j.right_ge_of_sum; have := j.right_le_degree; omega
      have hw := j.right_value.2
      have hlo := j.lower 0 (show U.coeff 0 ≠ 0 by simp [hU0])
      simp [hj, coeffWeight, coeffVal, hU0] at hw hlo
      change 2 ≤ ((U.coeff 3).natAbs.factorization 2 : ℤ) at hv3lo
      change ((U.coeff 3).natAbs.factorization 2 : ℤ) = 2
      omega
    · have he : Endpoints (weight 1 2) n (8*u) (8*u+4) := by
        rw [hn8,hs5]
        exact one_half_endpoints_five u
      obtain ⟨j⟩ := factor_endpoints hUV hU hV (by decide : 0 < 2) (by decide : Nat.Coprime 1 2) he
      have h0nz : U.coeff 0 ≠ 0 := by simp [hU0]
      have hj2 : 2 ≤ j.right := by have := j.right_ge_of_sum; omega
      have hm0 : j.minimum ≤ 0 := by
        simpa [coeffWeight,coeffVal,hU0] using j.lower 0 h0nz
      have hj : j.right = 2 := by
        have hjle := j.right_le_degree
        by_contra! he
        have h3 : j.right = 3 := by omega
        have hw := j.right_value.2
        rw [h3] at hw
        norm_num [coeffWeight] at hw
        omega
      have h2nz : U.coeff 2 ≠ 0 := hj ▸ j.right_value.1
      have hv2 : coeffVal U 2 = 1 := by
        have hw := j.right_value.2
        rw [hj] at hw
        norm_num [coeffWeight] at hw
        have h2 := evenCoeffs 2 (by decide) h2nz
        omega
      have he' : Endpoints (weight 1 1) n (8*u+4) n := by
        rw [hn8,hs5]
        exact one_endpoints_five u
      obtain ⟨j'⟩ := factor_endpoints hUV hU hV (by decide : 0 < 1) (by decide : Nat.Coprime 1 1) he'
      have hj' : j'.right = 3 := by have := j'.right_ge_of_sum; have := j'.right_le_degree; omega
      have hw := j'.right_value.2
      have hlo := j'.lower 2 h2nz
      rw [hj'] at hw
      norm_num [coeffWeight, hv2] at hw hlo
      omega
  have he : U.reverse.coeff 0 = U.coeff 3 := by
    rw [coeff_reverse, revAt_le (Nat.zero_le _), Nat.sub_zero, hUd]
  refine ⟨hs35, U.reverse, hrM, hrd, hrMap, ?_⟩
  rw [he]
  unfold coeffVal at hv3
  exact_mod_cast hv3

end OMA.A115257Cubic

namespace OMA.A115257Cubic

open Polynomial OeisA115257
open OMA.A115257Cubic.ParentLemmas

theorem no_cubic_factor_of_large_odd {n : ℕ} (hn : 2 ^ 18 + 3 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd3 : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  intro hdiv
  have hn' : 11 ≤ n := (by norm_num : 11 ≤ 2 ^ 18 + 3).trans hn
  obtain ⟨_, A, hAm, hAd, hAmap, hv⟩ := cubic_factor_restrictions hn' ho hg hd3 hdiv
  exact no_cubic_of_v2_two_large hn hdiv hAm hAd hAmap hv

theorem bounded_cubic_cases {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd3 : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    n < 2 ^ 18 + 3 ∧ (n % 8 = 3 ∨ n % 8 = 5) := by
  exact ⟨lt_of_not_ge (fun h => no_cubic_factor_of_large_odd h ho hg hd3 hdiv),
    (cubic_factor_restrictions hn ho hg hd3 hdiv).1⟩

end OMA.A115257Cubic

namespace OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H1_R1

open Polynomial OeisA115257

/-- The remaining degrees congruent to three modulo eight. -/
def H1 : Prop := ∀ n : ℕ, 11 ≤ n → n < 2 ^ 18 + 3 → n % 8 = 3 →
  ∀ g : ℚ[X], g.Monic → g.natDegree = 3 → ¬ g ∣ polyQ n

/-- The remaining degrees congruent to five modulo eight. -/
def H2 : Prop := ∀ n : ℕ, 11 ≤ n → n < 2 ^ 18 + 3 → n % 8 = 5 →
  ∀ g : ℚ[X], g.Monic → g.natDegree = 3 → ¬ g ∣ polyQ n

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h3 h5 r m hr hodd hm _ _ _ g hg hd hdiv
  have hpow : 8 ≤ 2 ^ r := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hn : 11 ≤ 2 ^ r + m := by omega
  have hnodd : Odd (2 ^ r + m) := by
    obtain ⟨w, hw⟩ := (dvd_pow_self 2 (show r ≠ 0 by omega) : 2 ∣ 2 ^ r)
    obtain ⟨v, hv⟩ := hodd
    exact ⟨w + v, by omega⟩
  obtain ⟨hbound, hres | hres⟩ := OMA.A115257Cubic.bounded_cubic_cases hn hnodd hg hd hdiv
  · exact h3 _ hn hbound hres g hg hd hdiv
  · exact h5 _ hn hbound hres g hg hd hdiv

end OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H1_R1

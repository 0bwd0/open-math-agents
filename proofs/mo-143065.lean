import OMAStatements.S_mo_143065
import Mathlib

open OMA.S_mo_143065

namespace OMA.P_mo_143065

/-- The ring of integers `ℤ[(1 + √(-11)) / 2]`, represented as `re + im * ω` with `ω² = ω - 3`. -/
private structure O11 where
  re : ℤ
  im : ℤ
deriving DecidableEq

private lemma O11.ext {x y : O11} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance : Zero O11 := ⟨⟨0, 0⟩⟩
private instance : One O11 := ⟨⟨1, 0⟩⟩
private instance : Add O11 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg O11 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub O11 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul O11 :=
  ⟨fun x y => ⟨x.re * y.re - 3 * x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩

private instance : CommRing O11 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := O11.ext (by show (a.re + b.re) + c.re = a.re + (b.re + c.re); ring)
    (by show (a.im + b.im) + c.im = a.im + (b.im + c.im); ring)
  zero_add a := O11.ext (by show 0 + a.re = a.re; ring) (by show 0 + a.im = a.im; ring)
  add_zero a := O11.ext (by show a.re + 0 = a.re; ring) (by show a.im + 0 = a.im; ring)
  add_comm a b := O11.ext (by show a.re + b.re = b.re + a.re; ring)
    (by show a.im + b.im = b.im + a.im; ring)
  neg_add_cancel a := O11.ext (by show -a.re + a.re = 0; ring) (by show -a.im + a.im = 0; ring)
  sub_eq_add_neg a b := O11.ext (by show a.re - b.re = a.re + -b.re; ring)
    (by show a.im - b.im = a.im + -b.im; ring)
  mul_assoc a b c := O11.ext
    (by show (a.re * b.re - 3 * a.im * b.im) * c.re - 3 * (a.re * b.im + a.im * b.re + a.im * b.im) * c.im =
          a.re * (b.re * c.re - 3 * b.im * c.im) - 3 * a.im * (b.re * c.im + b.im * c.re + b.im * c.im); ring)
    (by show (a.re * b.re - 3 * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re + a.im * b.im) * c.re +
          (a.re * b.im + a.im * b.re + a.im * b.im) * c.im =
          a.re * (b.re * c.im + b.im * c.re + b.im * c.im) + a.im * (b.re * c.re - 3 * b.im * c.im) +
          a.im * (b.re * c.im + b.im * c.re + b.im * c.im); ring)
  one_mul a := O11.ext (by show 1 * a.re - 3 * 0 * a.im = a.re; ring)
    (by show 1 * a.im + 0 * a.re + 0 * a.im = a.im; ring)
  mul_one a := O11.ext (by show a.re * 1 - 3 * a.im * 0 = a.re; ring)
    (by show a.re * 0 + a.im * 1 + a.im * 0 = a.im; ring)
  mul_comm a b := O11.ext
    (by show a.re * b.re - 3 * a.im * b.im = b.re * a.re - 3 * b.im * a.im; ring)
    (by show a.re * b.im + a.im * b.re + a.im * b.im = b.re * a.im + b.im * a.re + b.im * a.im; ring)
  left_distrib a b c := O11.ext
    (by show a.re * (b.re + c.re) - 3 * a.im * (b.im + c.im) =
          (a.re * b.re - 3 * a.im * b.im) + (a.re * c.re - 3 * a.im * c.im); ring)
    (by show a.re * (b.im + c.im) + a.im * (b.re + c.re) + a.im * (b.im + c.im) =
          (a.re * b.im + a.im * b.re + a.im * b.im) + (a.re * c.im + a.im * c.re + a.im * c.im); ring)
  right_distrib a b c := O11.ext
    (by show (a.re + b.re) * c.re - 3 * (a.im + b.im) * c.im =
          (a.re * c.re - 3 * a.im * c.im) + (b.re * c.re - 3 * b.im * c.im); ring)
    (by show (a.re + b.re) * c.im + (a.im + b.im) * c.re + (a.im + b.im) * c.im =
          (a.re * c.im + a.im * c.re + a.im * c.im) + (b.re * c.im + b.im * c.re + b.im * c.im); ring)
  zero_mul a := O11.ext (by show 0 * a.re - 3 * 0 * a.im = 0; ring)
    (by show 0 * a.im + 0 * a.re + 0 * a.im = 0; ring)
  mul_zero a := O11.ext (by show a.re * 0 - 3 * a.im * 0 = 0; ring)
    (by show a.re * 0 + a.im * 0 + a.im * 0 = 0; ring)

private def O11.conj (x : O11) : O11 := ⟨x.re + x.im, -x.im⟩

private def normZ (x : O11) : ℤ := x.re ^ 2 + x.re * x.im + 3 * x.im ^ 2

private def normN (x : O11) : ℕ := (normZ x).toNat

private lemma normZ_nonneg (x : O11) : 0 ≤ normZ x := by
  unfold normZ
  nlinarith [sq_nonneg (2 * x.re + x.im), sq_nonneg x.im]

private lemma normZ_eq_zero_iff (x : O11) : normZ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold normZ at h
    have h4 : (2 * x.re + x.im) ^ 2 + 11 * x.im ^ 2 = 0 := by linarith
    have him : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re + x.im)]
    have hre : x.re = 0 := by nlinarith [sq_nonneg x.re]
    exact O11.ext hre him
  · rintro rfl
    rfl

private lemma normZ_mul (x y : O11) : normZ (x * y) = normZ x * normZ y := by
  show (x.re * y.re - 3 * x.im * y.im) ^ 2 +
      (x.re * y.re - 3 * x.im * y.im) * (x.re * y.im + x.im * y.re + x.im * y.im) +
      3 * (x.re * y.im + x.im * y.re + x.im * y.im) ^ 2 =
      (x.re ^ 2 + x.re * x.im + 3 * x.im ^ 2) * (y.re ^ 2 + y.re * y.im + 3 * y.im ^ 2)
  ring

private lemma mul_conj (x : O11) : x * x.conj = ⟨normZ x, 0⟩ := by
  apply O11.ext
  · show x.re * (x.re + x.im) - 3 * x.im * (-x.im) = x.re ^ 2 + x.re * x.im + 3 * x.im ^ 2
    ring
  · show x.re * (-x.im) + x.im * (x.re + x.im) + x.im * (-x.im) = 0
    ring

private lemma normZ_conj (x : O11) : normZ x.conj = normZ x := by
  unfold normZ O11.conj
  dsimp
  ring

private instance : IsDomain O11 := by
  have : Nontrivial O11 := ⟨⟨1, 0, by decide⟩⟩
  have : NoZeroDivisors O11 := ⟨by
    intro a b hab
    have h0 : normZ (a * b) = 0 := by rw [hab]; rfl
    rw [normZ_mul, mul_eq_zero] at h0
    rcases h0 with ha | hb
    · exact Or.inl ((normZ_eq_zero_iff a).mp ha)
    · exact Or.inr ((normZ_eq_zero_iff b).mp hb)⟩
  exact NoZeroDivisors.to_isDomain O11

private lemma normN_eq_iff (x : O11) (k : ℕ) : normN x = k ↔ normZ x = (k : ℤ) := by
  unfold normN
  have h := normZ_nonneg x
  omega

private lemma normN_le_iff (x : O11) (k : ℕ) : normN x ≤ k ↔ normZ x ≤ (k : ℤ) := by
  unfold normN
  have h := normZ_nonneg x
  omega

private lemma normN_lt_iff (x : O11) (k : ℕ) : normN x < k ↔ normZ x < (k : ℤ) := by
  unfold normN
  have h := normZ_nonneg x
  omega

private lemma round_exists (u M : ℤ) (hM : 0 < M) :
    ∃ k : ℤ, -M ≤ 2 * (u - k * M) ∧ 2 * (u - k * M) ≤ M := by
  refine ⟨(2 * u + M) / (2 * M), ?_, ?_⟩
  · have h1 := Int.emod_nonneg (2 * u + M) (by omega : 2 * M ≠ 0)
    have h2 := Int.emod_add_mul_ediv (2 * u + M) (2 * M)
    linarith
  · have h1 := Int.emod_lt_of_pos (2 * u + M) (by omega : 0 < 2 * M)
    have h2 := Int.emod_add_mul_ediv (2 * u + M) (2 * M)
    linarith

private lemma isEuclideanNorm_O11 : IsEuclideanNorm O11 normN where
  map_zero := rfl
  zero_iff x := by
    rw [normN_eq_iff, Nat.cast_zero, normZ_eq_zero_iff]
  map_mul x y := by
    unfold normN
    rw [normZ_mul, Int.toNat_mul (normZ_nonneg x) (normZ_nonneg y)]
  div_rem a b hb := by
    have hNpos : 0 < normZ b := by
      have h0 := normZ_nonneg b
      have hne : normZ b ≠ 0 := mt (normZ_eq_zero_iff b).mp hb
      omega
    let N : ℤ := normZ b
    let p : O11 := a * b.conj
    obtain ⟨q2, hq2l, hq2u⟩ := round_exists p.im N hNpos
    obtain ⟨q1, hq1l, hq1u⟩ := round_exists (2 * p.re + (p.im - q2 * N)) (2 * N) (by omega)
    let q : O11 := ⟨q1, q2⟩
    let r : O11 := a - q * b
    refine ⟨q, r, by ring, ?_⟩
    have hmul : r * b.conj = ⟨p.re - q1 * N, p.im - q2 * N⟩ := by
      have h1 : r * b.conj = p - q * (b * b.conj) := by dsimp [r, p]; ring
      rw [h1, mul_conj]
      apply O11.ext
      · show p.re - (q1 * N - 3 * q2 * 0) = p.re - q1 * N
        ring
      · show p.im - (q1 * 0 + q2 * N + q2 * 0) = p.im - q2 * N
        ring
    have hnz : normZ r * N = normZ ⟨p.re - q1 * N, p.im - q2 * N⟩ := by
      change normZ r * normZ b = _
      rw [← normZ_conj b, ← normZ_mul, hmul]
    have hsq1 : (2 * (p.re - q1 * N) + (p.im - q2 * N)) ^ 2 ≤ N ^ 2 := by
      nlinarith
    have hsq2 : 4 * (p.im - q2 * N) ^ 2 ≤ N ^ 2 := by
      nlinarith
    have hlt : normZ ⟨p.re - q1 * N, p.im - q2 * N⟩ < N * N := by
      unfold normZ
      dsimp
      nlinarith
    have hlt' : normZ r < N := by nlinarith
    exact (normN_lt_iff r (normN b)).mpr (by
      have : (normN b : ℤ) = N := by
        unfold normN
        omega
      omega)

/-- The 5-step Euclidean algorithm starting from `(-1 + 4ω, 3 + 2ω)`. -/
private lemma euclid_5 : EuclidSteps normN (⟨-1, 4⟩ : O11) ⟨3, 2⟩ 5 := by
  refine EuclidSteps.step (⟨-1, 4⟩ : O11) ⟨3, 2⟩ ⟨0, 1⟩ ⟨5, -1⟩ 4 (by decide) (by decide) (by decide) ?_
  refine EuclidSteps.step (⟨3, 2⟩ : O11) ⟨5, -1⟩ ⟨0, 1⟩ ⟨0, -2⟩ 3 (by decide) (by decide) (by decide) ?_
  refine EuclidSteps.step (⟨5, -1⟩ : O11) ⟨0, -2⟩ ⟨0, 1⟩ ⟨-1, 1⟩ 2 (by decide) (by decide) (by decide) ?_
  refine EuclidSteps.step (⟨0, -2⟩ : O11) ⟨-1, 1⟩ ⟨-2, 1⟩ ⟨1, 0⟩ 1 (by decide) (by decide) (by decide) ?_
  refine EuclidSteps.step (⟨-1, 1⟩ : O11) ⟨1, 0⟩ ⟨-1, 1⟩ ⟨0, 0⟩ 0 (by decide) (by decide) (by decide) ?_
  exact EuclidSteps.zero (⟨1, 0⟩ : O11)

/-- Helper to extract bounds on `q` from `a = q * b + r` and `normZ r ≤ k`. -/
private lemma quot_bounds (a b q r : O11) (k : ℤ)
    (heq : a = q * b + r) (hk : normZ r ≤ k) :
    let p := a * b.conj
    let N := normZ b
    11 * (p.im - q.im * N) ^ 2 ≤ 4 * k * N ∧
    (2 * (p.re - q.re * N) + (p.im - q.im * N)) ^ 2 ≤ 4 * k * N := by
  intro p N
  have hr : r = a - q * b := by rw [heq]; ring
  have hmul : r * b.conj = ⟨p.re - q.re * N, p.im - q.im * N⟩ := by
    have h1 : r * b.conj = p - q * (b * b.conj) := by rw [hr]; dsimp [p]; ring
    rw [h1, mul_conj]
    apply O11.ext
    · show p.re - (q.re * N - 3 * q.im * 0) = p.re - q.re * N; ring
    · show p.im - (q.re * 0 + q.im * N + q.im * 0) = p.im - q.im * N; ring
  have hnz : normZ ⟨p.re - q.re * N, p.im - q.im * N⟩ ≤ k * N := by
    rw [← hmul, normZ_mul, normZ_conj]
    exact mul_le_mul_of_nonneg_right hk (normZ_nonneg b)
  unfold normZ at hnz
  dsimp at hnz
  have h4 : (2 * (p.re - q.re * N) + (p.im - q.im * N)) ^ 2 + 11 * (p.im - q.im * N) ^ 2 ≤ 4 * k * N := by
    linarith
  exact ⟨by nlinarith [sq_nonneg (2 * (p.re - q.re * N) + (p.im - q.im * N))],
         by nlinarith [sq_nonneg (p.im - q.im * N)]⟩

private lemma min_rem_step1 (q r : O11) (heq : (⟨-1, 4⟩ : O11) = q * ⟨3, 2⟩ + r)
    (hmin : ∀ q' r', (⟨-1, 4⟩ : O11) = q' * ⟨3, 2⟩ + r' → normN r ≤ normN r') :
    r = ⟨-4, 2⟩ := by
  have hle : normZ r ≤ 20 := by
    have h := hmin ⟨1, 0⟩ ⟨-4, 2⟩ (by decide)
    exact (normN_le_iff r 20).mp h
  have ⟨h1, h2⟩ := quot_bounds ⟨-1, 4⟩ ⟨3, 2⟩ q r 20 heq hle
  have hp : (⟨-1, 4⟩ : O11) * (⟨3, 2⟩ : O11).conj = ⟨19, 14⟩ := by decide
  have hN : normZ ⟨3, 2⟩ = 27 := by decide
  rw [hp, hN] at h1 h2
  dsimp at h1 h2
  have hq2l : -1 < q.im := by nlinarith
  have hq2u : q.im < 2 := by nlinarith
  have hq2 : q.im = 1 ∨ q.im = 0 := by omega
  rcases hq2 with hq2 | hq2
  · rw [hq2] at h1 h2
    have hq1l : -1 < q.re := by nlinarith
    have hq1u : q.re < 2 := by nlinarith
    have hq1 : q.re = 0 ∨ q.re = 1 := by omega
    rcases hq1 with hq1 | hq1
    · have hq : q = ⟨0, 1⟩ := O11.ext hq1 hq2
      have hr : r = ⟨-1, 4⟩ - q * ⟨3, 2⟩ := by rw [heq]; ring
      rw [hq] at hr; rw [hr] at hle; exact absurd hle (by decide)
    · have hq : q = ⟨1, 1⟩ := O11.ext hq1 hq2
      have hr : r = ⟨-1, 4⟩ - q * ⟨3, 2⟩ := by rw [heq]; ring
      rw [hq] at hr; rw [hr] at hle; exact absurd hle (by decide)
  · rw [hq2] at h1 h2
    have hq1l : 0 < q.re := by nlinarith
    have hq1u : q.re < 2 := by nlinarith
    have hq1 : q.re = 1 := by omega
    have hq : q = ⟨1, 0⟩ := O11.ext hq1 hq2
    have hr : r = ⟨-1, 4⟩ - q * ⟨3, 2⟩ := by rw [heq]; ring
    rw [hq] at hr; exact hr

private lemma min_rem_step2 (q r : O11) (heq : (⟨3, 2⟩ : O11) = q * ⟨-4, 2⟩ + r)
    (hmin : ∀ q' r', (⟨3, 2⟩ : O11) = q' * ⟨-4, 2⟩ + r' → normN r ≤ normN r') :
    r = ⟨-3, 0⟩ := by
  have hle : normZ r ≤ 9 := by
    have h := hmin ⟨0, -1⟩ ⟨-3, 0⟩ (by decide)
    exact (normN_le_iff r 9).mp h
  have ⟨h1, h2⟩ := quot_bounds ⟨3, 2⟩ ⟨-4, 2⟩ q r 9 heq hle
  have hp : (⟨3, 2⟩ : O11) * (⟨-4, 2⟩ : O11).conj = ⟨6, -14⟩ := by decide
  have hN : normZ ⟨-4, 2⟩ = 20 := by decide
  rw [hp, hN] at h1 h2
  dsimp at h1 h2
  have hq2l : -2 < q.im := by nlinarith
  have hq2u : q.im < 0 := by nlinarith
  have hq2 : q.im = -1 := by omega
  rw [hq2] at h1 h2
  have hq1l : -1 < q.re := by nlinarith
  have hq1u : q.re < 2 := by nlinarith
  have hq1 : q.re = 0 ∨ q.re = 1 := by omega
  rcases hq1 with hq1 | hq1
  · have hq : q = ⟨0, -1⟩ := O11.ext hq1 hq2
    have hr : r = ⟨3, 2⟩ - q * ⟨-4, 2⟩ := by rw [heq]; ring
    rw [hq] at hr; exact hr
  · have hq : q = ⟨1, -1⟩ := O11.ext hq1 hq2
    have hr : r = ⟨3, 2⟩ - q * ⟨-4, 2⟩ := by rw [heq]; ring
    rw [hq] at hr; rw [hr] at hle; exact absurd hle (by decide)

private lemma min_rem_step3 (q r : O11) (heq : (⟨-4, 2⟩ : O11) = q * ⟨-3, 0⟩ + r)
    (hmin : ∀ q' r', (⟨-4, 2⟩ : O11) = q' * ⟨-3, 0⟩ + r' → normN r ≤ normN r') :
    r = ⟨-1, -1⟩ ∨ r = ⟨2, -1⟩ := by
  have hle : normZ r ≤ 5 := by
    have h := hmin ⟨1, -1⟩ ⟨-1, -1⟩ (by decide)
    exact (normN_le_iff r 5).mp h
  have ⟨h1, h2⟩ := quot_bounds ⟨-4, 2⟩ ⟨-3, 0⟩ q r 5 heq hle
  have hp : (⟨-4, 2⟩ : O11) * (⟨-3, 0⟩ : O11).conj = ⟨12, -6⟩ := by decide
  have hN : normZ ⟨-3, 0⟩ = 9 := by decide
  rw [hp, hN] at h1 h2
  dsimp at h1 h2
  have hq2l : -2 < q.im := by nlinarith
  have hq2u : q.im < 0 := by nlinarith
  have hq2 : q.im = -1 := by omega
  rw [hq2] at h1 h2
  have hq1l : 0 < q.re := by nlinarith
  have hq1u : q.re < 3 := by nlinarith
  have hq1 : q.re = 1 ∨ q.re = 2 := by omega
  rcases hq1 with hq1 | hq1
  · left
    have hq : q = ⟨1, -1⟩ := O11.ext hq1 hq2
    have hr : r = ⟨-4, 2⟩ - q * ⟨-3, 0⟩ := by rw [heq]; ring
    rw [hq] at hr; exact hr
  · right
    have hq : q = ⟨2, -1⟩ := O11.ext hq1 hq2
    have hr : r = ⟨-4, 2⟩ - q * ⟨-3, 0⟩ := by rw [heq]; ring
    rw [hq] at hr; exact hr

private lemma min_rem_step4a (q r : O11) (heq : (⟨-3, 0⟩ : O11) = q * ⟨-1, -1⟩ + r)
    (hmin : ∀ q' r', (⟨-3, 0⟩ : O11) = q' * ⟨-1, -1⟩ + r' → normN r ≤ normN r') :
    r = ⟨1, -1⟩ := by
  have hle : normZ r ≤ 3 := by
    have h := hmin ⟨1, -1⟩ ⟨1, -1⟩ (by decide)
    exact (normN_le_iff r 3).mp h
  have ⟨h1, h2⟩ := quot_bounds ⟨-3, 0⟩ ⟨-1, -1⟩ q r 3 heq hle
  have hp : (⟨-3, 0⟩ : O11) * (⟨-1, -1⟩ : O11).conj = ⟨6, -3⟩ := by decide
  have hN : normZ ⟨-1, -1⟩ = 5 := by decide
  rw [hp, hN] at h1 h2
  dsimp at h1 h2
  have hq2l : -2 < q.im := by nlinarith
  have hq2u : q.im < 0 := by nlinarith
  have hq2 : q.im = -1 := by omega
  rw [hq2] at h1 h2
  have hq1l : 0 < q.re := by nlinarith
  have hq1u : q.re < 3 := by nlinarith
  have hq1 : q.re = 1 ∨ q.re = 2 := by omega
  rcases hq1 with hq1 | hq1
  · have hq : q = ⟨1, -1⟩ := O11.ext hq1 hq2
    have hr : r = ⟨-3, 0⟩ - q * ⟨-1, -1⟩ := by rw [heq]; ring
    rw [hq] at hr; exact hr
  · have hq : q = ⟨2, -1⟩ := O11.ext hq1 hq2
    have hr : r = ⟨-3, 0⟩ - q * ⟨-1, -1⟩ := by rw [heq]; ring
    rw [hq] at hr; rw [hr] at hle; exact absurd hle (by decide)

private lemma min_rem_step4b (q r : O11) (heq : (⟨-3, 0⟩ : O11) = q * ⟨2, -1⟩ + r)
    (hmin : ∀ q' r', (⟨-3, 0⟩ : O11) = q' * ⟨2, -1⟩ + r' → normN r ≤ normN r') :
    r = ⟨0, 1⟩ := by
  have hle : normZ r ≤ 3 := by
    have h := hmin ⟨0, -1⟩ ⟨0, 1⟩ (by decide)
    exact (normN_le_iff r 3).mp h
  have ⟨h1, h2⟩ := quot_bounds ⟨-3, 0⟩ ⟨2, -1⟩ q r 3 heq hle
  have hp : (⟨-3, 0⟩ : O11) * (⟨2, -1⟩ : O11).conj = ⟨-3, -3⟩ := by decide
  have hN : normZ ⟨2, -1⟩ = 5 := by decide
  rw [hp, hN] at h1 h2
  dsimp at h1 h2
  have hq2l : -2 < q.im := by nlinarith
  have hq2u : q.im < 0 := by nlinarith
  have hq2 : q.im = -1 := by omega
  rw [hq2] at h1 h2
  have hq1l : -2 < q.re := by nlinarith
  have hq1u : q.re < 1 := by nlinarith
  have hq1 : q.re = 0 ∨ q.re = -1 := by omega
  rcases hq1 with hq1 | hq1
  · have hq : q = ⟨0, -1⟩ := O11.ext hq1 hq2
    have hr : r = ⟨-3, 0⟩ - q * ⟨2, -1⟩ := by rw [heq]; ring
    rw [hq] at hr; exact hr
  · have hq : q = ⟨-1, -1⟩ := O11.ext hq1 hq2
    have hr : r = ⟨-3, 0⟩ - q * ⟨2, -1⟩ := by rw [heq]; ring
    rw [hq] at hr; rw [hr] at hle; exact absurd hle (by decide)

/-- If `normN b ∤ normN a`, then any minimal-remainder Euclidean algorithm from `(a, b)`
takes at least 2 steps. -/
private lemma min_rem_ge_two {a b : O11} {m : ℕ}
    (hb : b ≠ 0) (hndiv : ¬ normN b ∣ normN a) (h : MinRemSteps normN a b m) : 2 ≤ m := by
  cases h with
  | zero => exact absurd rfl hb
  | step _ _ q r n _ heq _ _ hnext =>
    have hr0 : r ≠ 0 := by
      intro hr
      rw [hr, add_zero] at heq
      have hmul : normN a = normN q * normN b := by
        rw [heq, isEuclideanNorm_O11.map_mul]
      exact hndiv ⟨normN q, by rw [hmul, mul_comm]⟩
    cases hnext with
    | zero => exact absurd rfl hr0
    | step _ _ _ _ n' _ _ _ _ _ => omega

private lemma min_rem_ge_six {m : ℕ} (h : MinRemSteps normN (⟨-1, 4⟩ : O11) ⟨3, 2⟩ m) :
    6 ≤ m := by
  cases h with
  | step _ _ q1 r1 m1 _ heq1 _ hmin1 h1 =>
    have hr1 : r1 = ⟨-4, 2⟩ := min_rem_step1 q1 r1 heq1 hmin1
    subst hr1
    cases h1 with
    | step _ _ q2 r2 m2 _ heq2 _ hmin2 h2 =>
      have hr2 : r2 = ⟨-3, 0⟩ := min_rem_step2 q2 r2 heq2 hmin2
      subst hr2
      cases h2 with
      | step _ _ q3 r3 m3 _ heq3 _ hmin3 h3 =>
        rcases min_rem_step3 q3 r3 heq3 hmin3 with hr3 | hr3
        · subst hr3
          cases h3 with
          | step _ _ q4 r4 m4 _ heq4 _ hmin4 h4 =>
            have hr4 : r4 = ⟨1, -1⟩ := min_rem_step4a q4 r4 heq4 hmin4
            subst hr4
            have hge2 : 2 ≤ m4 := min_rem_ge_two (by decide) (by decide) h4
            omega
        · subst hr3
          cases h3 with
          | step _ _ q4 r4 m4 _ heq4 _ hmin4 h4 =>
            have hr4 : r4 = ⟨0, 1⟩ := min_rem_step4b q4 r4 heq4 hmin4
            subst hr4
            have hge2 : 2 ≤ m4 := min_rem_ge_two (by decide) (by decide) h4
            omega

end OMA.P_mo_143065

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143065.main) := by
  intro h
  obtain ⟨m, hmle, hmin⟩ :=
    h OMA.P_mo_143065.O11 OMA.P_mo_143065.normN OMA.P_mo_143065.isEuclideanNorm_O11
      ⟨-1, 4⟩ ⟨3, 2⟩ 5 (by decide) (by decide) (by decide) OMA.P_mo_143065.euclid_5
  have hge6 : 6 ≤ m := OMA.P_mo_143065.min_rem_ge_six hmin
  omega

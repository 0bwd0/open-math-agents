import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2
import Mathlib

namespace OMA119

open Finset

/- Credit: @wezn, merged PR 64970, for prime-token allocation. The Lucas
   helper follows @PatrikCarvalho, merged 77-factor proof 1c65e1f. -/
def tokenMultiplier {ι : Type*} [DecidableEq ι] (L : List ℕ)
    (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L[j] else 1

/-- Every factorization of a finite product of prime occurrences allocates
each occurrence to exactly one factor.  Repeated primes remain distinct
because the allocation is indexed by positions in the list. -/
theorem allocate_prime_tokens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q)
    (d : ι → ℕ) (hprod : (∏ i, d i) = L.prod) :
    ∃ pos : Fin L.length → ι, ∀ i, d i = tokenMultiplier L pos i := by
  classical
  revert hprod
  revert d
  revert hL
  induction L with
  | nil =>
      intro hL d hprod
      refine ⟨Fin.elim0, ?_⟩
      intro i
      have hdiv : d i ∣ 1 := by
        simpa only [hprod, List.prod_nil] using
          (dvd_prod_of_mem d (mem_univ i))
      simpa [tokenMultiplier] using hdiv
  | cons q L ih =>
      intro hL d hprod
      have hq : q.Prime := hL q (by simp)
      have htailprime : ∀ t ∈ L, t.Prime := by
        intro t ht
        exact hL t (by simp [ht])
      have hqdiv : q ∣ ∏ i, d i := by
        rw [hprod, List.prod_cons]
        exact dvd_mul_right q L.prod
      obtain ⟨a, _, ha⟩ := (hq.prime.dvd_finsetProd_iff d).mp hqdiv
      obtain ⟨c, hc⟩ := ha
      let rest : ι → ℕ := fun i => if a = i then c else d i
      have hpoint (i : ι) : d i = (if a = i then q else 1) * rest i := by
        by_cases hai : a = i
        · subst i
          simpa [rest] using hc
        · simp [rest, hai]
      have hsplit : (∏ i, d i) = q * ∏ i, rest i := by
        calc
          (∏ i, d i) = ∏ i, ((if a = i then q else 1) * rest i) :=
            prod_congr rfl fun i _ => hpoint i
          _ = (∏ i : ι, if a = i then q else 1) * ∏ i, rest i :=
            prod_mul_distrib
          _ = q * ∏ i, rest i := by simp
      have hrest : (∏ i, rest i) = L.prod := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        rw [← hsplit, hprod, List.prod_cons]
      obtain ⟨pos, hpos⟩ := ih htailprime rest hrest
      refine ⟨Fin.cons a pos, ?_⟩
      intro i
      rw [hpoint i, hpos i]
      simp [tokenMultiplier, Fin.prod_univ_succ]

/-- Modular exponentiation by repeated squaring, with a recursion budget. -/
def powModFuel (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then b * powModFuel m fuel (b * b % m) (e / 2) % m
    else powModFuel m fuel (b * b % m) (e / 2)

theorem powModFuel_eq (m : ℕ) :
    ∀ fuel b e : ℕ, e < 2 ^ fuel → powModFuel m fuel b e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [powModFuel]
  | succ fuel ih =>
    intro b e he
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    by_cases h0 : e = 0
    · subst h0
      simp [powModFuel]
    · have hsq : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, pow_mul, sq]
      by_cases h1 : e % 2 = 1
      · simp only [powModFuel, h0, h1, if_false, if_true, ih _ _ hhalf]
        rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
        congr 2
        omega
      · simp only [powModFuel, h0, h1, if_false, ih _ _ hhalf]
        rw [hsq]
        congr 2
        omega

/-- Lucas' primality test, with the modular powers evaluated by `powModFuel`. -/
theorem prime_of_lucas (p a : ℕ) (L : List ℕ) (hp : 2 ≤ p) (hbound : p < 2 ^ 128)
    (hL : ∀ x ∈ L, x.Prime) (hprod : L.prod = p - 1)
    (h1 : powModFuel p 128 a (p - 1) = 1)
    (h2 : ∀ q ∈ L, powModFuel p 128 a ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [powModFuel_eq p 128 a (p - 1) (by omega)] at h1
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  · intro q hq hqd heq
    have hmem : q ∈ L :=
      mem_list_primes_of_dvd_prod hq.prime (fun x hx => (hL x hx).prime) (hprod ▸ hqd)
    apply h2 q hmem
    rw [powModFuel_eq p 128 a ((p - 1) / q) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    have h := congrArg ZMod.val heq
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one'' (by omega)] at h
    exact h




private theorem prime_43691 : Nat.Prime 43691 :=
  prime_of_lucas 43691 6 [2, 5, 17, 257] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> first | norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

private theorem prime_288403 : Nat.Prime 288403 :=
  prime_of_lucas 288403 3 [2, 3, 71, 677] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> first | norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

private theorem prime_1153613 : Nat.Prime 1153613 :=
  prime_of_lucas 1153613 2 [2, 2, 288403] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> first | exact prime_288403 | norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

private theorem prime_823679683 : Nat.Prime 823679683 :=
  prime_of_lucas 823679683 7 [2, 3, 7, 17, 1153613] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> first | exact prime_1153613 | norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

private theorem prime_14197 : Nat.Prime 14197 :=
  prime_of_lucas 14197 11 [2, 2, 3, 7, 13, 13] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> first | norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

private theorem prime_38767 : Nat.Prime 38767 :=
  prime_of_lucas 38767 5 [2, 3, 7, 13, 71] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> first | norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

private theorem prime_143162553165560959297 : Nat.Prime 143162553165560959297 :=
  prime_of_lucas 143162553165560959297 10 [2, 2, 2, 2, 2, 2, 3, 7, 7, 17, 43, 109, 347, 14197, 38767] (by norm_num) (by norm_num)
    (by intro x hx; fin_cases hx <;> first | exact prime_14197 | exact prime_38767 | norm_num)
    (by norm_num) (by decide +kernel) (by decide +kernel)

private abbrev L : List ℕ := [3, 43, 43691, 823679683, 143162553165560959297]

private theorem L_primes : ∀ p ∈ L, Nat.Prime p := by
  intro p hp
  change p ∈ [3, 43, 43691, 823679683, 143162553165560959297] at hp
  fin_cases hp <;> first
    | exact prime_43691
    | exact prime_823679683
    | exact prime_143162553165560959297
    | norm_num

private abbrev State := ZMod 3 × ZMod 5 × ZMod 11 × ZMod 13 × ZMod 19

private abbrev fixed : State := (-1, -1, -1, -1, -1)

private def allowed (x : State) : Bool :=
  decide (x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0 ∧ x.2.2.2.1 ≠ 0 ∧ x.2.2.2.2 ≠ 0)

private def advance (m : ℕ) (x : State) : State :=
  (((m : ZMod 3) * x.1 - 1) * 2, ((m : ZMod 5) * x.2.1 - 1) * 3,
    ((m : ZMod 11) * x.2.2.1 - 1) * 6,
    ((m : ZMod 13) * x.2.2.2.1 - 1) * 7, ((m : ZMod 19) * x.2.2.2.2 - 1) * 10)

private theorem next_value {q : ℕ} (inv : ZMod q) (hi : 2 * inv = 1)
    {m : ℕ} {x y : ZMod q} (h : 2 * y + 1 = (m : ZMod q) * x) :
    y = ((m : ZMod q) * x - 1) * inv := by
  rw [← h]
  calc
    y = y * (2 * inv) := by rw [hi, mul_one]
    _ = (2 * y + 1 - 1) * inv := by ring

private def gapValue {q : ℕ} (inv a : ZMod q) : ℕ → ZMod q
  | 0 => a
  | n + 1 => (gapValue inv a n - 1) * inv

private theorem gap_fixed {q : ℕ} (inv : ZMod q) (hi : 2 * inv = 1)
    (test : ∀ a : ZMod q, (∀ j ∈ List.range 19, gapValue inv a j ≠ 0) → a = -1)
    (d : Fin 119 → ℕ) (t : Fin 119)
    (gap : ∀ j : ℕ, j < 18 → d ((j : Fin 119) + t) = 1)
    (y : Fin 119 → ZMod q) (hn : ∀ i, y i ≠ 0)
    (hs : ∀ i, 2 * y (i + 1) + 1 = (d i : ZMod q) * y i) : y t = -1 := by
  have along : ∀ j : ℕ, j ≤ 18 → gapValue inv (y t) j = y ((j : Fin 119) + t) := by
    intro j
    induction j with
    | zero => intro _; simp [gapValue]
    | succ j ih =>
      intro hj
      have hj' : j < 18 := by omega
      have step := next_value inv hi (hs ((j : Fin 119) + t))
      rw [gap j hj', Nat.cast_one, one_mul] at step
      have idx : ((j.succ : ℕ) : Fin 119) + t = ((j : Fin 119) + t) + 1 := by
        rw [Nat.cast_succ]
        abel
      rw [gapValue, ih (by omega), idx]
      exact step.symm
  apply test
  intro j hj
  rw [along j (by have := List.mem_range.mp hj; omega)]
  exact hn _

/- The simultaneous residues are represented as a tuple in the five fields.
   Each list entry gives the set of unused prime factors and the current residues.
   The finite closure check below allows every subset of the unused factors to
   be consumed at once, including the empty subset. -/

private def cert : List (Finset (Fin 5) × State) := [
  ({0,1,2,3,4}, 2, 4, 10, 12, 18),
  ({1,2,3,4}, 1, 3, 9, 11, 17),
  ({1,3,4}, 2, 1, 6, 8, 18),
  ({1,3,4}, 1, 3, 1, 9, 13),
  ({3,4}, 2, 4, 4, 1, 16),
  ({3,4}, 2, 1, 2, 9, 16),
  ({0,1,2,4}, 2, 1, 7, 7, 17),
  ({0,1,2,4}, 2, 3, 4, 2, 16),
  ({1,2,4}, 1, 1, 10, 10, 6),
  ({0,2,4}, 2, 1, 7, 7, 4),
  ({0,2,4}, 2, 4, 3, 10, 11),
  ({0,2,4}, 2, 4, 1, 11, 5),
  ({2,4}, 1, 3, 4, 8, 16),
  ({2,4}, 1, 1, 10, 10, 15),
  ({2,4}, 1, 3, 1, 3, 7),
  ({2,4}, 1, 3, 10, 5, 15),
  ({1,4}, 2, 4, 7, 9, 16),
  ({1,4}, 2, 4, 3, 4, 17),
  ({1,4}, 2, 4, 1, 8, 8),
  ({4}, 1, 1, 2, 11, 14),
  ({4}, 2, 1, 4, 11, 5),
  ({4}, 2, 3, 9, 10, 11),
  ({4}, 2, 1, 7, 3, 11),
  ({4}, 2, 1, 10, 3, 6),
  ({4}, 2, 3, 9, 1, 4),
  ({4}, 2, 3, 7, 11, 11),
  ({4}, 2, 4, 10, 2, 1),
  ({4}, 2, 4, 10, 10, 15),
  ({4}, 2, 1, 10, 5, 7),
  ({4}, 2, 3, 10, 9, 10),
  ({4}, 2, 1, 3, 11, 13),
  ({4}, 2, 1, 3, 5, 5),
  ({4}, 1, 3, 9, 12, 8),
  ({4}, 2, 4, 10, 11, 7),
  ({4}, 2, 1, 10, 4, 14),
  ({4}, 2, 3, 3, 5, 6),
  ({4}, 1, 3, 6, 2, 3),
  ({4}, 2, 4, 10, 5, 3),
  ({4}, 2, 1, 1, 2, 12),
  ({4}, 2, 4, 10, 4, 6),
  ({4}, 2, 4, 10, 8, 12),
  ({0,1,2,3}, 2, 1, 9, 9, 6),
  ({0,2,3}, 2, 1, 6, 11, 5),
  ({0,2,3}, 2, 4, 1, 5, 13),
  ({2,3}, 1, 1, 3, 3, 7),
  ({2,3}, 1, 4, 8, 8, 16),
  ({2,3}, 1, 3, 4, 3, 2),
  ({1,3}, 2, 3, 3, 8, 6),
  ({1,3}, 1, 1, 8, 5, 4),
  ({1,3}, 2, 1, 1, 10, 12),
  ({1,3}, 1, 4, 4, 1, 14),
  ({3}, 1, 1, 7, 12, 8),
  ({3}, 2, 4, 3, 10, 14),
  ({3}, 1, 3, 9, 4, 14),
  ({3}, 2, 4, 9, 9, 5),
  ({3}, 2, 4, 7, 8, 10),
  ({3}, 1, 4, 2, 2, 3),
  ({3}, 2, 4, 1, 11, 16),
  ({3}, 2, 4, 4, 4, 2),
  ({3}, 2, 1, 2, 10, 13),
  ({3}, 1, 3, 6, 12, 15),
  ({3}, 2, 4, 1, 11, 13),
  ({0,1,2}, 2, 4, 2, 4, 13),
  ({0,1,2}, 2, 4, 9, 11, 15),
  ({0,1,2}, 2, 1, 10, 5, 1),
  ({0,1,2}, 2, 4, 6, 8, 6),
  ({0,1,2}, 2, 4, 4, 5, 7),
  ({0,1,2}, 2, 1, 3, 3, 5),
  ({0,1,2}, 2, 4, 8, 10, 12),
  ({0,1,2}, 2, 3, 10, 11, 3),
  ({0,1,2}, 2, 4, 7, 2, 3),
  ({0,1,2}, 2, 4, 3, 7, 1),
  ({1,2}, 1, 3, 2, 3, 3),
  ({1,2}, 1, 1, 9, 7, 1),
  ({1,2}, 1, 1, 4, 4, 7),
  ({1,2}, 1, 3, 6, 8, 8),
  ({1,2}, 1, 4, 9, 3, 4),
  ({1,2}, 1, 4, 10, 10, 16),
  ({1,2}, 1, 3, 4, 10, 1),
  ({1,2}, 1, 3, 3, 5, 18),
  ({1,2}, 1, 3, 10, 9, 4),
  ({1,2}, 1, 1, 1, 1, 1),
  ({0,2}, 2, 1, 10, 5, 10),
  ({0,2}, 2, 1, 8, 7, 18),
  ({0,2}, 2, 3, 4, 1, 13),
  ({0,2}, 2, 1, 6, 4, 2),
  ({0,2}, 2, 3, 10, 11, 2),
  ({0,2}, 2, 1, 10, 8, 2),
  ({0,2}, 2, 1, 4, 2, 4),
  ({0,2}, 2, 1, 1, 1, 8),
  ({0,2}, 2, 4, 3, 3, 13),
  ({0,2}, 2, 3, 6, 2, 18),
  ({0,2}, 2, 1, 3, 11, 3),
  ({0,2}, 2, 3, 8, 11, 10),
  ({0,2}, 2, 3, 2, 9, 5),
  ({0,2}, 2, 4, 1, 1, 6),
  ({0,2}, 2, 3, 3, 3, 17),
  ({0,2}, 2, 1, 9, 5, 14),
  ({0,2}, 2, 4, 7, 7, 8),
  ({0,2}, 2, 1, 1, 12, 5),
  ({0,2}, 2, 3, 7, 10, 7),
  ({0,2}, 2, 1, 9, 12, 12),
  ({0,2}, 2, 3, 9, 7, 2),
  ({0,2}, 2, 1, 4, 3, 10),
  ({2}, 1, 4, 2, 7, 13),
  ({2}, 1, 4, 4, 4, 6),
  ({2}, 1, 1, 4, 3, 4),
  ({2}, 1, 4, 6, 3, 5),
  ({2}, 1, 3, 10, 10, 2),
  ({2}, 1, 1, 9, 7, 5),
  ({2}, 1, 4, 10, 8, 10),
  ({2}, 1, 1, 6, 10, 17),
  ({2}, 1, 3, 1, 7, 3),
  ({2}, 1, 4, 9, 3, 12),
  ({2}, 1, 1, 1, 1, 2),
  ({2}, 1, 4, 4, 11, 16),
  ({2}, 1, 3, 1, 1, 18),
  ({2}, 1, 1, 2, 7, 11),
  ({2}, 1, 4, 1, 8, 18),
  ({2}, 1, 4, 3, 9, 17),
  ({2}, 1, 4, 6, 11, 18),
  ({2}, 1, 4, 1, 10, 7),
  ({2}, 1, 1, 1, 11, 7),
  ({2}, 1, 1, 1, 1, 14),
  ({2}, 1, 1, 2, 11, 8),
  ({2}, 1, 4, 2, 10, 12),
  ({2}, 1, 1, 3, 12, 12),
  ({2}, 1, 4, 9, 12, 7),
  ({2}, 1, 1, 9, 5, 12),
  ({1}, 2, 4, 9, 12, 2),
  ({1}, 1, 3, 6, 11, 5),
  ({1}, 2, 4, 8, 12, 5),
  ({1}, 2, 1, 2, 11, 11),
  ({1}, 2, 1, 4, 7, 3),
  ({1}, 1, 3, 8, 12, 6),
  ({1}, 2, 4, 3, 12, 16),
  ({1}, 2, 1, 6, 7, 1),
  ({1}, 2, 3, 1, 1, 18),
  ({1}, 2, 4, 7, 12, 14),
  ({1}, 2, 1, 3, 9, 14),
  ({1}, 2, 1, 4, 3, 5),
  ({1}, 1, 4, 1, 12, 16),
  ({1}, 1, 1, 9, 3, 5),
  ({1}, 2, 4, 6, 3, 10),
  ({1}, 1, 1, 1, 4, 5),
  ({1}, 2, 4, 4, 12, 10),
  ({1}, 2, 4, 1, 12, 17),
  ({1}, 1, 1, 6, 10, 8),
  ({1}, 2, 1, 9, 1, 4),
  ({1}, 1, 3, 4, 2, 18),
  ({1}, 1, 3, 7, 8, 4),
  ({1}, 2, 4, 8, 1, 14),
  ({1}, 2, 1, 1, 8, 14),
  ({1}, 1, 3, 2, 7, 14),
  ({1}, 1, 3, 3, 5, 15),
  (∅, 2, 1, 10, 5, 4),
  (∅, 2, 4, 3, 5, 1),
  (∅, 2, 4, 7, 11, 3),
  (∅, 2, 4, 4, 10, 7),
  (∅, 2, 1, 7, 7, 13),
  (∅, 2, 4, 10, 1, 3),
  (∅, 2, 1, 1, 1, 15),
  (∅, 1, 1, 7, 7, 1),
  (∅, 2, 4, 10, 12, 1),
  (∅, 2, 1, 1, 8, 7),
  (∅, 2, 1, 4, 4, 15),
  (∅, 2, 4, 10, 3, 7),
  (∅, 2, 4, 9, 1, 6),
  (∅, 1, 4, 9, 11, 8),
  (∅, 2, 4, 10, 2, 6),
  (∅, 2, 1, 10, 8, 11),
  (∅, 2, 3, 3, 3, 12),
  (∅, 1, 4, 10, 3, 14),
  (∅, 2, 4, 10, 5, 11),
  (∅, 2, 4, 7, 4, 15),
  (∅, 2, 4, 7, 12, 8),
  (∅, 2, 4, 10, 8, 16),
  (∅, 2, 4, 10, 12, 3),
  (∅, 2, 3, 3, 4, 15),
  (∅, 2, 4, 10, 7, 15),
  (∅, 2, 4, 8, 3, 13),
  (∅, 2, 3, 1, 8, 6),
  (∅, 2, 4, 7, 5, 18),
  (∅, 2, 4, 10, 1, 7),
  (∅, 2, 4, 10, 5, 13),
  (∅, 2, 3, 10, 4, 4),
  (∅, 2, 4, 10, 4, 12),
  (∅, 2, 3, 9, 9, 14),
  (∅, 2, 4, 10, 11, 4),
  (∅, 2, 1, 7, 3, 13),
  (∅, 2, 4, 8, 11, 8),
  (∅, 2, 4, 4, 9, 12),
  (∅, 2, 4, 6, 7, 6),
  (∅, 2, 4, 1, 12, 3),
  (∅, 2, 4, 4, 12, 17),
  (∅, 2, 4, 10, 12, 7),
  (∅, 2, 4, 6, 10, 11),
  (∅, 2, 3, 6, 4, 14),
  (∅, 1, 1, 10, 10, 7),
  (∅, 2, 4, 7, 2, 17),
  (∅, 2, 4, 1, 1, 7),
  (∅, 2, 4, 10, 2, 12),
  (∅, 1, 1, 1, 8, 1),
  (∅, 2, 1, 4, 11, 13),
  (∅, 2, 4, 6, 7, 8),
  (∅, 2, 4, 8, 1, 15),
  (∅, 2, 4, 10, 4, 16),
  (∅, 2, 3, 2, 12, 15),
  (∅, 2, 4, 4, 11, 18),
  (∅, 2, 4, 10, 3, 15),
  (∅, 1, 4, 4, 12, 7),
  (∅, 2, 4, 10, 7, 2),
  (∅, 2, 4, 1, 10, 3),
  (∅, 2, 4, 10, 11, 8),
  (∅, 2, 1, 9, 11, 6),
  (∅, 2, 3, 9, 4, 11),
  (∅, 2, 4, 10, 10, 7),
  (∅, 2, 4, 10, 9, 6),
  (∅, 2, 4, 1, 3, 13),
  (∅, 1, 4, 4, 9, 4),
  (∅, 2, 3, 1, 1, 3),
  (∅, 1, 3, 6, 10, 14),
  (∅, 2, 1, 9, 4, 18),
  (∅, 2, 4, 10, 12, 13),
  (∅, 2, 4, 6, 10, 17),
  (∅, 2, 1, 9, 12, 11),
  (∅, 2, 1, 9, 2, 16),
  (∅, 2, 3, 4, 4, 5),
  (∅, 2, 1, 9, 8, 7),
  (∅, 2, 4, 10, 12, 15),
  (∅, 2, 4, 2, 8, 4),
  (∅, 2, 1, 8, 5, 5),
  (∅, 2, 3, 1, 4, 12),
  (∅, 2, 4, 4, 5, 16),
  (∅, 2, 1, 4, 2, 8),
  (∅, 2, 4, 3, 3, 15),
  (∅, 2, 4, 10, 5, 6),
  (∅, 2, 1, 10, 11, 11),
  (∅, 1, 1, 8, 9, 18),
  (∅, 1, 3, 9, 3, 4),
  (∅, 2, 3, 9, 10, 8),
  (∅, 2, 4, 10, 12, 17),
  (∅, 1, 4, 2, 5, 8),
  (∅, 1, 4, 1, 12, 1),
  (∅, 2, 1, 9, 7, 8),
  (∅, 2, 3, 8, 7, 6),
  (∅, 2, 4, 1, 1, 17),
  (∅, 2, 4, 6, 3, 12),
  (∅, 2, 1, 2, 7, 2),
  (∅, 2, 4, 10, 9, 14),
  (∅, 2, 3, 4, 7, 14),
  (∅, 2, 4, 9, 10, 18),
  (∅, 2, 4, 10, 7, 12),
  (∅, 1, 1, 1, 4, 7),
  (∅, 2, 4, 10, 2, 5),
  (∅, 2, 4, 3, 8, 7),
  (∅, 2, 4, 3, 12, 13),
  (∅, 2, 4, 10, 10, 17),
  (∅, 2, 4, 6, 8, 2),
  (∅, 2, 4, 7, 5, 15),
  (∅, 2, 3, 7, 4, 6),
  (∅, 2, 4, 3, 2, 18),
  (∅, 1, 1, 4, 11, 13),
  (∅, 2, 4, 10, 8, 15),
  (∅, 2, 1, 4, 4, 16),
  (∅, 2, 3, 8, 7, 10),
  (∅, 2, 4, 9, 5, 13),
  (∅, 2, 4, 8, 3, 12),
  (∅, 2, 4, 8, 11, 5),
  (∅, 2, 1, 8, 8, 16),
  (∅, 2, 4, 3, 7, 8),
  (∅, 2, 1, 9, 5, 10),
  (∅, 2, 4, 3, 2, 1),
  (∅, 2, 1, 3, 12, 12),
  (∅, 2, 4, 10, 8, 17),
  (∅, 2, 1, 6, 12, 7),
  (∅, 2, 4, 10, 3, 10),
  (∅, 2, 1, 4, 8, 5),
  (∅, 2, 4, 10, 11, 3),
  (∅, 1, 1, 9, 3, 15),
  (∅, 2, 4, 10, 12, 6),
  (∅, 2, 1, 3, 7, 7),
  (∅, 2, 1, 7, 8, 2),
  (∅, 1, 1, 6, 12, 16),
  (∅, 1, 4, 6, 10, 17),
  (∅, 2, 4, 3, 8, 13),
  (∅, 2, 3, 1, 12, 15),
  (∅, 2, 3, 9, 7, 13),
  (∅, 2, 3, 4, 12, 10),
  (∅, 2, 4, 10, 12, 8),
  (∅, 1, 1, 9, 9, 8),
  (∅, 2, 1, 9, 3, 12),
  (∅, 2, 1, 7, 3, 16),
  (∅, 2, 1, 10, 12, 5),
  (∅, 2, 1, 2, 8, 13),
  (∅, 2, 3, 10, 5, 10),
  (∅, 2, 4, 1, 12, 6),
  (∅, 2, 4, 8, 10, 10),
  (∅, 2, 4, 3, 2, 7),
  (∅, 2, 1, 3, 8, 12),
  (∅, 2, 4, 1, 7, 18),
  (∅, 2, 4, 10, 12, 10),
  (∅, 2, 1, 9, 3, 14),
  (∅, 2, 4, 4, 2, 6),
  (∅, 2, 4, 9, 1, 15),
  (∅, 2, 4, 9, 5, 2),
  (∅, 1, 4, 9, 2, 4),
  (∅, 1, 1, 9, 3, 2),
  (∅, 2, 4, 10, 10, 8),
  (∅, 2, 4, 10, 1, 14),
  (∅, 2, 4, 10, 5, 1),
  (∅, 2, 4, 1, 8, 2),
  (∅, 1, 4, 8, 11, 1),
  (∅, 2, 4, 10, 12, 12),
  (∅, 2, 4, 1, 10, 6),
  (∅, 1, 4, 1, 7, 8),
  (∅, 2, 1, 4, 3, 6),
  (∅, 2, 1, 7, 12, 14),
  (∅, 1, 4, 8, 4, 11),
  (∅, 1, 4, 6, 9, 3),
  (∅, 2, 3, 6, 11, 11),
  (∅, 2, 1, 10, 2, 14),
  (∅, 2, 3, 2, 4, 8),
  (∅, 2, 4, 9, 11, 14),
  (∅, 2, 4, 1, 7, 3),
  (∅, 2, 4, 10, 12, 14),
  (∅, 2, 4, 7, 7, 12),
  (∅, 2, 1, 10, 9, 6),
  (∅, 2, 4, 4, 2, 10),
  (∅, 2, 4, 2, 3, 15),
  (∅, 2, 4, 10, 11, 13),
  (∅, 2, 3, 10, 10, 4),
  (∅, 2, 3, 6, 11, 13),
  (∅, 1, 1, 8, 4, 10),
  (∅, 2, 1, 6, 8, 13),
  (∅, 2, 4, 10, 12, 16),
  (∅, 2, 4, 7, 7, 14),
  (∅, 2, 4, 6, 1, 7),
  (∅, 2, 1, 8, 5, 6),
  (∅, 2, 4, 3, 3, 16),
  (∅, 1, 3, 9, 4, 6)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem cert_closed :
    ∀ z ∈ cert, ∀ s ∈ z.1.powerset,
      allowed (advance (∏ j ∈ s, L[j]) z.2) = true →
        (z.1 \ s, advance (∏ j ∈ s, L[j]) z.2) ∈ cert := by decide +kernel

set_option maxRecDepth 20000 in
private theorem cert_start : ((univ : Finset (Fin 5)), fixed) ∈ cert := by decide +kernel

set_option maxRecDepth 20000 in
private theorem cert_finish : ((∅ : Finset (Fin 5)), fixed) ∉ cert := by decide +kernel

/- Six disjoint blocks of length nineteen suffice to find eighteen consecutive
   multipliers equal to one, since only five factor positions can occur. -/
private theorem empty_gap (d : Fin 119 → ℕ) (pos : Fin L.length → Fin 119)
    (hm : ∀ i, d i = tokenMultiplier L pos i) :
    ∃ t : Fin 119, ∀ j : ℕ, j < 18 → d ((j : Fin 119) + t) = 1 := by
  let occupied : Finset ℕ := univ.image (fun k : Fin L.length => (pos k).val / 19)
  have hsize : occupied.card ≤ 5 := by
    calc
      occupied.card ≤ (univ : Finset (Fin L.length)).card := card_image_le
      _ = 5 := by decide
  have smaller : occupied.card < (range 6).card := by simpa using (show occupied.card < 6 by omega)
  obtain ⟨b, hb, hmissing⟩ := exists_mem_notMem_of_card_lt_card smaller
  have hb' := mem_range.mp hb
  refine ⟨(19 * b : ℕ), ?_⟩
  intro j hj
  rw [hm]
  unfold tokenMultiplier
  apply prod_eq_one
  intro k _
  apply if_neg
  intro he
  have bound : j + 19 * b < 119 := by omega
  have hv : (pos k).val = j + 19 * b := by
    rw [he, ← Nat.cast_add, Fin.val_natCast, Nat.mod_eq_of_lt bound]
  apply hmissing
  apply mem_image.mpr
  exact ⟨k, mem_univ _, by rw [hv]; omega⟩

end OMA119

open Finset OMA119

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem OMA.solution :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2.H1 := by
  intro d hd clocks
  have hprod : (∏ i, d i) = L.prod := hd.trans (by decide)
  obtain ⟨pos, hpos⟩ := allocate_prime_tokens L L_primes d hprod
  obtain ⟨t, hgap⟩ := empty_gap d pos hpos
  obtain ⟨x3, n3, s3⟩ := clocks 3 (by decide)
  obtain ⟨x5, n5, s5⟩ := clocks 5 (by decide)
  obtain ⟨x11, n11, s11⟩ := clocks 11 (by decide)
  obtain ⟨x13, n13, s13⟩ := clocks 13 (by decide)
  obtain ⟨x19, n19, s19⟩ := clocks 19 (by decide)
  let X : Fin 119 → State := fun i => (x3 i, x5 i, x11 i, x13 i, x19 i)
  have unitX (i : Fin 119) : allowed (X i) = true := by
    apply decide_eq_true
    exact ⟨n3 i, n5 i, n11 i, n13 i, n19 i⟩
  have stepX (i : Fin 119) : X (i+1) = advance (d i) (X i) := by
    simp only [X, advance, Prod.mk.injEq]
    exact ⟨next_value (q := 3) 2 (by decide) (s3 i), next_value (q := 5) 3 (by decide) (s5 i),
      next_value (q := 11) 6 (by decide) (s11 i), next_value (q := 13) 7 (by decide) (s13 i),
      next_value (q := 19) 10 (by decide) (s19 i)⟩
  have anchor : X t = fixed := by
    simp only [X, fixed, Prod.mk.injEq]
    exact ⟨gap_fixed (q := 3) 2 (by decide) (by decide +kernel) d t hgap x3 n3 s3,
      gap_fixed (q := 5) 3 (by decide) (by decide +kernel) d t hgap x5 n5 s5,
      gap_fixed (q := 11) 6 (by decide) (by decide +kernel) d t hgap x11 n11 s11,
      gap_fixed (q := 13) 7 (by decide) (by decide +kernel) d t hgap x13 n13 s13,
      gap_fixed (q := 19) 10 (by decide) (by decide +kernel) d t hgap x19 n19 s19⟩
  let offset (j : Fin L.length) := (pos j - t).val
  let remaining (k : ℕ) := univ.filter (fun j : Fin L.length => k ≤ offset j)
  let chosen (k : ℕ) := univ.filter (fun j : Fin L.length => offset j = k)
  have coord (j : Fin L.length) (k : ℕ) (hk : k < 119) :
      offset j = k ↔ pos j = (k : Fin 119) + t := by
    calc
      offset j = k ↔ (pos j - t).val = (k : Fin 119).val := by simp [offset, Fin.val_natCast, Nat.mod_eq_of_lt hk]
      _ ↔ pos j - t = (k : Fin 119) := Fin.ext_iff.symm
      _ ↔ pos j = (k : Fin 119) + t := sub_eq_iff_eq_add
  have mult (k : ℕ) (hk : k < 119) :
      d ((k : Fin 119) + t) = ∏ j ∈ chosen k, L[j] := by
    rw [hpos]
    unfold tokenMultiplier chosen
    rw [prod_filter]
    apply prod_congr rfl
    intro j _
    rw [coord j k hk]
  have nextSet (k : ℕ) : remaining (k+1) = remaining k \ chosen k := by
    ext j
    simp [remaining, chosen] <;> omega
  have run : ∀ k : ℕ, k ≤ 119 → (remaining k, X ((k : Fin 119) + t)) ∈ cert := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa [remaining, anchor] using cert_start
    | succ k ih =>
      intro hk
      have hk' : k < 119 := by omega
      have prev := ih (by omega)
      have sub : chosen k ⊆ remaining k := by
        intro j hj
        simp [remaining, chosen] at hj ⊢ <;> omega
      have idx : ((k.succ : ℕ) : Fin 119) + t = ((k : Fin 119) + t) + 1 := by
        rw [Nat.cast_succ]
        abel
      have eqstate := stepX ((k : Fin 119) + t)
      rw [mult k hk'] at eqstate
      have fresh := cert_closed _ prev _ (mem_powerset.mpr sub)
        (eqstate ▸ unitX (((k : Fin 119) + t) + 1))
      simpa only [idx, nextSet, eqstate] using fresh
  have lastSet : remaining 119 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j
    have hi := (pos j - t).isLt
    simp [remaining, offset, hi.not_ge]
  have turn := run 119 (by decide)
  rw [lastSet] at turn
  change ((∅ : Finset (Fin 5)), X ((0 : Fin 119) + t)) ∈ cert at turn
  apply cert_finish
  simpa only [zero_add, anchor] using turn

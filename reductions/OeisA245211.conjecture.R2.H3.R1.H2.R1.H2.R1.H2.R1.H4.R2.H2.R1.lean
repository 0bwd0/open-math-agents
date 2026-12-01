import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2
import Mathlib

/-!
Squarefree fixed points of OEIS A245211 cannot have 145 or 215 prime factors.
A long interval with multiplier one pins every nonzero modular walk to minus one.
The finite certificates allow every consumption of the remaining prime factors
and check that a completed walk cannot return to this starting value.

Credit: @wezn (PR 64970) for allocation of prime-factor occurrences and
@PatrikCarvalho (77-factor case) for the finite Lucas primality test.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2_H2_R1

open Finset

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem factor_primality :
    (∀ p ∈ ([3, 11, 59, 3033169, 7553921, 999802854724715300883845411] : List ℕ), Nat.Prime p) ∧
    (∀ p ∈ ([3, 11, 9084611, 2932031007403, 59904608378705661377430182608711698924130721] : List ℕ), Nat.Prime p) := by
  let rec powModFuel (m : ℕ) : ℕ → ℕ → ℕ → ℕ
    | 0, _, _ => 1 % m
    | fuel + 1, b, e =>
      if e = 0 then 1 % m
      else if e % 2 = 1 then b * powModFuel m fuel (b * b % m) (e / 2) % m
      else powModFuel m fuel (b * b % m) (e / 2)
  have powModFuel_eq (m : ℕ) :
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
  have prime_of_lucas (p a : ℕ) (L : List ℕ) (hp : 2 ≤ p) (hbound : p < 2 ^ 256)
      (hL : ∀ x ∈ L, x.Prime) (hprod : L.prod = p - 1)
      (h1 : powModFuel p 256 a (p - 1) = 1)
      (h2 : ∀ q ∈ L, powModFuel p 256 a ((p - 1) / q) ≠ 1) : p.Prime := by
    refine lucas_primality p (a : ZMod p) ?_ ?_
    · rw [powModFuel_eq p 256 a (p - 1) (by omega)] at h1
      rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
    · intro q hq hqd heq
      have hmem : q ∈ L :=
        mem_list_primes_of_dvd_prod hq.prime (fun x hx => (hL x hx).prime) (hprod ▸ hqd)
      apply h2 q hmem
      rw [powModFuel_eq p 256 a ((p - 1) / q) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
      have h := congrArg ZMod.val heq
      rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one'' (by omega)] at h
      exact h
  have prime_2179 : Nat.Prime 2179 :=
    prime_of_lucas 2179 7 [2, 3, 3, 11, 11] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_3033169 : Nat.Prime 3033169 :=
    prime_of_lucas 3033169 7 [2, 2, 2, 2, 3, 29, 2179] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | exact prime_2179 | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_7553921 : Nat.Prime 7553921 :=
    prime_of_lucas 7553921 3 [2, 2, 2, 2, 2, 2, 2, 5, 11, 29, 37] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_35521 : Nat.Prime 35521 :=
    prime_of_lucas 35521 7 [2, 2, 2, 2, 2, 2, 3, 5, 37] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_180689251 : Nat.Prime 180689251 :=
    prime_of_lucas 180689251 2 [2, 3, 5, 5, 5, 7, 127, 271] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_17681 : Nat.Prime 17681 :=
    prime_of_lucas 17681 3 [2, 2, 2, 2, 5, 13, 17] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_35363 : Nat.Prime 35363 :=
    prime_of_lucas 35363 2 [2, 17681] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | exact prime_17681 | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_113515231 : Nat.Prime 113515231 :=
    prime_of_lucas 113515231 7 [2, 3, 5, 107, 35363] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | exact prime_35363 | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_76736296157 : Nat.Prime 76736296157 :=
    prime_of_lucas 76736296157 2 [2, 2, 13, 13, 113515231] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | exact prime_113515231 | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_999802854724715300883845411 : Nat.Prime 999802854724715300883845411 :=
    prime_of_lucas 999802854724715300883845411 6 [2, 5, 7, 29, 35521, 180689251, 76736296157] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | exact prime_35521 | exact prime_180689251 | exact prime_76736296157 | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_9084611 : Nat.Prime 9084611 :=
    prime_of_lucas 9084611 6 [2, 5, 37, 43, 571] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_5419 : Nat.Prime 5419 :=
    prime_of_lucas 5419 3 [2, 3, 3, 7, 43] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_2932031007403 : Nat.Prime 2932031007403 :=
    prime_of_lucas 2932031007403 3 [2, 3, 7, 7, 43, 127, 337, 5419] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | exact prime_5419 | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_1229 : Nat.Prime 1229 :=
    prime_of_lucas 1229 2 [2, 2, 307] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_2012741 : Nat.Prime 2012741 :=
    prime_of_lucas 2012741 7 [2, 2, 5, 157, 641] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_4424004719 : Nat.Prime 4424004719 :=
    prime_of_lucas 4424004719 7 [2, 7, 157, 2012741] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | exact prime_2012741 | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_1043923545532993 : Nat.Prime 1043923545532993 :=
    prime_of_lucas 1043923545532993 5 [2, 2, 2, 2, 2, 2, 3, 1229, 4424004719] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | exact prime_1229 | exact prime_4424004719 | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_1543 : Nat.Prime 1543 :=
    prime_of_lucas 1543 5 [2, 3, 257] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_18169 : Nat.Prime 18169 :=
    prime_of_lucas 18169 11 [2, 2, 2, 3, 757] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_89897 : Nat.Prime 89897 :=
    prime_of_lucas 89897 3 [2, 2, 2, 17, 661] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_217900075680453541 : Nat.Prime 217900075680453541 :=
    prime_of_lucas 217900075680453541 13 [2, 2, 3, 5, 11, 131, 1543, 18169, 89897] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | exact prime_1543 | exact prime_18169 | exact prime_89897 | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_71907024974549668531 : Nat.Prime 71907024974549668531 :=
    prime_of_lucas 71907024974549668531 2 [2, 3, 5, 11, 217900075680453541] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | exact prime_217900075680453541 | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  have prime_59904608378705661377430182608711698924130721 : Nat.Prime 59904608378705661377430182608711698924130721 :=
    prime_of_lucas 59904608378705661377430182608711698924130721 3 [2, 2, 2, 2, 2, 5, 43, 193, 601, 1043923545532993, 71907024974549668531] (by norm_num) (by norm_num)
      (by intro x hx; fin_cases hx <;> first | exact prime_1043923545532993 | exact prime_71907024974549668531 | norm_num)
      (by norm_num) (by dsimp only [powModFuel]; decide +kernel) (by dsimp only [powModFuel]; decide +kernel)
  constructor
  · intro p hp
    fin_cases hp <;> first
      | exact prime_3033169
      | exact prime_7553921
      | exact prime_999802854724715300883845411
      | norm_num
  · intro p hp
    fin_cases hp <;> first
      | exact prime_9084611
      | exact prime_2932031007403
      | exact prime_59904608378705661377430182608711698924130721
      | norm_num

private theorem next_value {q : ℕ} (inv : ZMod q) (hi : 2 * inv = 1)
    {m : ℕ} {x y : ZMod q} (h : 2 * y + 1 = (m : ZMod q) * x) :
    y = ((m : ZMod q) * x - 1) * inv := by
  rw [← h]
  calc
    y = y * (2 * inv) := by rw [hi, mul_one]
    _ = (2 * y + 1 - 1) * inv := by ring

private theorem exclude_fixed_point {n r : ℕ} [NeZero r]
    (hs : Squarefree n) (hcount : n.primeFactors.card = r)
    (hr : 3 ≤ r) (hsize : 19 < 2 ^ (r - 1))
    (impossible : ∀ d : Fin r → ℕ, (∏ i, d i) = 2 ^ r + 1 →
      (∀ q ∈ ({3, 5, 11, 13, 19} : Finset ℕ), ∃ y : Fin r → ZMod q,
        (∀ i, y i ≠ 0) ∧ (∀ i, 2 * y (i + 1) + 1 = (d i : ZMod q) * y i)) → False) :
    OeisA245211.a n ≠ n := by
  intro ha
  obtain ⟨p,d,hp,hrec,hd⟩ := OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2.squarefree_cycle hs ha hcount hr
  apply impossible d hd
  intro q hq
  have casesQ : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 13 ∨ q = 19 := by
    simpa only [mem_insert, mem_singleton] using hq
  have qp : q.Prime := by rcases casesQ with rfl | rfl | rfl | rfl | rfl <;> decide
  have qb : q ≤ 19 := by omega
  refine ⟨fun i => (p i : ZMod q), ?_, ?_⟩
  · intro i h
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp h
    have heq := (Nat.prime_dvd_prime_iff_eq qp (hp i).1).mp hdiv
    exact ((lt_of_le_of_lt qb hsize).trans (hp i).2).ne heq
  · intro i
    have he := congrArg (Nat.cast : ℕ → ZMod q) (hrec i)
    push_cast at he
    have hi : (⟨(i.val+1)%r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin r) = i+1 := by
      apply Fin.ext
      simp [Fin.val_add, Fin.val_natCast, Nat.add_mod]
    rw [← hi]
    exact he

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem excluded_counts :
    (∀ n : ℕ, Squarefree n → n.primeFactors.card = 145 → OeisA245211.a n ≠ n) ∧
    (∀ n : ℕ, Squarefree n → n.primeFactors.card = 215 → OeisA245211.a n ≠ n) := by
  let tokenMultiplier {ι : Type} [DecidableEq ι] (L : List ℕ)
      (pos : Fin L.length → ι) (i : ι) : ℕ :=
    ∏ j : Fin L.length, if pos j = i then L[j] else 1
  have allocate_prime_tokens {ι : Type} [Fintype ι] [DecidableEq ι]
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
  let State := ZMod 3 × ZMod 5 × ZMod 11 × ZMod 13 × ZMod 19
  let fixed : State := (-1, -1, -1, -1, -1)
  let allowed (x : State) : Bool :=
    decide (x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2.1 ≠ 0 ∧ x.2.2.2.1 ≠ 0 ∧ x.2.2.2.2 ≠ 0)
  let advance (m : ℕ) (x : State) : State :=
    (((m : ZMod 3) * x.1 - 1) * 2, ((m : ZMod 5) * x.2.1 - 1) * 3,
      ((m : ZMod 11) * x.2.2.1 - 1) * 6,
      ((m : ZMod 13) * x.2.2.2.1 - 1) * 7, ((m : ZMod 19) * x.2.2.2.2 - 1) * 10)
  let rec gapValue {q : ℕ} (inv a : ZMod q) : ℕ → ZMod q
    | 0 => a
    | n + 1 => (gapValue inv a n - 1) * inv
  have gap_fixed {q r : ℕ} [NeZero r] (inv : ZMod q) (hi : 2 * inv = 1)
      (test : ∀ a : ZMod q, (∀ j ∈ List.range 19, gapValue inv a j ≠ 0) → a = -1)
      (d : Fin r → ℕ) (t : Fin r)
      (gap : ∀ j : ℕ, j < 18 → d ((j : Fin r) + t) = 1)
      (y : Fin r → ZMod q) (hn : ∀ i, y i ≠ 0)
      (hs : ∀ i, 2 * y (i + 1) + 1 = (d i : ZMod q) * y i) : y t = -1 := by
    have along : ∀ j : ℕ, j ≤ 18 → gapValue inv (y t) j = y ((j : Fin r) + t) := by
      intro j
      induction j with
      | zero => intro _; simp [gapValue]
      | succ j ih =>
        intro hj
        have hj' : j < 18 := by omega
        have step := next_value inv hi (hs ((j : Fin r) + t))
        rw [gap j hj', Nat.cast_one, one_mul] at step
        have idx : ((j.succ : ℕ) : Fin r) + t = ((j : Fin r) + t) + 1 := by
          rw [Nat.cast_succ]
          abel
        rw [gapValue, ih (by omega), idx]
        exact step.symm
    apply test
    intro j hj
    rw [along j (by have := List.mem_range.mp hj; omega)]
    exact hn _
  have empty_gap {r : ℕ} [NeZero r] (L : List ℕ) (hspace : 19 * (L.length + 1) ≤ r)
      (d : Fin r → ℕ) (pos : Fin L.length → Fin r)
      (hm : ∀ i, d i = tokenMultiplier L pos i) :
      ∃ t : Fin r, ∀ j : ℕ, j < 18 → d ((j : Fin r) + t) = 1 := by
    let occupied : Finset ℕ := univ.image (fun k : Fin L.length => (pos k).val / 19)
    have hsize : occupied.card ≤ L.length := by
      calc
        occupied.card ≤ (univ : Finset (Fin L.length)).card := card_image_le
        _ = L.length := by simp
    have smaller : occupied.card < (range (L.length + 1)).card := by simpa using (show occupied.card < L.length + 1 by omega)
    obtain ⟨b, hb, hmissing⟩ := exists_mem_notMem_of_card_lt_card smaller
    have hb' := mem_range.mp hb
    refine ⟨(19 * b : ℕ), ?_⟩
    intro j hj
    rw [hm]
    dsimp only [tokenMultiplier]
    apply prod_eq_one
    intro k _
    apply if_neg
    intro he
    have bound : j + 19 * b < r := by omega
    have hv : (pos k).val = j + 19 * b := by
      rw [he, ← Nat.cast_add, Fin.val_natCast, Nat.mod_eq_of_lt bound]
    apply hmissing
    apply mem_image.mpr
    exact ⟨k, mem_univ _, by rw [hv]; omega⟩
  have obstruction {r : ℕ} [NeZero r] (L : List ℕ)
      (cert : List (Finset (Fin L.length) × State))
      (hprime : ∀ p ∈ L, Nat.Prime p) (prodF : L.prod = 2 ^ r + 1)
      (hspace : 19 * (L.length + 1) ≤ r)
      (cert_start : ((univ : Finset (Fin L.length)), fixed) ∈ cert)
      (cert_finish : ((∅ : Finset (Fin L.length)), fixed) ∉ cert)
      (cert_closed : ∀ z ∈ cert, ∀ s ∈ z.1.powerset,
        allowed (advance (∏ j ∈ s, L[j]) z.2) = true →
          (z.1 \ s, advance (∏ j ∈ s, L[j]) z.2) ∈ cert) :
      ∀ d : Fin r → ℕ, (∏ i, d i) = 2 ^ r + 1 →
        (∀ q ∈ ({3, 5, 11, 13, 19} : Finset ℕ), ∃ y : Fin r → ZMod q,
          (∀ i, y i ≠ 0) ∧ (∀ i, 2 * y (i + 1) + 1 = (d i : ZMod q) * y i)) →
        False := by
    intro d hd clocks
    have hprod : (∏ i, d i) = L.prod := hd.trans prodF.symm
    obtain ⟨pos, hpos⟩ := allocate_prime_tokens L hprime d hprod
    obtain ⟨t, hgap⟩ := empty_gap L hspace d pos hpos
    obtain ⟨x3, n3, s3⟩ := clocks 3 (by decide)
    obtain ⟨x5, n5, s5⟩ := clocks 5 (by decide)
    obtain ⟨x11, n11, s11⟩ := clocks 11 (by decide)
    obtain ⟨x13, n13, s13⟩ := clocks 13 (by decide)
    obtain ⟨x19, n19, s19⟩ := clocks 19 (by decide)
    let X : Fin r → State := fun i => (x3 i, x5 i, x11 i, x13 i, x19 i)
    have unitX (i : Fin r) : allowed (X i) = true := by
      apply decide_eq_true
      exact ⟨n3 i, n5 i, n11 i, n13 i, n19 i⟩
    have stepX (i : Fin r) : X (i+1) = advance (d i) (X i) := by
      simp only [X, advance, Prod.mk.injEq]
      exact ⟨next_value (q := 3) 2 (by decide) (s3 i), next_value (q := 5) 3 (by decide) (s5 i),
        next_value (q := 11) 6 (by decide) (s11 i), next_value (q := 13) 7 (by decide) (s13 i),
        next_value (q := 19) 10 (by decide) (s19 i)⟩
    have anchor : X t = fixed := by
      simp only [X, fixed, Prod.mk.injEq]
      exact ⟨gap_fixed (q := 3) 2 (by decide) (by dsimp only [gapValue]; decide +kernel) d t hgap x3 n3 s3,
        gap_fixed (q := 5) 3 (by decide) (by dsimp only [gapValue]; decide +kernel) d t hgap x5 n5 s5,
        gap_fixed (q := 11) 6 (by decide) (by dsimp only [gapValue]; decide +kernel) d t hgap x11 n11 s11,
        gap_fixed (q := 13) 7 (by decide) (by dsimp only [gapValue]; decide +kernel) d t hgap x13 n13 s13,
        gap_fixed (q := 19) 10 (by decide) (by dsimp only [gapValue]; decide +kernel) d t hgap x19 n19 s19⟩
    let offset (j : Fin L.length) := (pos j - t).val
    let remaining (k : ℕ) := univ.filter (fun j : Fin L.length => k ≤ offset j)
    let chosen (k : ℕ) := univ.filter (fun j : Fin L.length => offset j = k)
    have coord (j : Fin L.length) (k : ℕ) (hk : k < r) :
        offset j = k ↔ pos j = (k : Fin r) + t := by
      calc
        offset j = k ↔ (pos j - t).val = (k : Fin r).val := by simp [offset, Fin.val_natCast, Nat.mod_eq_of_lt hk]
        _ ↔ pos j - t = (k : Fin r) := Fin.ext_iff.symm
        _ ↔ pos j = (k : Fin r) + t := sub_eq_iff_eq_add
    have mult (k : ℕ) (hk : k < r) :
        d ((k : Fin r) + t) = ∏ j ∈ chosen k, L[j] := by
      rw [hpos]
      dsimp only [tokenMultiplier, chosen]
      rw [prod_filter]
      apply prod_congr rfl
      intro j _
      rw [coord j k hk]
    have nextSet (k : ℕ) : remaining (k+1) = remaining k \ chosen k := by
      ext j
      simp [remaining, chosen] <;> omega
    have run : ∀ k : ℕ, k ≤ r → (remaining k, X ((k : Fin r) + t)) ∈ cert := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa [remaining, anchor] using cert_start
      | succ k ih =>
        intro hk
        have hk' : k < r := by omega
        have prev := ih (by omega)
        have sub : chosen k ⊆ remaining k := by
          intro j hj
          simp [remaining, chosen] at hj ⊢ <;> omega
        have idx : ((k.succ : ℕ) : Fin r) + t = ((k : Fin r) + t) + 1 := by
          rw [Nat.cast_succ]
          abel
        have eqstate := stepX ((k : Fin r) + t)
        rw [mult k hk'] at eqstate
        have fresh := cert_closed _ prev _ (mem_powerset.mpr sub)
          (eqstate ▸ unitX (((k : Fin r) + t) + 1))
        simpa only [idx, nextSet, eqstate] using fresh
    have lastSet : remaining r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j
      have hi := (pos j - t).isLt
      simp [remaining, offset, hi.not_ge]
    have turn := run r (le_refl r)
    rw [lastSet] at turn
    change ((∅ : Finset (Fin L.length)), X ((r : Fin r) + t)) ∈ cert at turn
    apply cert_finish
    have hz : (r : Fin r) = 0 := by apply Fin.ext; simp
    simpa only [hz, zero_add, anchor] using turn
  let factors145 : List ℕ := [3, 11, 59, 3033169, 7553921, 999802854724715300883845411]
  let cert145 : List (Finset (Fin factors145.length) × State) := [
    ({0,1,2,3,4,5}, 2, 4, 10, 12, 18),
    ({1,2,3,4,5}, 1, 3, 9, 11, 17),
    ({2,3,4,5}, 1, 3, 5, 9, 2),
    ({2,3,4,5}, 2, 1, 5, 8, 17),
    ({1,3,4,5}, 1, 1, 10, 2, 6),
    ({1,3,4,5}, 2, 3, 1, 12, 7),
    ({3,4,5}, 2, 3, 4, 5, 11),
    ({3,4,5}, 1, 1, 5, 1, 14),
    ({3,4,5}, 2, 1, 7, 2, 5),
    ({2,4,5}, 1, 1, 5, 7, 3),
    ({2,4,5}, 2, 3, 5, 11, 5),
    ({2,4,5}, 2, 1, 2, 5, 2),
    ({1,4,5}, 2, 1, 1, 10, 15),
    ({1,4,5}, 2, 3, 3, 8, 12),
    ({1,4,5}, 2, 1, 10, 8, 10),
    ({1,4,5}, 1, 3, 7, 9, 1),
    ({0,4,5}, 2, 4, 9, 5, 16),
    ({0,4,5}, 2, 4, 8, 11, 14),
    ({0,4,5}, 2, 4, 2, 8, 2),
    ({0,4,5}, 2, 4, 3, 3, 13),
    ({0,4,5}, 2, 4, 4, 2, 17),
    ({0,4,5}, 2, 4, 6, 10, 10),
    ({0,4,5}, 2, 4, 1, 1, 6),
    ({0,4,5}, 2, 4, 5, 4, 5),
    ({0,4,5}, 2, 4, 7, 7, 8),
    ({4,5}, 1, 3, 3, 8, 5),
    ({4,5}, 2, 3, 8, 9, 11),
    ({4,5}, 1, 3, 8, 5, 12),
    ({4,5}, 1, 3, 7, 12, 7),
    ({4,5}, 2, 1, 5, 10, 5),
    ({4,5}, 2, 4, 4, 11, 12),
    ({4,5}, 2, 4, 2, 2, 3),
    ({4,5}, 1, 3, 10, 10, 2),
    ({4,5}, 1, 3, 6, 3, 11),
    ({4,5}, 2, 1, 9, 4, 5),
    ({4,5}, 1, 3, 1, 1, 18),
    ({4,5}, 2, 4, 7, 5, 15),
    ({4,5}, 2, 4, 6, 7, 1),
    ({4,5}, 1, 3, 2, 7, 14),
    ({4,5}, 2, 4, 5, 1, 2),
    ({4,5}, 2, 4, 3, 2, 7),
    ({4,5}, 2, 1, 9, 10, 8),
    ({4,5}, 2, 4, 1, 7, 3),
    ({1,2,3,5}, 1, 3, 9, 9, 15),
    ({1,2,3,5}, 2, 1, 4, 8, 13),
    ({0,2,3,5}, 2, 4, 6, 10, 7),
    ({0,2,3,5}, 2, 4, 2, 8, 15),
    ({0,2,3,5}, 2, 4, 9, 5, 1),
    ({0,2,3,5}, 2, 4, 5, 4, 12),
    ({0,2,3,5}, 2, 4, 8, 11, 3),
    ({2,3,5}, 1, 3, 8, 5, 3),
    ({2,3,5}, 2, 1, 2, 10, 5),
    ({2,3,5}, 1, 3, 7, 12, 8),
    ({2,3,5}, 2, 1, 5, 10, 6),
    ({2,3,5}, 1, 3, 3, 8, 10),
    ({2,3,5}, 1, 3, 6, 3, 4),
    ({2,3,5}, 1, 3, 2, 7, 1),
    ({1,3,5}, 2, 3, 1, 5, 5),
    ({1,3,5}, 1, 1, 10, 1, 2),
    ({3,5}, 2, 1, 9, 4, 8),
    ({3,5}, 2, 1, 10, 8, 15),
    ({3,5}, 2, 1, 2, 8, 10),
    ({3,5}, 2, 3, 8, 9, 17),
    ({3,5}, 2, 3, 10, 4, 12),
    ({3,5}, 2, 3, 5, 4, 2),
    ({3,5}, 2, 1, 5, 4, 7),
    ({3,5}, 1, 1, 2, 9, 7),
    ({3,5}, 2, 4, 3, 3, 13),
    ({3,5}, 2, 3, 6, 10, 13),
    ({3,5}, 2, 4, 4, 2, 17),
    ({3,5}, 2, 4, 1, 1, 6),
    ({3,5}, 1, 1, 6, 12, 16),
    ({3,5}, 2, 1, 8, 11, 6),
    ({3,5}, 1, 1, 5, 3, 8),
    ({3,5}, 2, 4, 7, 7, 8),
    ({3,5}, 1, 1, 8, 7, 11),
    ({3,5}, 1, 1, 9, 11, 18),
    ({3,5}, 2, 3, 9, 11, 10),
    ({3,5}, 2, 1, 4, 5, 14),
    ({1,2,5}, 2, 1, 4, 5, 3),
    ({1,2,5}, 2, 3, 9, 11, 7),
    ({1,2,5}, 2, 4, 8, 3, 1),
    ({2,5}, 1, 1, 2, 11, 18),
    ({2,5}, 2, 3, 6, 3, 11),
    ({2,5}, 2, 4, 1, 12, 3),
    ({2,5}, 2, 4, 7, 12, 12),
    ({2,5}, 2, 4, 6, 12, 17),
    ({2,5}, 2, 4, 1, 12, 7),
    ({2,5}, 2, 3, 5, 3, 1),
    ({2,5}, 1, 1, 1, 5, 2),
    ({2,5}, 1, 1, 5, 4, 14),
    ({2,5}, 2, 4, 4, 12, 6),
    ({2,5}, 1, 1, 6, 2, 13),
    ({2,5}, 1, 1, 4, 10, 12),
    ({2,5}, 2, 1, 8, 1, 5),
    ({2,5}, 2, 4, 3, 12, 15),
    ({2,5}, 2, 4, 8, 12, 8),
    ({2,5}, 2, 4, 9, 12, 13),
    ({0,1,5}, 2, 4, 8, 10, 1),
    ({0,1,5}, 2, 4, 6, 8, 3),
    ({0,1,5}, 2, 4, 2, 4, 7),
    ({1,5}, 2, 1, 1, 4, 1),
    ({1,5}, 2, 1, 3, 10, 7),
    ({1,5}, 2, 3, 3, 9, 3),
    ({1,5}, 1, 3, 3, 5, 4),
    ({1,5}, 1, 3, 8, 12, 10),
    ({1,5}, 1, 3, 6, 8, 1),
    ({1,5}, 2, 4, 7, 1, 15),
    ({1,5}, 2, 1, 10, 10, 11),
    ({5}, 2, 4, 3, 12, 12),
    ({5}, 2, 1, 8, 3, 6),
    ({5}, 2, 4, 7, 12, 6),
    ({5}, 2, 4, 9, 2, 7),
    ({5}, 2, 4, 4, 7, 4),
    ({5}, 1, 3, 7, 7, 17),
    ({5}, 1, 3, 10, 11, 18),
    ({5}, 2, 4, 4, 12, 13),
    ({5}, 2, 4, 8, 5, 15),
    ({5}, 1, 3, 5, 2, 16),
    ({5}, 2, 1, 4, 7, 5),
    ({5}, 2, 1, 7, 3, 13),
    ({5}, 2, 3, 5, 1, 10),
    ({5}, 2, 4, 9, 12, 8),
    ({5}, 2, 4, 6, 11, 12),
    ({5}, 1, 3, 1, 8, 15),
    ({5}, 2, 4, 9, 11, 7),
    ({5}, 1, 3, 2, 4, 8),
    ({5}, 2, 1, 1, 11, 18),
    ({5}, 2, 4, 7, 1, 16),
    ({5}, 2, 4, 7, 3, 1),
    ({5}, 2, 4, 3, 1, 5),
    ({5}, 1, 3, 5, 8, 11),
    ({5}, 2, 1, 8, 5, 18),
    ({5}, 2, 4, 6, 7, 10),
    ({5}, 2, 4, 9, 1, 16),
    ({5}, 2, 4, 7, 1, 1),
    ({5}, 2, 1, 4, 11, 17),
    ({5}, 2, 3, 4, 7, 8),
    ({5}, 2, 4, 9, 7, 7),
    ({5}, 2, 1, 7, 1, 17),
    ({5}, 2, 1, 3, 7, 14),
    ({5}, 2, 1, 10, 9, 5),
    ({5}, 2, 4, 9, 5, 5),
    ({5}, 1, 3, 4, 2, 8),
    ({5}, 2, 1, 3, 5, 12),
    ({5}, 1, 3, 6, 12, 1),
    ({5}, 2, 4, 6, 5, 12),
    ({5}, 2, 4, 4, 3, 14),
    ({5}, 2, 4, 2, 11, 11),
    ({5}, 2, 4, 7, 10, 1),
    ({5}, 2, 4, 3, 8, 5),
    ({5}, 2, 4, 1, 12, 15),
    ({5}, 2, 4, 4, 7, 3),
    ({5}, 2, 4, 7, 3, 11),
    ({5}, 2, 4, 6, 10, 4),
    ({5}, 1, 3, 8, 8, 16),
    ({5}, 1, 3, 4, 10, 7),
    ({5}, 1, 3, 5, 7, 1),
    ({5}, 2, 3, 6, 11, 18),
    ({5}, 2, 1, 5, 11, 5),
    ({5}, 2, 4, 9, 10, 1),
    ({5}, 2, 4, 2, 2, 2),
    ({5}, 2, 4, 4, 5, 3),
    ({5}, 2, 1, 9, 1, 4),
    ({5}, 2, 1, 5, 1, 12),
    ({5}, 2, 4, 8, 3, 14),
    ({5}, 2, 4, 4, 3, 3),
    ({5}, 2, 3, 9, 10, 16),
    ({5}, 2, 4, 4, 2, 2),
    ({5}, 2, 4, 8, 2, 15),
    ({5}, 2, 4, 5, 10, 13),
    ({5}, 2, 4, 6, 5, 5),
    ({5}, 2, 4, 1, 10, 2),
    ({5}, 2, 1, 1, 3, 7),
    ({5}, 2, 4, 8, 11, 11),
    ({5}, 1, 3, 9, 4, 17),
    ({5}, 2, 1, 5, 7, 7),
    ({5}, 1, 3, 3, 2, 6),
    ({5}, 1, 3, 1, 3, 11),
    ({5}, 2, 3, 7, 11, 6),
    ({5}, 2, 4, 7, 2, 1),
    ({5}, 2, 1, 5, 9, 11),
    ({5}, 1, 3, 6, 7, 10),
    ({5}, 2, 4, 7, 7, 10),
    ({5}, 2, 4, 2, 11, 6),
    ({5}, 2, 4, 8, 2, 2),
    ({5}, 2, 4, 1, 3, 16),
    ({5}, 2, 1, 5, 1, 3),
    ({5}, 2, 4, 3, 3, 14),
    ({5}, 2, 4, 9, 7, 10),
    ({5}, 2, 4, 8, 9, 15),
    ({5}, 2, 1, 3, 11, 4),
    ({5}, 2, 3, 5, 7, 10),
    ({5}, 2, 4, 1, 1, 16),
    ({5}, 2, 4, 9, 4, 7),
    ({5}, 2, 1, 2, 3, 14),
    ({5}, 2, 3, 4, 12, 1),
    ({5}, 2, 4, 5, 10, 4),
    ({5}, 2, 4, 4, 8, 3),
    ({5}, 2, 4, 7, 4, 11),
    ({5}, 2, 4, 7, 3, 10),
    ({5}, 2, 4, 3, 1, 14),
    ({1,2,3,4}, 2, 1, 2, 11, 12),
    ({1,2,3,4}, 1, 3, 6, 7, 4),
    ({0,2,3,4}, 2, 4, 5, 1, 16),
    ({2,3,4}, 1, 3, 5, 4, 11),
    ({2,3,4}, 2, 1, 7, 3, 6),
    ({2,3,4}, 1, 3, 7, 1, 14),
    ({2,3,4}, 2, 1, 5, 12, 12),
    ({1,3,4}, 2, 3, 6, 11, 13),
    ({1,3,4}, 2, 1, 8, 5, 6),
    ({3,4}, 2, 4, 8, 8, 3),
    ({3,4}, 2, 1, 5, 1, 17),
    ({3,4}, 2, 1, 9, 1, 11),
    ({3,4}, 2, 4, 6, 4, 7),
    ({3,4}, 1, 1, 5, 5, 13),
    ({3,4}, 2, 3, 5, 1, 18),
    ({3,4}, 2, 4, 6, 1, 6),
    ({3,4}, 2, 4, 9, 10, 1),
    ({3,4}, 2, 3, 8, 3, 4),
    ({3,4}, 2, 3, 4, 7, 1),
    ({3,4}, 2, 4, 2, 9, 15),
    ({3,4}, 2, 4, 5, 7, 8),
    ({3,4}, 2, 4, 2, 3, 13),
    ({1,2,4}, 2, 1, 8, 12, 8),
    ({1,2,4}, 2, 3, 6, 12, 17),
    ({1,2,4}, 2, 4, 1, 10, 6),
    ({1,2,4}, 1, 1, 1, 2, 2),
    ({2,4}, 2, 1, 2, 10, 8),
    ({2,4}, 2, 3, 5, 8, 17),
    ({2,4}, 2, 4, 9, 11, 15),
    ({2,4}, 2, 4, 6, 8, 6),
    ({2,4}, 2, 4, 4, 5, 7),
    ({2,4}, 2, 4, 8, 10, 12),
    ({2,4}, 2, 4, 7, 2, 3),
    ({2,4}, 1, 1, 5, 1, 8),
    ({2,4}, 2, 4, 3, 7, 1),
    ({2,4}, 2, 3, 8, 5, 1),
    ({0,1,4}, 2, 4, 7, 1, 17),
    ({1,4}, 2, 3, 4, 10, 1),
    ({1,4}, 1, 3, 10, 1, 6),
    ({1,4}, 2, 1, 1, 12, 7),
    ({1,4}, 2, 1, 10, 3, 17),
    ({4}, 2, 4, 7, 10, 2),
    ({4}, 2, 4, 7, 1, 8),
    ({4}, 2, 4, 4, 8, 5),
    ({4}, 2, 4, 4, 3, 17),
    ({4}, 2, 4, 9, 4, 11),
    ({4}, 1, 3, 4, 5, 1),
    ({4}, 1, 3, 5, 10, 7),
    ({4}, 2, 1, 3, 5, 2),
    ({4}, 1, 3, 7, 1, 13),
    ({4}, 2, 3, 6, 4, 14),
    ({4}, 2, 4, 9, 1, 14),
    ({4}, 2, 1, 5, 5, 4),
    ({4}, 1, 3, 9, 12, 11),
    ({4}, 2, 1, 9, 7, 6),
    ({4}, 1, 3, 2, 3, 17),
    ({4}, 2, 4, 3, 11, 10),
    ({4}, 2, 3, 8, 5, 4),
    ({4}, 2, 4, 8, 3, 10),
    ({4}, 1, 3, 5, 3, 14),
    ({4}, 2, 3, 2, 2, 13),
    ({4}, 2, 1, 8, 8, 16),
    ({4}, 2, 1, 5, 7, 1),
    ({4}, 2, 1, 4, 12, 11),
    ({4}, 2, 1, 4, 5, 2),
    ({4}, 1, 3, 8, 8, 3),
    ({4}, 2, 1, 10, 2, 8),
    ({4}, 1, 3, 10, 9, 2),
    ({4}, 2, 4, 1, 5, 14),
    ({4}, 2, 1, 9, 2, 11),
    ({4}, 2, 4, 6, 3, 3),
    ({4}, 2, 1, 6, 7, 6),
    ({4}, 2, 1, 9, 2, 13),
    ({4}, 2, 1, 1, 10, 1),
    ({4}, 1, 3, 6, 3, 4),
    ({4}, 2, 1, 8, 8, 7),
    ({4}, 2, 4, 8, 1, 1),
    ({4}, 1, 3, 1, 4, 18),
    ({0,1,2,3}, 2, 4, 9, 1, 3),
    ({1,2,3}, 1, 3, 6, 4, 10),
    ({1,2,3}, 2, 1, 2, 3, 15),
    ({1,2,3}, 2, 1, 8, 12, 1),
    ({1,2,3}, 1, 3, 2, 1, 4),
    ({2,3}, 2, 1, 8, 8, 17),
    ({2,3}, 2, 1, 2, 2, 6),
    ({2,3}, 2, 1, 5, 2, 7),
    ({2,3}, 1, 3, 7, 3, 8),
    ({2,3}, 2, 1, 5, 5, 12),
    ({2,3}, 2, 1, 3, 5, 3),
    ({2,3}, 2, 1, 4, 12, 13),
    ({2,3}, 1, 3, 7, 1, 14),
    ({2,3}, 1, 3, 8, 8, 5),
    ({2,3}, 1, 3, 10, 9, 6),
    ({2,3}, 2, 1, 10, 2, 16),
    ({2,3}, 1, 3, 5, 10, 1),
    ({2,3}, 1, 3, 5, 3, 11),
    ({2,3}, 1, 3, 3, 11, 8),
    ({1,3}, 2, 4, 9, 7, 18),
    ({1,3}, 2, 4, 7, 1, 18),
    ({1,3}, 1, 1, 9, 5, 11),
    ({1,3}, 2, 3, 4, 1, 4),
    ({1,3}, 2, 4, 4, 3, 18),
    ({1,3}, 2, 4, 7, 9, 8),
    ({1,3}, 1, 1, 4, 10, 18),
    ({1,3}, 2, 4, 3, 4, 13),
    ({1,3}, 2, 3, 9, 3, 13),
    ({1,3}, 2, 4, 1, 8, 6),
    ({1,3}, 2, 1, 4, 1, 6),
    ({1,3}, 2, 1, 1, 1, 13),
    ({3}, 1, 1, 7, 4, 15),
    ({3}, 2, 3, 4, 10, 1),
    ({3}, 2, 4, 8, 11, 4),
    ({3}, 2, 3, 4, 2, 10),
    ({3}, 1, 1, 5, 11, 13),
    ({3}, 1, 1, 3, 1, 3),
    ({3}, 1, 1, 5, 8, 12),
    ({3}, 2, 3, 10, 8, 14),
    ({3}, 2, 4, 4, 2, 5),
    ({3}, 2, 1, 1, 2, 7),
    ({3}, 2, 1, 9, 1, 11),
    ({3}, 1, 1, 2, 11, 7),
    ({3}, 2, 1, 9, 11, 8),
    ({3}, 2, 3, 2, 9, 14),
    ({3}, 1, 1, 8, 2, 7),
    ({3}, 2, 4, 2, 5, 1),
    ({3}, 2, 1, 5, 5, 12),
    ({3}, 1, 1, 6, 7, 1),
    ({3}, 2, 4, 9, 5, 11),
    ({3}, 2, 1, 7, 7, 14),
    ({3}, 2, 3, 3, 5, 15),
    ({3}, 2, 3, 8, 3, 4),
    ({3}, 2, 1, 10, 10, 16),
    ({3}, 2, 4, 7, 7, 2),
    ({3}, 2, 3, 8, 10, 17),
    ({3}, 2, 1, 6, 4, 16),
    ({3}, 2, 4, 3, 3, 10),
    ({3}, 2, 3, 5, 9, 8),
    ({3}, 2, 4, 1, 1, 14),
    ({3}, 2, 1, 2, 4, 13),
    ({3}, 2, 4, 5, 11, 3),
    ({3}, 2, 1, 5, 2, 8),
    ({1,2}, 2, 3, 4, 8, 13),
    ({1,2}, 2, 3, 6, 5, 6),
    ({1,2}, 2, 1, 7, 10, 6),
    ({1,2}, 2, 1, 8, 2, 12),
    ({1,2}, 1, 1, 1, 1, 18),
    ({2}, 2, 4, 3, 5, 1),
    ({2}, 2, 4, 5, 8, 2),
    ({2}, 2, 4, 7, 11, 3),
    ({2}, 2, 4, 4, 10, 7),
    ({2}, 2, 3, 9, 8, 7),
    ({2}, 2, 4, 8, 7, 15),
    ({2}, 2, 3, 5, 10, 17),
    ({2}, 2, 4, 9, 8, 15),
    ({2}, 1, 1, 7, 7, 1),
    ({2}, 2, 4, 6, 2, 12),
    ({2}, 2, 4, 8, 4, 12),
    ({2}, 2, 4, 8, 8, 1),
    ({2}, 2, 4, 6, 9, 6),
    ({2}, 2, 4, 4, 7, 8),
    ({2}, 1, 1, 3, 9, 17),
    ({2}, 2, 4, 6, 11, 14),
    ({2}, 2, 1, 6, 11, 11),
    ({2}, 2, 1, 3, 4, 7),
    ({2}, 2, 1, 7, 5, 2),
    ({2}, 2, 4, 2, 4, 13),
    ({2}, 2, 4, 9, 2, 17),
    ({2}, 2, 4, 7, 1, 1),
    ({2}, 2, 4, 9, 7, 7),
    ({2}, 2, 1, 6, 11, 15),
    ({2}, 2, 1, 2, 8, 18),
    ({2}, 2, 4, 9, 11, 15),
    ({2}, 1, 1, 5, 3, 13),
    ({2}, 2, 4, 2, 7, 3),
    ({2}, 2, 4, 10, 2, 1),
    ({2}, 2, 1, 2, 4, 14),
    ({2}, 2, 4, 3, 7, 2),
    ({2}, 2, 4, 10, 10, 15),
    ({2}, 2, 4, 2, 10, 10),
    ({2}, 2, 1, 4, 10, 3),
    ({2}, 2, 4, 9, 3, 7),
    ({2}, 2, 1, 2, 11, 8),
    ({2}, 1, 1, 4, 11, 11),
    ({2}, 2, 3, 2, 10, 4),
    ({2}, 2, 3, 1, 4, 16),
    ({2}, 2, 4, 7, 3, 13),
    ({2}, 2, 3, 7, 9, 15),
    ({2}, 2, 1, 5, 4, 15),
    ({2}, 2, 3, 4, 11, 5),
    ({2}, 2, 4, 5, 9, 8),
    ({2}, 2, 4, 8, 5, 16),
    ({2}, 2, 1, 7, 9, 1),
    ({2}, 2, 4, 6, 8, 6),
    ({2}, 2, 4, 4, 3, 3),
    ({2}, 2, 3, 6, 9, 1),
    ({2}, 2, 4, 4, 5, 7),
    ({2}, 1, 1, 5, 5, 8),
    ({2}, 2, 4, 8, 2, 15),
    ({2}, 2, 4, 6, 3, 1),
    ({2}, 2, 4, 1, 3, 10),
    ({2}, 2, 4, 10, 11, 7),
    ({2}, 2, 3, 2, 10, 12),
    ({2}, 2, 4, 4, 1, 3),
    ({2}, 2, 3, 5, 4, 18),
    ({2}, 2, 4, 3, 1, 6),
    ({2}, 2, 4, 8, 10, 12),
    ({2}, 2, 4, 7, 2, 3),
    ({2}, 2, 4, 5, 2, 7),
    ({2}, 2, 4, 10, 5, 3),
    ({2}, 2, 3, 5, 9, 10),
    ({2}, 2, 4, 7, 2, 5),
    ({2}, 2, 4, 3, 7, 1),
    ({2}, 2, 4, 1, 2, 17),
    ({2}, 2, 1, 5, 9, 17),
    ({2}, 2, 4, 10, 9, 13),
    ({2}, 2, 4, 10, 4, 6),
    ({2}, 2, 4, 10, 8, 12),
    ({1}, 2, 3, 8, 4, 8),
    ({1}, 2, 1, 6, 2, 13),
    ({1}, 2, 4, 4, 10, 13),
    ({1}, 2, 1, 4, 7, 5),
    ({1}, 1, 3, 10, 11, 5),
    ({1}, 2, 1, 3, 12, 17),
    ({1}, 2, 1, 10, 5, 16),
    ({1}, 2, 4, 9, 8, 8),
    ({1}, 2, 4, 3, 1, 13),
    ({1}, 2, 3, 4, 2, 7),
    ({1}, 2, 4, 3, 4, 1),
    ({1}, 2, 1, 9, 8, 13),
    ({1}, 2, 4, 7, 11, 6),
    ({1}, 2, 4, 8, 4, 17),
    ({1}, 2, 1, 1, 2, 4),
    ({1}, 1, 3, 9, 3, 14),
    ({1}, 2, 1, 7, 7, 3),
    ({1}, 1, 3, 3, 2, 6),
    ({1}, 2, 4, 3, 5, 12),
    ({1}, 2, 4, 1, 2, 15),
    ({1}, 2, 4, 7, 3, 8),
    ({1}, 1, 3, 8, 9, 14),
    ({1}, 1, 3, 10, 3, 2),
    ({0}, 2, 4, 5, 8, 2),
    ({0}, 2, 4, 9, 3, 10),
    ({0}, 2, 4, 1, 12, 18),
    ({0}, 2, 4, 6, 2, 14),
    ({0}, 2, 4, 1, 11, 17),
    ({0}, 2, 4, 4, 7, 8),
    ({0}, 2, 4, 5, 4, 2),
    ({0}, 2, 4, 5, 7, 7),
    ({0}, 2, 4, 8, 7, 2),
    ({0}, 2, 4, 3, 12, 18),
    ({0}, 2, 4, 2, 5, 10),
    ({0}, 2, 4, 4, 8, 11),
    ({0}, 2, 4, 3, 10, 16),
    ({0}, 2, 4, 6, 11, 14),
    ({0}, 2, 4, 5, 12, 18),
    ({0}, 2, 4, 9, 5, 1),
    ({0}, 2, 4, 3, 11, 2),
    ({0}, 2, 4, 9, 2, 17),
    ({0}, 2, 4, 3, 4, 12),
    ({0}, 2, 4, 7, 12, 18),
    ({0}, 2, 4, 3, 5, 15),
    ({0}, 2, 4, 4, 1, 8),
    ({0}, 2, 4, 8, 11, 16),
    ({0}, 2, 4, 7, 8, 14),
    ({0}, 2, 4, 7, 7, 13),
    ({0}, 2, 4, 9, 12, 18),
    ({0}, 2, 4, 6, 11, 3),
    ({0}, 2, 4, 4, 10, 6),
    ({0}, 2, 4, 2, 10, 10),
    ({0}, 2, 4, 4, 1, 14),
    ({0}, 2, 4, 8, 7, 16),
    ({0}, 2, 4, 7, 3, 13),
    ({0}, 2, 4, 2, 8, 10),
    ({0}, 2, 4, 2, 3, 3),
    ({0}, 2, 4, 7, 10, 5),
    ({0}, 2, 4, 8, 5, 16),
    ({0}, 2, 4, 2, 12, 18),
    ({0}, 2, 4, 1, 5, 10),
    ({0}, 2, 4, 1, 8, 15),
    ({0}, 2, 4, 1, 2, 7),
    ({0}, 2, 4, 9, 5, 17),
    ({0}, 2, 4, 3, 3, 6),
    ({0}, 2, 4, 9, 8, 3),
    ({0}, 2, 4, 4, 12, 18),
    ({0}, 2, 4, 8, 5, 1),
    ({0}, 2, 4, 7, 11, 12),
    ({0}, 2, 4, 9, 3, 17),
    ({0}, 2, 4, 3, 1, 6),
    ({0}, 2, 4, 6, 10, 14),
    ({0}, 2, 4, 6, 1, 1),
    ({0}, 2, 4, 6, 12, 18),
    ({0}, 2, 4, 4, 4, 10),
    ({0}, 2, 4, 1, 11, 7),
    ({0}, 2, 4, 5, 8, 15),
    ({0}, 2, 4, 4, 2, 8),
    ({0}, 2, 4, 1, 1, 12),
    ({0}, 2, 4, 4, 10, 1),
    ({0}, 2, 4, 1, 7, 3),
    ({0}, 2, 4, 6, 9, 17),
    ({0}, 2, 4, 8, 12, 18),
    ({0}, 2, 4, 2, 10, 7),
    ({0}, 2, 4, 8, 4, 8),
    ({0}, 2, 4, 9, 8, 13),
    (∅, 2, 1, 9, 12, 16),
    (∅, 2, 4, 3, 5, 1),
    (∅, 2, 3, 8, 12, 14),
    (∅, 2, 4, 7, 11, 3),
    (∅, 2, 4, 4, 10, 7),
    (∅, 1, 3, 5, 12, 7),
    (∅, 1, 3, 1, 10, 11),
    (∅, 2, 4, 7, 10, 2),
    (∅, 2, 4, 2, 2, 18),
    (∅, 2, 3, 5, 10, 17),
    (∅, 1, 3, 1, 9, 10),
    (∅, 2, 4, 9, 8, 15),
    (∅, 2, 4, 8, 10, 1),
    (∅, 2, 4, 4, 8, 5),
    (∅, 2, 1, 1, 5, 2),
    (∅, 2, 4, 5, 5, 18),
    (∅, 2, 4, 8, 5, 13),
    (∅, 1, 3, 8, 1, 6),
    (∅, 2, 1, 6, 12, 4),
    (∅, 2, 1, 6, 7, 16),
    (∅, 1, 3, 4, 7, 3),
    (∅, 2, 4, 8, 4, 12),
    (∅, 2, 4, 4, 2, 16),
    (∅, 2, 1, 8, 9, 16),
    (∅, 2, 4, 6, 8, 3),
    (∅, 2, 4, 9, 4, 11),
    (∅, 2, 1, 5, 12, 7),
    (∅, 1, 3, 6, 3, 14),
    (∅, 2, 4, 6, 11, 8),
    (∅, 2, 1, 3, 8, 5),
    (∅, 1, 3, 6, 7, 1),
    (∅, 2, 1, 7, 1, 7),
    (∅, 2, 1, 1, 12, 15),
    (∅, 1, 3, 10, 3, 8),
    (∅, 2, 4, 6, 9, 6),
    (∅, 2, 4, 9, 5, 14),
    (∅, 2, 1, 3, 5, 2),
    (∅, 1, 3, 6, 12, 10),
    (∅, 2, 4, 1, 12, 1),
    (∅, 2, 4, 4, 12, 15),
    (∅, 2, 3, 6, 1, 7),
    (∅, 2, 4, 2, 4, 7),
    (∅, 1, 3, 1, 3, 6),
    (∅, 1, 3, 2, 4, 6),
    (∅, 2, 4, 5, 7, 7),
    (∅, 2, 1, 1, 11, 16),
    (∅, 1, 3, 2, 11, 17),
    (∅, 1, 3, 4, 1, 18),
    (∅, 1, 3, 3, 8, 11),
    (∅, 2, 4, 7, 5, 1),
    (∅, 2, 4, 6, 12, 13),
    (∅, 2, 4, 2, 10, 17),
    (∅, 1, 3, 3, 3, 4),
    (∅, 2, 4, 6, 7, 6),
    (∅, 2, 4, 5, 1, 18),
    (∅, 2, 4, 6, 2, 18),
    (∅, 2, 4, 9, 11, 7),
    (∅, 2, 4, 1, 7, 15),
    (∅, 2, 4, 1, 2, 8),
    (∅, 2, 1, 9, 7, 17),
    (∅, 2, 4, 8, 11, 10),
    (∅, 2, 4, 3, 2, 6),
    (∅, 2, 4, 7, 8, 8),
    (∅, 1, 3, 1, 3, 10),
    (∅, 2, 1, 6, 12, 12),
    (∅, 2, 4, 4, 7, 12),
    (∅, 2, 1, 9, 3, 13),
    (∅, 1, 3, 6, 10, 12),
    (∅, 1, 3, 4, 11, 17),
    (∅, 1, 3, 1, 1, 8),
    (∅, 2, 4, 3, 12, 3),
    (∅, 1, 3, 8, 7, 5),
    (∅, 2, 4, 9, 12, 12),
    (∅, 2, 4, 9, 3, 18),
    (∅, 2, 1, 3, 8, 13),
    (∅, 1, 3, 4, 8, 14),
    (∅, 2, 4, 1, 11, 6),
    (∅, 2, 4, 3, 1, 7),
    (∅, 1, 3, 6, 10, 14),
    (∅, 2, 1, 4, 3, 5),
    (∅, 1, 3, 1, 10, 4),
    (∅, 2, 4, 9, 3, 1),
    (∅, 2, 3, 3, 10, 14),
    (∅, 2, 4, 3, 2, 10),
    (∅, 1, 3, 6, 11, 17),
    (∅, 1, 3, 8, 5, 5),
    (∅, 2, 4, 1, 2, 14),
    (∅, 2, 1, 9, 12, 11),
    (∅, 2, 4, 4, 11, 3),
    (∅, 2, 4, 3, 5, 15),
    (∅, 2, 4, 5, 8, 16),
    (∅, 1, 3, 1, 2, 13),
    (∅, 2, 4, 9, 1, 18),
    (∅, 1, 3, 8, 4, 4),
    (∅, 2, 4, 1, 1, 13),
    (∅, 1, 3, 8, 8, 10),
    (∅, 2, 4, 2, 2, 13),
    (∅, 2, 1, 7, 7, 8),
    (∅, 2, 4, 10, 5, 4),
    (∅, 2, 4, 2, 5, 18),
    (∅, 2, 4, 8, 10, 15),
    (∅, 2, 1, 8, 3, 1),
    (∅, 2, 4, 3, 2, 12),
    (∅, 2, 4, 6, 2, 7),
    (∅, 2, 1, 6, 12, 18),
    (∅, 2, 4, 4, 11, 5),
    (∅, 2, 4, 10, 3, 2),
    (∅, 2, 3, 10, 10, 5),
    (∅, 2, 3, 8, 2, 16),
    (∅, 2, 1, 7, 11, 16),
    (∅, 1, 3, 8, 11, 17),
    (∅, 2, 4, 1, 7, 6),
    (∅, 1, 3, 2, 9, 6),
    (∅, 1, 3, 1, 7, 5),
    (∅, 2, 4, 9, 10, 16),
    (∅, 2, 4, 5, 8, 1),
    (∅, 2, 4, 7, 11, 2),
    (∅, 2, 4, 4, 10, 6),
    (∅, 2, 4, 8, 3, 8),
    (∅, 1, 3, 1, 5, 3),
    (∅, 2, 4, 7, 5, 13),
    (∅, 1, 3, 7, 5, 12),
    (∅, 2, 1, 5, 3, 10),
    (∅, 2, 4, 4, 4, 17),
    (∅, 2, 4, 3, 11, 10),
    (∅, 2, 4, 6, 7, 18),
    (∅, 2, 1, 2, 11, 8),
    (∅, 2, 1, 7, 1, 4),
    (∅, 1, 3, 4, 8, 3),
    (∅, 2, 3, 2, 12, 6),
    (∅, 2, 4, 7, 12, 5),
    (∅, 2, 4, 9, 2, 6),
    (∅, 1, 3, 5, 9, 3),
    (∅, 2, 4, 7, 7, 17),
    (∅, 1, 3, 3, 9, 7),
    (∅, 2, 1, 7, 12, 2),
    (∅, 1, 3, 5, 12, 8),
    (∅, 1, 3, 10, 11, 17),
    (∅, 1, 3, 2, 7, 6),
    (∅, 2, 3, 5, 10, 18),
    (∅, 2, 1, 5, 7, 18),
    (∅, 1, 3, 4, 4, 18),
    (∅, 1, 3, 2, 5, 4),
    (∅, 2, 4, 7, 12, 7),
    (∅, 1, 3, 7, 3, 12),
    (∅, 2, 4, 2, 3, 3),
    (∅, 1, 3, 2, 12, 15),
    (∅, 2, 1, 7, 8, 17),
    (∅, 2, 4, 8, 12, 6),
    (∅, 2, 1, 10, 8, 12),
    (∅, 2, 4, 8, 3, 12),
    (∅, 2, 4, 8, 7, 18),
    (∅, 2, 4, 4, 5, 3),
    (∅, 2, 3, 10, 9, 10),
    (∅, 1, 3, 10, 5, 11),
    (∅, 1, 3, 5, 1, 14),
    (∅, 2, 4, 1, 7, 12),
    (∅, 2, 4, 3, 10, 13),
    (∅, 2, 4, 7, 3, 15),
    (∅, 2, 1, 6, 3, 13),
    (∅, 2, 3, 1, 1, 15),
    (∅, 1, 3, 2, 4, 5),
    (∅, 1, 3, 1, 11, 17),
    (∅, 2, 1, 3, 2, 17),
    (∅, 2, 1, 9, 11, 1),
    (∅, 1, 3, 3, 9, 11),
    (∅, 2, 4, 4, 1, 18),
    (∅, 1, 3, 4, 9, 10),
    (∅, 2, 1, 9, 9, 18),
    (∅, 2, 1, 4, 5, 2),
    (∅, 2, 4, 1, 7, 14),
    (∅, 2, 4, 1, 11, 1),
    (∅, 2, 4, 1, 2, 7),
    (∅, 2, 4, 2, 12, 1),
    (∅, 1, 3, 3, 1, 1),
    (∅, 2, 1, 2, 9, 12),
    (∅, 2, 1, 9, 11, 3),
    (∅, 2, 4, 10, 2, 11),
    (∅, 2, 1, 4, 7, 6),
    (∅, 2, 4, 8, 7, 3),
    (∅, 2, 4, 7, 5, 2),
    (∅, 2, 4, 10, 1, 10),
    (∅, 2, 1, 10, 11, 2),
    (∅, 1, 3, 8, 2, 14),
    (∅, 1, 3, 3, 11, 17),
    (∅, 1, 3, 9, 7, 1),
    (∅, 2, 4, 1, 11, 3),
    (∅, 1, 3, 7, 12, 12),
    (∅, 2, 1, 5, 10, 10),
    (∅, 2, 4, 4, 11, 17),
    (∅, 2, 4, 3, 5, 10),
    (∅, 2, 3, 8, 12, 4),
    (∅, 2, 4, 9, 10, 7),
    (∅, 2, 4, 7, 11, 12),
    (∅, 2, 4, 9, 1, 13),
    (∅, 2, 1, 2, 9, 14),
    (∅, 1, 3, 8, 8, 5),
    (∅, 2, 4, 1, 5, 14),
    (∅, 2, 4, 8, 3, 18),
    (∅, 2, 1, 5, 4, 2),
    (∅, 2, 4, 3, 12, 2),
    (∅, 1, 3, 7, 10, 10),
    (∅, 2, 1, 5, 8, 8),
    (∅, 2, 4, 3, 3, 8),
    (∅, 1, 3, 7, 5, 3),
    (∅, 2, 1, 5, 3, 1),
    (∅, 2, 1, 2, 11, 18),
    (∅, 2, 4, 5, 5, 8),
    (∅, 2, 3, 4, 2, 17),
    (∅, 2, 4, 6, 1, 1),
    (∅, 2, 4, 9, 1, 15),
    (∅, 2, 4, 7, 2, 1),
    (∅, 2, 1, 10, 4, 14),
    (∅, 2, 4, 5, 11, 18),
    (∅, 2, 1, 5, 4, 4),
    (∅, 1, 3, 5, 11, 17),
    (∅, 2, 4, 2, 5, 15),
    (∅, 1, 3, 6, 3, 4),
    (∅, 2, 4, 2, 9, 2),
    (∅, 2, 3, 7, 3, 15),
    (∅, 2, 1, 10, 10, 5),
    (∅, 2, 4, 10, 7, 5),
    (∅, 2, 4, 7, 5, 8),
    (∅, 1, 3, 3, 3, 11),
    (∅, 2, 4, 1, 12, 10),
    (∅, 1, 3, 10, 8, 7),
    (∅, 1, 3, 7, 11, 17),
    (∅, 2, 4, 4, 10, 3),
    (∅, 1, 3, 2, 7, 1),
    (∅, 2, 4, 6, 4, 10),
    (∅, 2, 1, 3, 1, 7),
    (∅, 1, 3, 6, 12, 2),
    (∅, 2, 4, 3, 2, 13),
    (∅, 1, 3, 6, 7, 14),
    (∅, 2, 4, 4, 3, 13),
    (∅, 1, 3, 4, 3, 12),
    (∅, 2, 4, 7, 11, 1),
    (∅, 2, 4, 8, 8, 14),
    (∅, 2, 4, 7, 1, 6),
    (∅, 2, 4, 9, 8, 13),
    (∅, 2, 4, 3, 2, 15),
    (∅, 2, 4, 1, 7, 7),
    (∅, 1, 3, 4, 12, 8),
    (∅, 2, 1, 2, 10, 6)]
  have excluded145 {n : ℕ} (hs : Squarefree n) (hcount : n.primeFactors.card = 145) :
      OeisA245211.a n ≠ n := by
    apply exclude_fixed_point (r := 145) hs hcount (by decide) (by decide)
    apply obstruction factors145 cert145
    · exact factor_primality.1
    · dsimp only [factors145]; decide
    · dsimp only [factors145]; decide
    · dsimp only [cert145, factors145, fixed, State]; decide +kernel
    · dsimp only [cert145, factors145, fixed, State]; decide +kernel
    · dsimp only [cert145, factors145, allowed, advance, State]; decide +kernel
  let factors215 : List ℕ := [3, 11, 9084611, 2932031007403, 59904608378705661377430182608711698924130721]
  let cert215 : List (Finset (Fin factors215.length) × State) := [
    ({0,1,2,3,4}, 2, 4, 10, 12, 18),
    ({1,2,3,4}, 1, 3, 9, 11, 17),
    ({2,3,4}, 1, 3, 5, 9, 2),
    ({2,3,4}, 2, 1, 5, 8, 17),
    ({1,3,4}, 1, 3, 4, 8, 16),
    ({1,3,4}, 2, 1, 8, 3, 1),
    ({0,3,4}, 2, 4, 5, 9, 3),
    ({0,3,4}, 2, 4, 2, 4, 1),
    ({3,4}, 1, 3, 8, 12, 1),
    ({3,4}, 1, 3, 5, 2, 10),
    ({3,4}, 2, 1, 5, 11, 2),
    ({0,1,2,4}, 2, 3, 9, 4, 16),
    ({0,1,2,4}, 2, 1, 4, 8, 17),
    ({1,2,4}, 1, 4, 2, 12, 14),
    ({2,4}, 2, 1, 7, 9, 4),
    ({2,4}, 1, 1, 5, 8, 14),
    ({2,4}, 2, 4, 2, 3, 14),
    ({2,4}, 1, 4, 5, 7, 7),
    ({2,4}, 2, 4, 5, 1, 11),
    ({2,4}, 2, 4, 6, 1, 16),
    ({2,4}, 2, 4, 5, 7, 10),
    ({1,4}, 2, 4, 1, 3, 3),
    ({1,4}, 2, 4, 3, 7, 7),
    ({1,4}, 1, 4, 3, 11, 11),
    ({1,4}, 2, 4, 7, 1, 7),
    ({1,4}, 1, 1, 9, 3, 4),
    ({1,4}, 2, 4, 2, 11, 8),
    ({1,4}, 2, 4, 6, 5, 13),
    ({1,4}, 2, 4, 8, 2, 6),
    ({1,4}, 2, 4, 9, 7, 12),
    ({1,4}, 2, 4, 4, 3, 15),
    ({1,4}, 2, 1, 6, 12, 2),
    ({0,4}, 2, 3, 7, 11, 7),
    ({0,4}, 2, 1, 5, 7, 10),
    ({0,4}, 2, 1, 2, 2, 8),
    ({0,4}, 2, 3, 8, 1, 2),
    ({0,4}, 2, 1, 3, 5, 3),
    ({0,4}, 2, 3, 5, 5, 17),
    ({4}, 1, 1, 8, 9, 2),
    ({4}, 1, 4, 5, 9, 12),
    ({4}, 1, 4, 7, 7, 6),
    ({4}, 2, 4, 10, 11, 2),
    ({4}, 2, 4, 10, 10, 5),
    ({4}, 2, 1, 7, 2, 14),
    ({4}, 2, 4, 3, 10, 18),
    ({4}, 2, 4, 10, 2, 14),
    ({4}, 2, 4, 10, 3, 17),
    ({4}, 2, 4, 10, 8, 11),
    ({4}, 1, 1, 5, 12, 11),
    ({4}, 1, 1, 7, 10, 5),
    ({4}, 2, 4, 5, 8, 3),
    ({4}, 2, 4, 10, 5, 10),
    ({4}, 2, 4, 1, 11, 18),
    ({4}, 2, 4, 10, 7, 16),
    ({4}, 2, 4, 10, 1, 8),
    ({4}, 2, 4, 2, 10, 1),
    ({4}, 1, 4, 6, 1, 12),
    ({4}, 1, 4, 10, 3, 10),
    ({4}, 1, 1, 4, 7, 4),
    ({1,2,3}, 1, 3, 3, 4, 4),
    ({0,2,3}, 2, 4, 2, 1, 17),
    ({0,2,3}, 2, 4, 5, 3, 16),
    ({2,3}, 1, 3, 8, 1, 6),
    ({2,3}, 1, 3, 7, 4, 14),
    ({2,3}, 2, 1, 5, 2, 12),
    ({2,3}, 1, 3, 5, 10, 11),
    ({2,3}, 2, 1, 1, 12, 6),
    ({0,1,3}, 2, 4, 1, 10, 14),
    ({0,1,3}, 2, 4, 3, 8, 10),
    ({0,1,3}, 2, 4, 7, 4, 2),
    ({1,3}, 1, 3, 1, 8, 11),
    ({1,3}, 2, 1, 6, 12, 6),
    ({1,3}, 1, 3, 4, 5, 5),
    ({1,3}, 1, 3, 10, 12, 12),
    ({1,3}, 2, 1, 4, 7, 4),
    ({3}, 2, 1, 5, 1, 7),
    ({3}, 1, 3, 5, 2, 12),
    ({3}, 1, 3, 5, 8, 3),
    ({3}, 1, 3, 5, 7, 4),
    ({3}, 2, 1, 4, 1, 14),
    ({3}, 2, 1, 3, 1, 17),
    ({3}, 1, 3, 5, 5, 6),
    ({3}, 2, 1, 3, 8, 15),
    ({3}, 2, 1, 5, 11, 3),
    ({3}, 2, 1, 5, 1, 8),
    ({3}, 2, 1, 5, 7, 18),
    ({3}, 1, 3, 9, 1, 14),
    ({3}, 1, 3, 7, 4, 4),
    ({3}, 2, 1, 1, 3, 13),
    ({3}, 1, 3, 4, 11, 5),
    ({1,2}, 2, 4, 1, 5, 5),
    ({1,2}, 2, 4, 10, 1, 7),
    ({1,2}, 1, 1, 2, 9, 18),
    ({1,2}, 1, 4, 1, 1, 13),
    ({0,2}, 2, 1, 9, 10, 11),
    ({0,2}, 2, 3, 5, 7, 6),
    ({0,2}, 2, 3, 7, 12, 11),
    ({0,2}, 2, 3, 8, 8, 4),
    ({0,2}, 2, 1, 2, 3, 12),
    ({0,2}, 2, 1, 3, 12, 5),
    ({0,2}, 2, 1, 5, 5, 11),
    ({2}, 2, 4, 1, 11, 15),
    ({2}, 2, 1, 7, 10, 1),
    ({2}, 2, 4, 3, 10, 12),
    ({2}, 2, 4, 2, 1, 2),
    ({2}, 2, 1, 1, 4, 5),
    ({2}, 2, 4, 7, 8, 6),
    ({2}, 2, 4, 1, 2, 8),
    ({2}, 2, 4, 5, 3, 5),
    ({2}, 1, 4, 6, 5, 15),
    ({2}, 2, 4, 4, 4, 13),
    ({2}, 1, 1, 4, 11, 7),
    ({2}, 2, 4, 8, 3, 8),
    ({2}, 1, 1, 2, 8, 16),
    ({2}, 2, 4, 9, 1, 13),
    ({2}, 1, 4, 7, 10, 18),
    ({2}, 1, 4, 10, 11, 16),
    ({2}, 1, 4, 5, 3, 15),
    ({2}, 1, 1, 8, 4, 8),
    ({2}, 1, 1, 7, 7, 16),
    ({2}, 2, 4, 5, 5, 14),
    ({2}, 2, 4, 2, 2, 16),
    ({2}, 2, 4, 6, 7, 17),
    ({0,1}, 2, 3, 10, 1, 14),
    ({0,1}, 2, 1, 9, 1, 7),
    ({0,1}, 2, 1, 7, 4, 7),
    ({0,1}, 2, 3, 4, 9, 15),
    ({1}, 2, 4, 9, 1, 4),
    ({1}, 1, 4, 9, 1, 11),
    ({1}, 2, 4, 1, 8, 14),
    ({1}, 2, 4, 3, 5, 7),
    ({1}, 2, 1, 3, 4, 5),
    ({1}, 2, 4, 3, 4, 10),
    ({1}, 1, 1, 2, 1, 10),
    ({1}, 2, 4, 9, 8, 6),
    ({1}, 2, 4, 7, 11, 15),
    ({1}, 2, 4, 6, 11, 1),
    ({1}, 2, 4, 7, 9, 2),
    ({1}, 1, 4, 6, 4, 3),
    ({1}, 2, 4, 1, 2, 3),
    ({1}, 2, 4, 8, 4, 13),
    ({1}, 2, 4, 4, 10, 12),
    ({1}, 1, 1, 3, 2, 5),
    ({1}, 1, 1, 10, 12, 10),
    ({1}, 2, 4, 2, 10, 3),
    (∅, 2, 4, 8, 12, 3),
    (∅, 2, 4, 6, 12, 7),
    (∅, 2, 4, 1, 4, 4),
    (∅, 2, 4, 9, 2, 7),
    (∅, 2, 4, 3, 1, 16),
    (∅, 2, 4, 10, 12, 1),
    (∅, 2, 4, 2, 12, 15),
    (∅, 2, 1, 1, 12, 13),
    (∅, 2, 4, 2, 2, 1),
    (∅, 2, 4, 1, 12, 18),
    (∅, 2, 4, 4, 8, 7),
    (∅, 2, 4, 8, 5, 15),
    (∅, 2, 4, 7, 12, 8),
    (∅, 2, 4, 7, 3, 14),
    (∅, 1, 1, 5, 3, 1),
    (∅, 2, 4, 10, 12, 3),
    (∅, 2, 4, 4, 11, 12),
    (∅, 2, 1, 4, 8, 4),
    (∅, 2, 4, 5, 5, 3),
    (∅, 2, 4, 10, 12, 5),
    (∅, 2, 4, 3, 12, 18),
    (∅, 2, 4, 6, 11, 12),
    (∅, 2, 4, 8, 1, 13),
    (∅, 2, 4, 4, 12, 17),
    (∅, 2, 4, 4, 7, 10),
    (∅, 2, 4, 10, 12, 7),
    (∅, 2, 4, 2, 12, 2),
    (∅, 2, 4, 9, 10, 6),
    (∅, 2, 4, 1, 1, 7),
    (∅, 2, 4, 7, 1, 16),
    (∅, 1, 1, 5, 1, 3),
    (∅, 2, 4, 3, 7, 13),
    (∅, 2, 4, 2, 1, 6),
    (∅, 2, 4, 9, 12, 10),
    (∅, 2, 4, 5, 1, 1),
    (∅, 1, 4, 10, 5, 5),
    (∅, 2, 4, 7, 3, 1),
    (∅, 2, 4, 5, 12, 18),
    (∅, 1, 1, 10, 9, 8),
    (∅, 1, 4, 5, 3, 12),
    (∅, 2, 4, 5, 10, 16),
    (∅, 2, 4, 7, 12, 16),
    (∅, 1, 4, 8, 2, 6),
    (∅, 1, 4, 1, 8, 8),
    (∅, 2, 4, 10, 12, 11),
    (∅, 2, 4, 6, 5, 8),
    (∅, 2, 4, 2, 7, 18),
    (∅, 2, 4, 3, 4, 12),
    (∅, 2, 4, 6, 8, 13),
    (∅, 2, 4, 3, 7, 17),
    (∅, 2, 4, 5, 9, 17),
    (∅, 2, 4, 7, 12, 18),
    (∅, 2, 4, 10, 12, 13),
    (∅, 2, 4, 4, 5, 14),
    (∅, 2, 4, 2, 10, 6),
    (∅, 2, 4, 6, 3, 8),
    (∅, 2, 4, 9, 12, 16),
    (∅, 2, 4, 4, 3, 12),
    (∅, 2, 4, 10, 12, 15),
    (∅, 2, 4, 5, 12, 5),
    (∅, 2, 4, 8, 8, 13),
    (∅, 2, 4, 2, 7, 3),
    (∅, 2, 4, 3, 3, 15),
    (∅, 2, 4, 9, 12, 18),
    (∅, 2, 4, 4, 3, 14),
    (∅, 2, 4, 10, 12, 17),
    (∅, 2, 4, 7, 2, 8),
    (∅, 2, 4, 5, 3, 13),
    (∅, 2, 4, 8, 12, 2),
    (∅, 2, 4, 2, 11, 11),
    (∅, 2, 4, 9, 12, 1),
    (∅, 2, 4, 4, 7, 3),
    (∅, 2, 4, 7, 10, 3),
    (∅, 2, 4, 3, 12, 13),
    (∅, 2, 4, 7, 5, 15),
    (∅, 2, 1, 7, 2, 7),
    (∅, 2, 1, 5, 3, 12),
    (∅, 2, 4, 10, 12, 2),
    (∅, 2, 1, 7, 8, 17),
    (∅, 2, 1, 7, 7, 16),
    (∅, 2, 4, 5, 2, 16),
    (∅, 2, 4, 6, 12, 10),
    (∅, 2, 4, 6, 7, 3),
    (∅, 2, 4, 1, 3, 6),
    (∅, 2, 4, 4, 12, 14),
    (∅, 2, 4, 5, 4, 1),
    (∅, 2, 4, 2, 12, 18),
    (∅, 2, 4, 2, 11, 17),
    (∅, 2, 4, 3, 12, 17),
    (∅, 2, 4, 5, 2, 18),
    (∅, 2, 4, 8, 2, 13),
    (∅, 2, 4, 6, 3, 18),
    (∅, 2, 4, 1, 8, 15),
    (∅, 2, 4, 5, 1, 17),
    (∅, 2, 4, 8, 10, 6),
    (∅, 2, 4, 1, 3, 8),
    (∅, 2, 4, 2, 4, 8),
    (∅, 2, 4, 10, 12, 6),
    (∅, 2, 4, 7, 2, 16),
    (∅, 2, 1, 8, 5, 15),
    (∅, 2, 4, 7, 1, 15),
    (∅, 2, 4, 6, 3, 1),
    (∅, 2, 4, 4, 12, 18),
    (∅, 2, 4, 10, 12, 8),
    (∅, 2, 4, 6, 5, 5),
    (∅, 2, 4, 6, 8, 10),
    (∅, 2, 4, 3, 11, 1),
    (∅, 2, 4, 1, 12, 6),
    (∅, 2, 4, 3, 2, 7),
    (∅, 1, 1, 9, 10, 11),
    (∅, 2, 4, 9, 11, 10),
    (∅, 2, 4, 10, 12, 10),
    (∅, 2, 4, 5, 8, 13),
    (∅, 2, 4, 2, 7, 17),
    (∅, 2, 4, 8, 12, 14),
    (∅, 2, 4, 8, 3, 1),
    (∅, 2, 4, 6, 12, 18),
    (∅, 2, 4, 1, 12, 8),
    (∅, 2, 4, 9, 7, 6),
    (∅, 2, 4, 8, 1, 18),
    (∅, 2, 4, 9, 11, 12),
    (∅, 1, 1, 8, 8, 12),
    (∅, 2, 4, 10, 12, 12),
    (∅, 1, 1, 3, 12, 8),
    (∅, 2, 4, 5, 2, 7),
    (∅, 2, 4, 8, 2, 2),
    (∅, 2, 4, 1, 12, 10),
    (∅, 2, 4, 8, 10, 14),
    (∅, 2, 4, 1, 3, 16),
    (∅, 2, 4, 1, 7, 3),
    (∅, 2, 4, 10, 12, 14),
    (∅, 2, 4, 7, 7, 12),
    (∅, 2, 4, 5, 12, 4),
    (∅, 1, 4, 4, 3, 18),
    (∅, 2, 1, 7, 8, 10),
    (∅, 2, 4, 8, 12, 18),
    (∅, 2, 4, 4, 5, 15),
    (∅, 1, 1, 4, 7, 2),
    (∅, 2, 4, 1, 12, 12),
    (∅, 2, 4, 9, 7, 10),
    (∅, 2, 4, 9, 11, 16),
    (∅, 2, 1, 4, 9, 18),
    (∅, 2, 4, 10, 12, 16),
    (∅, 1, 1, 5, 7, 1),
    (∅, 2, 4, 2, 12, 11),
    (∅, 2, 4, 7, 2, 7),
    (∅, 2, 4, 4, 5, 17),
    (∅, 2, 4, 10, 1, 1),
    (∅, 2, 4, 6, 12, 5),
    (∅, 2, 4, 3, 7, 3),
    (∅, 2, 4, 5, 10, 4),
    (∅, 2, 4, 1, 3, 1)]
  have excluded215 {n : ℕ} (hs : Squarefree n) (hcount : n.primeFactors.card = 215) :
      OeisA245211.a n ≠ n := by
    apply exclude_fixed_point (r := 215) hs hcount (by decide) (by decide)
    apply obstruction factors215 cert215
    · exact factor_primality.2
    · dsimp only [factors215]; decide
    · dsimp only [factors215]; decide
    · dsimp only [cert215, factors215, fixed, State]; decide +kernel
    · dsimp only [cert215, factors215, fixed, State]; decide +kernel
    · dsimp only [cert215, factors215, allowed, advance, State]; decide +kernel
  exact ⟨fun n => excluded145 (n := n), fun n => excluded215 (n := n)⟩

def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → 99 ≤ n.primeFactors.card → Odd n.primeFactors.card →
  (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
  (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
  n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 →
  n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 →
  n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 →
  n.primeFactors.card ≠ 295 → n.primeFactors.card ≠ 119 →
  5 ∣ n.primeFactors.card → n.primeFactors.card ≠ 145 → n.primeFactors.card ≠ 215 → OeisA245211.a n ≠ n

def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → 99 ≤ n.primeFactors.card → Odd n.primeFactors.card →
  (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
  (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
  n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 →
  n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 →
  n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 →
  n.primeFactors.card ≠ 295 → n.primeFactors.card ≠ 119 →
  ¬ 5 ∣ n.primeFactors.card → OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2.H2 := by
  intro h1 h2 n hs h99 ho hpp hw h115 h133 h161 h185 h187 h205 h295 h119
  by_cases h145 : n.primeFactors.card = 145
  · exact excluded_counts.1 n hs h145
  by_cases h215 : n.primeFactors.card = 215
  · exact excluded_counts.2 n hs h215
  by_cases h5 : 5 ∣ n.primeFactors.card
  · exact h1 n hs h99 ho hpp hw h115 h133 h161 h185 h187 h205 h295 h119 h5 h145 h215
  · exact h2 n hs h99 ho hpp hw h115 h133 h161 h185 h187 h205 h295 h119 h5

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2_H2_R1

import OMAStatements.S_oeis_a178811

namespace PairCert
open OMA.S_oeis_a178811

def mp (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e => if e = 0 then 1 else
    let b := mp p a k (e/2)
    (b*b*(if e%2 = 0 then 1 else a)) % p

lemma mp_spec (p a : ℕ) : ∀ k e, e < 2^k → ((mp p a k e : ℕ) : ZMod p) = (a : ZMod p)^e := by
  intro k
  induction k with
  | zero => intro e he; simp at he; simp [he,mp]
  | succ k ih =>
    intro e he
    rw [pow_succ] at he
    by_cases hz : e = 0
    · simp [hz, mp]
    simp only [mp, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, ih _ (by omega : e/2 < 2^k)]
    split_ifs with h
    · simp only [Nat.cast_one,mul_one, ← pow_add]
      congr 1; omega
    · simp only [← pow_add, ← pow_succ]
      congr 1; omega

lemma mem_of_dvd {q : ℕ} (hq : q.Prime) : ∀ l : List ℕ, (∀ r ∈ l, Nat.Prime r) → q ∣ l.prod → q ∈ l := by
  intro l
  induction l with
  | nil => simp [hq.not_dvd_one]
  | cons a l ih =>
    intro h hd
    rcases hq.dvd_mul.mp hd with hh|hh
    · simp [(Nat.prime_dvd_prime_iff_eq hq (h a (by simp))).mp hh]
    · exact List.mem_cons_of_mem _ (ih (fun r hr => h r (by simp [hr])) hh)

abbrev Row := ℕ × ℕ × List ℕ

def base : List ℕ := [2,3,5,7,11,13,17,19,23,29,41,43,53,59,97,151,197,229,283,1187,1663,1949,2281,3793,4003,6679,22129,23447,42509]

lemma base_prime : ∀ q ∈ base, Nat.Prime q := by norm_num [base, List.forall_mem_cons]

def known (q : ℕ) (rs : List Row) := rs.any (fun t => t.1 == q) || base.contains q

lemma known_prime {rs : List Row} (hs : ∀ r ∈ rs, Nat.Prime r.1) {q} (h : known q rs = true) : q.Prime := by
  simp only [known,Bool.or_eq_true,List.any_eq_true, beq_iff_eq,List.contains_iff_mem] at h
  rcases h with ⟨r,hr,rfl⟩ | h
  · exact hs _ hr
  · exact base_prime _ h

def ck (r : Row) (rs : List Row) : Bool :=
  let p := r.1
  let a := r.2.1
  let l := r.2.2
  let test := fun e => decide (((mp p a 96 e : ℕ) : ZMod p) = 1)
  decide (p < 2^96) && (l.prod == p-1) && test (p-1) &&
  l.all (fun q => (!test ((p-1)/q)) && known q rs)

lemma ck_sound {p a : ℕ} {l : List ℕ} {rs : List Row} (hs : ∀ r ∈ rs, Nat.Prime r.1) (hc : ck (p,a,l) rs = true) : p.Prime := by
  simp only [ck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  rcases hc with ⟨⟨⟨hp,hl⟩,ha⟩,hf⟩
  have hpr (q) (hq : q ∈ l) : Nat.Prime q := known_prime hs (hf q hq).2
  apply lucas_primality p (a : ZMod p)
  · rwa [mp_spec _ _ _ _ (by omega)] at ha
  · intro q hq hd
    have hne := (hf q (mem_of_dvd hq l hpr (hl ▸ hd))).1
    rw [mp_spec _ _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at hne
    exact hne

def checks : List Row → Bool
  | [] => true
  | r::rs => ck r rs && checks rs

lemma sound {rs : List Row} (h : checks rs = true) : ∀ r ∈ rs, Nat.Prime r.1 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rcases Bool.and_eq_true_iff.mp h with ⟨h1,h2⟩
    obtain ⟨p,a,l⟩ := r
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ck_sound (ih h2) h1
    · exact ih h2 t ht

def table : List Row :=
  [(6461369, 3, [2, 2, 2, 19, 42509]), (29366147657538184938924047, 5, [2, 14683073828769092469462023]),
    (14683073828769092469462023, 5, [2, 3947963, 1859575916589022297]), (3947963, 2, [2, 1187, 1663]),
    (1859575916589022297, 5, [2, 2, 2, 3, 7, 3, 3793, 972748419493]),
    (972748419493, 13, [2, 2, 3, 53, 29, 197, 267719]), (267719, 7, [2, 11, 43, 283]),
    (35872892507, 2, [2, 11, 11, 19, 1949, 4003]), (5281732523824487, 5, [2, 5012653, 526840031]),
    (5012653, 2, [2, 2, 3, 417721]), (417721, 11, [2, 2, 2, 3, 5, 59, 59]), (526840031, 7, [2, 5, 17, 3099059]),
    (3099059, 2, [2, 1549529]), (1549529, 3, [2, 2, 2, 29, 6679]),
    (8087241110442161, 6, [2, 2, 2, 2, 5, 19, 97, 54851065589]), (54851065589, 2, [2, 2, 11, 41, 30405247]),
    (30405247, 13, [2, 3, 229, 22129])]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma verified : checks table = true := by decide +kernel

def expF (p : ℕ) (l : List ℕ) : ℕ →₀ ℕ where
  support := l.toFinset
  toFun q := if q ∈ l then (if q = p then 3 else 2) else 0
  mem_support_toFun q := by simp; split_ifs <;> simp_all

abbrev x : ℕ := 28569693670014142666933344074976133130816324168738222309602885257413297230602254698682567

def L : List ℕ := [23,23447,6461369,29366147657538184938924047,2281,151]
def R : List ℕ := [2,35872892507,5281732523824487,8087241110442161,13,3]
def S : List ℕ := [2,3,5,7,11,13]
abbrev m : ℕ := 1803601800

lemma factors {p n : ℕ} {l : List ℕ} (h : l.all (fun q => known q table) = true) (he : (expF p l).prod (· ^ ·) = n) :
    n.factorization = expF p l := by
  have h' : ∀ r ∈ l, Nat.Prime r := fun r hr => known_prime (sound verified) (List.all_eq_true.mp h r hr)
  have hf := Nat.prod_pow_factorization_eq_self (f := expF p l) (by simpa [expF] using h')
  rwa [he] at hf

lemma sigEq {p n : ℕ} {l : List ℕ} (hf : n.factorization = expF p l) :
    sig n = (expF p l).support.val.map (expF p l) := by
  rw [sig, ← Nat.support_factorization, hf]

lemma smallFac : m.factorization = expF 2 S := by
  apply factors <;> decide

lemma mem_S {p : ℕ} (hp : p.Prime) (h : p ≤ 13) : p ∈ S := by
  interval_cases p <;> norm_num [S] at *

lemma primorials : IsProdPrimorials m := by
  refine ⟨by decide, ?_⟩
  intro p q hp hq hpq
  rw [smallFac]
  change (if q ∈ S then (if q = 2 then 3 else 2) else 0) ≤
    (if p ∈ S then (if p = 2 then 3 else 2) else 0)
  by_cases hqS : q ∈ S
  · have hq13 : q ≤ 13 := by
      simp [S] at hqS
      omega
    have hpS := mem_S hp (hpq.trans hq13)
    simp only [hqS, hpS, if_true]
    by_cases hq2 : q = 2
    · have hp2 : p = 2 := by have := hp.two_le; omega
      simp [hp2, hq2]
    · simp only [if_neg hq2]; split_ifs <;> decide
  · simp [hqS]

lemma powerful : IsPowerful m := by
  intro p hp hd
  have hm : m ≠ 0 := by decide
  have hpos := hp.factorization_pos_of_dvd hm hd
  rw [smallFac] at hpos
  change 0 < (if p ∈ S then (if p = 2 then 3 else 2) else 0) at hpos
  apply (hp.pow_dvd_iff_le_factorization hm).mpr
  rw [smallFac]
  change 2 ≤ (if p ∈ S then (if p = 2 then 3 else 2) else 0)
  split_ifs at * <;> omega
end PairCert

open PairCert OMA.S_oeis_a178811 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a178811.main) := by
  intro h
  have h1 := sigEq (factors (n := x) (p := 23) (l := L) (by decide) (by decide))
  have h2 := sigEq (factors (n := x+1) (p := 2) (l := R) (by decide) (by decide))
  have hm := sigEq smallFac
  apply h m primorials powerful x (by decide)
  constructor
  · rw [h1, hm]; decide
  · rw [h2, hm]; decide

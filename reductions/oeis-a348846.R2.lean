import OMAStatements.S_oeis_a348846
import Mathlib

namespace OMA.R_oeis_a348846_R2

open OMA.S_oeis_a348846

private theorem gpf_le (n : ℕ) : greatestPrimeFactor n ≤ max 1 n := by
  apply max_le (le_max_left ..)
  exact Finset.sup_le fun p hp => (Nat.le_of_mem_primeFactors hp).trans (le_max_right ..)

private theorem gpf_mem {n : ℕ} (hn : 1 < n) : greatestPrimeFactor n ∈ n.primeFactors := by
  obtain ⟨r, prime, dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have nonempty : n.primeFactors.Nonempty := ⟨r, Nat.mem_primeFactors.mpr ⟨prime, dvd, by omega⟩⟩
  obtain ⟨q, hq, eq⟩ := Finset.sup_mem_of_nonempty (f := id) nonempty
  have qp := Nat.prime_of_mem_primeFactors hq
  have form : greatestPrimeFactor n = q := by
    unfold greatestPrimeFactor
    rw [← eq]
    exact max_eq_right qp.one_le
  rw [form]
  exact hq

private theorem gpf_dvd (n : ℕ) : greatestPrimeFactor n ∣ n := by
  by_cases h : 1 < n
  · exact (Nat.mem_primeFactors.mp (gpf_mem h)).2.1
  · interval_cases n <;> simp [greatestPrimeFactor]

private theorem gpf_upper {p n : ℕ} (hp : p.Prime) (d : p ∣ n) (hn : n ≠ 0) :
    p ≤ greatestPrimeFactor n :=
  (Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, d, hn⟩)).trans (le_max_right ..)

private theorem gpf_prime (p : ℕ) (hp : p.Prime) : greatestPrimeFactor p = p := by
  simp [greatestPrimeFactor, hp.primeFactors, hp.one_le]

private theorem gpf_mul {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (small : ∀ q, q.Prime → q ∣ t → q ≤ p) : greatestPrimeFactor (p * t) = p := by
  have positive : 0 < p * t := Nat.mul_pos hp.pos ht
  refine le_antisymm (max_le hp.one_le (Finset.sup_le ?_))
    (gpf_upper hp (dvd_mul_right p t) positive.ne')
  intro q hq
  obtain ⟨qp, qd, _⟩ := Nat.mem_primeFactors.mp hq
  rcases qp.dvd_mul.mp qd with left | right
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq qp hp).mp left)
  · exact small q qp right

private theorem value_at_update (table : ℕ → Option ℕ) (i v : ℕ) :
    value (Function.update table i (some v)) i = v := by simp [value]

private theorem value_at_other (table : ℕ → Option ℕ) {i n : ℕ} (v : ℕ) (hne : n ≠ i) :
    value (Function.update table i (some v)) n = value table n := by
  simp [value, Function.update_of_ne hne]

private theorem preserves_divisors (table : ℕ → Option ℕ) (i : ℕ)
    (valid : ∀ n, value table n ∣ n) : ∀ n, value (process table i) n ∣ n := by
  intro n
  let recd := Function.update table i (some (value table i))
  have record_map (m : ℕ) : value recd m = value table m := by
    by_cases h : m = i
    · subst m
      exact value_at_update table i (value table i)
    · exact value_at_other table (value table i) h
  let target := chosenIndex recd i (value table i)
  let k := value recd target
  change value (Function.update recd target (some (k / greatestPrimeFactor k))) n ∣ n
  by_cases h : n = target
  · subst n
    rw [value_at_update]
    exact (Nat.div_dvd_of_dvd (gpf_dvd k)).trans (by simpa only [k, record_map] using valid target)
  · rw [value_at_other _ _ h, record_map]
    exact valid n

private theorem table_divides (i n : ℕ) : value (before i) n ∣ n := by
  induction i generalizing n with
  | zero => simp [before, value]
  | succ i ih =>
    by_cases hi : 2 ≤ i
    · simpa only [before, if_pos hi] using
        preserves_divisors (before i) i ih n
    · simpa [before, hi] using ih n

private theorem a_dvd (i : ℕ) : a i ∣ i := table_divides i i

private theorem from_sInf {S : Set ℕ} {n : ℕ} (positive : 0 < n) (h : sInf S = n) : n ∈ S := by
  by_cases existsElem : S.Nonempty
  · exact h ▸ Nat.sInf_mem existsElem
  · rw [Set.not_nonempty_iff_eq_empty.mp existsElem, Nat.sInf_empty] at h
    omega

private theorem odd_prime_does_not_divide_two {p : ℕ} (hp : p.Prime) (pOdd : p % 2 = 1) :
    ¬ p ∣ 2 := by
  intro divide
  have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp divide
  omega

private theorem tagged_hit {table : ℕ → Option ℕ} {i k n p : ℕ} (hp : p.Prime)
    (pOdd : p % 2 = 1) (hn : 1 < n) (tag : greatestPrimeFactor n = p) (dvd : k ∣ i)
    (hit : chosenIndex table i k = n) : i = p ∨ greatestPrimeFactor k = p := by
  classical
  have pDiv : p ∣ n := tag ▸ gpf_dvd n
  have noTwo := odd_prime_does_not_divide_two hp pOdd
  unfold chosenIndex at hit
  split at hit
  · rename_i ip
    have pDivK : p ∣ k := (hp.dvd_mul.mp (hit ▸ pDiv)).resolve_left noTwo
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp ip).mp (pDivK.trans dvd)).symm
  · split at hit
    · have member := from_sInf (by omega : 0 < n) hit
      rcases member.2.1 with ⟨e, he⟩
      exact (noTwo (hp.dvd_of_dvd_pow (he ▸ pDiv))).elim
    · have member := from_sInf (by omega : 0 < n) hit
      have lower : p ≤ greatestPrimeFactor k := tag ▸ member.2.2.1
      have bigK : 1 < k := by
        have := hp.one_lt
        have := gpf_le k
        omega
      have primeK := Nat.prime_of_mem_primeFactors (gpf_mem bigK)
      have upper := gpf_upper primeK member.2.1 (by omega : n ≠ 0)
      exact Or.inr (le_antisymm (tag ▸ upper) lower)

/-- All positions before the last one are consecutive multiples of p. -/
private def rowIndex (p count last rank : ℕ) : ℕ :=
  p * (if rank = count then last else rank)

private theorem row_regular {p count last rank : ℕ} (h : rank < count) :
    rowIndex p count last rank = p * rank := by simp [rowIndex, h.ne]

private theorem row_final (p count last : ℕ) : rowIndex p count last count = p * last := by
  simp [rowIndex]

private theorem row_strict {p count last x y : ℕ} (hp : 0 < p) (lastRank : count ≤ last)
    (xy : x < y) (yBound : y ≤ count) : rowIndex p count last x < rowIndex p count last y := by
  rw [row_regular (xy.trans_le yBound)]
  by_cases endRow : y = count
  · subst y
    rw [row_final]
    exact Nat.mul_lt_mul_of_pos_left (xy.trans_le lastRank) hp
  · rw [row_regular (lt_of_le_of_ne yBound endRow)]
    exact Nat.mul_lt_mul_of_pos_left xy hp

private theorem row_inj {p count last x y : ℕ} (hp : 0 < p) (endRank : count ≤ last)
    (hx : x ≤ count) (hy : y ≤ count) (eq : rowIndex p count last x = rowIndex p count last y) :
    x = y := by
  rcases lt_trichotomy x y with less | equal | greater
  · exact ((row_strict hp endRank less hy).ne eq).elim
  · exact equal
  · exact ((row_strict hp endRank greater hx).ne eq.symm).elim

private theorem row_le {p count last x y : ℕ} (hp : 0 < p) (endRank : count ≤ last)
    (xy : x ≤ y) (hy : y ≤ count) : rowIndex p count last x ≤ rowIndex p count last y := by
  rcases lt_or_eq_of_le xy with h | rfl
  · exact (row_strict hp endRank h hy).le
  · rfl

/-- An even-ranked entry is reduced at the preceding stage. An odd-ranked
entry holds its original value and is recorded at its own stage. -/
private def rowStatus (p count last time rank : ℕ) : Option ℕ :=
  if rank % 2 = 0 then
    if rowIndex p count last (rank - 1) < time then some rank else none
  else if rowIndex p count last rank < time then some (rowIndex p count last rank) else none

private theorem ordinary_selects {table : ℕ → Option ℕ} {i k p n : ℕ}
    (notPrime : ¬ i.Prime) (notPower : ¬ ∃ e : ℕ, k = 2 ^ e)
    (tag : greatestPrimeFactor k = p) (above : k < n) (dvd : p ∣ n)
    (upper : greatestPrimeFactor n ≤ p) (empty : table n = none)
    (minimal : ∀ m, k < m → p ∣ m → greatestPrimeFactor m ≤ p → table m = none → n ≤ m) :
    chosenIndex table i k = n := by
  classical
  unfold chosenIndex
  rw [if_neg notPrime, if_neg notPower]
  simp only [tag]
  let S : Set ℕ := {m | k < m ∧ p ∣ m ∧ greatestPrimeFactor m ≤ p ∧ table m = none}
  change sInf S = n
  have member : n ∈ S := ⟨above, dvd, upper, empty⟩
  have first : sInf S ∈ S := Nat.sInf_mem ⟨n, member⟩
  exact le_antisymm (Nat.sInf_le member) (minimal _ first.1 first.2.1 first.2.2.1 first.2.2.2)

private theorem earlier_pair_targets {p count last i j : ℕ}
    (hp : p.Prime) (pOdd : p % 2 = 1) (_countBig : 3 ≤ count) (countOdd : count % 2 = 1)
    (endRank : count ≤ last) (hj : 1 ≤ j) (inside : j < count) (oddRank : j % 2 = 1)
    (stage : i = rowIndex p count last j)
    (selected : value (before i) i = i)
    (available : before i (rowIndex p count last (j + 1)) = none)
    (tags : ∀ t, 1 ≤ t → t ≤ count → greatestPrimeFactor (rowIndex p count last t) = p)
    (cover : ∀ n, 1 < n → n < p * last → greatestPrimeFactor n = p →
      ∃ t, 1 ≤ t ∧ t < count ∧ rowIndex p count last t = n) :
    chosenIndex (Function.update (before i) i (some (value (before i) i)))
      i (value (before i) i) = rowIndex p count last (j + 1) := by
  classical
  have nextInside : j + 1 < count := by omega
  have nextAbove : i < rowIndex p count last (j + 1) := by
    rw [stage]
    exact row_strict hp.pos endRank (by omega) (by omega)
  by_cases first : j = 1
  · subst j
    rw [row_regular (by omega : 1 < count), mul_one] at stage
    subst i
    simp [chosenIndex, hp, selected, row_regular (by omega : 1 + 1 < count), Nat.mul_comm]
  have notPrime : ¬ i.Prime := by
    rw [stage, row_regular inside]
    intro hi
    have eq := (Nat.prime_dvd_prime_iff_eq hp hi).mp (dvd_mul_right p j)
    have hmul : p * 1 < p * j := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
    omega
  have nDiv : p ∣ i := by rw [stage, row_regular inside]; exact dvd_mul_right p j
  have notPower : ¬ ∃ e : ℕ, i = 2 ^ e := by
    rintro ⟨e, he⟩
    exact odd_prime_does_not_divide_two hp pOdd (hp.dvd_of_dvd_pow (he ▸ nDiv))
  rw [selected]
  apply ordinary_selects notPrime notPower (stage ▸ tags j hj inside.le) nextAbove
  · rw [row_regular nextInside]
    exact dvd_mul_right p (j+1)
  · exact (tags (j+1) (by omega) nextInside.le).le
  · rw [Function.update_of_ne nextAbove.ne', available]
  · intro m mn md mq _
    have pos : 1 < m := by
      have sym := Nat.mul_le_mul_left p hj
      rw [mul_one] at sym
      have iEq := stage.trans (row_regular inside)
      omega
    by_contra! lack
    have mBound : m < p * last := lack.trans_le
      ((row_le hp.pos endRank nextInside.le le_rfl).trans_eq (row_final p count last))
    have mTag := le_antisymm mq (gpf_upper hp md (by omega))
    obtain ⟨t, ht, tInside, tAt⟩ := cover m pos mBound mTag
    have ltT : j < t := by
      by_contra! op
      have := row_le hp.pos endRank op inside.le
      omega
    have ltNext : t < j + 1 := by
      by_contra! op
      have := row_le hp.pos endRank op tInside.le
      omega
    omega

private theorem complete_row {p count last : ℕ} (hp : p.Prime) (pOdd : p % 2 = 1)
    (countBig : 3 ≤ count) (countOdd : count % 2 = 1) (endRank : count ≤ last)
    (tags : ∀ t, 1 ≤ t → t ≤ count → greatestPrimeFactor (rowIndex p count last t) = p)
    (cover : ∀ n, 1 < n → n < p * last → greatestPrimeFactor n = p →
      ∃ t, 1 ≤ t ∧ t < count ∧ rowIndex p count last t = n)
    (origin : ∀ i, 2 ≤ i → i < p * last → greatestPrimeFactor (a i) = p →
      greatestPrimeFactor i = p)
    (evenFree : ∀ t, 1 ≤ t → t < count → t % 2 = 0 → ¬ p ∣ t) :
    ∀ i, i ≤ p * last → ∀ t, 1 ≤ t → t ≤ count →
      before i (rowIndex p count last t) = rowStatus p count last i t := by
  classical
  have first : rowIndex p count last 1 = p := by
    rw [row_regular (by omega : 1 < count), mul_one]
  have lower {r : ℕ} (hr : 1 ≤ r) (rc : r ≤ count) : 2 ≤ rowIndex p count last r := by
    have ge := row_le hp.pos endRank hr rc
    change rowIndex p count last 1 ≤ rowIndex p count last r at ge
    rw [first] at ge
    exact hp.two_le.trans ge
  have start_empty {time t : ℕ} (small : time ≤ 2) (ht : 1 ≤ t) (tc : t ≤ count) :
      rowStatus p count last time t = none := by
    by_cases e : t % 2 = 0
    · have prev := lower (r := t-1) (by omega) (by omega)
      simp [rowStatus, e, show ¬ rowIndex p count last (t-1) < time by omega]
    · have here := lower ht tc
      simp [rowStatus, e, show ¬ rowIndex p count last t < time by omega]
  intro i
  induction i with
  | zero =>
    intro _ t ht tc
    exact (start_empty (by omega) ht tc).symm
  | succ i ih =>
    intro ib t ht tc
    have ib' : i < p * last := by omega
    have old (j : ℕ) (hj : 1 ≤ j) (jc : j ≤ count) :
        before i (rowIndex p count last j) = rowStatus p count last i j :=
      ih ib'.le j hj jc
    by_cases inactive : ¬ 2 ≤ i
    · rw [before, if_neg inactive, old t ht tc, start_empty (by omega) ht tc,
        start_empty (by omega) ht tc]
    have active : 2 ≤ i := by omega
    let k := value (before i) i
    let recorded := Function.update (before i) i (some k)
    let target := chosenIndex recorded i k
    have at_own (j : ℕ) (hj : 1 ≤ j) (jc : j ≤ count) (atStage : i = rowIndex p count last j) :
        k = if j % 2 = 0 then j else rowIndex p count last j := by
      change value (before i) i = _
      have current := congrArg (value (before i)) atStage
      rw [current, value, old j hj jc]
      by_cases parity : j % 2 = 0
      · have prev : rowIndex p count last (j-1) < i := by
          rw [atStage]
          exact row_strict hp.pos endRank (by omega) jc
        simp [rowStatus, parity, prev]
      · simp [rowStatus, parity, atStage]
    have selects (j : ℕ) (hj : 1 ≤ j) (jc : j < count) (oddJ : j % 2 = 1)
        (atStage : i = rowIndex p count last j) : target = rowIndex p count last (j+1) := by
      have available : before i (rowIndex p count last (j+1)) = none := by
        rw [old (j+1) (by omega) (by omega)]
        rw [rowStatus, if_pos (show (j+1)%2 = 0 by omega), show j + 1 - 1 = j by omega, ← atStage]
        simp
      have ki : k = i := by
        rw [at_own j hj jc.le atStage, if_neg (by omega), ← atStage]
      exact earlier_pair_targets hp pOdd countBig countOdd endRank hj jc oddJ atStage ki available tags cover
    have hit_rule (j : ℕ) (hj : 1 ≤ j) (jc : j ≤ count) :
        target = rowIndex p count last j ↔ ∃ r, 1 ≤ r ∧ r < count ∧ r % 2 = 1 ∧ i = rowIndex p count last r ∧ j = r+1 := by
      constructor
      · intro hit
        have targetLarge : 1 < rowIndex p count last j := lower hj jc
        have why := tagged_hit hp pOdd targetLarge (tags j hj jc) (a_dvd i) hit
        obtain ⟨r, hr, rc, atStage⟩ : ∃ r, 1 ≤ r ∧ r < count ∧ i = rowIndex p count last r := by
          rcases why with stage1 | group
          · exact ⟨1, by omega, by omega, stage1.trans first.symm⟩
          · obtain ⟨r, hr, rc, whereAt⟩ := cover i (by omega) ib' (origin i active ib' group)
            exact ⟨r, hr, rc, whereAt.symm⟩
        have oddR : r % 2 = 1 := by
          by_contra! hEven
          have e : r % 2 = 0 := by omega
          rcases why with stage1 | group
          · have eq : rowIndex p count last r = rowIndex p count last 1 := atStage.symm.trans (stage1.trans first.symm)
            have rOne := row_inj hp.pos endRank rc.le (by omega : 1 ≤ count) eq
            omega
          · have keq : k = r := by simp [at_own r hr rc.le atStage, e]
            have tagR : greatestPrimeFactor r = p := keq ▸ group
            exact (evenFree r hr rc e) (tagR ▸ gpf_dvd r)
        have same := hit.symm.trans (selects r hr rc oddR atStage)
        exact ⟨r, hr, rc, oddR, atStage, row_inj hp.pos endRank jc (by omega) same⟩
      · rintro ⟨r, hr, rc, oddR, atStage, rfl⟩
        exact selects r hr rc oddR atStage
    rw [before, if_pos active]
    change Function.update recorded target
      (some (value recorded target / greatestPrimeFactor (value recorded target))) (rowIndex p count last t) = _
    by_cases parity : t % 2 = 0
    · have prevPos : 1 ≤ t-1 := by omega
      have prevLt : t-1 < count := by omega
      have prevOdd : (t-1)%2 = 1 := by omega
      have order : rowIndex p count last (t-1) < rowIndex p count last t :=
        row_strict hp.pos endRank (by omega) tc
      by_cases hit : target = rowIndex p count last t
      · obtain ⟨r, hr, rc, oddR, atStage, tEq⟩ := (hit_rule t ht tc).mp hit
        have prevEq : t-1 = r := by omega
        have now : rowIndex p count last (t-1) = i := by rw [prevEq, ← atStage]
        have recdEmpty : recorded (rowIndex p count last t) = none := by
          change Function.update (before i) i (some k) (rowIndex p count last t) = none
          rw [Function.update_of_ne (ne_of_gt (show i < rowIndex p count last t by omega)), old t ht tc]
          simp [rowStatus, parity, now]
        have valueKnown : value recorded (rowIndex p count last t) = rowIndex p count last t := by simp [value, recdEmpty]
        have tInside : t < count := by omega
        rw [hit, Function.update_self, valueKnown, tags t ht tc]
        rw [row_regular tInside, Nat.mul_div_cancel_left _ hp.pos]
        simp [rowStatus, parity, now]
      · have notPrev : i ≠ rowIndex p count last (t-1) := by
          intro h
          exact hit ((hit_rule t ht tc).mpr ⟨t-1, prevPos, prevLt, prevOdd, h, by omega⟩)
        rw [Function.update_of_ne (Ne.symm hit)]
        have unchanged : recorded (rowIndex p count last t) = before i (rowIndex p count last t) := by
          change Function.update (before i) i (some k) (rowIndex p count last t) = before i (rowIndex p count last t)
          by_cases own : rowIndex p count last t = i
          · have self : Function.update (before i) i (some k) (rowIndex p count last t) = some k := by
              rw [own, Function.update_self]
            rw [self, old t ht tc]
            have prevBefore : rowIndex p count last (t-1) < i := by omega
            simp [rowStatus, parity, prevBefore, at_own t ht tc own.symm]
          · exact Function.update_of_ne own _ _
        rw [unchanged, old t ht tc]
        simp [rowStatus, parity, show (rowIndex p count last (t-1) < i + 1) ↔ rowIndex p count last (t-1) < i by omega]
    · have notTarget : target ≠ rowIndex p count last t := by
        intro h
        obtain ⟨r, _, _, oddR, _, eq⟩ := (hit_rule t ht tc).mp h
        omega
      rw [Function.update_of_ne notTarget.symm]
      change Function.update (before i) i (some k) (rowIndex p count last t) = _
      by_cases own : rowIndex p count last t = i
      · rw [own, Function.update_self, at_own t ht tc own.symm]
        simp [rowStatus, parity, own]
      · rw [Function.update_of_ne own, old t ht tc]
        simp [rowStatus, parity, show (rowIndex p count last t < i+1) ↔ rowIndex p count last t < i by omega]



private theorem no_small_even_multiple {p t : ℕ} (pOdd : p % 2 = 1)
    (ht : 1 ≤ t) (upper : t < 2*p) (evenT : t%2 = 0) : ¬ p ∣ t := by
  rintro ⟨m, hm⟩
  have mPos : 0 < m := by
    by_contra! eq
    obtain rfl : m = 0 := by omega
    simp at hm
    omega
  have posP : 0 < p := by omega
  have mSmall : m < 2 := by
    by_contra! tooBig
    have v := Nat.mul_le_mul_left p tooBig
    omega
  have one : m = 1 := by omega
  rw [one, mul_one] at hm
  omega

private theorem two_prime_divisors {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (different : p ≠ q) (dp : p ∣ n) (dq : q ∣ n) : p*q ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).mpr different) dp dq

private theorem ordinal_inhabits_bound {p count last t : ℕ} (pPos : 0 < p)
    (endRank : count ≤ last) (tBound : t ≤ count) : rowIndex p count last t ≤ p * last :=
  (row_le pPos endRank tBound le_rfl).trans_eq (row_final p count last)

private theorem fixed_on_odd_rank {p count last t : ℕ} (pPos : 0 < p)
    (endRank : count ≤ last) (positive : 1 ≤ t) (tBound : t ≤ count) (oddRank : t % 2 = 1)
    (state : ∀ i, i ≤ p*last → ∀ j, 1 ≤ j → j ≤ count →
      before i (rowIndex p count last j) = rowStatus p count last i j) :
    a (rowIndex p count last t) = rowIndex p count last t := by
  have beforeSelf := state _ (ordinal_inhabits_bound pPos endRank tBound) t positive tBound
  simp [a, value, beforeSelf, rowStatus, show t%2 ≠ 0 by omega]

/-- Up to p², all the odd multiples of p survive to their stages. -/
private theorem odd_multiples_below_square {p t : ℕ} (hp : p.Prime) (pOdd : p%2 = 1)
    (positive : 1 ≤ t) (tBound : t ≤ p) (oddRank : t%2 = 1) : a (p*t) = p*t := by
  have pBig : 3 ≤ p := by have := hp.two_le; omega
  have tags (j : ℕ) (hj : 1 ≤ j) (jc : j ≤ p) :
      greatestPrimeFactor (rowIndex p p p j) = p := by
    have index : rowIndex p p p j = p*j := by
      unfold rowIndex
      split <;> simp_all
    rw [index]
    refine gpf_mul hp hj (fun q qp d => ?_)
    exact (Nat.le_of_dvd hj d).trans jc
  have cover (n : ℕ) (nPos : 1 < n) (bound : n < p*p) (tag : greatestPrimeFactor n = p) :
      ∃ j, 1 ≤ j ∧ j < p ∧ rowIndex p p p j = n := by
    obtain ⟨j, hj⟩ : p ∣ n := tag ▸ gpf_dvd n
    have pos : 1 ≤ j := by
      by_contra! h
      have z : j = 0 := by omega
      simp [z] at hj
      omega
    have jc : j < p := by
      by_contra! h
      have v := Nat.mul_le_mul_left p h
      omega
    exact ⟨j, pos, jc, (row_regular jc).trans hj.symm⟩
  have origin (i : ℕ) (iPos : 2 ≤ i) (bound : i < p*p)
      (tag : greatestPrimeFactor (a i) = p) : greatestPrimeFactor i = p := by
    have di : p ∣ i := (tag ▸ gpf_dvd (a i)).trans (a_dvd i)
    apply le_antisymm _ (gpf_upper hp di (by omega))
    by_contra! large
    have qPrime := Nat.prime_of_mem_primeFactors (gpf_mem (show 1 < i by omega))
    have d := two_prime_divisors hp qPrime large.ne di (gpf_dvd i)
    have dBound := Nat.le_of_dvd (by omega : 0 < i) d
    have cmp := Nat.mul_le_mul_left p large.le
    omega
  have state := complete_row hp pOdd pBig pOdd le_rfl tags cover origin
    (fun j hj jc e => no_small_even_multiple pOdd hj (by omega) e)
  have fixed := fixed_on_odd_rank hp.pos (show p ≤ p from le_rfl) positive tBound oddRank state
  by_cases terminal : t = p
  · simpa [rowIndex, terminal] using fixed
  · simpa [rowIndex, terminal] using fixed

private theorem two_or_more_multiple {d n : ℕ} (_hd : 0 < d) (hn : 0 < n) (dvd : d ∣ n)
    (bound : n < d*2) : n = d := by
  obtain ⟨k, hk⟩ := dvd
  have kPos : 0 < k := by
    by_contra! h
    have eq : k = 0 := by omega
    simp [eq] at hk
    omega
  have kSmall : k < 2 := by
    by_contra! h
    have cmp := Nat.mul_le_mul_left d h
    omega
  have kOne : k = 1 := by omega
  simpa [kOne] using hk

private theorem gpf_extend {p t : ℕ} (hp : p.Prime) (positive : 1 ≤ t) (bound : t ≤ 2*p)
    (largeComposite : p < t → ¬ t.Prime) : greatestPrimeFactor (p*t) = p := by
  refine gpf_mul hp positive (fun q qp d => ?_)
  by_contra! h
  have qBig : t < q*2 := by omega
  have equal := two_or_more_multiple qp.pos positive d qBig
  exact largeComposite (equal ▸ h) (equal.symm ▸ qp)

private theorem large_even_composite {n : ℕ} (large : 3 ≤ n) (evenN : n%2 = 0) :
    ¬ n.Prime := by
  intro h
  have := h.eq_two_or_odd
  omega

/-- The first surviving entry above p² occurs at this multiplier. -/
private noncomputable def endpoint (p : ℕ) : ℕ := by
  classical
  exact if (p+2).Prime then p+3 else p+2

private theorem endpoint_bounds {p : ℕ} (hp : 3 ≤ p) :
    p+2 ≤ endpoint p ∧ endpoint p ≤ 2*p := by
  classical
  unfold endpoint
  split <;> omega

private theorem endpoint_composite {p : ℕ} (pOdd : p%2 = 1) (hp : 3 ≤ p) :
    ¬ (endpoint p).Prime := by
  classical
  unfold endpoint
  split
  · exact large_even_composite (by omega) (by omega)
  · assumption

private theorem sharp_lower_witness {p : ℕ} (hp : p.Prime) (pOdd : p%2 = 1) :
    IsLeast {n | n ∈ fixedPoints p ∧ p^2 < n} (p * endpoint p) := by
  classical
  have pBig : 3 ≤ p := by have := hp.two_le; omega
  let last := endpoint p
  have finish := endpoint_bounds pBig
  have low : p+2 ≤ last := finish.1
  have high : last ≤ 2*p := finish.2
  have tags (j : ℕ) (hj : 1 ≤ j) (jc : j ≤ p+2) :
      greatestPrimeFactor (rowIndex p (p+2) last j) = p := by
    by_cases final : j = p+2
    · subst j
      rw [row_final]
      exact gpf_extend hp (by omega) high (fun _ => endpoint_composite pOdd pBig)
    · have regular : j < p+2 := by omega
      rw [row_regular regular]
      apply gpf_extend hp hj (by omega)
      intro high
      have eq : j = p+1 := by omega
      exact large_even_composite (by omega) (by omega)
  have cover (n : ℕ) (nPos : 1 < n) (bound : n < p*last) (tag : greatestPrimeFactor n = p) :
      ∃ j, 1 ≤ j ∧ j < p+2 ∧ rowIndex p (p+2) last j = n := by
    obtain ⟨j, hj⟩ : p ∣ n := tag ▸ gpf_dvd n
    have pos : 1 ≤ j := by
      by_contra! h
      have z : j = 0 := by omega
      simp [z] at hj
      omega
    have below : j < last := by
      by_contra! h
      have v := Nat.mul_le_mul_left p h
      omega
    have regular : j < p+2 := by
      by_contra! h
      have casePrime : (p+2).Prime := by
        by_contra notP
        have lastEq : last = p+2 := by simp [last, endpoint, notP]
        omega
      have lastEq : last = p+3 := by simp [last, endpoint, casePrime]
      have eq : j = p+2 := by omega
      have div : p+2 ∣ n := by rw [hj, eq]; exact dvd_mul_left (p+2) p
      have upper := gpf_upper casePrime div (by omega)
      omega
    exact ⟨j, pos, regular, (row_regular regular).trans hj.symm⟩
  have origin (i : ℕ) (iPos : 2 ≤ i) (bound : i < p*last)
      (tag : greatestPrimeFactor (a i) = p) : greatestPrimeFactor i = p := by
    have di : p ∣ i := (tag ▸ gpf_dvd (a i)).trans (a_dvd i)
    apply le_antisymm _ (gpf_upper hp di (by omega))
    by_contra! large
    let q := greatestPrimeFactor i
    have qPrime : q.Prime := Nat.prime_of_mem_primeFactors (gpf_mem (show 1 < i by omega))
    have pq : p < q := large
    have d := two_prime_divisors hp qPrime pq.ne di (gpf_dvd i)
    have short : i < (p*q)*2 := calc
      _ < p*last := bound
      _ ≤ p*(2*p) := Nat.mul_le_mul_left p high
      _ ≤ p*(2*q) := Nat.mul_le_mul_left p (by omega)
      _ = (p*q)*2 := by ring
    have eq := two_or_more_multiple (Nat.mul_pos hp.pos qPrime.pos) (by omega) d short
    have qOdd : q%2 = 1 := qPrime.eq_two_or_odd.resolve_left (by omega)
    have unchanged : a i = i := by
      rw [eq, mul_comm p q]
      exact odd_multiples_below_square qPrime qOdd hp.one_le pq.le pOdd
    rw [unchanged] at tag
    exact pq.ne tag.symm
  have state := complete_row hp pOdd (show 3 ≤ p+2 by omega) (show (p+2)%2=1 by omega) low
    tags cover origin (fun j hj jc e => no_small_even_multiple pOdd hj (by omega) e)
  have fixed := fixed_on_odd_rank hp.pos low (show 1 ≤ p+2 by omega) le_rfl
    (show (p+2)%2=1 by omega) state
  rw [row_final] at fixed
  constructor
  · refine ⟨⟨fixed, gpf_extend hp (by omega) high (fun _ => endpoint_composite pOdd pBig)⟩, ?_⟩
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  · intro n hn
    obtain ⟨⟨survives, tag⟩, above⟩ := hn
    change p * last ≤ n
    by_contra! smaller
    have nPos : 1 < n := by
      have p2 : 3 ≤ p*p := by nlinarith
      rw [pow_two] at above
      omega
    obtain ⟨j, hj, jc, atRank⟩ := cover n nPos smaller tag
    have nEq : n = p*j := atRank.symm.trans (row_regular jc)
    have jBig : p<j := by
      by_contra! smallJ
      have cmp := Nat.mul_le_mul_left p smallJ
      rw [pow_two] at above
      omega
    have next : j=p+1 := by omega
    have evenJ : j%2=0 := by omega
    have earlier : rowIndex p (p+2) last (j-1) < n := by
      rw [← atRank]
      exact row_strict hp.pos low (by omega) jc.le
    have table := state n smaller.le j hj jc.le
    rw [rowStatus, if_pos evenJ, if_pos earlier, atRank] at table
    have reduced : a n = j := by simp [a, value, table]
    have jLt : j < n := by rw [nEq]; nlinarith
    exact jLt.ne (reduced.symm.trans survives)

/-- Upper bound for the class whose next odd multiplier is prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p → (p+2).Prime →
  ∀ n ∈ fixedPoints p, n ≤ p^3

/-- Upper bound for the class whose next odd multiplier is composite. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → ¬ (p+2).Prime →
  ∀ n ∈ fixedPoints p, n ≤ p^3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348846.main := by
  intro twins others p hp pOdd
  have parity : p%2 = 1 := Nat.odd_iff.mp pOdd
  obtain ⟨member, above⟩ := (sharp_lower_witness hp parity).1
  have upper : ∀ n ∈ fixedPoints p, n ≤ p^3 := by
    by_cases h : (p+2).Prime
    · exact twins p hp pOdd h
    · exact others p hp pOdd h
  have subset : fixedPoints p ⊆ Set.Iic (p^3) := fun n hn => upper n hn
  have finite := (Set.finite_Iic (p^3)).subset subset
  obtain ⟨m, greatest⟩ := (show BddAbove (fixedPoints p) from ⟨p^3, subset⟩).exists_isGreatest_of_nonempty ⟨_, member⟩
  exact ⟨finite, m, greatest, above.trans_le (greatest.2 member), upper m greatest.1⟩


end OMA.R_oeis_a348846_R2


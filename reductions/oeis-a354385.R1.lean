import OMAStatements.S_oeis_a354385

-- Reduction of OEIS A354385. Credit: @minimumnz
namespace OMA.R_oeis_a354385_R1
open OMA.S_oeis_a354385

private lemma balance {x y : ℕ} (hx : 0 < x) :
    (x * y ≤ 2 * x ^ 2 ∧ x ^ 2 < 2 * (x * y)) ↔ (y ≤ 2 * x ∧ x < 2 * y) := by
  rw [show 2 * x ^ 2 = x * (2 * x) by ring, show x ^ 2 = x * x by ring,
    show 2 * (x * y) = x * (2 * y) by ring]
  exact and_congr (Nat.mul_le_mul_left_iff hx) (mul_lt_mul_iff_right₀ hx)

-- Middle divisors differ by a factor strictly smaller than two. Consequently
-- at most one power of p above each divisor of s can contribute to the count.
theorem cofactor_bound {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (e : ℕ) :
    midCount (p ^ e * s) ≤ s.divisors.card := by
  classical
  let n := p ^ e * s
  let D := n.divisors.filter (fun d => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n)
  have decomp (d : ℕ) (hd : d ∈ D) : ∃ u ∈ s.divisors, ∃ j, d = p ^ j * u := by
    obtain ⟨x,u,hx,hu,eq⟩ := exists_dvd_and_dvd_of_dvd_mul
      ((Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 : d ∣ p ^ e * s)
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
    exact ⟨u,Nat.mem_divisors.mpr ⟨hu,by omega⟩,j,eq⟩
  let f (d : ℕ) := if h : d ∈ D then (decomp d h).choose else 0
  have spec (d : ℕ) (h : d ∈ D) : f d ∈ s.divisors ∧ ∃ j, d = p ^ j * f d := by
    simpa [f,h] using (decomp d h).choose_spec
  have close {d b : ℕ} (hd : d ∈ D) (hb : b ∈ D) : b < 2 * d := by
    have h := (Finset.mem_filter.mp hd).2.1
    have g := (Finset.mem_filter.mp hb).2.2
    by_contra! hbad
    have large := Nat.mul_le_mul hbad hbad
    nlinarith
  apply Finset.card_le_card_of_injOn (s:=D) f (fun d hd => (spec d hd).1)
  intro d hd b hb equal
  obtain ⟨j,hj⟩ := (spec d hd).2
  obtain ⟨k,hk⟩ := (spec b hb).2
  rw [equal] at hj
  have grow {i l : ℕ} (h : i < l) : 2 * (p ^ i * f b) ≤ p ^ l * f b := by
    have a := Nat.mul_le_mul_left (p ^ i) hp.two_le
    have c := Nat.pow_le_pow_right hp.pos (show i + 1 ≤ l by omega)
    rw [pow_succ] at c
    calc
      2 * (p ^ i * f b) = (p ^ i * 2) * f b := by ring
      _ ≤ p ^ l * f b := Nat.mul_le_mul_right _ (a.trans c)
  rcases lt_trichotomy j k with less|eq|greater
  · have h := grow less
    rw [←hj,←hk] at h
    exact False.elim ((close hd hb).not_ge h)
  · exact hj.trans (eq ▸ hk.symm)
  · have h := grow greater
    rw [←hj,←hk] at h
    exact False.elim ((close hb hd).not_ge h)


-- If the prime power exceeds twice the cofactor, both members of every
-- middle divisor pair contain p. Each member can be divided by p.
private lemma forced_pair {p e s d b : ℕ} (hp : p.Prime) (hs : 0 < s)
    (big : 2 * s < p ^ e) (eq : p ^ e * s = d * b) (bal : b ≤ 2 * d ∧ d < 2 * b) :
    p ∣ d ∧ p ∣ b := by
  have huge := Nat.mul_lt_mul_of_pos_right big hs
  rw [eq] at huge
  have small (a : ℕ) (h : a ∣ p ^ e * s) (miss : ¬ p ∣ a) : a ≤ s := by
    have cop := (hp.coprime_iff_not_dvd.mpr miss).symm.pow_right e
    exact Nat.le_of_dvd hs (cop.dvd_of_dvd_mul_left h)
  constructor
  · by_contra miss
    have l := small d ⟨b,eq⟩ miss
    have bound := Nat.mul_le_mul l (le_trans bal.1 (Nat.mul_le_mul_left 2 l))
    nlinarith
  · by_contra miss
    have l := small b ⟨d,by simpa [Nat.mul_comm] using eq⟩ miss
    have bound := Nat.mul_le_mul (le_trans bal.2.le (Nat.mul_le_mul_left 2 l)) l
    nlinarith

private lemma single_empty {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (gap : 2 * s < p) :
    midCount (p * s) = 0 := by
  unfold midCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨mem,hm⟩ := Finset.mem_filter.mp hd
  obtain ⟨b,eq⟩ := (Nat.mem_divisors.mp mem).1
  have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp mem).1 (Nat.mul_pos hp.pos hs)
  rw [eq] at hm
  obtain ⟨⟨a,da⟩,⟨c,bc⟩⟩ := forced_pair (e:=1) hp hs (by simpa using gap)
    (by simpa only [pow_one] using eq) ((balance dp).mp hm)
  have es : s = p * (a * c) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [eq,da,bc]; ring
  have le := Nat.le_of_dvd hs (show p ∣ s from ⟨_,es⟩)
  omega

theorem strip_square {p s t : ℕ} (hp : p.Prime) (hs : 0 < s) (big : 2 * s < p ^ (t + 2)) :
    midCount (p ^ (t + 2) * s) = midCount (p ^ t * s) := by
  let m := p ^ t * s
  let D := m.divisors.filter (fun u => m ≤ 2 * u ^ 2 ∧ u ^ 2 < 2 * m)
  have mpos : 0 < m := Nat.mul_pos (pow_pos hp.pos _) hs
  have scale : p ^ (t + 2) * s = p ^ 2 * m := by dsimp [m]; rw [pow_add];ring
  have image_eq : ((p ^ (t + 2) * s).divisors.filter (fun d => p ^ (t + 2) * s ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * (p ^ (t + 2) * s))) = 
      D.image (fun a => p * a) := by
    ext d
    constructor
    · intro h
      obtain ⟨hd,hm⟩ := Finset.mem_filter.mp h
      obtain ⟨hdvd,hne⟩ := Nat.mem_divisors.mp hd
      obtain ⟨b,eq⟩ := hdvd
      have dp : 0 < d := Nat.pos_of_dvd_of_pos ⟨b,eq⟩ (Nat.pos_of_ne_zero hne)
      rw [eq] at hm
      have bal := (balance dp).mp hm
      obtain ⟨⟨a,da⟩,⟨c,bc⟩⟩ := forced_pair hp hs big eq bal
      have reduced : m = a * c := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
        rw [←scale,eq,da,bc]; ring
      have ap : 0 < a := by by_contra! ha; simp [show a = 0 by omega] at da; omega
      rw [da,bc] at bal
      have low := Nat.le_of_mul_le_mul_left (show p * c≤p * (2 * a) by simpa [Nat.mul_left_comm] using bal.1) hp.pos
      have high := Nat.lt_of_mul_lt_mul_left (show p * a < p * (2 * c) by simpa [Nat.mul_left_comm] using bal.2)
      refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨c,reduced⟩,mpos.ne'⟩,?_⟩,da.symm⟩
      rw [reduced]
      exact (balance ap).mpr ⟨low,high⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨mem,hm⟩ := Finset.mem_filter.mp ha
      obtain ⟨c,eq⟩ := (Nat.mem_divisors.mp mem).1
      have ap := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp mem).1 mpos
      rw [eq] at hm
      obtain ⟨low,high⟩ := (balance ap).mp hm
      have full : p ^ (t + 2) * s = (p * a) * (p * c) := by rw [scale,eq];ring
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_,full⟩,(Nat.mul_pos (pow_pos hp.pos _) hs).ne'⟩,?_⟩
      rw [full]
      apply (balance (Nat.mul_pos hp.pos ap)).mpr
      exact ⟨by simpa [Nat.mul_left_comm] using Nat.mul_le_mul_left p low,
        by simpa [Nat.mul_left_comm] using Nat.mul_lt_mul_of_pos_left high hp.pos⟩
  unfold midCount
  rw [image_eq,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]

private lemma prime_power_card {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by simp [Nat.divisors_prime_pow hp]

private lemma small_support {n : ℕ} (hn : 0 < n) (hm : 2 ≤ midCount n)
    (few : n.primeFactors.card < 3) :
    ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p ^ e * q ^ f ∧
      midCount n ≤ e + 1 ∧ midCount n ≤ f + 1 := by
  have fac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  have card : n.primeFactors.card = 2 := by
    by_contra! h
    have hlow : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
    rcases hlow with h0|h1
    · rw [Finset.card_eq_zero.mp h0] at fac
      have en : n = 1 := by simpa using fac.symm
      rw [en] at hm
      have one : midCount 1 = 1 := by decide +kernel
      omega
    · obtain ⟨p,ep⟩ := Finset.card_eq_one.mp h1
      have prime := Nat.prime_of_mem_primeFactors (ep ▸ Finset.mem_singleton_self p)
      rw [ep,Finset.prod_singleton] at fac
      have cb := cofactor_bound prime (by decide : 0 < 1) (n.factorization p)
      simp [fac] at cb
      omega
  obtain ⟨p,q,pq,ef⟩ := Finset.card_eq_two.mp card
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (ef ▸ (by simp : p ∈ ({p,q} : Finset ℕ)))
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (ef ▸ (by simp : q ∈ ({p,q} : Finset ℕ)))
  rw [ef,Finset.prod_insert (by simpa using pq),Finset.prod_singleton] at fac
  have right := cofactor_bound hp (pow_pos hq.pos (n.factorization q)) (n.factorization p)
  have left := cofactor_bound hq (pow_pos hp.pos (n.factorization p)) (n.factorization q)
  rw [Nat.mul_comm,fac,prime_power_card hp] at left
  rw [fac,prime_power_card hq] at right
  exact ⟨p,q,_,_,hp,hq,pq,fac.symm,left,right⟩

private lemma minimal_restriction {n : ℕ} (odd : Odd n) (hm : 2 ≤ midCount n)
    (least : ∀ y, Odd y → midCount y = midCount n → n ≤ y)
    {p e s : ℕ} (hp : p.Prime) (he : 0 < e) (eq : n = p ^ e * s) :
    p ^ e ≤ 2 * s ∧ midCount n ≤ s.divisors.card := by
  have hn : n ≠ 0 := by obtain ⟨t,ht⟩ := odd; omega
  have hs : 0 < s := by by_contra! h; simp [show s = 0 by omega] at eq; omega
  refine ⟨?_,eq ▸ cofactor_bound hp hs e⟩
  by_contra! gap
  rcases e with _|e
  · omega
  rcases e with _|t
  · have h := single_empty hp hs (by simpa using gap)
    rw [eq,pow_one,h] at hm
    omega
  · have same := strip_square hp hs gap
    rw [←eq] at same
    have whole : n = p ^ 2 * (p ^ t * s) := by rw [eq,pow_add]; ring
    have os := (Nat.odd_mul.mp (whole ▸ odd)).2
    have le := least _ os same.symm
    have big : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
    have gt := Nat.mul_lt_mul_of_pos_right big (Nat.mul_pos (pow_pos hp.pos t) hs)
    rw [←whole] at gt
    omega

-- The two-prime case is restricted to exponents at least m-1 on each prime.
-- Here m is the number of middle divisors, and the replacement must preserve it.
def H1 : Prop := ∃ B : ℕ, ∀ p q e f : ℕ,
  p.Prime → q.Prime → p ≠ q → Odd (p ^ e * q ^ f) →
  B ≤ midCount (p ^ e * q ^ f) → midCount (p ^ e * q ^ f) ≤ e + 1 → midCount (p ^ e * q ^ f) ≤ f + 1 →
  ∃ y < p ^ e * q ^ f, Odd y ∧ midCount y = midCount (p ^ e * q ^ f)

-- In the remaining case every prime-power cofactor has enough divisors.
-- Every full prime power exceeding twice its cofactor has already been removed.
def H2 : Prop := ∀ i : ℕ, ∃ B : ℕ, ∀ n : ℕ,
  Odd n → 3 ≤ n.primeFactors.card → B ≤ midCount n →
  (∀ p e s : ℕ, p.Prime → 0 < e → n = p ^ e * s →
    p ^ e ≤ 2 * s ∧ midCount n ≤ s.divisors.card) →
  ¬ Nat.nth Nat.Prime (i + 1) ∣ n →
  ∃ y < n, Odd y ∧ midCount y = midCount n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354385.main := by
  intro h₁ h₂ k
  have eventual_prime (i : ℕ) :
      ∃ N : ℕ, ∀ m ≥ N, Nat.nth Nat.Prime (i + 1) ∣ a m := by
    obtain ⟨b₁,hsmall⟩ := h₁
    obtain ⟨b₂,hlarge⟩ := h₂ i
    refine ⟨max 2 (max b₁ b₂),?_⟩
    intro m bound
    by_contra missing
    let S := {x : ℕ | Odd x ∧ midCount x = m}
    have ne : S.Nonempty := by
      by_contra! empty
      have z : a m = 0 := by change sInf S = 0;rw [empty,Nat.sInf_empty]
      exact missing (by simp [z])
    let n := a m
    have mem : n ∈ S := Nat.sInf_mem ne
    obtain ⟨od,cm⟩ := mem
    have least (y : ℕ) (oy : Odd y) (eq : midCount y = midCount n) : n ≤ y :=
      Nat.sInf_le (s:=S) ⟨oy,eq.trans cm⟩
    have many : 2 ≤ midCount n := by omega
    have smaller : ∃ y < n, Odd y ∧ midCount y = midCount n := by
      by_cases three : 3 ≤ n.primeFactors.card
      · exact hlarge n od three (by omega) (fun _ _ _ => minimal_restriction od many least) missing
      · obtain ⟨p,q,e,f,hp,hq,pq,eq,left,right⟩ := small_support (by obtain ⟨t,ht⟩ := od; omega : 0 < n) many (by omega)
        rw [eq] at od left right cm ⊢
        exact hsmall p q e f hp hq pq od (by omega) left right
    obtain ⟨y,lt,oy,ey⟩ := smaller
    exact lt.not_ge (least y oy ey)
  induction k with
  | zero => exact ⟨1,by decide,fun _ _ i hi => by omega⟩
  | succ k ih =>
    obtain ⟨a₀,ha,prev⟩ := ih
    obtain ⟨b,step⟩ := eventual_prime k
    refine ⟨max a₀ b,by omega,?_⟩
    intro m hm i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with less|rfl
    · exact prev m (by omega) i less
    · exact step m (by omega)

end OMA.R_oeis_a354385_R1

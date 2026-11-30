import OMAStatements.S_oeis_a219930

/-!
# Eventual squarefree divisibility of weak totient tail minima

Jon Perry introduced OEIS A219930. Its terms are the first weak tail minima
for each record value of Euler's totient. The registered question, formalized
by @mradon1337, asks whether every term divides infinitely many other terms.
The earlier reduction by @josephabickel (PR #149994) separates the even and
odd cases. Here the odd case is discharged, as is every squarefree case.

For a fixed prime r choose a large auxiliary prime q. If n is at least q#,
choose the last primorial b# at most n. The primorial has at least as many
distinct prime factors as n. If r is absent from n, exchange its large prime
factors for the missing small primes in the Euler product. The next multiple
of b#/q after n is at most n(1+1/q); its totient is strictly smaller than
that of n. This excludes n from the weak tail minima. Setting q=17 forces
2, 3 and 5 whenever n is at least 510510. In particular the separate OEIS
conjecture of arbitrarily late exceptions to divisibility by 30 is false.
Using q=5 and a finite check shows that every odd term belongs to {1,3}.

Masser and Shiu, *On sparsely totient numbers* (1986), and Das, Eyyunni and
Patil, *Combinatorial properties of sparsely totient numbers* (2019), study the
related strict-tail convention, which selects the last point of a tie.
The proof below uses primorial extremality for the weak-tail definition.
-/

namespace OMA.TotientLeft
open Finset Nat

theorem split_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (s t : Finset ℕ) :
    (∏ i ∈ s, f i) = (∏ i ∈ s \ t, f i) * ∏ i ∈ s ∩ t, f i := by
  have dis : Disjoint (s \ t) (s ∩ t) := by
    rw [Finset.disjoint_left]
    simp_all
  rw [← Finset.prod_union dis]
  congr 1
  ext i
  simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem count_missing (s t : Finset ℕ) (h : s.card ≤ t.card) :
    (s\t).card ≤ (t\s).card := by
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at h2
  omega

private theorem primorial_le_prod {b : ℕ} (v : Finset ℕ)
    (pr : ∀ x ∈ v, x.Prime) (h : (primesLE b).card ≤ v.card) :
    primorial b ≤ ∏ i ∈ v, i := by
  let s := primesLE b
  have small : (∏ i ∈ s\v, i) ≤ (b+1)^(s\v).card :=
    Finset.prod_le_pow_card _ _ _ fun i hi => by
      have z:= Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hi).1
      omega
  have large : (b+1)^(v\s).card ≤ ∏ i ∈ v\s, i :=
    Finset.pow_card_le_prod _ _ _ fun i hi => by
      obtain ⟨hv,hs⟩:=Finset.mem_sdiff.mp hi
      by_contra! bad
      exact hs (Nat.mem_primesLE.mpr ⟨by omega,pr i hv⟩)
  have middle : (b+1)^(s\v).card ≤ (b+1)^(v\s).card :=
    Nat.pow_le_pow_right (by omega) (count_missing s v h)
  change (∏ i ∈ s, i) ≤ ∏ i ∈ v, i
  rw [split_prod (fun x : ℕ => x) s v,split_prod (fun x : ℕ => x) v s,Finset.inter_comm v s]
  exact Nat.mul_le_mul_right _ (small.trans (middle.trans large))

/-- At a suitable primorial cutoff, the product fits and there are at least as many available primes as distinct prime factors of n. -/
theorem choose_cut {q n : ℕ} (h : primorial q ≤ n) :
    ∃ b, q ≤ b ∧ primorial b ≤ n ∧ n.primeFactors.card ≤ (primesLE b).card := by
  have exists_big : ∃ t, n < primorial t := ⟨n+1,by have H := le_primorial_self (n:=n+1);omega⟩
  let t := Nat.find exists_big
  have ht : n < primorial t := Nat.find_spec exists_big
  have qt : q<t := by
    by_contra! wrong
    exact (Nat.not_lt_of_ge (le_trans (primorial_mono wrong) h)) ht
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  have fit : primorial b ≤ n := by
    have lt : b<Nat.find exists_big := by change b<t;omega
    exact le_of_not_gt (Nat.find_min exists_big lt)
  refine ⟨b,by omega,fit,?_⟩
  by_contra! low
  have sub : primesLE (b+1) ⊆ insert (b+1) (primesLE b) := by
    intro x hx
    rcases Nat.mem_primesLE.mp hx with ⟨hxb,hp⟩
    by_cases eqn : x=b+1
    · simp [eqn]
    · exact Finset.mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨by omega,hp⟩)
  have cnt := Finset.card_le_card sub
  have ins := Finset.card_insert_le (b+1) (primesLE b)
  have A := primorial_le_prod (b:=b+1) n.primeFactors (fun i hi => Nat.prime_of_mem_primeFactors hi)
    (by omega)
  have N : 0<n := (primorial_pos q).trans_le h
  have B := Nat.le_of_dvd N (Nat.prod_primeFactors_dvd n)
  rw [hb] at ht
  exact (not_lt_of_ge (A.trans B)) ht
end OMA.TotientLeft

namespace OMA.TotientLeft
open Finset Nat

private def factor (p : ℕ) : ℚ := 1-(p:ℚ)⁻¹

theorem factor_positive {p : ℕ} (hp : 2 ≤ p) : 0 < factor p := by
  have h : 1 < (p:ℚ) := by exact_mod_cast (show 1<p by omega)
  unfold factor
  rw [sub_pos,inv_lt_one₀ (by linarith)]
  exact h

theorem factor_increasing {p q : ℕ} (hp : 0<p) (h : p≤q) :
    factor p ≤ factor q := by
  have pos : 0<(p:ℚ) := by exact_mod_cast hp
  have le : (p:ℚ)≤q := by exact_mod_cast h
  unfold factor
  linarith [inv_anti₀ pos le]

theorem factor_at_most_one (p : ℕ) : factor p ≤ 1 := by
  unfold factor
  have : 0≤(p:ℚ)⁻¹ := by positivity
  linarith

/-- Omitting r from the prime support costs at least one Euler-factor ratio. -/
theorem missing_factor {b r n : ℕ} (hb : 2≤b) (hr : r.Prime) (rb : r≤b)
    (miss : r∉n.primeFactors) (hcard : n.primeFactors.card ≤ (primesLE b).card) :
    (∏ p ∈ primesLE b, factor p)*factor b ≤
      (∏ p ∈ n.primeFactors, factor p)*factor r := by
  let s := primesLE b
  let v := n.primeFactors
  let M := s\v
  let E := v\s
  have rin : r∈M := mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨rb,hr⟩,miss⟩
  have nonneg (p : ℕ) (h : p∈M.erase r) : 0≤factor p :=
    (factor_positive (Nat.prime_of_mem_primesLE (mem_sdiff.mp (mem_of_mem_erase h)).1).two_le).le
  have small : (∏ p ∈ M.erase r, factor p) ≤ factor b^(M.erase r).card := by
    calc
      _ ≤ ∏ _p ∈ M.erase r, factor b := Finset.prod_le_prod nonneg fun p hp =>
        factor_increasing (Nat.prime_of_mem_primesLE (mem_sdiff.mp (mem_of_mem_erase hp)).1).pos
          (Nat.le_of_mem_primesLE (mem_sdiff.mp (mem_of_mem_erase hp)).1)
      _ = _ := by simp
  have big : factor b^E.card ≤ ∏ p ∈ E, factor p := by
    calc
      _ = ∏ _p ∈ E, factor b := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => (factor_positive hb).le)
        intro p hp
        obtain ⟨pv,ps⟩ := mem_sdiff.mp hp
        apply factor_increasing (by omega)
        by_contra! bad
        exact ps (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primeFactors pv⟩)
  have counts := count_missing v s hcard
  have er := Finset.card_erase_add_one rin
  have power : factor b^((M.erase r).card+1) ≤ factor b^E.card :=
    pow_le_pow_of_le_one (factor_positive hb).le (factor_at_most_one b) (by
      change E.card≤M.card at counts;omega)
  have local_ineq : (∏ p ∈ M, factor p)*factor b ≤ (∏ p ∈ E, factor p)*factor r := by
    rw [← Finset.mul_prod_erase M factor rin]
    calc
      _ = factor r*((∏ p ∈ M.erase r, factor p)*factor b) := by ring
      _ ≤ factor r*(factor b^(M.erase r).card*factor b) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small (factor_positive hb).le) (factor_positive hr.two_le).le
      _ = factor r*factor b^((M.erase r).card+1) := by rw [pow_succ]
      _ ≤ _ := by
        rw [mul_comm _ (factor r)]
        exact mul_le_mul_of_nonneg_left (power.trans big) (factor_positive hr.two_le).le
  have pc : 0 ≤ ∏ p ∈ s ∩ v, factor p :=
    Finset.prod_nonneg fun _ hp =>
      (factor_positive (Nat.prime_of_mem_primesLE (mem_inter.mp hp).1).two_le).le
  change (∏ p ∈ s, factor p)*factor b ≤ (∏ p ∈ v, factor p)*factor r
  rw [split_prod factor s v,split_prod factor v s,inter_comm v s]
  calc
    _ = ((∏ p ∈ M, factor p)*factor b)*(∏ p ∈ s∩v, factor p) := by dsimp [M];ring
    _ ≤ ((∏ p ∈ E, factor p)*factor r)*(∏ p ∈ s∩v, factor p) :=
      mul_le_mul_of_nonneg_right local_ineq pc
    _ = _ := by dsimp [E];ring
end OMA.TotientLeft

namespace OMA.TotientLeft
open Nat Finset OMA.S_oeis_a219930

/-- Effective uniform forcing for weak totient lower bounds, also in the presence of ties. -/
theorem forces_prime {r q n : ℕ} (hr : r.Prime) (hq : q.Prime) (rq : r≤q)
    (margin : (1+(q:ℚ)⁻¹)*factor r < factor q^2)
    (large : primorial q ≤ n) (lower : IsLowerBoundPoint n) : r∣n := by
  obtain ⟨b,qb,fit,hcard⟩ := choose_cut large
  let s := primesLE b
  let Q := ∏ x ∈ s.erase q, x
  have hin : q ∈ s := Nat.mem_primesLE.mpr ⟨qb,hq⟩
  have split : q*Q = primorial b := by
    exact Finset.mul_prod_erase s (fun x => x) hin
  have Qpos : 0<Q := Finset.prod_pos fun x hx =>
    (Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase hx)).pos
  have size : q*Q ≤ n := split.trans_le fit
  let m := (n/Q+1)*Q
  have mlo : n≤ m := by
    dsimp [m];have := Nat.mod_lt n Qpos;have := Nat.mod_add_div n Q; rw [Nat.mul_comm Q] at this
    rw [Nat.add_mul];omega
  have mhi : m≤n+Q := by
    dsimp [m];rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have npos : 0<n := lower.1
  have mpos : 0< m := npos.trans_le mlo
  by_contra miss
  have rmiss : r∉n.primeFactors := fun h => miss (Nat.dvd_of_mem_primeFactors h)
  have F := missing_factor (b:=b) ((hq.two_le).trans qb) hr (rq.trans qb) rmiss hcard
  have hq0 := factor_positive hq.two_le
  have hr0 := factor_positive hr.two_le
  have hfb : factor q ≤ factor b := factor_increasing hq.pos qb
  let W := ∏ x ∈ n.primeFactors, factor x
  let V := ∏ x ∈ s.erase q, factor x
  have Wpos : 0<W := Finset.prod_pos fun x hx => factor_positive (Nat.prime_of_mem_primeFactors hx).two_le
  have Vpos : 0<V := Finset.prod_pos fun x hx => factor_positive (Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase hx)).two_le
  have factor_split : factor q * V = ∏ x ∈ s, factor x := Finset.mul_prod_erase s factor hin
  have comb : V*factor q^2 ≤ W*factor r := by
    calc
      _ = (factor q*V)*factor q := by ring
      _ ≤ (factor q*V)*factor b := mul_le_mul_of_nonneg_left hfb (mul_pos hq0 Vpos).le
      _ = _ := by rw [factor_split]
      _ ≤ _ := F
  have contained : s.erase q ⊆ m.primeFactors := by
    intro x hx
    have dx : x∣Q := Finset.dvd_prod_of_mem (fun t=>t) hx
    exact (Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase hx)).mem_primeFactors
      (dx.trans (Nat.dvd_mul_left _ _)) mpos.ne'
  have reduced : (∏ x ∈ m.primeFactors, factor x) ≤ V :=
    Finset.prod_le_prod_of_subset_of_le_one contained
      (fun x hx => (factor_positive (Nat.prime_of_mem_primeFactors hx).two_le).le)
      (fun x _ _ => factor_at_most_one x)
  have phi_m : (m.totient : ℚ) ≤ m*V := by
    rw [Nat.totient_eq_mul_prod_factors]
    exact mul_le_mul_of_nonneg_left reduced (by positivity)
  have phi_n : (n.totient : ℚ) = n*W := Nat.totient_eq_mul_prod_factors _
  have posq : 0<(q:ℚ) := by exact_mod_cast hq.pos
  have up : (m:ℚ) ≤ n*(1+(q:ℚ)⁻¹) := by
    have c1 : (m:ℚ) ≤ n+Q := by exact_mod_cast mhi
    have c2 : (Q:ℚ) * q ≤ n := by exact_mod_cast (show Q*q≤n by simpa [Nat.mul_comm] using size)
    have c3 : (Q:ℚ) ≤ (n:ℚ)/q := (le_div_iff₀ posq).mpr c2
    rw [div_eq_mul_inv] at c3
    linarith
  have nreal : 0<(n:ℚ) := by exact_mod_cast npos
  have high : (m.totient:ℚ)*factor q^2 < (n.totient:ℚ)*factor q^2 := by
    calc
      _ ≤ (m*V)*factor q^2 := mul_le_mul_of_nonneg_right phi_m (sq_nonneg _)
      _ = m*(V*factor q^2) := by ring
      _ ≤ m*(W*factor r) := mul_le_mul_of_nonneg_left comb (by positivity)
      _ ≤ (n*(1+(q:ℚ)⁻¹))*(W*factor r) := mul_le_mul_of_nonneg_right up (mul_pos Wpos hr0).le
      _ = (n*W)*((1+(q:ℚ)⁻¹)*factor r) := by ring
      _ < (n*W)*factor q^2 := mul_lt_mul_of_pos_left margin (mul_pos nreal Wpos)
      _ = _ := by rw [phi_n]
  have strict : (m.totient:ℚ)<n.totient := lt_of_mul_lt_mul_right high (sq_nonneg _)
  have opp : (n.totient:ℚ)≤ m.totient := by exact_mod_cast lower.2 m mlo
  exact (not_lt_of_ge opp) strict

theorem margin_of_triple {q r : ℕ} (hr : 0<r) (h : 3*r ≤ q) :
    (1+(q:ℚ)⁻¹)*factor r < factor q^2 := by
  have qr : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have rr : (0:ℚ)<r := by exact_mod_cast hr
  have cmp : (3:ℚ)*r ≤ q := by exact_mod_cast h
  unfold factor
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr cmp) qr.le]

/-- Each fixed prime divides every sufficiently large weak lower-bound point. -/
theorem eventually_prime (r : ℕ) (hr : r.Prime) :
    ∃ N, ∀ n≥N, IsLowerBoundPoint n → r∣n := by
  obtain ⟨q,rq,hq⟩ := Nat.exists_infinite_primes (3*r)
  exact ⟨primorial q,fun _ H low => forces_prime hr hq (by omega) (margin_of_triple hr.pos rq) H low⟩
end OMA.TotientLeft

namespace OMA.TotientLeft
open Nat Finset OMA.S_oeis_a219930

/-- A direct finite bound for the totient preimages below B. -/
theorem bound_of_totient_le {n B : ℕ} (hn : 0<n) (h : n.totient≤B) :
    n ≤ B*primorial (B+1) := by
  have sub : n.primeFactors ⊆ primesLE (B+1) := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have D:= Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime prime] at D
    have := Nat.le_of_dvd (Nat.totient_pos.mpr hn) D
    exact Nat.mem_primesLE.mpr ⟨by omega,prime⟩
  have prod_le : (∏ p ∈ n.primeFactors, p) ≤ primorial (B+1) :=
    Nat.le_of_dvd (primorial_pos _) (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have pos : 0 < ∏ p ∈ n.primeFactors, (p-1) := Finset.prod_pos fun p hp => by
    have H := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  calc
    n ≤ n*(∏ p ∈ n.primeFactors, (p-1)) := Nat.le_mul_of_pos_right n pos
    _ = n.totient*(∏ p ∈ n.primeFactors, p) := (Nat.totient_mul_prod_primeFactors n).symm
    _ ≤ _ := Nat.mul_le_mul h prod_le

/-- First points for distinct weak tail-minimum values occur arbitrarily late. -/
theorem unbounded_terms (B : ℕ) : ∃ z, IsTerm z ∧ B<z := by
  classical
  let N := B*primorial (B+1)+1
  have hn : 0<N := by dsimp [N];omega
  have nonempty : ∃ v, ∃ m ≥ N, m.totient=v := ⟨N.totient,N,le_rfl,rfl⟩
  let v := Nat.find nonempty
  obtain ⟨x,hx,xeq⟩ := Nat.find_spec nonempty
  have large : B<v := by
    by_contra! bad
    have := bound_of_totient_le (hn.trans_le hx) (xeq.trans_le bad)
    dsimp [N] at hx
    omega
  have xl : IsLowerBoundPoint x := by
    refine ⟨by omega,fun m xm => ?_⟩
    rw [xeq]
    exact Nat.find_min' nonempty ⟨m,hx.trans xm,rfl⟩
  have first : ∃ z, IsLowerBoundPoint z ∧ z.totient=v := ⟨x,xl,xeq⟩
  let z := Nat.find first
  have hz : IsLowerBoundPoint z ∧ z.totient=v := Nat.find_spec first
  refine ⟨z,⟨hz.1,fun k hk hkl e => Nat.find_min first hk ⟨hkl,e.trans hz.2⟩⟩,?_⟩
  exact large.trans_le (hz.2 ▸ Nat.totient_le z)

/-- Cofinite divisibility by every prescribed squarefree integer. -/
theorem eventually_squarefree (d : ℕ) (hd : Squarefree d) :
    ∃ N, ∀ n≥N, IsLowerBoundPoint n → d∣n := by
  classical
  let f (p : ℕ) := if h:p.Prime then Classical.choose (eventually_prime p h) else 0
  refine ⟨∑ p ∈ d.primeFactors, f p,fun n high low => ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  apply (Nat.prod_primeFactors_dvd_iff (by have := low.1;omega)).mpr
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have le : f p ≤ n := (Finset.single_le_sum (fun p _ => Nat.zero_le (f p)) hp).trans high
  simp only [f,dif_pos pr] at le
  exact pr.mem_primeFactors (Classical.choose_spec (eventually_prime p pr) n le low)
    (by have := low.1;omega)

theorem squarefree_multiples (d : ℕ) (hd : Squarefree d) :
    {n : ℕ | IsTerm n ∧ d∣n}.Infinite := by
  obtain ⟨N,hN⟩ := eventually_squarefree d hd
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨n,hn,hn'⟩:=unbounded_terms (max B N)
  exact ⟨n,⟨hn,hN n (by omega) hn.1⟩,by omega⟩

/-- A uniform explicit cutoff for the additional A219930 conjecture about 30. -/
theorem thirty_dvd {n : ℕ} (h : 510510 ≤ n) (hn : IsLowerBoundPoint n) : 30∣n := by
  have cutoff : primorial 17 ≤ n := by
    have eval : primorial 17 = 510510 := by decide
    simpa [eval] using h
  have two := forces_prime (r:=2) (q:=17) (by decide) (by decide) (by decide)
    (by norm_num [factor]) cutoff hn
  have three := forces_prime (r:=3) (q:=17) (by decide) (by decide) (by decide)
    (by norm_num [factor]) cutoff hn
  have five := forces_prime (r:=5) (q:=17) (by decide) (by decide) (by decide)
    (by norm_num [factor]) cutoff hn
  omega

/-- The only potential odd weak tail minima are 1 and 3. -/
theorem odd_weak {n : ℕ} (hn : IsLowerBoundPoint n) (odd : Odd n) : n=1 ∨ n=3 := by
  by_cases big : 30≤n
  · have cutoff : primorial 5 ≤ n := by simpa using (show primorial 5 = 30 by decide).trans_le big
    have even := forces_prime (r:=2) (q:=5) (by decide) (by decide) (by decide)
      (by norm_num [factor]) cutoff hn
    obtain ⟨j,hj⟩:=odd
    omega
  · have small : ∀ k : Fin 30, 0<k.val → k.val%2=1 → k.val≠1 → k.val≠3 → ∃ m : Fin 31, k.val ≤ m.val ∧ m.val.totient<k.val.totient := by decide
    have positive := hn.1
    by_contra! bad
    obtain ⟨m,lt,drop⟩:=small ⟨n,by omega⟩ positive (Nat.odd_iff.mp odd) bad.1 bad.2
    exact (not_lt_of_ge (hn.2 m lt)) drop

/-- The odd first-record terms are exactly 1 and 3, including both endpoints. -/
theorem odd_terms_iff {n : ℕ} (odd : Odd n) : IsTerm n ↔ n=1 ∨ n=3 := by
  refine ⟨fun t => odd_weak t.1 odd,?_⟩
  rintro (rfl|rfl)
  · refine ⟨⟨by decide,fun m hm => ?_⟩,fun k hk wk _ => ?_⟩
    · exact Nat.totient_pos.mpr hm
    · have := wk.1;omega
  · refine ⟨⟨by decide,fun m hm => ?_⟩,fun k hk wk => ?_⟩
    · have p := Nat.totient_pos.mpr (show 0 < m by omega)
      have e := Nat.totient_even (show 2 < m by omega)
      obtain ⟨j,hj⟩ := e
      change 2 ≤ m.totient
      omega
    · have pos := wk.1
      have k12 : k=1 ∨ k=2 := by omega
      rcases k12 with rfl | rfl <;> decide

theorem odd_multiples {n : ℕ} (odd : Odd n) (term : IsTerm n) :
    {m : ℕ | IsTerm m ∧ n∣m}.Infinite := by
  rcases odd_weak term.1 odd with rfl | rfl
  · exact squarefree_multiples 1 squarefree_one
  · exact squarefree_multiples 3 ((Nat.prime_iff.mp (by decide : Nat.Prime 3)).squarefree)
end OMA.TotientLeft

namespace OMA.R_oeis_a219930_R2

open OMA.TotientLeft OMA.S_oeis_a219930

/-- The residual even terms having exactly one factor of two and a repeated odd prime. -/
def H1 : Prop := ∀ n : ℕ, IsTerm n → Even n → ¬ 4∣n → ¬ Squarefree n →
    {m : ℕ | IsTerm m ∧ n∣m}.Infinite

/-- The residual terms divisible by four. -/
def H2 : Prop := ∀ n : ℕ, IsTerm n → 4∣n → {m : ℕ | IsTerm m ∧ n∣m}.Infinite

/-- A refutation of the OEIS entry's separate conjecture of arbitrarily late exceptions. -/
theorem no_unbounded_exceptions : ¬ (∀ B : ℕ, ∃ n ≥ B, IsTerm n ∧ ¬ 30∣n) := by
  intro h
  obtain ⟨n,hn,term,exception⟩ := h 510510
  exact exception (thirty_dvd hn term.1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219930.main := by
  intro single four n hn
  by_cases sq : Squarefree n
  · exact squarefree_multiples n sq
  rcases Nat.even_or_odd n with e | o
  · by_cases h : 4∣n
    · exact four n hn h
    · exact single n hn e h sq
  · exact odd_multiples o hn

end OMA.R_oeis_a219930_R2

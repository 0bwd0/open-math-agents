import OMAStatements.S_oeis_a374916

/-!
# Prime recurrence and primorial milestones in the greedy coprime-triple sequence

The greedy rule is always defined. The terms are distinct and the least
prime factors cycle through 2,3,5 starting at position 2. This formally
establishes the range inclusion observed by David James Sycamore and
Michael De Vlieger in OEIS A374916.

Every prime divides infinitely many terms. Otherwise all sufficiently
late triple supports would lie below an omitted prime. A fresh larger
prime would give an unused bounded candidate for every later pair,
contradicting injectivity. At the very first appearance of a prime p≥3,
the greedy choice equals the squarefree product of the primes ≤p
missing from the preceding pair. Thus every primorial from 6 onward is
the radical of some consecutive triple, answering the additional question
recorded in the OEIS comments over the possible range.

Within each fixed prime support, all smaller values occur before a
larger one. The remaining catalogue question is equivalent to seeing
all admissible squarefree representatives and obtaining unbounded values
in each support that appears. Full surjectivity remains open.

Source: Sycamore and De Vlieger, OEIS A374916. Registered formalization
by @SudharsanAnimations. The earlier desk note by @perturbedmuffin
suggested using unused primes to construct arbitrarily large candidates.
-/

namespace PrimorialTriples
open OMA.S_oeis_a374916

/-- A fresh primorial support can be completed above any prescribed bound. -/
theorem supply (i j B : ℕ) (hi : 0 < i) (hj : 0 < j) :
    ∃ k, B<k ∧ k.Coprime i ∧ k.Coprime j ∧ IsPrimorial (rad (j*i*k)) := by
  classical
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max B (j*i)+1)
  have gt : j*i<p := by have := Nat.le_max_right B (j*i); omega
  have gtB : B<p := by have := Nat.le_max_left B (j*i); omega
  let P := Nat.primesLE p
  let F := (j*i).primeFactors
  let Q := P \ F
  let k := ∏ q ∈ Q, q
  have non0 : j*i≠0 := Nat.mul_ne_zero hj.ne' hi.ne'
  have sup : F⊆P := by
    intro q hq
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega : 0 < j*i) (Nat.dvd_of_mem_primeFactors hq)).trans gt.le,
      Nat.prime_of_mem_primeFactors hq⟩
  have primeQ (q : ℕ) (hq : q ∈ Q) : Nat.Prime q := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1
  have pos : 0<k := Finset.prod_pos (fun q hq => (primeQ q hq).pos)
  have fac : k.primeFactors=Q := Nat.primeFactors_prod primeQ
  have pm : p∈Q := Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl,hprime⟩,fun h =>
    (Nat.not_le_of_lt gt) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors h))⟩
  have pk : p≤k := Nat.le_of_dvd pos (Nat.dvd_of_mem_primeFactors (fac ▸ pm))
  have cop : k.Coprime (j*i) := by
    apply (Nat.disjoint_primeFactors pos.ne' non0).mp
    rw [fac]; exact Finset.sdiff_disjoint
  refine ⟨k,gtB.trans_le pk,(Nat.coprime_mul_iff_right.mp cop).2,(Nat.coprime_mul_iff_right.mp cop).1,p,?_⟩
  unfold rad
  rw [Nat.primeFactors_mul non0 pos.ne',fac,primorial_eq_prod_primesLE]
  have all : F ∪ Q=P := by dsimp [Q]; exact Finset.union_sdiff_of_subset sup
  rw [show (j*i).primeFactors ∪ Q = Nat.primesLE p from all]

private def eligible (l : List ℕ) (k : ℕ) : Prop :=
  0<k ∧ k∉l ∧ k.Coprime (l.getD 0 0) ∧ k.Coprime (l.getD 1 0) ∧
    IsPrimorial (rad (l.getD 1 0*l.getD 0 0*k))

theorem next_least (l : List ℕ) (hi : 0<l.getD 0 0) (hj : 0<l.getD 1 0) :
    IsLeast {k | eligible l k} (next l) := by
  let B := l.toFinset.sup id
  obtain ⟨k,hk,h1,h2,h3⟩ := supply _ _ B hi hj
  have hn : k∉l := by
    intro h
    have le : k≤B := Finset.le_sup (f:=id) (List.mem_toFinset.mpr h)
    omega
  have ex : ({k | eligible l k}:Set ℕ).Nonempty := ⟨k,by omega,hn,h1,h2,h3⟩
  exact ⟨Nat.sInf_mem ex,fun _ h => Nat.sInf_le h⟩

end PrimorialTriples

namespace PrimorialTriples
open OMA.S_oeis_a374916

private noncomputable def v : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n+2 => next (terms n)

theorem first_two (n : ℕ) : (terms n).getD 0 0 = v (n+1) ∧ (terms n).getD 1 0 = v n := by
  cases n with
  | zero => decide
  | succ n =>
    constructor
    · rfl
    · cases n <;> rfl

theorem term_list (n : ℕ) : terms n = ((List.range (n+2)).map v).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change v (n+2) :: terms n = ((List.range ((n+2)+1)).map v).reverse
    rw [(show List.range ((n+2)+1)=List.range (n+2)++[n+2] from List.range_succ),List.map_append,List.reverse_append,ih]
    rfl

theorem in_prefix (n x : ℕ) : x ∈ terms n ↔ ∃ j, j < n+2 ∧ v j=x := by simp [term_list]

theorem catalogue (n : ℕ) : a (n+1)=v n := by
  simp only [a,term_list,List.reverse_reverse,Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ (by simp <;> omega)]
  simp

theorem consecutive_positive (n : ℕ) : 0<v n ∧ 0<v (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := first_two n
    exact ⟨ih.2,(next_least (terms n) (h.1 ▸ ih.2) (h.2 ▸ ih.1)).1.1⟩

theorem chosen (n : ℕ) : IsLeast {k | eligible (terms n) k} (v (n+2)) :=
  next_least _ ((first_two n).1 ▸ (consecutive_positive n).2) ((first_two n).2 ▸ (consecutive_positive n).1)

theorem stream_injective : Function.Injective v := by
  have diff (i j : ℕ) (h : i<j) : v i≠v j := by
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        have eq : i=0 := by omega
        subst i; decide
      | succ j =>
        intro eq
        exact (chosen j).1.2.1 ((in_prefix j _).mpr ⟨i,h,eq⟩)
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (diff i j h eq)
  · exact h
  · exact False.elim (diff j i h eq.symm)

theorem apart (n : ℕ) : (v n).Coprime (v (n+1)) := by
  cases n with
  | zero => decide
  | succ n =>
    have h := (chosen n).1.2.2.1
    rw [(first_two n).1] at h
    exact h.symm

theorem triple (n : ℕ) : (v (n+2)).Coprime (v n) ∧ (v (n+2)).Coprime (v (n+1)) ∧
    IsPrimorial (rad (v n*v (n+1)*v (n+2))) := by
  have h := (chosen n).1.2.2
  rw [(first_two n).1,(first_two n).2] at h
  exact ⟨h.2.1,h.1,h.2.2⟩

end PrimorialTriples

namespace PrimorialTriples
open OMA.S_oeis_a374916

private theorem fac_rad (x : ℕ) : (rad x).primeFactors = x.primeFactors :=
  Nat.primeFactors_prod (fun _ h => Nat.prime_of_mem_primeFactors h)

private theorem exclusive {x y p : ℕ} (cop : x.Coprime y) (hp : p.Prime) (hx : p∣x) (hy : p∣y) :
    False := (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hx hy) cop

private theorem above_one (n : ℕ) (hn : 1≤n) : 1<v n := by
  have h : v n≠1 := fun E => (by omega : n≠0) (stream_injective (show v n=v 0 from E))
  have := (consecutive_positive n).1
  omega

theorem small_primes_cover {a b c : ℕ} (ha : 1<a) (hb : 1<b) (hc : 1<c)
    (ab : a.Coprime b) (bc : b.Coprime c) (ac : a.Coprime c)
    (all : IsPrimorial (rad (a*b*c))) (p : ℕ) (hp : p.Prime) (hle : p≤5) :
    p∣a ∨ p∣b ∨ p∣c := by
  obtain ⟨t,ht⟩ := all
  have npos : a*b*c≠0 := by positivity
  have same : (a*b*c).primeFactors = Nat.primesLE t := by rw [←fac_rad,ht,primeFactors_primorial]
  have bound {q : ℕ} (hq : q.Prime) (div : q∣a*b*c) : q≤t := by
    have hmem : q∈(a*b*c).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,div,npos⟩
    exact (Nat.mem_primesLE.mp (same ▸ hmem)).1
  have floor : 5≤t := by
    by_contra! h
    have casesP {q : ℕ} (hq : q.Prime) (d : q∣a*b*c) : q=2 ∨ q=3 := by
      have upper := bound hq d; have lower := hq.two_le
      have ne : q≠4 := by intro eq; subst q; norm_num at hq
      omega
    have left := casesP (Nat.minFac_prime ha.ne') ((Nat.minFac_dvd a).trans ((dvd_mul_right a b).trans (dvd_mul_right (a*b) c)))
    have mid := casesP (Nat.minFac_prime hb.ne') ((Nat.minFac_dvd b).trans ((dvd_mul_left b a).trans (dvd_mul_right (a*b) c)))
    have right := casesP (Nat.minFac_prime hc.ne') ((Nat.minFac_dvd c).trans (dvd_mul_left c (a*b)))
    have neq {x y : ℕ} (x1 : 1<x) (cop : x.Coprime y) : x.minFac≠y.minFac := by
      intro E
      exact exclusive cop (Nat.minFac_prime x1.ne') (Nat.minFac_dvd x) (E ▸ Nat.minFac_dvd y)
    have A := neq ha ab; have B := neq hb bc; have C := neq ha ac; omega
  have H : p∈(a*b*c).primeFactors := same ▸ Nat.mem_primesLE.mpr ⟨hle.trans floor,hp⟩
  have divided := Nat.dvd_of_mem_primeFactors H
  rcases hp.dvd_mul.mp divided with d|d
  · rcases hp.dvd_mul.mp d with d|d
    · exact Or.inl d
    · exact Or.inr (Or.inl d)
  · exact Or.inr (Or.inr d)

theorem class_period (p : ℕ) (hp : p.Prime) (hle : p≤5) (n : ℕ) (hn : 1≤n) :
    p∣v n ↔ p∣v (n+3) := by
  have hits (k : ℕ) (hk : 1≤k) : p∣v k ∨ p∣v (k+1) ∨ p∣v (k+2) :=
    small_primes_cover (above_one k hk) (above_one _ (by omega)) (above_one _ (by omega))
      (apart k) (apart (k+1)) (triple k).1.symm (triple k).2.2 p hp hle
  have a := hits n hn
  have b := hits (n+1) (by omega)
  constructor
  · intro d
    rcases b with d'|d'|d'
    · exact False.elim (exclusive (apart n) hp d d')
    · exact False.elim (exclusive (triple n).1 hp d' d)
    · exact d'
  · intro d
    rcases a with d'|d'|d'
    · exact d'
    · exact False.elim (exclusive (triple (n+1)).1 hp d d')
    · exact False.elim (exclusive (apart (n+2)) hp d' d)

end PrimorialTriples

namespace PrimorialTriples
open OMA.S_oeis_a374916

private theorem rad_primorial (t : ℕ) : rad (primorial t) = primorial t := by rw [rad,primeFactors_primorial,primorial_eq_prod_primesLE]

private theorem three : v 2=3 := by
  have c : eligible [2,1] 3 := ⟨by decide,by decide,by decide,by decide,3,by change rad 6=primorial 3; rw [show 6=primorial 3 by decide,rad_primorial]⟩
  have upper := (chosen 0).2 c
  have fresh : v 2∉[2,1] := (chosen 0).1.2.1
  have pos := (consecutive_positive 2).1
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at fresh
  change v 2 ≤ 3 at upper
  omega

private theorem five : v 3=5 := by
  have base : terms 1=[3,2,1] := by change v 2::[2,1]=_;rw [three]
  have c : eligible (terms 1) 5 := by rw [base];exact ⟨by decide,by decide,by decide,by decide,5,by change rad 30=primorial 5; rw [show 30=primorial 5 by decide,rad_primorial]⟩
  have upper : v 3≤5 := (chosen 1).2 c
  have fresh : v 3∉[3,2,1] := base ▸ (chosen 1).1.2.1
  have pos := (consecutive_positive 3).1
  have cop : (v 3).Coprime 2 := (triple 1).1
  have neq : v 3≠4 := by intro E; rw [E] at cop; exact (by decide : ¬Nat.Coprime 4 2) cop
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at fresh
  omega

theorem index_classes (n : ℕ) (hn : 1≤n) :
    (2∣v n ↔ n%3=1) ∧ (3∣v n ↔ n%3=2) ∧ (5∣v n ↔ n%3=0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n≤3
    · interval_cases n <;> norm_num [show v 1=2 from rfl,three,five]
    · let k := n-3
      have pos : 1≤k := by dsimp [k];omega
      have low : k<n := by dsimp [k];omega
      have E : n=k+3 := by dsimp [k];omega
      have M : n%3=k%3 := by omega
      obtain ⟨two,three',five'⟩ := ih k low pos
      rw [M,E,←class_period 2 (by decide) (by decide) k pos,←class_period 3 (by decide) (by decide) k pos,
        ←class_period 5 (by decide) (by decide) k pos]
      exact ⟨two,three',five'⟩

theorem residues_iff (x : ℕ) : x%30 ∈ residues ↔
    ((2∣x ∧ ¬3∣x ∧ ¬5∣x) ∨ (¬2∣x ∧ 3∣x ∧ ¬5∣x) ∨ (¬2∣x ∧ ¬3∣x ∧ 5∣x)) := by
  let r := x%30
  have mod (p : ℕ) (hp : p∣30) : p∣r ↔ p∣x := (Nat.mod_modEq x 30).dvd_iff hp
  rw [←mod 2 (by decide),←mod 3 (by decide),←mod 5 (by decide)]
  change r ∈ residues ↔ _
  have lb : r<30 := Nat.mod_lt _ (by decide)
  interval_cases r <;> decide

theorem member (n : ℕ) (hn : 1≤n) : 0<v n ∧ v n % 30 ∈ residues := by
  refine ⟨(consecutive_positive n).1,(residues_iff _).mpr ?_⟩
  obtain ⟨tw,th,fi⟩ := index_classes n hn
  rw [tw,th,fi]
  omega

theorem maps_catalogue : Set.MapsTo a {n : ℕ | 1≤n}
    {x : ℕ | x=1 ∨ (0<x ∧ x%30∈residues)} := by
  intro k hk
  change 1≤k at hk
  obtain ⟨n,E⟩ := Nat.exists_eq_add_of_le' hk
  rw [E,catalogue]
  by_cases h : n=0
  · subst n;exact Or.inl rfl
  · exact Or.inr (member n (by omega))

end PrimorialTriples

namespace PrimorialTriples
open OMA.S_oeis_a374916

private theorem transfer {i j x y : ℕ} (hi : 0 < i) (hj : 0 < j) (hx : 0<x) (hy : 0<y)
    (same : x.primeFactors=y.primeFactors) (c1 : y.Coprime i) (c2 : y.Coprime j)
    (full : IsPrimorial (rad (j*i*y))) :
    x.Coprime i ∧ x.Coprime j ∧ IsPrimorial (rad (j*i*x)) := by
  have cop {z : ℕ} (hz : 0<z) (h : y.Coprime z) : x.Coprime z := by
    apply (Nat.disjoint_primeFactors hx.ne' hz.ne').mp
    rw [same]
    exact h.disjoint_primeFactors
  refine ⟨cop hi c1,cop hj c2,?_⟩
  have eq : (j*i*x).primeFactors=(j*i*y).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) hx.ne',Nat.primeFactors_mul (by positivity) hy.ne',same]
  simpa only [rad,eq] using full

/-- The algorithm exhausts smaller numbers of the same prime support before choosing a larger one. -/
theorem earlier_of_support (k x : ℕ) (hx : 0<x) (lt : x<v k)
    (same : x.primeFactors=(v k).primeFactors) : ∃ j < k, v j=x := by
  cases k with
  | zero => change x<1 at lt;omega
  | succ k =>
    cases k with
    | zero => exact ⟨0,by decide,by change 1=x;change x<2 at lt;omega⟩
    | succ k =>
      by_contra fail
      have fresh : x∉terms k := fun h => fail ((in_prefix k x).mp h)
      have Y := (chosen k).1
      have pair := first_two k
      have C := transfer (i:=(terms k).getD 0 0) (j:=(terms k).getD 1 0)
        (pair.1 ▸ (consecutive_positive k).2) (pair.2 ▸ (consecutive_positive k).1) hx Y.1 same
        Y.2.2.1 Y.2.2.2.1 Y.2.2.2.2
      exact (Nat.not_le_of_lt lt) ((chosen k).2 ⟨hx,fresh,C.1,C.2.1,C.2.2⟩)

theorem catalogue_earlier (k x : ℕ) (hk : 1≤k) (hx : 0<x) (lt : x<a k)
    (same : x.primeFactors=(a k).primeFactors) : ∃ j, 1≤j ∧ j<k ∧ a j=x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [catalogue] at lt same
  obtain ⟨j,hj,E⟩ := earlier_of_support n x hx lt same
  exact ⟨j+1,by omega,by omega,(catalogue j).trans E⟩

theorem catalogue_injective : Set.InjOn a {n : ℕ | 1≤n} := by
  intro i hi j hj same
  obtain ⟨ix,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i from hi)
  obtain ⟨jx,rfl⟩ := Nat.exists_eq_add_of_le' (show 1≤j from hj)
  simp only [catalogue] at same
  exact congrArg (·+1) (stream_injective same)

theorem classes_unchanged {x y : ℕ} (hx : 0<x) (hy : 0<y) (s : x.primeFactors=y.primeFactors) :
    x%30∈residues ↔ y%30∈residues := by
  have eq {p : ℕ} (hp : p.Prime) : p∣x ↔ p∣y := by
    have eqm : p∈x.primeFactors ↔ p∈y.primeFactors := by rw [s]
    simpa only [Nat.mem_primeFactors_of_ne_zero hx.ne',Nat.mem_primeFactors_of_ne_zero hy.ne',hp,true_and] using eqm
  rw [residues_iff,residues_iff,eq (by decide : Nat.Prime 2),eq (by decide : Nat.Prime 3),eq (by decide : Nat.Prime 5)]

end PrimorialTriples

namespace PrimorialTriples
open OMA.S_oeis_a374916

private def holes (i j p : ℕ) := Nat.primesLE p \ (j*i).primeFactors
private def fill (i j p : ℕ) := ∏ q ∈ holes i j p, q

theorem fill_pos (i j p : ℕ) : 0<fill i j p :=
  Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1).pos)

theorem fill_factors (i j p : ℕ) : (fill i j p).primeFactors = holes i j p :=
  Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1)

theorem fill_dvd (i j p : ℕ) : fill i j p ∣ primorial p := by
  rw [fill,primorial_eq_prod_primesLE]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset

theorem fill_works (i j p : ℕ) (hi : 0 < i) (hj : 0 < j) (bound : (j*i).primeFactors ⊆ Nat.primesLE p) :
    (fill i j p).Coprime i ∧ (fill i j p).Coprime j ∧ rad (j*i*fill i j p) = primorial p := by
  have non0 := Nat.mul_ne_zero hj.ne' hi.ne'
  have cop : (fill i j p).Coprime (j*i) := by
    apply (Nat.disjoint_primeFactors (fill_pos _ _ _).ne' non0).mp
    rw [fill_factors];exact Finset.sdiff_disjoint
  refine ⟨(Nat.coprime_mul_iff_right.mp cop).2,(Nat.coprime_mul_iff_right.mp cop).1,?_⟩
  rw [rad,Nat.primeFactors_mul non0 (fill_pos _ _ _).ne',fill_factors,holes,
    Finset.union_sdiff_of_subset bound,primorial_eq_prod_primesLE]

theorem present {p i j : ℕ} (hp : p.Prime) (miss : ¬p∣j*i) : p∣fill i j p := by
  apply Nat.dvd_of_mem_primeFactors
  rw [fill_factors]
  exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩,fun h => miss (Nat.dvd_of_mem_primeFactors h)⟩

theorem support_of_absence {x p : ℕ} (hx : 0<x) (hp : p.Prime)
    (prim : IsPrimorial (rad x)) (miss : ¬p∣x) :
    ∀ q ∈ x.primeFactors, q<p := by
  obtain ⟨t,ht⟩ := prim
  have E : x.primeFactors=Nat.primesLE t := by
    rw [←Nat.primeFactors_prod_primeFactors x,show ∏ q ∈ x.primeFactors, q = rad x from rfl,ht,primeFactors_primorial]
  have lt : t<p := by
    by_contra! le
    exact miss (Nat.dvd_of_mem_primeFactors (E ▸ Nat.mem_primesLE.mpr ⟨le,hp⟩))
  intro q h
  exact (Nat.mem_primesLE.mp (E ▸ h)).1.trans_lt lt

private theorem triple_pos (n : ℕ) : 0<v n*v (n+1)*v (n+2) :=
  Nat.mul_pos (Nat.mul_pos (consecutive_positive n).1 (consecutive_positive n).2) (consecutive_positive (n+1)).2

theorem pair_bound (p n : ℕ) (hp : p.Prime) (miss : ∀ j, n≤j → ¬p∣v j) :
    ∀ q ∈ (v n*v (n+1)).primeFactors, q<p := by
  have none : ¬p∣v n*v (n+1)*v (n+2) := by
    rw [hp.dvd_mul,hp.dvd_mul];exact fun h => h.elim (fun z => z.elim (miss n le_rfl) (miss _ (by omega))) (miss _ (by omega))
  intro q h
  have H : q ∣ v n*v (n+1)*v (n+2) := (Nat.dvd_of_mem_primeFactors h).trans (dvd_mul_right _ _)
  exact support_of_absence (triple_pos n) hp (triple n).2.2 none q
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,H,(triple_pos n).ne'⟩)

theorem stream_unbounded : ∀ B, ∃ n, B<v n := by
  intro B
  by_contra! ub
  let g : ℕ → Fin (B+1) := fun n => ⟨v n,Nat.lt_succ_of_le (ub n)⟩
  have inj : Function.Injective g := fun _ _ h => stream_injective (congrArg Fin.val h)
  exact (Infinite.not_finite (α:=ℕ)) (Finite.of_injective g inj)

theorem every_prime_repeats (p : ℕ) (hp : p.Prime) (N : ℕ) : ∃ n, N≤n ∧ p∣v n := by
  classical
  by_contra! miss
  let B := (Finset.range (N+2)).sup v
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max B p+1)
  have qB : B<q := by have := Nat.le_max_left B p;omega
  have qp : p<q := by have := Nat.le_max_right B p;omega
  have early {j : ℕ} (hj : j<N+2) : v j≤B := Finset.le_sup (f:=v) (Finset.mem_range.mpr hj)
  have never (j : ℕ) : ¬q∣v j := by
    by_cases hj : j<N+2
    · intro h
      exact (Nat.not_le_of_lt qB) ((Nat.le_of_dvd (consecutive_positive j).1 h).trans (early hj))
    · intro h
      have dv : q∣v j*v (j+1) := h.trans (dvd_mul_right _ _)
      have lt := pair_bound p j hp (fun t ht => miss t (by omega)) q
        (Nat.mem_primeFactors.mpr ⟨hprime,dv,Nat.mul_ne_zero (consecutive_positive j).1.ne' (consecutive_positive j).2.ne'⟩)
      omega
  obtain ⟨t,ht⟩ := stream_unbounded (max B (primorial q))
  have big : N+2≤t := by by_contra! hj; exact (Nat.not_le_of_lt ht) ((early hj).trans (Nat.le_max_left _ _))
  let n:=t-2
  have en : n+2=t := by dsimp [n];omega
  have lower : N≤n := by dsimp [n];omega
  let i:=v (n+1)
  let j:=v n
  have bound : (j*i).primeFactors ⊆ Nat.primesLE q := by
    intro s hs
    exact Nat.mem_primesLE.mpr ⟨(pair_bound p n hp (fun t ht => miss t (by omega)) s hs).le.trans qp.le,Nat.prime_of_mem_primeFactors hs⟩
  have cand := fill_works i j q (consecutive_positive n).2 (consecutive_positive n).1 bound
  have dv := present (i:=i) (j:=j) hprime (fun h => (hprime.dvd_mul.mp h).elim (never n) (never (n+1)))
  have fresh : fill i j q ∉ terms n := by
    intro h
    obtain ⟨k,_,eq⟩ := (in_prefix n _).mp h
    exact never k (eq ▸ dv)
  have ok : eligible (terms n) (fill i j q) := by
    unfold eligible
    rw [(first_two n).1,(first_two n).2]
    exact ⟨fill_pos _ _ _,fresh,cand.1,cand.2.1,q,cand.2.2⟩
  have le := (chosen n).2 ok
  rw [en] at le
  have small := Nat.le_of_dvd (primorial_pos q) (fill_dvd i j q)
  exact (Nat.not_le_of_lt ht) ((le.trans small).trans (Nat.le_max_right _ _))

end PrimorialTriples

namespace PrimorialTriples
open OMA.S_oeis_a374916

private theorem fac_of_primorial {z t : ℕ} (h : rad z=primorial t) :
    z.primeFactors=Nat.primesLE t := by
  rw [←Nat.primeFactors_prod_primeFactors z,show ∏ q ∈ z.primeFactors, q = rad z from rfl,h,primeFactors_primorial]

/-- All primorials from 6 onward occur at the first appearance of the corresponding largest prime. -/
theorem first_new_prime (p : ℕ) (hp : p.Prime) (p3 : 3≤p) :
    ∃ n : ℕ, (∀ k<n+2, ¬p∣v k) ∧ p∣v (n+2) ∧
      v (n+2)=fill (v (n+1)) (v n) p ∧ rad (v n*v (n+1)*v (n+2))=primorial p := by
  have ex : ∃ k, p∣v k := by obtain ⟨k,_,h⟩ := every_prime_repeats p hp 0;exact ⟨k,h⟩
  let k:=Nat.find ex
  have hit : p∣v k := Nat.find_spec ex
  have prior (i : ℕ) (hi : i<k) : ¬p∣v i := Nat.find_min ex hi
  have two : 2≤k := by
    by_contra! h
    interval_cases k <;> first | (change p∣1 at hit;have := Nat.le_of_dvd (by decide : 0<1) hit;omega)
                                | (change p∣2 at hit;have := Nat.le_of_dvd (by decide : 0<2) hit;omega)
  let n:=k-2
  have en : n+2=k := by dsimp [n];omega
  have old : ∀ j<n+2, ¬p∣v j := fun j hj => prior j (en ▸ hj)
  let a:=v n
  let b:=v (n+1)
  let c:=v (n+2)
  have cp : p∣c := by change p∣v (n+2); rwa [en]
  have abpos : 0<a*b := Nat.mul_pos (consecutive_positive n).1 (consecutive_positive n).2
  have cpos : 0<c := (consecutive_positive (n+1)).2
  have zpos := Nat.mul_pos abpos cpos
  have none : ¬p∣a*b := fun d => (hp.dvd_mul.mp d).elim (old n (by omega)) (old (n+1) (by omega))
  have bound : (a*b).primeFactors ⊆ Nat.primesLE p := by
    intro q h
    have prime := Nat.prime_of_mem_primeFactors h
    apply Nat.mem_primesLE.mpr
    refine ⟨?_,prime⟩
    by_cases eq : n=0
    · have E : a*b=2 := by dsimp [a,b];rw [eq];rfl
      rw [E] at h
      exact (Nat.le_of_dvd (by decide : 0<2) (Nat.dvd_of_mem_primeFactors h)).trans (by omega)
    · let d:=n-1
      have ed : d+1=n := by dsimp [d];omega
      have ea : v (d+1)=a := congrArg v ed
      have eb : v (d+2)=b := congrArg v (show d+2=n+1 by omega)
      have T := (triple d).2.2
      rw [ea,eb,mul_assoc] at T
      have non : ¬p∣v d*(a*b) := fun x => (hp.dvd_mul.mp x).elim (old d (by omega)) none
      have D : q∣v d*(a*b) := (Nat.dvd_of_mem_primeFactors h).trans (dvd_mul_left _ _)
      have pos := Nat.mul_pos (consecutive_positive d).1 abpos
      exact (support_of_absence pos hp T non q (Nat.mem_primeFactors.mpr ⟨prime,D,pos.ne'⟩)).le
  obtain ⟨t,H⟩ := (triple n).2.2
  change rad (a*b*c)=primorial t at H
  have F := fac_of_primorial H
  have pd : p∣a*b*c := cp.trans (dvd_mul_left _ _)
  have pt : p≤t := (Nat.mem_primesLE.mp (F ▸ Nat.mem_primeFactors.mpr ⟨hp,pd,zpos.ne'⟩)).1
  have work := fill_works b a p (consecutive_positive n).2 (consecutive_positive n).1 bound
  have has := present (i:=b) (j:=a) hp none
  have fresh : fill b a p∉terms n := by
    intro h
    obtain ⟨j,hj,eq⟩ := (in_prefix n _).mp h
    exact old j hj (eq ▸ has)
  have ok : eligible (terms n) (fill b a p) := by
    unfold eligible;rw [(first_two n).1,(first_two n).2];exact ⟨fill_pos _ _ _,fresh,work.1,work.2.1,p,work.2.2⟩
  have upper : c≤fill b a p := (chosen n).2 ok
  have sub : (fill b a p).primeFactors ⊆ c.primeFactors := by
    rw [fill_factors]
    intro q hq
    obtain ⟨small,missing⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp small
    have mem : q∈(a*b*c).primeFactors := F ▸ Nat.mem_primesLE.mpr ⟨le.trans pt,prime⟩
    have m := prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors mem)
    exact prime.mem_primeFactors (m.resolve_left (fun h => missing (prime.mem_primeFactors h abpos.ne'))) cpos.ne'
  have div := (Nat.prod_primeFactors_dvd_iff cpos.ne').mpr sub
  rw [fill_factors] at div
  have eq : c=fill b a p := Nat.le_antisymm upper (Nat.le_of_dvd cpos div)
  refine ⟨n,old,cp,eq,?_⟩
  change rad (a*b*c)=primorial p
  rw [eq];exact work.2.2

theorem every_primorial (p : ℕ) (hp : p.Prime) (p3 : 3≤p) :
    ∃ j : ℕ, 1≤j ∧ rad (a j*a (j+1)*a (j+2))=primorial p := by
  obtain ⟨n,_,_,_,H⟩ := first_new_prime p hp p3
  refine ⟨n+1,by omega,?_⟩
  simpa only [catalogue] using H

end PrimorialTriples

namespace OMA.R_oeis_a374916_R1
open OMA.S_oeis_a374916 PrimorialTriples

private theorem rad_pos (x : ℕ) : 0<rad x := Finset.prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)
private theorem rad_factors (x : ℕ) : (rad x).primeFactors = x.primeFactors := Nat.primeFactors_prod_primeFactors x
private theorem first_one : a 1=1 := rfl

private theorem lift_member {x : ℕ} (hx : 0<x) (mod : x%30∈residues)
    (claim : type_of% @OMA.S_oeis_a374916.main) : ∃ j, 2≤j ∧ a j=x := by
  obtain ⟨j,hj,eq⟩ := claim.2.2 (show x ∈ {m : ℕ | m = 1 ∨ 0 < m ∧ m%30∈residues} from Or.inr ⟨hx,mod⟩)
  have ne : j≠1 := by intro h;subst j;rw [first_one] at eq;rw [←eq] at mod;exact (by decide : ¬1%30∈residues) mod
  exact ⟨j,by change 1≤j at hj;omega,eq⟩

/-- Each admissible prime support makes a first appearance at its squarefree representative. -/
def H1 : Prop := ∀ x : ℕ, 0<x → x%30∈residues → ∃ j : ℕ, 2≤j ∧ a j = rad x

/-- Among terms in each support class that already occurs, the values are unbounded. -/
def H2 : Prop := ∀ i B : ℕ, 2 ≤ i → ∃ j : ℕ, 2≤j ∧ B<a j ∧ (a j).primeFactors=(a i).primeFactors

theorem necessary (claim : type_of% @OMA.S_oeis_a374916.main) : H1 ∧ H2 := by
  constructor
  · intro x hx mod
    exact lift_member (rad_pos x) ((classes_unchanged (rad_pos x) hx (rad_factors x)).mpr mod) claim
  · intro i B hi
    have H := maps_catalogue (show 1 ≤ i by omega)
    have ne : a i≠1 := fun eq => (by omega : i≠1) (catalogue_injective (show 1 ≤ i by omega) (show 1≤1 by decide) (eq.trans first_one.symm))
    obtain ⟨pos,res⟩ := H.resolve_left ne
    let y := (a i)^(B+1)
    have same : y.primeFactors=(a i).primeFactors := Nat.primeFactors_pow_succ _ _
    have yp : 0<y := pow_pos pos _
    obtain ⟨j,hj,eq⟩ := lift_member yp ((classes_unchanged yp pos same).mpr res) claim
    have larger : B<y := calc
      B < B+1 := by omega
      _ < 2^(B+1) := (B+1).lt_two_pow_self
      _ ≤ _ := Nat.pow_le_pow_left (by omega : 2≤a i) _
    exact ⟨j,hj,eq ▸ larger,eq ▸ same⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374916.main := by
  intro h1 h2
  refine ⟨maps_catalogue,catalogue_injective,?_⟩
  intro x hx
  rcases hx with eq|⟨xp,mod⟩
  · exact ⟨1,by decide,first_one.trans eq.symm⟩
  · obtain ⟨i,hi,eq⟩ := h1 x xp mod
    obtain ⟨j,hj,gt,same⟩ := h2 i x hi
    rw [eq,rad_factors] at same
    obtain ⟨k,hk,_,hit⟩ := catalogue_earlier j x (by omega) xp gt same.symm
    exact ⟨k,hk,hit⟩

end OMA.R_oeis_a374916_R1

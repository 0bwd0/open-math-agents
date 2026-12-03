import OMAStatements.S_mo_505998

/-!
For an on-curve triple, subtracting the two right sides makes the last
modulus a divisor of 64x²(x−1). This supplies a finite exhaustive search,
by taking both signs of every product of bounded prime powers. Away from the curve,
the prime itself divides the nonzero difference in the first congruence.

The earlier observation by @liquidk (Left to Solve desk note #604200)
treated the n = 34 entry. The argument here covers all eight fixed triples.
-/

namespace CongruentNumberTable

open OMA.S_mo_505998

private def defect (x : ℤ) := 64*x^2*(x-1)

private theorem divisorCriterion (n x k : ℤ) (hx : x ≠ 0) (hp : x ≠ n)
    (hm : x ≠ -n) (curve : k^2 = 64*(x^3-n^2*x)) (p : ℕ) (s : ℤ) :
    fits n x k p s ↔ p.Prime ∧ ∃ d : ℤ,
      d ∣ defect x ∧ s = 3*x+d ∧ k*p = (3*x+d)^2-4*n^2+3*x^2 := by
  have diff : k^2-64*(x^2-n^2*x) = defect x := by rw [curve]; unfold defect; ring
  constructor
  · rintro ⟨_, _, _, prime, _, square, divides⟩
    refine ⟨prime, s-3*x, diff ▸ divides, by ring, ?_⟩
    linear_combination -square
  · rintro ⟨prime, d, divides, rfl, eqn⟩
    refine ⟨hx, hp, hm, prime, by simp [curve], by linarith only [eqn], ?_⟩
    simpa only [add_sub_cancel_left, diff] using divides

private def signs (xs : List ℕ) : List ℤ :=
  xs.flatMap fun (a : ℕ) => [(a : ℤ), -(a : ℤ)]

private theorem signs_complete {d : ℤ} {xs : List ℕ} (hd : d.natAbs ∈ xs) :
    d ∈ signs xs := by
  apply List.mem_flatMap.mpr
  refine ⟨d.natAbs, hd, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Int.natCast_natAbs]
  rcases abs_choice d with h | h <;> omega

private def signedRange (b : ℤ) := signs (List.range (b.natAbs+1))

private theorem signedRange_complete {b d : ℤ} (hb : b ≠ 0) (hd : d ∣ b) :
    d ∈ signedRange b := by
  apply signs_complete
  exact List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (Int.natAbs_pos.mpr hb)
    (Int.natAbs_dvd_natAbs.mpr hd)))

private def primeFrom (n x k d : ℤ) : ℕ := (((3*x+d)^2-4*n^2+3*x^2)/k).toNat

private theorem recover (n x k d : ℤ) (p : ℕ) (hk : k ≠ 0)
    (eqn : k*p = (3*x+d)^2-4*n^2+3*x^2) : primeFrom n x k d = p := by
  simp only [primeFrom, ← eqn, Int.mul_ediv_cancel_left _ hk, Int.toNat_natCast]

private theorem finitePrimes (n x k : ℤ) (hn : 0 < n) :
    ∃ bound : ℕ, ∀ (p : ℕ) (s : ℤ), fits n x k p s → p ≤ bound := by
  by_cases curve : k^2 = 64*(x^3-n^2*x)
  · by_cases valid : x ≠ 0 ∧ x ≠ n ∧ x ≠ -n
    · obtain ⟨hx,hp,hm⟩ := valid
      have hk : k ≠ 0 := by
        intro hk
        have h : 64*x*(x-n)*(x+n) = 0 := calc
          _ = 64*(x^3-n^2*x) := by ring
          _ = k^2 := curve.symm
          _ = 0 := by simp [hk]
        rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact (mul_ne_zero (by norm_num) hx) h
          · exact hp (by omega)
        · exact hm (by omega)
      have hx1 : x ≠ 1 := by
        rintro rfl
        have hn2 : (2 : ℤ) ≤ n := by omega
        norm_num at curve
        nlinarith [sq_nonneg k, mul_self_le_mul_self (by norm_num : (0 : ℤ) ≤ 2) hn2]
      have hb : defect x ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)) (sub_ne_zero.mpr hx1)
      refine ⟨((signedRange (defect x)).map (primeFrom n x k)).sum, ?_⟩
      intro p s h
      obtain ⟨_, d, hd, _, eqn⟩ := (divisorCriterion n x k hx hp hm curve p s).mp h
      apply List.le_sum_of_mem
      exact List.mem_map.mpr ⟨d, signedRange_complete hb hd, recover n x k d p hk eqn⟩
    · refine ⟨0, fun p s h => (valid ⟨h.1, h.2.1, h.2.2.1⟩).elim⟩
  · refine ⟨(k^2-64*(x^3-n^2*x)).natAbs, ?_⟩
    intro p s h
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr curve))
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h.2.2.2.2.1

private def rowFacts (r : Row) : Prop :=
  r.x ≠ 0 ∧ r.x ≠ r.n ∧ r.x ≠ -r.n ∧ r.k ≠ 0 ∧ defect r.x ≠ 0 ∧
  r.k^2 = 64*(r.x^3-r.n^2*r.x) ∧ r.k = 8*(r.k/8) ∧ (r.k/8)^2 = r.x^3-r.n^2*r.x

private instance (r : Row) : Decidable (rowFacts r) := by unfold rowFacts; infer_instance

private def coversTest (r : Row) (d : ℤ) : Bool :=
  let s := 3*r.x+d
  let p := primeFrom r.n r.x r.k d
  if r.k*p ≠ s^2-4*r.n^2+3*r.x^2 then true
  else if (p,s) ∈ r.solutions then true
  else if p < 2 then true
  else (List.range 32).any fun q => decide (2 ≤ q ∧ q < p ∧ q ∣ p)

-- Prime powers for |64x²(x−1)| at each reported x.
private def factors : ℤ → List (ℕ × ℕ)
  | -4 => [(2,10),(5,1)]
  | -2 => [(2,8),(3,1)]
  | 12 => [(2,10),(3,2),(11,1)]
  | 18 => [(2,8),(3,4),(17,1)]
  | -9 => [(2,7),(3,4),(5,1)]
  | -16 => [(2,14),(17,1)]
  | -25 => [(2,7),(5,4),(13,1)]
  | _ => []

private def factorValue (fs : List (ℕ × ℕ)) := (fs.map fun a => a.1^a.2).prod

private def divisorsOf : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e) :: fs =>
    let rest := divisorsOf fs
    (List.range (e+1)).flatMap fun j => rest.map fun t => p^j*t

private theorem divisorsOf_complete (fs : List (ℕ × ℕ)) (hp : ∀ a ∈ fs, a.1.Prime)
    {d : ℕ} (hd : d ∣ factorValue fs) : d ∈ divisorsOf fs := by
  induction fs generalizing d with
  | nil =>
    change d ∣ 1 at hd
    simp [divisorsOf, Nat.dvd_one.mp hd]
  | cons a fs ih =>
    obtain ⟨p,e⟩ := a
    change d ∣ p^e * factorValue fs at hd
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (hp (p,e) (by simp))).mp hu
    apply List.mem_flatMap.mpr
    exact ⟨i, List.mem_range.mpr (by omega), List.mem_map.mpr
      ⟨v, ih (fun a ha => hp a (List.mem_cons_of_mem _ ha)) hv, rfl⟩⟩

private def factored (r : Row) : Bool :=
  decide (factorValue (factors r.x) = (defect r.x).natAbs) &&
    (factors r.x).all fun a => decide a.1.Prime

private def coversRow (r : Row) :=
  (signs (divisorsOf (factors r.x))).all (coversTest r)

private def primes : List ℕ := [2,3,19,29,47,569,619,857,2837,6203,22727]

private theorem listedPrime {p : ℕ} (hp : p ∈ primes) : p.Prime := by
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def equations (r : Row) (p : ℕ) (s : ℤ) : Prop :=
  p ∈ primes ∧ (p : ℤ) ∣ r.k^2-64*(r.x^3-r.n^2*r.x) ∧
    s^2 = r.k*p+4*r.n^2-3*r.x^2 ∧ s-3*r.x ∣ r.k^2-64*(r.x^2-r.n^2*r.x)

private instance (r : Row) (p : ℕ) (s : ℤ) : Decidable (equations r p s) := by
  unfold equations
  infer_instance

private def soundRow (r : Row) :=
  r.solutions.all fun z => decide (equations r z.1 z.2)

set_option maxRecDepth 32000 in
private theorem certificate : rows.all (fun r => decide (rowFacts r) && factored r && coversRow r && soundRow r) = true := by
  decide +kernel

private theorem classify (r : Row) (hr : r ∈ rows) :
    (∃ y : ℤ, r.k = 8*y ∧ y^2 = r.x^3-r.n^2*r.x) ∧
    ∀ (p : ℕ) (s : ℤ), fits r.n r.x r.k p s ↔ (p,s) ∈ r.solutions := by
  have h := List.all_eq_true.mp certificate r hr
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨facts, fact⟩, full⟩, sound⟩ := h
  obtain ⟨hx,hp,hm,hk,hb,curve,scale,point⟩ := of_decide_eq_true facts
  refine ⟨⟨r.k/8,scale,point⟩, ?_⟩
  intro p s
  constructor
  · intro fitsRow
    obtain ⟨prime, d, hd, rfl, eqn⟩ := (divisorCriterion _ _ _ hx hp hm curve p s).mp fitsRow
    simp only [factored, Bool.and_eq_true, decide_eq_true_eq] at fact
    obtain ⟨val, factorPrimes⟩ := fact
    have dm := Int.natAbs_dvd_natAbs.mpr hd
    rw [← val] at dm
    have inds := divisorsOf_complete _ (fun a ha => of_decide_eq_true (List.all_eq_true.mp factorPrimes a ha)) dm
    have check := List.all_eq_true.mp full d (signs_complete inds)
    change coversTest r d = true at check
    by_contra missing
    have hasFactor : (List.range 32).any (fun q => decide (2 ≤ q ∧ q < p ∧ q ∣ p)) = true := by
      simpa [coversTest, recover _ _ _ _ _ hk eqn, eqn, missing, Nat.not_lt.mpr prime.two_le] using check
    obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hasFactor
    obtain ⟨larger, smaller, divides⟩ := of_decide_eq_true hq
    rcases (Nat.dvd_prime prime).mp divides with h | h <;> omega
  · intro listed
    obtain ⟨pIn, first, sq, last⟩ := of_decide_eq_true (List.all_eq_true.mp sound (p,s) listed)
    exact ⟨hx, hp, hm, listedPrime pIn, first, sq, last⟩

end CongruentNumberTable

theorem OMA.solution : type_of% @OMA.S_mo_505998.main :=
  ⟨CongruentNumberTable.finitePrimes, CongruentNumberTable.divisorCriterion, CongruentNumberTable.classify⟩


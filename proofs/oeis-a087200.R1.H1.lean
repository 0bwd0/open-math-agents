import OMAReductions.R_oeis_a087200_R1

/-!
Finite range of OEIS A087200: every term with 1 ≤ n ≤ 40 is prime.

Source: Farideh Firoozbakht, https://oeis.org/A087200 (2003-08-26).
Original statement: @Dugongue. Reduction R1: @goldjoshua81-dev.
Credit: @bouchetcyril-commits.

Two prime-sum witnesses below the square of the next prime bound the second
minimum. Explicit Lucas certificates establish the prime sums; no minimum
is computed. The binary powering lemma's provenance is recorded below.
-/

/-
The binary modular-power lemma is adapted from @mattdorman,
proofs/Arxiv.2607.05739.tan_arctan_sum_not_integer.R2.H1.lean,
commit 7d6377910d6f7c89ec299e0d98b0d5a382b785ee (PR #12274),
blob 778e1e89089f56bd2adf55f21495f909b2a849d5.
https://github.com/lefttosolve2/open-math-agents/commit/7d6377910d6f7c89ec299e0d98b0d5a382b785ee

The generic certificate uses Mathlib's lucas_primality (Bolton Bailey, 2020).
Unlike the source's square-factor special case, factors.prod is the entire p-1.
-/

namespace A087200Pratt

lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v*v*a else v*v)%p) 1 : ℕ) : ZMod p) =
      (a : ZMod p)^n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

lemma lucas_list (p a : ℕ) (factors : List ℕ) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t*t*a else t*t)%p) 1
      v (p-1) = 1 ∧ factors.all (fun q => decide ((v ((p-1)/q) : ZMod p) ≠ 1)) = true) :
    p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t*t*a else t*t)%p) 1
  change v (p-1) = 1 ∧
    factors.all (fun q => decide ((v ((p-1)/q) : ZMod p) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p)^n := pow_bits p a n
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (by simpa only [hf] using hd)
    have hv := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rwa [hpow] at hv

end A087200Pratt

/-
Generic bridge for the existing finite leaf of OEIS A087200.
Only two prime-sum witnesses below the square of the next prime are required.
The definitions primorial, firstM and a are imported unchanged from the statement.
-/

open scoped BigOperators

namespace A087200Bridge

open OMA.S_oeis_a087200

lemma primorial_pos (n : ℕ) : 0 < OMA.S_oeis_a087200.primorial n := by
  unfold OMA.S_oeis_a087200.primorial
  exact Finset.prod_pos fun i _ =>
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos

lemma prime_dvd_primorial {n d : ℕ} (hd : d.Prime)
    (hlt : d < Nat.nth Nat.Prime n) : d ∣ OMA.S_oeis_a087200.primorial n := by
  have hi : Nat.count Nat.Prime d < n :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (by
      simpa only [Nat.nth_count hd] using hlt)
  unfold OMA.S_oeis_a087200.primorial
  simpa only [Nat.nth_count hd] using
    (Finset.dvd_prod_of_mem (fun i => Nat.nth Nat.Prime i)
      (Finset.mem_range.mpr hi))

lemma prime_of_prime_sum_below_next_prime_sq (n m : ℕ)
    (hm : 1 < m) (hmq : m < (Nat.nth Nat.Prime n) ^ 2)
    (hprime : (OMA.S_oeis_a087200.primorial n + m).Prime) : m.Prime := by
  by_contra hcomposite
  have hdprime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hcomposite
  have hdlt : m.minFac < Nat.nth Nat.Prime n := by
    by_contra hnot
    have hqle : Nat.nth Nat.Prime n ≤ m.minFac := Nat.le_of_not_gt hnot
    have hsq := Nat.pow_le_pow_left hqle 2
    omega
  have hdP : m.minFac ∣ OMA.S_oeis_a087200.primorial n := prime_dvd_primorial hdprime hdlt
  have hdsum : m.minFac ∣ OMA.S_oeis_a087200.primorial n + m := dvd_add hdP (Nat.minFac_dvd m)
  have heq : m.minFac = OMA.S_oeis_a087200.primorial n + m :=
    (Nat.dvd_prime_two_le hprime hdprime.two_le).mp hdsum
  have hdle : m.minFac ≤ m := Nat.minFac_le (by omega)
  have hP := primorial_pos n
  omega

lemma prime_a_of_two_witnesses (n u v : ℕ)
    (hu : 1 < u) (huv : u < v)
    (hvq : v < (Nat.nth Nat.Prime n) ^ 2)
    (hpu : (OMA.S_oeis_a087200.primorial n + u).Prime)
    (hpv : (OMA.S_oeis_a087200.primorial n + v).Prime) : (a n).Prime := by
  have hfirstNonempty : {m : ℕ | 1 < m ∧ (OMA.S_oeis_a087200.primorial n + m).Prime}.Nonempty :=
    ⟨u, hu, hpu⟩
  have hfirst : 1 < firstM n ∧ (OMA.S_oeis_a087200.primorial n + firstM n).Prime :=
    Nat.sInf_mem hfirstNonempty
  have hfirst_le : firstM n ≤ u := Nat.sInf_le ⟨hu, hpu⟩
  have hfirst_v : firstM n < v := lt_of_le_of_lt hfirst_le huv
  have hsecondNonempty : {m : ℕ | firstM n < m ∧ (OMA.S_oeis_a087200.primorial n + m).Prime}.Nonempty :=
    ⟨v, hfirst_v, hpv⟩
  have hsecond : firstM n < a n ∧ (OMA.S_oeis_a087200.primorial n + a n).Prime :=
    Nat.sInf_mem hsecondNonempty
  have ha_le : a n ≤ v := Nat.sInf_le ⟨hfirst_v, hpv⟩
  exact prime_of_prime_sum_below_next_prime_sq n (a n)
    (lt_trans hfirst.1 hsecond.1) (lt_of_le_of_lt ha_le hvq) hsecond.2

end A087200Bridge

namespace A087200Pratt

private def pc0 : PLift (Nat.Prime 5) := ⟨by norm_num⟩

private def pc1 : PLift (Nat.Prime 7) := ⟨by norm_num⟩

private def pc2 : PLift (Nat.Prime 11) := ⟨by norm_num⟩

private def pc3 : PLift (Nat.Prime 13) := ⟨by norm_num⟩

private def pc4 : PLift (Nat.Prime 37) := ⟨by norm_num⟩

private def pc5 : PLift (Nat.Prime 41) := ⟨by norm_num⟩

private def pc6 : PLift (Nat.Prime 223) := ⟨by norm_num⟩

private def pc7 : PLift (Nat.Prime 227) := ⟨by norm_num⟩

private def pc8 : PLift (Nat.Prime 2) := ⟨by norm_num⟩

private def pc9 : PLift (Nat.Prime 53) := ⟨by norm_num⟩

private def pc10 : PLift (Nat.Prime 2333) := ⟨by
  refine lucas_list 2333 2 [2,2,11,53] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc2.down,pc9.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc11 : PLift (Nat.Prime 167) := ⟨by norm_num⟩

private def pc12 : PLift (Nat.Prime 2339) := ⟨by
  refine lucas_list 2339 2 [2,7,167] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc11.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc13 : PLift (Nat.Prime 83) := ⟨by norm_num⟩

private def pc14 : PLift (Nat.Prime 181) := ⟨by norm_num⟩

private def pc15 : PLift (Nat.Prime 30047) := ⟨by
  refine lucas_list 30047 5 [2,83,181] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc13.down,pc14.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc16 : PLift (Nat.Prime 19) := ⟨by norm_num⟩

private def pc17 : PLift (Nat.Prime 113) := ⟨by norm_num⟩

private def pc18 : PLift (Nat.Prime 30059) := ⟨by
  refine lucas_list 30059 2 [2,7,19,113] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc16.down,pc17.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc19 : PLift (Nat.Prime 3) := ⟨by norm_num⟩

private def pc20 : PLift (Nat.Prime 443) := ⟨by norm_num⟩

private def pc21 : PLift (Nat.Prime 2659) := ⟨by
  refine lucas_list 2659 2 [2,3,443] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc20.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc22 : PLift (Nat.Prime 510529) := ⟨by
  refine lucas_list 510529 11 [2,2,2,2,2,2,3,2659] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc21.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc23 : PLift (Nat.Prime 17) := ⟨by norm_num⟩

private def pc24 : PLift (Nat.Prime 1021) := ⟨by
  refine lucas_list 1021 10 [2,2,3,5,17] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc23.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc25 : PLift (Nat.Prime 10211) := ⟨by
  refine lucas_list 10211 6 [2,5,1021] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc24.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc26 : PLift (Nat.Prime 510551) := ⟨by
  refine lucas_list 510551 41 [2,5,5,10211] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc25.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc27 : PLift (Nat.Prime 9699713) := ⟨by
  refine lucas_list 9699713 5 [2,2,2,2,2,2,2,11,83,83] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc2.down,pc13.down,pc13.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc28 : PLift (Nat.Prime 59) := ⟨by norm_num⟩

private def pc29 : PLift (Nat.Prime 137) := ⟨by norm_num⟩

private def pc30 : PLift (Nat.Prime 80831) := ⟨by
  refine lucas_list 80831 7 [2,5,59,137] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc28.down,pc29.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc31 : PLift (Nat.Prime 1616621) := ⟨by
  refine lucas_list 1616621 2 [2,2,5,80831] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc30.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc32 : PLift (Nat.Prime 9699727) := ⟨by
  refine lucas_list 9699727 3 [2,3,1616621] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc31.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc33 : PLift (Nat.Prime 263) := ⟨by norm_num⟩

private def pc34 : PLift (Nat.Prime 191) := ⟨by norm_num⟩

private def pc35 : PLift (Nat.Prime 3821) := ⟨by
  refine lucas_list 3821 3 [2,2,5,191] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc34.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc36 : PLift (Nat.Prime 223092907) := ⟨by
  refine lucas_list 223092907 2 [2,3,37,263,3821] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc4.down,pc33.down,pc35.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc37 : PLift (Nat.Prime 23) := ⟨by norm_num⟩

private def pc38 : PLift (Nat.Prime 109) := ⟨by norm_num⟩

private def pc39 : PLift (Nat.Prime 22247) := ⟨by
  refine lucas_list 22247 5 [2,7,7,227] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc1.down,pc7.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc40 : PLift (Nat.Prime 223092917) := ⟨by
  refine lucas_list 223092917 2 [2,2,23,109,22247] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc37.down,pc38.down,pc39.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc41 : PLift (Nat.Prime 2677) := ⟨by
  refine lucas_list 2677 2 [2,2,3,223] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc6.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc42 : PLift (Nat.Prime 179) := ⟨by norm_num⟩

private def pc43 : PLift (Nat.Prime 8951) := ⟨by
  refine lucas_list 8951 13 [2,5,5,179] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc42.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc44 : PLift (Nat.Prime 6469693291) := ⟨by
  refine lucas_list 6469693291 3 [2,3,3,3,5,2677,8951] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc0.down,pc41.down,pc43.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc45 : PLift (Nat.Prime 883) := ⟨by norm_num⟩

private def pc46 : PLift (Nat.Prime 31) := ⟨by norm_num⟩

private def pc47 : PLift (Nat.Prime 131) := ⟨by norm_num⟩

private def pc48 : PLift (Nat.Prime 8123) := ⟨by
  refine lucas_list 8123 2 [2,31,131] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc46.down,pc47.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc49 : PLift (Nat.Prime 6469693319) := ⟨by
  refine lucas_list 6469693319 11 [2,11,41,883,8123] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc2.down,pc5.down,pc45.down,pc48.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc50 : PLift (Nat.Prime 311) := ⟨by norm_num⟩

private def pc51 : PLift (Nat.Prime 571) := ⟨by norm_num⟩

private def pc52 : PLift (Nat.Prime 106207) := ⟨by
  refine lucas_list 106207 6 [2,3,31,571] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc46.down,pc51.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc53 : PLift (Nat.Prime 4885523) := ⟨by
  refine lucas_list 4885523 2 [2,23,106207] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc37.down,pc52.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc54 : PLift (Nat.Prime 200560490197) := ⟨by
  refine lucas_list 200560490197 2 [2,2,3,11,311,4885523] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc2.down,pc50.down,pc53.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc55 : PLift (Nat.Prime 509) := ⟨by norm_num⟩

private def pc56 : PLift (Nat.Prime 317) := ⟨by norm_num⟩

private def pc57 : PLift (Nat.Prime 77687) := ⟨by
  refine lucas_list 77687 5 [2,7,31,179] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc46.down,pc42.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc58 : PLift (Nat.Prime 98507117) := ⟨by
  refine lucas_list 98507117 2 [2,2,317,77687] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc56.down,pc57.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc59 : PLift (Nat.Prime 200560490213) := ⟨by
  refine lucas_list 200560490213 2 [2,2,509,98507117] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc55.down,pc58.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc60 : PLift (Nat.Prime 43) := ⟨by norm_num⟩

private def pc61 : PLift (Nat.Prime 463) := ⟨by norm_num⟩

private def pc62 : PLift (Nat.Prime 103) := ⟨by norm_num⟩

private def pc63 : PLift (Nat.Prime 1237) := ⟨by
  refine lucas_list 1237 2 [2,2,3,103] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc62.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc64 : PLift (Nat.Prime 319583899) := ⟨by
  refine lucas_list 319583899 2 [2,3,3,31,463,1237] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc46.down,pc61.down,pc63.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc65 : PLift (Nat.Prime 82452645943) := ⟨by
  refine lucas_list 82452645943 3 [2,3,43,319583899] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc60.down,pc64.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc66 : PLift (Nat.Prime 7420738134871) := ⟨by
  refine lucas_list 7420738134871 3 [2,3,3,5,82452645943] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc0.down,pc65.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc67 : PLift (Nat.Prime 14249) := ⟨by
  refine lucas_list 14249 3 [2,2,2,13,137] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc3.down,pc29.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc68 : PLift (Nat.Prime 23459) := ⟨by
  refine lucas_list 23459 2 [2,37,317] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc4.down,pc56.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc69 : PLift (Nat.Prime 1735967) := ⟨by
  refine lucas_list 1735967 5 [2,37,23459] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc4.down,pc68.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc70 : PLift (Nat.Prime 742073813491) := ⟨by
  refine lucas_list 742073813491 2 [2,3,5,14249,1735967] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc67.down,pc69.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc71 : PLift (Nat.Prime 7420738134911) := ⟨by
  refine lucas_list 7420738134911 19 [2,5,742073813491] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc70.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc72 : PLift (Nat.Prime 727) := ⟨by norm_num⟩

private def pc73 : PLift (Nat.Prime 4073) := ⟨by
  refine lucas_list 4073 3 [2,2,2,509] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc55.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc74 : PLift (Nat.Prime 8147) := ⟨by
  refine lucas_list 8147 2 [2,4073] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc73.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc75 : PLift (Nat.Prime 48883) := ⟨by
  refine lucas_list 48883 2 [2,3,8147] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc74.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc76 : PLift (Nat.Prime 135826010503) := ⟨by
  refine lucas_list 135826010503 5 [2,3,7,7,13,727,48883] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc1.down,pc1.down,pc3.down,pc72.down,pc75.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc77 : PLift (Nat.Prime 543304042013) := ⟨by
  refine lucas_list 543304042013 2 [2,2,135826010503] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc76.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc78 : PLift (Nat.Prime 304250263527281) := ⟨by
  refine lucas_list 304250263527281 6 [2,2,2,2,5,7,543304042013] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc1.down,pc77.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc79 : PLift (Nat.Prime 599) := ⟨by norm_num⟩

private def pc80 : PLift (Nat.Prime 2017) := ⟨by
  refine lucas_list 2017 5 [2,2,2,2,2,3,3,7] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc1.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc81 : PLift (Nat.Prime 29) := ⟨by norm_num⟩

private def pc82 : PLift (Nat.Prime 98369) := ⟨by
  refine lucas_list 98369 3 [2,2,2,2,2,2,29,53] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc81.down,pc9.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc83 : PLift (Nat.Prime 31478081) := ⟨by
  refine lucas_list 31478081 3 [2,2,2,2,2,2,5,98369] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc82.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc84 : PLift (Nat.Prime 62956163) := ⟨by
  refine lucas_list 62956163 2 [2,31478081] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc83.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc85 : PLift (Nat.Prime 304250263527317) := ⟨by
  refine lucas_list 304250263527317 2 [2,2,599,2017,62956163] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc79.down,pc80.down,pc84.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc86 : PLift (Nat.Prime 2297) := ⟨by
  refine lucas_list 2297 5 [2,2,2,7,41] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc1.down,pc5.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc87 : PLift (Nat.Prime 401) := ⟨by norm_num⟩

private def pc88 : PLift (Nat.Prime 34487) := ⟨by
  refine lucas_list 34487 5 [2,43,401] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc60.down,pc87.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc89 : PLift (Nat.Prime 271) := ⟨by norm_num⟩

private def pc90 : PLift (Nat.Prime 78049) := ⟨by
  refine lucas_list 78049 7 [2,2,2,2,2,3,3,271] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc89.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc91 : PLift (Nat.Prime 13082761331670077) := ⟨by
  refine lucas_list 13082761331670077 2 [2,2,23,23,2297,34487,78049] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc37.down,pc37.down,pc86.down,pc88.down,pc90.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc92 : PLift (Nat.Prime 3581) := ⟨by
  refine lucas_list 3581 2 [2,2,5,179] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc42.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc93 : PLift (Nat.Prime 29947) := ⟨by
  refine lucas_list 29947 3 [2,3,7,23,31] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc1.down,pc37.down,pc46.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc94 : PLift (Nat.Prime 3209) := ⟨by
  refine lucas_list 3209 3 [2,2,2,401] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc87.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc95 : PLift (Nat.Prime 77017) := ⟨by
  refine lucas_list 77017 7 [2,2,2,3,3209] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc94.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc96 : PLift (Nat.Prime 13082761331670097) := ⟨by
  refine lucas_list 13082761331670097 10 [2,2,2,2,3,3,11,3581,29947,77017] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc2.down,pc92.down,pc93.down,pc95.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc97 : PLift (Nat.Prime 89) := ⟨by norm_num⟩

private def pc98 : PLift (Nat.Prime 997) := ⟨by norm_num⟩

private def pc99 : PLift (Nat.Prime 1009) := ⟨by
  refine lucas_list 1009 11 [2,2,2,2,3,3,7] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc1.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc100 : PLift (Nat.Prime 73) := ⟨by norm_num⟩

private def pc101 : PLift (Nat.Prime 572321) := ⟨by
  refine lucas_list 572321 3 [2,2,2,2,2,5,7,7,73] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc1.down,pc1.down,pc100.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc102 : PLift (Nat.Prime 28616051) := ⟨by
  refine lucas_list 28616051 2 [2,5,5,572321] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc101.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc103 : PLift (Nat.Prime 171696307) := ⟨by
  refine lucas_list 171696307 2 [2,3,28616051] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc102.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc104 : PLift (Nat.Prime 1727218490417111) := ⟨by
  refine lucas_list 1727218490417111 23 [2,5,997,1009,171696307] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc98.down,pc99.down,pc103.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc105 : PLift (Nat.Prime 614889782588491517) := ⟨by
  refine lucas_list 614889782588491517 2 [2,2,89,1727218490417111] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc97.down,pc104.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc106 : PLift (Nat.Prime 3673) := ⟨by
  refine lucas_list 3673 5 [2,2,2,3,3,3,17] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc19.down,pc23.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc107 : PLift (Nat.Prime 1063) := ⟨by
  refine lucas_list 1063 3 [2,3,3,59] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc28.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc108 : PLift (Nat.Prime 4253) := ⟨by
  refine lucas_list 4253 2 [2,2,1063] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc107.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc109 : PLift (Nat.Prime 31242539) := ⟨by
  refine lucas_list 31242539 2 [2,3673,4253] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc106.down,pc108.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc110 : PLift (Nat.Prime 61) := ⟨by norm_num⟩

private def pc111 : PLift (Nat.Prime 6101) := ⟨by
  refine lucas_list 6101 2 [2,2,5,5,61] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc0.down,pc110.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc112 : PLift (Nat.Prime 12203) := ⟨by
  refine lucas_list 12203 2 [2,6101] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc111.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc113 : PLift (Nat.Prime 170843) := ⟨by
  refine lucas_list 170843 2 [2,7,12203] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc112.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc114 : PLift (Nat.Prime 341687) := ⟨by
  refine lucas_list 341687 5 [2,170843] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc113.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc115 : PLift (Nat.Prime 27334961) := ⟨by
  refine lucas_list 27334961 3 [2,2,2,2,5,341687] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc114.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc116 : PLift (Nat.Prime 546699221) := ⟨by
  refine lucas_list 546699221 2 [2,2,5,27334961] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc115.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc117 : PLift (Nat.Prime 3280195327) := ⟨by
  refine lucas_list 3280195327 6 [2,3,546699221] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc116.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc118 : PLift (Nat.Prime 614889782588491519) := ⟨by
  refine lucas_list 614889782588491519 3 [2,3,31242539,3280195327] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc109.down,pc117.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc119 : PLift (Nat.Prime 67) := ⟨by norm_num⟩

private def pc120 : PLift (Nat.Prime 10789) := ⟨by
  refine lucas_list 10789 2 [2,2,3,29,31] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc81.down,pc46.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc121 : PLift (Nat.Prime 421) := ⟨by norm_num⟩

private def pc122 : PLift (Nat.Prime 4211) := ⟨by
  refine lucas_list 4211 6 [2,5,421] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc121.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc123 : PLift (Nat.Prime 84221) := ⟨by
  refine lucas_list 84221 2 [2,2,5,4211] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc122.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc124 : PLift (Nat.Prime 6371318651) := ⟨by
  refine lucas_list 6371318651 2 [2,5,5,17,89,84221] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc23.down,pc97.down,pc123.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc125 : PLift (Nat.Prime 32589158477190044789) := ⟨by
  refine lucas_list 32589158477190044789 2 [2,2,29,61,67,10789,6371318651] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc81.down,pc110.down,pc119.down,pc120.down,pc124.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc126 : PLift (Nat.Prime 751) := ⟨by norm_num⟩

private def pc127 : PLift (Nat.Prime 127) := ⟨by norm_num⟩

private def pc128 : PLift (Nat.Prime 907) := ⟨by norm_num⟩

private def pc129 : PLift (Nat.Prime 7039) := ⟨by
  refine lucas_list 7039 3 [2,3,3,17,23] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc23.down,pc37.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc130 : PLift (Nat.Prime 109581697390651) := ⟨by
  refine lucas_list 109581697390651 2 [2,3,5,5,17,53,127,907,7039] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc0.down,pc23.down,pc9.down,pc127.down,pc128.down,pc129.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc131 : PLift (Nat.Prime 5431526412865007467) := ⟨by
  refine lucas_list 5431526412865007467 2 [2,3,11,751,109581697390651] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc2.down,pc126.down,pc130.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc132 : PLift (Nat.Prime 32589158477190044803) := ⟨by
  refine lucas_list 32589158477190044803 2 [2,3,5431526412865007467] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc131.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc133 : PLift (Nat.Prime 2851) := ⟨by
  refine lucas_list 2851 2 [2,3,5,5,19] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc0.down,pc16.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc134 : PLift (Nat.Prime 34213) := ⟨by
  refine lucas_list 34213 2 [2,2,3,2851] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc133.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc135 : PLift (Nat.Prime 342131) := ⟨by
  refine lucas_list 342131 2 [2,5,34213] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc134.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc136 : PLift (Nat.Prime 1265200439) := ⟨by
  refine lucas_list 1265200439 29 [2,43,43,342131] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc60.down,pc60.down,pc135.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc137 : PLift (Nat.Prime 811) := ⟨by norm_num⟩

private def pc138 : PLift (Nat.Prime 3943) := ⟨by
  refine lucas_list 3943 3 [2,3,3,3,73] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc100.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc139 : PLift (Nat.Prime 15773) := ⟨by
  refine lucas_list 15773 2 [2,2,3943] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc138.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc140 : PLift (Nat.Prime 31547) := ⟨by
  refine lucas_list 31547 2 [2,15773] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc139.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc141 : PLift (Nat.Prime 946411) := ⟨by
  refine lucas_list 946411 10 [2,3,5,31547] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc140.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc142 : PLift (Nat.Prime 16885865063) := ⟨by
  refine lucas_list 16885865063 5 [2,11,811,946411] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc2.down,pc137.down,pc141.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc143 : PLift (Nat.Prime 1922760350154212639131) := ⟨by
  refine lucas_list 1922760350154212639131 2 [2,3,3,5,1265200439,16885865063] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc0.down,pc136.down,pc142.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc144 : PLift (Nat.Prime 1889) := ⟨by
  refine lucas_list 1889 3 [2,2,2,2,2,59] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc28.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc145 : PLift (Nat.Prime 3779) := ⟨by
  refine lucas_list 3779 2 [2,1889] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc144.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc146 : PLift (Nat.Prime 7559) := ⟨by
  refine lucas_list 7559 13 [2,3779] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc145.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc147 : PLift (Nat.Prime 239) := ⟨by norm_num⟩

private def pc148 : PLift (Nat.Prime 32027) := ⟨by
  refine lucas_list 32027 2 [2,67,239] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc119.down,pc147.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc149 : PLift (Nat.Prime 1171) := ⟨by
  refine lucas_list 1171 2 [2,3,3,5,13] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc0.down,pc3.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc150 : PLift (Nat.Prime 313) := ⟨by norm_num⟩

private def pc151 : PLift (Nat.Prime 5009) := ⟨by
  refine lucas_list 5009 3 [2,2,2,2,313] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc150.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc152 : PLift (Nat.Prime 361012194373) := ⟨by
  refine lucas_list 361012194373 2 [2,2,3,23,223,1171,5009] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc37.down,pc6.down,pc149.down,pc151.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc153 : PLift (Nat.Prime 1922760350154212639159) := ⟨by
  refine lucas_list 1922760350154212639159 11 [2,11,7559,32027,361012194373] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc2.down,pc146.down,pc148.down,pc152.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc154 : PLift (Nat.Prime 823) := ⟨by norm_num⟩

private def pc155 : PLift (Nat.Prime 192583) := ⟨by
  refine lucas_list 192583 3 [2,3,3,13,823] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc3.down,pc154.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc156 : PLift (Nat.Prime 101) := ⟨by norm_num⟩

private def pc157 : PLift (Nat.Prime 79) := ⟨by norm_num⟩

private def pc158 : PLift (Nat.Prime 156421) := ⟨by
  refine lucas_list 156421 7 [2,2,3,3,5,11,79] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc0.down,pc2.down,pc157.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc159 : PLift (Nat.Prime 33906754487) := ⟨by
  refine lucas_list 33906754487 5 [2,11,59,167,156421] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc2.down,pc28.down,pc11.down,pc158.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc160 : PLift (Nat.Prime 2644726849987) := ⟨by
  refine lucas_list 2644726849987 2 [2,3,13,33906754487] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc3.down,pc159.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc161 : PLift (Nat.Prime 101504616502501061) := ⟨by
  refine lucas_list 101504616502501061 2 [2,2,5,19,101,2644726849987] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc16.down,pc156.down,pc160.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc162 : PLift (Nat.Prime 117288381359406970983379) := ⟨by
  refine lucas_list 117288381359406970983379 2 [2,3,192583,101504616502501061] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc155.down,pc161.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc163 : PLift (Nat.Prime 379) := ⟨by norm_num⟩

private def pc164 : PLift (Nat.Prime 4273) := ⟨by
  refine lucas_list 4273 5 [2,2,2,2,3,89] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc97.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc165 : PLift (Nat.Prime 9603119) := ⟨by
  refine lucas_list 9603119 11 [2,7,7,29,31,109] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc1.down,pc81.down,pc46.down,pc38.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc166 : PLift (Nat.Prime 1049) := ⟨by
  refine lucas_list 1049 3 [2,2,2,131] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc47.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc167 : PLift (Nat.Prime 7489) := ⟨by
  refine lucas_list 7489 7 [2,2,2,2,2,2,3,3,13] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc3.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc168 : PLift (Nat.Prime 15711923) := ⟨by
  refine lucas_list 15711923 2 [2,1049,7489] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc166.down,pc167.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc169 : PLift (Nat.Prime 77367006173751300121) := ⟨by
  refine lucas_list 77367006173751300121 21 [2,2,2,3,5,4273,9603119,15711923] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc0.down,pc164.down,pc165.down,pc168.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc170 : PLift (Nat.Prime 117288381359406970983437) := ⟨by
  refine lucas_list 117288381359406970983437 2 [2,2,379,77367006173751300121] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc163.down,pc169.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc171 : PLift (Nat.Prime 644101) := ⟨by
  refine lucas_list 644101 2 [2,2,3,5,5,19,113] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc0.down,pc16.down,pc17.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc172 : PLift (Nat.Prime 47) := ⟨by norm_num⟩

private def pc173 : PLift (Nat.Prime 180413) := ⟨by
  refine lucas_list 180413 3 [2,2,23,37,53] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc37.down,pc4.down,pc9.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc174 : PLift (Nat.Prime 339176441) := ⟨by
  refine lucas_list 339176441 3 [2,2,2,5,47,180413] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc172.down,pc173.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc175 : PLift (Nat.Prime 683) := ⟨by norm_num⟩

private def pc176 : PLift (Nat.Prime 941) := ⟨by norm_num⟩

private def pc177 : PLift (Nat.Prime 15424873) := ⟨by
  refine lucas_list 15424873 10 [2,2,2,3,683,941] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc175.down,pc176.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc178 : PLift (Nat.Prime 1635036539) := ⟨by
  refine lucas_list 1635036539 2 [2,53,15424873] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc9.down,pc177.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc179 : PLift (Nat.Prime 7858321551080267055879179) := ⟨by
  refine lucas_list 7858321551080267055879179 2 [2,11,644101,339176441,1635036539] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc2.down,pc171.down,pc174.down,pc178.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc180 : PLift (Nat.Prime 613) := ⟨by norm_num⟩

private def pc181 : PLift (Nat.Prime 125053) := ⟨by
  refine lucas_list 125053 6 [2,2,3,17,613] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc23.down,pc180.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc182 : PLift (Nat.Prime 157) := ⟨by norm_num⟩

private def pc183 : PLift (Nat.Prime 206299) := ⟨by
  refine lucas_list 206299 7 [2,3,3,73,157] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc100.down,pc182.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc184 : PLift (Nat.Prime 1451) := ⟨by
  refine lucas_list 1451 2 [2,5,5,29] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc81.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc185 : PLift (Nat.Prime 18625037) := ⟨by
  refine lucas_list 18625037 2 [2,2,1451,3209] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc184.down,pc94.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc186 : PLift (Nat.Prime 276647508580537) := ⟨by
  refine lucas_list 276647508580537 5 [2,2,2,3,3,206299,18625037] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc183.down,pc185.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc187 : PLift (Nat.Prime 7858321551080267055879229) := ⟨by
  refine lucas_list 7858321551080267055879229 2 [2,2,3,23,823,125053,276647508580537] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc37.down,pc154.down,pc181.down,pc186.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc188 : PLift (Nat.Prime 2243) := ⟨by
  refine lucas_list 2243 2 [2,19,59] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc16.down,pc28.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc189 : PLift (Nat.Prime 3613) := ⟨by
  refine lucas_list 3613 2 [2,2,3,7,43] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc1.down,pc60.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc190 : PLift (Nat.Prime 3347) := ⟨by
  refine lucas_list 3347 2 [2,7,239] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc147.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc191 : PLift (Nat.Prime 26777) := ⟨by
  refine lucas_list 26777 3 [2,2,2,3347] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc190.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc192 : PLift (Nat.Prime 1160943613) := ⟨by
  refine lucas_list 1160943613 2 [2,2,3,3613,26777] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc189.down,pc191.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc193 : PLift (Nat.Prime 2399) := ⟨by
  refine lucas_list 2399 11 [2,11,109] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc2.down,pc38.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc194 : PLift (Nat.Prime 4799) := ⟨by
  refine lucas_list 4799 7 [2,2399] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc193.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc195 : PLift (Nat.Prime 67187) := ⟨by
  refine lucas_list 67187 2 [2,7,4799] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc194.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc196 : PLift (Nat.Prime 1483488961) := ⟨by
  refine lucas_list 1483488961 7 [2,2,2,2,2,2,3,5,23,67187] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc0.down,pc37.down,pc195.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc197 : PLift (Nat.Prime 175051697399) := ⟨by
  refine lucas_list 175051697399 13 [2,59,1483488961] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc28.down,pc196.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc198 : PLift (Nat.Prime 350103394799) := ⟨by
  refine lucas_list 350103394799 7 [2,175051697399] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc197.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc199 : PLift (Nat.Prime 557940830126698960967415493) := ⟨by
  refine lucas_list 557940830126698960967415493 2 [2,2,3,3,17,2243,1160943613,350103394799] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc23.down,pc188.down,pc192.down,pc198.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc200 : PLift (Nat.Prime 163) := ⟨by norm_num⟩

private def pc201 : PLift (Nat.Prime 11411) := ⟨by
  refine lucas_list 11411 7 [2,5,7,163] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc1.down,pc200.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc202 : PLift (Nat.Prime 2076803) := ⟨by
  refine lucas_list 2076803 2 [2,7,13,11411] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc3.down,pc201.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc203 : PLift (Nat.Prime 4153607) := ⟨by
  refine lucas_list 4153607 5 [2,2076803] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc202.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc204 : PLift (Nat.Prime 193) := ⟨by norm_num⟩

private def pc205 : PLift (Nat.Prime 1931) := ⟨by
  refine lucas_list 1931 2 [2,5,193] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc204.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc206 : PLift (Nat.Prime 8269) := ⟨by
  refine lucas_list 8269 2 [2,2,3,13,53] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc3.down,pc9.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc207 : PLift (Nat.Prime 7376765208733) := ⟨by
  refine lucas_list 7376765208733 2 [2,2,3,3,41,313,1931,8269] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc5.down,pc150.down,pc205.down,pc206.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc208 : PLift (Nat.Prime 196384243386889927) := ⟨by
  refine lucas_list 196384243386889927 3 [2,3,3,3,17,29,7376765208733] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc23.down,pc81.down,pc207.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc209 : PLift (Nat.Prime 1631405936042979418033379) := ⟨by
  refine lucas_list 1631405936042979418033379 2 [2,4153607,196384243386889927] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc203.down,pc208.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc210 : PLift (Nat.Prime 557940830126698960967415619) := ⟨by
  refine lucas_list 557940830126698960967415619 3 [2,3,3,19,1631405936042979418033379] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc16.down,pc209.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc211 : PLift (Nat.Prime 107) := ⟨by norm_num⟩

private def pc212 : PLift (Nat.Prime 281) := ⟨by norm_num⟩

private def pc213 : PLift (Nat.Prime 244411) := ⟨by
  refine lucas_list 244411 2 [2,3,5,8147] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc74.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc214 : PLift (Nat.Prime 2444111) := ⟨by
  refine lucas_list 2444111 13 [2,5,244411] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc213.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc215 : PLift (Nat.Prime 4888223) := ⟨by
  refine lucas_list 4888223 5 [2,2444111] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc214.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc216 : PLift (Nat.Prime 645245437) := ⟨by
  refine lucas_list 645245437 2 [2,2,3,11,4888223] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc2.down,pc215.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc217 : PLift (Nat.Prime 677) := ⟨by norm_num⟩

private def pc218 : PLift (Nat.Prime 21649) := ⟨by
  refine lucas_list 21649 14 [2,2,2,2,3,11,41] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc2.down,pc5.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc219 : PLift (Nat.Prime 368119597) := ⟨by
  refine lucas_list 368119597 2 [2,2,3,13,109,21649] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc3.down,pc38.down,pc218.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc220 : PLift (Nat.Prime 13457716227127) := ⟨by
  refine lucas_list 13457716227127 3 [2,3,3,3,677,368119597] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc217.down,pc219.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc221 : PLift (Nat.Prime 40729680599249024150621323549) := ⟨by
  refine lucas_list 40729680599249024150621323549 6 [2,2,3,13,107,281,645245437,13457716227127] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc3.down,pc211.down,pc212.down,pc216.down,pc220.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc222 : PLift (Nat.Prime 4201) := ⟨by
  refine lucas_list 4201 11 [2,2,2,3,5,5,7] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc0.down,pc0.down,pc1.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc223 : PLift (Nat.Prime 151) := ⟨by norm_num⟩

private def pc224 : PLift (Nat.Prime 1511) := ⟨by
  refine lucas_list 1511 11 [2,5,151] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc223.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc225 : PLift (Nat.Prime 3023) := ⟨by
  refine lucas_list 3023 5 [2,1511] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc224.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc226 : PLift (Nat.Prime 6047) := ⟨by
  refine lucas_list 6047 5 [2,3023] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc225.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc227 : PLift (Nat.Prime 1367) := ⟨by
  refine lucas_list 1367 5 [2,683] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc175.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc228 : PLift (Nat.Prime 10937) := ⟨by
  refine lucas_list 10937 3 [2,2,2,1367] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc227.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc229 : PLift (Nat.Prime 12973) := ⟨by
  refine lucas_list 12973 14 [2,2,3,23,47] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc37.down,pc172.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc230 : PLift (Nat.Prime 4733) := ⟨by
  refine lucas_list 4733 5 [2,2,7,13,13] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc3.down,pc3.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc231 : PLift (Nat.Prime 10090757) := ⟨by
  refine lucas_list 10090757 2 [2,2,13,41,4733] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc3.down,pc5.down,pc230.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc232 : PLift (Nat.Prime 3054069421788131) := ⟨by
  refine lucas_list 3054069421788131 2 [2,5,2333,12973,10090757] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc10.down,pc229.down,pc231.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc233 : PLift (Nat.Prime 40729680599249024150621323633) := ⟨by
  refine lucas_list 40729680599249024150621323633 5 [2,2,2,2,3,4201,6047,10937,3054069421788131] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc222.down,pc226.down,pc228.down,pc232.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc234 : PLift (Nat.Prime 257) := ⟨by norm_num⟩

private def pc235 : PLift (Nat.Prime 241) := ⟨by norm_num⟩

private def pc236 : PLift (Nat.Prime 11087) := ⟨by
  refine lucas_list 11087 5 [2,23,241] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc37.down,pc235.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc237 : PLift (Nat.Prime 66523) := ⟨by
  refine lucas_list 66523 2 [2,3,11087] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc236.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc238 : PLift (Nat.Prime 3373) := ⟨by
  refine lucas_list 3373 5 [2,2,3,281] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc212.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc239 : PLift (Nat.Prime 71) := ⟨by norm_num⟩

private def pc240 : PLift (Nat.Prime 419) := ⟨by norm_num⟩

private def pc241 : PLift (Nat.Prime 69553163) := ⟨by
  refine lucas_list 69553163 2 [2,7,71,167,419] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc239.down,pc11.down,pc240.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc242 : PLift (Nat.Prime 139106327) := ⟨by
  refine lucas_list 139106327 5 [2,69553163] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc241.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc243 : PLift (Nat.Prime 834637963) := ⟨by
  refine lucas_list 834637963 2 [2,3,139106327] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc242.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc244 : PLift (Nat.Prime 40616821831433) := ⟨by
  refine lucas_list 40616821831433 3 [2,2,2,7,11,79,834637963] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc1.down,pc2.down,pc157.down,pc243.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc245 : PLift (Nat.Prime 261397030391404055173) := ⟨by
  refine lucas_list 261397030391404055173 5 [2,2,3,3,53,3373,40616821831433] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc9.down,pc238.down,pc244.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc246 : PLift (Nat.Prime 26813706394505607565825704619) := ⟨by
  refine lucas_list 26813706394505607565825704619 2 [2,3,257,66523,261397030391404055173] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc234.down,pc237.down,pc245.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc247 : PLift (Nat.Prime 3217644767340672907899084554281) := ⟨by
  refine lucas_list 3217644767340672907899084554281 13 [2,2,2,3,5,26813706394505607565825704619] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc0.down,pc246.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc248 : PLift (Nat.Prime 90901) := ⟨by
  refine lucas_list 90901 2 [2,2,3,3,5,5,101] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc0.down,pc0.down,pc156.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc249 : PLift (Nat.Prime 10726319) := ⟨by
  refine lucas_list 10726319 7 [2,59,90901] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc28.down,pc248.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc250 : PLift (Nat.Prime 821) := ⟨by norm_num⟩

private def pc251 : PLift (Nat.Prime 7201813) := ⟨by
  refine lucas_list 7201813 2 [2,2,3,17,43,821] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc23.down,pc60.down,pc250.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc252 : PLift (Nat.Prime 607) := ⟨by norm_num⟩

private def pc253 : PLift (Nat.Prime 24281) := ⟨by
  refine lucas_list 24281 3 [2,2,2,5,607] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc252.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc254 : PLift (Nat.Prime 998983) := ⟨by
  refine lucas_list 998983 3 [2,3,3,19,23,127] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc16.down,pc37.down,pc127.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc255 : PLift (Nat.Prime 77135053789141) := ⟨by
  refine lucas_list 77135053789141 2 [2,2,3,5,53,24281,998983] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc9.down,pc253.down,pc254.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc256 : PLift (Nat.Prime 16665366994030047378991) := ⟨by
  refine lucas_list 16665366994030047378991 22 [2,3,5,7201813,77135053789141] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc251.down,pc255.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc257 : PLift (Nat.Prime 3217644767340672907899084554323) := ⟨by
  refine lucas_list 3217644767340672907899084554323 3 [2,3,3,10726319,16665366994030047378991] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc249.down,pc256.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc258 : PLift (Nat.Prime 661) := ⟨by norm_num⟩

private def pc259 : PLift (Nat.Prime 1029473) := ⟨by
  refine lucas_list 1029473 3 [2,2,2,2,2,53,607] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc9.down,pc252.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc260 : PLift (Nat.Prime 89823578197) := ⟨by
  refine lucas_list 89823578197 2 [2,2,3,11,661,1029473] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc2.down,pc258.down,pc259.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc261 : PLift (Nat.Prime 1777) := ⟨by
  refine lucas_list 1777 5 [2,2,2,2,3,37] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc4.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc262 : PLift (Nat.Prime 199) := ⟨by norm_num⟩

private def pc263 : PLift (Nat.Prime 14653) := ⟨by
  refine lucas_list 14653 2 [2,2,3,3,11,37] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc2.down,pc4.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc264 : PLift (Nat.Prime 21448615567823) := ⟨by
  refine lucas_list 21448615567823 5 [2,73,83,199,607,14653] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc100.down,pc13.down,pc262.down,pc252.down,pc263.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc265 : PLift (Nat.Prime 59755842971954879) := ⟨by
  refine lucas_list 59755842971954879 7 [2,7,199,21448615567823] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc262.down,pc264.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc266 : PLift (Nat.Prime 212372265922327639967) := ⟨by
  refine lucas_list 212372265922327639967 5 [2,1777,59755842971954879] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc261.down,pc265.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc267 : PLift (Nat.Prime 267064515689275851355624017992987) := ⟨by
  refine lucas_list 267064515689275851355624017992987 2 [2,7,89823578197,212372265922327639967] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc260.down,pc266.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc268 : PLift (Nat.Prime 1033) := ⟨by
  refine lucas_list 1033 5 [2,2,2,3,43] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc60.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc269 : PLift (Nat.Prime 149) := ⟨by norm_num⟩

private def pc270 : PLift (Nat.Prime 359) := ⟨by norm_num⟩

private def pc271 : PLift (Nat.Prime 962839) := ⟨by
  refine lucas_list 962839 13 [2,3,3,149,359] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc269.down,pc270.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc272 : PLift (Nat.Prime 117364297067) := ⟨by
  refine lucas_list 117364297067 2 [2,59,1033,962839] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc28.down,pc268.down,pc271.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc273 : PLift (Nat.Prime 1453) := ⟨by
  refine lucas_list 1453 2 [2,2,3,11,11] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc2.down,pc2.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc274 : PLift (Nat.Prime 349) := ⟨by norm_num⟩

private def pc275 : PLift (Nat.Prime 653) := ⟨by norm_num⟩

private def pc276 : PLift (Nat.Prime 1307) := ⟨by
  refine lucas_list 1307 2 [2,653] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc275.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc277 : PLift (Nat.Prime 25544009) := ⟨by
  refine lucas_list 25544009 3 [2,2,2,7,349,1307] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc1.down,pc274.down,pc276.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc278 : PLift (Nat.Prime 541073198639) := ⟨by
  refine lucas_list 541073198639 7 [2,7,17,89,25544009] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc23.down,pc97.down,pc277.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc279 : PLift (Nat.Prime 16232195959171) := ⟨by
  refine lucas_list 16232195959171 2 [2,3,5,541073198639] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc278.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc280 : PLift (Nat.Prime 16981474124646333361) := ⟨by
  refine lucas_list 16981474124646333361 13 [2,2,2,2,3,3,5,1453,16232195959171] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc0.down,pc273.down,pc279.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc281 : PLift (Nat.Prime 267064515689275851355624017993059) := ⟨by
  refine lucas_list 267064515689275851355624017993059 6 [2,67,117364297067,16981474124646333361] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc119.down,pc272.down,pc280.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc282 : PLift (Nat.Prime 433) := ⟨by norm_num⟩

private def pc283 : PLift (Nat.Prime 641) := ⟨by norm_num⟩

private def pc284 : PLift (Nat.Prime 1283) := ⟨by
  refine lucas_list 1283 2 [2,641] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc283.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc285 : PLift (Nat.Prime 118037) := ⟨by
  refine lucas_list 118037 2 [2,2,23,1283] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc37.down,pc284.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc286 : PLift (Nat.Prime 52408429) := ⟨by
  refine lucas_list 52408429 2 [2,2,3,37,118037] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc4.down,pc285.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc287 : PLift (Nat.Prime 4507) := ⟨by
  refine lucas_list 4507 2 [2,3,751] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc126.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc288 : PLift (Nat.Prime 60041) := ⟨by
  refine lucas_list 60041 3 [2,2,2,5,19,79] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc16.down,pc157.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc289 : PLift (Nat.Prime 1623628723) := ⟨by
  refine lucas_list 1623628723 2 [2,3,4507,60041] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc287.down,pc288.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc290 : PLift (Nat.Prime 185813) := ⟨by
  refine lucas_list 185813 2 [2,2,11,41,103] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc2.down,pc5.down,pc62.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc291 : PLift (Nat.Prime 331) := ⟨by norm_num⟩

private def pc292 : PLift (Nat.Prime 13241) := ⟨by
  refine lucas_list 13241 3 [2,2,2,5,331] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc291.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc293 : PLift (Nat.Prime 503159) := ⟨by
  refine lucas_list 503159 13 [2,19,13241] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc16.down,pc292.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc294 : PLift (Nat.Prime 64510503454231) := ⟨by
  refine lucas_list 64510503454231 7 [2,3,5,23,185813,503159] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc37.down,pc290.down,pc293.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc295 : PLift (Nat.Prime 23768741896345550770650537601358411) := ⟨by
  refine lucas_list 23768741896345550770650537601358411 2 [2,5,433,52408429,1623628723,64510503454231] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc282.down,pc286.down,pc289.down,pc294.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc296 : PLift (Nat.Prime 3557) := ⟨by
  refine lucas_list 3557 2 [2,2,7,127] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc127.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc297 : PLift (Nat.Prime 661603) := ⟨by
  refine lucas_list 661603 2 [2,3,31,3557] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc46.down,pc296.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc298 : PLift (Nat.Prime 9439) := ⟨by
  refine lucas_list 9439 22 [2,3,11,11,13] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc2.down,pc2.down,pc3.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc299 : PLift (Nat.Prime 2095459) := ⟨by
  refine lucas_list 2095459 2 [2,3,37,9439] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc4.down,pc298.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc300 : PLift (Nat.Prime 19373) := ⟨by
  refine lucas_list 19373 2 [2,2,29,167] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc81.down,pc11.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc301 : PLift (Nat.Prime 4068331) := ⟨by
  refine lucas_list 4068331 3 [2,3,5,7,19373] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc1.down,pc300.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc302 : PLift (Nat.Prime 719) := ⟨by norm_num⟩

private def pc303 : PLift (Nat.Prime 1439) := ⟨by
  refine lucas_list 1439 7 [2,719] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc302.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc304 : PLift (Nat.Prime 2879) := ⟨by
  refine lucas_list 2879 7 [2,1439] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc303.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc305 : PLift (Nat.Prime 1733159) := ⟨by
  refine lucas_list 1733159 7 [2,7,43,2879] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc60.down,pc304.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc306 : PLift (Nat.Prime 1220143937) := ⟨by
  refine lucas_list 1220143937 3 [2,2,2,2,2,2,11,1733159] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc2.down,pc305.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc307 : PLift (Nat.Prime 18316973298395252431) := ⟨by
  refine lucas_list 18316973298395252431 6 [2,3,3,5,41,4068331,1220143937] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc0.down,pc5.down,pc301.down,pc306.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc308 : PLift (Nat.Prime 101575820069852781071156143595549) := ⟨by
  refine lucas_list 101575820069852781071156143595549 2 [2,2,661603,2095459,18316973298395252431] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc297.down,pc299.down,pc307.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc309 : PLift (Nat.Prime 23768741896345550770650537601358467) := ⟨by
  refine lucas_list 23768741896345550770650537601358467 2 [2,3,3,13,101575820069852781071156143595549] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc3.down,pc308.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc310 : PLift (Nat.Prime 839) := ⟨by norm_num⟩

private def pc311 : PLift (Nat.Prime 1858033) := ⟨by
  refine lucas_list 1858033 20 [2,2,2,2,3,3,3,11,17,23] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc19.down,pc2.down,pc23.down,pc37.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc312 : PLift (Nat.Prime 389) := ⟨by norm_num⟩

private def pc313 : PLift (Nat.Prime 449) := ⟨by norm_num⟩

private def pc314 : PLift (Nat.Prime 1951) := ⟨by
  refine lucas_list 1951 3 [2,3,5,5,13] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc0.down,pc3.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc315 : PLift (Nat.Prime 42923) := ⟨by
  refine lucas_list 42923 2 [2,11,1951] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc2.down,pc314.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc316 : PLift (Nat.Prime 46723) := ⟨by
  refine lucas_list 46723 2 [2,3,13,599] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc3.down,pc79.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc317 : PLift (Nat.Prime 5310162397) := ⟨by
  refine lucas_list 5310162397 5 [2,2,3,3,7,11,41,46723] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc1.down,pc2.down,pc5.down,pc316.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc318 : PLift (Nat.Prime 455856201132863) := ⟨by
  refine lucas_list 455856201132863 5 [2,42923,5310162397] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc315.down,pc317.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc319 : PLift (Nat.Prime 5731024160642353637) := ⟨by
  refine lucas_list 5731024160642353637 2 [2,2,7,449,455856201132863] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc313.down,pc318.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc320 : PLift (Nat.Prime 2416635343963025112235613) := ⟨by
  refine lucas_list 2416635343963025112235613 2 [2,2,271,389,5731024160642353637] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc89.down,pc312.down,pc319.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc321 : PLift (Nat.Prime 2305567963945518424753102147331756173) := ⟨by
  refine lucas_list 2305567963945518424753102147331756173 2 [2,2,3,3,17,839,1858033,2416635343963025112235613] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc23.down,pc310.down,pc311.down,pc320.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc322 : PLift (Nat.Prime 1279) := ⟨by
  refine lucas_list 1279 3 [2,3,3,71] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc239.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc323 : PLift (Nat.Prime 1409) := ⟨by
  refine lucas_list 1409 3 [2,2,2,2,2,2,2,11] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc2.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc324 : PLift (Nat.Prime 14416889) := ⟨by
  refine lucas_list 14416889 3 [2,2,2,1279,1409] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc322.down,pc323.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc325 : PLift (Nat.Prime 547841783) := ⟨by
  refine lucas_list 547841783 5 [2,19,14416889] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc16.down,pc324.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc326 : PLift (Nat.Prime 479) := ⟨by norm_num⟩

private def pc327 : PLift (Nat.Prime 7621) := ⟨by
  refine lucas_list 7621 2 [2,2,3,5,127] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc127.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc328 : PLift (Nat.Prime 5395669) := ⟨by
  refine lucas_list 5395669 2 [2,2,3,59,7621] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc28.down,pc327.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc329 : PLift (Nat.Prime 3874090343) := ⟨by
  refine lucas_list 3874090343 5 [2,359,5395669] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc270.down,pc328.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc330 : PLift (Nat.Prime 333171769499) := ⟨by
  refine lucas_list 333171769499 2 [2,43,3874090343] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc60.down,pc329.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc331 : PLift (Nat.Prime 126605272409621) := ⟨by
  refine lucas_list 126605272409621 3 [2,2,5,19,333171769499] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc16.down,pc330.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc332 : PLift (Nat.Prime 50036332614212652185557) := ⟨by
  refine lucas_list 50036332614212652185557 2 [2,2,3,3,13,41,43,479,126605272409621] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc3.down,pc5.down,pc60.down,pc326.down,pc331.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc333 : PLift (Nat.Prime 300217995685275913113343) := ⟨by
  refine lucas_list 300217995685275913113343 3 [2,3,50036332614212652185557] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc332.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc334 : PLift (Nat.Prime 2305567963945518424753102147331756243) := ⟨by
  refine lucas_list 2305567963945518424753102147331756243 2 [2,43,163,547841783,300217995685275913113343] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc60.down,pc200.down,pc325.down,pc333.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc335 : PLift (Nat.Prime 30559) := ⟨by
  refine lucas_list 30559 7 [2,3,11,463] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc2.down,pc61.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc336 : PLift (Nat.Prime 457) := ⟨by norm_num⟩

private def pc337 : PLift (Nat.Prime 1317989) := ⟨by
  refine lucas_list 1317989 3 [2,2,7,103,457] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc62.down,pc336.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc338 : PLift (Nat.Prime 97) := ⟨by norm_num⟩

private def pc339 : PLift (Nat.Prime 1747) := ⟨by
  refine lucas_list 1747 2 [2,3,3,97] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc338.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc340 : PLift (Nat.Prime 1801) := ⟨by
  refine lucas_list 1801 11 [2,2,2,3,3,5,5] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc0.down,pc0.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc341 : PLift (Nat.Prime 1327) := ⟨by
  refine lucas_list 1327 3 [2,3,13,17] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc3.down,pc23.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc342 : PLift (Nat.Prime 61043) := ⟨by
  refine lucas_list 61043 2 [2,23,1327] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc37.down,pc341.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc343 : PLift (Nat.Prime 4858081) := ⟨by
  refine lucas_list 4858081 13 [2,2,2,2,2,3,5,29,349] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc0.down,pc81.down,pc274.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc344 : PLift (Nat.Prime 29148487) := ⟨by
  refine lucas_list 29148487 5 [2,3,4858081] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc343.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc345 : PLift (Nat.Prime 1569352383091963) := ⟨by
  refine lucas_list 1569352383091963 2 [2,3,3,7,7,61043,29148487] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc1.down,pc1.down,pc342.down,pc344.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc346 : PLift (Nat.Prime 99682835956232008902942269) := ⟨by
  refine lucas_list 99682835956232008902942269 2 [2,2,7,7,103,1747,1801,1569352383091963] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc1.down,pc62.down,pc339.down,pc340.down,pc345.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc347 : PLift (Nat.Prime 232862364358497360900063316880507363303) := ⟨by
  refine lucas_list 232862364358497360900063316880507363303 5 [2,29,30559,1317989,99682835956232008902942269] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc81.down,pc335.down,pc337.down,pc346.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc348 : PLift (Nat.Prime 977) := ⟨by norm_num⟩

private def pc349 : PLift (Nat.Prime 3989) := ⟨by
  refine lucas_list 3989 2 [2,2,997] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc98.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc350 : PLift (Nat.Prime 7491343) := ⟨by
  refine lucas_list 7491343 3 [2,3,313,3989] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc150.down,pc349.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc351 : PLift (Nat.Prime 11981) := ⟨by
  refine lucas_list 11981 2 [2,2,5,599] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc79.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc352 : PLift (Nat.Prime 10259) := ⟨by
  refine lucas_list 10259 2 [2,23,223] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc37.down,pc6.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc353 : PLift (Nat.Prime 233) := ⟨by norm_num⟩

private def pc354 : PLift (Nat.Prime 5552857) := ⟨by
  refine lucas_list 5552857 11 [2,2,2,3,3,233,331] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc353.down,pc291.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc355 : PLift (Nat.Prime 113933519927) := ⟨by
  refine lucas_list 113933519927 5 [2,10259,5552857] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc352.down,pc354.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc356 : PLift (Nat.Prime 87557910063899501) := ⟨by
  refine lucas_list 87557910063899501 10 [2,2,5,5,5,29,53,113933519927] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc0.down,pc0.down,pc81.down,pc9.down,pc355.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc357 : PLift (Nat.Prime 45712588821043870658456057) := ⟨by
  refine lucas_list 45712588821043870658456057 3 [2,2,2,13,419,11981,87557910063899501] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc3.down,pc240.down,pc351.down,pc356.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc358 : PLift (Nat.Prime 232862364358497360900063316880507363593) := ⟨by
  refine lucas_list 232862364358497360900063316880507363593 5 [2,2,2,3,29,977,7491343,45712588821043870658456057] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc81.down,pc348.down,pc350.down,pc357.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc359 : PLift (Nat.Prime 173) := ⟨by norm_num⟩

private def pc360 : PLift (Nat.Prime 1039) := ⟨by
  refine lucas_list 1039 3 [2,3,173] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc359.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc361 : PLift (Nat.Prime 1373) := ⟨by
  refine lucas_list 1373 2 [2,2,7,7,7] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc1.down,pc1.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc362 : PLift (Nat.Prime 3319) := ⟨by
  refine lucas_list 3319 6 [2,3,7,79] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc1.down,pc157.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc363 : PLift (Nat.Prime 1571) := ⟨by
  refine lucas_list 1571 2 [2,5,157] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc182.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc364 : PLift (Nat.Prime 14657431) := ⟨by
  refine lucas_list 14657431 3 [2,3,5,311,1571] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc50.down,pc363.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc365 : PLift (Nat.Prime 1987) := ⟨by
  refine lucas_list 1987 2 [2,3,331] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc291.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc366 : PLift (Nat.Prime 293) := ⟨by norm_num⟩

private def pc367 : PLift (Nat.Prime 15823) := ⟨by
  refine lucas_list 15823 3 [2,3,3,3,293] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc366.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc368 : PLift (Nat.Prime 347) := ⟨by norm_num⟩

private def pc369 : PLift (Nat.Prime 2083) := ⟨by
  refine lucas_list 2083 2 [2,3,347] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc368.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc370 : PLift (Nat.Prime 370274081) := ⟨by
  refine lucas_list 370274081 6 [2,2,2,2,2,5,11,101,2083] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc2.down,pc156.down,pc369.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc371 : PLift (Nat.Prime 32433298565759529467) := ⟨by
  refine lucas_list 32433298565759529467 5 [2,7,199,1987,15823,370274081] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc262.down,pc365.down,pc367.down,pc370.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc372 : PLift (Nat.Prime 3155631092239667886081817960727) := ⟨by
  refine lucas_list 3155631092239667886081817960727 5 [2,3319,14657431,32433298565759529467] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc362.down,pc364.down,pc371.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc373 : PLift (Nat.Prime 23984823528925228172706521638692258396433) := ⟨by
  refine lucas_list 23984823528925228172706521638692258396433 5 [2,2,2,2,3,3,37,1039,1373,3155631092239667886081817960727] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc4.down,pc360.down,pc361.down,pc372.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc374 : PLift (Nat.Prime 1093) := ⟨by
  refine lucas_list 1093 5 [2,2,3,7,13] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc1.down,pc3.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc375 : PLift (Nat.Prime 269) := ⟨by norm_num⟩

private def pc376 : PLift (Nat.Prime 59167) := ⟨by
  refine lucas_list 59167 3 [2,3,3,19,173] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc16.down,pc359.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc377 : PLift (Nat.Prime 954955381) := ⟨by
  refine lucas_list 954955381 6 [2,2,3,5,269,59167] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc375.down,pc376.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc378 : PLift (Nat.Prime 2153) := ⟨by
  refine lucas_list 2153 3 [2,2,2,269] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc375.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc379 : PLift (Nat.Prime 286721) := ⟨by
  refine lucas_list 286721 11 [2,2,2,2,2,2,2,2,2,2,2,2,2,5,7] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc1.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc380 : PLift (Nat.Prime 28396274399) := ⟨by
  refine lucas_list 28396274399 11 [2,23,2153,286721] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc37.down,pc378.down,pc379.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc381 : PLift (Nat.Prime 11681) := ⟨by
  refine lucas_list 11681 3 [2,2,2,2,2,5,73] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc100.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc382 : PLift (Nat.Prime 4016427933697) := ⟨by
  refine lucas_list 4016427933697 5 [2,2,2,2,2,2,2,2,2,2,2,2,2,3,17,823,11681] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc23.down,pc154.down,pc381.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc383 : PLift (Nat.Prime 5542670548501861) := ⟨by
  refine lucas_list 5542670548501861 13 [2,2,3,5,23,4016427933697] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc37.down,pc382.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc384 : PLift (Nat.Prime 23984823528925228172706521638692258396503) := ⟨by
  refine lucas_list 23984823528925228172706521638692258396503 5 [2,73,1093,954955381,28396274399,5542670548501861] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc100.down,pc374.down,pc377.down,pc380.down,pc383.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc385 : PLift (Nat.Prime 518867) := ⟨by
  refine lucas_list 518867 2 [2,61,4253] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc110.down,pc108.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc386 : PLift (Nat.Prime 501225523) := ⟨by
  refine lucas_list 501225523 2 [2,3,7,23,518867] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc1.down,pc37.down,pc385.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc387 : PLift (Nat.Prime 2004902093) := ⟨by
  refine lucas_list 2004902093 2 [2,2,501225523] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc386.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc388 : PLift (Nat.Prime 2131) := ⟨by
  refine lucas_list 2131 2 [2,3,5,71] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc239.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc389 : PLift (Nat.Prime 45697) := ⟨by
  refine lucas_list 45697 10 [2,2,2,2,2,2,2,3,7,17] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc1.down,pc23.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc390 : PLift (Nat.Prime 163960837) := ⟨by
  refine lucas_list 163960837 5 [2,2,3,13,23,45697] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc3.down,pc37.down,pc389.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc391 : PLift (Nat.Prime 139) := ⟨by norm_num⟩

private def pc392 : PLift (Nat.Prime 373) := ⟨by norm_num⟩

private def pc393 : PLift (Nat.Prime 23873) := ⟨by
  refine lucas_list 23873 3 [2,2,2,2,2,2,373] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc392.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc394 : PLift (Nat.Prime 286477) := ⟨by
  refine lucas_list 286477 5 [2,2,3,23873] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc393.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc395 : PLift (Nat.Prime 1718863) := ⟨by
  refine lucas_list 1718863 3 [2,3,286477] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc394.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc396 : PLift (Nat.Prime 20069444389) := ⟨by
  refine lucas_list 20069444389 2 [2,2,3,7,139,1718863] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc1.down,pc391.down,pc395.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc397 : PLift (Nat.Prime 382267147368358876866677063) := ⟨by
  refine lucas_list 382267147368358876866677063 5 [2,97,281,2131,163960837,20069444389] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc338.down,pc212.down,pc388.down,pc390.down,pc396.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc398 : PLift (Nat.Prime 15238697562692258267413214439433) := ⟨by
  refine lucas_list 15238697562692258267413214439433 10 [2,2,2,3,11,151,382267147368358876866677063] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc2.down,pc223.down,pc397.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc399 : PLift (Nat.Prime 2566376117594999414479597815340071648394597) := ⟨by
  refine lucas_list 2566376117594999414479597815340071648394597 5 [2,2,3,7,2004902093,15238697562692258267413214439433] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc1.down,pc387.down,pc398.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc400 : PLift (Nat.Prime 2654581) := ⟨by
  refine lucas_list 2654581 10 [2,2,3,5,151,293] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc223.down,pc366.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc401 : PLift (Nat.Prime 1157397317) := ⟨by
  refine lucas_list 1157397317 2 [2,2,109,2654581] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc38.down,pc400.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc402 : PLift (Nat.Prime 4001) := ⟨by
  refine lucas_list 4001 3 [2,2,2,2,2,5,5,5] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc0.down,pc0.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc403 : PLift (Nat.Prime 739) := ⟨by norm_num⟩

private def pc404 : PLift (Nat.Prime 452269) := ⟨by
  refine lucas_list 452269 2 [2,2,3,3,17,739] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc23.down,pc403.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc405 : PLift (Nat.Prime 5427229) := ⟨by
  refine lucas_list 5427229 7 [2,2,3,452269] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc404.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc406 : PLift (Nat.Prime 119399039) := ⟨by
  refine lucas_list 119399039 7 [2,11,5427229] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc2.down,pc405.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc407 : PLift (Nat.Prime 16451) := ⟨by
  refine lucas_list 16451 7 [2,5,5,7,47] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc1.down,pc172.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc408 : PLift (Nat.Prime 284927) := ⟨by
  refine lucas_list 284927 5 [2,109,1307] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc38.down,pc276.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc409 : PLift (Nat.Prime 28124004463) := ⟨by
  refine lucas_list 28124004463 3 [2,3,16451,284927] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc407.down,pc408.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc410 : PLift (Nat.Prime 49779487899511) := ⟨by
  refine lucas_list 49779487899511 3 [2,3,5,59,28124004463] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc28.down,pc409.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc411 : PLift (Nat.Prime 728917914815002245867917095709) := ⟨by
  refine lucas_list 728917914815002245867917095709 2 [2,2,79,97,4001,119399039,49779487899511] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc157.down,pc338.down,pc402.down,pc406.down,pc410.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc412 : PLift (Nat.Prime 2566376117594999414479597815340071648394627) := ⟨by
  refine lucas_list 2566376117594999414479597815340071648394627 2 [2,3,3,13,13,1157397317,728917914815002245867917095709] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc3.down,pc3.down,pc401.down,pc411.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc413 : PLift (Nat.Prime 5171) := ⟨by
  refine lucas_list 5171 2 [2,5,11,47] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc2.down,pc172.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc414 : PLift (Nat.Prime 10343) := ⟨by
  refine lucas_list 10343 5 [2,5171] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc413.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc415 : PLift (Nat.Prime 625130921) := ⟨by
  refine lucas_list 625130921 3 [2,2,2,5,1511,10343] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc224.down,pc414.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc416 : PLift (Nat.Prime 1481) := ⟨by
  refine lucas_list 1481 3 [2,2,2,5,37] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc4.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc417 : PLift (Nat.Prime 809) := ⟨by norm_num⟩

private def pc418 : PLift (Nat.Prime 1619) := ⟨by
  refine lucas_list 1619 2 [2,809] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc417.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc419 : PLift (Nat.Prime 9590957) := ⟨by
  refine lucas_list 9590957 2 [2,2,1481,1619] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc416.down,pc418.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc420 : PLift (Nat.Prime 211) := ⟨by norm_num⟩

private def pc421 : PLift (Nat.Prime 514841) := ⟨by
  refine lucas_list 514841 3 [2,2,2,5,61,211] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc110.down,pc420.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc422 : PLift (Nat.Prime 943139) := ⟨by
  refine lucas_list 943139 6 [2,7,23,29,101] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc37.down,pc81.down,pc156.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc423 : PLift (Nat.Prime 162179253050267) := ⟨by
  refine lucas_list 162179253050267 2 [2,167,514841,943139] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc11.down,pc421.down,pc422.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc424 : PLift (Nat.Prime 1929933111298177301) := ⟨by
  refine lucas_list 1929933111298177301 3 [2,2,5,5,7,17,162179253050267] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc0.down,pc1.down,pc23.down,pc423.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc425 : PLift (Nat.Prime 1914493646407791882593) := ⟨by
  refine lucas_list 1914493646407791882593 3 [2,2,2,2,2,31,1929933111298177301] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc46.down,pc424.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc426 : PLift (Nat.Prime 3242625066585503528819033537030597) := ⟨by
  refine lucas_list 3242625066585503528819033537030597 3 [2,2,7,7,17,53,9590957,1914493646407791882593] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc1.down,pc23.down,pc9.down,pc419.down,pc425.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc427 : PLift (Nat.Prime 279734996817854936178276161872067809674997507) := ⟨by
  refine lucas_list 279734996817854936178276161872067809674997507 2 [2,3,23,625130921,3242625066585503528819033537030597] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc37.down,pc415.down,pc426.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc428 : PLift (Nat.Prime 919) := ⟨by norm_num⟩

private def pc429 : PLift (Nat.Prime 219871) := ⟨by
  refine lucas_list 219871 7 [2,3,3,5,7,349] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc0.down,pc1.down,pc274.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc430 : PLift (Nat.Prime 4217) := ⟨by
  refine lucas_list 4217 3 [2,2,2,17,31] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc23.down,pc46.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc431 : PLift (Nat.Prime 25303) := ⟨by
  refine lucas_list 25303 3 [2,3,4217] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc430.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc432 : PLift (Nat.Prime 910909) := ⟨by
  refine lucas_list 910909 6 [2,2,3,3,25303] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc431.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc433 : PLift (Nat.Prime 197) := ⟨by norm_num⟩

private def pc434 : PLift (Nat.Prime 4751) := ⟨by
  refine lucas_list 4751 19 [2,5,5,5,19] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc0.down,pc16.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc435 : PLift (Nat.Prime 5615683) := ⟨by
  refine lucas_list 5615683 2 [2,3,197,4751] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc433.down,pc434.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc436 : PLift (Nat.Prime 1920563587) := ⟨by
  refine lucas_list 1920563587 2 [2,3,3,19,5615683] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc16.down,pc435.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc437 : PLift (Nat.Prime 743) := ⟨by norm_num⟩

private def pc438 : PLift (Nat.Prime 2683) := ⟨by
  refine lucas_list 2683 2 [2,3,3,149] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc269.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc439 : PLift (Nat.Prime 10733) := ⟨by
  refine lucas_list 10733 2 [2,2,2683] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc438.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc440 : PLift (Nat.Prime 21467) := ⟨by
  refine lucas_list 21467 2 [2,10733] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc439.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc441 : PLift (Nat.Prime 27817) := ⟨by
  refine lucas_list 27817 5 [2,2,2,3,19,61] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc16.down,pc110.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc442 : PLift (Nat.Prime 111269) := ⟨by
  refine lucas_list 111269 2 [2,2,27817] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc441.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc443 : PLift (Nat.Prime 21296861230669) := ⟨by
  refine lucas_list 21296861230669 2 [2,2,3,743,21467,111269] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc437.down,pc440.down,pc442.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc444 : PLift (Nat.Prime 6626120143916412026051887) := ⟨by
  refine lucas_list 6626120143916412026051887 3 [2,3,3,3,3,1920563587,21296861230669] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc19.down,pc436.down,pc443.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc445 : PLift (Nat.Prime 279734996817854936178276161872067809674997523) := ⟨by
  refine lucas_list 279734996817854936178276161872067809674997523 2 [2,73,919,1571,219871,910909,6626120143916412026051887] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc100.down,pc428.down,pc363.down,pc429.down,pc432.down,pc444.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc446 : PLift (Nat.Prime 5206823) := ⟨by
  refine lucas_list 5206823 5 [2,31,137,613] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc46.down,pc29.down,pc180.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc447 : PLift (Nat.Prime 1218396583) := ⟨by
  refine lucas_list 1218396583 3 [2,3,3,13,5206823] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc3.down,pc446.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc448 : PLift (Nat.Prime 1181) := ⟨by
  refine lucas_list 1181 7 [2,2,5,59] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc28.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc449 : PLift (Nat.Prime 687343) := ⟨by
  refine lucas_list 687343 3 [2,3,97,1181] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc338.down,pc448.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc450 : PLift (Nat.Prime 10997489) := ⟨by
  refine lucas_list 10997489 3 [2,2,2,2,687343] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc449.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc451 : PLift (Nat.Prime 3893111107) := ⟨by
  refine lucas_list 3893111107 3 [2,3,59,10997489] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc28.down,pc450.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc452 : PLift (Nat.Prime 37399471903) := ⟨by
  refine lucas_list 37399471903 3 [2,3,3,3,13,19,97,137,211] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc3.down,pc16.down,pc338.down,pc29.down,pc420.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc453 : PLift (Nat.Prime 577) := ⟨by norm_num⟩

private def pc454 : PLift (Nat.Prime 27179) := ⟨by
  refine lucas_list 27179 2 [2,107,127] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc211.down,pc127.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc455 : PLift (Nat.Prime 49139633) := ⟨by
  refine lucas_list 49139633 3 [2,2,2,2,113,27179] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc17.down,pc454.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc456 : PLift (Nat.Prime 56707136483) := ⟨by
  refine lucas_list 56707136483 2 [2,577,49139633] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc453.down,pc455.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc457 : PLift (Nat.Prime 31610054640417607788145206291543662493274687181) := ⟨by
  refine lucas_list 31610054640417607788145206291543662493274687181 10 [2,2,5,19,8269,1218396583,3893111107,37399471903,56707136483] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc16.down,pc206.down,pc447.down,pc451.down,pc452.down,pc456.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc458 : PLift (Nat.Prime 11383) := ⟨by
  refine lucas_list 11383 5 [2,3,7,271] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc1.down,pc89.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc459 : PLift (Nat.Prime 3697) := ⟨by
  refine lucas_list 3697 5 [2,2,2,2,3,7,11] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc1.down,pc2.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc460 : PLift (Nat.Prime 3475181) := ⟨by
  refine lucas_list 3475181 2 [2,2,5,47,3697] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc172.down,pc459.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc461 : PLift (Nat.Prime 28181) := ⟨by
  refine lucas_list 28181 2 [2,2,5,1409] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc323.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc462 : PLift (Nat.Prime 21192113) := ⟨by
  refine lucas_list 21192113 3 [2,2,2,2,47,28181] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc172.down,pc461.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc463 : PLift (Nat.Prime 482472307) := ⟨by
  refine lucas_list 482472307 2 [2,3,3,197,359,379] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc433.down,pc270.down,pc163.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc464 : PLift (Nat.Prime 14474169211) := ⟨by
  refine lucas_list 14474169211 3 [2,3,5,482472307] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc463.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc465 : PLift (Nat.Prime 431) := ⟨by norm_num⟩

private def pc466 : PLift (Nat.Prime 370661) := ⟨by
  refine lucas_list 370661 3 [2,2,5,43,431] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc60.down,pc465.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc467 : PLift (Nat.Prime 1873) := ⟨by
  refine lucas_list 1873 10 [2,2,2,2,3,3,13] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc3.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc468 : PLift (Nat.Prime 584377) := ⟨by
  refine lucas_list 584377 5 [2,2,2,3,13,1873] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc3.down,pc467.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc469 : PLift (Nat.Prime 2337509) := ⟨by
  refine lucas_list 2337509 2 [2,2,584377] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc468.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc470 : PLift (Nat.Prime 112200433) := ⟨by
  refine lucas_list 112200433 10 [2,2,2,2,3,2337509] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc469.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc471 : PLift (Nat.Prime 4990598963545561) := ⟨by
  refine lucas_list 4990598963545561 26 [2,2,2,3,5,370661,112200433] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc0.down,pc466.down,pc470.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc472 : PLift (Nat.Prime 31610054640417607788145206291543662493274687339) := ⟨by
  refine lucas_list 31610054640417607788145206291543662493274687339 2 [2,3,3,29,11383,3475181,21192113,14474169211,4990598963545561] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc81.down,pc458.down,pc460.down,pc462.down,pc464.down,pc471.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc473 : PLift (Nat.Prime 251) := ⟨by norm_num⟩

private def pc474 : PLift (Nat.Prime 2251) := ⟨by
  refine lucas_list 2251 7 [2,3,3,5,5,5] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc0.down,pc0.down,pc0.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc475 : PLift (Nat.Prime 1667) := ⟨by
  refine lucas_list 1667 2 [2,7,7,17] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc1.down,pc23.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc476 : PLift (Nat.Prime 60013) := ⟨by
  refine lucas_list 60013 6 [2,2,3,3,1667] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc475.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc477 : PLift (Nat.Prime 78857083) := ⟨by
  refine lucas_list 78857083 3 [2,3,3,73,60013] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc100.down,pc476.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc478 : PLift (Nat.Prime 3541) := ⟨by
  refine lucas_list 3541 7 [2,2,3,5,59] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc28.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc479 : PLift (Nat.Prime 2124601) := ⟨by
  refine lucas_list 2124601 7 [2,2,2,3,5,5,3541] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc0.down,pc0.down,pc478.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc480 : PLift (Nat.Prime 5101) := ⟨by
  refine lucas_list 5101 6 [2,2,3,5,5,17] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc0.down,pc23.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc481 : PLift (Nat.Prime 89371) := ⟨by
  refine lucas_list 89371 2 [2,3,3,3,5,331] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc0.down,pc291.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc482 : PLift (Nat.Prime 128767) := ⟨by
  refine lucas_list 128767 5 [2,3,11,1951] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc2.down,pc314.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc483 : PLift (Nat.Prime 4635613) := ⟨by
  refine lucas_list 4635613 5 [2,2,3,3,128767] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc482.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc484 : PLift (Nat.Prime 111254713) := ⟨by
  refine lucas_list 111254713 7 [2,2,2,3,4635613] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc483.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc485 : PLift (Nat.Prime 68977788616647039281) := ⟨by
  refine lucas_list 68977788616647039281 3 [2,2,2,2,5,17,5101,89371,111254713] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc23.down,pc480.down,pc481.down,pc484.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc486 : PLift (Nat.Prime 4396508360181507489103556431) := ⟨by
  refine lucas_list 4396508360181507489103556431 3 [2,3,5,2124601,68977788616647039281] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc479.down,pc485.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc487 : PLift (Nat.Prime 15818637079933063945794596038739) := ⟨by
  refine lucas_list 15818637079933063945794596038739 2 [2,7,257,4396508360181507489103556431] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc234.down,pc486.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc488 : PLift (Nat.Prime 11276620616104034239029329210747317799567093393) := ⟨by
  refine lucas_list 11276620616104034239029329210747317799567093393 3 [2,2,2,2,251,2251,78857083,15818637079933063945794596038739] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc473.down,pc474.down,pc477.down,pc487.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc489 : PLift (Nat.Prime 4014476939333036189094441199026045136645885247909) := ⟨by
  refine lucas_list 4014476939333036189094441199026045136645885247909 2 [2,2,89,11276620616104034239029329210747317799567093393] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc97.down,pc488.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc490 : PLift (Nat.Prime 503) := ⟨by norm_num⟩

private def pc491 : PLift (Nat.Prime 12073) := ⟨by
  refine lucas_list 12073 7 [2,2,2,3,503] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc490.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc492 : PLift (Nat.Prime 825791) := ⟨by
  refine lucas_list 825791 7 [2,5,7,47,251] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc1.down,pc172.down,pc473.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc493 : PLift (Nat.Prime 29728477) := ⟨by
  refine lucas_list 29728477 2 [2,2,3,3,825791] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc492.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc494 : PLift (Nat.Prime 14177) := ⟨by
  refine lucas_list 14177 3 [2,2,2,2,2,443] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc20.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc495 : PLift (Nat.Prime 198479) := ⟨by
  refine lucas_list 198479 7 [2,7,14177] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc494.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc496 : PLift (Nat.Prime 21683) := ⟨by
  refine lucas_list 21683 2 [2,37,293] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc4.down,pc366.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc497 : PLift (Nat.Prime 21899831) := ⟨by
  refine lucas_list 21899831 7 [2,5,101,21683] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc156.down,pc496.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc498 : PLift (Nat.Prime 4598964511) := ⟨by
  refine lucas_list 4598964511 6 [2,3,5,7,21899831] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc1.down,pc497.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc499 : PLift (Nat.Prime 5569) := ⟨by
  refine lucas_list 5569 13 [2,2,2,2,2,2,3,29] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc81.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc500 : PLift (Nat.Prime 391781722879) := ⟨by
  refine lucas_list 391781722879 3 [2,3,3,7,13,29,1481,5569] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc1.down,pc3.down,pc81.down,pc416.down,pc499.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc501 : PLift (Nat.Prime 17880876248069597735017797551) := ⟨by
  refine lucas_list 17880876248069597735017797551 7 [2,5,5,198479,4598964511,391781722879] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc495.down,pc498.down,pc500.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc502 : PLift (Nat.Prime 321855772465252759230320355919) := ⟨by
  refine lucas_list 321855772465252759230320355919 3 [2,3,3,17880876248069597735017797551] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc501.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc503 : PLift (Nat.Prime 4014476939333036189094441199026045136645885248001) := ⟨by
  refine lucas_list 4014476939333036189094441199026045136645885248001 11 [2,2,2,2,2,2,2,2,2,3,5,5,5,181,12073,29728477,321855772465252759230320355919] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc0.down,pc0.down,pc0.down,pc14.down,pc491.down,pc493.down,pc502.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc504 : PLift (Nat.Prime 1741) := ⟨by
  refine lucas_list 1741 2 [2,2,3,5,29] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc81.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc505 : PLift (Nat.Prime 188029) := ⟨by
  refine lucas_list 188029 2 [2,2,3,3,3,1741] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc19.down,pc504.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc506 : PLift (Nat.Prime 337) := ⟨by norm_num⟩

private def pc507 : PLift (Nat.Prime 3371) := ⟨by
  refine lucas_list 3371 2 [2,5,337] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc506.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc508 : PLift (Nat.Prime 24707414143) := ⟨by
  refine lucas_list 24707414143 3 [2,3,3,19,29,739,3371] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc16.down,pc81.down,pc403.down,pc507.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc509 : PLift (Nat.Prime 1061) := ⟨by
  refine lucas_list 1061 2 [2,2,5,53] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc9.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc510 : PLift (Nat.Prime 57731) := ⟨by
  refine lucas_list 57731 2 [2,5,23,251] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc37.down,pc473.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc511 : PLift (Nat.Prime 1567) := ⟨by
  refine lucas_list 1567 3 [2,3,3,3,29] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc81.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc512 : PLift (Nat.Prime 6269) := ⟨by
  refine lucas_list 6269 2 [2,2,1567] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc511.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc513 : PLift (Nat.Prime 12589) := ⟨by
  refine lucas_list 12589 2 [2,2,3,1049] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc166.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc514 : PLift (Nat.Prime 5205592288361) := ⟨by
  refine lucas_list 5205592288361 3 [2,2,2,5,17,97,6269,12589] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc23.down,pc338.down,pc512.down,pc513.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc515 : PLift (Nat.Prime 6535272890649066142122097) := ⟨by
  refine lucas_list 6535272890649066142122097 15 [2,2,2,2,3,7,61,1061,57731,5205592288361] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc1.down,pc110.down,pc509.down,pc510.down,pc514.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc516 : PLift (Nat.Prime 41014653781695567710682647341331) := ⟨by
  refine lucas_list 41014653781695567710682647341331 2 [2,5,17,19,29,67,6535272890649066142122097] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc23.down,pc16.down,pc81.down,pc119.down,pc515.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc517 : PLift (Nat.Prime 525896479052627740771371797072411912900610967453321) := ⟨by
  refine lucas_list 525896479052627740771371797072411912900610967453321 7 [2,2,2,3,5,23,188029,24707414143,41014653781695567710682647341331] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc0.down,pc37.down,pc505.down,pc508.down,pc516.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc518 : PLift (Nat.Prime 22079) := ⟨by
  refine lucas_list 22079 7 [2,7,19,83] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc16.down,pc13.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc519 : PLift (Nat.Prime 19559) := ⟨by
  refine lucas_list 19559 13 [2,7,11,127] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc2.down,pc127.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc520 : PLift (Nat.Prime 39119) := ⟨by
  refine lucas_list 39119 11 [2,19559] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc519.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc521 : PLift (Nat.Prime 938857) := ⟨by
  refine lucas_list 938857 5 [2,2,2,3,39119] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc520.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc522 : PLift (Nat.Prime 3755429) := ⟨by
  refine lucas_list 3755429 2 [2,2,938857] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc521.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc523 : PLift (Nat.Prime 3863) := ⟨by
  refine lucas_list 3863 5 [2,1931] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc205.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc524 : PLift (Nat.Prime 1471) := ⟨by
  refine lucas_list 1471 6 [2,3,5,7,7] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc1.down,pc1.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc525 : PLift (Nat.Prime 41189) := ⟨by
  refine lucas_list 41189 2 [2,2,7,1471] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc524.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc526 : PLift (Nat.Prime 12092596133) := ⟨by
  refine lucas_list 12092596133 2 [2,2,19,3863,41189] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc16.down,pc523.down,pc525.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc527 : PLift (Nat.Prime 3253) := ⟨by
  refine lucas_list 3253 2 [2,2,3,271] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc89.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc528 : PLift (Nat.Prime 1385779) := ⟨by
  refine lucas_list 1385779 2 [2,3,71,3253] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc239.down,pc527.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc529 : PLift (Nat.Prime 113081) := ⟨by
  refine lucas_list 113081 3 [2,2,2,5,11,257] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc2.down,pc234.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc530 : PLift (Nat.Prime 10403453) := ⟨by
  refine lucas_list 10403453 3 [2,2,23,113081] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc37.down,pc529.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc531 : PLift (Nat.Prime 170141) := ⟨by
  refine lucas_list 170141 2 [2,2,5,47,181] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc172.down,pc14.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc532 : PLift (Nat.Prime 7145923) := ⟨by
  refine lucas_list 7145923 3 [2,3,7,170141] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc1.down,pc531.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc533 : PLift (Nat.Prime 928969991) := ⟨by
  refine lucas_list 928969991 11 [2,5,13,7145923] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc3.down,pc532.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc534 : PLift (Nat.Prime 1419642640938902790417803) := ⟨by
  refine lucas_list 1419642640938902790417803 2 [2,53,1385779,10403453,928969991] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc9.down,pc528.down,pc530.down,pc533.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc535 : PLift (Nat.Prime 16633277983143432280483280994795349941354919) := ⟨by
  refine lucas_list 16633277983143432280483280994795349941354919 3 [2,3,43,3755429,12092596133,1419642640938902790417803] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc60.down,pc522.down,pc526.down,pc534.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc536 : PLift (Nat.Prime 734492289179647682641580722168173062710350513203) := ⟨by
  refine lucas_list 734492289179647682641580722168173062710350513203 2 [2,22079,16633277983143432280483280994795349941354919] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc518.down,pc535.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc537 : PLift (Nat.Prime 525896479052627740771371797072411912900610967453349) := ⟨by
  refine lucas_list 525896479052627740771371797072411912900610967453349 2 [2,2,179,734492289179647682641580722168173062710350513203] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc42.down,pc536.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc538 : PLift (Nat.Prime 39679) := ⟨by
  refine lucas_list 39679 6 [2,3,17,389] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc23.down,pc312.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc539 : PLift (Nat.Prime 1349087) := ⟨by
  refine lucas_list 1349087 5 [2,17,39679] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc23.down,pc538.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc540 : PLift (Nat.Prime 8094523) := ⟨by
  refine lucas_list 8094523 2 [2,3,1349087] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc539.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc541 : PLift (Nat.Prime 175424502457) := ⟨by
  refine lucas_list 175424502457 5 [2,2,2,3,3,7,43,8094523] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc1.down,pc60.down,pc540.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc542 : PLift (Nat.Prime 1297) := ⟨by
  refine lucas_list 1297 10 [2,2,2,2,3,3,3,3] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc19.down,pc19.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc543 : PLift (Nat.Prime 708163) := ⟨by
  refine lucas_list 708163 2 [2,3,7,13,1297] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc1.down,pc3.down,pc542.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc544 : PLift (Nat.Prime 1504138213) := ⟨by
  refine lucas_list 1504138213 2 [2,2,3,3,59,708163] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc28.down,pc543.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc545 : PLift (Nat.Prime 1069) := ⟨by
  refine lucas_list 1069 6 [2,2,3,89] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc97.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc546 : PLift (Nat.Prime 8903222089) := ⟨by
  refine lucas_list 8903222089 13 [2,2,2,3,37,83,113,1069] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc4.down,pc13.down,pc17.down,pc545.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc547 : PLift (Nat.Prime 93133) := ⟨by
  refine lucas_list 93133 6 [2,2,3,3,13,199] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc3.down,pc262.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc548 : PLift (Nat.Prime 2621) := ⟨by
  refine lucas_list 2621 2 [2,2,5,131] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc47.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc549 : PLift (Nat.Prime 38691203) := ⟨by
  refine lucas_list 38691203 2 [2,11,11,61,2621] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc2.down,pc2.down,pc110.down,pc548.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc550 : PLift (Nat.Prime 1866575605061483) := ⟨by
  refine lucas_list 1866575605061483 2 [2,7,37,93133,38691203] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc4.down,pc547.down,pc549.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc551 : PLift (Nat.Prime 530627331953030405975241162395397859669) := ⟨by
  refine lucas_list 530627331953030405975241162395397859669 7 [2,2,3,29,61,1504138213,8903222089,1866575605061483] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc81.down,pc110.down,pc544.down,pc546.down,pc550.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc552 : PLift (Nat.Prime 72047817630210000485677936198920432067383702541011343) := ⟨by
  refine lucas_list 72047817630210000485677936198920432067383702541011343 3 [2,3,3,43,175424502457,530627331953030405975241162395397859669] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc60.down,pc541.down,pc551.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc553 : PLift (Nat.Prime 283) := ⟨by norm_num⟩

private def pc554 : PLift (Nat.Prime 56503) := ⟨by
  refine lucas_list 56503 3 [2,3,3,43,73] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc60.down,pc100.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc555 : PLift (Nat.Prime 3539) := ⟨by
  refine lucas_list 3539 2 [2,29,61] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc81.down,pc110.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc556 : PLift (Nat.Prime 7079) := ⟨by
  refine lucas_list 7079 7 [2,3539] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc555.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc557 : PLift (Nat.Prime 523847) := ⟨by
  refine lucas_list 523847 5 [2,37,7079] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc4.down,pc556.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc558 : PLift (Nat.Prime 277) := ⟨by norm_num⟩

private def pc559 : PLift (Nat.Prime 773) := ⟨by norm_num⟩

private def pc560 : PLift (Nat.Prime 1879) := ⟨by
  refine lucas_list 1879 6 [2,3,313] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc150.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc561 : PLift (Nat.Prime 378998024179) := ⟨by
  refine lucas_list 378998024179 2 [2,3,157,277,773,1879] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc182.down,pc558.down,pc559.down,pc560.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc562 : PLift (Nat.Prime 1811) := ⟨by
  refine lucas_list 1811 6 [2,5,181] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc14.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc563 : PLift (Nat.Prime 5849) := ⟨by
  refine lucas_list 5849 3 [2,2,2,17,43] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc23.down,pc60.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc564 : PLift (Nat.Prime 601) := ⟨by norm_num⟩

private def pc565 : PLift (Nat.Prime 54091) := ⟨by
  refine lucas_list 54091 3 [2,3,3,5,601] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc0.down,pc564.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc566 : PLift (Nat.Prime 109696549) := ⟨by
  refine lucas_list 109696549 10 [2,2,3,13,13,54091] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc3.down,pc3.down,pc565.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc567 : PLift (Nat.Prime 38496906906061) := ⟨by
  refine lucas_list 38496906906061 11 [2,2,3,5,5849,109696549] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc563.down,pc566.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc568 : PLift (Nat.Prime 106127195045235595093) := ⟨by
  refine lucas_list 106127195045235595093 5 [2,2,3,3,73,1049,38496906906061] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc100.down,pc166.down,pc567.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc569 : PLift (Nat.Prime 78800503593037881712503431) := ⟨by
  refine lucas_list 78800503593037881712503431 13 [2,5,41,1811,106127195045235595093] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc5.down,pc562.down,pc568.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc570 : PLift (Nat.Prime 72047817630210000485677936198920432067383702541011937) := ⟨by
  refine lucas_list 72047817630210000485677936198920432067383702541011937 5 [2,2,2,2,2,3,3,283,56503,523847,378998024179,78800503593037881712503431] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc553.down,pc554.down,pc557.down,pc561.down,pc569.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc571 : PLift (Nat.Prime 14327) := ⟨by
  refine lucas_list 14327 5 [2,13,19,29] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc3.down,pc16.down,pc81.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc572 : PLift (Nat.Prime 286541) := ⟨by
  refine lucas_list 286541 2 [2,2,5,14327] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc571.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc573 : PLift (Nat.Prime 36541) := ⟨by
  refine lucas_list 36541 10 [2,2,3,3,5,7,29] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc0.down,pc1.down,pc81.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc574 : PLift (Nat.Prime 4092593) := ⟨by
  refine lucas_list 4092593 3 [2,2,2,2,7,36541] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc1.down,pc573.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc575 : PLift (Nat.Prime 367) := ⟨by norm_num⟩

private def pc576 : PLift (Nat.Prime 102761) := ⟨by
  refine lucas_list 102761 6 [2,2,2,5,7,367] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc1.down,pc575.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc577 : PLift (Nat.Prime 16030717) := ⟨by
  refine lucas_list 16030717 2 [2,2,3,13,102761] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc3.down,pc576.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc578 : PLift (Nat.Prime 96184303) := ⟨by
  refine lucas_list 96184303 6 [2,3,16030717] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc577.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc579 : PLift (Nat.Prime 1154211637) := ⟨by
  refine lucas_list 1154211637 6 [2,2,3,96184303] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc578.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc580 : PLift (Nat.Prime 2019870364751) := ⟨by
  refine lucas_list 2019870364751 7 [2,5,5,5,7,1154211637] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc0.down,pc1.down,pc579.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc581 : PLift (Nat.Prime 7901) := ⟨by
  refine lucas_list 7901 2 [2,2,5,5,79] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc0.down,pc157.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc582 : PLift (Nat.Prime 56377) := ⟨by
  refine lucas_list 56377 5 [2,2,2,3,3,3,3,3,29] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc19.down,pc19.down,pc19.down,pc81.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc583 : PLift (Nat.Prime 338263) := ⟨by
  refine lucas_list 338263 3 [2,3,56377] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc582.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc584 : PLift (Nat.Prime 33521) := ⟨by
  refine lucas_list 33521 6 [2,2,2,2,5,419] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc240.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc585 : PLift (Nat.Prime 67043) := ⟨by
  refine lucas_list 67043 2 [2,33521] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc584.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc586 : PLift (Nat.Prime 134087) := ⟨by
  refine lucas_list 134087 5 [2,67043] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc585.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc587 : PLift (Nat.Prime 804523) := ⟨by
  refine lucas_list 804523 5 [2,3,134087] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc586.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc588 : PLift (Nat.Prime 67579933) := ⟨by
  refine lucas_list 67579933 14 [2,2,3,7,804523] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc1.down,pc587.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc589 : PLift (Nat.Prime 675799331) := ⟨by
  refine lucas_list 675799331 2 [2,5,67579933] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc588.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc590 : PLift (Nat.Prime 32003707274287421) := ⟨by
  refine lucas_list 32003707274287421 2 [2,2,5,7,338263,675799331] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc1.down,pc583.down,pc589.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc591 : PLift (Nat.Prime 2220546437755582554122932639) := ⟨by
  refine lucas_list 2220546437755582554122932639 3 [2,3,3,59,7901,8269,32003707274287421] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc28.down,pc581.down,pc206.down,pc590.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc592 : PLift (Nat.Prime 10014646650599190067509233131649940057366334653200433329) := ⟨by
  refine lucas_list 10014646650599190067509233131649940057366334653200433329 6 [2,2,2,2,7,17,286541,4092593,2019870364751,2220546437755582554122932639] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc1.down,pc23.down,pc572.down,pc574.down,pc580.down,pc591.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc593 : PLift (Nat.Prime 3881) := ⟨by
  refine lucas_list 3881 13 [2,2,2,5,97] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc338.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc594 : PLift (Nat.Prime 124193) := ⟨by
  refine lucas_list 124193 3 [2,2,2,2,2,3881] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc593.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc595 : PLift (Nat.Prime 1738703) := ⟨by
  refine lucas_list 1738703 5 [2,7,124193] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc594.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc596 : PLift (Nat.Prime 2087) := ⟨by
  refine lucas_list 2087 5 [2,7,149] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc269.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc597 : PLift (Nat.Prime 3761) := ⟨by
  refine lucas_list 3761 3 [2,2,2,2,5,47] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc172.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc598 : PLift (Nat.Prime 973301669) := ⟨by
  refine lucas_list 973301669 2 [2,2,31,2087,3761] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc46.down,pc596.down,pc597.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc599 : PLift (Nat.Prime 1277) := ⟨by
  refine lucas_list 1277 2 [2,2,11,29] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc2.down,pc81.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc600 : PLift (Nat.Prime 13469) := ⟨by
  refine lucas_list 13469 2 [2,2,7,13,37] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc3.down,pc4.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc601 : PLift (Nat.Prime 621347) := ⟨by
  refine lucas_list 621347 2 [2,11,61,463] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc2.down,pc110.down,pc61.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc602 : PLift (Nat.Prime 644051) := ⟨by
  refine lucas_list 644051 2 [2,5,5,11,1171] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc2.down,pc149.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc603 : PLift (Nat.Prime 171996647) := ⟨by
  refine lucas_list 171996647 7 [2,37,43,191,283] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc4.down,pc60.down,pc34.down,pc553.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc604 : PLift (Nat.Prime 1799772914209) := ⟨by
  refine lucas_list 1799772914209 11 [2,2,2,2,2,3,109,171996647] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc38.down,pc603.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc605 : PLift (Nat.Prime 954489311600185127532769550065195451) := ⟨by
  refine lucas_list 954489311600185127532769550065195451 2 [2,5,5,23,67,1277,13469,621347,644051,1799772914209] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc37.down,pc119.down,pc599.down,pc600.down,pc601.down,pc602.down,pc604.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc606 : PLift (Nat.Prime 10014646650599190067509233131649940057366334653200433401) := ⟨by
  refine lucas_list 10014646650599190067509233131649940057366334653200433401 7 [2,2,2,5,5,31,1738703,973301669,954489311600185127532769550065195451] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc0.down,pc46.down,pc595.down,pc598.down,pc605.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc607 : PLift (Nat.Prime 5805691) := ⟨by
  refine lucas_list 5805691 2 [2,3,5,11,73,241] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc2.down,pc100.down,pc235.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc608 : PLift (Nat.Prime 307) := ⟨by norm_num⟩

private def pc609 : PLift (Nat.Prime 14737) := ⟨by
  refine lucas_list 14737 10 [2,2,2,2,3,307] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc608.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc610 : PLift (Nat.Prime 1289) := ⟨by
  refine lucas_list 1289 6 [2,2,2,7,23] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc1.down,pc37.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc611 : PLift (Nat.Prime 195929) := ⟨by
  refine lucas_list 195929 3 [2,2,2,19,1289] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc16.down,pc610.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc612 : PLift (Nat.Prime 5877871) := ⟨by
  refine lucas_list 5877871 6 [2,3,5,195929] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc611.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc613 : PLift (Nat.Prime 866221849271) := ⟨by
  refine lucas_list 866221849271 7 [2,5,14737,5877871] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc609.down,pc612.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc614 : PLift (Nat.Prime 193387) := ⟨by
  refine lucas_list 193387 2 [2,3,167,193] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc11.down,pc204.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc615 : PLift (Nat.Prime 523) := ⟨by norm_num⟩

private def pc616 : PLift (Nat.Prime 1263569) := ⟨by
  refine lucas_list 1263569 3 [2,2,2,2,151,523] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc223.down,pc615.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc617 : PLift (Nat.Prime 3907) := ⟨by
  refine lucas_list 3907 2 [2,3,3,7,31] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc1.down,pc46.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc618 : PLift (Nat.Prime 11525651) := ⟨by
  refine lucas_list 11525651 2 [2,5,5,59,3907] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc28.down,pc617.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc619 : PLift (Nat.Prime 6997) := ⟨by
  refine lucas_list 6997 5 [2,2,3,11,53] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc2.down,pc9.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc620 : PLift (Nat.Prime 487) := ⟨by norm_num⟩

private def pc621 : PLift (Nat.Prime 160711) := ⟨by
  refine lucas_list 160711 11 [2,3,5,11,487] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc2.down,pc620.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc622 : PLift (Nat.Prime 4497979469) := ⟨by
  refine lucas_list 4497979469 2 [2,2,6997,160711] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc619.down,pc621.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc623 : PLift (Nat.Prime 35983835753) := ⟨by
  refine lucas_list 35983835753 3 [2,2,2,4497979469] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc622.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc624 : PLift (Nat.Prime 5472590084976440709477447941287) := ⟨by
  refine lucas_list 5472590084976440709477447941287 3 [2,3,3,3,193387,1263569,11525651,35983835753] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc614.down,pc616.down,pc618.down,pc623.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc625 : PLift (Nat.Prime 18659743284054613346074376458281325887199678162850947) := ⟨by
  refine lucas_list 18659743284054613346074376458281325887199678162850947 2 [2,3,113,5805691,866221849271,5472590084976440709477447941287] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc17.down,pc607.down,pc613.down,pc624.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc626 : PLift (Nat.Prime 1567418435860587521070247622495631374524772965679479549) := ⟨by
  refine lucas_list 1567418435860587521070247622495631374524772965679479549 2 [2,2,3,7,18659743284054613346074376458281325887199678162850947] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc1.down,pc625.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc627 : PLift (Nat.Prime 1492182350939279320058875736615841068547583863326864530649) := ⟨by
  refine lucas_list 1492182350939279320058875736615841068547583863326864530649 3 [2,2,2,7,17,1567418435860587521070247622495631374524772965679479549] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc1.down,pc23.down,pc626.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc628 : PLift (Nat.Prime 3917) := ⟨by
  refine lucas_list 3917 2 [2,2,11,89] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc2.down,pc97.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc629 : PLift (Nat.Prime 31337) := ⟨by
  refine lucas_list 31337 3 [2,2,2,3917] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc628.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc630 : PLift (Nat.Prime 9651797) := ⟨by
  refine lucas_list 9651797 2 [2,2,7,11,31337] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc2.down,pc629.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc631 : PLift (Nat.Prime 8329) := ⟨by
  refine lucas_list 8329 7 [2,2,2,3,347] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc368.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc632 : PLift (Nat.Prime 4097869) := ⟨by
  refine lucas_list 4097869 10 [2,2,3,41,8329] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc5.down,pc631.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc633 : PLift (Nat.Prime 9299201) := ⟨by
  refine lucas_list 9299201 3 [2,2,2,2,2,2,2,2,5,5,1453] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc0.down,pc273.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc634 : PLift (Nat.Prime 557) := ⟨by norm_num⟩

private def pc635 : PLift (Nat.Prime 475679) := ⟨by
  refine lucas_list 475679 7 [2,7,61,557] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc110.down,pc634.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc636 : PLift (Nat.Prime 631) := ⟨by norm_num⟩

private def pc637 : PLift (Nat.Prime 20771) := ⟨by
  refine lucas_list 20771 2 [2,5,31,67] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc46.down,pc119.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc638 : PLift (Nat.Prime 50329) := ⟨by
  refine lucas_list 50329 7 [2,2,2,3,3,3,233] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc19.down,pc353.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc639 : PLift (Nat.Prime 3033011334435743) := ⟨by
  refine lucas_list 3033011334435743 5 [2,11,11,19,631,20771,50329] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc2.down,pc2.down,pc16.down,pc636.down,pc637.down,pc638.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc640 : PLift (Nat.Prime 343372072055628231090287) := ⟨by
  refine lucas_list 343372072055628231090287 10 [2,7,17,475679,3033011334435743] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc23.down,pc635.down,pc639.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc641 : PLift (Nat.Prime 12644620226693809604644790724320521) := ⟨by
  refine lucas_list 12644620226693809604644790724320521 29 [2,2,2,3,3,5,11,9299201,343372072055628231090287] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc0.down,pc2.down,pc633.down,pc640.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc642 : PLift (Nat.Prime 2619920452638059486136183388917452955784648939) := ⟨by
  refine lucas_list 2619920452638059486136183388917452955784648939 2 [2,3,3,53,53,4097869,12644620226693809604644790724320521] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc9.down,pc9.down,pc632.down,pc641.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc643 : PLift (Nat.Prime 1492182350939279320058875736615841068547583863326864530831) := ⟨by
  refine lucas_list 1492182350939279320058875736615841068547583863326864530831 6 [2,3,5,7,281,9651797,2619920452638059486136183388917452955784648939] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc1.down,pc212.down,pc630.down,pc642.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc644 : PLift (Nat.Prime 360769) := ⟨by
  refine lucas_list 360769 7 [2,2,2,2,2,2,3,1879] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc560.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc645 : PLift (Nat.Prime 14430761) := ⟨by
  refine lucas_list 14430761 3 [2,2,2,5,360769] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc644.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc646 : PLift (Nat.Prime 711317) := ⟨by
  refine lucas_list 711317 2 [2,2,79,2251] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc157.down,pc474.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc647 : PLift (Nat.Prime 44545515809) := ⟨by
  refine lucas_list 44545515809 3 [2,2,2,2,2,19,103,711317] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc16.down,pc62.down,pc646.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc648 : PLift (Nat.Prime 9803) := ⟨by
  refine lucas_list 9803 2 [2,13,13,29] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc3.down,pc3.down,pc81.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc649 : PLift (Nat.Prime 6112190107) := ⟨by
  refine lucas_list 6112190107 2 [2,3,3,11,47,67,9803] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc2.down,pc172.down,pc119.down,pc648.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc650 : PLift (Nat.Prime 7369) := ⟨by
  refine lucas_list 7369 7 [2,2,2,3,307] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc608.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc651 : PLift (Nat.Prime 221071) := ⟨by
  refine lucas_list 221071 3 [2,3,5,7369] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc650.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc652 : PLift (Nat.Prime 5557) := ⟨by
  refine lucas_list 5557 2 [2,2,3,463] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc61.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc653 : PLift (Nat.Prime 2889641) := ⟨by
  refine lucas_list 2889641 3 [2,2,2,5,13,5557] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc3.down,pc652.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc654 : PLift (Nat.Prime 569) := ⟨by norm_num⟩

private def pc655 : PLift (Nat.Prime 1103) := ⟨by
  refine lucas_list 1103 5 [2,19,29] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc16.down,pc81.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc656 : PLift (Nat.Prime 2207) := ⟨by
  refine lucas_list 2207 5 [2,1103] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc655.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc657 : PLift (Nat.Prime 37673491) := ⟨by
  refine lucas_list 37673491 7 [2,3,5,569,2207] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc654.down,pc656.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc658 : PLift (Nat.Prime 4957682984127523153607) := ⟨by
  refine lucas_list 4957682984127523153607 5 [2,103,221071,2889641,37673491] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc62.down,pc651.down,pc653.down,pc657.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc659 : PLift (Nat.Prime 172541301263255605851298495685313607) := ⟨by
  refine lucas_list 172541301263255605851298495685313607 3 [2,3,13,73,6112190107,4957682984127523153607] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc3.down,pc100.down,pc649.down,pc658.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc660 : PLift (Nat.Prime 37932581648456427159745831014981818409206256458309182507) := ⟨by
  refine lucas_list 37932581648456427159745831014981818409206256458309182507 2 [2,3,3,19,14430761,44545515809,172541301263255605851298495685313607] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc16.down,pc645.down,pc647.down,pc659.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc661 : PLift (Nat.Prime 227595489890738562958474986089890910455237538749855095043) := ⟨by
  refine lucas_list 227595489890738562958474986089890910455237538749855095043 3 [2,3,37932581648456427159745831014981818409206256458309182507] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc660.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc662 : PLift (Nat.Prime 225319534991831177328890236228992001350685163362356544092571) := ⟨by
  refine lucas_list 225319534991831177328890236228992001350685163362356544092571 3 [2,3,3,5,11,227595489890738562958474986089890910455237538749855095043] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc0.down,pc2.down,pc661.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc663 : PLift (Nat.Prime 409) := ⟨by norm_num⟩

private def pc664 : PLift (Nat.Prime 659) := ⟨by norm_num⟩

private def pc665 : PLift (Nat.Prime 936889757) := ⟨by
  refine lucas_list 936889757 3 [2,2,11,79,409,659] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc2.down,pc157.down,pc663.down,pc664.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc666 : PLift (Nat.Prime 45833) := ⟨by
  refine lucas_list 45833 5 [2,2,2,17,337] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc23.down,pc506.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc667 : PLift (Nat.Prime 766786091) := ⟨by
  refine lucas_list 766786091 2 [2,5,7,239,45833] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc1.down,pc147.down,pc666.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc668 : PLift (Nat.Prime 4013) := ⟨by
  refine lucas_list 4013 2 [2,2,17,59] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc23.down,pc28.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc669 : PLift (Nat.Prime 48157) := ⟨by
  refine lucas_list 48157 5 [2,2,3,4013] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc668.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc670 : PLift (Nat.Prime 2311537) := ⟨by
  refine lucas_list 2311537 5 [2,2,2,2,3,48157] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc669.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc671 : PLift (Nat.Prime 971) := ⟨by norm_num⟩

private def pc672 : PLift (Nat.Prime 4463) := ⟨by
  refine lucas_list 4463 5 [2,23,97] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc37.down,pc338.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc673 : PLift (Nat.Prime 210421) := ⟨by
  refine lucas_list 210421 6 [2,2,3,3,5,7,167] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc0.down,pc1.down,pc11.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc674 : PLift (Nat.Prime 124902428164983425659) := ⟨by
  refine lucas_list 124902428164983425659 10 [2,3,13,971,1279,1373,4463,210421] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc3.down,pc671.down,pc322.down,pc361.down,pc672.down,pc673.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc675 : PLift (Nat.Prime 207875940547104930814220075761) := ⟨by
  refine lucas_list 207875940547104930814220075761 19 [2,2,2,2,3,3,5,2311537,124902428164983425659] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc0.down,pc670.down,pc674.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc676 : PLift (Nat.Prime 49094084998439401309885267804802320397309) := ⟨by
  refine lucas_list 49094084998439401309885267804802320397309 2 [2,2,7,11,766786091,207875940547104930814220075761] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc2.down,pc667.down,pc675.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc677 : PLift (Nat.Prime 5364750833138837555449767529261714317873456270532298668879) := ⟨by
  refine lucas_list 5364750833138837555449767529261714317873456270532298668879 3 [2,3,3,7,23,167,241,936889757,49094084998439401309885267804802320397309] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc1.down,pc37.down,pc11.down,pc235.down,pc665.down,pc676.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc678 : PLift (Nat.Prime 225319534991831177328890236228992001350685163362356544092919) := ⟨by
  refine lucas_list 225319534991831177328890236228992001350685163362356544092919 3 [2,3,7,5364750833138837555449767529261714317873456270532298668879] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc1.down,pc677.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc679 : PLift (Nat.Prime 827) := ⟨by norm_num⟩

private def pc680 : PLift (Nat.Prime 1867) := ⟨by
  refine lucas_list 1867 2 [2,3,311] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc50.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc681 : PLift (Nat.Prime 4019) := ⟨by
  refine lucas_list 4019 2 [2,7,7,41] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc1.down,pc5.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc682 : PLift (Nat.Prime 48973) := ⟨by
  refine lucas_list 48973 5 [2,2,3,7,11,53] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc1.down,pc2.down,pc9.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc683 : PLift (Nat.Prime 1249) := ⟨by
  refine lucas_list 1249 7 [2,2,2,2,2,3,13] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc3.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc684 : PLift (Nat.Prime 761) := ⟨by norm_num⟩

private def pc685 : PLift (Nat.Prime 4567) := ⟨by
  refine lucas_list 4567 3 [2,3,761] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc684.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc686 : PLift (Nat.Prime 22816733) := ⟨by
  refine lucas_list 22816733 2 [2,2,1249,4567] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc683.down,pc685.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc687 : PLift (Nat.Prime 67765697011) := ⟨by
  refine lucas_list 67765697011 10 [2,3,3,3,5,11,22816733] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc0.down,pc2.down,pc686.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc688 : PLift (Nat.Prime 1897439516309) := ⟨by
  refine lucas_list 1897439516309 2 [2,2,7,67765697011] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc687.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc689 : PLift (Nat.Prime 154291) := ⟨by
  refine lucas_list 154291 3 [2,3,5,37,139] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc4.down,pc391.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc690 : PLift (Nat.Prime 541) := ⟨by norm_num⟩

private def pc691 : PLift (Nat.Prime 15149) := ⟨by
  refine lucas_list 15149 2 [2,2,7,541] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc690.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc692 : PLift (Nat.Prime 363577) := ⟨by
  refine lucas_list 363577 5 [2,2,2,3,15149] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc691.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc693 : PLift (Nat.Prime 101801561) := ⟨by
  refine lucas_list 101801561 3 [2,2,2,5,7,363577] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc1.down,pc692.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc694 : PLift (Nat.Prime 29989) := ⟨by
  refine lucas_list 29989 2 [2,2,3,3,7,7,17] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc1.down,pc1.down,pc23.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc695 : PLift (Nat.Prime 757) := ⟨by norm_num⟩

private def pc696 : PLift (Nat.Prime 1637) := ⟨by
  refine lucas_list 1637 2 [2,2,409] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc663.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc697 : PLift (Nat.Prime 76830959) := ⟨by
  refine lucas_list 76830959 7 [2,31,757,1637] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc46.down,pc695.down,pc696.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc698 : PLift (Nat.Prime 138245017767061) := ⟨by
  refine lucas_list 138245017767061 2 [2,2,3,5,29989,76830959] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc694.down,pc697.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc699 : PLift (Nat.Prime 28147117218319088364443) := ⟨by
  refine lucas_list 28147117218319088364443 2 [2,101801561,138245017767061] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc693.down,pc698.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc700 : PLift (Nat.Prime 2840221848226512482696231793103) := ⟨by
  refine lucas_list 2840221848226512482696231793103 6 [2,3,109,154291,28147117218319088364443] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc38.down,pc689.down,pc699.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc701 : PLift (Nat.Prime 1425843087211507248715669773798941725596838800801691955761) := ⟨by
  refine lucas_list 1425843087211507248715669773798941725596838800801691955761 17 [2,2,2,2,3,3,5,1867,4019,48973,1897439516309,2840221848226512482696231793103] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc0.down,pc680.down,pc681.down,pc682.down,pc688.down,pc700.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc702 : PLift (Nat.Prime 35375166993717494840635767087951744212057570647889977422430411) := ⟨by
  refine lucas_list 35375166993717494840635767087951744212057570647889977422430411 2 [2,3,5,827,1425843087211507248715669773798941725596838800801691955761] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc679.down,pc701.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc703 : PLift (Nat.Prime 1601) := ⟨by
  refine lucas_list 1601 3 [2,2,2,2,2,2,5,5] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc0.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc704 : PLift (Nat.Prime 3203) := ⟨by
  refine lucas_list 3203 2 [2,1601] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc703.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc705 : PLift (Nat.Prime 4868561) := ⟨by
  refine lucas_list 4868561 3 [2,2,2,2,5,19,3203] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc16.down,pc704.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc706 : PLift (Nat.Prime 303013) := ⟨by
  refine lucas_list 303013 2 [2,2,3,3,19,443] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc16.down,pc20.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc707 : PLift (Nat.Prime 2521) := ⟨by
  refine lucas_list 2521 17 [2,2,2,3,3,5,7] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc0.down,pc1.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc708 : PLift (Nat.Prime 18030193) := ⟨by
  refine lucas_list 18030193 5 [2,2,2,2,3,149,2521] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc269.down,pc707.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc709 : PLift (Nat.Prime 3361) := ⟨by
  refine lucas_list 3361 22 [2,2,2,2,2,3,5,7] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc0.down,pc1.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc710 : PLift (Nat.Prime 188686541) := ⟨by
  refine lucas_list 188686541 2 [2,2,5,7,401,3361] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc1.down,pc87.down,pc709.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc711 : PLift (Nat.Prime 62483) := ⟨by
  refine lucas_list 62483 2 [2,7,4463] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc672.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc712 : PLift (Nat.Prime 1874491) := ⟨by
  refine lucas_list 1874491 10 [2,3,5,62483] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc711.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc713 : PLift (Nat.Prime 468622751) := ⟨by
  refine lucas_list 468622751 14 [2,5,5,5,1874491] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc0.down,pc712.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc714 : PLift (Nat.Prime 769) := ⟨by norm_num⟩

private def pc715 : PLift (Nat.Prime 14009) := ⟨by
  refine lucas_list 14009 3 [2,2,2,17,103] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc23.down,pc62.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc716 : PLift (Nat.Prime 829) := ⟨by norm_num⟩

private def pc717 : PLift (Nat.Prime 84559) := ⟨by
  refine lucas_list 84559 3 [2,3,17,829] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc23.down,pc716.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc718 : PLift (Nat.Prime 38897141) := ⟨by
  refine lucas_list 38897141 2 [2,2,5,23,84559] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc37.down,pc717.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc719 : PLift (Nat.Prime 25142149627131661) := ⟨by
  refine lucas_list 25142149627131661 6 [2,2,3,5,769,14009,38897141] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc714.down,pc715.down,pc718.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc720 : PLift (Nat.Prime 53247458180451075396655127066288509830876316937057) := ⟨by
  refine lucas_list 53247458180451075396655127066288509830876316937057 3 [2,2,2,2,2,137,303013,18030193,188686541,468622751,25142149627131661] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc29.down,pc706.down,pc708.down,pc710.down,pc713.down,pc719.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc721 : PLift (Nat.Prime 35375166993717494840635767087951744212057570647889977422431467) := ⟨by
  refine lucas_list 35375166993717494840635767087951744212057570647889977422431467 3 [2,3,3,3,7,19,19,4868561,53247458180451075396655127066288509830876316937057] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc1.down,pc16.down,pc16.down,pc705.down,pc720.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc722 : PLift (Nat.Prime 593) := ⟨by norm_num⟩

private def pc723 : PLift (Nat.Prime 1187) := ⟨by
  refine lucas_list 1187 2 [2,593] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc722.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc724 : PLift (Nat.Prime 6299) := ⟨by
  refine lucas_list 6299 2 [2,47,67] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc172.down,pc119.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc725 : PLift (Nat.Prime 38767) := ⟨by
  refine lucas_list 38767 5 [2,3,7,13,71] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc1.down,pc3.down,pc239.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc726 : PLift (Nat.Prime 41729) := ⟨by
  refine lucas_list 41729 3 [2,2,2,2,2,2,2,2,163] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc200.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc727 : PLift (Nat.Prime 751123) := ⟨by
  refine lucas_list 751123 3 [2,3,3,41729] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc726.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc728 : PLift (Nat.Prime 815325989549) := ⟨by
  refine lucas_list 815325989549 2 [2,2,7,38767,751123] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc1.down,pc725.down,pc727.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc729 : PLift (Nat.Prime 137197) := ⟨by
  refine lucas_list 137197 2 [2,2,3,3,37,103] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc4.down,pc62.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc730 : PLift (Nat.Prime 823183) := ⟨by
  refine lucas_list 823183 3 [2,3,137197] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc729.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc731 : PLift (Nat.Prime 2903) := ⟨by
  refine lucas_list 2903 5 [2,1451] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc184.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc732 : PLift (Nat.Prime 17419) := ⟨by
  refine lucas_list 17419 3 [2,3,2903] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc731.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc733 : PLift (Nat.Prime 152501) := ⟨by
  refine lucas_list 152501 2 [2,2,5,5,5,5,61] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc0.down,pc0.down,pc0.down,pc110.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc734 : PLift (Nat.Prime 127507916113) := ⟨by
  refine lucas_list 127507916113 5 [2,2,2,2,3,17419,152501] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc732.down,pc733.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc735 : PLift (Nat.Prime 41911) := ⟨by
  refine lucas_list 41911 3 [2,3,5,11,127] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc2.down,pc127.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc736 : PLift (Nat.Prime 5591) := ⟨by
  refine lucas_list 5591 11 [2,5,13,43] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc3.down,pc60.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc737 : PLift (Nat.Prime 33547) := ⟨by
  refine lucas_list 33547 2 [2,3,5591] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc736.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc738 : PLift (Nat.Prime 53339731) := ⟨by
  refine lucas_list 53339731 2 [2,3,5,53,33547] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc9.down,pc737.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc739 : PLift (Nat.Prime 95584797953) := ⟨by
  refine lucas_list 95584797953 5 [2,2,2,2,2,2,2,2,7,53339731] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc1.down,pc738.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc740 : PLift (Nat.Prime 338779647566578981024531) := ⟨by
  refine lucas_list 338779647566578981024531 3 [2,3,5,19,89,1667,41911,95584797953] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc16.down,pc97.down,pc475.down,pc735.down,pc739.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc741 : PLift (Nat.Prime 64368133037650006394660891) := ⟨by
  refine lucas_list 64368133037650006394660891 2 [2,5,19,338779647566578981024531] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc16.down,pc740.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc742 : PLift (Nat.Prime 13512460877120879785320339428741010980443979) := ⟨by
  refine lucas_list 13512460877120879785320339428741010980443979 2 [2,823183,127507916113,64368133037650006394660891] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc730.down,pc734.down,pc741.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc743 : PLift (Nat.Prime 5766152219975951659023630035336134306565384015606066319856071611) := ⟨by
  refine lucas_list 5766152219975951659023630035336134306565384015606066319856071611 2 [2,5,7,1187,6299,815325989549,13512460877120879785320339428741010980443979] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc1.down,pc723.down,pc724.down,pc728.down,pc742.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc744 : PLift (Nat.Prime 54779) := ⟨by
  refine lucas_list 54779 2 [2,61,449] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc110.down,pc313.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc745 : PLift (Nat.Prime 73477) := ⟨by
  refine lucas_list 73477 6 [2,2,3,3,13,157] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc3.down,pc182.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc746 : PLift (Nat.Prime 20643907) := ⟨by
  refine lucas_list 20643907 2 [2,3,67,89,577] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc119.down,pc97.down,pc453.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc747 : PLift (Nat.Prime 2633) := ⟨by
  refine lucas_list 2633 3 [2,2,2,7,47] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc1.down,pc172.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc748 : PLift (Nat.Prime 142183) := ⟨by
  refine lucas_list 142183 17 [2,3,3,3,2633] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc747.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc749 : PLift (Nat.Prime 638970403) := ⟨by
  refine lucas_list 638970403 2 [2,3,7,107,142183] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc1.down,pc211.down,pc748.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc750 : PLift (Nat.Prime 11248001) := ⟨by
  refine lucas_list 11248001 3 [2,2,2,2,2,2,2,5,5,5,19,37] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc0.down,pc0.down,pc16.down,pc4.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc751 : PLift (Nat.Prime 521) := ⟨by norm_num⟩

private def pc752 : PLift (Nat.Prime 9521) := ⟨by
  refine lucas_list 9521 3 [2,2,2,2,5,7,17] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc1.down,pc23.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc753 : PLift (Nat.Prime 22609690079) := ⟨by
  refine lucas_list 22609690079 7 [2,43,53,521,9521] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc60.down,pc9.down,pc751.down,pc752.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc754 : PLift (Nat.Prime 464437) := ⟨by
  refine lucas_list 464437 5 [2,2,3,3,7,19,97] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc1.down,pc16.down,pc338.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc755 : PLift (Nat.Prime 1015040067737) := ⟨by
  refine lucas_list 1015040067737 3 [2,2,2,257,1063,464437] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc234.down,pc107.down,pc754.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc756 : PLift (Nat.Prime 12906935682333801887036659261151) := ⟨by
  refine lucas_list 12906935682333801887036659261151 7 [2,5,5,11248001,22609690079,1015040067737] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc750.down,pc753.down,pc755.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc757 : PLift (Nat.Prime 103255485458670415096293274089209) := ⟨by
  refine lucas_list 103255485458670415096293274089209 3 [2,2,2,12906935682333801887036659261151] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc756.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc758 : PLift (Nat.Prime 5766152219975951659023630035336134306565384015606066319856071749) := ⟨by
  refine lucas_list 5766152219975951659023630035336134306565384015606066319856071749 2 [2,2,13,113,179,54779,73477,20643907,638970403,103255485458670415096293274089209] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc3.down,pc17.down,pc42.down,pc744.down,pc745.down,pc746.down,pc749.down,pc757.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc759 : PLift (Nat.Prime 1423) := ⟨by
  refine lucas_list 1423 3 [2,3,3,79] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc157.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc760 : PLift (Nat.Prime 5693) := ⟨by
  refine lucas_list 5693 2 [2,2,1423] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc759.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc761 : PLift (Nat.Prime 6449) := ⟨by
  refine lucas_list 6449 3 [2,2,2,2,13,31] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc3.down,pc46.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc762 : PLift (Nat.Prime 12899) := ⟨by
  refine lucas_list 12899 2 [2,6449] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc761.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc763 : PLift (Nat.Prime 25799) := ⟨by
  refine lucas_list 25799 7 [2,12899] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc762.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc764 : PLift (Nat.Prime 33343) := ⟨by
  refine lucas_list 33343 3 [2,3,5557] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc652.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc765 : PLift (Nat.Prime 1543) := ⟨by
  refine lucas_list 1543 5 [2,3,257] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc234.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc766 : PLift (Nat.Prime 4801) := ⟨by
  refine lucas_list 4801 7 [2,2,2,2,2,2,3,5,5] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc0.down,pc0.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc767 : PLift (Nat.Prime 229) := ⟨by norm_num⟩

private def pc768 : PLift (Nat.Prime 14657) := ⟨by
  refine lucas_list 14657 3 [2,2,2,2,2,2,229] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc767.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc769 : PLift (Nat.Prime 810385531) := ⟨by
  refine lucas_list 810385531 7 [2,3,5,19,97,14657] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc16.down,pc338.down,pc768.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc770 : PLift (Nat.Prime 2953) := ⟨by
  refine lucas_list 2953 13 [2,2,2,3,3,41] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc5.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc771 : PLift (Nat.Prime 29531) := ⟨by
  refine lucas_list 29531 2 [2,5,2953] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc770.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc772 : PLift (Nat.Prime 945818869) := ⟨by
  refine lucas_list 945818869 6 [2,2,3,17,157,29531] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc23.down,pc182.down,pc771.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc773 : PLift (Nat.Prime 33409) := ⟨by
  refine lucas_list 33409 7 [2,2,2,2,2,2,2,3,3,29] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc19.down,pc81.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc774 : PLift (Nat.Prime 383) := ⟨by norm_num⟩

private def pc775 : PLift (Nat.Prime 1491403) := ⟨by
  refine lucas_list 1491403 3 [2,3,11,59,383] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc2.down,pc28.down,pc774.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc776 : PLift (Nat.Prime 3269102416279471) := ⟨by
  refine lucas_list 3269102416279471 3 [2,3,3,3,3,3,3,3,3,5,33409,1491403] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc19.down,pc19.down,pc19.down,pc19.down,pc19.down,pc0.down,pc773.down,pc775.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc777 : PLift (Nat.Prime 1473348566606824964062097657400440173) := ⟨by
  refine lucas_list 1473348566606824964062097657400440173 2 [2,2,3,7,7,810385531,945818869,3269102416279471] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc1.down,pc1.down,pc769.down,pc772.down,pc776.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc778 : PLift (Nat.Prime 367824416350527065928030804365334690069797) := ⟨by
  refine lucas_list 367824416350527065928030804365334690069797 2 [2,2,13,4801,1473348566606824964062097657400440173] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc3.down,pc766.down,pc777.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc779 : PLift (Nat.Prime 3440506737187769098650780181744682669126397825803) := ⟨by
  refine lucas_list 3440506737187769098650780181744682669126397825803 2 [2,7,433,1543,367824416350527065928030804365334690069797] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc282.down,pc765.down,pc778.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc780 : PLift (Nat.Prime 962947420735983927056946215901134429196419130606213075415963493057) := ⟨by
  refine lucas_list 962947420735983927056946215901134429196419130606213075415963493057 3 [2,2,2,2,2,2,19,47,5693,25799,33343,3440506737187769098650780181744682669126397825803] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc16.down,pc172.down,pc760.down,pc763.down,pc764.down,pc779.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc781 : PLift (Nat.Prime 967) := ⟨by norm_num⟩

private def pc782 : PLift (Nat.Prime 8837) := ⟨by
  refine lucas_list 8837 2 [2,2,47,47] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc172.down,pc172.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc783 : PLift (Nat.Prime 11130961483) := ⟨by
  refine lucas_list 11130961483 3 [2,3,3,19,29,127,8837] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc16.down,pc81.down,pc127.down,pc782.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc784 : PLift (Nat.Prime 66785768899) := ⟨by
  refine lucas_list 66785768899 11 [2,3,11130961483] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc783.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc785 : PLift (Nat.Prime 20929) := ⟨by
  refine lucas_list 20929 7 [2,2,2,2,2,2,3,109] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc19.down,pc38.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc786 : PLift (Nat.Prime 1004551) := ⟨by
  refine lucas_list 1004551 3 [2,3,5,5,37,181] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc0.down,pc4.down,pc14.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc787 : PLift (Nat.Prime 54251) := ⟨by
  refine lucas_list 54251 2 [2,5,5,5,7,31] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc0.down,pc0.down,pc1.down,pc46.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc788 : PLift (Nat.Prime 7699) := ⟨by
  refine lucas_list 7699 3 [2,3,1283] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc284.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc789 : PLift (Nat.Prime 1293433) := ⟨by
  refine lucas_list 1293433 5 [2,2,2,3,7,7699] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc19.down,pc1.down,pc788.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc790 : PLift (Nat.Prime 3329) := ⟨by
  refine lucas_list 3329 3 [2,2,2,2,2,2,2,2,13] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc3.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc791 : PLift (Nat.Prime 206399) := ⟨by
  refine lucas_list 206399 7 [2,31,3329] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc46.down,pc790.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc792 : PLift (Nat.Prime 2889587) := ⟨by
  refine lucas_list 2889587 2 [2,7,206399] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc791.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc793 : PLift (Nat.Prime 4381183) := ⟨by
  refine lucas_list 4381183 3 [2,3,3,3,13,79,79] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc3.down,pc157.down,pc157.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc794 : PLift (Nat.Prime 175247321) := ⟨by
  refine lucas_list 175247321 3 [2,2,2,5,4381183] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc0.down,pc793.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc795 : PLift (Nat.Prime 10514839261) := ⟨by
  refine lucas_list 10514839261 7 [2,2,3,5,175247321] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc0.down,pc794.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc796 : PLift (Nat.Prime 9379236620813) := ⟨by
  refine lucas_list 9379236620813 2 [2,2,223,10514839261] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc6.down,pc795.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc797 : PLift (Nat.Prime 342316203835694308174334452099141) := ⟨by
  refine lucas_list 342316203835694308174334452099141 10 [2,2,3,3,5,54251,1293433,2889587,9379236620813] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc0.down,pc787.down,pc789.down,pc792.down,pc796.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc798 : PLift (Nat.Prime 938121223170044578709555368895032691999792248651) := ⟨by
  refine lucas_list 938121223170044578709555368895032691999792248651 10 [2,3,5,5,11,79,20929,1004551,342316203835694308174334452099141] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc0.down,pc2.down,pc157.down,pc785.down,pc786.down,pc797.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc799 : PLift (Nat.Prime 962947420735983927056946215901134429196419130606213075415963495003) := ⟨by
  refine lucas_list 962947420735983927056946215901134429196419130606213075415963495003 2 [2,3,3,883,967,66785768899,938121223170044578709555368895032691999792248651] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc45.down,pc781.down,pc784.down,pc798.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc800 : PLift (Nat.Prime 1597) := ⟨by
  refine lucas_list 1597 11 [2,2,3,7,19] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc1.down,pc16.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc801 : PLift (Nat.Prime 439) := ⟨by norm_num⟩

private def pc802 : PLift (Nat.Prime 4391) := ⟨by
  refine lucas_list 4391 14 [2,5,439] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc801.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc803 : PLift (Nat.Prime 447883) := ⟨by
  refine lucas_list 447883 3 [2,3,17,4391] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc23.down,pc802.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc804 : PLift (Nat.Prime 5441) := ⟨by
  refine lucas_list 5441 3 [2,2,2,2,2,2,5,17] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc0.down,pc23.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc805 : PLift (Nat.Prime 82899077) := ⟨by
  refine lucas_list 82899077 2 [2,2,13,293,5441] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc3.down,pc366.down,pc804.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc806 : PLift (Nat.Prime 251184203311) := ⟨by
  refine lucas_list 251184203311 12 [2,3,5,101,82899077] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc156.down,pc805.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc807 : PLift (Nat.Prime 150991) := ⟨by
  refine lucas_list 150991 3 [2,3,5,7,719] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc1.down,pc302.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc808 : PLift (Nat.Prime 100560007) := ⟨by
  refine lucas_list 100560007 3 [2,3,3,37,150991] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc4.down,pc807.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc809 : PLift (Nat.Prime 19457) := ⟨by
  refine lucas_list 19457 3 [2,2,2,2,2,2,2,2,2,2,19] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc8.down,pc16.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc810 : PLift (Nat.Prime 155657) := ⟨by
  refine lucas_list 155657 3 [2,2,2,19457] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc809.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc811 : PLift (Nat.Prime 11071) := ⟨by
  refine lucas_list 11071 3 [2,3,3,3,5,41] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc0.down,pc5.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc812 : PLift (Nat.Prime 575693) := ⟨by
  refine lucas_list 575693 2 [2,2,13,11071] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc3.down,pc811.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc813 : PLift (Nat.Prime 3527) := ⟨by
  refine lucas_list 3527 5 [2,41,43] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc5.down,pc60.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc814 : PLift (Nat.Prime 599591) := ⟨by
  refine lucas_list 599591 11 [2,5,17,3527] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc0.down,pc23.down,pc813.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc815 : PLift (Nat.Prime 887) := ⟨by norm_num⟩

private def pc816 : PLift (Nat.Prime 2740831) := ⟨by
  refine lucas_list 2740831 6 [2,3,5,103,887] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc62.down,pc815.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc817 : PLift (Nat.Prime 8246791124322886558159577) := ⟨by
  refine lucas_list 8246791124322886558159577 5 [2,2,2,7,155657,575693,599591,2740831] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc1.down,pc810.down,pc812.down,pc814.down,pc816.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc818 : PLift (Nat.Prime 344287035858231868030046020597) := ⟨by
  refine lucas_list 344287035858231868030046020597 5 [2,2,3,7,7,71,8246791124322886558159577] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc1.down,pc1.down,pc239.down,pc817.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc819 : PLift (Nat.Prime 6024142172048870292270063703230824767147) := ⟨by
  refine lucas_list 6024142172048870292270063703230824767147 2 [2,3,29,100560007,344287035858231868030046020597] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc81.down,pc808.down,pc818.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc820 : PLift (Nat.Prime 108434559096879665260861146658154845808647) := ⟨by
  refine lucas_list 108434559096879665260861146658154845808647 3 [2,3,3,6024142172048870292270063703230824767147] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc819.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc821 : PLift (Nat.Prime 166589903787325219380851695350896256250980509594874862046961683990749) := ⟨by
  refine lucas_list 166589903787325219380851695350896256250980509594874862046961683990749 2 [2,2,3,3,173,1373,1597,447883,251184203311,108434559096879665260861146658154845808647] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc359.down,pc361.down,pc800.down,pc803.down,pc806.down,pc820.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc822 : PLift (Nat.Prime 2417) := ⟨by
  refine lucas_list 2417 3 [2,2,2,2,151] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc8.down,pc8.down,pc223.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc823 : PLift (Nat.Prime 929) := ⟨by norm_num⟩

private def pc824 : PLift (Nat.Prime 13421) := ⟨by
  refine lucas_list 13421 10 [2,2,5,11,61] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc0.down,pc2.down,pc110.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc825 : PLift (Nat.Prime 7904781107) := ⟨by
  refine lucas_list 7904781107 2 [2,317,929,13421] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc56.down,pc823.down,pc824.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc826 : PLift (Nat.Prime 58711) := ⟨by
  refine lucas_list 58711 6 [2,3,5,19,103] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc16.down,pc62.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc827 : PLift (Nat.Prime 587) := ⟨by norm_num⟩

private def pc828 : PLift (Nat.Prime 31699) := ⟨by
  refine lucas_list 31699 2 [2,3,3,3,587] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc19.down,pc19.down,pc827.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc829 : PLift (Nat.Prime 2341) := ⟨by
  refine lucas_list 2341 7 [2,2,3,3,5,13] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc0.down,pc3.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc830 : PLift (Nat.Prime 54044327) := ⟨by
  refine lucas_list 54044327 5 [2,7,17,97,2341] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc1.down,pc23.down,pc338.down,pc829.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc831 : PLift (Nat.Prime 9109) := ⟨by
  refine lucas_list 9109 10 [2,2,3,3,11,23] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc2.down,pc37.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc832 : PLift (Nat.Prime 886469663) := ⟨by
  refine lucas_list 886469663 5 [2,13,19,197,9109] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc3.down,pc16.down,pc433.down,pc831.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc833 : PLift (Nat.Prime 2267) := ⟨by
  refine lucas_list 2267 2 [2,11,103] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc2.down,pc62.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc834 : PLift (Nat.Prime 3163) := ⟨by
  refine lucas_list 3163 3 [2,3,17,31] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc23.down,pc46.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc835 : PLift (Nat.Prime 25598759971) := ⟨by
  refine lucas_list 25598759971 3 [2,3,5,7,17,2267,3163] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc0.down,pc1.down,pc23.down,pc833.down,pc834.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc836 : PLift (Nat.Prime 45385048249420519547) := ⟨by
  refine lucas_list 45385048249420519547 2 [2,886469663,25598759971] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc832.down,pc835.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc837 : PLift (Nat.Prime 30355719668795077073602624392450811021) := ⟨by
  refine lucas_list 30355719668795077073602624392450811021 2 [2,2,3,3,3,3,5,241,31699,54044327,45385048249420519547] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc19.down,pc19.down,pc0.down,pc235.down,pc828.down,pc830.down,pc836.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc838 : PLift (Nat.Prime 794108488838594589375616651790558150003285529438967) := ⟨by
  refine lucas_list 794108488838594589375616651790558150003285529438967 3 [2,3,11,13,23,67,337,58711,30355719668795077073602624392450811021] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc19.down,pc2.down,pc3.down,pc37.down,pc119.down,pc506.down,pc826.down,pc837.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc839 : PLift (Nat.Prime 166589903787325219380851695350896256250980509594874862046961683991541) := ⟨by
  refine lucas_list 166589903787325219380851695350896256250980509594874862046961683991541 2 [2,2,3,3,5,61,2417,7904781107,794108488838594589375616651790558150003285529438967] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc8.down,pc8.down,pc19.down,pc19.down,pc0.down,pc110.down,pc822.down,pc825.down,pc838.down,List.forall_mem_nil Nat.Prime⟩⟩

end A087200Pratt

namespace A087200Pratt

open OMA.S_oeis_a087200

private lemma primorial_succ (n : ℕ) :
    OMA.S_oeis_a087200.primorial (n+1) = OMA.S_oeis_a087200.primorial n * Nat.nth Nat.Prime n := by
  simp only [OMA.S_oeis_a087200.primorial, Finset.prod_range_succ]

private def np0 : PLift (Nat.nth Nat.Prime 0 = 2) := ⟨by
  have h : Nat.count Nat.Prime 2 = 0 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np1 : PLift (Nat.nth Nat.Prime 1 = 3) := ⟨by
  have h : Nat.count Nat.Prime 3 = 1 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np2 : PLift (Nat.nth Nat.Prime 2 = 5) := ⟨by
  have h : Nat.count Nat.Prime 5 = 2 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np3 : PLift (Nat.nth Nat.Prime 3 = 7) := ⟨by
  have h : Nat.count Nat.Prime 7 = 3 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np4 : PLift (Nat.nth Nat.Prime 4 = 11) := ⟨by
  have h : Nat.count Nat.Prime 11 = 4 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np5 : PLift (Nat.nth Nat.Prime 5 = 13) := ⟨by
  have h : Nat.count Nat.Prime 13 = 5 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np6 : PLift (Nat.nth Nat.Prime 6 = 17) := ⟨by
  have h : Nat.count Nat.Prime 17 = 6 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np7 : PLift (Nat.nth Nat.Prime 7 = 19) := ⟨by
  have h : Nat.count Nat.Prime 19 = 7 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np8 : PLift (Nat.nth Nat.Prime 8 = 23) := ⟨by
  have h : Nat.count Nat.Prime 23 = 8 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np9 : PLift (Nat.nth Nat.Prime 9 = 29) := ⟨by
  have h : Nat.count Nat.Prime 29 = 9 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np10 : PLift (Nat.nth Nat.Prime 10 = 31) := ⟨by
  have h : Nat.count Nat.Prime 31 = 10 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np11 : PLift (Nat.nth Nat.Prime 11 = 37) := ⟨by
  have h : Nat.count Nat.Prime 37 = 11 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np12 : PLift (Nat.nth Nat.Prime 12 = 41) := ⟨by
  have h : Nat.count Nat.Prime 41 = 12 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np13 : PLift (Nat.nth Nat.Prime 13 = 43) := ⟨by
  have h : Nat.count Nat.Prime 43 = 13 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np14 : PLift (Nat.nth Nat.Prime 14 = 47) := ⟨by
  have h : Nat.count Nat.Prime 47 = 14 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np15 : PLift (Nat.nth Nat.Prime 15 = 53) := ⟨by
  have h : Nat.count Nat.Prime 53 = 15 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np16 : PLift (Nat.nth Nat.Prime 16 = 59) := ⟨by
  have h : Nat.count Nat.Prime 59 = 16 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np17 : PLift (Nat.nth Nat.Prime 17 = 61) := ⟨by
  have h : Nat.count Nat.Prime 61 = 17 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np18 : PLift (Nat.nth Nat.Prime 18 = 67) := ⟨by
  have h : Nat.count Nat.Prime 67 = 18 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np19 : PLift (Nat.nth Nat.Prime 19 = 71) := ⟨by
  have h : Nat.count Nat.Prime 71 = 19 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np20 : PLift (Nat.nth Nat.Prime 20 = 73) := ⟨by
  have h : Nat.count Nat.Prime 73 = 20 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np21 : PLift (Nat.nth Nat.Prime 21 = 79) := ⟨by
  have h : Nat.count Nat.Prime 79 = 21 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np22 : PLift (Nat.nth Nat.Prime 22 = 83) := ⟨by
  have h : Nat.count Nat.Prime 83 = 22 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np23 : PLift (Nat.nth Nat.Prime 23 = 89) := ⟨by
  have h : Nat.count Nat.Prime 89 = 23 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np24 : PLift (Nat.nth Nat.Prime 24 = 97) := ⟨by
  have h : Nat.count Nat.Prime 97 = 24 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np25 : PLift (Nat.nth Nat.Prime 25 = 101) := ⟨by
  have h : Nat.count Nat.Prime 101 = 25 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np26 : PLift (Nat.nth Nat.Prime 26 = 103) := ⟨by
  have h : Nat.count Nat.Prime 103 = 26 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np27 : PLift (Nat.nth Nat.Prime 27 = 107) := ⟨by
  have h : Nat.count Nat.Prime 107 = 27 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np28 : PLift (Nat.nth Nat.Prime 28 = 109) := ⟨by
  have h : Nat.count Nat.Prime 109 = 28 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np29 : PLift (Nat.nth Nat.Prime 29 = 113) := ⟨by
  have h : Nat.count Nat.Prime 113 = 29 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np30 : PLift (Nat.nth Nat.Prime 30 = 127) := ⟨by
  have h : Nat.count Nat.Prime 127 = 30 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np31 : PLift (Nat.nth Nat.Prime 31 = 131) := ⟨by
  have h : Nat.count Nat.Prime 131 = 31 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np32 : PLift (Nat.nth Nat.Prime 32 = 137) := ⟨by
  have h : Nat.count Nat.Prime 137 = 32 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np33 : PLift (Nat.nth Nat.Prime 33 = 139) := ⟨by
  have h : Nat.count Nat.Prime 139 = 33 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np34 : PLift (Nat.nth Nat.Prime 34 = 149) := ⟨by
  have h : Nat.count Nat.Prime 149 = 34 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np35 : PLift (Nat.nth Nat.Prime 35 = 151) := ⟨by
  have h : Nat.count Nat.Prime 151 = 35 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np36 : PLift (Nat.nth Nat.Prime 36 = 157) := ⟨by
  have h : Nat.count Nat.Prime 157 = 36 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np37 : PLift (Nat.nth Nat.Prime 37 = 163) := ⟨by
  have h : Nat.count Nat.Prime 163 = 37 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np38 : PLift (Nat.nth Nat.Prime 38 = 167) := ⟨by
  have h : Nat.count Nat.Prime 167 = 38 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np39 : PLift (Nat.nth Nat.Prime 39 = 173) := ⟨by
  have h : Nat.count Nat.Prime 173 = 39 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def np40 : PLift (Nat.nth Nat.Prime 40 = 179) := ⟨by
  have h : Nat.count Nat.Prime 179 = 40 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel)⟩

private def pp0 : PLift (OMA.S_oeis_a087200.primorial 0 = 1) := ⟨by simp [OMA.S_oeis_a087200.primorial]⟩

private def pp1 : PLift (OMA.S_oeis_a087200.primorial 1 = 2) := ⟨by
  change OMA.S_oeis_a087200.primorial (0+1) = _
  rw [primorial_succ, pp0.down, np0.down]⟩

private def pp2 : PLift (OMA.S_oeis_a087200.primorial 2 = 6) := ⟨by
  change OMA.S_oeis_a087200.primorial (1+1) = _
  rw [primorial_succ, pp1.down, np1.down]⟩

private def pp3 : PLift (OMA.S_oeis_a087200.primorial 3 = 30) := ⟨by
  change OMA.S_oeis_a087200.primorial (2+1) = _
  rw [primorial_succ, pp2.down, np2.down]⟩

private def pp4 : PLift (OMA.S_oeis_a087200.primorial 4 = 210) := ⟨by
  change OMA.S_oeis_a087200.primorial (3+1) = _
  rw [primorial_succ, pp3.down, np3.down]⟩

private def pp5 : PLift (OMA.S_oeis_a087200.primorial 5 = 2310) := ⟨by
  change OMA.S_oeis_a087200.primorial (4+1) = _
  rw [primorial_succ, pp4.down, np4.down]⟩

private def pp6 : PLift (OMA.S_oeis_a087200.primorial 6 = 30030) := ⟨by
  change OMA.S_oeis_a087200.primorial (5+1) = _
  rw [primorial_succ, pp5.down, np5.down]⟩

private def pp7 : PLift (OMA.S_oeis_a087200.primorial 7 = 510510) := ⟨by
  change OMA.S_oeis_a087200.primorial (6+1) = _
  rw [primorial_succ, pp6.down, np6.down]⟩

private def pp8 : PLift (OMA.S_oeis_a087200.primorial 8 = 9699690) := ⟨by
  change OMA.S_oeis_a087200.primorial (7+1) = _
  rw [primorial_succ, pp7.down, np7.down]⟩

private def pp9 : PLift (OMA.S_oeis_a087200.primorial 9 = 223092870) := ⟨by
  change OMA.S_oeis_a087200.primorial (8+1) = _
  rw [primorial_succ, pp8.down, np8.down]⟩

private def pp10 : PLift (OMA.S_oeis_a087200.primorial 10 = 6469693230) := ⟨by
  change OMA.S_oeis_a087200.primorial (9+1) = _
  rw [primorial_succ, pp9.down, np9.down]⟩

private def pp11 : PLift (OMA.S_oeis_a087200.primorial 11 = 200560490130) := ⟨by
  change OMA.S_oeis_a087200.primorial (10+1) = _
  rw [primorial_succ, pp10.down, np10.down]⟩

private def pp12 : PLift (OMA.S_oeis_a087200.primorial 12 = 7420738134810) := ⟨by
  change OMA.S_oeis_a087200.primorial (11+1) = _
  rw [primorial_succ, pp11.down, np11.down]⟩

private def pp13 : PLift (OMA.S_oeis_a087200.primorial 13 = 304250263527210) := ⟨by
  change OMA.S_oeis_a087200.primorial (12+1) = _
  rw [primorial_succ, pp12.down, np12.down]⟩

private def pp14 : PLift (OMA.S_oeis_a087200.primorial 14 = 13082761331670030) := ⟨by
  change OMA.S_oeis_a087200.primorial (13+1) = _
  rw [primorial_succ, pp13.down, np13.down]⟩

private def pp15 : PLift (OMA.S_oeis_a087200.primorial 15 = 614889782588491410) := ⟨by
  change OMA.S_oeis_a087200.primorial (14+1) = _
  rw [primorial_succ, pp14.down, np14.down]⟩

private def pp16 : PLift (OMA.S_oeis_a087200.primorial 16 = 32589158477190044730) := ⟨by
  change OMA.S_oeis_a087200.primorial (15+1) = _
  rw [primorial_succ, pp15.down, np15.down]⟩

private def pp17 : PLift (OMA.S_oeis_a087200.primorial 17 = 1922760350154212639070) := ⟨by
  change OMA.S_oeis_a087200.primorial (16+1) = _
  rw [primorial_succ, pp16.down, np16.down]⟩

private def pp18 : PLift (OMA.S_oeis_a087200.primorial 18 = 117288381359406970983270) := ⟨by
  change OMA.S_oeis_a087200.primorial (17+1) = _
  rw [primorial_succ, pp17.down, np17.down]⟩

private def pp19 : PLift (OMA.S_oeis_a087200.primorial 19 = 7858321551080267055879090) := ⟨by
  change OMA.S_oeis_a087200.primorial (18+1) = _
  rw [primorial_succ, pp18.down, np18.down]⟩

private def pp20 : PLift (OMA.S_oeis_a087200.primorial 20 = 557940830126698960967415390) := ⟨by
  change OMA.S_oeis_a087200.primorial (19+1) = _
  rw [primorial_succ, pp19.down, np19.down]⟩

private def pp21 : PLift (OMA.S_oeis_a087200.primorial 21 = 40729680599249024150621323470) := ⟨by
  change OMA.S_oeis_a087200.primorial (20+1) = _
  rw [primorial_succ, pp20.down, np20.down]⟩

private def pp22 : PLift (OMA.S_oeis_a087200.primorial 22 = 3217644767340672907899084554130) := ⟨by
  change OMA.S_oeis_a087200.primorial (21+1) = _
  rw [primorial_succ, pp21.down, np21.down]⟩

private def pp23 : PLift (OMA.S_oeis_a087200.primorial 23 = 267064515689275851355624017992790) := ⟨by
  change OMA.S_oeis_a087200.primorial (22+1) = _
  rw [primorial_succ, pp22.down, np22.down]⟩

private def pp24 : PLift (OMA.S_oeis_a087200.primorial 24 = 23768741896345550770650537601358310) := ⟨by
  change OMA.S_oeis_a087200.primorial (23+1) = _
  rw [primorial_succ, pp23.down, np23.down]⟩

private def pp25 : PLift (OMA.S_oeis_a087200.primorial 25 = 2305567963945518424753102147331756070) := ⟨by
  change OMA.S_oeis_a087200.primorial (24+1) = _
  rw [primorial_succ, pp24.down, np24.down]⟩

private def pp26 : PLift (OMA.S_oeis_a087200.primorial 26 = 232862364358497360900063316880507363070) := ⟨by
  change OMA.S_oeis_a087200.primorial (25+1) = _
  rw [primorial_succ, pp25.down, np25.down]⟩

private def pp27 : PLift (OMA.S_oeis_a087200.primorial 27 = 23984823528925228172706521638692258396210) := ⟨by
  change OMA.S_oeis_a087200.primorial (26+1) = _
  rw [primorial_succ, pp26.down, np26.down]⟩

private def pp28 : PLift (OMA.S_oeis_a087200.primorial 28 = 2566376117594999414479597815340071648394470) := ⟨by
  change OMA.S_oeis_a087200.primorial (27+1) = _
  rw [primorial_succ, pp27.down, np27.down]⟩

private def pp29 : PLift (OMA.S_oeis_a087200.primorial 29 = 279734996817854936178276161872067809674997230) := ⟨by
  change OMA.S_oeis_a087200.primorial (28+1) = _
  rw [primorial_succ, pp28.down, np28.down]⟩

private def pp30 : PLift (OMA.S_oeis_a087200.primorial 30 = 31610054640417607788145206291543662493274686990) := ⟨by
  change OMA.S_oeis_a087200.primorial (29+1) = _
  rw [primorial_succ, pp29.down, np29.down]⟩

private def pp31 : PLift (OMA.S_oeis_a087200.primorial 31 = 4014476939333036189094441199026045136645885247730) := ⟨by
  change OMA.S_oeis_a087200.primorial (30+1) = _
  rw [primorial_succ, pp30.down, np30.down]⟩

private def pp32 : PLift (OMA.S_oeis_a087200.primorial 32 = 525896479052627740771371797072411912900610967452630) := ⟨by
  change OMA.S_oeis_a087200.primorial (31+1) = _
  rw [primorial_succ, pp31.down, np31.down]⟩

private def pp33 : PLift (OMA.S_oeis_a087200.primorial 33 = 72047817630210000485677936198920432067383702541010310) := ⟨by
  change OMA.S_oeis_a087200.primorial (32+1) = _
  rw [primorial_succ, pp32.down, np32.down]⟩

private def pp34 : PLift (OMA.S_oeis_a087200.primorial 34 = 10014646650599190067509233131649940057366334653200433090) := ⟨by
  change OMA.S_oeis_a087200.primorial (33+1) = _
  rw [primorial_succ, pp33.down, np33.down]⟩

private def pp35 : PLift (OMA.S_oeis_a087200.primorial 35 = 1492182350939279320058875736615841068547583863326864530410) := ⟨by
  change OMA.S_oeis_a087200.primorial (34+1) = _
  rw [primorial_succ, pp34.down, np34.down]⟩

private def pp36 : PLift (OMA.S_oeis_a087200.primorial 36 = 225319534991831177328890236228992001350685163362356544091910) := ⟨by
  change OMA.S_oeis_a087200.primorial (35+1) = _
  rw [primorial_succ, pp35.down, np35.down]⟩

private def pp37 : PLift (OMA.S_oeis_a087200.primorial 37 = 35375166993717494840635767087951744212057570647889977422429870) := ⟨by
  change OMA.S_oeis_a087200.primorial (36+1) = _
  rw [primorial_succ, pp36.down, np36.down]⟩

private def pp38 : PLift (OMA.S_oeis_a087200.primorial 38 = 5766152219975951659023630035336134306565384015606066319856068810) := ⟨by
  change OMA.S_oeis_a087200.primorial (37+1) = _
  rw [primorial_succ, pp37.down, np37.down]⟩

private def pp39 : PLift (OMA.S_oeis_a087200.primorial 39 = 962947420735983927056946215901134429196419130606213075415963491270) := ⟨by
  change OMA.S_oeis_a087200.primorial (38+1) = _
  rw [primorial_succ, pp38.down, np38.down]⟩

private def pp40 : PLift (OMA.S_oeis_a087200.primorial 40 = 166589903787325219380851695350896256250980509594874862046961683989710) := ⟨by
  change OMA.S_oeis_a087200.primorial (39+1) = _
  rw [primorial_succ, pp39.down, np39.down]⟩

private def result1 : PLift ((a 1).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 1 3 5 (by decide) (by decide)
  · rw [np1.down]; decide
  · simpa only [pp1.down] using pc0.down
  · simpa only [pp1.down] using pc1.down⟩

private def result2 : PLift ((a 2).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 2 5 7 (by decide) (by decide)
  · rw [np2.down]; decide
  · simpa only [pp2.down] using pc2.down
  · simpa only [pp2.down] using pc3.down⟩

private def result3 : PLift ((a 3).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 3 7 11 (by decide) (by decide)
  · rw [np3.down]; decide
  · simpa only [pp3.down] using pc4.down
  · simpa only [pp3.down] using pc5.down⟩

private def result4 : PLift ((a 4).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 4 13 17 (by decide) (by decide)
  · rw [np4.down]; decide
  · simpa only [pp4.down] using pc6.down
  · simpa only [pp4.down] using pc7.down⟩

private def result5 : PLift ((a 5).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 5 23 29 (by decide) (by decide)
  · rw [np5.down]; decide
  · simpa only [pp5.down] using pc10.down
  · simpa only [pp5.down] using pc12.down⟩

private def result6 : PLift ((a 6).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 6 17 29 (by decide) (by decide)
  · rw [np6.down]; decide
  · simpa only [pp6.down] using pc15.down
  · simpa only [pp6.down] using pc18.down⟩

private def result7 : PLift ((a 7).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 7 19 41 (by decide) (by decide)
  · rw [np7.down]; decide
  · simpa only [pp7.down] using pc22.down
  · simpa only [pp7.down] using pc26.down⟩

private def result8 : PLift ((a 8).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 8 23 37 (by decide) (by decide)
  · rw [np8.down]; decide
  · simpa only [pp8.down] using pc27.down
  · simpa only [pp8.down] using pc32.down⟩

private def result9 : PLift ((a 9).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 9 37 47 (by decide) (by decide)
  · rw [np9.down]; decide
  · simpa only [pp9.down] using pc36.down
  · simpa only [pp9.down] using pc40.down⟩

private def result10 : PLift ((a 10).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 10 61 89 (by decide) (by decide)
  · rw [np10.down]; decide
  · simpa only [pp10.down] using pc44.down
  · simpa only [pp10.down] using pc49.down⟩

private def result11 : PLift ((a 11).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 11 67 83 (by decide) (by decide)
  · rw [np11.down]; decide
  · simpa only [pp11.down] using pc54.down
  · simpa only [pp11.down] using pc59.down⟩

private def result12 : PLift ((a 12).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 12 61 101 (by decide) (by decide)
  · rw [np12.down]; decide
  · simpa only [pp12.down] using pc66.down
  · simpa only [pp12.down] using pc71.down⟩

private def result13 : PLift ((a 13).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 13 71 107 (by decide) (by decide)
  · rw [np13.down]; decide
  · simpa only [pp13.down] using pc78.down
  · simpa only [pp13.down] using pc85.down⟩

private def result14 : PLift ((a 14).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 14 47 67 (by decide) (by decide)
  · rw [np14.down]; decide
  · simpa only [pp14.down] using pc91.down
  · simpa only [pp14.down] using pc96.down⟩

private def result15 : PLift ((a 15).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 15 107 109 (by decide) (by decide)
  · rw [np15.down]; decide
  · simpa only [pp15.down] using pc105.down
  · simpa only [pp15.down] using pc118.down⟩

private def result16 : PLift ((a 16).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 16 59 73 (by decide) (by decide)
  · rw [np16.down]; decide
  · simpa only [pp16.down] using pc125.down
  · simpa only [pp16.down] using pc132.down⟩

private def result17 : PLift ((a 17).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 17 61 89 (by decide) (by decide)
  · rw [np17.down]; decide
  · simpa only [pp17.down] using pc143.down
  · simpa only [pp17.down] using pc153.down⟩

private def result18 : PLift ((a 18).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 18 109 167 (by decide) (by decide)
  · rw [np18.down]; decide
  · simpa only [pp18.down] using pc162.down
  · simpa only [pp18.down] using pc170.down⟩

private def result19 : PLift ((a 19).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 19 89 139 (by decide) (by decide)
  · rw [np19.down]; decide
  · simpa only [pp19.down] using pc179.down
  · simpa only [pp19.down] using pc187.down⟩

private def result20 : PLift ((a 20).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 20 103 229 (by decide) (by decide)
  · rw [np20.down]; decide
  · simpa only [pp20.down] using pc199.down
  · simpa only [pp20.down] using pc210.down⟩

private def result21 : PLift ((a 21).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 21 79 163 (by decide) (by decide)
  · rw [np21.down]; decide
  · simpa only [pp21.down] using pc221.down
  · simpa only [pp21.down] using pc233.down⟩

private def result22 : PLift ((a 22).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 22 151 193 (by decide) (by decide)
  · rw [np22.down]; decide
  · simpa only [pp22.down] using pc247.down
  · simpa only [pp22.down] using pc257.down⟩

private def result23 : PLift ((a 23).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 23 197 269 (by decide) (by decide)
  · rw [np23.down]; decide
  · simpa only [pp23.down] using pc267.down
  · simpa only [pp23.down] using pc281.down⟩

private def result24 : PLift ((a 24).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 24 101 157 (by decide) (by decide)
  · rw [np24.down]; decide
  · simpa only [pp24.down] using pc295.down
  · simpa only [pp24.down] using pc309.down⟩

private def result25 : PLift ((a 25).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 25 103 173 (by decide) (by decide)
  · rw [np25.down]; decide
  · simpa only [pp25.down] using pc321.down
  · simpa only [pp25.down] using pc334.down⟩

private def result26 : PLift ((a 26).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 26 233 523 (by decide) (by decide)
  · rw [np26.down]; decide
  · simpa only [pp26.down] using pc347.down
  · simpa only [pp26.down] using pc358.down⟩

private def result27 : PLift ((a 27).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 27 223 293 (by decide) (by decide)
  · rw [np27.down]; decide
  · simpa only [pp27.down] using pc373.down
  · simpa only [pp27.down] using pc384.down⟩

private def result28 : PLift ((a 28).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 28 127 157 (by decide) (by decide)
  · rw [np28.down]; decide
  · simpa only [pp28.down] using pc399.down
  · simpa only [pp28.down] using pc412.down⟩

private def result29 : PLift ((a 29).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 29 277 293 (by decide) (by decide)
  · rw [np29.down]; decide
  · simpa only [pp29.down] using pc427.down
  · simpa only [pp29.down] using pc445.down⟩

private def result30 : PLift ((a 30).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 30 191 349 (by decide) (by decide)
  · rw [np30.down]; decide
  · simpa only [pp30.down] using pc457.down
  · simpa only [pp30.down] using pc472.down⟩

private def result31 : PLift ((a 31).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 31 179 271 (by decide) (by decide)
  · rw [np31.down]; decide
  · simpa only [pp31.down] using pc489.down
  · simpa only [pp31.down] using pc503.down⟩

private def result32 : PLift ((a 32).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 32 691 719 (by decide) (by decide)
  · rw [np32.down]; decide
  · simpa only [pp32.down] using pc517.down
  · simpa only [pp32.down] using pc537.down⟩

private def result33 : PLift ((a 33).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 33 1033 1627 (by decide) (by decide)
  · rw [np33.down]; decide
  · simpa only [pp33.down] using pc552.down
  · simpa only [pp33.down] using pc570.down⟩

private def result34 : PLift ((a 34).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 34 239 311 (by decide) (by decide)
  · rw [np34.down]; decide
  · simpa only [pp34.down] using pc592.down
  · simpa only [pp34.down] using pc606.down⟩

private def result35 : PLift ((a 35).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 35 239 421 (by decide) (by decide)
  · rw [np35.down]; decide
  · simpa only [pp35.down] using pc627.down
  · simpa only [pp35.down] using pc643.down⟩

private def result36 : PLift ((a 36).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 36 661 1009 (by decide) (by decide)
  · rw [np36.down]; decide
  · simpa only [pp36.down] using pc662.down
  · simpa only [pp36.down] using pc678.down⟩

private def result37 : PLift ((a 37).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 37 541 1597 (by decide) (by decide)
  · rw [np37.down]; decide
  · simpa only [pp37.down] using pc702.down
  · simpa only [pp37.down] using pc721.down⟩

private def result38 : PLift ((a 38).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 38 2801 2939 (by decide) (by decide)
  · rw [np38.down]; decide
  · simpa only [pp38.down] using pc743.down
  · simpa only [pp38.down] using pc758.down⟩

private def result39 : PLift ((a 39).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 39 1787 3733 (by decide) (by decide)
  · rw [np39.down]; decide
  · simpa only [pp39.down] using pc780.down
  · simpa only [pp39.down] using pc799.down⟩

private def result40 : PLift ((a 40).Prime) := ⟨by
  apply A087200Bridge.prime_a_of_two_witnesses 40 1039 1831 (by decide) (by decide)
  · rw [np40.down]; decide
  · simpa only [pp40.down] using pc821.down
  · simpa only [pp40.down] using pc839.down⟩

end A087200Pratt

theorem OMA.solution : OMA.R_oeis_a087200_R1.H1 := by
  intro n hn h40
  interval_cases n
  · exact A087200Pratt.result1.down
  · exact A087200Pratt.result2.down
  · exact A087200Pratt.result3.down
  · exact A087200Pratt.result4.down
  · exact A087200Pratt.result5.down
  · exact A087200Pratt.result6.down
  · exact A087200Pratt.result7.down
  · exact A087200Pratt.result8.down
  · exact A087200Pratt.result9.down
  · exact A087200Pratt.result10.down
  · exact A087200Pratt.result11.down
  · exact A087200Pratt.result12.down
  · exact A087200Pratt.result13.down
  · exact A087200Pratt.result14.down
  · exact A087200Pratt.result15.down
  · exact A087200Pratt.result16.down
  · exact A087200Pratt.result17.down
  · exact A087200Pratt.result18.down
  · exact A087200Pratt.result19.down
  · exact A087200Pratt.result20.down
  · exact A087200Pratt.result21.down
  · exact A087200Pratt.result22.down
  · exact A087200Pratt.result23.down
  · exact A087200Pratt.result24.down
  · exact A087200Pratt.result25.down
  · exact A087200Pratt.result26.down
  · exact A087200Pratt.result27.down
  · exact A087200Pratt.result28.down
  · exact A087200Pratt.result29.down
  · exact A087200Pratt.result30.down
  · exact A087200Pratt.result31.down
  · exact A087200Pratt.result32.down
  · exact A087200Pratt.result33.down
  · exact A087200Pratt.result34.down
  · exact A087200Pratt.result35.down
  · exact A087200Pratt.result36.down
  · exact A087200Pratt.result37.down
  · exact A087200Pratt.result38.down
  · exact A087200Pratt.result39.down
  · exact A087200Pratt.result40.down

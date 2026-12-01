import OMAReductions.R_oeis_a004432_R2

/-! Step H4 of reduction oeis-a004432.R2: radicands in `[2^30, 2^39)` whose odd prime factors
are all `1` or `3` modulo `8`.

Everything below is copied unchanged from the merged proof `proofs/oeis-a004432.lean` on main
(credit to its authors; the factor sieve is the one of @MattGaiser's merged proof of R2.H3), except
that its final theorem is dropped. Its tree certificates `complete_tree_checks` cover both residue
families (`f = false`: `1, 5 mod 8`; `f = true`: `1, 3 mod 8`), and `coverage_of_trees` with
`f = true` is this step. -/


namespace A004432FactorSieve

def cap (N d e : Nat) : Nat := min 4096 (2^((N/d).log2/e+1))

def allowed (f : Bool) (p : Nat) : Bool :=
  decide ((p%8=1 ∨ p%8=(if f then 3 else 5)) ∧
    (p=3 ∨ p%3≠0) ∧ (p=5 ∨ p%5≠0) ∧ (p=7 ∨ p%7≠0) ∧
    (p=11 ∨ p%11≠0) ∧ (p=13 ∨ p%13≠0)) && decide (2 ≤ p)

/-- Internal nodes use small cofactor ranges; terminal nodes retain the final finite check. -/
def tree (N : Nat) (f : Bool) (leaf : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, d => leaf d
  | r+1, lo, d =>
    if (N-1)/d < 4096 ∧ leaf d = true then true else
    let b := cap N d (r+2)
    decide (N ≤ d*b^(r+2)) &&
      ((List.range' lo (b-lo)).all fun p =>
        if allowed f p && decide (d*p^(r+2)<N) then
          match d*p with
          | 0 => false
          | j+1 => tree N f leaf r (p+1) (j+1)
        else true)

structure Row where
  p : Nat
  depth : Nat
  squares : Nat
  negatives : Nat

def rows : List Row :=
  [⟨3, 18, 2, 4⟩,
   ⟨5, 17, 18, 18⟩,
   ⟨7, 17, 22, 104⟩,
   ⟨11, 16, 570, 1476⟩,
   ⟨13, 16, 5658, 5658⟩,
   ⟨17, 15, 107286, 107286⟩,
   ⟨19, 15, 199410, 324876⟩,
   ⟨23, 15, 340830, 8047776⟩,
   ⟨29, 15, 332473074, 332473074⟩,
   ⟨31, 15, 303908790, 1843574856⟩,
   ⟨37, 14, 96068509338, 96068509338⟩,
   ⟨41, 14, 1870503675702, 1870503675702⟩,
   ⟨43, 14, 3678700564050, 5117392458156⟩,
   ⟨47, 14, 4626135339998, 136111353015328⟩,
   ⟨53, 14, 5310023542746834, 5310023542746834⟩,
   ⟨59, 14, 156326468341437114, 420134283961986372⟩,
   ⟨61, 14, 1662926210933060154, 1662926210933060154⟩,
   ⟨67, 13, 61808106872519771730, 85765845717156641196⟩,
   ⟨71, 13, 20052041432995567486, 2341131200001827039360⟩,
   ⟨73, 13, 9059857384996697084766, 9059857384996697084766⟩,
   ⟨79, 13, 89932533647391829339958, 514530376159922758013128⟩,
   ⟨83, 13, 2911111237809585785085594, 6760295319107447612563812⟩,
   ⟨89, 13, 526807005835216593886842678, 526807005835216593886842678⟩,
   ⟨97, 13, 152076272278209298711361952606, 152076272278209298711361952606⟩,
   ⟨101, 13, 1550432784880709368503235994226, 1550432784880709368503235994226⟩,
   ⟨103, 13, 1760368345969468176824550810518, 8380836455856367035149074832488⟩,
   ⟨107, 13, 50079290986288516948354744811034, 112179985842924846443223265477092⟩,
   ⟨109, 13, 473022961816146413042658758988474, 473022961816146413042658758988474⟩,
   ⟨113, 13, 8586949319576899938239170417650582, 8586949319576899938239170417650582⟩,
   ⟨127, 13, 30790515292689894969866990722818747158, 139350668167779336761820312993065358568⟩,
   ⟨131, 12, 736595995152387833549853625256200223418, 1985662940215119874157143234197945468228⟩]

def keepResidues (r : Row) : Nat := 2^r.p-1-r.squares

def keepNonresidues (r : Row) : Nat := r.squares+1

def pattern (r : Row) (a : Nat) : Nat :=
  if r.negatives.testBit a then keepResidues r else keepNonresidues r

def stripe (p mask k : Nat) : Nat :=
  mask * (((1 <<< (p * k)) - 1) / ((1 <<< p) - 1))

def sieve (d V : Nat) : List Row → Nat → Nat
  | [], b => b
  | _::_, 0 => 0
  | r::rs, b+1 =>
    if d%r.p=0 then sieve d V rs (b+1) else
      let k := V / r.p + 1
      let mask := pattern r (d%r.p)
      if V < r.p*k ∧ mask < 2^r.p then
        sieve d V rs ((b+1) &&& stripe r.p mask k)
      else sieve d V rs (b+1)

def leaf (N d : Nat) : Bool :=
  let V := (N-1)/d
  decide (V < 524288) && decide (sieve d V rows (((1 <<< V)-1) <<< 1) = 0)

def limit (j : Fin 4) : Nat :=
  if j.val = 3 then 2^39 else 2^(32+2*j.val)

def treePass (f : Bool) (j : Fin 4) : Bool :=
  tree (limit j) f (leaf (limit j)) (j.val+4) 0 1

def TreeChecks : Prop := ∀ (f : Bool) (j : Fin 4), treePass f j = true

def enabled (N : Nat) (f : Bool) (r d p : Nat) : Bool :=
  allowed f p && decide (d*p^(r+2)<N)

def branch (N : Nat) (f : Bool) (r d p : Nat) : Bool :=
  if enabled N f r d p then
    match d*p with
    | 0 => false
    | k+1 => tree N f (leaf N) r (p+1) (k+1)
  else true

abbrev tree_of_children (N : Nat) (f : Bool) (r lo d : Nat) (P : List Nat)
    (guard : decide (N ≤ d*(cap N d (r+2))^(r+2))=true)
    (cover : (List.range' lo (cap N d (r+2)-lo)).all
      (fun p => !(enabled N f r d p) || decide (p ∈ P))=true)
    (children : P.all (branch N f r d)=true) :
    tree N f (leaf N) (r+1) lo d = true := by
  rw [tree]
  split
  · rfl
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨guard,?_⟩
    change (List.range' lo (cap N d (r+2)-lo)).all (branch N f r d)=true
    apply List.all_eq_true.mpr
    intro p hp
    have h := List.all_eq_true.mp cover p hp
    cases he : enabled N f r d p with
    | false => simp [branch,he]
    | true =>
      have hmem : p ∈ P := by simpa [he] using h
      exact List.all_eq_true.mp children p hmem

end A004432FactorSieve

namespace A004432FactorSieve

abbrev branch_of_record (N : Nat) (f : Bool) (r d p lo m : Nat)
    (hl : p + 1 = lo) (hm : d * p = m) (hp : 0 < m)
    (h : tree N f (leaf N) r lo m = true) : branch N f r d p=true := by
  cases m with
  | zero => omega
  | succ m =>
    unfold branch
    split
    · simpa only [hm,hl] using h
    · rfl

abbrev all_cons_of_records {α : Type} {g : α → Bool} {p : α} {ps : List α}
    (h : g p=true) (ht : ps.all g=true) : (p::ps).all g=true := by
  simp only [List.all_cons,h,ht,Bool.true_and]

abbrev tree_of_records (N : Nat) (f : Bool) (r parent lo d : Nat) (P : List Nat)
    (height : r+1=parent)
    (guard : decide (N ≤ d*(cap N d (r+2))^(r+2))=true)
    (cover : (List.range' lo (cap N d (r+2)-lo)).all
      (fun p => !(enabled N f r d p) || decide (p ∈ P))=true)
    (children : P.all (branch N f r d)=true) :
    tree N f (leaf N) parent lo d = true := by
  rw [←height]
  exact tree_of_children N f r lo d P guard cover children

abbrev pass_of_record (f : Bool) (j : Fin 4) (N r : Nat) (bound : limit j=N)
    (height : j.val+4=r) (h : tree N f (leaf N) r 0 1=true) : treePass f j=true := by
  unfold treePass
  rw [bound,height]
  exact h

end A004432FactorSieve

namespace A004432FactorSieve

open Finset

private abbrev allowed_prime (f : Bool) (p : ℕ) (hp : p.Prime)
    (hf : p%8=1 ∨ p%8=(if f then 3 else 5)) : allowed f p = true := by
  have test (q : ℕ) (hq : q.Prime) : p=q ∨ p%q≠0 := by
    by_cases he : p=q
    · exact Or.inl he
    · refine Or.inr fun h => he ?_
      exact ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).elim
        (fun e => (hq.ne_one e).elim) Eq.symm
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hf,test 3 (by decide),test 5 (by decide),test 7 (by decide),
       test 11 (by decide),test 13 (by decide)⟩,hp.two_le⟩

/-- Universal interpretation of the finite tree. The last cofactor can be
composite and the selected product need only divide n. -/
private abbrev tree_sound {N n : ℕ} (hn : 0 < n) (hnN : n < N)
    (three : Bool) {P : Prop} (leaf : ℕ → Bool)
    (hleaf : ∀ d, 0 < d → d ∣ n → leaf d = true → P) :
    ∀ (r lo d : ℕ) (s : Finset ℕ),
      0 < d → r+1 ≤ s.card → (∀ p ∈ s, lo ≤ p) →
      (∀ p ∈ s, p.Prime ∧ (p%8=1 ∨ p%8=(if three then 3 else 5))) →
      d * (∏ p ∈ s, p) ∣ n → tree N three leaf r lo d = true → P := by
  intro r
  induction r with
  | zero =>
    intro lo d s hd _ _ _ hdiv hcert
    exact hleaf d hd ((dvd_mul_right d _).trans hdiv) hcert
  | succ r ih =>
    intro lo d s hd hc hlow hfamily hdiv hcert
    by_cases hdleaf : leaf d = true
    · exact hleaf d hd ((dvd_mul_right d _).trans hdiv) hdleaf
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    let p := s.min' hs
    have hp : p ∈ s := s.min'_mem hs
    have hmin (q : ℕ) (hq : q ∈ s) : p ≤ q := s.min'_le q hq
    have hpr := (hfamily p hp).1
    have hsize : p^(r+2) ≤ ∏ q ∈ s, q := by
      calc
        _ ≤ p^s.card := Nat.pow_le_pow_right hpr.pos (by omega)
        _ = ∏ _ ∈ s, p := by simp
        _ ≤ _ := Finset.prod_le_prod' hmin
    have hlt : d*p^(r+2) < N :=
      (Nat.mul_le_mul_left d hsize).trans_lt ((Nat.le_of_dvd hn hdiv).trans_lt hnN)
    have hnot : ¬ ((N-1)/d < 4096 ∧ leaf d = true) := fun h => hdleaf h.2
    simp only [tree,if_neg hnot] at hcert
    obtain ⟨hcut,hall⟩ := Bool.and_eq_true_iff.mp hcert
    let b := cap N d (r+2)
    have hB : N ≤ d*b^(r+2) := of_decide_eq_true hcut
    have hpb : p < b := by
      by_contra! hb
      exact (Nat.not_le_of_gt hlt) (hB.trans
        (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hb _)))
    have hlo := hlow p hp
    have hpIn : p ∈ List.range' lo (b-lo) := List.mem_range'_1.mpr ⟨hlo,by omega⟩
    have hnext := List.all_eq_true.mp hall p hpIn
    have hh := allowed_prime three p hpr (hfamily p hp).2
    simp only [hh,decide_eq_true hlt,Bool.true_and,if_true] at hnext
    have hpos := Nat.mul_pos hd hpr.pos
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hgo : tree N three leaf r (p+1) (d*p) = true := by
      rw [hj] at hnext ⊢
      exact hnext
    apply ih (p+1) (d*p) (s.erase p) (Nat.mul_pos hd hpr.pos) ?_ ?_ ?_ ?_ hgo
    · rw [Finset.card_erase_of_mem hp]
      omega
    · intro q hq
      have h := Finset.mem_erase.mp hq
      have := hmin q h.2
      omega
    · intro q hq
      exact hfamily q (Finset.mem_of_mem_erase hq)
    · rw [Nat.mul_assoc,Finset.mul_prod_erase s (fun q : ℕ => q) hp]
      exact hdiv

end A004432FactorSieve

namespace A004432FactorSieve

/-- The upper bound is uniform across all the finite factor trees. -/
def SplitBelow132 (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^2 + (n : ZMod p) = 0

/-- Each row records the two possible Euler-criterion signs. Checking one
residue at a time suffices because exponentiation respects multiplication. -/
private def Valid (r : Row) : Prop :=
  r.p.Prime ∧ 2 < r.p ∧ r.p ≤ 131 ∧ 524288 ≤ r.p*2^r.depth ∧
  ∀ a : Fin r.p,
    (0 < a.val → (r.p-a.val)^(r.p/2)%r.p =
      (if r.negatives.testBit a.val then 1 else r.p-1)) ∧
    ((keepResidues r).testBit a.val = false → a.val^(r.p/2)%r.p = 1) ∧
    ((keepNonresidues r).testBit a.val = false → a.val^(r.p/2)%r.p = r.p-1)

private instance (r : Row) : Decidable (Valid r) := by unfold Valid; infer_instance

private abbrev split_of_pair (d v : ℕ) (r : Row) (hr : Valid r) (hd : d%r.p ≠ 0)
    (hb : (pattern r (d%r.p)).testBit (v%r.p) = false) : SplitBelow132 (d*v) := by
  obtain ⟨hp,ho,hpB,_,table⟩ := hr
  let _ : Fact r.p.Prime := ⟨hp⟩
  have hdlt := Nat.mod_lt d hp.pos
  have hvlt := Nat.mod_lt v hp.pos
  have hdrow := (table ⟨d%r.p,hdlt⟩).1 (Nat.pos_of_ne_zero hd)
  have hvrow := (table ⟨v%r.p,hvlt⟩).2
  have ep : r.p/2 ≠ 0 := by omega
  have poweq : (-(d : ZMod r.p) * (v : ZMod r.p))^(r.p/2) = 1 := by
    rw [mul_pow]
    cases he : r.negatives.testBit (d%r.p) with
    | false =>
      simp only [pattern,he,Bool.false_eq_true,if_false] at hb
      have h₁ := congrArg (fun x : ℕ => (x : ZMod r.p)) hdrow
      have h₂ := congrArg (fun x : ℕ => (x : ZMod r.p)) (hvrow.2 hb)
      simp [he,Nat.cast_sub hdlt.le,Nat.cast_sub (show 1 ≤ r.p by omega)] at h₁ h₂
      rw [h₁,h₂]; ring
    | true =>
      simp only [pattern,he,if_true] at hb
      have h₁ := congrArg (fun x : ℕ => (x : ZMod r.p)) hdrow
      have h₂ := congrArg (fun x : ℕ => (x : ZMod r.p)) (hvrow.1 hb)
      simp [he,Nat.cast_sub hdlt.le] at h₁ h₂
      rw [h₁,h₂]; ring
  have hne : -(d : ZMod r.p) * (v : ZMod r.p) ≠ 0 := by
    intro h
    simp [h,zero_pow ep] at poweq
  obtain ⟨t,ht⟩ := (ZMod.euler_criterion r.p hne).mpr poweq
  refine ⟨r.p,hp,ho,hpB,t,?_,?_⟩
  · rintro rfl
    exact hne (by simpa using ht)
  · push_cast
    linear_combination -ht

private def ones (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => B * ones B l + 1

private abbrev ones_id {B : ℕ} (hB : 1 < B) (l : ℕ) :
    (B-1)*ones B l+1 = B^l := by
  induction l with
  | zero => simp [ones]
  | succ l ih =>
    rw [ones,pow_succ',← ih]
    have h : B-1+1=B := by omega
    nlinarith

/-- The geometric series repeats the p-bit mask without expanding a binary
tree of shifts during kernel reduction. -/
private abbrev stripe_keeps {p mask k i : ℕ} (hp : 0 < p) (hm : mask < 2^p)
    (hi : i < p*k) (hb : mask.testBit (i%p) = true) :
    (stripe p mask k).testBit i = true := by
  have hB : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
  have hpos : 0 < 2^p-1 := by omega
  have he := ones_id hB k
  have he' : (2^p)^k-1 = ones (2^p) k * (2^p-1) := by
    rw [Nat.mul_comm]
    omega
  simp only [stripe,Nat.shiftLeft_eq,one_mul,pow_mul,he',Nat.mul_div_cancel _ hpos]
  suffices h : ∀ l i : ℕ, i < p*l → mask.testBit (i%p) = true →
      (mask * ones (2^p) l).testBit i = true from h _ _ hi hb
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    intro i hi hb
    rw [ones,show mask*(2^p*ones (2^p) l+1) =
      2^p*(mask*ones (2^p) l)+mask by ring,Nat.testBit_two_pow_mul_add _ hm]
    split
    · rename_i hlt
      simpa only [Nat.mod_eq_of_lt hlt] using hb
    · rename_i hle
      rw [Nat.mul_succ] at hi
      apply ih (i-p) (by omega)
      have h : ((i-p)+p)%p = i%p := by rw [Nat.sub_add_cancel (by omega)]
      simpa using (show mask.testBit (((i-p)+p)%p) = true by rw [h]; exact hb)

private abbrev sieve_keeps {d V v : ℕ} (hv : v ≤ V) (h : ¬ SplitBelow132 (d*v)) :
    ∀ (rs : List Row), (∀ r ∈ rs, Valid r) → ∀ b : ℕ, b.testBit v = true →
      (sieve d V rs b).testBit v = true := by
  intro rs
  induction rs with
  | nil => intro _ b hb; exact hb
  | cons r rs ih =>
    intro hall b hb
    have hr := hall r (by simp)
    have ht (q) (hq : q ∈ rs) := hall q (by simp [hq])
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
    rw [sieve]
    split
    · exact ih ht _ hb
    · rename_i ha
      dsimp only
      split
      · rename_i hc
        have he : (pattern r (d%r.p)).testBit (v%r.p) = true := by
          cases eh : (pattern r (d%r.p)).testBit (v%r.p) with
          | true => rfl
          | false => exact (h (split_of_pair d v r hr ha eh)).elim
        have hh := stripe_keeps hr.1.pos hc.2 (hv.trans_lt hc.1) he
        exact ih ht _ (by simp only [Nat.testBit_and,hb,hh,Bool.true_and])
      · exact ih ht _ hb

private abbrev leaf_sound {N n : ℕ} (hn : 0 < n) (hnN : n < N)
    (hr : ∀ r ∈ rows, Valid r) {d : ℕ} (hd : 0 < d) (hdn : d ∣ n)
    (hc : leaf N d = true) : SplitBelow132 n := by
  obtain ⟨v,rfl⟩ := hdn
  let V := (N-1)/d
  have hv0 : 0 < v := by by_contra! hz; simp [show v=0 by omega] at hn
  have hv : v ≤ V := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
  obtain ⟨_,hzero⟩ := Bool.and_eq_true_iff.mp hc
  have hZ : sieve d V rows (((1 <<< V)-1) <<< 1) = 0 := of_decide_eq_true hzero
  by_contra h
  have hb : (((1 <<< V)-1) <<< 1).testBit v = true := by
    rw [show (1 <<< V : ℕ) = 2^V by simp [Nat.shiftLeft_eq]]
    simp [Nat.testBit_shiftLeft,show 1≤v by omega,show v-1<V by omega]
  have he := sieve_keeps hv h rows hr _ hb
  simp [hZ] at he

end A004432FactorSieve

namespace A004432FactorSieve

/-- In the range left by the large-radicand estimate, excessive root
multiplicity gives a splitting prime at most 131. -/
abbrev finite_factor_sieve {n : ℕ} (hl : 2^30 ≤ n) (hu : n < 2^39) (f : Bool)
    (masks_valid : rows.all (fun r => decide (Valid r)) = true)
    (trees_valid : ∀ (f : Bool) (j : Fin 4), tree (limit j) f (leaf (limit j)) (j.val+4) 0 1 = true)
    (hf : ∀ p ∈ n.primeFactors.erase 2, p%8=1 ∨ p%8=(if f then 3 else 5)) :
    2^(22+2*(n.primeFactors.erase 2).card) ≤ n ∨ SplitBelow132 n := by
  let s := n.primeFactors.erase 2
  let k := s.card
  change 2^(22+2*k) ≤ n ∨ _
  by_cases h : 2^(22+2*k) ≤ n
  · exact Or.inl h
  right
  have hn : 0 < n := by omega
  have hk : 5 ≤ k := by
    by_contra! hsmall
    have hx : 2^(22+2*k) ≤ 2^30 := Nat.pow_le_pow_right (by decide) (by omega)
    exact h (hx.trans hl)
  let j : Fin 4 := ⟨min (k-5) 3,by omega⟩
  have hN : n < limit j := by
    unfold limit
    change n < if min (k-5) 3 = 3 then _ else _
    split
    · exact hu
    · rename_i hlt
      have e : 32+2*j.val=22+2*k := by dsimp [j]; omega
      rw [e]
      omega
  have hs : j.val+4+1 ≤ s.card := by change min (k-5) 3+4+1 ≤ k; omega
  have hprod : 1*(∏ p ∈ s, p) ∣ n := by
    rw [one_mul]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)).trans
      n.prod_primeFactors_dvd
  exact tree_sound hn hN f (leaf (limit j))
    (fun _ hd hdn hc => leaf_sound hn hN (fun r hr =>
      of_decide_eq_true (List.all_eq_true.mp masks_valid r hr)) hd hdn hc)
    (j.val+4) 0 1 s (by decide) hs (fun _ _ => Nat.zero_le _)
    (fun p hp => ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)),hf p hp⟩)
    hprod (trees_valid f j)

end A004432FactorSieve

namespace A004432FactorSieve

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev masks_checked : rows.all (fun r => decide (Valid r)) = true := by
  decide +kernel

end A004432FactorSieve

namespace A004432FactorSieve

open Finset






end A004432FactorSieve

namespace A004432FactorSieve

abbrev coverage_of_trees (trees : TreeChecks) {n : ℕ} (hl : 2^30 ≤ n) (hu : n < 2^39)
    (f : Bool) (hf : ∀ p ∈ n.primeFactors.erase 2, p%8=1 ∨ p%8=(if f then 3 else 5)) :
    2^(22+2*(n.primeFactors.erase 2).card) ≤ n ∨ SplitBelow132 n :=
  finite_factor_sieve hl hu f masks_checked trees hf

end A004432FactorSieve

namespace A004432FactorSieve

abbrev all_cons_of_child (N r d p : Nat) (f : Bool) {ps : List Nat}
    (hp : 0 < d*p) (h : tree N f (leaf N) r (p+1) (d*p) = true)
    (ht : ps.all (branch N f r d) = true) :
    (p::ps).all (branch N f r d) = true :=
  all_cons_of_records (branch_of_record N f r d p (p+1) (d*p) rfl rfl hp h) ht

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_18_1105 : tree 4294967296 false (leaf 4294967296) 1 18 1105 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_30_1885 : tree 4294967296 false (leaf 4294967296) 1 30 1885 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_38_2405 : tree 4294967296 false (leaf 4294967296) 1 38 2405 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_42_2665 : tree 4294967296 false (leaf 4294967296) 1 42 2665 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_54_3445 : tree 4294967296 false (leaf 4294967296) 1 54 3445 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_62_3965 : tree 4294967296 false (leaf 4294967296) 1 62 3965 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_74_4745 : tree 4294967296 false (leaf 4294967296) 1 74 4745 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_90_5785 : tree 4294967296 false (leaf 4294967296) 1 90 5785 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_98_6305 : tree 4294967296 false (leaf 4294967296) 1 98 6305 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_102_6565 : tree 4294967296 false (leaf 4294967296) 1 102 6565 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_110_7085 : tree 4294967296 false (leaf 4294967296) 1 110 7085 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_114_7345 : tree 4294967296 false (leaf 4294967296) 1 114 7345 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_138_8905 : tree 4294967296 false (leaf 4294967296) 1 138 8905 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_150_9685 : tree 4294967296 false (leaf 4294967296) 1 150 9685 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_158_10205 : tree 4294967296 false (leaf 4294967296) 1 158 10205 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_174_11245 : tree 4294967296 false (leaf 4294967296) 1 174 11245 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_182_11765 : tree 4294967296 false (leaf 4294967296) 1 182 11765 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_194_12545 : tree 4294967296 false (leaf 4294967296) 1 194 12545 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_198_12805 : tree 4294967296 false (leaf 4294967296) 1 198 12805 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_230_14885 : tree 4294967296 false (leaf 4294967296) 1 230 14885 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_234_15145 : tree 4294967296 false (leaf 4294967296) 1 234 15145 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_242_15665 : tree 4294967296 false (leaf 4294967296) 1 242 15665 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_258_16705 : tree 4294967296 false (leaf 4294967296) 1 258 16705 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_270_17485 : tree 4294967296 false (leaf 4294967296) 1 270 17485 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_278_18005 : tree 4294967296 false (leaf 4294967296) 1 278 18005 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_282_18265 : tree 4294967296 false (leaf 4294967296) 1 282 18265 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_290_18785 : tree 4294967296 false (leaf 4294967296) 1 290 18785 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_294_19045 : tree 4294967296 false (leaf 4294967296) 1 294 19045 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_314_20345 : tree 4294967296 false (leaf 4294967296) 1 314 20345 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_318_20605 : tree 4294967296 false (leaf 4294967296) 1 318 20605 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_338_21905 : tree 4294967296 false (leaf 4294967296) 1 338 21905 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_350_22685 : tree 4294967296 false (leaf 4294967296) 1 350 22685 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_354_22945 : tree 4294967296 false (leaf 4294967296) 1 354 22945 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_362_23465 : tree 4294967296 false (leaf 4294967296) 1 362 23465 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_374_24245 : tree 4294967296 false (leaf 4294967296) 1 374 24245 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_390_25285 : tree 4294967296 false (leaf 4294967296) 1 390 25285 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_398_25805 : tree 4294967296 false (leaf 4294967296) 1 398 25805 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_402_26065 : tree 4294967296 false (leaf 4294967296) 1 402 26065 = true := by
  decide +kernel

def Children_0_0_2_14_65 : List Nat := [17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 289, 293, 313, 317, 337, 349, 353, 361, 373, 389, 397, 401]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_14_65 : tree 4294967296 false (leaf 4294967296) 2 14 65 = true := by
  exact tree_of_records 4294967296 false 1 2 14 65 Children_0_0_2_14_65
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 1 65 17 false (ps := List.drop 1 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_18_1105
      (all_cons_of_child 4294967296 1 65 29 false (ps := List.drop 2 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_30_1885
      (all_cons_of_child 4294967296 1 65 37 false (ps := List.drop 3 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_38_2405
      (all_cons_of_child 4294967296 1 65 41 false (ps := List.drop 4 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_42_2665
      (all_cons_of_child 4294967296 1 65 53 false (ps := List.drop 5 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_54_3445
      (all_cons_of_child 4294967296 1 65 61 false (ps := List.drop 6 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_62_3965
      (all_cons_of_child 4294967296 1 65 73 false (ps := List.drop 7 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_74_4745
      (all_cons_of_child 4294967296 1 65 89 false (ps := List.drop 8 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_90_5785
      (all_cons_of_child 4294967296 1 65 97 false (ps := List.drop 9 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_98_6305
      (all_cons_of_child 4294967296 1 65 101 false (ps := List.drop 10 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_102_6565
      (all_cons_of_child 4294967296 1 65 109 false (ps := List.drop 11 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_110_7085
      (all_cons_of_child 4294967296 1 65 113 false (ps := List.drop 12 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_114_7345
      (all_cons_of_child 4294967296 1 65 137 false (ps := List.drop 13 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_138_8905
      (all_cons_of_child 4294967296 1 65 149 false (ps := List.drop 14 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_150_9685
      (all_cons_of_child 4294967296 1 65 157 false (ps := List.drop 15 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_158_10205
      (all_cons_of_child 4294967296 1 65 173 false (ps := List.drop 16 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_174_11245
      (all_cons_of_child 4294967296 1 65 181 false (ps := List.drop 17 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_182_11765
      (all_cons_of_child 4294967296 1 65 193 false (ps := List.drop 18 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_194_12545
      (all_cons_of_child 4294967296 1 65 197 false (ps := List.drop 19 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_198_12805
      (all_cons_of_child 4294967296 1 65 229 false (ps := List.drop 20 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_230_14885
      (all_cons_of_child 4294967296 1 65 233 false (ps := List.drop 21 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_234_15145
      (all_cons_of_child 4294967296 1 65 241 false (ps := List.drop 22 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_242_15665
      (all_cons_of_child 4294967296 1 65 257 false (ps := List.drop 23 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_258_16705
      (all_cons_of_child 4294967296 1 65 269 false (ps := List.drop 24 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_270_17485
      (all_cons_of_child 4294967296 1 65 277 false (ps := List.drop 25 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_278_18005
      (all_cons_of_child 4294967296 1 65 281 false (ps := List.drop 26 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_282_18265
      (all_cons_of_child 4294967296 1 65 289 false (ps := List.drop 27 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_290_18785
      (all_cons_of_child 4294967296 1 65 293 false (ps := List.drop 28 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_294_19045
      (all_cons_of_child 4294967296 1 65 313 false (ps := List.drop 29 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_314_20345
      (all_cons_of_child 4294967296 1 65 317 false (ps := List.drop 30 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_318_20605
      (all_cons_of_child 4294967296 1 65 337 false (ps := List.drop 31 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_338_21905
      (all_cons_of_child 4294967296 1 65 349 false (ps := List.drop 32 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_350_22685
      (all_cons_of_child 4294967296 1 65 353 false (ps := List.drop 33 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_354_22945
      (all_cons_of_child 4294967296 1 65 361 false (ps := List.drop 34 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_362_23465
      (all_cons_of_child 4294967296 1 65 373 false (ps := List.drop 35 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_374_24245
      (all_cons_of_child 4294967296 1 65 389 false (ps := List.drop 36 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_390_25285
      (all_cons_of_child 4294967296 1 65 397 false (ps := List.drop 37 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_398_25805
      (all_cons_of_child 4294967296 1 65 401 false (ps := List.drop 38 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_402_26065
      rfl))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_30_2465 : tree 4294967296 false (leaf 4294967296) 1 30 2465 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_38_3145 : tree 4294967296 false (leaf 4294967296) 1 38 3145 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_42_3485 : tree 4294967296 false (leaf 4294967296) 1 42 3485 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_54_4505 : tree 4294967296 false (leaf 4294967296) 1 54 4505 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_62_5185 : tree 4294967296 false (leaf 4294967296) 1 62 5185 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_74_6205 : tree 4294967296 false (leaf 4294967296) 1 74 6205 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_90_7565 : tree 4294967296 false (leaf 4294967296) 1 90 7565 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_98_8245 : tree 4294967296 false (leaf 4294967296) 1 98 8245 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_102_8585 : tree 4294967296 false (leaf 4294967296) 1 102 8585 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_110_9265 : tree 4294967296 false (leaf 4294967296) 1 110 9265 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_114_9605 : tree 4294967296 false (leaf 4294967296) 1 114 9605 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_138_11645 : tree 4294967296 false (leaf 4294967296) 1 138 11645 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_150_12665 : tree 4294967296 false (leaf 4294967296) 1 150 12665 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_158_13345 : tree 4294967296 false (leaf 4294967296) 1 158 13345 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_174_14705 : tree 4294967296 false (leaf 4294967296) 1 174 14705 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_182_15385 : tree 4294967296 false (leaf 4294967296) 1 182 15385 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_194_16405 : tree 4294967296 false (leaf 4294967296) 1 194 16405 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_198_16745 : tree 4294967296 false (leaf 4294967296) 1 198 16745 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_230_19465 : tree 4294967296 false (leaf 4294967296) 1 230 19465 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_234_19805 : tree 4294967296 false (leaf 4294967296) 1 234 19805 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_242_20485 : tree 4294967296 false (leaf 4294967296) 1 242 20485 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_258_21845 : tree 4294967296 false (leaf 4294967296) 1 258 21845 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_270_22865 : tree 4294967296 false (leaf 4294967296) 1 270 22865 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_278_23545 : tree 4294967296 false (leaf 4294967296) 1 278 23545 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_282_23885 : tree 4294967296 false (leaf 4294967296) 1 282 23885 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_290_24565 : tree 4294967296 false (leaf 4294967296) 1 290 24565 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_294_24905 : tree 4294967296 false (leaf 4294967296) 1 294 24905 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_314_26605 : tree 4294967296 false (leaf 4294967296) 1 314 26605 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_318_26945 : tree 4294967296 false (leaf 4294967296) 1 318 26945 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_338_28645 : tree 4294967296 false (leaf 4294967296) 1 338 28645 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_350_29665 : tree 4294967296 false (leaf 4294967296) 1 350 29665 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_354_30005 : tree 4294967296 false (leaf 4294967296) 1 354 30005 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_362_30685 : tree 4294967296 false (leaf 4294967296) 1 362 30685 = true := by
  decide +kernel

def Children_0_0_2_18_85 : List Nat := [29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 289, 293, 313, 317, 337, 349, 353, 361]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_18_85 : tree 4294967296 false (leaf 4294967296) 2 18 85 = true := by
  exact tree_of_records 4294967296 false 1 2 18 85 Children_0_0_2_18_85
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 1 85 29 false (ps := List.drop 1 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_30_2465
      (all_cons_of_child 4294967296 1 85 37 false (ps := List.drop 2 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_38_3145
      (all_cons_of_child 4294967296 1 85 41 false (ps := List.drop 3 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_42_3485
      (all_cons_of_child 4294967296 1 85 53 false (ps := List.drop 4 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_54_4505
      (all_cons_of_child 4294967296 1 85 61 false (ps := List.drop 5 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_62_5185
      (all_cons_of_child 4294967296 1 85 73 false (ps := List.drop 6 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_74_6205
      (all_cons_of_child 4294967296 1 85 89 false (ps := List.drop 7 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_90_7565
      (all_cons_of_child 4294967296 1 85 97 false (ps := List.drop 8 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_98_8245
      (all_cons_of_child 4294967296 1 85 101 false (ps := List.drop 9 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_102_8585
      (all_cons_of_child 4294967296 1 85 109 false (ps := List.drop 10 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_110_9265
      (all_cons_of_child 4294967296 1 85 113 false (ps := List.drop 11 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_114_9605
      (all_cons_of_child 4294967296 1 85 137 false (ps := List.drop 12 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_138_11645
      (all_cons_of_child 4294967296 1 85 149 false (ps := List.drop 13 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_150_12665
      (all_cons_of_child 4294967296 1 85 157 false (ps := List.drop 14 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_158_13345
      (all_cons_of_child 4294967296 1 85 173 false (ps := List.drop 15 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_174_14705
      (all_cons_of_child 4294967296 1 85 181 false (ps := List.drop 16 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_182_15385
      (all_cons_of_child 4294967296 1 85 193 false (ps := List.drop 17 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_194_16405
      (all_cons_of_child 4294967296 1 85 197 false (ps := List.drop 18 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_198_16745
      (all_cons_of_child 4294967296 1 85 229 false (ps := List.drop 19 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_230_19465
      (all_cons_of_child 4294967296 1 85 233 false (ps := List.drop 20 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_234_19805
      (all_cons_of_child 4294967296 1 85 241 false (ps := List.drop 21 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_242_20485
      (all_cons_of_child 4294967296 1 85 257 false (ps := List.drop 22 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_258_21845
      (all_cons_of_child 4294967296 1 85 269 false (ps := List.drop 23 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_270_22865
      (all_cons_of_child 4294967296 1 85 277 false (ps := List.drop 24 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_278_23545
      (all_cons_of_child 4294967296 1 85 281 false (ps := List.drop 25 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_282_23885
      (all_cons_of_child 4294967296 1 85 289 false (ps := List.drop 26 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_290_24565
      (all_cons_of_child 4294967296 1 85 293 false (ps := List.drop 27 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_294_24905
      (all_cons_of_child 4294967296 1 85 313 false (ps := List.drop 28 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_314_26605
      (all_cons_of_child 4294967296 1 85 317 false (ps := List.drop 29 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_318_26945
      (all_cons_of_child 4294967296 1 85 337 false (ps := List.drop 30 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_338_28645
      (all_cons_of_child 4294967296 1 85 349 false (ps := List.drop 31 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_350_29665
      (all_cons_of_child 4294967296 1 85 353 false (ps := List.drop 32 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_354_30005
      (all_cons_of_child 4294967296 1 85 361 false (ps := List.drop 33 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_362_30685
      rfl)))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_30_145 : tree 4294967296 false (leaf 4294967296) 2 30 145 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_38_185 : tree 4294967296 false (leaf 4294967296) 2 38 185 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_42_205 : tree 4294967296 false (leaf 4294967296) 2 42 205 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_54_265 : tree 4294967296 false (leaf 4294967296) 2 54 265 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_62_305 : tree 4294967296 false (leaf 4294967296) 2 62 305 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_74_365 : tree 4294967296 false (leaf 4294967296) 2 74 365 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_90_445 : tree 4294967296 false (leaf 4294967296) 2 90 445 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_98_485 : tree 4294967296 false (leaf 4294967296) 2 98 485 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_102_505 : tree 4294967296 false (leaf 4294967296) 2 102 505 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_110_545 : tree 4294967296 false (leaf 4294967296) 2 110 545 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_114_565 : tree 4294967296 false (leaf 4294967296) 2 114 565 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_138_685 : tree 4294967296 false (leaf 4294967296) 2 138 685 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_150_745 : tree 4294967296 false (leaf 4294967296) 2 150 745 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_158_785 : tree 4294967296 false (leaf 4294967296) 2 158 785 = true := by
  decide +kernel

def Children_0_0_3_6_5 : List Nat := [13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_6_5 : tree 4294967296 false (leaf 4294967296) 3 6 5 = true := by
  exact tree_of_records 4294967296 false 2 3 6 5 Children_0_0_3_6_5
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 2 5 13 false (ps := List.drop 1 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_14_65
      (all_cons_of_child 4294967296 2 5 17 false (ps := List.drop 2 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_18_85
      (all_cons_of_child 4294967296 2 5 29 false (ps := List.drop 3 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_30_145
      (all_cons_of_child 4294967296 2 5 37 false (ps := List.drop 4 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_38_185
      (all_cons_of_child 4294967296 2 5 41 false (ps := List.drop 5 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_42_205
      (all_cons_of_child 4294967296 2 5 53 false (ps := List.drop 6 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_54_265
      (all_cons_of_child 4294967296 2 5 61 false (ps := List.drop 7 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_62_305
      (all_cons_of_child 4294967296 2 5 73 false (ps := List.drop 8 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_74_365
      (all_cons_of_child 4294967296 2 5 89 false (ps := List.drop 9 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_90_445
      (all_cons_of_child 4294967296 2 5 97 false (ps := List.drop 10 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_98_485
      (all_cons_of_child 4294967296 2 5 101 false (ps := List.drop 11 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_102_505
      (all_cons_of_child 4294967296 2 5 109 false (ps := List.drop 12 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_110_545
      (all_cons_of_child 4294967296 2 5 113 false (ps := List.drop 13 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_114_565
      (all_cons_of_child 4294967296 2 5 137 false (ps := List.drop 14 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_138_685
      (all_cons_of_child 4294967296 2 5 149 false (ps := List.drop 15 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_150_745
      (all_cons_of_child 4294967296 2 5 157 false (ps := List.drop 16 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_158_785
      rfl))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_14_13 : tree 4294967296 false (leaf 4294967296) 3 14 13 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_18_17 : tree 4294967296 false (leaf 4294967296) 3 18 17 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_30_29 : tree 4294967296 false (leaf 4294967296) 3 30 29 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_38_37 : tree 4294967296 false (leaf 4294967296) 3 38 37 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_42_41 : tree 4294967296 false (leaf 4294967296) 3 42 41 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_54_53 : tree 4294967296 false (leaf 4294967296) 3 54 53 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_62_61 : tree 4294967296 false (leaf 4294967296) 3 62 61 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_74_73 : tree 4294967296 false (leaf 4294967296) 3 74 73 = true := by
  decide +kernel

def Children_0_0_4_0_1 : List Nat := [5, 13, 17, 29, 37, 41, 53, 61, 73]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_4_0_1 : tree 4294967296 false (leaf 4294967296) 4 0 1 = true := by
  exact tree_of_records 4294967296 false 3 4 0 1 Children_0_0_4_0_1
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 3 1 5 false (ps := List.drop 1 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_6_5
      (all_cons_of_child 4294967296 3 1 13 false (ps := List.drop 2 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_14_13
      (all_cons_of_child 4294967296 3 1 17 false (ps := List.drop 3 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_18_17
      (all_cons_of_child 4294967296 3 1 29 false (ps := List.drop 4 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_30_29
      (all_cons_of_child 4294967296 3 1 37 false (ps := List.drop 5 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_38_37
      (all_cons_of_child 4294967296 3 1 41 false (ps := List.drop 6 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_42_41
      (all_cons_of_child 4294967296 3 1 53 false (ps := List.drop 7 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_54_53
      (all_cons_of_child 4294967296 3 1 61 false (ps := List.drop 8 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_62_61
      (all_cons_of_child 4294967296 3 1 73 false (ps := List.drop 9 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_74_73
      rfl)))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_20_10659 : tree 4294967296 true (leaf 4294967296) 0 20 10659 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_42_23001 : tree 4294967296 true (leaf 4294967296) 0 42 23001 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_44_24123 : tree 4294967296 true (leaf 4294967296) 0 44 24123 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_60_33099 : tree 4294967296 true (leaf 4294967296) 0 60 33099 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_68_37587 : tree 4294967296 true (leaf 4294967296) 0 68 37587 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_74_40953 : tree 4294967296 true (leaf 4294967296) 0 74 40953 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_84_46563 : tree 4294967296 true (leaf 4294967296) 0 84 46563 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_90_49929 : tree 4294967296 true (leaf 4294967296) 0 90 49929 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_98_54417 : tree 4294967296 true (leaf 4294967296) 0 98 54417 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_108_60027 : tree 4294967296 true (leaf 4294967296) 0 108 60027 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_114_63393 : tree 4294967296 true (leaf 4294967296) 0 114 63393 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_132_73491 : tree 4294967296 true (leaf 4294967296) 0 132 73491 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_138_76857 : tree 4294967296 true (leaf 4294967296) 0 138 76857 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_140_77979 : tree 4294967296 true (leaf 4294967296) 0 140 77979 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_164_91443 : tree 4294967296 true (leaf 4294967296) 0 164 91443 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_180_100419 : tree 4294967296 true (leaf 4294967296) 0 180 100419 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_194_108273 : tree 4294967296 true (leaf 4294967296) 0 194 108273 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_212_118371 : tree 4294967296 true (leaf 4294967296) 0 212 118371 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_228_127347 : tree 4294967296 true (leaf 4294967296) 0 228 127347 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_234_130713 : tree 4294967296 true (leaf 4294967296) 0 234 130713 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_242_135201 : tree 4294967296 true (leaf 4294967296) 0 242 135201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_252_140811 : tree 4294967296 true (leaf 4294967296) 0 252 140811 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_258_144177 : tree 4294967296 true (leaf 4294967296) 0 258 144177 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_282_157641 : tree 4294967296 true (leaf 4294967296) 0 282 157641 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_284_158763 : tree 4294967296 true (leaf 4294967296) 0 284 158763 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_290_162129 : tree 4294967296 true (leaf 4294967296) 0 290 162129 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_308_172227 : tree 4294967296 true (leaf 4294967296) 0 308 172227 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_314_175593 : tree 4294967296 true (leaf 4294967296) 0 314 175593 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_324_181203 : tree 4294967296 true (leaf 4294967296) 0 324 181203 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_332_185691 : tree 4294967296 true (leaf 4294967296) 0 332 185691 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_338_189057 : tree 4294967296 true (leaf 4294967296) 0 338 189057 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_348_194667 : tree 4294967296 true (leaf 4294967296) 0 348 194667 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_354_198033 : tree 4294967296 true (leaf 4294967296) 0 354 198033 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_362_202521 : tree 4294967296 true (leaf 4294967296) 0 362 202521 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_380_212619 : tree 4294967296 true (leaf 4294967296) 0 380 212619 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_402_224961 : tree 4294967296 true (leaf 4294967296) 0 402 224961 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_410_229449 : tree 4294967296 true (leaf 4294967296) 0 410 229449 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_420_235059 : tree 4294967296 true (leaf 4294967296) 0 420 235059 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_434_242913 : tree 4294967296 true (leaf 4294967296) 0 434 242913 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_444_248523 : tree 4294967296 true (leaf 4294967296) 0 444 248523 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_450_251889 : tree 4294967296 true (leaf 4294967296) 0 450 251889 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_458_256377 : tree 4294967296 true (leaf 4294967296) 0 458 256377 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_468_261987 : tree 4294967296 true (leaf 4294967296) 0 468 261987 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_492_275451 : tree 4294967296 true (leaf 4294967296) 0 492 275451 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_500_279939 : tree 4294967296 true (leaf 4294967296) 0 500 279939 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_522_292281 : tree 4294967296 true (leaf 4294967296) 0 522 292281 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_524_293403 : tree 4294967296 true (leaf 4294967296) 0 524 293403 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_530_296769 : tree 4294967296 true (leaf 4294967296) 0 530 296769 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_548_306867 : tree 4294967296 true (leaf 4294967296) 0 548 306867 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_564_315843 : tree 4294967296 true (leaf 4294967296) 0 564 315843 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_570_319209 : tree 4294967296 true (leaf 4294967296) 0 570 319209 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_572_320331 : tree 4294967296 true (leaf 4294967296) 0 572 320331 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_578_323697 : tree 4294967296 true (leaf 4294967296) 0 578 323697 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_588_329307 : tree 4294967296 true (leaf 4294967296) 0 588 329307 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_594_332673 : tree 4294967296 true (leaf 4294967296) 0 594 332673 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_602_337161 : tree 4294967296 true (leaf 4294967296) 0 602 337161 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_618_346137 : tree 4294967296 true (leaf 4294967296) 0 618 346137 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_620_347259 : tree 4294967296 true (leaf 4294967296) 0 620 347259 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_642_359601 : tree 4294967296 true (leaf 4294967296) 0 642 359601 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_644_360723 : tree 4294967296 true (leaf 4294967296) 0 644 360723 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_660_369699 : tree 4294967296 true (leaf 4294967296) 0 660 369699 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_668_374187 : tree 4294967296 true (leaf 4294967296) 0 668 374187 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_674_377553 : tree 4294967296 true (leaf 4294967296) 0 674 377553 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_684_383163 : tree 4294967296 true (leaf 4294967296) 0 684 383163 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_692_387651 : tree 4294967296 true (leaf 4294967296) 0 692 387651 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_698_391017 : tree 4294967296 true (leaf 4294967296) 0 698 391017 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_714_399993 : tree 4294967296 true (leaf 4294967296) 0 714 399993 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_732_410091 : tree 4294967296 true (leaf 4294967296) 0 732 410091 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_740_414579 : tree 4294967296 true (leaf 4294967296) 0 740 414579 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_762_426921 : tree 4294967296 true (leaf 4294967296) 0 762 426921 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_770_431409 : tree 4294967296 true (leaf 4294967296) 0 770 431409 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_780_437019 : tree 4294967296 true (leaf 4294967296) 0 780 437019 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_788_441507 : tree 4294967296 true (leaf 4294967296) 0 788 441507 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_810_453849 : tree 4294967296 true (leaf 4294967296) 0 810 453849 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_812_454971 : tree 4294967296 true (leaf 4294967296) 0 812 454971 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_818_458337 : tree 4294967296 true (leaf 4294967296) 0 818 458337 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_828_463947 : tree 4294967296 true (leaf 4294967296) 0 828 463947 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_842_471801 : tree 4294967296 true (leaf 4294967296) 0 842 471801 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_852_477411 : tree 4294967296 true (leaf 4294967296) 0 852 477411 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_858_480777 : tree 4294967296 true (leaf 4294967296) 0 858 480777 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_860_481899 : tree 4294967296 true (leaf 4294967296) 0 860 481899 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_882_494241 : tree 4294967296 true (leaf 4294967296) 0 882 494241 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_884_495363 : tree 4294967296 true (leaf 4294967296) 0 884 495363 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_900_504339 : tree 4294967296 true (leaf 4294967296) 0 900 504339 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_908_508827 : tree 4294967296 true (leaf 4294967296) 0 908 508827 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_930_521169 : tree 4294967296 true (leaf 4294967296) 0 930 521169 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_938_525657 : tree 4294967296 true (leaf 4294967296) 0 938 525657 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_948_531267 : tree 4294967296 true (leaf 4294967296) 0 948 531267 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_954_534633 : tree 4294967296 true (leaf 4294967296) 0 954 534633 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_962_539121 : tree 4294967296 true (leaf 4294967296) 0 962 539121 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_972_544731 : tree 4294967296 true (leaf 4294967296) 0 972 544731 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_978_548097 : tree 4294967296 true (leaf 4294967296) 0 978 548097 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1004_562683 : tree 4294967296 true (leaf 4294967296) 0 1004 562683 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1010_566049 : tree 4294967296 true (leaf 4294967296) 0 1010 566049 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1020_571659 : tree 4294967296 true (leaf 4294967296) 0 1020 571659 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1034_579513 : tree 4294967296 true (leaf 4294967296) 0 1034 579513 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1050_588489 : tree 4294967296 true (leaf 4294967296) 0 1050 588489 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1052_589611 : tree 4294967296 true (leaf 4294967296) 0 1052 589611 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1074_601953 : tree 4294967296 true (leaf 4294967296) 0 1074 601953 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1082_606441 : tree 4294967296 true (leaf 4294967296) 0 1082 606441 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1092_612051 : tree 4294967296 true (leaf 4294967296) 0 1092 612051 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1098_615417 : tree 4294967296 true (leaf 4294967296) 0 1098 615417 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1122_628881 : tree 4294967296 true (leaf 4294967296) 0 1122 628881 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1124_630003 : tree 4294967296 true (leaf 4294967296) 0 1124 630003 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1130_633369 : tree 4294967296 true (leaf 4294967296) 0 1130 633369 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1140_638979 : tree 4294967296 true (leaf 4294967296) 0 1140 638979 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1148_643467 : tree 4294967296 true (leaf 4294967296) 0 1148 643467 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1154_646833 : tree 4294967296 true (leaf 4294967296) 0 1154 646833 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1164_652443 : tree 4294967296 true (leaf 4294967296) 0 1164 652443 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1172_656931 : tree 4294967296 true (leaf 4294967296) 0 1172 656931 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1188_665907 : tree 4294967296 true (leaf 4294967296) 0 1188 665907 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1194_669273 : tree 4294967296 true (leaf 4294967296) 0 1194 669273 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1202_673761 : tree 4294967296 true (leaf 4294967296) 0 1202 673761 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1218_682737 : tree 4294967296 true (leaf 4294967296) 0 1218 682737 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1220_683859 : tree 4294967296 true (leaf 4294967296) 0 1220 683859 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1242_696201 : tree 4294967296 true (leaf 4294967296) 0 1242 696201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1250_700689 : tree 4294967296 true (leaf 4294967296) 0 1250 700689 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1260_706299 : tree 4294967296 true (leaf 4294967296) 0 1260 706299 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1274_714153 : tree 4294967296 true (leaf 4294967296) 0 1274 714153 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1284_719763 : tree 4294967296 true (leaf 4294967296) 0 1284 719763 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1290_723129 : tree 4294967296 true (leaf 4294967296) 0 1290 723129 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1292_724251 : tree 4294967296 true (leaf 4294967296) 0 1292 724251 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1298_727617 : tree 4294967296 true (leaf 4294967296) 0 1298 727617 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1308_733227 : tree 4294967296 true (leaf 4294967296) 0 1308 733227 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1322_741081 : tree 4294967296 true (leaf 4294967296) 0 1322 741081 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1362_763521 : tree 4294967296 true (leaf 4294967296) 0 1362 763521 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1364_764643 : tree 4294967296 true (leaf 4294967296) 0 1364 764643 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1370_768009 : tree 4294967296 true (leaf 4294967296) 0 1370 768009 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1388_778107 : tree 4294967296 true (leaf 4294967296) 0 1388 778107 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1404_787083 : tree 4294967296 true (leaf 4294967296) 0 1404 787083 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1410_790449 : tree 4294967296 true (leaf 4294967296) 0 1410 790449 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1412_791571 : tree 4294967296 true (leaf 4294967296) 0 1412 791571 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1428_800547 : tree 4294967296 true (leaf 4294967296) 0 1428 800547 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1434_803913 : tree 4294967296 true (leaf 4294967296) 0 1434 803913 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1452_814011 : tree 4294967296 true (leaf 4294967296) 0 1452 814011 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1458_817377 : tree 4294967296 true (leaf 4294967296) 0 1458 817377 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1460_818499 : tree 4294967296 true (leaf 4294967296) 0 1460 818499 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1482_830841 : tree 4294967296 true (leaf 4294967296) 0 1482 830841 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1484_831963 : tree 4294967296 true (leaf 4294967296) 0 1484 831963 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1490_835329 : tree 4294967296 true (leaf 4294967296) 0 1490 835329 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1500_840939 : tree 4294967296 true (leaf 4294967296) 0 1500 840939 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1514_848793 : tree 4294967296 true (leaf 4294967296) 0 1514 848793 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1524_854403 : tree 4294967296 true (leaf 4294967296) 0 1524 854403 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1532_858891 : tree 4294967296 true (leaf 4294967296) 0 1532 858891 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1538_862257 : tree 4294967296 true (leaf 4294967296) 0 1538 862257 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1554_871233 : tree 4294967296 true (leaf 4294967296) 0 1554 871233 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1572_881331 : tree 4294967296 true (leaf 4294967296) 0 1572 881331 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1578_884697 : tree 4294967296 true (leaf 4294967296) 0 1578 884697 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1580_885819 : tree 4294967296 true (leaf 4294967296) 0 1580 885819 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1602_898161 : tree 4294967296 true (leaf 4294967296) 0 1602 898161 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1610_902649 : tree 4294967296 true (leaf 4294967296) 0 1610 902649 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1620_908259 : tree 4294967296 true (leaf 4294967296) 0 1620 908259 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1628_912747 : tree 4294967296 true (leaf 4294967296) 0 1628 912747 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1634_916113 : tree 4294967296 true (leaf 4294967296) 0 1634 916113 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1644_921723 : tree 4294967296 true (leaf 4294967296) 0 1644 921723 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1650_925089 : tree 4294967296 true (leaf 4294967296) 0 1650 925089 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1658_929577 : tree 4294967296 true (leaf 4294967296) 0 1658 929577 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1668_935187 : tree 4294967296 true (leaf 4294967296) 0 1668 935187 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1682_943041 : tree 4294967296 true (leaf 4294967296) 0 1682 943041 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1692_948651 : tree 4294967296 true (leaf 4294967296) 0 1692 948651 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1698_952017 : tree 4294967296 true (leaf 4294967296) 0 1698 952017 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1700_953139 : tree 4294967296 true (leaf 4294967296) 0 1700 953139 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1722_965481 : tree 4294967296 true (leaf 4294967296) 0 1722 965481 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1724_966603 : tree 4294967296 true (leaf 4294967296) 0 1724 966603 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1740_975579 : tree 4294967296 true (leaf 4294967296) 0 1740 975579 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1748_980067 : tree 4294967296 true (leaf 4294967296) 0 1748 980067 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1754_983433 : tree 4294967296 true (leaf 4294967296) 0 1754 983433 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1764_989043 : tree 4294967296 true (leaf 4294967296) 0 1764 989043 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1770_992409 : tree 4294967296 true (leaf 4294967296) 0 1770 992409 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1778_996897 : tree 4294967296 true (leaf 4294967296) 0 1778 996897 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1788_1002507 : tree 4294967296 true (leaf 4294967296) 0 1788 1002507 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1802_1010361 : tree 4294967296 true (leaf 4294967296) 0 1802 1010361 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1812_1015971 : tree 4294967296 true (leaf 4294967296) 0 1812 1015971 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1818_1019337 : tree 4294967296 true (leaf 4294967296) 0 1818 1019337 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1820_1020459 : tree 4294967296 true (leaf 4294967296) 0 1820 1020459 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1844_1033923 : tree 4294967296 true (leaf 4294967296) 0 1844 1033923 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1850_1037289 : tree 4294967296 true (leaf 4294967296) 0 1850 1037289 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1868_1047387 : tree 4294967296 true (leaf 4294967296) 0 1868 1047387 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1874_1050753 : tree 4294967296 true (leaf 4294967296) 0 1874 1050753 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1890_1059729 : tree 4294967296 true (leaf 4294967296) 0 1890 1059729 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1892_1060851 : tree 4294967296 true (leaf 4294967296) 0 1892 1060851 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1908_1069827 : tree 4294967296 true (leaf 4294967296) 0 1908 1069827 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1914_1073193 : tree 4294967296 true (leaf 4294967296) 0 1914 1073193 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1922_1077681 : tree 4294967296 true (leaf 4294967296) 0 1922 1077681 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1932_1083291 : tree 4294967296 true (leaf 4294967296) 0 1932 1083291 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1962_1100121 : tree 4294967296 true (leaf 4294967296) 0 1962 1100121 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1980_1110219 : tree 4294967296 true (leaf 4294967296) 0 1980 1110219 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1988_1114707 : tree 4294967296 true (leaf 4294967296) 0 1988 1114707 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1994_1118073 : tree 4294967296 true (leaf 4294967296) 0 1994 1118073 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2004_1123683 : tree 4294967296 true (leaf 4294967296) 0 2004 1123683 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2012_1128171 : tree 4294967296 true (leaf 4294967296) 0 2012 1128171 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2018_1131537 : tree 4294967296 true (leaf 4294967296) 0 2018 1131537 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2028_1137147 : tree 4294967296 true (leaf 4294967296) 0 2028 1137147 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2034_1140513 : tree 4294967296 true (leaf 4294967296) 0 2034 1140513 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2060_1155099 : tree 4294967296 true (leaf 4294967296) 0 2060 1155099 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2082_1167441 : tree 4294967296 true (leaf 4294967296) 0 2082 1167441 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2084_1168563 : tree 4294967296 true (leaf 4294967296) 0 2084 1168563 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2090_1171929 : tree 4294967296 true (leaf 4294967296) 0 2090 1171929 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2100_1177539 : tree 4294967296 true (leaf 4294967296) 0 2100 1177539 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2114_1185393 : tree 4294967296 true (leaf 4294967296) 0 2114 1185393 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2130_1194369 : tree 4294967296 true (leaf 4294967296) 0 2130 1194369 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2132_1195491 : tree 4294967296 true (leaf 4294967296) 0 2132 1195491 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2138_1198857 : tree 4294967296 true (leaf 4294967296) 0 2138 1198857 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2148_1204467 : tree 4294967296 true (leaf 4294967296) 0 2148 1204467 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2154_1207833 : tree 4294967296 true (leaf 4294967296) 0 2154 1207833 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2162_1212321 : tree 4294967296 true (leaf 4294967296) 0 2162 1212321 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2180_1222419 : tree 4294967296 true (leaf 4294967296) 0 2180 1222419 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2202_1234761 : tree 4294967296 true (leaf 4294967296) 0 2202 1234761 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2204_1235883 : tree 4294967296 true (leaf 4294967296) 0 2204 1235883 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2210_1239249 : tree 4294967296 true (leaf 4294967296) 0 2210 1239249 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2228_1249347 : tree 4294967296 true (leaf 4294967296) 0 2228 1249347 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2244_1258323 : tree 4294967296 true (leaf 4294967296) 0 2244 1258323 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2252_1262811 : tree 4294967296 true (leaf 4294967296) 0 2252 1262811 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2258_1266177 : tree 4294967296 true (leaf 4294967296) 0 2258 1266177 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2268_1271787 : tree 4294967296 true (leaf 4294967296) 0 2268 1271787 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2274_1275153 : tree 4294967296 true (leaf 4294967296) 0 2274 1275153 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2282_1279641 : tree 4294967296 true (leaf 4294967296) 0 2282 1279641 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2292_1285251 : tree 4294967296 true (leaf 4294967296) 0 2292 1285251 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2298_1288617 : tree 4294967296 true (leaf 4294967296) 0 2298 1288617 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2324_1303203 : tree 4294967296 true (leaf 4294967296) 0 2324 1303203 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2330_1306569 : tree 4294967296 true (leaf 4294967296) 0 2330 1306569 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2340_1312179 : tree 4294967296 true (leaf 4294967296) 0 2340 1312179 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2348_1316667 : tree 4294967296 true (leaf 4294967296) 0 2348 1316667 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2364_1325643 : tree 4294967296 true (leaf 4294967296) 0 2364 1325643 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2370_1329009 : tree 4294967296 true (leaf 4294967296) 0 2370 1329009 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2372_1330131 : tree 4294967296 true (leaf 4294967296) 0 2372 1330131 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2378_1333497 : tree 4294967296 true (leaf 4294967296) 0 2378 1333497 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2394_1342473 : tree 4294967296 true (leaf 4294967296) 0 2394 1342473 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2412_1352571 : tree 4294967296 true (leaf 4294967296) 0 2412 1352571 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2418_1355937 : tree 4294967296 true (leaf 4294967296) 0 2418 1355937 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2420_1357059 : tree 4294967296 true (leaf 4294967296) 0 2420 1357059 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2442_1369401 : tree 4294967296 true (leaf 4294967296) 0 2442 1369401 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2450_1373889 : tree 4294967296 true (leaf 4294967296) 0 2450 1373889 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2460_1379499 : tree 4294967296 true (leaf 4294967296) 0 2460 1379499 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2468_1383987 : tree 4294967296 true (leaf 4294967296) 0 2468 1383987 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2474_1387353 : tree 4294967296 true (leaf 4294967296) 0 2474 1387353 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2490_1396329 : tree 4294967296 true (leaf 4294967296) 0 2490 1396329 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2492_1397451 : tree 4294967296 true (leaf 4294967296) 0 2492 1397451 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2508_1406427 : tree 4294967296 true (leaf 4294967296) 0 2508 1406427 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2522_1414281 : tree 4294967296 true (leaf 4294967296) 0 2522 1414281 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2532_1419891 : tree 4294967296 true (leaf 4294967296) 0 2532 1419891 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2538_1423257 : tree 4294967296 true (leaf 4294967296) 0 2538 1423257 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2540_1424379 : tree 4294967296 true (leaf 4294967296) 0 2540 1424379 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2580_1446819 : tree 4294967296 true (leaf 4294967296) 0 2580 1446819 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2594_1454673 : tree 4294967296 true (leaf 4294967296) 0 2594 1454673 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2604_1460283 : tree 4294967296 true (leaf 4294967296) 0 2604 1460283 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2610_1463649 : tree 4294967296 true (leaf 4294967296) 0 2610 1463649 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2618_1468137 : tree 4294967296 true (leaf 4294967296) 0 2618 1468137 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2628_1473747 : tree 4294967296 true (leaf 4294967296) 0 2628 1473747 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2634_1477113 : tree 4294967296 true (leaf 4294967296) 0 2634 1477113 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2642_1481601 : tree 4294967296 true (leaf 4294967296) 0 2642 1481601 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2658_1490577 : tree 4294967296 true (leaf 4294967296) 0 2658 1490577 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2660_1491699 : tree 4294967296 true (leaf 4294967296) 0 2660 1491699 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2684_1505163 : tree 4294967296 true (leaf 4294967296) 0 2684 1505163 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2690_1508529 : tree 4294967296 true (leaf 4294967296) 0 2690 1508529 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2700_1514139 : tree 4294967296 true (leaf 4294967296) 0 2700 1514139 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2708_1518627 : tree 4294967296 true (leaf 4294967296) 0 2708 1518627 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2714_1521993 : tree 4294967296 true (leaf 4294967296) 0 2714 1521993 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2730_1530969 : tree 4294967296 true (leaf 4294967296) 0 2730 1530969 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2732_1532091 : tree 4294967296 true (leaf 4294967296) 0 2732 1532091 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2748_1541067 : tree 4294967296 true (leaf 4294967296) 0 2748 1541067 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2754_1544433 : tree 4294967296 true (leaf 4294967296) 0 2754 1544433 = true := by
  decide +kernel

def Children_1_0_1_18_561 : List Nat := [19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419, 433, 443, 449, 457, 467, 491, 499, 521, 523, 529, 547, 563, 569, 571, 577, 587, 593, 601, 617, 619, 641, 643, 659, 667, 673, 683, 691, 697, 713, 731, 739, 761, 769, 779, 787, 809, 811, 817, 827, 841, 851, 857, 859, 881, 883, 899, 907, 929, 937, 947, 953, 961, 971, 977, 1003, 1009, 1019, 1033, 1049, 1051, 1073, 1081, 1091, 1097, 1121, 1123, 1129, 1139, 1147, 1153, 1163, 1171, 1187, 1193, 1201, 1217, 1219, 1241, 1249, 1259, 1273, 1283, 1289, 1291, 1297, 1307, 1321, 1361, 1363, 1369, 1387, 1403, 1409, 1411, 1427, 1433, 1451, 1457, 1459, 1481, 1483, 1489, 1499, 1513, 1523, 1531, 1537, 1553, 1571, 1577, 1579, 1601, 1609, 1619, 1627, 1633, 1643, 1649, 1657, 1667, 1681, 1691, 1697, 1699, 1721, 1723, 1739, 1747, 1753, 1763, 1769, 1777, 1787, 1801, 1811, 1817, 1819, 1843, 1849, 1867, 1873, 1889, 1891, 1907, 1913, 1921, 1931, 1961, 1979, 1987, 1993, 2003, 2011, 2017, 2027, 2033, 2059, 2081, 2083, 2089, 2099, 2113, 2129, 2131, 2137, 2147, 2153, 2161, 2179, 2201, 2203, 2209, 2227, 2243, 2251, 2257, 2267, 2273, 2281, 2291, 2297, 2323, 2329, 2339, 2347, 2363, 2369, 2371, 2377, 2393, 2411, 2417, 2419, 2441, 2449, 2459, 2467, 2473, 2489, 2491, 2507, 2521, 2531, 2537, 2539, 2579, 2593, 2603, 2609, 2617, 2627, 2633, 2641, 2657, 2659, 2683, 2689, 2699, 2707, 2713, 2729, 2731, 2747, 2753]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_18_561 : tree 4294967296 true (leaf 4294967296) 1 18 561 = true := by
  exact tree_of_records 4294967296 true 0 1 18 561 Children_1_0_1_18_561
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 0 561 19 true (ps := List.drop 1 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_20_10659
      (all_cons_of_child 4294967296 0 561 41 true (ps := List.drop 2 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_42_23001
      (all_cons_of_child 4294967296 0 561 43 true (ps := List.drop 3 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_44_24123
      (all_cons_of_child 4294967296 0 561 59 true (ps := List.drop 4 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_60_33099
      (all_cons_of_child 4294967296 0 561 67 true (ps := List.drop 5 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_68_37587
      (all_cons_of_child 4294967296 0 561 73 true (ps := List.drop 6 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_74_40953
      (all_cons_of_child 4294967296 0 561 83 true (ps := List.drop 7 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_84_46563
      (all_cons_of_child 4294967296 0 561 89 true (ps := List.drop 8 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_90_49929
      (all_cons_of_child 4294967296 0 561 97 true (ps := List.drop 9 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_98_54417
      (all_cons_of_child 4294967296 0 561 107 true (ps := List.drop 10 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_108_60027
      (all_cons_of_child 4294967296 0 561 113 true (ps := List.drop 11 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_114_63393
      (all_cons_of_child 4294967296 0 561 131 true (ps := List.drop 12 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_132_73491
      (all_cons_of_child 4294967296 0 561 137 true (ps := List.drop 13 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_138_76857
      (all_cons_of_child 4294967296 0 561 139 true (ps := List.drop 14 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_140_77979
      (all_cons_of_child 4294967296 0 561 163 true (ps := List.drop 15 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_164_91443
      (all_cons_of_child 4294967296 0 561 179 true (ps := List.drop 16 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_180_100419
      (all_cons_of_child 4294967296 0 561 193 true (ps := List.drop 17 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_194_108273
      (all_cons_of_child 4294967296 0 561 211 true (ps := List.drop 18 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_212_118371
      (all_cons_of_child 4294967296 0 561 227 true (ps := List.drop 19 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_228_127347
      (all_cons_of_child 4294967296 0 561 233 true (ps := List.drop 20 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_234_130713
      (all_cons_of_child 4294967296 0 561 241 true (ps := List.drop 21 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_242_135201
      (all_cons_of_child 4294967296 0 561 251 true (ps := List.drop 22 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_252_140811
      (all_cons_of_child 4294967296 0 561 257 true (ps := List.drop 23 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_258_144177
      (all_cons_of_child 4294967296 0 561 281 true (ps := List.drop 24 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_282_157641
      (all_cons_of_child 4294967296 0 561 283 true (ps := List.drop 25 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_284_158763
      (all_cons_of_child 4294967296 0 561 289 true (ps := List.drop 26 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_290_162129
      (all_cons_of_child 4294967296 0 561 307 true (ps := List.drop 27 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_308_172227
      (all_cons_of_child 4294967296 0 561 313 true (ps := List.drop 28 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_314_175593
      (all_cons_of_child 4294967296 0 561 323 true (ps := List.drop 29 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_324_181203
      (all_cons_of_child 4294967296 0 561 331 true (ps := List.drop 30 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_332_185691
      (all_cons_of_child 4294967296 0 561 337 true (ps := List.drop 31 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_338_189057
      (all_cons_of_child 4294967296 0 561 347 true (ps := List.drop 32 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_348_194667
      (all_cons_of_child 4294967296 0 561 353 true (ps := List.drop 33 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_354_198033
      (all_cons_of_child 4294967296 0 561 361 true (ps := List.drop 34 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_362_202521
      (all_cons_of_child 4294967296 0 561 379 true (ps := List.drop 35 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_380_212619
      (all_cons_of_child 4294967296 0 561 401 true (ps := List.drop 36 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_402_224961
      (all_cons_of_child 4294967296 0 561 409 true (ps := List.drop 37 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_410_229449
      (all_cons_of_child 4294967296 0 561 419 true (ps := List.drop 38 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_420_235059
      (all_cons_of_child 4294967296 0 561 433 true (ps := List.drop 39 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_434_242913
      (all_cons_of_child 4294967296 0 561 443 true (ps := List.drop 40 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_444_248523
      (all_cons_of_child 4294967296 0 561 449 true (ps := List.drop 41 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_450_251889
      (all_cons_of_child 4294967296 0 561 457 true (ps := List.drop 42 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_458_256377
      (all_cons_of_child 4294967296 0 561 467 true (ps := List.drop 43 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_468_261987
      (all_cons_of_child 4294967296 0 561 491 true (ps := List.drop 44 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_492_275451
      (all_cons_of_child 4294967296 0 561 499 true (ps := List.drop 45 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_500_279939
      (all_cons_of_child 4294967296 0 561 521 true (ps := List.drop 46 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_522_292281
      (all_cons_of_child 4294967296 0 561 523 true (ps := List.drop 47 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_524_293403
      (all_cons_of_child 4294967296 0 561 529 true (ps := List.drop 48 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_530_296769
      (all_cons_of_child 4294967296 0 561 547 true (ps := List.drop 49 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_548_306867
      (all_cons_of_child 4294967296 0 561 563 true (ps := List.drop 50 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_564_315843
      (all_cons_of_child 4294967296 0 561 569 true (ps := List.drop 51 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_570_319209
      (all_cons_of_child 4294967296 0 561 571 true (ps := List.drop 52 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_572_320331
      (all_cons_of_child 4294967296 0 561 577 true (ps := List.drop 53 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_578_323697
      (all_cons_of_child 4294967296 0 561 587 true (ps := List.drop 54 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_588_329307
      (all_cons_of_child 4294967296 0 561 593 true (ps := List.drop 55 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_594_332673
      (all_cons_of_child 4294967296 0 561 601 true (ps := List.drop 56 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_602_337161
      (all_cons_of_child 4294967296 0 561 617 true (ps := List.drop 57 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_618_346137
      (all_cons_of_child 4294967296 0 561 619 true (ps := List.drop 58 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_620_347259
      (all_cons_of_child 4294967296 0 561 641 true (ps := List.drop 59 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_642_359601
      (all_cons_of_child 4294967296 0 561 643 true (ps := List.drop 60 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_644_360723
      (all_cons_of_child 4294967296 0 561 659 true (ps := List.drop 61 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_660_369699
      (all_cons_of_child 4294967296 0 561 667 true (ps := List.drop 62 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_668_374187
      (all_cons_of_child 4294967296 0 561 673 true (ps := List.drop 63 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_674_377553
      (all_cons_of_child 4294967296 0 561 683 true (ps := List.drop 64 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_684_383163
      (all_cons_of_child 4294967296 0 561 691 true (ps := List.drop 65 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_692_387651
      (all_cons_of_child 4294967296 0 561 697 true (ps := List.drop 66 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_698_391017
      (all_cons_of_child 4294967296 0 561 713 true (ps := List.drop 67 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_714_399993
      (all_cons_of_child 4294967296 0 561 731 true (ps := List.drop 68 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_732_410091
      (all_cons_of_child 4294967296 0 561 739 true (ps := List.drop 69 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_740_414579
      (all_cons_of_child 4294967296 0 561 761 true (ps := List.drop 70 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_762_426921
      (all_cons_of_child 4294967296 0 561 769 true (ps := List.drop 71 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_770_431409
      (all_cons_of_child 4294967296 0 561 779 true (ps := List.drop 72 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_780_437019
      (all_cons_of_child 4294967296 0 561 787 true (ps := List.drop 73 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_788_441507
      (all_cons_of_child 4294967296 0 561 809 true (ps := List.drop 74 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_810_453849
      (all_cons_of_child 4294967296 0 561 811 true (ps := List.drop 75 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_812_454971
      (all_cons_of_child 4294967296 0 561 817 true (ps := List.drop 76 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_818_458337
      (all_cons_of_child 4294967296 0 561 827 true (ps := List.drop 77 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_828_463947
      (all_cons_of_child 4294967296 0 561 841 true (ps := List.drop 78 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_842_471801
      (all_cons_of_child 4294967296 0 561 851 true (ps := List.drop 79 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_852_477411
      (all_cons_of_child 4294967296 0 561 857 true (ps := List.drop 80 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_858_480777
      (all_cons_of_child 4294967296 0 561 859 true (ps := List.drop 81 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_860_481899
      (all_cons_of_child 4294967296 0 561 881 true (ps := List.drop 82 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_882_494241
      (all_cons_of_child 4294967296 0 561 883 true (ps := List.drop 83 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_884_495363
      (all_cons_of_child 4294967296 0 561 899 true (ps := List.drop 84 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_900_504339
      (all_cons_of_child 4294967296 0 561 907 true (ps := List.drop 85 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_908_508827
      (all_cons_of_child 4294967296 0 561 929 true (ps := List.drop 86 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_930_521169
      (all_cons_of_child 4294967296 0 561 937 true (ps := List.drop 87 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_938_525657
      (all_cons_of_child 4294967296 0 561 947 true (ps := List.drop 88 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_948_531267
      (all_cons_of_child 4294967296 0 561 953 true (ps := List.drop 89 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_954_534633
      (all_cons_of_child 4294967296 0 561 961 true (ps := List.drop 90 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_962_539121
      (all_cons_of_child 4294967296 0 561 971 true (ps := List.drop 91 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_972_544731
      (all_cons_of_child 4294967296 0 561 977 true (ps := List.drop 92 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_978_548097
      (all_cons_of_child 4294967296 0 561 1003 true (ps := List.drop 93 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1004_562683
      (all_cons_of_child 4294967296 0 561 1009 true (ps := List.drop 94 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1010_566049
      (all_cons_of_child 4294967296 0 561 1019 true (ps := List.drop 95 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1020_571659
      (all_cons_of_child 4294967296 0 561 1033 true (ps := List.drop 96 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1034_579513
      (all_cons_of_child 4294967296 0 561 1049 true (ps := List.drop 97 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1050_588489
      (all_cons_of_child 4294967296 0 561 1051 true (ps := List.drop 98 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1052_589611
      (all_cons_of_child 4294967296 0 561 1073 true (ps := List.drop 99 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1074_601953
      (all_cons_of_child 4294967296 0 561 1081 true (ps := List.drop 100 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1082_606441
      (all_cons_of_child 4294967296 0 561 1091 true (ps := List.drop 101 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1092_612051
      (all_cons_of_child 4294967296 0 561 1097 true (ps := List.drop 102 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1098_615417
      (all_cons_of_child 4294967296 0 561 1121 true (ps := List.drop 103 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1122_628881
      (all_cons_of_child 4294967296 0 561 1123 true (ps := List.drop 104 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1124_630003
      (all_cons_of_child 4294967296 0 561 1129 true (ps := List.drop 105 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1130_633369
      (all_cons_of_child 4294967296 0 561 1139 true (ps := List.drop 106 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1140_638979
      (all_cons_of_child 4294967296 0 561 1147 true (ps := List.drop 107 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1148_643467
      (all_cons_of_child 4294967296 0 561 1153 true (ps := List.drop 108 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1154_646833
      (all_cons_of_child 4294967296 0 561 1163 true (ps := List.drop 109 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1164_652443
      (all_cons_of_child 4294967296 0 561 1171 true (ps := List.drop 110 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1172_656931
      (all_cons_of_child 4294967296 0 561 1187 true (ps := List.drop 111 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1188_665907
      (all_cons_of_child 4294967296 0 561 1193 true (ps := List.drop 112 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1194_669273
      (all_cons_of_child 4294967296 0 561 1201 true (ps := List.drop 113 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1202_673761
      (all_cons_of_child 4294967296 0 561 1217 true (ps := List.drop 114 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1218_682737
      (all_cons_of_child 4294967296 0 561 1219 true (ps := List.drop 115 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1220_683859
      (all_cons_of_child 4294967296 0 561 1241 true (ps := List.drop 116 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1242_696201
      (all_cons_of_child 4294967296 0 561 1249 true (ps := List.drop 117 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1250_700689
      (all_cons_of_child 4294967296 0 561 1259 true (ps := List.drop 118 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1260_706299
      (all_cons_of_child 4294967296 0 561 1273 true (ps := List.drop 119 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1274_714153
      (all_cons_of_child 4294967296 0 561 1283 true (ps := List.drop 120 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1284_719763
      (all_cons_of_child 4294967296 0 561 1289 true (ps := List.drop 121 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1290_723129
      (all_cons_of_child 4294967296 0 561 1291 true (ps := List.drop 122 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1292_724251
      (all_cons_of_child 4294967296 0 561 1297 true (ps := List.drop 123 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1298_727617
      (all_cons_of_child 4294967296 0 561 1307 true (ps := List.drop 124 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1308_733227
      (all_cons_of_child 4294967296 0 561 1321 true (ps := List.drop 125 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1322_741081
      (all_cons_of_child 4294967296 0 561 1361 true (ps := List.drop 126 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1362_763521
      (all_cons_of_child 4294967296 0 561 1363 true (ps := List.drop 127 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1364_764643
      (all_cons_of_child 4294967296 0 561 1369 true (ps := List.drop 128 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1370_768009
      (all_cons_of_child 4294967296 0 561 1387 true (ps := List.drop 129 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1388_778107
      (all_cons_of_child 4294967296 0 561 1403 true (ps := List.drop 130 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1404_787083
      (all_cons_of_child 4294967296 0 561 1409 true (ps := List.drop 131 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1410_790449
      (all_cons_of_child 4294967296 0 561 1411 true (ps := List.drop 132 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1412_791571
      (all_cons_of_child 4294967296 0 561 1427 true (ps := List.drop 133 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1428_800547
      (all_cons_of_child 4294967296 0 561 1433 true (ps := List.drop 134 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1434_803913
      (all_cons_of_child 4294967296 0 561 1451 true (ps := List.drop 135 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1452_814011
      (all_cons_of_child 4294967296 0 561 1457 true (ps := List.drop 136 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1458_817377
      (all_cons_of_child 4294967296 0 561 1459 true (ps := List.drop 137 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1460_818499
      (all_cons_of_child 4294967296 0 561 1481 true (ps := List.drop 138 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1482_830841
      (all_cons_of_child 4294967296 0 561 1483 true (ps := List.drop 139 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1484_831963
      (all_cons_of_child 4294967296 0 561 1489 true (ps := List.drop 140 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1490_835329
      (all_cons_of_child 4294967296 0 561 1499 true (ps := List.drop 141 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1500_840939
      (all_cons_of_child 4294967296 0 561 1513 true (ps := List.drop 142 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1514_848793
      (all_cons_of_child 4294967296 0 561 1523 true (ps := List.drop 143 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1524_854403
      (all_cons_of_child 4294967296 0 561 1531 true (ps := List.drop 144 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1532_858891
      (all_cons_of_child 4294967296 0 561 1537 true (ps := List.drop 145 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1538_862257
      (all_cons_of_child 4294967296 0 561 1553 true (ps := List.drop 146 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1554_871233
      (all_cons_of_child 4294967296 0 561 1571 true (ps := List.drop 147 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1572_881331
      (all_cons_of_child 4294967296 0 561 1577 true (ps := List.drop 148 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1578_884697
      (all_cons_of_child 4294967296 0 561 1579 true (ps := List.drop 149 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1580_885819
      (all_cons_of_child 4294967296 0 561 1601 true (ps := List.drop 150 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1602_898161
      (all_cons_of_child 4294967296 0 561 1609 true (ps := List.drop 151 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1610_902649
      (all_cons_of_child 4294967296 0 561 1619 true (ps := List.drop 152 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1620_908259
      (all_cons_of_child 4294967296 0 561 1627 true (ps := List.drop 153 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1628_912747
      (all_cons_of_child 4294967296 0 561 1633 true (ps := List.drop 154 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1634_916113
      (all_cons_of_child 4294967296 0 561 1643 true (ps := List.drop 155 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1644_921723
      (all_cons_of_child 4294967296 0 561 1649 true (ps := List.drop 156 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1650_925089
      (all_cons_of_child 4294967296 0 561 1657 true (ps := List.drop 157 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1658_929577
      (all_cons_of_child 4294967296 0 561 1667 true (ps := List.drop 158 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1668_935187
      (all_cons_of_child 4294967296 0 561 1681 true (ps := List.drop 159 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1682_943041
      (all_cons_of_child 4294967296 0 561 1691 true (ps := List.drop 160 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1692_948651
      (all_cons_of_child 4294967296 0 561 1697 true (ps := List.drop 161 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1698_952017
      (all_cons_of_child 4294967296 0 561 1699 true (ps := List.drop 162 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1700_953139
      (all_cons_of_child 4294967296 0 561 1721 true (ps := List.drop 163 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1722_965481
      (all_cons_of_child 4294967296 0 561 1723 true (ps := List.drop 164 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1724_966603
      (all_cons_of_child 4294967296 0 561 1739 true (ps := List.drop 165 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1740_975579
      (all_cons_of_child 4294967296 0 561 1747 true (ps := List.drop 166 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1748_980067
      (all_cons_of_child 4294967296 0 561 1753 true (ps := List.drop 167 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1754_983433
      (all_cons_of_child 4294967296 0 561 1763 true (ps := List.drop 168 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1764_989043
      (all_cons_of_child 4294967296 0 561 1769 true (ps := List.drop 169 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1770_992409
      (all_cons_of_child 4294967296 0 561 1777 true (ps := List.drop 170 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1778_996897
      (all_cons_of_child 4294967296 0 561 1787 true (ps := List.drop 171 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1788_1002507
      (all_cons_of_child 4294967296 0 561 1801 true (ps := List.drop 172 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1802_1010361
      (all_cons_of_child 4294967296 0 561 1811 true (ps := List.drop 173 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1812_1015971
      (all_cons_of_child 4294967296 0 561 1817 true (ps := List.drop 174 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1818_1019337
      (all_cons_of_child 4294967296 0 561 1819 true (ps := List.drop 175 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1820_1020459
      (all_cons_of_child 4294967296 0 561 1843 true (ps := List.drop 176 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1844_1033923
      (all_cons_of_child 4294967296 0 561 1849 true (ps := List.drop 177 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1850_1037289
      (all_cons_of_child 4294967296 0 561 1867 true (ps := List.drop 178 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1868_1047387
      (all_cons_of_child 4294967296 0 561 1873 true (ps := List.drop 179 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1874_1050753
      (all_cons_of_child 4294967296 0 561 1889 true (ps := List.drop 180 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1890_1059729
      (all_cons_of_child 4294967296 0 561 1891 true (ps := List.drop 181 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1892_1060851
      (all_cons_of_child 4294967296 0 561 1907 true (ps := List.drop 182 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1908_1069827
      (all_cons_of_child 4294967296 0 561 1913 true (ps := List.drop 183 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1914_1073193
      (all_cons_of_child 4294967296 0 561 1921 true (ps := List.drop 184 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1922_1077681
      (all_cons_of_child 4294967296 0 561 1931 true (ps := List.drop 185 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1932_1083291
      (all_cons_of_child 4294967296 0 561 1961 true (ps := List.drop 186 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1962_1100121
      (all_cons_of_child 4294967296 0 561 1979 true (ps := List.drop 187 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1980_1110219
      (all_cons_of_child 4294967296 0 561 1987 true (ps := List.drop 188 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1988_1114707
      (all_cons_of_child 4294967296 0 561 1993 true (ps := List.drop 189 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_1994_1118073
      (all_cons_of_child 4294967296 0 561 2003 true (ps := List.drop 190 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2004_1123683
      (all_cons_of_child 4294967296 0 561 2011 true (ps := List.drop 191 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2012_1128171
      (all_cons_of_child 4294967296 0 561 2017 true (ps := List.drop 192 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2018_1131537
      (all_cons_of_child 4294967296 0 561 2027 true (ps := List.drop 193 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2028_1137147
      (all_cons_of_child 4294967296 0 561 2033 true (ps := List.drop 194 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2034_1140513
      (all_cons_of_child 4294967296 0 561 2059 true (ps := List.drop 195 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2060_1155099
      (all_cons_of_child 4294967296 0 561 2081 true (ps := List.drop 196 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2082_1167441
      (all_cons_of_child 4294967296 0 561 2083 true (ps := List.drop 197 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2084_1168563
      (all_cons_of_child 4294967296 0 561 2089 true (ps := List.drop 198 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2090_1171929
      (all_cons_of_child 4294967296 0 561 2099 true (ps := List.drop 199 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2100_1177539
      (all_cons_of_child 4294967296 0 561 2113 true (ps := List.drop 200 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2114_1185393
      (all_cons_of_child 4294967296 0 561 2129 true (ps := List.drop 201 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2130_1194369
      (all_cons_of_child 4294967296 0 561 2131 true (ps := List.drop 202 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2132_1195491
      (all_cons_of_child 4294967296 0 561 2137 true (ps := List.drop 203 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2138_1198857
      (all_cons_of_child 4294967296 0 561 2147 true (ps := List.drop 204 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2148_1204467
      (all_cons_of_child 4294967296 0 561 2153 true (ps := List.drop 205 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2154_1207833
      (all_cons_of_child 4294967296 0 561 2161 true (ps := List.drop 206 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2162_1212321
      (all_cons_of_child 4294967296 0 561 2179 true (ps := List.drop 207 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2180_1222419
      (all_cons_of_child 4294967296 0 561 2201 true (ps := List.drop 208 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2202_1234761
      (all_cons_of_child 4294967296 0 561 2203 true (ps := List.drop 209 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2204_1235883
      (all_cons_of_child 4294967296 0 561 2209 true (ps := List.drop 210 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2210_1239249
      (all_cons_of_child 4294967296 0 561 2227 true (ps := List.drop 211 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2228_1249347
      (all_cons_of_child 4294967296 0 561 2243 true (ps := List.drop 212 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2244_1258323
      (all_cons_of_child 4294967296 0 561 2251 true (ps := List.drop 213 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2252_1262811
      (all_cons_of_child 4294967296 0 561 2257 true (ps := List.drop 214 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2258_1266177
      (all_cons_of_child 4294967296 0 561 2267 true (ps := List.drop 215 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2268_1271787
      (all_cons_of_child 4294967296 0 561 2273 true (ps := List.drop 216 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2274_1275153
      (all_cons_of_child 4294967296 0 561 2281 true (ps := List.drop 217 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2282_1279641
      (all_cons_of_child 4294967296 0 561 2291 true (ps := List.drop 218 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2292_1285251
      (all_cons_of_child 4294967296 0 561 2297 true (ps := List.drop 219 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2298_1288617
      (all_cons_of_child 4294967296 0 561 2323 true (ps := List.drop 220 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2324_1303203
      (all_cons_of_child 4294967296 0 561 2329 true (ps := List.drop 221 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2330_1306569
      (all_cons_of_child 4294967296 0 561 2339 true (ps := List.drop 222 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2340_1312179
      (all_cons_of_child 4294967296 0 561 2347 true (ps := List.drop 223 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2348_1316667
      (all_cons_of_child 4294967296 0 561 2363 true (ps := List.drop 224 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2364_1325643
      (all_cons_of_child 4294967296 0 561 2369 true (ps := List.drop 225 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2370_1329009
      (all_cons_of_child 4294967296 0 561 2371 true (ps := List.drop 226 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2372_1330131
      (all_cons_of_child 4294967296 0 561 2377 true (ps := List.drop 227 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2378_1333497
      (all_cons_of_child 4294967296 0 561 2393 true (ps := List.drop 228 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2394_1342473
      (all_cons_of_child 4294967296 0 561 2411 true (ps := List.drop 229 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2412_1352571
      (all_cons_of_child 4294967296 0 561 2417 true (ps := List.drop 230 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2418_1355937
      (all_cons_of_child 4294967296 0 561 2419 true (ps := List.drop 231 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2420_1357059
      (all_cons_of_child 4294967296 0 561 2441 true (ps := List.drop 232 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2442_1369401
      (all_cons_of_child 4294967296 0 561 2449 true (ps := List.drop 233 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2450_1373889
      (all_cons_of_child 4294967296 0 561 2459 true (ps := List.drop 234 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2460_1379499
      (all_cons_of_child 4294967296 0 561 2467 true (ps := List.drop 235 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2468_1383987
      (all_cons_of_child 4294967296 0 561 2473 true (ps := List.drop 236 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2474_1387353
      (all_cons_of_child 4294967296 0 561 2489 true (ps := List.drop 237 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2490_1396329
      (all_cons_of_child 4294967296 0 561 2491 true (ps := List.drop 238 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2492_1397451
      (all_cons_of_child 4294967296 0 561 2507 true (ps := List.drop 239 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2508_1406427
      (all_cons_of_child 4294967296 0 561 2521 true (ps := List.drop 240 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2522_1414281
      (all_cons_of_child 4294967296 0 561 2531 true (ps := List.drop 241 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2532_1419891
      (all_cons_of_child 4294967296 0 561 2537 true (ps := List.drop 242 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2538_1423257
      (all_cons_of_child 4294967296 0 561 2539 true (ps := List.drop 243 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2540_1424379
      (all_cons_of_child 4294967296 0 561 2579 true (ps := List.drop 244 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2580_1446819
      (all_cons_of_child 4294967296 0 561 2593 true (ps := List.drop 245 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2594_1454673
      (all_cons_of_child 4294967296 0 561 2603 true (ps := List.drop 246 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2604_1460283
      (all_cons_of_child 4294967296 0 561 2609 true (ps := List.drop 247 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2610_1463649
      (all_cons_of_child 4294967296 0 561 2617 true (ps := List.drop 248 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2618_1468137
      (all_cons_of_child 4294967296 0 561 2627 true (ps := List.drop 249 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2628_1473747
      (all_cons_of_child 4294967296 0 561 2633 true (ps := List.drop 250 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2634_1477113
      (all_cons_of_child 4294967296 0 561 2641 true (ps := List.drop 251 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2642_1481601
      (all_cons_of_child 4294967296 0 561 2657 true (ps := List.drop 252 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2658_1490577
      (all_cons_of_child 4294967296 0 561 2659 true (ps := List.drop 253 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2660_1491699
      (all_cons_of_child 4294967296 0 561 2683 true (ps := List.drop 254 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2684_1505163
      (all_cons_of_child 4294967296 0 561 2689 true (ps := List.drop 255 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2690_1508529
      (all_cons_of_child 4294967296 0 561 2699 true (ps := List.drop 256 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2700_1514139
      (all_cons_of_child 4294967296 0 561 2707 true (ps := List.drop 257 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2708_1518627
      (all_cons_of_child 4294967296 0 561 2713 true (ps := List.drop 258 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2714_1521993
      (all_cons_of_child 4294967296 0 561 2729 true (ps := List.drop 259 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2730_1530969
      (all_cons_of_child 4294967296 0 561 2731 true (ps := List.drop 260 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2732_1532091
      (all_cons_of_child 4294967296 0 561 2747 true (ps := List.drop 261 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2748_1541067
      (all_cons_of_child 4294967296 0 561 2753 true (ps := List.drop 262 Children_1_0_1_18_561) (by decide) TreeCert_1_0_0_2754_1544433
      rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_42_25707 : tree 4294967296 true (leaf 4294967296) 0 42 25707 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_44_26961 : tree 4294967296 true (leaf 4294967296) 0 44 26961 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_60_36993 : tree 4294967296 true (leaf 4294967296) 0 60 36993 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_68_42009 : tree 4294967296 true (leaf 4294967296) 0 68 42009 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_74_45771 : tree 4294967296 true (leaf 4294967296) 0 74 45771 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_84_52041 : tree 4294967296 true (leaf 4294967296) 0 84 52041 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_90_55803 : tree 4294967296 true (leaf 4294967296) 0 90 55803 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_98_60819 : tree 4294967296 true (leaf 4294967296) 0 98 60819 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_108_67089 : tree 4294967296 true (leaf 4294967296) 0 108 67089 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_114_70851 : tree 4294967296 true (leaf 4294967296) 0 114 70851 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_132_82137 : tree 4294967296 true (leaf 4294967296) 0 132 82137 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_138_85899 : tree 4294967296 true (leaf 4294967296) 0 138 85899 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_140_87153 : tree 4294967296 true (leaf 4294967296) 0 140 87153 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_164_102201 : tree 4294967296 true (leaf 4294967296) 0 164 102201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_180_112233 : tree 4294967296 true (leaf 4294967296) 0 180 112233 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_194_121011 : tree 4294967296 true (leaf 4294967296) 0 194 121011 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_212_132297 : tree 4294967296 true (leaf 4294967296) 0 212 132297 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_228_142329 : tree 4294967296 true (leaf 4294967296) 0 228 142329 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_234_146091 : tree 4294967296 true (leaf 4294967296) 0 234 146091 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_242_151107 : tree 4294967296 true (leaf 4294967296) 0 242 151107 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_252_157377 : tree 4294967296 true (leaf 4294967296) 0 252 157377 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_258_161139 : tree 4294967296 true (leaf 4294967296) 0 258 161139 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_282_176187 : tree 4294967296 true (leaf 4294967296) 0 282 176187 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_284_177441 : tree 4294967296 true (leaf 4294967296) 0 284 177441 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_290_181203 : tree 4294967296 true (leaf 4294967296) 0 290 181203 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_308_192489 : tree 4294967296 true (leaf 4294967296) 0 308 192489 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_314_196251 : tree 4294967296 true (leaf 4294967296) 0 314 196251 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_324_202521 : tree 4294967296 true (leaf 4294967296) 0 324 202521 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_332_207537 : tree 4294967296 true (leaf 4294967296) 0 332 207537 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_338_211299 : tree 4294967296 true (leaf 4294967296) 0 338 211299 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_348_217569 : tree 4294967296 true (leaf 4294967296) 0 348 217569 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_354_221331 : tree 4294967296 true (leaf 4294967296) 0 354 221331 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_362_226347 : tree 4294967296 true (leaf 4294967296) 0 362 226347 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_380_237633 : tree 4294967296 true (leaf 4294967296) 0 380 237633 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_402_251427 : tree 4294967296 true (leaf 4294967296) 0 402 251427 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_410_256443 : tree 4294967296 true (leaf 4294967296) 0 410 256443 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_420_262713 : tree 4294967296 true (leaf 4294967296) 0 420 262713 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_434_271491 : tree 4294967296 true (leaf 4294967296) 0 434 271491 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_444_277761 : tree 4294967296 true (leaf 4294967296) 0 444 277761 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_450_281523 : tree 4294967296 true (leaf 4294967296) 0 450 281523 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_458_286539 : tree 4294967296 true (leaf 4294967296) 0 458 286539 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_468_292809 : tree 4294967296 true (leaf 4294967296) 0 468 292809 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_492_307857 : tree 4294967296 true (leaf 4294967296) 0 492 307857 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_500_312873 : tree 4294967296 true (leaf 4294967296) 0 500 312873 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_522_326667 : tree 4294967296 true (leaf 4294967296) 0 522 326667 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_524_327921 : tree 4294967296 true (leaf 4294967296) 0 524 327921 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_530_331683 : tree 4294967296 true (leaf 4294967296) 0 530 331683 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_548_342969 : tree 4294967296 true (leaf 4294967296) 0 548 342969 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_564_353001 : tree 4294967296 true (leaf 4294967296) 0 564 353001 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_570_356763 : tree 4294967296 true (leaf 4294967296) 0 570 356763 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_572_358017 : tree 4294967296 true (leaf 4294967296) 0 572 358017 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_578_361779 : tree 4294967296 true (leaf 4294967296) 0 578 361779 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_588_368049 : tree 4294967296 true (leaf 4294967296) 0 588 368049 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_594_371811 : tree 4294967296 true (leaf 4294967296) 0 594 371811 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_602_376827 : tree 4294967296 true (leaf 4294967296) 0 602 376827 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_618_386859 : tree 4294967296 true (leaf 4294967296) 0 618 386859 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_620_388113 : tree 4294967296 true (leaf 4294967296) 0 620 388113 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_642_401907 : tree 4294967296 true (leaf 4294967296) 0 642 401907 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_644_403161 : tree 4294967296 true (leaf 4294967296) 0 644 403161 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_660_413193 : tree 4294967296 true (leaf 4294967296) 0 660 413193 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_668_418209 : tree 4294967296 true (leaf 4294967296) 0 668 418209 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_674_421971 : tree 4294967296 true (leaf 4294967296) 0 674 421971 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_684_428241 : tree 4294967296 true (leaf 4294967296) 0 684 428241 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_692_433257 : tree 4294967296 true (leaf 4294967296) 0 692 433257 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_698_437019 : tree 4294967296 true (leaf 4294967296) 0 698 437019 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_714_447051 : tree 4294967296 true (leaf 4294967296) 0 714 447051 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_732_458337 : tree 4294967296 true (leaf 4294967296) 0 732 458337 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_740_463353 : tree 4294967296 true (leaf 4294967296) 0 740 463353 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_762_477147 : tree 4294967296 true (leaf 4294967296) 0 762 477147 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_770_482163 : tree 4294967296 true (leaf 4294967296) 0 770 482163 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_780_488433 : tree 4294967296 true (leaf 4294967296) 0 780 488433 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_788_493449 : tree 4294967296 true (leaf 4294967296) 0 788 493449 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_810_507243 : tree 4294967296 true (leaf 4294967296) 0 810 507243 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_812_508497 : tree 4294967296 true (leaf 4294967296) 0 812 508497 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_818_512259 : tree 4294967296 true (leaf 4294967296) 0 818 512259 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_828_518529 : tree 4294967296 true (leaf 4294967296) 0 828 518529 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_842_527307 : tree 4294967296 true (leaf 4294967296) 0 842 527307 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_852_533577 : tree 4294967296 true (leaf 4294967296) 0 852 533577 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_858_537339 : tree 4294967296 true (leaf 4294967296) 0 858 537339 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_860_538593 : tree 4294967296 true (leaf 4294967296) 0 860 538593 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_882_552387 : tree 4294967296 true (leaf 4294967296) 0 882 552387 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_884_553641 : tree 4294967296 true (leaf 4294967296) 0 884 553641 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_900_563673 : tree 4294967296 true (leaf 4294967296) 0 900 563673 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_908_568689 : tree 4294967296 true (leaf 4294967296) 0 908 568689 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_930_582483 : tree 4294967296 true (leaf 4294967296) 0 930 582483 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_938_587499 : tree 4294967296 true (leaf 4294967296) 0 938 587499 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_948_593769 : tree 4294967296 true (leaf 4294967296) 0 948 593769 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_954_597531 : tree 4294967296 true (leaf 4294967296) 0 954 597531 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_962_602547 : tree 4294967296 true (leaf 4294967296) 0 962 602547 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_972_608817 : tree 4294967296 true (leaf 4294967296) 0 972 608817 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_978_612579 : tree 4294967296 true (leaf 4294967296) 0 978 612579 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1004_628881 : tree 4294967296 true (leaf 4294967296) 0 1004 628881 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1010_632643 : tree 4294967296 true (leaf 4294967296) 0 1010 632643 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1020_638913 : tree 4294967296 true (leaf 4294967296) 0 1020 638913 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1034_647691 : tree 4294967296 true (leaf 4294967296) 0 1034 647691 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1050_657723 : tree 4294967296 true (leaf 4294967296) 0 1050 657723 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1052_658977 : tree 4294967296 true (leaf 4294967296) 0 1052 658977 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1074_672771 : tree 4294967296 true (leaf 4294967296) 0 1074 672771 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1082_677787 : tree 4294967296 true (leaf 4294967296) 0 1082 677787 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1092_684057 : tree 4294967296 true (leaf 4294967296) 0 1092 684057 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1098_687819 : tree 4294967296 true (leaf 4294967296) 0 1098 687819 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1122_702867 : tree 4294967296 true (leaf 4294967296) 0 1122 702867 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1124_704121 : tree 4294967296 true (leaf 4294967296) 0 1124 704121 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1130_707883 : tree 4294967296 true (leaf 4294967296) 0 1130 707883 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1140_714153 : tree 4294967296 true (leaf 4294967296) 0 1140 714153 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1148_719169 : tree 4294967296 true (leaf 4294967296) 0 1148 719169 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1154_722931 : tree 4294967296 true (leaf 4294967296) 0 1154 722931 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1164_729201 : tree 4294967296 true (leaf 4294967296) 0 1164 729201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1172_734217 : tree 4294967296 true (leaf 4294967296) 0 1172 734217 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1188_744249 : tree 4294967296 true (leaf 4294967296) 0 1188 744249 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1194_748011 : tree 4294967296 true (leaf 4294967296) 0 1194 748011 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1202_753027 : tree 4294967296 true (leaf 4294967296) 0 1202 753027 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1218_763059 : tree 4294967296 true (leaf 4294967296) 0 1218 763059 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1220_764313 : tree 4294967296 true (leaf 4294967296) 0 1220 764313 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1242_778107 : tree 4294967296 true (leaf 4294967296) 0 1242 778107 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1250_783123 : tree 4294967296 true (leaf 4294967296) 0 1250 783123 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1260_789393 : tree 4294967296 true (leaf 4294967296) 0 1260 789393 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1274_798171 : tree 4294967296 true (leaf 4294967296) 0 1274 798171 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1284_804441 : tree 4294967296 true (leaf 4294967296) 0 1284 804441 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1290_808203 : tree 4294967296 true (leaf 4294967296) 0 1290 808203 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1292_809457 : tree 4294967296 true (leaf 4294967296) 0 1292 809457 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1298_813219 : tree 4294967296 true (leaf 4294967296) 0 1298 813219 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1308_819489 : tree 4294967296 true (leaf 4294967296) 0 1308 819489 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1322_828267 : tree 4294967296 true (leaf 4294967296) 0 1322 828267 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1362_853347 : tree 4294967296 true (leaf 4294967296) 0 1362 853347 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1364_854601 : tree 4294967296 true (leaf 4294967296) 0 1364 854601 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1370_858363 : tree 4294967296 true (leaf 4294967296) 0 1370 858363 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1388_869649 : tree 4294967296 true (leaf 4294967296) 0 1388 869649 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1404_879681 : tree 4294967296 true (leaf 4294967296) 0 1404 879681 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1410_883443 : tree 4294967296 true (leaf 4294967296) 0 1410 883443 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1412_884697 : tree 4294967296 true (leaf 4294967296) 0 1412 884697 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1428_894729 : tree 4294967296 true (leaf 4294967296) 0 1428 894729 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1434_898491 : tree 4294967296 true (leaf 4294967296) 0 1434 898491 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1452_909777 : tree 4294967296 true (leaf 4294967296) 0 1452 909777 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1458_913539 : tree 4294967296 true (leaf 4294967296) 0 1458 913539 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1460_914793 : tree 4294967296 true (leaf 4294967296) 0 1460 914793 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1482_928587 : tree 4294967296 true (leaf 4294967296) 0 1482 928587 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1484_929841 : tree 4294967296 true (leaf 4294967296) 0 1484 929841 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1490_933603 : tree 4294967296 true (leaf 4294967296) 0 1490 933603 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1500_939873 : tree 4294967296 true (leaf 4294967296) 0 1500 939873 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1514_948651 : tree 4294967296 true (leaf 4294967296) 0 1514 948651 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1524_954921 : tree 4294967296 true (leaf 4294967296) 0 1524 954921 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1532_959937 : tree 4294967296 true (leaf 4294967296) 0 1532 959937 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1538_963699 : tree 4294967296 true (leaf 4294967296) 0 1538 963699 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1554_973731 : tree 4294967296 true (leaf 4294967296) 0 1554 973731 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1572_985017 : tree 4294967296 true (leaf 4294967296) 0 1572 985017 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1578_988779 : tree 4294967296 true (leaf 4294967296) 0 1578 988779 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1580_990033 : tree 4294967296 true (leaf 4294967296) 0 1580 990033 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1602_1003827 : tree 4294967296 true (leaf 4294967296) 0 1602 1003827 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1610_1008843 : tree 4294967296 true (leaf 4294967296) 0 1610 1008843 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1620_1015113 : tree 4294967296 true (leaf 4294967296) 0 1620 1015113 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1628_1020129 : tree 4294967296 true (leaf 4294967296) 0 1628 1020129 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1634_1023891 : tree 4294967296 true (leaf 4294967296) 0 1634 1023891 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1644_1030161 : tree 4294967296 true (leaf 4294967296) 0 1644 1030161 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1650_1033923 : tree 4294967296 true (leaf 4294967296) 0 1650 1033923 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1658_1038939 : tree 4294967296 true (leaf 4294967296) 0 1658 1038939 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1668_1045209 : tree 4294967296 true (leaf 4294967296) 0 1668 1045209 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1682_1053987 : tree 4294967296 true (leaf 4294967296) 0 1682 1053987 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1692_1060257 : tree 4294967296 true (leaf 4294967296) 0 1692 1060257 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1698_1064019 : tree 4294967296 true (leaf 4294967296) 0 1698 1064019 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1700_1065273 : tree 4294967296 true (leaf 4294967296) 0 1700 1065273 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1722_1079067 : tree 4294967296 true (leaf 4294967296) 0 1722 1079067 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1724_1080321 : tree 4294967296 true (leaf 4294967296) 0 1724 1080321 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1740_1090353 : tree 4294967296 true (leaf 4294967296) 0 1740 1090353 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1748_1095369 : tree 4294967296 true (leaf 4294967296) 0 1748 1095369 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1754_1099131 : tree 4294967296 true (leaf 4294967296) 0 1754 1099131 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1764_1105401 : tree 4294967296 true (leaf 4294967296) 0 1764 1105401 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1770_1109163 : tree 4294967296 true (leaf 4294967296) 0 1770 1109163 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1778_1114179 : tree 4294967296 true (leaf 4294967296) 0 1778 1114179 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1788_1120449 : tree 4294967296 true (leaf 4294967296) 0 1788 1120449 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1802_1129227 : tree 4294967296 true (leaf 4294967296) 0 1802 1129227 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1812_1135497 : tree 4294967296 true (leaf 4294967296) 0 1812 1135497 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1818_1139259 : tree 4294967296 true (leaf 4294967296) 0 1818 1139259 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1820_1140513 : tree 4294967296 true (leaf 4294967296) 0 1820 1140513 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1844_1155561 : tree 4294967296 true (leaf 4294967296) 0 1844 1155561 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1850_1159323 : tree 4294967296 true (leaf 4294967296) 0 1850 1159323 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1868_1170609 : tree 4294967296 true (leaf 4294967296) 0 1868 1170609 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1874_1174371 : tree 4294967296 true (leaf 4294967296) 0 1874 1174371 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1890_1184403 : tree 4294967296 true (leaf 4294967296) 0 1890 1184403 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1892_1185657 : tree 4294967296 true (leaf 4294967296) 0 1892 1185657 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1908_1195689 : tree 4294967296 true (leaf 4294967296) 0 1908 1195689 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1914_1199451 : tree 4294967296 true (leaf 4294967296) 0 1914 1199451 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1922_1204467 : tree 4294967296 true (leaf 4294967296) 0 1922 1204467 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1932_1210737 : tree 4294967296 true (leaf 4294967296) 0 1932 1210737 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1962_1229547 : tree 4294967296 true (leaf 4294967296) 0 1962 1229547 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1980_1240833 : tree 4294967296 true (leaf 4294967296) 0 1980 1240833 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1988_1245849 : tree 4294967296 true (leaf 4294967296) 0 1988 1245849 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1994_1249611 : tree 4294967296 true (leaf 4294967296) 0 1994 1249611 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2004_1255881 : tree 4294967296 true (leaf 4294967296) 0 2004 1255881 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2012_1260897 : tree 4294967296 true (leaf 4294967296) 0 2012 1260897 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2018_1264659 : tree 4294967296 true (leaf 4294967296) 0 2018 1264659 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2028_1270929 : tree 4294967296 true (leaf 4294967296) 0 2028 1270929 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2034_1274691 : tree 4294967296 true (leaf 4294967296) 0 2034 1274691 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2060_1290993 : tree 4294967296 true (leaf 4294967296) 0 2060 1290993 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2082_1304787 : tree 4294967296 true (leaf 4294967296) 0 2082 1304787 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2084_1306041 : tree 4294967296 true (leaf 4294967296) 0 2084 1306041 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2090_1309803 : tree 4294967296 true (leaf 4294967296) 0 2090 1309803 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2100_1316073 : tree 4294967296 true (leaf 4294967296) 0 2100 1316073 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2114_1324851 : tree 4294967296 true (leaf 4294967296) 0 2114 1324851 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2130_1334883 : tree 4294967296 true (leaf 4294967296) 0 2130 1334883 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2132_1336137 : tree 4294967296 true (leaf 4294967296) 0 2132 1336137 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2138_1339899 : tree 4294967296 true (leaf 4294967296) 0 2138 1339899 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2148_1346169 : tree 4294967296 true (leaf 4294967296) 0 2148 1346169 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2154_1349931 : tree 4294967296 true (leaf 4294967296) 0 2154 1349931 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2162_1354947 : tree 4294967296 true (leaf 4294967296) 0 2162 1354947 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2180_1366233 : tree 4294967296 true (leaf 4294967296) 0 2180 1366233 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2202_1380027 : tree 4294967296 true (leaf 4294967296) 0 2202 1380027 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2204_1381281 : tree 4294967296 true (leaf 4294967296) 0 2204 1381281 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2210_1385043 : tree 4294967296 true (leaf 4294967296) 0 2210 1385043 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2228_1396329 : tree 4294967296 true (leaf 4294967296) 0 2228 1396329 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2244_1406361 : tree 4294967296 true (leaf 4294967296) 0 2244 1406361 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2252_1411377 : tree 4294967296 true (leaf 4294967296) 0 2252 1411377 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2258_1415139 : tree 4294967296 true (leaf 4294967296) 0 2258 1415139 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2268_1421409 : tree 4294967296 true (leaf 4294967296) 0 2268 1421409 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2274_1425171 : tree 4294967296 true (leaf 4294967296) 0 2274 1425171 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2282_1430187 : tree 4294967296 true (leaf 4294967296) 0 2282 1430187 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2292_1436457 : tree 4294967296 true (leaf 4294967296) 0 2292 1436457 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2298_1440219 : tree 4294967296 true (leaf 4294967296) 0 2298 1440219 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2324_1456521 : tree 4294967296 true (leaf 4294967296) 0 2324 1456521 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2330_1460283 : tree 4294967296 true (leaf 4294967296) 0 2330 1460283 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2340_1466553 : tree 4294967296 true (leaf 4294967296) 0 2340 1466553 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2348_1471569 : tree 4294967296 true (leaf 4294967296) 0 2348 1471569 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2364_1481601 : tree 4294967296 true (leaf 4294967296) 0 2364 1481601 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2370_1485363 : tree 4294967296 true (leaf 4294967296) 0 2370 1485363 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2372_1486617 : tree 4294967296 true (leaf 4294967296) 0 2372 1486617 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2378_1490379 : tree 4294967296 true (leaf 4294967296) 0 2378 1490379 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2394_1500411 : tree 4294967296 true (leaf 4294967296) 0 2394 1500411 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2412_1511697 : tree 4294967296 true (leaf 4294967296) 0 2412 1511697 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2418_1515459 : tree 4294967296 true (leaf 4294967296) 0 2418 1515459 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2420_1516713 : tree 4294967296 true (leaf 4294967296) 0 2420 1516713 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2442_1530507 : tree 4294967296 true (leaf 4294967296) 0 2442 1530507 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2450_1535523 : tree 4294967296 true (leaf 4294967296) 0 2450 1535523 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2460_1541793 : tree 4294967296 true (leaf 4294967296) 0 2460 1541793 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2468_1546809 : tree 4294967296 true (leaf 4294967296) 0 2468 1546809 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2474_1550571 : tree 4294967296 true (leaf 4294967296) 0 2474 1550571 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2490_1560603 : tree 4294967296 true (leaf 4294967296) 0 2490 1560603 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2492_1561857 : tree 4294967296 true (leaf 4294967296) 0 2492 1561857 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2508_1571889 : tree 4294967296 true (leaf 4294967296) 0 2508 1571889 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2522_1580667 : tree 4294967296 true (leaf 4294967296) 0 2522 1580667 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2532_1586937 : tree 4294967296 true (leaf 4294967296) 0 2532 1586937 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2538_1590699 : tree 4294967296 true (leaf 4294967296) 0 2538 1590699 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2540_1591953 : tree 4294967296 true (leaf 4294967296) 0 2540 1591953 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2580_1617033 : tree 4294967296 true (leaf 4294967296) 0 2580 1617033 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2594_1625811 : tree 4294967296 true (leaf 4294967296) 0 2594 1625811 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2604_1632081 : tree 4294967296 true (leaf 4294967296) 0 2604 1632081 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2610_1635843 : tree 4294967296 true (leaf 4294967296) 0 2610 1635843 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2618_1640859 : tree 4294967296 true (leaf 4294967296) 0 2618 1640859 = true := by
  decide +kernel

def Children_1_0_1_20_627 : List Nat := [41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419, 433, 443, 449, 457, 467, 491, 499, 521, 523, 529, 547, 563, 569, 571, 577, 587, 593, 601, 617, 619, 641, 643, 659, 667, 673, 683, 691, 697, 713, 731, 739, 761, 769, 779, 787, 809, 811, 817, 827, 841, 851, 857, 859, 881, 883, 899, 907, 929, 937, 947, 953, 961, 971, 977, 1003, 1009, 1019, 1033, 1049, 1051, 1073, 1081, 1091, 1097, 1121, 1123, 1129, 1139, 1147, 1153, 1163, 1171, 1187, 1193, 1201, 1217, 1219, 1241, 1249, 1259, 1273, 1283, 1289, 1291, 1297, 1307, 1321, 1361, 1363, 1369, 1387, 1403, 1409, 1411, 1427, 1433, 1451, 1457, 1459, 1481, 1483, 1489, 1499, 1513, 1523, 1531, 1537, 1553, 1571, 1577, 1579, 1601, 1609, 1619, 1627, 1633, 1643, 1649, 1657, 1667, 1681, 1691, 1697, 1699, 1721, 1723, 1739, 1747, 1753, 1763, 1769, 1777, 1787, 1801, 1811, 1817, 1819, 1843, 1849, 1867, 1873, 1889, 1891, 1907, 1913, 1921, 1931, 1961, 1979, 1987, 1993, 2003, 2011, 2017, 2027, 2033, 2059, 2081, 2083, 2089, 2099, 2113, 2129, 2131, 2137, 2147, 2153, 2161, 2179, 2201, 2203, 2209, 2227, 2243, 2251, 2257, 2267, 2273, 2281, 2291, 2297, 2323, 2329, 2339, 2347, 2363, 2369, 2371, 2377, 2393, 2411, 2417, 2419, 2441, 2449, 2459, 2467, 2473, 2489, 2491, 2507, 2521, 2531, 2537, 2539, 2579, 2593, 2603, 2609, 2617]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_20_627 : tree 4294967296 true (leaf 4294967296) 1 20 627 = true := by
  exact tree_of_records 4294967296 true 0 1 20 627 Children_1_0_1_20_627
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 0 627 41 true (ps := List.drop 1 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_42_25707
      (all_cons_of_child 4294967296 0 627 43 true (ps := List.drop 2 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_44_26961
      (all_cons_of_child 4294967296 0 627 59 true (ps := List.drop 3 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_60_36993
      (all_cons_of_child 4294967296 0 627 67 true (ps := List.drop 4 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_68_42009
      (all_cons_of_child 4294967296 0 627 73 true (ps := List.drop 5 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_74_45771
      (all_cons_of_child 4294967296 0 627 83 true (ps := List.drop 6 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_84_52041
      (all_cons_of_child 4294967296 0 627 89 true (ps := List.drop 7 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_90_55803
      (all_cons_of_child 4294967296 0 627 97 true (ps := List.drop 8 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_98_60819
      (all_cons_of_child 4294967296 0 627 107 true (ps := List.drop 9 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_108_67089
      (all_cons_of_child 4294967296 0 627 113 true (ps := List.drop 10 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_114_70851
      (all_cons_of_child 4294967296 0 627 131 true (ps := List.drop 11 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_132_82137
      (all_cons_of_child 4294967296 0 627 137 true (ps := List.drop 12 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_138_85899
      (all_cons_of_child 4294967296 0 627 139 true (ps := List.drop 13 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_140_87153
      (all_cons_of_child 4294967296 0 627 163 true (ps := List.drop 14 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_164_102201
      (all_cons_of_child 4294967296 0 627 179 true (ps := List.drop 15 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_180_112233
      (all_cons_of_child 4294967296 0 627 193 true (ps := List.drop 16 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_194_121011
      (all_cons_of_child 4294967296 0 627 211 true (ps := List.drop 17 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_212_132297
      (all_cons_of_child 4294967296 0 627 227 true (ps := List.drop 18 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_228_142329
      (all_cons_of_child 4294967296 0 627 233 true (ps := List.drop 19 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_234_146091
      (all_cons_of_child 4294967296 0 627 241 true (ps := List.drop 20 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_242_151107
      (all_cons_of_child 4294967296 0 627 251 true (ps := List.drop 21 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_252_157377
      (all_cons_of_child 4294967296 0 627 257 true (ps := List.drop 22 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_258_161139
      (all_cons_of_child 4294967296 0 627 281 true (ps := List.drop 23 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_282_176187
      (all_cons_of_child 4294967296 0 627 283 true (ps := List.drop 24 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_284_177441
      (all_cons_of_child 4294967296 0 627 289 true (ps := List.drop 25 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_290_181203
      (all_cons_of_child 4294967296 0 627 307 true (ps := List.drop 26 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_308_192489
      (all_cons_of_child 4294967296 0 627 313 true (ps := List.drop 27 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_314_196251
      (all_cons_of_child 4294967296 0 627 323 true (ps := List.drop 28 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_324_202521
      (all_cons_of_child 4294967296 0 627 331 true (ps := List.drop 29 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_332_207537
      (all_cons_of_child 4294967296 0 627 337 true (ps := List.drop 30 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_338_211299
      (all_cons_of_child 4294967296 0 627 347 true (ps := List.drop 31 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_348_217569
      (all_cons_of_child 4294967296 0 627 353 true (ps := List.drop 32 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_354_221331
      (all_cons_of_child 4294967296 0 627 361 true (ps := List.drop 33 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_362_226347
      (all_cons_of_child 4294967296 0 627 379 true (ps := List.drop 34 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_380_237633
      (all_cons_of_child 4294967296 0 627 401 true (ps := List.drop 35 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_402_251427
      (all_cons_of_child 4294967296 0 627 409 true (ps := List.drop 36 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_410_256443
      (all_cons_of_child 4294967296 0 627 419 true (ps := List.drop 37 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_420_262713
      (all_cons_of_child 4294967296 0 627 433 true (ps := List.drop 38 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_434_271491
      (all_cons_of_child 4294967296 0 627 443 true (ps := List.drop 39 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_444_277761
      (all_cons_of_child 4294967296 0 627 449 true (ps := List.drop 40 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_450_281523
      (all_cons_of_child 4294967296 0 627 457 true (ps := List.drop 41 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_458_286539
      (all_cons_of_child 4294967296 0 627 467 true (ps := List.drop 42 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_468_292809
      (all_cons_of_child 4294967296 0 627 491 true (ps := List.drop 43 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_492_307857
      (all_cons_of_child 4294967296 0 627 499 true (ps := List.drop 44 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_500_312873
      (all_cons_of_child 4294967296 0 627 521 true (ps := List.drop 45 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_522_326667
      (all_cons_of_child 4294967296 0 627 523 true (ps := List.drop 46 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_524_327921
      (all_cons_of_child 4294967296 0 627 529 true (ps := List.drop 47 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_530_331683
      (all_cons_of_child 4294967296 0 627 547 true (ps := List.drop 48 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_548_342969
      (all_cons_of_child 4294967296 0 627 563 true (ps := List.drop 49 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_564_353001
      (all_cons_of_child 4294967296 0 627 569 true (ps := List.drop 50 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_570_356763
      (all_cons_of_child 4294967296 0 627 571 true (ps := List.drop 51 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_572_358017
      (all_cons_of_child 4294967296 0 627 577 true (ps := List.drop 52 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_578_361779
      (all_cons_of_child 4294967296 0 627 587 true (ps := List.drop 53 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_588_368049
      (all_cons_of_child 4294967296 0 627 593 true (ps := List.drop 54 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_594_371811
      (all_cons_of_child 4294967296 0 627 601 true (ps := List.drop 55 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_602_376827
      (all_cons_of_child 4294967296 0 627 617 true (ps := List.drop 56 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_618_386859
      (all_cons_of_child 4294967296 0 627 619 true (ps := List.drop 57 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_620_388113
      (all_cons_of_child 4294967296 0 627 641 true (ps := List.drop 58 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_642_401907
      (all_cons_of_child 4294967296 0 627 643 true (ps := List.drop 59 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_644_403161
      (all_cons_of_child 4294967296 0 627 659 true (ps := List.drop 60 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_660_413193
      (all_cons_of_child 4294967296 0 627 667 true (ps := List.drop 61 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_668_418209
      (all_cons_of_child 4294967296 0 627 673 true (ps := List.drop 62 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_674_421971
      (all_cons_of_child 4294967296 0 627 683 true (ps := List.drop 63 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_684_428241
      (all_cons_of_child 4294967296 0 627 691 true (ps := List.drop 64 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_692_433257
      (all_cons_of_child 4294967296 0 627 697 true (ps := List.drop 65 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_698_437019
      (all_cons_of_child 4294967296 0 627 713 true (ps := List.drop 66 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_714_447051
      (all_cons_of_child 4294967296 0 627 731 true (ps := List.drop 67 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_732_458337
      (all_cons_of_child 4294967296 0 627 739 true (ps := List.drop 68 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_740_463353
      (all_cons_of_child 4294967296 0 627 761 true (ps := List.drop 69 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_762_477147
      (all_cons_of_child 4294967296 0 627 769 true (ps := List.drop 70 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_770_482163
      (all_cons_of_child 4294967296 0 627 779 true (ps := List.drop 71 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_780_488433
      (all_cons_of_child 4294967296 0 627 787 true (ps := List.drop 72 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_788_493449
      (all_cons_of_child 4294967296 0 627 809 true (ps := List.drop 73 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_810_507243
      (all_cons_of_child 4294967296 0 627 811 true (ps := List.drop 74 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_812_508497
      (all_cons_of_child 4294967296 0 627 817 true (ps := List.drop 75 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_818_512259
      (all_cons_of_child 4294967296 0 627 827 true (ps := List.drop 76 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_828_518529
      (all_cons_of_child 4294967296 0 627 841 true (ps := List.drop 77 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_842_527307
      (all_cons_of_child 4294967296 0 627 851 true (ps := List.drop 78 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_852_533577
      (all_cons_of_child 4294967296 0 627 857 true (ps := List.drop 79 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_858_537339
      (all_cons_of_child 4294967296 0 627 859 true (ps := List.drop 80 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_860_538593
      (all_cons_of_child 4294967296 0 627 881 true (ps := List.drop 81 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_882_552387
      (all_cons_of_child 4294967296 0 627 883 true (ps := List.drop 82 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_884_553641
      (all_cons_of_child 4294967296 0 627 899 true (ps := List.drop 83 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_900_563673
      (all_cons_of_child 4294967296 0 627 907 true (ps := List.drop 84 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_908_568689
      (all_cons_of_child 4294967296 0 627 929 true (ps := List.drop 85 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_930_582483
      (all_cons_of_child 4294967296 0 627 937 true (ps := List.drop 86 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_938_587499
      (all_cons_of_child 4294967296 0 627 947 true (ps := List.drop 87 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_948_593769
      (all_cons_of_child 4294967296 0 627 953 true (ps := List.drop 88 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_954_597531
      (all_cons_of_child 4294967296 0 627 961 true (ps := List.drop 89 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_962_602547
      (all_cons_of_child 4294967296 0 627 971 true (ps := List.drop 90 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_972_608817
      (all_cons_of_child 4294967296 0 627 977 true (ps := List.drop 91 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_978_612579
      (all_cons_of_child 4294967296 0 627 1003 true (ps := List.drop 92 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1004_628881
      (all_cons_of_child 4294967296 0 627 1009 true (ps := List.drop 93 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1010_632643
      (all_cons_of_child 4294967296 0 627 1019 true (ps := List.drop 94 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1020_638913
      (all_cons_of_child 4294967296 0 627 1033 true (ps := List.drop 95 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1034_647691
      (all_cons_of_child 4294967296 0 627 1049 true (ps := List.drop 96 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1050_657723
      (all_cons_of_child 4294967296 0 627 1051 true (ps := List.drop 97 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1052_658977
      (all_cons_of_child 4294967296 0 627 1073 true (ps := List.drop 98 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1074_672771
      (all_cons_of_child 4294967296 0 627 1081 true (ps := List.drop 99 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1082_677787
      (all_cons_of_child 4294967296 0 627 1091 true (ps := List.drop 100 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1092_684057
      (all_cons_of_child 4294967296 0 627 1097 true (ps := List.drop 101 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1098_687819
      (all_cons_of_child 4294967296 0 627 1121 true (ps := List.drop 102 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1122_702867
      (all_cons_of_child 4294967296 0 627 1123 true (ps := List.drop 103 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1124_704121
      (all_cons_of_child 4294967296 0 627 1129 true (ps := List.drop 104 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1130_707883
      (all_cons_of_child 4294967296 0 627 1139 true (ps := List.drop 105 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1140_714153
      (all_cons_of_child 4294967296 0 627 1147 true (ps := List.drop 106 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1148_719169
      (all_cons_of_child 4294967296 0 627 1153 true (ps := List.drop 107 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1154_722931
      (all_cons_of_child 4294967296 0 627 1163 true (ps := List.drop 108 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1164_729201
      (all_cons_of_child 4294967296 0 627 1171 true (ps := List.drop 109 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1172_734217
      (all_cons_of_child 4294967296 0 627 1187 true (ps := List.drop 110 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1188_744249
      (all_cons_of_child 4294967296 0 627 1193 true (ps := List.drop 111 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1194_748011
      (all_cons_of_child 4294967296 0 627 1201 true (ps := List.drop 112 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1202_753027
      (all_cons_of_child 4294967296 0 627 1217 true (ps := List.drop 113 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1218_763059
      (all_cons_of_child 4294967296 0 627 1219 true (ps := List.drop 114 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1220_764313
      (all_cons_of_child 4294967296 0 627 1241 true (ps := List.drop 115 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1242_778107
      (all_cons_of_child 4294967296 0 627 1249 true (ps := List.drop 116 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1250_783123
      (all_cons_of_child 4294967296 0 627 1259 true (ps := List.drop 117 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1260_789393
      (all_cons_of_child 4294967296 0 627 1273 true (ps := List.drop 118 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1274_798171
      (all_cons_of_child 4294967296 0 627 1283 true (ps := List.drop 119 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1284_804441
      (all_cons_of_child 4294967296 0 627 1289 true (ps := List.drop 120 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1290_808203
      (all_cons_of_child 4294967296 0 627 1291 true (ps := List.drop 121 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1292_809457
      (all_cons_of_child 4294967296 0 627 1297 true (ps := List.drop 122 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1298_813219
      (all_cons_of_child 4294967296 0 627 1307 true (ps := List.drop 123 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1308_819489
      (all_cons_of_child 4294967296 0 627 1321 true (ps := List.drop 124 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1322_828267
      (all_cons_of_child 4294967296 0 627 1361 true (ps := List.drop 125 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1362_853347
      (all_cons_of_child 4294967296 0 627 1363 true (ps := List.drop 126 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1364_854601
      (all_cons_of_child 4294967296 0 627 1369 true (ps := List.drop 127 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1370_858363
      (all_cons_of_child 4294967296 0 627 1387 true (ps := List.drop 128 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1388_869649
      (all_cons_of_child 4294967296 0 627 1403 true (ps := List.drop 129 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1404_879681
      (all_cons_of_child 4294967296 0 627 1409 true (ps := List.drop 130 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1410_883443
      (all_cons_of_child 4294967296 0 627 1411 true (ps := List.drop 131 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1412_884697
      (all_cons_of_child 4294967296 0 627 1427 true (ps := List.drop 132 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1428_894729
      (all_cons_of_child 4294967296 0 627 1433 true (ps := List.drop 133 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1434_898491
      (all_cons_of_child 4294967296 0 627 1451 true (ps := List.drop 134 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1452_909777
      (all_cons_of_child 4294967296 0 627 1457 true (ps := List.drop 135 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1458_913539
      (all_cons_of_child 4294967296 0 627 1459 true (ps := List.drop 136 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1460_914793
      (all_cons_of_child 4294967296 0 627 1481 true (ps := List.drop 137 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1482_928587
      (all_cons_of_child 4294967296 0 627 1483 true (ps := List.drop 138 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1484_929841
      (all_cons_of_child 4294967296 0 627 1489 true (ps := List.drop 139 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1490_933603
      (all_cons_of_child 4294967296 0 627 1499 true (ps := List.drop 140 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1500_939873
      (all_cons_of_child 4294967296 0 627 1513 true (ps := List.drop 141 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1514_948651
      (all_cons_of_child 4294967296 0 627 1523 true (ps := List.drop 142 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1524_954921
      (all_cons_of_child 4294967296 0 627 1531 true (ps := List.drop 143 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1532_959937
      (all_cons_of_child 4294967296 0 627 1537 true (ps := List.drop 144 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1538_963699
      (all_cons_of_child 4294967296 0 627 1553 true (ps := List.drop 145 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1554_973731
      (all_cons_of_child 4294967296 0 627 1571 true (ps := List.drop 146 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1572_985017
      (all_cons_of_child 4294967296 0 627 1577 true (ps := List.drop 147 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1578_988779
      (all_cons_of_child 4294967296 0 627 1579 true (ps := List.drop 148 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1580_990033
      (all_cons_of_child 4294967296 0 627 1601 true (ps := List.drop 149 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1602_1003827
      (all_cons_of_child 4294967296 0 627 1609 true (ps := List.drop 150 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1610_1008843
      (all_cons_of_child 4294967296 0 627 1619 true (ps := List.drop 151 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1620_1015113
      (all_cons_of_child 4294967296 0 627 1627 true (ps := List.drop 152 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1628_1020129
      (all_cons_of_child 4294967296 0 627 1633 true (ps := List.drop 153 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1634_1023891
      (all_cons_of_child 4294967296 0 627 1643 true (ps := List.drop 154 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1644_1030161
      (all_cons_of_child 4294967296 0 627 1649 true (ps := List.drop 155 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1650_1033923
      (all_cons_of_child 4294967296 0 627 1657 true (ps := List.drop 156 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1658_1038939
      (all_cons_of_child 4294967296 0 627 1667 true (ps := List.drop 157 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1668_1045209
      (all_cons_of_child 4294967296 0 627 1681 true (ps := List.drop 158 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1682_1053987
      (all_cons_of_child 4294967296 0 627 1691 true (ps := List.drop 159 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1692_1060257
      (all_cons_of_child 4294967296 0 627 1697 true (ps := List.drop 160 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1698_1064019
      (all_cons_of_child 4294967296 0 627 1699 true (ps := List.drop 161 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1700_1065273
      (all_cons_of_child 4294967296 0 627 1721 true (ps := List.drop 162 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1722_1079067
      (all_cons_of_child 4294967296 0 627 1723 true (ps := List.drop 163 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1724_1080321
      (all_cons_of_child 4294967296 0 627 1739 true (ps := List.drop 164 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1740_1090353
      (all_cons_of_child 4294967296 0 627 1747 true (ps := List.drop 165 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1748_1095369
      (all_cons_of_child 4294967296 0 627 1753 true (ps := List.drop 166 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1754_1099131
      (all_cons_of_child 4294967296 0 627 1763 true (ps := List.drop 167 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1764_1105401
      (all_cons_of_child 4294967296 0 627 1769 true (ps := List.drop 168 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1770_1109163
      (all_cons_of_child 4294967296 0 627 1777 true (ps := List.drop 169 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1778_1114179
      (all_cons_of_child 4294967296 0 627 1787 true (ps := List.drop 170 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1788_1120449
      (all_cons_of_child 4294967296 0 627 1801 true (ps := List.drop 171 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1802_1129227
      (all_cons_of_child 4294967296 0 627 1811 true (ps := List.drop 172 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1812_1135497
      (all_cons_of_child 4294967296 0 627 1817 true (ps := List.drop 173 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1818_1139259
      (all_cons_of_child 4294967296 0 627 1819 true (ps := List.drop 174 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1820_1140513
      (all_cons_of_child 4294967296 0 627 1843 true (ps := List.drop 175 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1844_1155561
      (all_cons_of_child 4294967296 0 627 1849 true (ps := List.drop 176 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1850_1159323
      (all_cons_of_child 4294967296 0 627 1867 true (ps := List.drop 177 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1868_1170609
      (all_cons_of_child 4294967296 0 627 1873 true (ps := List.drop 178 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1874_1174371
      (all_cons_of_child 4294967296 0 627 1889 true (ps := List.drop 179 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1890_1184403
      (all_cons_of_child 4294967296 0 627 1891 true (ps := List.drop 180 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1892_1185657
      (all_cons_of_child 4294967296 0 627 1907 true (ps := List.drop 181 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1908_1195689
      (all_cons_of_child 4294967296 0 627 1913 true (ps := List.drop 182 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1914_1199451
      (all_cons_of_child 4294967296 0 627 1921 true (ps := List.drop 183 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1922_1204467
      (all_cons_of_child 4294967296 0 627 1931 true (ps := List.drop 184 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1932_1210737
      (all_cons_of_child 4294967296 0 627 1961 true (ps := List.drop 185 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1962_1229547
      (all_cons_of_child 4294967296 0 627 1979 true (ps := List.drop 186 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1980_1240833
      (all_cons_of_child 4294967296 0 627 1987 true (ps := List.drop 187 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1988_1245849
      (all_cons_of_child 4294967296 0 627 1993 true (ps := List.drop 188 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_1994_1249611
      (all_cons_of_child 4294967296 0 627 2003 true (ps := List.drop 189 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2004_1255881
      (all_cons_of_child 4294967296 0 627 2011 true (ps := List.drop 190 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2012_1260897
      (all_cons_of_child 4294967296 0 627 2017 true (ps := List.drop 191 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2018_1264659
      (all_cons_of_child 4294967296 0 627 2027 true (ps := List.drop 192 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2028_1270929
      (all_cons_of_child 4294967296 0 627 2033 true (ps := List.drop 193 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2034_1274691
      (all_cons_of_child 4294967296 0 627 2059 true (ps := List.drop 194 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2060_1290993
      (all_cons_of_child 4294967296 0 627 2081 true (ps := List.drop 195 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2082_1304787
      (all_cons_of_child 4294967296 0 627 2083 true (ps := List.drop 196 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2084_1306041
      (all_cons_of_child 4294967296 0 627 2089 true (ps := List.drop 197 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2090_1309803
      (all_cons_of_child 4294967296 0 627 2099 true (ps := List.drop 198 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2100_1316073
      (all_cons_of_child 4294967296 0 627 2113 true (ps := List.drop 199 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2114_1324851
      (all_cons_of_child 4294967296 0 627 2129 true (ps := List.drop 200 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2130_1334883
      (all_cons_of_child 4294967296 0 627 2131 true (ps := List.drop 201 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2132_1336137
      (all_cons_of_child 4294967296 0 627 2137 true (ps := List.drop 202 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2138_1339899
      (all_cons_of_child 4294967296 0 627 2147 true (ps := List.drop 203 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2148_1346169
      (all_cons_of_child 4294967296 0 627 2153 true (ps := List.drop 204 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2154_1349931
      (all_cons_of_child 4294967296 0 627 2161 true (ps := List.drop 205 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2162_1354947
      (all_cons_of_child 4294967296 0 627 2179 true (ps := List.drop 206 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2180_1366233
      (all_cons_of_child 4294967296 0 627 2201 true (ps := List.drop 207 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2202_1380027
      (all_cons_of_child 4294967296 0 627 2203 true (ps := List.drop 208 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2204_1381281
      (all_cons_of_child 4294967296 0 627 2209 true (ps := List.drop 209 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2210_1385043
      (all_cons_of_child 4294967296 0 627 2227 true (ps := List.drop 210 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2228_1396329
      (all_cons_of_child 4294967296 0 627 2243 true (ps := List.drop 211 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2244_1406361
      (all_cons_of_child 4294967296 0 627 2251 true (ps := List.drop 212 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2252_1411377
      (all_cons_of_child 4294967296 0 627 2257 true (ps := List.drop 213 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2258_1415139
      (all_cons_of_child 4294967296 0 627 2267 true (ps := List.drop 214 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2268_1421409
      (all_cons_of_child 4294967296 0 627 2273 true (ps := List.drop 215 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2274_1425171
      (all_cons_of_child 4294967296 0 627 2281 true (ps := List.drop 216 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2282_1430187
      (all_cons_of_child 4294967296 0 627 2291 true (ps := List.drop 217 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2292_1436457
      (all_cons_of_child 4294967296 0 627 2297 true (ps := List.drop 218 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2298_1440219
      (all_cons_of_child 4294967296 0 627 2323 true (ps := List.drop 219 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2324_1456521
      (all_cons_of_child 4294967296 0 627 2329 true (ps := List.drop 220 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2330_1460283
      (all_cons_of_child 4294967296 0 627 2339 true (ps := List.drop 221 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2340_1466553
      (all_cons_of_child 4294967296 0 627 2347 true (ps := List.drop 222 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2348_1471569
      (all_cons_of_child 4294967296 0 627 2363 true (ps := List.drop 223 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2364_1481601
      (all_cons_of_child 4294967296 0 627 2369 true (ps := List.drop 224 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2370_1485363
      (all_cons_of_child 4294967296 0 627 2371 true (ps := List.drop 225 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2372_1486617
      (all_cons_of_child 4294967296 0 627 2377 true (ps := List.drop 226 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2378_1490379
      (all_cons_of_child 4294967296 0 627 2393 true (ps := List.drop 227 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2394_1500411
      (all_cons_of_child 4294967296 0 627 2411 true (ps := List.drop 228 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2412_1511697
      (all_cons_of_child 4294967296 0 627 2417 true (ps := List.drop 229 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2418_1515459
      (all_cons_of_child 4294967296 0 627 2419 true (ps := List.drop 230 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2420_1516713
      (all_cons_of_child 4294967296 0 627 2441 true (ps := List.drop 231 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2442_1530507
      (all_cons_of_child 4294967296 0 627 2449 true (ps := List.drop 232 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2450_1535523
      (all_cons_of_child 4294967296 0 627 2459 true (ps := List.drop 233 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2460_1541793
      (all_cons_of_child 4294967296 0 627 2467 true (ps := List.drop 234 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2468_1546809
      (all_cons_of_child 4294967296 0 627 2473 true (ps := List.drop 235 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2474_1550571
      (all_cons_of_child 4294967296 0 627 2489 true (ps := List.drop 236 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2490_1560603
      (all_cons_of_child 4294967296 0 627 2491 true (ps := List.drop 237 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2492_1561857
      (all_cons_of_child 4294967296 0 627 2507 true (ps := List.drop 238 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2508_1571889
      (all_cons_of_child 4294967296 0 627 2521 true (ps := List.drop 239 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2522_1580667
      (all_cons_of_child 4294967296 0 627 2531 true (ps := List.drop 240 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2532_1586937
      (all_cons_of_child 4294967296 0 627 2537 true (ps := List.drop 241 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2538_1590699
      (all_cons_of_child 4294967296 0 627 2539 true (ps := List.drop 242 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2540_1591953
      (all_cons_of_child 4294967296 0 627 2579 true (ps := List.drop 243 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2580_1617033
      (all_cons_of_child 4294967296 0 627 2593 true (ps := List.drop 244 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2594_1625811
      (all_cons_of_child 4294967296 0 627 2603 true (ps := List.drop 245 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2604_1632081
      (all_cons_of_child 4294967296 0 627 2609 true (ps := List.drop 246 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2610_1635843
      (all_cons_of_child 4294967296 0 627 2617 true (ps := List.drop 247 Children_1_0_1_20_627) (by decide) TreeCert_1_0_0_2618_1640859
      rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_42_1353 : tree 4294967296 true (leaf 4294967296) 1 42 1353 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_44_1419 : tree 4294967296 true (leaf 4294967296) 1 44 1419 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_60_1947 : tree 4294967296 true (leaf 4294967296) 1 60 1947 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_68_2211 : tree 4294967296 true (leaf 4294967296) 1 68 2211 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_74_2409 : tree 4294967296 true (leaf 4294967296) 1 74 2409 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_84_2739 : tree 4294967296 true (leaf 4294967296) 1 84 2739 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_90_2937 : tree 4294967296 true (leaf 4294967296) 1 90 2937 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_98_3201 : tree 4294967296 true (leaf 4294967296) 1 98 3201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_108_3531 : tree 4294967296 true (leaf 4294967296) 1 108 3531 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_114_3729 : tree 4294967296 true (leaf 4294967296) 1 114 3729 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_132_4323 : tree 4294967296 true (leaf 4294967296) 1 132 4323 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_138_4521 : tree 4294967296 true (leaf 4294967296) 1 138 4521 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_140_4587 : tree 4294967296 true (leaf 4294967296) 1 140 4587 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_164_5379 : tree 4294967296 true (leaf 4294967296) 1 164 5379 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_180_5907 : tree 4294967296 true (leaf 4294967296) 1 180 5907 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_194_6369 : tree 4294967296 true (leaf 4294967296) 1 194 6369 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_212_6963 : tree 4294967296 true (leaf 4294967296) 1 212 6963 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_228_7491 : tree 4294967296 true (leaf 4294967296) 1 228 7491 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_234_7689 : tree 4294967296 true (leaf 4294967296) 1 234 7689 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_242_7953 : tree 4294967296 true (leaf 4294967296) 1 242 7953 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_252_8283 : tree 4294967296 true (leaf 4294967296) 1 252 8283 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_258_8481 : tree 4294967296 true (leaf 4294967296) 1 258 8481 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_282_9273 : tree 4294967296 true (leaf 4294967296) 1 282 9273 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_284_9339 : tree 4294967296 true (leaf 4294967296) 1 284 9339 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_290_9537 : tree 4294967296 true (leaf 4294967296) 1 290 9537 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_308_10131 : tree 4294967296 true (leaf 4294967296) 1 308 10131 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_314_10329 : tree 4294967296 true (leaf 4294967296) 1 314 10329 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_324_10659 : tree 4294967296 true (leaf 4294967296) 1 324 10659 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_332_10923 : tree 4294967296 true (leaf 4294967296) 1 332 10923 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_338_11121 : tree 4294967296 true (leaf 4294967296) 1 338 11121 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_348_11451 : tree 4294967296 true (leaf 4294967296) 1 348 11451 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_354_11649 : tree 4294967296 true (leaf 4294967296) 1 354 11649 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_362_11913 : tree 4294967296 true (leaf 4294967296) 1 362 11913 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_380_12507 : tree 4294967296 true (leaf 4294967296) 1 380 12507 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_402_13233 : tree 4294967296 true (leaf 4294967296) 1 402 13233 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_410_13497 : tree 4294967296 true (leaf 4294967296) 1 410 13497 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_420_13827 : tree 4294967296 true (leaf 4294967296) 1 420 13827 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_434_14289 : tree 4294967296 true (leaf 4294967296) 1 434 14289 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_444_14619 : tree 4294967296 true (leaf 4294967296) 1 444 14619 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_450_14817 : tree 4294967296 true (leaf 4294967296) 1 450 14817 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_458_15081 : tree 4294967296 true (leaf 4294967296) 1 458 15081 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_468_15411 : tree 4294967296 true (leaf 4294967296) 1 468 15411 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_492_16203 : tree 4294967296 true (leaf 4294967296) 1 492 16203 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_500_16467 : tree 4294967296 true (leaf 4294967296) 1 500 16467 = true := by
  decide +kernel

def Children_1_0_2_12_33 : List Nat := [17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419, 433, 443, 449, 457, 467, 491, 499]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_12_33 : tree 4294967296 true (leaf 4294967296) 2 12 33 = true := by
  exact tree_of_records 4294967296 true 1 2 12 33 Children_1_0_2_12_33
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 1 33 17 true (ps := List.drop 1 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_18_561
      (all_cons_of_child 4294967296 1 33 19 true (ps := List.drop 2 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_20_627
      (all_cons_of_child 4294967296 1 33 41 true (ps := List.drop 3 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_42_1353
      (all_cons_of_child 4294967296 1 33 43 true (ps := List.drop 4 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_44_1419
      (all_cons_of_child 4294967296 1 33 59 true (ps := List.drop 5 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_60_1947
      (all_cons_of_child 4294967296 1 33 67 true (ps := List.drop 6 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_68_2211
      (all_cons_of_child 4294967296 1 33 73 true (ps := List.drop 7 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_74_2409
      (all_cons_of_child 4294967296 1 33 83 true (ps := List.drop 8 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_84_2739
      (all_cons_of_child 4294967296 1 33 89 true (ps := List.drop 9 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_90_2937
      (all_cons_of_child 4294967296 1 33 97 true (ps := List.drop 10 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_98_3201
      (all_cons_of_child 4294967296 1 33 107 true (ps := List.drop 11 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_108_3531
      (all_cons_of_child 4294967296 1 33 113 true (ps := List.drop 12 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_114_3729
      (all_cons_of_child 4294967296 1 33 131 true (ps := List.drop 13 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_132_4323
      (all_cons_of_child 4294967296 1 33 137 true (ps := List.drop 14 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_138_4521
      (all_cons_of_child 4294967296 1 33 139 true (ps := List.drop 15 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_140_4587
      (all_cons_of_child 4294967296 1 33 163 true (ps := List.drop 16 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_164_5379
      (all_cons_of_child 4294967296 1 33 179 true (ps := List.drop 17 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_180_5907
      (all_cons_of_child 4294967296 1 33 193 true (ps := List.drop 18 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_194_6369
      (all_cons_of_child 4294967296 1 33 211 true (ps := List.drop 19 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_212_6963
      (all_cons_of_child 4294967296 1 33 227 true (ps := List.drop 20 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_228_7491
      (all_cons_of_child 4294967296 1 33 233 true (ps := List.drop 21 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_234_7689
      (all_cons_of_child 4294967296 1 33 241 true (ps := List.drop 22 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_242_7953
      (all_cons_of_child 4294967296 1 33 251 true (ps := List.drop 23 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_252_8283
      (all_cons_of_child 4294967296 1 33 257 true (ps := List.drop 24 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_258_8481
      (all_cons_of_child 4294967296 1 33 281 true (ps := List.drop 25 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_282_9273
      (all_cons_of_child 4294967296 1 33 283 true (ps := List.drop 26 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_284_9339
      (all_cons_of_child 4294967296 1 33 289 true (ps := List.drop 27 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_290_9537
      (all_cons_of_child 4294967296 1 33 307 true (ps := List.drop 28 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_308_10131
      (all_cons_of_child 4294967296 1 33 313 true (ps := List.drop 29 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_314_10329
      (all_cons_of_child 4294967296 1 33 323 true (ps := List.drop 30 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_324_10659
      (all_cons_of_child 4294967296 1 33 331 true (ps := List.drop 31 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_332_10923
      (all_cons_of_child 4294967296 1 33 337 true (ps := List.drop 32 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_338_11121
      (all_cons_of_child 4294967296 1 33 347 true (ps := List.drop 33 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_348_11451
      (all_cons_of_child 4294967296 1 33 353 true (ps := List.drop 34 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_354_11649
      (all_cons_of_child 4294967296 1 33 361 true (ps := List.drop 35 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_362_11913
      (all_cons_of_child 4294967296 1 33 379 true (ps := List.drop 36 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_380_12507
      (all_cons_of_child 4294967296 1 33 401 true (ps := List.drop 37 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_402_13233
      (all_cons_of_child 4294967296 1 33 409 true (ps := List.drop 38 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_410_13497
      (all_cons_of_child 4294967296 1 33 419 true (ps := List.drop 39 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_420_13827
      (all_cons_of_child 4294967296 1 33 433 true (ps := List.drop 40 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_434_14289
      (all_cons_of_child 4294967296 1 33 443 true (ps := List.drop 41 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_444_14619
      (all_cons_of_child 4294967296 1 33 449 true (ps := List.drop 42 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_450_14817
      (all_cons_of_child 4294967296 1 33 457 true (ps := List.drop 43 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_458_15081
      (all_cons_of_child 4294967296 1 33 467 true (ps := List.drop 44 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_468_15411
      (all_cons_of_child 4294967296 1 33 491 true (ps := List.drop 45 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_492_16203
      (all_cons_of_child 4294967296 1 33 499 true (ps := List.drop 46 Children_1_0_2_12_33) (by decide) TreeCert_1_0_1_500_16467
      rfl))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_20_969 : tree 4294967296 true (leaf 4294967296) 1 20 969 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_42_2091 : tree 4294967296 true (leaf 4294967296) 1 42 2091 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_44_2193 : tree 4294967296 true (leaf 4294967296) 1 44 2193 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_60_3009 : tree 4294967296 true (leaf 4294967296) 1 60 3009 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_68_3417 : tree 4294967296 true (leaf 4294967296) 1 68 3417 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_74_3723 : tree 4294967296 true (leaf 4294967296) 1 74 3723 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_84_4233 : tree 4294967296 true (leaf 4294967296) 1 84 4233 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_90_4539 : tree 4294967296 true (leaf 4294967296) 1 90 4539 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_98_4947 : tree 4294967296 true (leaf 4294967296) 1 98 4947 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_108_5457 : tree 4294967296 true (leaf 4294967296) 1 108 5457 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_114_5763 : tree 4294967296 true (leaf 4294967296) 1 114 5763 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_132_6681 : tree 4294967296 true (leaf 4294967296) 1 132 6681 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_138_6987 : tree 4294967296 true (leaf 4294967296) 1 138 6987 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_140_7089 : tree 4294967296 true (leaf 4294967296) 1 140 7089 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_164_8313 : tree 4294967296 true (leaf 4294967296) 1 164 8313 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_180_9129 : tree 4294967296 true (leaf 4294967296) 1 180 9129 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_194_9843 : tree 4294967296 true (leaf 4294967296) 1 194 9843 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_212_10761 : tree 4294967296 true (leaf 4294967296) 1 212 10761 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_228_11577 : tree 4294967296 true (leaf 4294967296) 1 228 11577 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_234_11883 : tree 4294967296 true (leaf 4294967296) 1 234 11883 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_242_12291 : tree 4294967296 true (leaf 4294967296) 1 242 12291 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_252_12801 : tree 4294967296 true (leaf 4294967296) 1 252 12801 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_258_13107 : tree 4294967296 true (leaf 4294967296) 1 258 13107 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_282_14331 : tree 4294967296 true (leaf 4294967296) 1 282 14331 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_284_14433 : tree 4294967296 true (leaf 4294967296) 1 284 14433 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_290_14739 : tree 4294967296 true (leaf 4294967296) 1 290 14739 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_308_15657 : tree 4294967296 true (leaf 4294967296) 1 308 15657 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_314_15963 : tree 4294967296 true (leaf 4294967296) 1 314 15963 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_324_16473 : tree 4294967296 true (leaf 4294967296) 1 324 16473 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_332_16881 : tree 4294967296 true (leaf 4294967296) 1 332 16881 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_338_17187 : tree 4294967296 true (leaf 4294967296) 1 338 17187 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_348_17697 : tree 4294967296 true (leaf 4294967296) 1 348 17697 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_354_18003 : tree 4294967296 true (leaf 4294967296) 1 354 18003 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_362_18411 : tree 4294967296 true (leaf 4294967296) 1 362 18411 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_380_19329 : tree 4294967296 true (leaf 4294967296) 1 380 19329 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_402_20451 : tree 4294967296 true (leaf 4294967296) 1 402 20451 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_410_20859 : tree 4294967296 true (leaf 4294967296) 1 410 20859 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_420_21369 : tree 4294967296 true (leaf 4294967296) 1 420 21369 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_434_22083 : tree 4294967296 true (leaf 4294967296) 1 434 22083 = true := by
  decide +kernel

def Children_1_0_2_18_51 : List Nat := [19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419, 433]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_18_51 : tree 4294967296 true (leaf 4294967296) 2 18 51 = true := by
  exact tree_of_records 4294967296 true 1 2 18 51 Children_1_0_2_18_51
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 1 51 19 true (ps := List.drop 1 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_20_969
      (all_cons_of_child 4294967296 1 51 41 true (ps := List.drop 2 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_42_2091
      (all_cons_of_child 4294967296 1 51 43 true (ps := List.drop 3 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_44_2193
      (all_cons_of_child 4294967296 1 51 59 true (ps := List.drop 4 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_60_3009
      (all_cons_of_child 4294967296 1 51 67 true (ps := List.drop 5 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_68_3417
      (all_cons_of_child 4294967296 1 51 73 true (ps := List.drop 6 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_74_3723
      (all_cons_of_child 4294967296 1 51 83 true (ps := List.drop 7 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_84_4233
      (all_cons_of_child 4294967296 1 51 89 true (ps := List.drop 8 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_90_4539
      (all_cons_of_child 4294967296 1 51 97 true (ps := List.drop 9 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_98_4947
      (all_cons_of_child 4294967296 1 51 107 true (ps := List.drop 10 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_108_5457
      (all_cons_of_child 4294967296 1 51 113 true (ps := List.drop 11 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_114_5763
      (all_cons_of_child 4294967296 1 51 131 true (ps := List.drop 12 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_132_6681
      (all_cons_of_child 4294967296 1 51 137 true (ps := List.drop 13 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_138_6987
      (all_cons_of_child 4294967296 1 51 139 true (ps := List.drop 14 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_140_7089
      (all_cons_of_child 4294967296 1 51 163 true (ps := List.drop 15 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_164_8313
      (all_cons_of_child 4294967296 1 51 179 true (ps := List.drop 16 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_180_9129
      (all_cons_of_child 4294967296 1 51 193 true (ps := List.drop 17 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_194_9843
      (all_cons_of_child 4294967296 1 51 211 true (ps := List.drop 18 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_212_10761
      (all_cons_of_child 4294967296 1 51 227 true (ps := List.drop 19 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_228_11577
      (all_cons_of_child 4294967296 1 51 233 true (ps := List.drop 20 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_234_11883
      (all_cons_of_child 4294967296 1 51 241 true (ps := List.drop 21 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_242_12291
      (all_cons_of_child 4294967296 1 51 251 true (ps := List.drop 22 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_252_12801
      (all_cons_of_child 4294967296 1 51 257 true (ps := List.drop 23 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_258_13107
      (all_cons_of_child 4294967296 1 51 281 true (ps := List.drop 24 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_282_14331
      (all_cons_of_child 4294967296 1 51 283 true (ps := List.drop 25 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_284_14433
      (all_cons_of_child 4294967296 1 51 289 true (ps := List.drop 26 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_290_14739
      (all_cons_of_child 4294967296 1 51 307 true (ps := List.drop 27 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_308_15657
      (all_cons_of_child 4294967296 1 51 313 true (ps := List.drop 28 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_314_15963
      (all_cons_of_child 4294967296 1 51 323 true (ps := List.drop 29 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_324_16473
      (all_cons_of_child 4294967296 1 51 331 true (ps := List.drop 30 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_332_16881
      (all_cons_of_child 4294967296 1 51 337 true (ps := List.drop 31 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_338_17187
      (all_cons_of_child 4294967296 1 51 347 true (ps := List.drop 32 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_348_17697
      (all_cons_of_child 4294967296 1 51 353 true (ps := List.drop 33 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_354_18003
      (all_cons_of_child 4294967296 1 51 361 true (ps := List.drop 34 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_362_18411
      (all_cons_of_child 4294967296 1 51 379 true (ps := List.drop 35 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_380_19329
      (all_cons_of_child 4294967296 1 51 401 true (ps := List.drop 36 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_402_20451
      (all_cons_of_child 4294967296 1 51 409 true (ps := List.drop 37 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_410_20859
      (all_cons_of_child 4294967296 1 51 419 true (ps := List.drop 38 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_420_21369
      (all_cons_of_child 4294967296 1 51 433 true (ps := List.drop 39 Children_1_0_2_18_51) (by decide) TreeCert_1_0_1_434_22083
      rfl)))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_42_2337 : tree 4294967296 true (leaf 4294967296) 1 42 2337 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_44_2451 : tree 4294967296 true (leaf 4294967296) 1 44 2451 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_60_3363 : tree 4294967296 true (leaf 4294967296) 1 60 3363 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_68_3819 : tree 4294967296 true (leaf 4294967296) 1 68 3819 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_74_4161 : tree 4294967296 true (leaf 4294967296) 1 74 4161 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_84_4731 : tree 4294967296 true (leaf 4294967296) 1 84 4731 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_90_5073 : tree 4294967296 true (leaf 4294967296) 1 90 5073 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_98_5529 : tree 4294967296 true (leaf 4294967296) 1 98 5529 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_108_6099 : tree 4294967296 true (leaf 4294967296) 1 108 6099 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_114_6441 : tree 4294967296 true (leaf 4294967296) 1 114 6441 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_132_7467 : tree 4294967296 true (leaf 4294967296) 1 132 7467 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_138_7809 : tree 4294967296 true (leaf 4294967296) 1 138 7809 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_140_7923 : tree 4294967296 true (leaf 4294967296) 1 140 7923 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_164_9291 : tree 4294967296 true (leaf 4294967296) 1 164 9291 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_180_10203 : tree 4294967296 true (leaf 4294967296) 1 180 10203 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_194_11001 : tree 4294967296 true (leaf 4294967296) 1 194 11001 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_212_12027 : tree 4294967296 true (leaf 4294967296) 1 212 12027 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_228_12939 : tree 4294967296 true (leaf 4294967296) 1 228 12939 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_234_13281 : tree 4294967296 true (leaf 4294967296) 1 234 13281 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_242_13737 : tree 4294967296 true (leaf 4294967296) 1 242 13737 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_252_14307 : tree 4294967296 true (leaf 4294967296) 1 252 14307 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_258_14649 : tree 4294967296 true (leaf 4294967296) 1 258 14649 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_282_16017 : tree 4294967296 true (leaf 4294967296) 1 282 16017 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_284_16131 : tree 4294967296 true (leaf 4294967296) 1 284 16131 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_290_16473 : tree 4294967296 true (leaf 4294967296) 1 290 16473 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_308_17499 : tree 4294967296 true (leaf 4294967296) 1 308 17499 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_314_17841 : tree 4294967296 true (leaf 4294967296) 1 314 17841 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_324_18411 : tree 4294967296 true (leaf 4294967296) 1 324 18411 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_332_18867 : tree 4294967296 true (leaf 4294967296) 1 332 18867 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_338_19209 : tree 4294967296 true (leaf 4294967296) 1 338 19209 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_348_19779 : tree 4294967296 true (leaf 4294967296) 1 348 19779 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_354_20121 : tree 4294967296 true (leaf 4294967296) 1 354 20121 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_362_20577 : tree 4294967296 true (leaf 4294967296) 1 362 20577 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_380_21603 : tree 4294967296 true (leaf 4294967296) 1 380 21603 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_402_22857 : tree 4294967296 true (leaf 4294967296) 1 402 22857 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_410_23313 : tree 4294967296 true (leaf 4294967296) 1 410 23313 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_420_23883 : tree 4294967296 true (leaf 4294967296) 1 420 23883 = true := by
  decide +kernel

def Children_1_0_2_20_57 : List Nat := [41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_20_57 : tree 4294967296 true (leaf 4294967296) 2 20 57 = true := by
  exact tree_of_records 4294967296 true 1 2 20 57 Children_1_0_2_20_57
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 1 57 41 true (ps := List.drop 1 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_42_2337
      (all_cons_of_child 4294967296 1 57 43 true (ps := List.drop 2 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_44_2451
      (all_cons_of_child 4294967296 1 57 59 true (ps := List.drop 3 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_60_3363
      (all_cons_of_child 4294967296 1 57 67 true (ps := List.drop 4 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_68_3819
      (all_cons_of_child 4294967296 1 57 73 true (ps := List.drop 5 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_74_4161
      (all_cons_of_child 4294967296 1 57 83 true (ps := List.drop 6 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_84_4731
      (all_cons_of_child 4294967296 1 57 89 true (ps := List.drop 7 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_90_5073
      (all_cons_of_child 4294967296 1 57 97 true (ps := List.drop 8 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_98_5529
      (all_cons_of_child 4294967296 1 57 107 true (ps := List.drop 9 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_108_6099
      (all_cons_of_child 4294967296 1 57 113 true (ps := List.drop 10 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_114_6441
      (all_cons_of_child 4294967296 1 57 131 true (ps := List.drop 11 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_132_7467
      (all_cons_of_child 4294967296 1 57 137 true (ps := List.drop 12 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_138_7809
      (all_cons_of_child 4294967296 1 57 139 true (ps := List.drop 13 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_140_7923
      (all_cons_of_child 4294967296 1 57 163 true (ps := List.drop 14 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_164_9291
      (all_cons_of_child 4294967296 1 57 179 true (ps := List.drop 15 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_180_10203
      (all_cons_of_child 4294967296 1 57 193 true (ps := List.drop 16 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_194_11001
      (all_cons_of_child 4294967296 1 57 211 true (ps := List.drop 17 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_212_12027
      (all_cons_of_child 4294967296 1 57 227 true (ps := List.drop 18 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_228_12939
      (all_cons_of_child 4294967296 1 57 233 true (ps := List.drop 19 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_234_13281
      (all_cons_of_child 4294967296 1 57 241 true (ps := List.drop 20 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_242_13737
      (all_cons_of_child 4294967296 1 57 251 true (ps := List.drop 21 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_252_14307
      (all_cons_of_child 4294967296 1 57 257 true (ps := List.drop 22 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_258_14649
      (all_cons_of_child 4294967296 1 57 281 true (ps := List.drop 23 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_282_16017
      (all_cons_of_child 4294967296 1 57 283 true (ps := List.drop 24 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_284_16131
      (all_cons_of_child 4294967296 1 57 289 true (ps := List.drop 25 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_290_16473
      (all_cons_of_child 4294967296 1 57 307 true (ps := List.drop 26 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_308_17499
      (all_cons_of_child 4294967296 1 57 313 true (ps := List.drop 27 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_314_17841
      (all_cons_of_child 4294967296 1 57 323 true (ps := List.drop 28 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_324_18411
      (all_cons_of_child 4294967296 1 57 331 true (ps := List.drop 29 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_332_18867
      (all_cons_of_child 4294967296 1 57 337 true (ps := List.drop 30 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_338_19209
      (all_cons_of_child 4294967296 1 57 347 true (ps := List.drop 31 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_348_19779
      (all_cons_of_child 4294967296 1 57 353 true (ps := List.drop 32 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_354_20121
      (all_cons_of_child 4294967296 1 57 361 true (ps := List.drop 33 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_362_20577
      (all_cons_of_child 4294967296 1 57 379 true (ps := List.drop 34 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_380_21603
      (all_cons_of_child 4294967296 1 57 401 true (ps := List.drop 35 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_402_22857
      (all_cons_of_child 4294967296 1 57 409 true (ps := List.drop 36 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_410_23313
      (all_cons_of_child 4294967296 1 57 419 true (ps := List.drop 37 Children_1_0_2_20_57) (by decide) TreeCert_1_0_1_420_23883
      rfl)))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_42_123 : tree 4294967296 true (leaf 4294967296) 2 42 123 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_44_129 : tree 4294967296 true (leaf 4294967296) 2 44 129 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_60_177 : tree 4294967296 true (leaf 4294967296) 2 60 177 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_68_201 : tree 4294967296 true (leaf 4294967296) 2 68 201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_74_219 : tree 4294967296 true (leaf 4294967296) 2 74 219 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_84_249 : tree 4294967296 true (leaf 4294967296) 2 84 249 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_90_267 : tree 4294967296 true (leaf 4294967296) 2 90 267 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_98_291 : tree 4294967296 true (leaf 4294967296) 2 98 291 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_108_321 : tree 4294967296 true (leaf 4294967296) 2 108 321 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_114_339 : tree 4294967296 true (leaf 4294967296) 2 114 339 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_132_393 : tree 4294967296 true (leaf 4294967296) 2 132 393 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_138_411 : tree 4294967296 true (leaf 4294967296) 2 138 411 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_140_417 : tree 4294967296 true (leaf 4294967296) 2 140 417 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_164_489 : tree 4294967296 true (leaf 4294967296) 2 164 489 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_180_537 : tree 4294967296 true (leaf 4294967296) 2 180 537 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_194_579 : tree 4294967296 true (leaf 4294967296) 2 194 579 = true := by
  decide +kernel

def Children_1_0_3_4_3 : List Nat := [11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_4_3 : tree 4294967296 true (leaf 4294967296) 3 4 3 = true := by
  exact tree_of_records 4294967296 true 2 3 4 3 Children_1_0_3_4_3
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 2 3 11 true (ps := List.drop 1 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_12_33
      (all_cons_of_child 4294967296 2 3 17 true (ps := List.drop 2 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_18_51
      (all_cons_of_child 4294967296 2 3 19 true (ps := List.drop 3 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_20_57
      (all_cons_of_child 4294967296 2 3 41 true (ps := List.drop 4 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_42_123
      (all_cons_of_child 4294967296 2 3 43 true (ps := List.drop 5 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_44_129
      (all_cons_of_child 4294967296 2 3 59 true (ps := List.drop 6 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_60_177
      (all_cons_of_child 4294967296 2 3 67 true (ps := List.drop 7 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_68_201
      (all_cons_of_child 4294967296 2 3 73 true (ps := List.drop 8 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_74_219
      (all_cons_of_child 4294967296 2 3 83 true (ps := List.drop 9 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_84_249
      (all_cons_of_child 4294967296 2 3 89 true (ps := List.drop 10 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_90_267
      (all_cons_of_child 4294967296 2 3 97 true (ps := List.drop 11 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_98_291
      (all_cons_of_child 4294967296 2 3 107 true (ps := List.drop 12 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_108_321
      (all_cons_of_child 4294967296 2 3 113 true (ps := List.drop 13 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_114_339
      (all_cons_of_child 4294967296 2 3 131 true (ps := List.drop 14 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_132_393
      (all_cons_of_child 4294967296 2 3 137 true (ps := List.drop 15 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_138_411
      (all_cons_of_child 4294967296 2 3 139 true (ps := List.drop 16 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_140_417
      (all_cons_of_child 4294967296 2 3 163 true (ps := List.drop 17 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_164_489
      (all_cons_of_child 4294967296 2 3 179 true (ps := List.drop 18 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_180_537
      (all_cons_of_child 4294967296 2 3 193 true (ps := List.drop 19 Children_1_0_3_4_3) (by decide) TreeCert_1_0_2_194_579
      rfl)))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_12_11 : tree 4294967296 true (leaf 4294967296) 3 12 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_18_17 : tree 4294967296 true (leaf 4294967296) 3 18 17 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_20_19 : tree 4294967296 true (leaf 4294967296) 3 20 19 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_42_41 : tree 4294967296 true (leaf 4294967296) 3 42 41 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_44_43 : tree 4294967296 true (leaf 4294967296) 3 44 43 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_60_59 : tree 4294967296 true (leaf 4294967296) 3 60 59 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_68_67 : tree 4294967296 true (leaf 4294967296) 3 68 67 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_74_73 : tree 4294967296 true (leaf 4294967296) 3 74 73 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_84_83 : tree 4294967296 true (leaf 4294967296) 3 84 83 = true := by
  decide +kernel

def Children_1_0_4_0_1 : List Nat := [3, 11, 17, 19, 41, 43, 59, 67, 73, 83]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_4_0_1 : tree 4294967296 true (leaf 4294967296) 4 0 1 = true := by
  exact tree_of_records 4294967296 true 3 4 0 1 Children_1_0_4_0_1
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 3 1 3 true (ps := List.drop 1 Children_1_0_4_0_1) (by decide) TreeCert_1_0_3_4_3
      (all_cons_of_child 4294967296 3 1 11 true (ps := List.drop 2 Children_1_0_4_0_1) (by decide) TreeCert_1_0_3_12_11
      (all_cons_of_child 4294967296 3 1 17 true (ps := List.drop 3 Children_1_0_4_0_1) (by decide) TreeCert_1_0_3_18_17
      (all_cons_of_child 4294967296 3 1 19 true (ps := List.drop 4 Children_1_0_4_0_1) (by decide) TreeCert_1_0_3_20_19
      (all_cons_of_child 4294967296 3 1 41 true (ps := List.drop 5 Children_1_0_4_0_1) (by decide) TreeCert_1_0_3_42_41
      (all_cons_of_child 4294967296 3 1 43 true (ps := List.drop 6 Children_1_0_4_0_1) (by decide) TreeCert_1_0_3_44_43
      (all_cons_of_child 4294967296 3 1 59 true (ps := List.drop 7 Children_1_0_4_0_1) (by decide) TreeCert_1_0_3_60_59
      (all_cons_of_child 4294967296 3 1 67 true (ps := List.drop 8 Children_1_0_4_0_1) (by decide) TreeCert_1_0_3_68_67
      (all_cons_of_child 4294967296 3 1 73 true (ps := List.drop 9 Children_1_0_4_0_1) (by decide) TreeCert_1_0_3_74_73
      (all_cons_of_child 4294967296 3 1 83 true (ps := List.drop 10 Children_1_0_4_0_1) (by decide) TreeCert_1_0_3_84_83
      rfl))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_1_5_0_1 : tree 17179869184 false (leaf 17179869184) 5 0 1 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_18_561 : tree 17179869184 true (leaf 17179869184) 2 18 561 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_20_627 : tree 17179869184 true (leaf 17179869184) 2 20 627 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_42_1353 : tree 17179869184 true (leaf 17179869184) 2 42 1353 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_44_1419 : tree 17179869184 true (leaf 17179869184) 2 44 1419 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_60_1947 : tree 17179869184 true (leaf 17179869184) 2 60 1947 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_68_2211 : tree 17179869184 true (leaf 17179869184) 2 68 2211 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_74_2409 : tree 17179869184 true (leaf 17179869184) 2 74 2409 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_84_2739 : tree 17179869184 true (leaf 17179869184) 2 84 2739 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_90_2937 : tree 17179869184 true (leaf 17179869184) 2 90 2937 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_98_3201 : tree 17179869184 true (leaf 17179869184) 2 98 3201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_108_3531 : tree 17179869184 true (leaf 17179869184) 2 108 3531 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_114_3729 : tree 17179869184 true (leaf 17179869184) 2 114 3729 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_132_4323 : tree 17179869184 true (leaf 17179869184) 2 132 4323 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_138_4521 : tree 17179869184 true (leaf 17179869184) 2 138 4521 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_140_4587 : tree 17179869184 true (leaf 17179869184) 2 140 4587 = true := by
  decide +kernel

def Children_1_1_3_12_33 : List Nat := [17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_12_33 : tree 17179869184 true (leaf 17179869184) 3 12 33 = true := by
  exact tree_of_records 17179869184 true 2 3 12 33 Children_1_1_3_12_33
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 17179869184 2 33 17 true (ps := List.drop 1 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_18_561
      (all_cons_of_child 17179869184 2 33 19 true (ps := List.drop 2 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_20_627
      (all_cons_of_child 17179869184 2 33 41 true (ps := List.drop 3 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_42_1353
      (all_cons_of_child 17179869184 2 33 43 true (ps := List.drop 4 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_44_1419
      (all_cons_of_child 17179869184 2 33 59 true (ps := List.drop 5 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_60_1947
      (all_cons_of_child 17179869184 2 33 67 true (ps := List.drop 6 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_68_2211
      (all_cons_of_child 17179869184 2 33 73 true (ps := List.drop 7 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_74_2409
      (all_cons_of_child 17179869184 2 33 83 true (ps := List.drop 8 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_84_2739
      (all_cons_of_child 17179869184 2 33 89 true (ps := List.drop 9 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_90_2937
      (all_cons_of_child 17179869184 2 33 97 true (ps := List.drop 10 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_98_3201
      (all_cons_of_child 17179869184 2 33 107 true (ps := List.drop 11 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_108_3531
      (all_cons_of_child 17179869184 2 33 113 true (ps := List.drop 12 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_114_3729
      (all_cons_of_child 17179869184 2 33 131 true (ps := List.drop 13 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_132_4323
      (all_cons_of_child 17179869184 2 33 137 true (ps := List.drop 14 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_138_4521
      (all_cons_of_child 17179869184 2 33 139 true (ps := List.drop 15 Children_1_1_3_12_33) (by decide) TreeCert_1_1_2_140_4587
      rfl)))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_18_51 : tree 17179869184 true (leaf 17179869184) 3 18 51 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_20_57 : tree 17179869184 true (leaf 17179869184) 3 20 57 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_42_123 : tree 17179869184 true (leaf 17179869184) 3 42 123 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_44_129 : tree 17179869184 true (leaf 17179869184) 3 44 129 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_60_177 : tree 17179869184 true (leaf 17179869184) 3 60 177 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_68_201 : tree 17179869184 true (leaf 17179869184) 3 68 201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_74_219 : tree 17179869184 true (leaf 17179869184) 3 74 219 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_84_249 : tree 17179869184 true (leaf 17179869184) 3 84 249 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_90_267 : tree 17179869184 true (leaf 17179869184) 3 90 267 = true := by
  decide +kernel

def Children_1_1_4_4_3 : List Nat := [11, 17, 19, 41, 43, 59, 67, 73, 83, 89]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_4_4_3 : tree 17179869184 true (leaf 17179869184) 4 4 3 = true := by
  exact tree_of_records 17179869184 true 3 4 4 3 Children_1_1_4_4_3
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 17179869184 3 3 11 true (ps := List.drop 1 Children_1_1_4_4_3) (by decide) TreeCert_1_1_3_12_33
      (all_cons_of_child 17179869184 3 3 17 true (ps := List.drop 2 Children_1_1_4_4_3) (by decide) TreeCert_1_1_3_18_51
      (all_cons_of_child 17179869184 3 3 19 true (ps := List.drop 3 Children_1_1_4_4_3) (by decide) TreeCert_1_1_3_20_57
      (all_cons_of_child 17179869184 3 3 41 true (ps := List.drop 4 Children_1_1_4_4_3) (by decide) TreeCert_1_1_3_42_123
      (all_cons_of_child 17179869184 3 3 43 true (ps := List.drop 5 Children_1_1_4_4_3) (by decide) TreeCert_1_1_3_44_129
      (all_cons_of_child 17179869184 3 3 59 true (ps := List.drop 6 Children_1_1_4_4_3) (by decide) TreeCert_1_1_3_60_177
      (all_cons_of_child 17179869184 3 3 67 true (ps := List.drop 7 Children_1_1_4_4_3) (by decide) TreeCert_1_1_3_68_201
      (all_cons_of_child 17179869184 3 3 73 true (ps := List.drop 8 Children_1_1_4_4_3) (by decide) TreeCert_1_1_3_74_219
      (all_cons_of_child 17179869184 3 3 83 true (ps := List.drop 9 Children_1_1_4_4_3) (by decide) TreeCert_1_1_3_84_249
      (all_cons_of_child 17179869184 3 3 89 true (ps := List.drop 10 Children_1_1_4_4_3) (by decide) TreeCert_1_1_3_90_267
      rfl))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_4_12_11 : tree 17179869184 true (leaf 17179869184) 4 12 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_4_18_17 : tree 17179869184 true (leaf 17179869184) 4 18 17 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_4_20_19 : tree 17179869184 true (leaf 17179869184) 4 20 19 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_4_42_41 : tree 17179869184 true (leaf 17179869184) 4 42 41 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_4_44_43 : tree 17179869184 true (leaf 17179869184) 4 44 43 = true := by
  decide +kernel

def Children_1_1_5_0_1 : List Nat := [3, 11, 17, 19, 41, 43]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_5_0_1 : tree 17179869184 true (leaf 17179869184) 5 0 1 = true := by
  exact tree_of_records 17179869184 true 4 5 0 1 Children_1_1_5_0_1
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 17179869184 4 1 3 true (ps := List.drop 1 Children_1_1_5_0_1) (by decide) TreeCert_1_1_4_4_3
      (all_cons_of_child 17179869184 4 1 11 true (ps := List.drop 2 Children_1_1_5_0_1) (by decide) TreeCert_1_1_4_12_11
      (all_cons_of_child 17179869184 4 1 17 true (ps := List.drop 3 Children_1_1_5_0_1) (by decide) TreeCert_1_1_4_18_17
      (all_cons_of_child 17179869184 4 1 19 true (ps := List.drop 4 Children_1_1_5_0_1) (by decide) TreeCert_1_1_4_20_19
      (all_cons_of_child 17179869184 4 1 41 true (ps := List.drop 5 Children_1_1_5_0_1) (by decide) TreeCert_1_1_4_42_41
      (all_cons_of_child 17179869184 4 1 43 true (ps := List.drop 6 Children_1_1_5_0_1) (by decide) TreeCert_1_1_4_44_43
      rfl))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_2_6_0_1 : tree 68719476736 false (leaf 68719476736) 6 0 1 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_2_6_0_1 : tree 68719476736 true (leaf 68719476736) 6 0 1 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_3_7_0_1 : tree 549755813888 false (leaf 549755813888) 7 0 1 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_3_7_0_1 : tree 549755813888 true (leaf 549755813888) 7 0 1 = true := by
  decide +kernel

abbrev complete_tree_checks : TreeChecks := by
  intro f ⟨j,hj⟩
  cases j with
  | zero =>
    cases f with
    | false => exact pass_of_record false _ 4294967296 4 rfl rfl TreeCert_0_0_4_0_1
    | true => exact pass_of_record true _ 4294967296 4 rfl rfl TreeCert_1_0_4_0_1
  | succ j =>
    cases j with
    | zero =>
      cases f with
      | false => exact pass_of_record false _ 17179869184 5 rfl rfl TreeCert_0_1_5_0_1
      | true => exact pass_of_record true _ 17179869184 5 rfl rfl TreeCert_1_1_5_0_1
    | succ j =>
      cases j with
      | zero =>
        cases f with
        | false => exact pass_of_record false _ 68719476736 6 rfl rfl TreeCert_0_2_6_0_1
        | true => exact pass_of_record true _ 68719476736 6 rfl rfl TreeCert_1_2_6_0_1
      | succ j =>
        cases j with
        | zero =>
          cases f with
          | false => exact pass_of_record false _ 549755813888 7 rfl rfl TreeCert_0_3_7_0_1
          | true => exact pass_of_record true _ 549755813888 7 rfl rfl TreeCert_1_3_7_0_1
        | succ j =>
          omega

end A004432FactorSieve

/-! The rank-four lift and two algebraic lemmas are reproduced from the checked
checkpoint so this file only needs the designated import. -/

namespace A004432ShortVectors

open MeasureTheory Module
open scoped ENNReal

abbrev Coordinates := EuclideanSpace ℝ (Fin 4)

/-- The rank-four Minkowski bound needed for quaternion lattices of index p². -/
abbrev exists_short_vector (p : ℕ) (hp : 0 < p)
    (L : Submodule ℤ Coordinates) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L = (p : ℝ) ^ 2) :
    ∃ v : L, v ≠ 0 ∧ ‖(v : Coordinates)‖ ^ 2 < 2 * (p : ℝ) := by
  let b := Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hfund := ZLattice.isAddFundamentalDomain b (volume : Measure Coordinates)
  change IsAddFundamentalDomain L F volume at hfund
  have hFfinite : volume F ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hF : volume F = ENNReal.ofReal ((p : ℝ) ^ 2) := by
    rw [← hc, ZLattice.covolume_eq_measure_fundamentalDomain L volume hfund,
      measureReal_def, ENNReal.ofReal_toReal hFfinite]
  let r := Real.sqrt (2 * (p : ℝ))
  let B := Metric.ball (0 : Coordinates) r
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = 2 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hvol : volume F * 2 ^ finrank ℝ Coordinates < volume B := by
    have hf : finrank ℝ Coordinates = 4 := by simp [Coordinates]
    have hball := InnerProductSpace.volume_ball_of_dim_even (k := 2) (by omega :
      finrank ℝ Coordinates = 2 * 2) (0 : Coordinates) r
    change volume B = _ at hball
    rw [hF, hball, hf, ← ENNReal.ofReal_pow hr]
    have h16 : (2 : ℝ≥0∞) ^ 4 = ENNReal.ofReal 16 := by norm_num
    rw [h16, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    have hpi : 8 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hnum := mul_lt_mul_of_pos_right hpi (sq_pos_of_pos hpr)
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hrsq]
    norm_num
    nlinarith
  have hsymm : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    simpa [B, Metric.mem_ball, dist_zero_right] using hx
  have : Countable ↥L.toAddSubgroup := by
    change Countable ↥L
    exact b.repr.injective.countable
  obtain ⟨v, hv, hnorm⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := L.toAddSubgroup) hfund hsymm (convex_ball _ _) hvol
  have hnorm' : ‖(v : Coordinates)‖ < r := by
    simpa only [B, Metric.mem_ball, dist_zero_right] using hnorm
  refine ⟨v, hv, ?_⟩
  rw [← hrsq]
  exact pow_lt_pow_left₀ hnorm' (norm_nonneg _) (by decide)

/-- If squared norms in the lattice are integral multiples of p, the short
vector has squared norm exactly p. -/
abbrev exists_vector_of_squared_norm (p : ℕ) (hp : 0 < p)
    (L : Submodule ℤ Coordinates) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L = (p : ℝ) ^ 2)
    (hdiv : ∀ v : L, ∃ k : ℤ, ‖(v : Coordinates)‖ ^ 2 = (p : ℝ) * (k : ℝ)) :
    ∃ v : L, ‖(v : Coordinates)‖ ^ 2 = (p : ℝ) := by
  obtain ⟨v, hv, hlt⟩ := exists_short_vector p hp L hc
  obtain ⟨k, hk⟩ := hdiv v
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hv' : (v : Coordinates) ≠ 0 := fun h => hv (Subtype.ext h)
  have hpos : 0 < ‖(v : Coordinates)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv')
  rw [hk] at hpos hlt
  have hkpos : (0 : ℝ) < (k : ℝ) := pos_of_mul_pos_right hpos hp'.le
  have hklt : (k : ℝ) < 2 := by
    rw [mul_comm (2 : ℝ)] at hlt
    exact (mul_lt_mul_iff_right₀ hp').mp hlt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hkpos
  have hk2 : k < (2 : ℤ) := by exact_mod_cast hklt
  have hki : k = 1 := by omega
  exact ⟨v, by simpa [hki] using hk⟩

end A004432ShortVectors

open Module Matrix MeasureTheory

namespace A004432Congruence

/-- Rows generate all integer vectors with first two coordinates congruent
to A s + B t and B s - A t for the last two coordinates s,t. -/
private def generators (p A B : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p,0,0,0; 0,p,0,0; A,B,1,0; B,-A,0,1]

private abbrev det_generators (p A B : ℝ) :
    (generators p A B).det = p ^ 2 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_four, generators, pow_two]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ _ ) hij)

/-- A norm-p integral quaternion in the two prescribed congruence planes.
The scalar and final coordinates are determined modulo p by the middle two. -/
abbrev exists_norm_lift (p : ℕ) (hp : 0 < p) (A B : ℤ)
    (hab : (A : ZMod p)^2 + (B : ZMod p)^2 + 1 = 0) :
    ∃ r s t u : ℤ, r^2+s^2+t^2+u^2 = (p : ℤ) ∧
      (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
      (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t := by
  classical
  let M := generators (p : ℝ) (A : ℝ) (B : ℝ)
  have hd : M.det = (p : ℝ)^2 := det_generators _ _ _
  have hne : M.det ≠ 0 := by rw [hd]; positivity
  let b := basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_det_ne_zero hne)
  have hb : ⇑b = M.row := coe_basisOfPiSpaceOfLinearIndependent _
  let L := Submodule.span ℤ (Set.range b)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let LE := ZLattice.comap ℝ L e.toLinearMap
  have hcov : ZLattice.covolume LE = (p : ℝ)^2 := by
    trans ZLattice.covolume L volume
    · exact ZLattice.covolume_comap L volume volume (e := e) (PiLp.volume_preserving_ofLp _)
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZSpan.isAddFundamentalDomain b volume),
      ZSpan.volume_real_fundamentalDomain, hb]
    change |M.det| = _
    simp [hd]
  have integerCoords (v : LE) : ∃ r s t u : ℤ,
      (v : A004432ShortVectors.Coordinates) 0 = (r : ℝ) ∧
      (v : A004432ShortVectors.Coordinates) 1 = (u : ℝ) ∧
      (v : A004432ShortVectors.Coordinates) 2 = (s : ℝ) ∧
      (v : A004432ShortVectors.Coordinates) 3 = (t : ℝ) ∧
      (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
      (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t := by
    have hmem : e v.val ∈ Submodule.span ℤ (Set.range b) := v.property
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    rw [hb] at hc
    have hcoords (i : Fin 4) := congrFun hc i
    refine ⟨p*c 0 + A*c 2 + B*c 3, c 2, c 3, p*c 1 + B*c 2 - A*c 3,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hcoords 0
      simp [Fin.sum_univ_four, M, generators, Matrix.row, e] at h
      push_cast
      linarith
    · have h := hcoords 1
      simp [Fin.sum_univ_four, M, generators, Matrix.row, e] at h
      push_cast
      linarith
    · have h := hcoords 2
      simpa [Fin.sum_univ_four, M, generators, Matrix.row, e] using h.symm
    · have h := hcoords 3
      simpa [Fin.sum_univ_four, M, generators, Matrix.row, e] using h.symm
    · simp
    · simp
  have normCoords (v : LE) (r s t u : ℤ)
      (hr : (v : A004432ShortVectors.Coordinates) 0 = (r : ℝ))
      (hu : (v : A004432ShortVectors.Coordinates) 1 = (u : ℝ))
      (hs : (v : A004432ShortVectors.Coordinates) 2 = (s : ℝ))
      (ht : (v : A004432ShortVectors.Coordinates) 3 = (t : ℝ)) :
      ‖(v : A004432ShortVectors.Coordinates)‖^2 =
        ((r^2+s^2+t^2+u^2 : ℤ) : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hr, hu, hs, ht]
    push_cast
    ring
  have hdiv (v : LE) : ∃ k : ℤ, ‖(v : A004432ShortVectors.Coordinates)‖^2 =
      (p : ℝ) * (k : ℝ) := by
    obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩ := integerCoords v
    have hz : ((r^2+s^2+t^2+u^2 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [h₁, h₂]
      linear_combination ((s : ZMod p)^2+(t : ZMod p)^2)*hab
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    refine ⟨k, (normCoords v r s t u hr hu hs ht).trans ?_⟩
    exact_mod_cast hk
  obtain ⟨v,hv⟩ := A004432ShortVectors.exists_vector_of_squared_norm p hp LE hcov hdiv
  obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩ := integerCoords v
  refine ⟨r,s,t,u, ?_, h₁, h₂⟩
  rw [normCoords v r s t u hr hu hs ht] at hv
  exact_mod_cast hv

end A004432Congruence

namespace OMA.S_oeis_a004432

abbrev square_mod_four (a : ℕ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  have h := Nat.mod_lt a (by decide : 0 < 4)
  have hs : a ^ 2 % 4 = (a % 4) ^ 2 % 4 := by simp [Nat.pow_mod]
  interval_cases (a % 4) <;> norm_num at * <;> omega

abbrev even_of_three_squares (a b c : ℕ)
    (h : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0) : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have ha := square_mod_four a
  have hb := square_mod_four b
  have hc := square_mod_four c
  have hm : (a ^ 2 % 4 + b ^ 2 % 4 + c ^ 2 % 4) % 4 = 0 := by simpa [Nat.add_mod] using h
  have ea : a ^ 2 % 4 = 0 := by omega
  have eb : b ^ 2 % 4 = 0 := by omega
  have ec : c ^ 2 % 4 = 0 := by omega
  have even_sq (x : ℕ) (hx : x ^ 2 % 4 = 0) : 2 ∣ x := by
    have hm2 : x ^ 2 % 2 = 0 := by omega
    have : x % 2 = 0 := by
      have ht := Nat.mod_lt x (by decide : 0 < 2)
      have hs : x ^ 2 % 2 = (x % 2) ^ 2 % 2 := by simp [Nat.pow_mod]
      interval_cases (x % 2) <;> norm_num at * <;> omega
    exact Nat.dvd_of_mod_eq_zero this
  exact ⟨even_sq a ea, even_sq b eb, even_sq c ec⟩

abbrev threeSquares_four (n : ℕ) : IsSumOfThreeSquares (4*n) ↔ IsSumOfThreeSquares n := by
  constructor
  · rintro ⟨a,b,c,h⟩
    have hv : (a^2+b^2+c^2) % 4 = 0 := by rw [← h]; omega
    obtain ⟨⟨a, rfl⟩,⟨b, rfl⟩,⟨c, rfl⟩⟩ := even_of_three_squares a b c hv
    refine ⟨a,b,c, ?_⟩
    nlinarith
  · rintro ⟨a,b,c,h⟩
    refine ⟨2*a,2*b,2*c, ?_⟩
    nlinarith

abbrev distinct_four (n : ℕ) : IsSumOfThreeDistinctNonzeroSquares (4*n) ↔ IsSumOfThreeDistinctNonzeroSquares n := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,h⟩
    have hv : (a^2+b^2+c^2) % 4 = 0 := by rw [← h]; omega
    obtain ⟨⟨a, rfl⟩,⟨b, rfl⟩,⟨c, rfl⟩⟩ := even_of_three_squares a b c hv
    refine ⟨a,b,c, by omega, by omega, by omega, ?_⟩
    nlinarith
  · rintro ⟨a,b,c,ha,hb,hc,h⟩
    refine ⟨2*a,2*b,2*c, by omega, by omega, by omega, ?_⟩
    nlinarith




set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
private abbrev finite_nonrepresentation :
    ∀ a b c : Fin 27, 0 < a.val → a.val < b.val → b.val < c.val →
      a.val ^ 2 + b.val ^ 2 + c.val ^ 2 ∉ exceptions := by
  decide +kernel

private abbrev listed_core {s : ℕ} (hs : s ∈ exceptions) :
    IsSumOfThreeSquares s ∧ ¬ IsSumOfThreeDistinctNonzeroSquares s := by
  have hbound : s ≤ 697 := by
    have h : ∀ s ∈ exceptions, s ≤ 697 := by
      intro s hs
      fin_cases hs <;> decide
    exact h s hs
  constructor
  · fin_cases hs
    all_goals first
    | exact ⟨0, 0, 1, by decide⟩
    | exact ⟨0, 1, 1, by decide⟩
    | exact ⟨1, 1, 1, by decide⟩
    | exact ⟨0, 1, 2, by decide⟩
    | exact ⟨1, 1, 2, by decide⟩
    | exact ⟨0, 0, 3, by decide⟩
    | exact ⟨0, 1, 3, by decide⟩
    | exact ⟨1, 1, 3, by decide⟩
    | exact ⟨0, 2, 3, by decide⟩
    | exact ⟨0, 1, 4, by decide⟩
    | exact ⟨0, 3, 3, by decide⟩
    | exact ⟨1, 3, 3, by decide⟩
    | exact ⟨2, 3, 3, by decide⟩
    | exact ⟨0, 0, 5, by decide⟩
    | exact ⟨1, 1, 5, by decide⟩
    | exact ⟨1, 4, 4, by decide⟩
    | exact ⟨0, 3, 5, by decide⟩
    | exact ⟨0, 1, 6, by decide⟩
    | exact ⟨3, 3, 5, by decide⟩
    | exact ⟨1, 1, 7, by decide⟩
    | exact ⟨2, 2, 7, by decide⟩
    | exact ⟨0, 3, 7, by decide⟩
    | exact ⟨3, 3, 7, by decide⟩
    | exact ⟨0, 3, 8, by decide⟩
    | exact ⟨0, 1, 9, by decide⟩
    | exact ⟨0, 2, 9, by decide⟩
    | exact ⟨0, 4, 9, by decide⟩
    | exact ⟨1, 7, 7, by decide⟩
    | exact ⟨1, 1, 10, by decide⟩
    | exact ⟨1, 1, 11, by decide⟩
    | exact ⟨0, 3, 11, by decide⟩
    | exact ⟨1, 9, 9, by decide⟩
    | exact ⟨2, 2, 13, by decide⟩
    | exact ⟨3, 3, 13, by decide⟩
    | exact ⟨0, 7, 12, by decide⟩
    | exact ⟨5, 11, 11, by decide⟩
    | exact ⟨1, 1, 25, by decide⟩
    | exact ⟨0, 11, 24, by decide⟩
  · rintro ⟨a, b, c, ha, hab, hbc, he⟩
    have hc : c < 27 := by
      by_contra! h
      have hh : 27 ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left h 2
      omega
    exact finite_nonrepresentation ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, hc⟩
      ha hab hbc (he ▸ hs)

private abbrev listed_scale (i : ℕ) {s : ℕ} (hs : s ∈ exceptions) :
    IsSumOfThreeSquares (4 ^ i * s) ∧
      ¬ IsSumOfThreeDistinctNonzeroSquares (4 ^ i * s) := by
  induction i with
  | zero => simpa using listed_core hs
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact ⟨(threeSquares_four _).mpr ih.1, mt (distinct_four _).mp ih.2⟩


end OMA.S_oeis_a004432

namespace A004432Neighbors

open OMA.S_oeis_a004432

set_option maxHeartbeats 4000000 in
/-- Convert three nonzero signed coordinates with distinct magnitudes into the
ordered natural-number representation used by the exact OEIS statement. -/
abbrev signed_to_distinct (n : ℕ) (x y z : ℤ)
    (hn : (n : ℤ) = x^2+y^2+z^2)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x.natAbs ≠ y.natAbs) (hxz : x.natAbs ≠ z.natAbs)
    (hyz : y.natAbs ≠ z.natAbs) : IsSumOfThreeDistinctNonzeroSquares n := by
  have ha : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have hb : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  have hc : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have he : n = x.natAbs^2+y.natAbs^2+z.natAbs^2 := by
    have he' : (n : ℤ) = (x.natAbs : ℤ)^2+(y.natAbs : ℤ)^2+(z.natAbs : ℤ)^2 := by
      simpa [Int.natCast_natAbs, sq_abs] using hn
    exact_mod_cast he'
  rcases lt_or_gt_of_ne hxy with hxy | hyx <;>
    rcases lt_or_gt_of_ne hxz with hxz | hzx <;>
    rcases lt_or_gt_of_ne hyz with hyz | hzy
  all_goals first
  | exact ⟨x.natAbs,y.natAbs,z.natAbs,ha,by omega,by omega,by omega⟩
  | exact ⟨x.natAbs,z.natAbs,y.natAbs,ha,by omega,by omega,by omega⟩
  | exact ⟨y.natAbs,x.natAbs,z.natAbs,hb,by omega,by omega,by omega⟩
  | exact ⟨y.natAbs,z.natAbs,x.natAbs,hb,by omega,by omega,by omega⟩
  | exact ⟨z.natAbs,x.natAbs,y.natAbs,hc,by omega,by omega,by omega⟩
  | exact ⟨z.natAbs,y.natAbs,x.natAbs,hc,by omega,by omega,by omega⟩
  | omega


section
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
/-- For a nonzero norm-zero quaternion in odd characteristic, its
conjugation action on pure quaternions is nonzero. In fact, at least one
of the three diagonal coefficients is nonzero. -/
abbrev isotropic_rotation_nonzero (r s t u : K) (h2 : (2 : K) ≠ 0)
    (hn : r^2+s^2+t^2+u^2 = 0)
    (hne : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0) :
    r^2+s^2-t^2-u^2 ≠ 0 ∨ r^2-s^2+t^2-u^2 ≠ 0 ∨
      r^2-s^2-t^2+u^2 ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨h1,h2',h3⟩ := h
  have hr2 : r^2 = 0 := by
    have he : ((2 : K)*2)*r^2 = 0 := by linear_combination hn+h1+h2'+h3
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero h2 h2)
  have hs2 : s^2 = 0 := by
    have he : (2 : K)*s^2 = 0 := by linear_combination hn+h1-2*hr2
    exact (mul_eq_zero.mp he).resolve_left h2
  have ht2 : t^2 = 0 := by
    have he : (2 : K)*t^2 = 0 := by linear_combination hn+h2'-2*hr2
    exact (mul_eq_zero.mp he).resolve_left h2
  have hu2 : u^2 = 0 := by
    have he : (2 : K)*u^2 = 0 := by linear_combination hn+h3-2*hr2
    exact (mul_eq_zero.mp he).resolve_left h2
  have hr : r=0 := (mul_self_eq_zero.mp (by simpa [pow_two] using hr2))
  have hs : s=0 := (mul_self_eq_zero.mp (by simpa [pow_two] using hs2))
  have ht : t=0 := (mul_self_eq_zero.mp (by simpa [pow_two] using ht2))
  have hu : u=0 := (mul_self_eq_zero.mp (by simpa [pow_two] using hu2))
  exact hne.elim (fun h => h hr) (fun h => h.elim (fun h => h hs)
    (fun h => h.elim (fun h => h ht) (fun h => h hu)))

end

structure Vec (R : Type*) where
  x : R
  y : R
  z : R

private abbrev Vec.extensional {R : Type*} {v w : Vec R}
    (hx : v.x = w.x) (hy : v.y = w.y) (hz : v.z = w.z) : v = w := by
  cases v
  cases w
  simp_all

set_option maxHeartbeats 4000000 in
instance {R : Type*} [Zero R] : Zero (Vec R) := ⟨⟨0,0,0⟩⟩

@[simp] private theorem zero_x {R} [Zero R] : (0 : Vec R).x = 0 := rfl
@[simp] private theorem zero_y {R} [Zero R] : (0 : Vec R).y = 0 := rfl
@[simp] private theorem zero_z {R} [Zero R] : (0 : Vec R).z = 0 := rfl

set_option maxHeartbeats 4000000 in
private def scale {R} [Mul R] (a : R) (v : Vec R) : Vec R :=
  ⟨a*v.x, a*v.y, a*v.z⟩

set_option maxHeartbeats 4000000 in
private def diff {R} [Sub R] (v w : Vec R) : Vec R :=
  ⟨v.x-w.x, v.y-w.y, v.z-w.z⟩

set_option maxHeartbeats 4000000 in
def dot {R} [CommRing R] (v w : Vec R) : R :=
  v.x*w.x + v.y*w.y + v.z*w.z

set_option maxHeartbeats 4000000 in
def lenSq {R} [CommRing R] (v : Vec R) : R := v.x^2 + v.y^2 + v.z^2

set_option maxHeartbeats 4000000 in
private def cross {R} [CommRing R] (v w : Vec R) : Vec R :=
  ⟨v.y*w.z-v.z*w.y, v.z*w.x-v.x*w.z, v.x*w.y-v.y*w.x⟩

set_option maxHeartbeats 4000000 in
private def cycle {R} (v : Vec R) : Vec R := ⟨v.y,v.z,v.x⟩

set_option maxHeartbeats 4000000 in
def red (p : ℕ) (v : Vec ℤ) : Vec (ZMod p) := ⟨v.x, v.y, v.z⟩

set_option maxHeartbeats 4000000 in
private abbrev vec_zero_iff {R} [Zero R] (v : Vec R) :
    v = 0 ↔ v.x = 0 ∧ v.y = 0 ∧ v.z = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨a,b,c⟩
    exact Vec.extensional a b c

@[simp] private theorem scale_zero_left {R} [CommRing R] (v : Vec R) : scale 0 v = 0 := by
  apply Vec.extensional <;> simp [scale] <;> rfl

@[simp] private theorem scale_one_left {R} [CommRing R] (v : Vec R) : scale 1 v = v := by
  apply Vec.extensional <;> simp [scale]

set_option maxHeartbeats 4000000 in
private abbrev scale_eq_zero {R} [CommRing R] [IsDomain R] {a : R} {v : Vec R}
    (ha : a ≠ 0) : scale a v = 0 ↔ v = 0 := by
  simp only [vec_zero_iff, scale, mul_eq_zero, ha, false_or]

set_option maxHeartbeats 4000000 in
private abbrev diff_zero {R} [CommRing R] {v w : Vec R} :
    diff v w = 0 ↔ v = w := by
  rw [vec_zero_iff]
  simp only [diff, sub_eq_zero]
  constructor
  · rintro ⟨h,k,j⟩
    exact Vec.extensional h k j
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in
private abbrev dot_self {R} [CommRing R] (v : Vec R) : dot v v = lenSq v := by
  simp [dot, lenSq, pow_two]

set_option maxHeartbeats 4000000 in
private abbrev len_scale {R} [CommRing R] (a : R) (v : Vec R) :
    lenSq (scale a v) = a^2 * lenSq v := by
  unfold lenSq scale
  ring

set_option maxHeartbeats 4000000 in
private abbrev dot_scale {R} [CommRing R] (a : R) (v w : Vec R) :
    dot (scale a v) w = a * dot v w := by
  unfold dot scale
  ring

set_option maxHeartbeats 4000000 in
private abbrev len_nonneg (v : Vec ℤ) : 0 ≤ lenSq v := by unfold lenSq; positivity

set_option maxHeartbeats 4000000 in
private abbrev cross_zero_right {R} [CommRing R] (v : Vec R) : cross v 0 = 0 := by
  apply Vec.extensional <;> change _ * 0 - _ * 0 = 0 <;> ring

set_option maxHeartbeats 4000000 in
private abbrev cross_cross {R} [CommRing R] (b v w : Vec R) :
    cross b (cross v w) = diff (scale (dot b w) v) (scale (dot b v) w) := by
  apply Vec.extensional <;> dsimp [cross, diff, scale, dot] <;> ring

set_option maxHeartbeats 4000000 in
private abbrev len_cross {R} [CommRing R] (u w : Vec R) :
    lenSq (cross u w) = lenSq u * lenSq w - (dot u w)^2 := by
  dsimp [lenSq, cross, dot]
  ring

@[simp] private theorem red_zero (p : ℕ) : red p 0 = 0 := by
  apply Vec.extensional <;> simp [red]

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in
private abbrev red_scale (p : ℕ) (a : ℤ) (v : Vec ℤ) :
    red p (scale a v) = scale (a : ZMod p) (red p v) := by
  apply Vec.extensional <;> simp [red,scale]

set_option maxHeartbeats 4000000 in
private abbrev red_len (p : ℕ) (v : Vec ℤ) :
    ((lenSq v : ℤ) : ZMod p) = lenSq (red p v) := by simp [red,lenSq]

set_option maxHeartbeats 4000000 in
private abbrev red_dot (p : ℕ) (v w : Vec ℤ) :
    ((dot v w : ℤ) : ZMod p) = dot (red p v) (red p w) := by simp [red,dot]

set_option maxHeartbeats 4000000 in
/-- A primitive integral vector is nonzero modulo every prime. -/
def Primitive (v : Vec ℤ) : Prop := ∀ p : ℕ, p.Prime → red p v ≠ 0

set_option maxHeartbeats 4000000 in
private abbrev bezout_of_primitive (v : Vec ℤ) (h : Primitive v) :
    ∃ b : Vec ℤ, dot b v = 1 := by
  let g := Int.gcd v.y v.z
  let d := Int.gcd v.x (g : ℤ)
  have hd : d = 1 := by
    by_contra hne
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpd' : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast hpd
    have hx : (p : ℤ) ∣ v.x := hpd'.trans (Int.gcd_dvd_left _ _)
    have hg : (p : ℤ) ∣ (g : ℤ) := hpd'.trans (Int.gcd_dvd_right _ _)
    have hy : (p : ℤ) ∣ v.y := hg.trans (Int.gcd_dvd_left _ _)
    have hz : (p : ℤ) ∣ v.z := hg.trans (Int.gcd_dvd_right _ _)
    apply h p hp
    exact (vec_zero_iff _).mpr ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz⟩
  let a := Int.gcdA v.x g
  let b := Int.gcdB v.x g
  refine ⟨⟨a, b * Int.gcdA v.y v.z, b * Int.gcdB v.y v.z⟩, ?_⟩
  have h₁ : (d : ℤ) = v.x*a + (g : ℤ)*b := Int.gcd_eq_gcd_ab _ _
  have h₂ : (g : ℤ) = v.y * Int.gcdA v.y v.z + v.z * Int.gcdB v.y v.z :=
    Int.gcd_eq_gcd_ab _ _
  rw [hd] at h₁
  dsimp only [dot]
  linear_combination -h₁ - b*h₂

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in
private def Wall (w : Vec ℤ) := lenSq w = 1 ∨ lenSq w = 2

set_option maxHeartbeats 4000000 in
private abbrev bad_normal (n : ℕ) (v : Vec ℤ) (hn : (n : ℤ) = lenSq v)
    (hbad : ¬IsSumOfThreeDistinctNonzeroSquares n) :
    ∃ w : Vec ℤ, Wall w ∧ dot v w = 0 := by
  by_contra H
  push_neg at H
  have wall (a b c : ℤ) (hw : a^2+b^2+c^2=1 ∨ a^2+b^2+c^2=2) :
      v.x*a+v.y*b+v.z*c ≠ 0 := H ⟨a,b,c⟩ hw
  have abs_ne (a b : ℤ) (he : a ≠ b) (ho : a ≠ -b) : a.natAbs ≠ b.natAbs := by
    intro h
    have hh := congrArg (fun k : ℕ => (k : ℤ)) h
    simp only [Int.natCast_natAbs] at hh
    exact (abs_eq_abs.mp hh).elim he ho
  apply hbad
  apply signed_to_distinct n v.x v.y v.z hn
  · simpa using wall 1 0 0 (by norm_num)
  · simpa using wall 0 1 0 (by norm_num)
  · simpa using wall 0 0 1 (by norm_num)
  · apply abs_ne
    · have h := wall 1 (-1) 0 (by norm_num)
      intro e
      apply h
      rw [e]
      ring
    · have h := wall 1 1 0 (by norm_num)
      intro e
      apply h
      rw [e]
      ring
  · apply abs_ne
    · have h := wall 1 0 (-1) (by norm_num)
      intro e
      apply h
      rw [e]
      ring
    · have h := wall 1 0 1 (by norm_num)
      intro e
      apply h
      rw [e]
      ring
  · apply abs_ne
    · have h := wall 0 1 (-1) (by norm_num)
      intro e
      apply h
      rw [e]
      ring
    · have h := wall 0 1 1 (by norm_num)
      intro e
      apply h
      rw [e]
      ring

set_option maxHeartbeats 4000000 in
private abbrev zmod_two_ne {p : ℕ} (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro hz
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

set_option maxHeartbeats 4000000 in
private abbrev wall_unit {p : ℕ} [Fact p.Prime] (ho : 2 < p) {w : Vec ℤ}
    (hw : Wall w) : lenSq (red p w) ≠ 0 := by
  rw [← red_len]
  rcases hw with h | h
  · simp [h]
  · simpa [h] using zmod_two_ne ho

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in
/-- The transpose of the integral quaternion conjugation matrix. -/
private def turn {R} [CommRing R] (r s t u : R) (v : Vec R) : Vec R :=
  ⟨(r^2+s^2-t^2-u^2)*v.x + 2*(s*t+r*u)*v.y + 2*(s*u-r*t)*v.z,
   2*(s*t-r*u)*v.x + (r^2-s^2+t^2-u^2)*v.y + 2*(t*u+r*s)*v.z,
   2*(s*u+r*t)*v.x + 2*(t*u-r*s)*v.y + (r^2-s^2-t^2+u^2)*v.z⟩

set_option maxHeartbeats 4000000 in
private abbrev turn_dot {R} [CommRing R] (r s t u : R) (v w : Vec R) :
    dot (turn r s t u v) (turn r s t u w) = (r^2+s^2+t^2+u^2)^2 * dot v w := by
  dsimp [dot,turn]
  ring

set_option maxHeartbeats 4000000 in
private abbrev unturn {R} [CommRing R] (r s t u : R) (v : Vec R) :
    turn r (-s) (-t) (-u) (turn r s t u v) = scale ((r^2+s^2+t^2+u^2)^2) v := by
  apply Vec.extensional <;> dsimp [turn,scale] <;> ring

@[simp] private theorem turn_zero {R} [CommRing R] (r s t u : R) :
    turn r s t u 0 = 0 := by apply Vec.extensional <;> simp [turn]

set_option maxHeartbeats 4000000 in
private abbrev red_turn (p : ℕ) (r s t u : ℤ) (v : Vec ℤ) :
    red p (turn r s t u v) = turn (r : ZMod p) s t u (red p v) := by
  apply Vec.extensional <;> simp [red,turn]

set_option maxHeartbeats 4000000 in
private def lineCoeff {F} [Field F] (A B s t : F) : Vec F :=
  ⟨2*(B*(s^2-t^2)-2*A*s*t), 2*(A*(s^2-t^2)+2*B*s*t), -2*(s^2+t^2)⟩

set_option maxHeartbeats 4000000 in
/-- Modulo the prime, the rotation is the product of a column and a row. -/
private abbrev turn_factor {F} [Field F] (A B r s t u : F) (v : Vec F)
    (hab : A^2+B^2+1 = 0) (hr : r = A*s+B*t) (hu : u = B*s-A*t) :
    turn r s t u v = scale (dot ⟨-B,A,1⟩ v) (lineCoeff A B s t) := by
  rw [hr,hu]
  apply Vec.extensional <;> dsimp [turn,scale,dot,lineCoeff]
  · linear_combination ((s^2-t^2)*v.x+2*s*t*v.y)*hab
  · linear_combination (2*s*t*v.x-(s^2-t^2)*v.y)*hab
  · linear_combination ((s^2+t^2)*v.z)*hab

set_option maxHeartbeats 4000000 in
private abbrev nonzero_quaternion {p : ℕ} (hp : p.Prime) (r s t u : ℤ)
    (hn : r^2+s^2+t^2+u^2 = (p:ℤ)) :
    (r : ZMod p) ≠ 0 ∨ (s : ZMod p) ≠ 0 ∨ (t : ZMod p) ≠ 0 ∨ (u : ZMod p) ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  obtain ⟨a,ra⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  obtain ⟨b,sb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  obtain ⟨c,tc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h3
  obtain ⟨d,ud⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h4
  rw [ra,sb,tc,ud] at hn
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmul : (p:ℤ) * (p*(a^2+b^2+c^2+d^2)-1) = 0 := by linear_combination hn
  have he := (mul_eq_zero.mp hmul).resolve_left hp0
  have hd : (p:ℤ) ∣ 1 := ⟨a^2+b^2+c^2+d^2, by linarith⟩
  have hd' : p ∣ (1:ℕ) := by exact_mod_cast hd
  exact hp.not_dvd_one hd'

/-- The map has integral coefficients, multiplies inner products by p², is
invertible modulo each other prime, and has kernel l-perp modulo p. -/
private structure Rotation (p : ℕ) (l : Vec (ZMod p)) where
  act : Vec ℤ → Vec ℤ
  inner_eq : ∀ v w, dot (act v) (act w) = (p:ℤ)^2 * dot v w
  kernel_at : ∀ v, red p (act v) = 0 ↔ dot l (red p v) = 0
  away : ∀ q : ℕ, q.Prime → q ≠ p → ∀ v, red q (act v) = 0 → red q v = 0

set_option maxHeartbeats 4000000 in
private abbrev len_act {p l} (R : Rotation p l) (v : Vec ℤ) :
    lenSq (R.act v) = (p:ℤ)^2 * lenSq v := by
  simpa only [dot_self] using R.inner_eq v v

set_option maxHeartbeats 4000000 in
private abbrev rotation_chart {p : ℕ} [Fact p.Prime] (hp : p.Prime) (ho : 2 < p)
    (A B : ZMod p) (hab : A^2+B^2+1 = 0) : Nonempty (Rotation p ⟨-B,A,1⟩) := by
  obtain ⟨az,ha⟩ := ZMod.intCast_surjective (n := p) A
  obtain ⟨bz,hb⟩ := ZMod.intCast_surjective (n := p) B
  obtain ⟨r,s,t,u,hn,hr,hu⟩ := A004432Congruence.exists_norm_lift p hp.pos az bz
    (by simpa only [ha,hb] using hab)
  rw [ha,hb] at hr hu
  have modnorm (q : ℕ) :
      (r : ZMod q)^2 + (s : ZMod q)^2 + (t : ZMod q)^2 + (u : ZMod q)^2 = (p : ZMod q) := by
    simpa using congrArg (fun i : ℤ => (i : ZMod q)) hn
  let C := lineCoeff A B (s : ZMod p) (t : ZMod p)
  have hC : C ≠ 0 := by
    intro h
    have hz (v : Vec (ZMod p)) : turn (r : ZMod p) s t u v = 0 := by
      rw [turn_factor A B _ _ _ _ v hab hr hu]
      change scale _ C = 0
      rw [h]
      apply Vec.extensional <;> simp [scale]
    have d₁ := congrArg Vec.x (hz ⟨1,0,0⟩)
    have d₂ := congrArg Vec.y (hz ⟨0,1,0⟩)
    have d₃ := congrArg Vec.z (hz ⟨0,0,1⟩)
    simp [turn] at d₁ d₂ d₃
    rcases isotropic_rotation_nonzero (r : ZMod p) s t u (zmod_two_ne ho)
      (by simpa using modnorm p) (nonzero_quaternion hp _ _ _ _ hn) with h₁|h₂|h₃
    · exact h₁ d₁
    · exact h₂ d₂
    · exact h₃ d₃
  refine ⟨⟨turn r s t u, ?_, ?_, ?_⟩⟩
  · intro v w
    rw [turn_dot, hn]
  · intro v
    rw [red_turn, turn_factor A B _ _ _ _ _ hab hr hu]
    constructor
    · intro h
      by_contra hne
      exact hC ((scale_eq_zero hne).mp h)
    · intro h
      rw [h, scale_zero_left]
  · intro q hq hqp v hv
    letI : Fact q.Prime := ⟨hq⟩
    have hpn : (p : ZMod q) ≠ 0 := by
      intro h
      rcases (Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp h) with h|h
      · exact hq.ne_one h
      · exact hqp h
    rw [red_turn] at hv
    have hu' := unturn (r : ZMod q) (s : ZMod q) (t : ZMod q) (u : ZMod q) (red q v)
    rw [hv, turn_zero, modnorm q] at hu'
    exact (scale_eq_zero (pow_ne_zero 2 hpn)).mp hu'.symm

set_option maxHeartbeats 4000000 in
private abbrev cycle_dot {F} [CommRing F] (l v : Vec F) :
    dot (cycle l) (cycle v) = dot l v := by dsimp [dot,cycle]; ring

set_option maxHeartbeats 4000000 in
private abbrev rotation_uncycle {p l} (R : Rotation p (cycle l)) :
    Nonempty (Rotation p l) := by
  refine ⟨⟨fun v => R.act (cycle v), ?_, ?_, ?_⟩⟩
  · intro v w
    rw [R.inner_eq, cycle_dot]
  · intro v
    rw [R.kernel_at]
    change dot (cycle l) (cycle (red p v)) = 0 ↔ _
    rw [cycle_dot]
  · intro q hq hqp v h
    obtain ⟨h1,h2,h3⟩ := (vec_zero_iff _).mp (R.away q hq hqp (cycle v) h)
    exact (vec_zero_iff _).mpr ⟨h3,h1,h2⟩

set_option maxHeartbeats 4000000 in
private abbrev rotation_of_isotropic {p : ℕ} [Fact p.Prime] (hp : p.Prime) (ho : 2 < p)
    (l : Vec (ZMod p)) (hi : lenSq l = 0) (hne : l ≠ 0) : Nonempty (Rotation p l) := by
  have chart (k : Vec (ZMod p)) (h : lenSq k = 0) (hz : k.z ≠ 0) :
      Nonempty (Rotation p k) := by
    let A := k.y/k.z
    let B := -k.x/k.z
    have hab : A^2+B^2+1 = 0 := by
      dsimp [A,B]
      dsimp [lenSq] at h
      field_simp [hz] <;> linear_combination h
    obtain ⟨R⟩ := rotation_chart hp ho A B hab
    have he (v : Vec (ZMod p)) : k.z * dot ⟨-B,A,1⟩ v = dot k v := by
      dsimp [dot,A,B]
      field_simp [hz] <;> ring
    refine ⟨⟨R.act,R.inner_eq,?_,R.away⟩⟩
    intro v
    rw [R.kernel_at, ← he, mul_eq_zero, or_iff_right hz]
  have cy (v : Vec (ZMod p)) : lenSq (cycle v) = lenSq v := by dsimp [lenSq,cycle]; ring
  by_cases hz : l.z ≠ 0
  · exact chart l hi hz
  by_cases hx : l.x ≠ 0
  · obtain ⟨R⟩ := chart (cycle l) ((cy l).trans hi) hx
    exact rotation_uncycle R
  · have hy : l.y ≠ 0 := fun hy => hne ((vec_zero_iff _).mpr ⟨not_ne_iff.mp hx,hy,not_ne_iff.mp hz⟩)
    obtain ⟨R⟩ := chart (cycle (cycle l)) ((cy _).trans ((cy l).trans hi)) hy
    obtain ⟨R'⟩ := rotation_uncycle R
    exact rotation_uncycle R'

set_option maxHeartbeats 4000000 in
private abbrev integral_factor {p : ℕ} {v : Vec ℤ} (h : red p v = 0) :
    ∃ b : Vec ℤ, v = scale (p : ℤ) b := by
  obtain ⟨h1,h2,h3⟩ := (vec_zero_iff _).mp h
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h3
  exact ⟨⟨a,b,c⟩, Vec.extensional ha hb hc⟩

set_option maxHeartbeats 4000000 in
private def tangent {F} [Field F] (v w : Vec F) (t : F) : Vec F :=
  let c := cross v w
  ⟨c.x+t*w.x,c.y+t*w.y,c.z+t*w.z⟩

set_option maxHeartbeats 4000000 in
private abbrev tangent_len {F} [Field F] (v w : Vec F) (t : F) :
    lenSq (tangent v w t) = (lenSq v + t^2)*lenSq w - (dot v w)^2 := by
  dsimp [lenSq,tangent,cross,dot]
  ring

set_option maxHeartbeats 4000000 in
private abbrev tangent_v {F} [Field F] (v w : Vec F) (t : F) :
    dot (tangent v w t) v = t * dot v w := by
  dsimp [dot,tangent,cross]
  ring

set_option maxHeartbeats 4000000 in
private abbrev tangent_w {F} [Field F] (v w : Vec F) (t : F) :
    dot (tangent v w t) w = t * lenSq w := by
  dsimp [lenSq,dot,tangent,cross]
  ring

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in
/-- An isotropic vector pairs nontrivially with any given nonzero vector. -/
private abbrev transverse_isotropic {p : ℕ} [Fact p.Prime] (ho : 2 < p)
    (v : Vec (ZMod p)) (hv : v ≠ 0) :
    ∃ l : Vec (ZMod p), lenSq l = 0 ∧ dot l v ≠ 0 := by
  obtain ⟨a,b,hab⟩ := ZMod.sq_add_sq p (-1)
  by_contra H
  push_neg at H
  have orth (x y z : ZMod p) (h : x^2+y^2+z^2=0) :
      x*v.x+y*v.y+z*v.z=0 := H ⟨x,y,z⟩ h
  have h2 := zmod_two_ne ho
  apply hv
  apply (vec_zero_iff _).mpr
  refine ⟨?_,?_,?_⟩
  · have h := orth 1 a b (by linear_combination hab)
    have h' := orth (-1) a b (by linear_combination hab)
    have hc : (2:ZMod p)*v.x=0 := by linear_combination h-h'
    exact (mul_eq_zero.mp hc).resolve_left h2
  · have h := orth a 1 b (by linear_combination hab)
    have h' := orth a (-1) b (by linear_combination hab)
    have hc : (2:ZMod p)*v.y=0 := by linear_combination h-h'
    exact (mul_eq_zero.mp hc).resolve_left h2
  · have h := orth a b 1 (by linear_combination hab)
    have h' := orth a b (-1) (by linear_combination hab)
    have hc : (2:ZMod p)*v.z=0 := by linear_combination h-h'
    exact (mul_eq_zero.mp hc).resolve_left h2

set_option maxHeartbeats 4000000 in
/-- Multiplication by an odd prime square preserves primitive representability. -/
abbrev primitive_prime_scale {p : ℕ} (hp : p.Prime) (ho : 2 < p)
    (v : Vec ℤ) (hv : Primitive v) :
    ∃ u : Vec ℤ, Primitive u ∧ lenSq u = (p:ℤ)^2 * lenSq v := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨l,hi,ht⟩ := transverse_isotropic ho (red p v) (hv p hp)
  have hl : l ≠ 0 := fun h => ht (by rw [h]; simp [dot])
  obtain ⟨R⟩ := rotation_of_isotropic hp ho l hi hl
  refine ⟨R.act v, ?_, len_act R v⟩
  intro q hq hzero
  by_cases he : q = p
  · subst q
    exact ht ((R.kernel_at v).mp hzero)
  · exact hv q hq (R.away q hq he v hzero)

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in

end A004432Neighbors

namespace A004432Neighbors

open OMA.S_oeis_a004432



end A004432Neighbors

abbrev A004432Neighbors.listed_scale_for_determinant (i : ℕ) {s : ℕ}
    (hs : s ∈ OMA.S_oeis_a004432.exceptions) :
    OMA.S_oeis_a004432.IsSumOfThreeSquares (4^i*s) ∧
    ¬OMA.S_oeis_a004432.IsSumOfThreeDistinctNonzeroSquares (4^i*s) :=
  OMA.S_oeis_a004432.listed_scale i hs

namespace A004432Neighbors

open OMA.S_oeis_a004432


private structure SieveRow where
  p : ℕ
  depth : ℕ
  mask : ℕ
  deriving DecidableEq

set_option maxHeartbeats 4000000 in
/-- Bit r is clear precisely on the negatives of nonzero squares modulo p. -/
private def rows : List SieveRow :=
  [⟨3,16,3⟩, ⟨5,15,13⟩, ⟨7,15,23⟩,
   ⟨11,14,571⟩, ⟨13,14,2533⟩, ⟨17,13,23785⟩,
   ⟨19,13,199411⟩, ⟨23,13,340831⟩, ⟨29,13,204397837⟩,
   ⟨31,13,303908791⟩, ⟨37,12,41370444133⟩, ⟨41,12,328519579849⟩,
   ⟨43,12,3678700564051⟩, ⟨47,12,4626135339999⟩, ⟨53,12,3697175711994157⟩,
   ⟨59,12,156326468341437115⟩, ⟨61,12,642916798280633797⟩, ⟨67,11,61808106872519771731⟩,
   ⟨71,11,20052041432995567487⟩, ⟨73,11,384875580742593342625⟩, ⟨79,11,89932533647391829339959⟩,
   ⟨83,11,2911111237809585785085595⟩, ⟨89,11,92163013807473543562719433⟩, ⟨97,11,6380052750319376475725948065⟩,
   ⟨101,11,984868415575749434490170416525⟩, ⟨103,11,1760368345969468176824550810519⟩, ⟨107,11,50079290986288516948354744811035⟩,
   ⟨109,11,176014145500707040523653282164037⟩, ⟨113,11,1797644397492755318821822240789609⟩, ⟨127,11,30790515292689894969866990722818747159⟩,
   ⟨131,10,736595995152387833549853625256200223419⟩, ⟨137,10,30179077125861480759279369339831925617769⟩, ⟨139,10,264983527547230301571683161851591864167155⟩,
   ⟨149,10,271771707175801987860979625893642796133580045⟩]

set_option maxHeartbeats 4000000 in
private def Valid (d : SieveRow) : Prop :=
  d.p.Prime ∧ 2 < d.p ∧ 4*d.p^2 < 131072 ∧ 131072 + d.p ≤ d.p*2^d.depth ∧
  ∀ r : Fin d.p, d.mask.testBit r.val = false →
    ∃ t : Fin d.p, 0 < t.val ∧ (t.val^2 + r.val) % d.p = 0

set_option maxHeartbeats 4000000 in
private instance (d : SieveRow) : Decidable (Valid d) := by unfold Valid; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in
private def remaining : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1,0,0,0), (2,0,0,0), (3,0,0,0), (5,0,0,0), (6,0,0,0),
   (9,0,0,0), (10,0,0,0), (11,0,0,0), (13,0,0,0), (14,1,2,3),
   (17,0,0,0), (18,0,0,0), (19,0,0,0), (21,1,2,4), (22,0,0,0),
   (25,0,0,0), (26,1,3,4), (27,0,0,0), (29,2,3,4), (30,1,2,5),
   (33,0,0,0), (34,0,0,0), (35,1,3,5), (37,0,0,0), (42,1,4,5),
   (43,0,0,0), (45,2,4,5), (46,1,3,6), (49,2,3,6), (51,0,0,0),
   (54,1,2,7), (57,0,0,0), (58,0,0,0), (61,3,4,6), (66,1,4,7),
   (67,0,0,0), (69,1,2,8), (70,3,5,6), (73,0,0,0), (75,1,5,7),
   (78,2,5,7), (81,1,4,8), (82,0,0,0), (85,0,0,0), (90,1,5,8),
   (91,1,3,9), (93,2,5,8), (94,2,3,9), (97,0,0,0), (99,0,0,0),
   (102,0,0,0), (105,1,2,10), (115,3,5,9), (117,1,4,10), (118,1,6,9),
   (123,0,0,0), (130,0,0,0), (133,4,6,9), (138,1,4,11), (142,5,6,9),
   (145,3,6,10), (147,1,5,11), (150,1,7,10), (153,2,7,10), (157,2,3,12),
   (162,4,5,11), (163,0,0,0), (165,1,8,10), (177,0,0,0), (178,3,5,12),
   (187,0,0,0), (190,3,9,10), (193,0,0,0), (195,1,5,13), (198,2,5,13),
   (205,5,6,12), (210,4,5,13), (217,3,8,12), (225,2,5,14), (235,1,3,15),
   (238,2,3,15), (253,3,10,12), (267,0,0,0), (270,1,10,13), (273,1,4,16),
   (277,4,6,15), (282,1,5,16), (298,3,8,15), (310,2,9,15), (315,1,5,17),
   (322,3,12,13), (330,4,5,17), (333,4,11,14), (337,2,3,18), (345,5,8,16),
   (357,1,10,16), (358,3,5,18), (373,2,12,15), (378,1,4,19), (382,3,7,18),
   (385,4,12,15), (387,1,5,19), (393,2,10,17), (403,3,13,15), (417,1,4,20),
   (427,9,11,15), (435,5,7,19), (438,7,10,17), (442,3,12,17), (445,3,6,20),
   (450,1,7,20), (457,6,14,15), (462,1,10,19), (477,3,12,18), (478,1,6,21),
   (483,1,11,19), (498,4,11,19), (522,1,11,20), (550,1,15,18), (553,2,15,18),
   (555,1,5,23), (562,9,15,16), (595,3,15,19), (597,1,14,20), (603,5,7,23),
   (610,3,5,24), (625,9,12,20), (627,0,0,0), (630,1,2,25), (658,1,9,24),
   (697,0,0,0), (702,1,5,26), (715,3,9,25), (730,8,15,21), (793,6,9,26),
   (795,1,13,25), (837,2,7,28), (858,1,4,29), (918,2,17,25), (925,3,4,30),
   (973,3,8,30), (982,1,9,30), (1038,1,14,29), (1045,1,12,30), (1138,3,20,27),
   (1155,1,23,25), (1170,4,23,25), (1285,6,15,32), (1302,1,25,26), (1365,2,20,31),
   (1422,1,14,35), (1435,9,25,27), (1450,9,12,35), (1467,1,25,29), (1593,7,10,38),
   (1677,8,13,38), (1710,1,22,35), (1890,1,17,40), (1995,1,25,37), (2737,6,10,51),
   (2842,3,23,48), (2893,6,16,51), (2907,1,35,41), (2970,1,37,40), (3003,5,13,53),
   (3315,1,17,55), (4075,5,9,63), (4158,1,26,59), (5377,6,21,70), (5413,2,15,72),
   (7065,7,46,70)]

set_option maxHeartbeats 4000000 in
private def entryOK (d : ℕ × ℕ × ℕ × ℕ) : Prop :=
  d.1 ∈ exceptions ∨
    0 < d.2.1 ∧ d.2.1 < d.2.2.1 ∧ d.2.2.1 < d.2.2.2 ∧
    d.1 = d.2.1^2 + d.2.2.1^2 + d.2.2.2^2

set_option maxHeartbeats 4000000 in
private instance (d) : Decidable (entryOK d) := by unfold entryOK; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in
private def hit (n : ℕ) (d : SieveRow) : Bool :=
  decide (4*d.p^2 < n) && !(d.mask.testBit (n % d.p))

set_option maxHeartbeats 4000000 in
private def lowOK (n : ℕ) : Prop :=
  n % 4 = 0 ∨ n % 8 = 7 ∨ rows.any (hit n) = true ∨ n ∈ remaining.map Prod.fst

set_option maxHeartbeats 4000000 in
private instance (n) : Decidable (lowOK n) := by unfold lowOK; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in
/-- Repeat a p-bit pattern by doubling. Retaining a bit is sufficient for
the sieve soundness argument. -/
private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k+1 =>
    let old := tile p mask k
    old ||| (old <<< (p*2^k))

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in
private def filterBlock (base : ℕ) : List SieveRow → ℕ → ℕ
  | [], bits => bits
  | d::tail, bits =>
    if bits = 0 then 0 else
      filterBlock base tail (bits &&& (tile d.p d.mask d.depth >>> (base%d.p)))

set_option maxHeartbeats 4000000 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in

set_option maxHeartbeats 4000000 in

end A004432Neighbors

namespace A004432RationalDescent

open OMA.S_oeis_a004432






end A004432RationalDescent



namespace A004432Neighbors

open OMA.S_oeis_a004432


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in



end A004432Neighbors

namespace A004432Norm


end A004432Norm

namespace A004432Spacing

/-- Integral numerator of the squared chord cut out by two wall equations. -/
abbrev chord_identity {n c p r k b l d : ℤ}
    (hp : k^2*n+b^2=c*p^2) (hr : l^2*n+d^2=c*r^2) :
    (b*r-d*p)^2+n*(k*r-l*p)^2=2*p*r*(c*p*r-b*d-n*k*l) := by
  linear_combination r^2*hp+p^2*hr

/-- Equal root labels force divisibility of the half-chord numerator. -/
abbrev chord_divisibility {n : ℕ} {c p r k b l d : ℤ} {u : ZMod n}
    (hu : u^2=(c : ZMod n)) (hb : (b : ZMod n)=u*p)
    (hd : (d : ZMod n)=u*r) :
    (n : ℤ) ∣ c*p*r-b*d-(n:ℤ)*k*l := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  simp only [ZMod.natCast_self, zero_mul, sub_zero]
  rw [hb,hd,← hu]
  ring

abbrev integral_chord_gap {n : ℕ} (hn : 0 < n) {c p r k b l d : ℤ}
    (hp : 0 < p) (hr : 0 < r) (h₁ : k^2*(n:ℤ)+b^2=c*p^2)
    (h₂ : l^2*(n:ℤ)+d^2=c*r^2) (hne : k*r ≠ l*p) {u : ZMod n}
    (hu : u^2=(c : ZMod n)) (hb : (b : ZMod n)=u*p)
    (hd : (d : ZMod n)=u*r) :
    2*p*r*(n:ℤ) ≤ (b*r-d*p)^2+(n:ℤ)*(k*r-l*p)^2 := by
  have hn' : 0 < (n:ℤ) := by exact_mod_cast hn
  have he := chord_identity h₁ h₂
  have hpos := add_pos_of_nonneg_of_pos (sq_nonneg (b*r-d*p))
    (mul_pos hn' (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
  rw [he] at hpos ⊢
  have hpr : (0:ℤ) < 2*p*r := by positivity
  have hD := pos_of_mul_pos_right hpos hpr.le
  exact mul_le_mul_of_nonneg_left
    (Int.le_of_dvd hD (chord_divisibility hu hb hd)) hpr.le

/-- On a positive quadrant circle the two coordinates move in opposite directions. -/
abbrev quadrant_antitone {x y z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (he : x^2+y^2=z^2+w^2) : (x-z)*(y-w) ≤ 0 := by
  rcases lt_trichotomy x z with h|h|h
  · have hs := pow_lt_pow_left₀ h hx (by decide : 2 ≠ 0)
    have hwy : w ≤ y := by
      by_contra! hlt
      have ht := pow_lt_pow_left₀ hlt hy (by decide : 2 ≠ 0)
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_nonneg.mpr hwy)
  · simp [h]
  · have hs := pow_lt_pow_left₀ h hz (by decide : 2 ≠ 0)
    have hyw : y ≤ w := by
      by_contra! hlt
      have ht := pow_lt_pow_left₀ hlt hw (by decide : 2 ≠ 0)
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) (sub_nonpos.mpr hyw)

/-- The difference of the two coordinates separates by at least the chord. -/
abbrev projected_chord {x y z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (he : x^2+y^2=z^2+w^2) :
    (x-z)^2+(y-w)^2 ≤ ((x-y)-(z-w))^2 := by
  have h := quadrant_antitone hx hy hz hw he
  nlinarith only [h]

/-- Unit-separated points in a bounded interval have distinct integer parts. -/
abbrev interval_packing {ι : Type*} [Fintype ι] {B : ℝ} (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ B)
    (hgap : ∀ i j, i ≠ j → 1 ≤ |f i-f j|) :
    Fintype.card ι ≤ ⌊B⌋₊+1 := by
  let index (i : ι) : Fin (⌊B⌋₊+1) :=
    ⟨⌊f i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hb i))⟩
  have hinj : Function.Injective index := by
    intro i j hij
    by_contra hne
    have he : ⌊f i⌋₊=⌊f j⌋₊ := congrArg Fin.val hij
    have hi := Nat.floor_le (hn i)
    have hj := Nat.floor_le (hn j)
    have hti := Nat.lt_floor_add_one (f i)
    have htj := Nat.lt_floor_add_one (f j)
    rw [he] at hi hti
    have hlt : |f i-f j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge (hgap i j hne)) hlt
  simpa using Fintype.card_le_of_injective index hinj

end A004432Spacing

namespace A004432Spacing

abbrev quadrant_packing {ι : Type*} [Fintype ι] {H δ : ℝ}
    (hH : 0 ≤ H) (hδ : 0 < δ) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hcircle : ∀ i, x i^2+y i^2=H^2)
    (hgap : ∀ i j, i ≠ j → δ^2 ≤ (x i-x j)^2+(y i-y j)^2) :
    Fintype.card ι ≤ ⌊2*H/δ⌋₊+1 := by
  let f (i : ι) := (x i-y i+H)/δ
  have hxc (i : ι) : x i ≤ H := by
    by_contra! h
    have ht := pow_lt_pow_left₀ h hH (by decide : 2 ≠ 0)
    linarith [hcircle i,sq_nonneg (y i)]
  have hyc (i : ι) : y i ≤ H := by
    by_contra! h
    have ht := pow_lt_pow_left₀ h hH (by decide : 2 ≠ 0)
    linarith [hcircle i,sq_nonneg (x i)]
  apply interval_packing f
  · intro i
    exact div_nonneg (by linarith [hx i,hyc i]) hδ.le
  · intro i
    apply div_le_div_of_nonneg_right _ hδ.le
    linarith [hxc i,hy i]
  · intro i j hij
    have hh := le_trans (hgap i j hij) (projected_chord (hx i) (hy i) (hx j) (hy j)
      ((hcircle i).trans (hcircle j).symm))
    have hd : δ ≤ |(x i-y i)-(x j-y j)| := by
      by_contra! h
      have lt := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : 2 ≠ 0)
      rw [sq_abs] at lt
      exact (not_lt_of_ge hh) lt
    change 1 ≤ |(x i-y i+H)/δ-(x j-y j+H)/δ|
    rw [← sub_div,show x i-y i+H-(x j-y j+H)=(x i-y i)-(x j-y j) by ring,
      abs_div,abs_of_pos hδ,le_div_iff₀ hδ,one_mul]
    exact hd

private abbrev normalized_chord {s b d k l p r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0) :
    (b/p-d/r)^2+(s*k/p-s*l/r)^2 =
      ((b*r-d*p)^2+s^2*(k*r-l*p)^2)/(p*r)^2 := by
  field_simp
  <;> ring



end A004432Spacing

namespace A004432Spacing

/-- Roots in a finite residue ring. The zero modulus is excluded in all estimates. -/
noncomputable def squareRoots (n c : ℕ) : Finset (ZMod n) := by
  classical
  by_cases h : n = 0
  · exact ∅
  · letI : NeZero n := ⟨h⟩
    exact Finset.univ.filter (fun x : ZMod n => x^2=c)

private abbrev mem_squareRoots {n c : ℕ} (hn : n ≠ 0) (x : ZMod n) :
    x ∈ squareRoots n c ↔ x^2=c := by
  classical
  simp [squareRoots,hn]

abbrev root_count_prime {p : ℕ} (hp : p.Prime) (c : ℕ) :
    (squareRoots p c).card ≤ 2 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h : (squareRoots p c).Nonempty
  · obtain ⟨u,hu⟩ := h
    have huu := (mem_squareRoots hp.ne_zero u).mp hu
    have hsub : squareRoots p c ⊆ {u,-u} := by
      intro x hx
      have hxx := (mem_squareRoots hp.ne_zero x).mp hx
      have he : (x-u)*(x+u)=0 := by linear_combination hxx-huu
      rcases mul_eq_zero.mp he with e|e
      · simp [sub_eq_zero.mp e]
      · have hx' : x = -u := eq_neg_of_add_eq_zero_left e
        simp [hx']
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

abbrev root_count_two (c : ℕ) : (squareRoots 2 c).card ≤ 1 := by
  classical
  have hsub : squareRoots 2 c ⊆ {(c : ZMod 2)} := by
    intro x hx
    have he := (mem_squareRoots (by decide : 2 ≠ 0) x).mp hx
    have hs : x^2=x := ZMod.pow_card x
    simpa [hs] using he
  simpa using Finset.card_le_card hsub

abbrev root_count_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    (c : ℕ) : (squareRoots (m*n) c).card ≤ (squareRoots m c).card*(squareRoots n c).card := by
  classical
  let e := ZMod.chineseRemainder hcop
  have hmap : Set.MapsTo (fun x => e x) (squareRoots (m*n) c)
      (↑((squareRoots m c).product (squareRoots n c)) : Set (ZMod m × ZMod n)) := by
    intro x hx
    have hxx := (mem_squareRoots (Nat.mul_pos hm hn).ne' x).mp hx
    have h' : (e x)^2=(c : ZMod m × ZMod n) := by simpa using congrArg e hxx
    refine Finset.mem_product.mpr ⟨(mem_squareRoots hm.ne' _).mpr ?_, (mem_squareRoots hn.ne' _).mpr ?_⟩
    · exact congrArg Prod.fst h'
    · exact congrArg Prod.snd h'
  simpa using Finset.card_le_card_of_injOn (fun x => e x) hmap e.injective.injOn




end A004432Spacing

namespace A004432Spacing


end A004432Spacing

namespace A004432Spacing

open Real Finset MeasureTheory




open Classical in


end A004432Spacing

/-
Adaptation of the ELEM determinant formalization, copyright its contributors.
Source: https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106/determinant/formalization
The order, Frobenius calculation, complex embedding, node size and standing hypotheses
are specialized here to Z[sqrt(-n)]. The original module boundaries are marked below.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- ELEM/Defs.lean -/
section

open QuadraticAlgebra

namespace A004432Det

def cq (q : ℕ) : ℕ := q / 4

abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0

abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0

def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r

instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h

noncomputable def A (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, Real.log p / p

open Classical in


noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2

def Sof (R : ℕ) : ℕ := R / 12

def Jof (R : ℕ) : ℕ := (R + 47) / 48

noncomputable def A0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R * Real.sqrt q)⌉₊

noncomputable def B0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊

abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)

abbrev Node (q R : ℕ) : Type := Fin (2 * A0 q R + 1) × Fin (2 * B0 q R + 1)

abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)

noncomputable def node (q R : ℕ) (n : Node q R) : OK (cq q) :=
  ⟨(n.1 : ℤ) - A0 q R, (n.2 : ℤ) - B0 q R⟩

noncomputable def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK (cq q)) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)

noncomputable def minor (q R : ℕ) (f : Row R → Col q R) : OK (cq q) :=
  ((M q R).submatrix id f).det


end A004432Det

end

/- ELEM/Hypotheses.lean -/
section

open Real

namespace A004432Det

structure AnalyticSetting (q : ℕ) : Prop where
  large : 32768 ≤ q
  four : 4 ∣ q







end A004432Det

end

/- ELEM/Frobenius.lean -/
section

open QuadraticAlgebra Polynomial

namespace A004432Det

variable {c p : ℕ}

def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp] theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl

@[simp] theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl

abbrev redHom_star (z : OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp

abbrev natCast_dvd_of_redHom_eq_zero {w : OK c} (h : redHom c p w = 0) : (p : OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p : OK c) = algebraMap ℤ (OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩

section field

variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]

instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p

omit hi in
abbrev star_omega_eq : star (ω : Fp2 c p) = -ω := by
  ext <;> simp

abbrev omega_sq_eq : (ω : Fp2 c p) ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
  ext <;> simp [pow_two]

abbrev omega_pow_ne_omega : (ω : Fp2 c p) ^ p ≠ ω := by
  intro h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set F := Fp2 c p
  set ι := algebraMap (ZMod p) F
  have hP : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot : (ω : F) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have had : (0 : ZMod p) = 1 := congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z : Finset F := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro z hz
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card]
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega

abbrev omega_pow_eq_star : (ω : Fp2 c p) ^ p = star ω := by
  set u := (ω : Fp2 c p) ^ p with hu
  have hu2 : u ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
    calc
      u ^ 2 = ((ω : Fp2 c p)^2)^p := by rw [hu, ←pow_mul, ←pow_mul, mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)))^p := by rw [omega_sq_eq]
      _ = _ := by rw [←map_pow, ZMod.pow_card]

  have hprod : (u - ω) * (u - star ω) = 0 := by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c := c) (p := p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h

abbrev pow_char_eq_star (w : Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (Fp2 c p) w.re + algebraMap (ZMod p) (Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp

end field

abbrev frobenius_dvd (hp : p.Prime) (hi : IsInert c p) (z : OK c) :
    (p : OK c) ∣ z ^ p - star z := by
  have := Fact.mk hp
  have := Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_char_eq_star, sub_self]

end A004432Det

end

/- ELEM/Nonvanishing/Minor.lean -/
section

namespace A004432Det

open Matrix Module




end A004432Det

end

/- ELEM/Nonvanishing/Hermite.lean -/
section

namespace A004432Det

open Polynomial

abbrev le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)

abbrev card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G


abbrev descFactorial_add_mul_cast {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) : (((r + R * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + R * s - k = (r - k) + R * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K R, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]





end A004432Det

end

/- ELEM/Nonvanishing/Params.lean -/
section

open QuadraticAlgebra

namespace A004432Det


abbrev le_A0_mul_B0 {q : ℕ} (R : ℕ) (hq : 0 < q) : R ≤ A0 q R * B0 q R := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : (R : ℝ) ≤ (A0 q R : ℝ) * B0 q R := by
    calc (R : ℝ) = √((R : ℝ) * √q) * √((R : ℝ) / √q) := by
          rw [← Real.sqrt_mul (by positivity),
            show (R : ℝ) * √q * (R / √q) = R * R by field_simp, Real.sqrt_mul_self hR0]
      _ ≤ A0 q R * B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key








end A004432Det

end

/- ELEM/Nonvanishing/Main.lean -/
section

open QuadraticAlgebra

namespace A004432Det



end A004432Det

end

/- ELEM/Size/Leibniz.lean -/
section

open Matrix Equiv Finset

namespace A004432Det.Size

abbrev norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]

end A004432Det.Size

end

/- ELEM/Size/Embedding.lean -/
section

open QuadraticAlgebra

namespace A004432Det.Size

noncomputable def psi (c : ℕ) : ℂ := ⟨0, Real.sqrt c⟩

abbrev psi_mul_psi {c : ℕ} (_hc : 1 ≤ c) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (0 : ℤ) • psi c := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  apply Complex.ext <;> simp [psi, zsmul_eq_mul, hs]

noncomputable def emb (c : ℕ) (hc : 1 ≤ c) : OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi hc⟩

abbrev emb_apply {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    emb c hc z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]

abbrev normSq_emb {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    Complex.normSq (emb c hc z) = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  rw [emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination (z.im : ℝ)^2 * hs

abbrev norm_emb_sq {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← normSq_emb hc z, Complex.normSq_eq_norm_sq]

abbrev norm_emb_star {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end A004432Det.Size

end

/- ELEM/Size/Bound.lean -/
section

open QuadraticAlgebra Finset

namespace A004432Det.Size

abbrev cq_four_mul {q : ℕ} (h : 4 ∣ q) : 4 * cq q = q := by
  unfold cq; omega


noncomputable def Tof (q R : ℕ) : ℝ := 2 * Real.sqrt (R * Real.sqrt q)

abbrev params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (q : ℝ) ^ 4 < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hq3 : (10000 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu : 10000 * u ≤ R := by
    have : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
    linarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]

abbrev one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith

abbrev Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith


abbrev node_sq_le {u t a b c : ℝ} (hu : 181 ≤ u) (ht : 100 ≤ t) (hc : c=u^2/4)
    (ha : a^2≤(t*u+1)^2) (hb : b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2 := by
  have hbig : (100:ℝ)*181 ≤ t*u := mul_le_mul ht hu (by norm_num) (by linarith)
  have hA : (t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : (t+1)^2 ≤ (2*t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB' := mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity : 0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]

abbrev sq_sub_le {x A s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * A) (hA : A < s + 1) :
    (x - A) ^ 2 ≤ (s + 1) ^ 2 := by
  have h1 : (x - A) ^ 2 ≤ A ^ 2 := by nlinarith
  nlinarith

abbrev norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (n : Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  have hcR : 4 * (cq q : ℝ) = q := by exact_mod_cast cq_four_mul hq4div
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (cq q : ℝ) = Real.sqrt q ^ 2 / 4 := by rw [hu2]; linarith
  have hi : ((n.1 : ℕ) : ℝ) ≤ 2 * (A0 q R : ℝ) := by
    have := n.1.isLt; exact_mod_cast (by omega : (n.1 : ℕ) ≤ 2 * A0 q R)
  have hj : ((n.2 : ℕ) : ℝ) ≤ 2 * (B0 q R : ℝ) := by
    have := n.2.isLt; exact_mod_cast (by omega : (n.2 : ℕ) ≤ 2 * B0 q R)
  have hA0 : (A0 q R : ℝ) < Real.sqrt (R * Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0 : (B0 q R : ℝ) < Real.sqrt (R / Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha := sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb := sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key : ((QuadraticAlgebra.norm (node q R n) : ℤ) : ℝ) ≤ Tof q R ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0 : 0 ≤ Tof q R := by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key

noncomputable def rowBound (q R : ℕ) (i : Row R) : ℝ :=
  Tof q R ^ ((i.1 : ℕ) + (i.2 : ℕ)) * ((R : ℝ) / Tof q R) ^ Jof R

abbrev entry_real_le {R T e : ℝ} {r s k J Rn : ℕ} (hRn : (Rn : ℝ) = R) (hT1 : 1 ≤ T)
    (hRT : 1 ≤ R / T) (he0 : 0 ≤ e) (he : e ≤ T) (hr : r < Rn) (hk : k ≤ J) :
    ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s ≤ T ^ (r + s) * (R / T) ^ J := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by
    have := (le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr : k ≤ r
  · have hd : ((r.descFactorial k : ℕ) : ℝ) ≤ R ^ k := by
      have h1 : r.descFactorial k ≤ r ^ k := Nat.descFactorial_le_pow r k
      have h2 : r ^ k ≤ Rn ^ k := Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk : R ^ k = (R / T) ^ k * T ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow : T ^ (r - k) * T ^ k = T ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s
        ≤ R ^ k * T ^ (r - k) * T ^ s := by
          have h1 := pow_le_pow_left₀ he0 he (r - k)
          have h2 := pow_le_pow_left₀ he0 he s
          have h3 : 0 ≤ R ^ k := pow_nonneg hR0 k
          have h4 : 0 ≤ T ^ (r - k) := by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R / T) ^ k * (T ^ (r - k) * T ^ k) * T ^ s := by rw [hRk]; ring
      _ = (R / T) ^ k * T ^ (r + s) := by rw [hpow, pow_add]; ring
      _ ≤ (R / T) ^ J * T ^ (r + s) := by
          gcongr
      _ = T ^ (r + s) * (R / T) ^ J := by ring
  · have hd : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have : 0 ≤ T ^ (r + s) * (R / T) ^ J := by positivity
    simpa using this

abbrev norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) (i j : Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  have he := norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_emb_star, Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le







end A004432Det.Size

end

/- ELEM/Divisibility/Det.lean -/
section

open Matrix

namespace A004432Det.Divisibility

abbrev det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin R × Fin S ≃ Lex (Fin R × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _

abbrev det_submatrix_mul_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ} {ι : Type*}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0)
    (M : Matrix (Fin R × Fin S) ι K) (f : Fin R × Fin S → ι) :
    ((U * M).submatrix id f).det = (M.submatrix id f).det := by
  have h : (U * M).submatrix id f = U * M.submatrix id f := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_mul, det_eq_one_of_fst_unitriangular U hdiag hlow, one_mul]

abbrev pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Rows.lean -/
section

open Polynomial QuadraticAlgebra Finset

namespace A004432Det.Divisibility

section poly

variable {K : Type*} [CommRing K]

abbrev iterate_derivative_add' (k : ℕ) (a b : K[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  simp_rw [← Module.End.pow_apply, map_add]

abbrev pow_dvd_eval_iterate_derivative (p : ℕ) {z t : K} (hz : (p : K) ∣ z ^ p - t) :
    ∀ (h k : ℕ) (G : K[X]), (p : K) ^ h ∣ (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))

abbrev expand_row (p r s h : ℕ) (hph : p * h ≤ r) (t : K) :
    C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h =
      ∑ i ∈ range (h + 1), C ((-1) ^ i * (h.choose i : K) * t ^ (s + i)) * X ^ (r - p * i) := by
  rw [show (X ^ p - C t : K[X]) = -C t + X ^ p by ring, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi : p * i ≤ p * h := Nat.mul_le_mul_left p hih
  have hsplit : r - p * i = (r - p * h) + p * (h - i) := by
    rw [Nat.mul_sub]
    generalize p * i = a at *
    generalize p * h = b at *
    omega
  rw [hsplit]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]
  ring

abbrev eval_iterate_derivative_row (p r s h k : ℕ) (hph : p * h ≤ r) (z t : K) :
    (derivative^[k] (C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h + 1), (-1) ^ i * (h.choose i : K) *
        (((r - p * i).descFactorial k : ℕ) * z ^ (r - p * i - k) * t ^ (s + i)) := by
  rw [expand_row p r s h hph, iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C,
    eval_mul, eval_natCast, eval_pow, eval_X]
  ring

end poly

def hgt (p S r s : ℕ) : ℕ := min (r / p) (S - 1 - s)

abbrev mul_hgt_le (p S r s : ℕ) : p * hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)

def Umat (K : Type*) [CommRing K] (R S p : ℕ) : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2 : ℕ) ≤ b.2 ∧ (b.2 : ℕ) - a.2 ≤ hgt p S a.1 a.2 ∧ (b.1 : ℕ) + p * ((b.2 : ℕ) - a.2) = a.1
    then (-1) ^ ((b.2 : ℕ) - a.2) * ((hgt p S a.1 a.2).choose ((b.2 : ℕ) - a.2) : K) else 0

abbrev Umat_diag (K : Type*) [CommRing K] (R S p : ℕ) (a : Fin R × Fin S) :
    Umat K R S p a a = 1 := by
  simp [Umat]

abbrev Umat_low (K : Type*) [CommRing K] (R S p : ℕ) (hp : 0 < p) (a b : Fin R × Fin S)
    (hab : a ≠ b) (hlt : ¬ (b.1 < a.1)) : Umat K R S p a b = 0 := by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases Nat.eq_zero_or_pos ((b.2 : ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0, mul_zero, add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have : 0 < p * ((b.2 : ℕ) - a.2) := Nat.mul_pos hp h0
    show (b.1 : ℕ) < a.1
    omega

variable (q R : ℕ)

noncomputable def Mtil (p : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) := fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)

abbrev sum_fst_Umat_mul (p : ℕ) (rs : Row R) (zk : Col q R) (y : Fin (Sof R)) :
    ∑ x : Fin R, Umat (OK (cq q)) R (Sof R) p rs (x, y) * M q R (x, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p (Sof R) rs.1 rs.2).choose ((y : ℕ) - rs.2) : OK (cq q)) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            node q R zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]

abbrev Umat_mul_M (p : ℕ) : Umat (OK (cq q)) R (Sof R) p * M q R = Mtil q R p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]

  set F : ℕ → OK (cq q) := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : OK (cq q)) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          node q R zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * star (node q R zk.1) ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ Sof R := by
    have : h ≤ Sof R - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range (Sof R) := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega

abbrev minor_eq_det_Mtil {p : ℕ} (hp : 0 < p) (f : Row R → Col q R) :
    minor q R f = ((Mtil q R p).submatrix id f).det := by
  rw [minor, ← Umat_mul_M q R p, det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]

abbrev pow_dvd_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p) (f : Row R → Col q R) :
    (p : OK (cq q)) ^ (∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ minor q R f := by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i : Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _


end A004432Det.Divisibility

end

/- ELEM/Divisibility/Count.lean -/
section

open Finset

namespace A004432Det.Divisibility

abbrev two_mul_sum_range_id_real (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

abbrev two_mul_sum_min_ge (k S : ℕ) :
    2 * (S : ℝ) * k - (k : ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S, ((min k j : ℕ) : ℝ) := by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S, ((min k j : ℕ) : ℝ) = ∑ j ∈ range S, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    rw [this, two_mul_sum_range_id_real]
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k, ((min k j : ℕ) : ℝ) = ∑ j ∈ range k, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S, ((min k j : ℕ) : ℝ) = ∑ j ∈ Ico k S, (k : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1, h2, mul_add, two_mul_sum_range_id_real, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _

abbrev floor_sum_ge (p : ℕ) (hp : 0 < p) (R : ℕ) :
    (R : ℝ) * ((R : ℝ) - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0 : 0 ≤ ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : ((R : ℝ) - p) < 0 := by
        have : (R : ℝ) < p := by exact_mod_cast hRp
        linarith
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRp
      have hm : m < p + m := by omega
      have ihm := ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p, ((x / p : ℕ) : ℝ) = 0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx), Nat.cast_zero]
      have hstep : ∀ x : ℕ, (((p + x) / p : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := fun x => by
        rw [add_comm p x, Nat.add_div_right x hp, Nat.cast_add, Nat.cast_one]
      rw [hzero, sum_congr rfl fun x _ => hstep x, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add]
      nlinarith

abbrev sum_range_sq_le (R : ℕ) : ∑ r ∈ range R, ((r : ℝ)) ^ 2 ≤ (R : ℝ) ^ 3 / 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev sum_range_le (R : ℕ) : ∑ r ∈ range R, (r : ℝ) ≤ (R : ℝ) ^ 2 / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith


end A004432Det.Divisibility

end

/- ELEM/Primes/Numerics.lean -/
section

namespace A004432Det.Primes

open Real

abbrev log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

abbrev log_four_lt_three_halves : log 4 < 3 / 2 := by
  rw [log_four_eq]
  linarith [log_two_lt_d9]

abbrev log_three_lt : log 3 < 5 / 3 * log 2 := by
  have h : log ((3 : ℝ) ^ 3) < log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev log_five_lt : log 5 < 7 / 3 * log 2 := by
  have h : log ((5 : ℝ) ^ 3) < log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev three_halves_lt_log_seven : 3 / 2 < log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3 : exp 3 < 49 := by
    have he : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1 := exp_one_lt_d9
    have h0 := (exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 49 := by norm_num
  have hsq : exp (3 / 2) ^ 2 = exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]

end A004432Det.Primes

end

/- ELEM/Primes/Theta.lean -/
section

namespace A004432Det.Primes

open Real Finset

abbrev theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)

abbrev sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p


end A004432Det.Primes

end

/- ELEM/Primes/SumLogDivSq.lean -/
section

namespace A004432Det.Primes

open Real Finset

noncomputable def sumLogDivSqBound : ℝ :=
  log 2 / 4 + log 3 / 9 + log 5 / 25 + (log 5 + 1) / 10

abbrev sumLogDivSqBound_lt : sumLogDivSqBound < 2 / 3 := by
  unfold sumLogDivSqBound
  linarith [log_three_lt, log_five_lt, log_two_lt_d9]

abbrev two_mul_log_div_sq_le {n : ℝ} (hn : 7 ≤ n) :
    2 * (log n / n ^ 2) ≤ (log (n - 2) + 1) / (n - 2) - (log n + 1) / n := by
  have ha : 0 < n - 2 := by linarith
  have hn0 : 0 < n := by linarith

  have h1 : (n - 2) * log n - 2 ≤ (n - 2) * log (n - 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h' : n / (n - 2) - 1 = 2 / (n - 2) := by field_simp; ring
    rw [h'] at h
    have h'' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith

  have hl : 3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2 : n ≤ (n - 2) * log n := by nlinarith
  have key : (n - 2) * ((n - 2) * (2 * log n + (log n + 1) * n)) ≤
      (n - 2) * ((log (n - 2) + 1) * n ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key' : (n - 2) * (2 * log n + (log n + 1) * n) ≤ (log (n - 2) + 1) * n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq : (2 * log n + (log n + 1) * n) / n ^ 2 ≤ (log (n - 2) + 1) / (n - 2) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he : (2 * log n + (log n + 1) * n) / n ^ 2 = 2 * (log n / n ^ 2) + (log n + 1) / n := by
    field_simp
  linarith

abbrev sum_odd_tail_le (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 ≤
      (log 5 + 1) / 10 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 5 : ℕ) : ℝ) + 1) / ((2 * k + 5 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 7 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 7 : ℕ) : ℝ) - 2 = ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 5 : ℕ) : ℝ) = ((2 * k + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 5 + 1) / 5 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith

abbrev sum_log_div_sq_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ sumLogDivSqBound := by
  set f : ℕ → ℝ := fun p => log (p : ℝ) / (p : ℝ) ^ 2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K := s.sup id + 1
  set img := (range K).image (fun k => 2 * k + 7)
  have hsub : s ⊆ {2, 3, 5} ∪ img := by
    intro p hp
    have hpp := hs p hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35 : p = 3 ∨ p = 5
      · rcases h35 with h | h <;> simp [h]
      · have h7 : 7 ≤ p := by
          have h2le := hpp.two_le
          obtain ⟨j, hj⟩ := hodd
          push Not at h35
          have h4 : p ≠ 4 := by omega
          have h6 : p ≠ 6 := by omega
          omega
        apply Finset.mem_union_right
        simp only [img, Finset.mem_image, Finset.mem_range]
        obtain ⟨j, hj⟩ := hodd
        refine ⟨(p - 7) / 2, by omega, by omega⟩
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) img := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img, Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp at ha
  have hinj : Set.InjOn (fun k => 2 * k + 7) (range K : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ {2, 3, 5} ∪ img, f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), f p + ∑ p ∈ img, f p := sum_union hdisj
    _ = (log 2 / 4 + log 3 / 9 + log 5 / 25) +
          ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4 + log 3 / 9 + log 5 / 25) + (log 5 + 1) / 10 := by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound := by unfold sumLogDivSqBound; ring




end A004432Det.Primes

end

/- ELEM/Divisibility/Main.lean -/
section

open Finset Real

namespace A004432Det.Divisibility


variable (q R : ℕ)


end A004432Det.Divisibility

namespace A004432Det


end A004432Det

end

/- ELEM/Primes/Mertens.lean -/
section

namespace A004432Det.Primes

open Nat hiding log
open Real Finset













end A004432Det.Primes

end

/- ELEM/Primes/LemmaTwo.lean -/
section

namespace A004432Det.Primes




end A004432Det.Primes

end

namespace A004432Det


end A004432Det

namespace A004432PrimeObstructions

open OMA.S_oeis_a004432




end A004432PrimeObstructions

namespace A004432DetComparison

open Real





end A004432DetComparison

namespace A004432PrimeMass

open Classical Finset Real

def Inert (n p : ℕ) : Prop := ∀ r : ZMod p, r^2 ≠ -(n : ZMod p) + 0*r

def Split (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+(n : ZMod p)=0

noncomputable def weight (p : ℕ) : ℝ := log (p:ℝ)/p


open Classical in

open Classical in
noncomputable def splitIndicator (n p : ℕ) : ℝ := if Split n p then 1 else 0

noncomputable def splitInterval (n L R : ℕ) : ℝ :=
  ∑ p ∈ Ioc L R, weight p * splitIndicator n p




open Classical in







end A004432PrimeMass

namespace A004432PrimeMass

open Finset Real A004432DetComparison


end A004432PrimeMass

namespace A004432DetEnd

open OMA.S_oeis_a004432 A004432PrimeMass Real








end A004432DetEnd

theorem OMA.solution : OMA.R_oeis_a004432_R2.H4 := by
  intro s hl hu hf
  exact A004432FactorSieve.coverage_of_trees A004432FactorSieve.complete_tree_checks hl hu true hf

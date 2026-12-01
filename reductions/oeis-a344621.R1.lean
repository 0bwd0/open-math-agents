import OMAStatements.S_oeis_a344621

/-!
# Prescribed quadratic characters of the Pythagorean coordinates

Zhi-Wei Sun proposed OEIS A344621 in 2021. The Lean statement was registered
by @coleman415. The question asks for three positive quadratic nonresidues
2a, a^2-1 and a^2+1 smaller than every prime p>3120. Li and Wang compute
unrestricted counts using Jacobi sums (doi:10.1142/S1793042126500247).

For each height bound B, one can choose a single integer parameter a and
realize every prescribed combination of signs on its three coordinates.
Each sign combination occurs throughout an arithmetic progression with
infinitely many primes. On all these progressions the linear coordinate
at every rational parameter of height at most B is a square in the
finite field (also for negative numerators). In particular the progression
with all signs negative has an actual larger integral witness, the same
one throughout, while every rational parameter of the prescribed height
fails. This directly distinguishes the height question from counting
unrestricted points over the field.

Take an odd M divisible by all small odd numbers, put t=4M-1 and a=2tM^2.
The moduli t and a^2-1 are 3 modulo 4, while a^2+1 is 5 modulo 8.
On primes p=1 modulo 8, the residues 1 and -1 at the first two odd moduli,
and 1 and 2 at the third, give independent signs by quadratic reciprocity.
The moduli also allow p=1 modulo M, so the small numerators and denominators
are quadratic residues. The Chinese remainder theorem and Dirichlet's
theorem give the required infinite progressions. For the density question, one can construct k parameters with all 8^k simultaneous
Jacobi sign patterns. At each step the new odd factors t, a²−1 and a²+1
are coprime to the old modulus and to one another. The simultaneous character
on the units modulo the resulting modulus is a surjective group homomorphism,
so every sign pattern has the same number of residue classes. Only seven
of the eight patterns at each parameter fail to give three nonresidues.
Consequently, above a fixed cutoff, exceptional primes occupy at most a
(7/8)^k fraction of reduced classes. The exact finite sieve is unconditional.

The theorem exceptional_primes_density_zero takes the ordinary prime number
theorem for each single fixed reduced residue class as its explicit analytic
input. It derives a relative natural density of zero for the exceptional
primes. See K. Kedlaya, Notes on Analytic Number Theory, section 4.4,
https://kskedlaya.org/ant/chap-primes-in-ap.html. The modulus at depth k is
at most 16^(15^k) and is itself a sufficient cutoff. Given the classical
Brun–Titchmarsh upper bound on primes in one reduced class for modulus at
most sqrt(X), quantitative_exception_bound gives O(X/(log X)^(1+1/21))
exceptional primes below X. See H. L. Montgomery and R. C. Vaughan,
The large sieve (1973), https://doi.org/10.1112/S0025579300004708.
The assertion for every
prime greater than 3120 remains open.
-/

namespace OMA.NonresidueParameters

theorem product_odd (n : ℕ) : Odd ((Nat.rec (motive := fun _ => ℕ) 1 (fun j acc => acc*(2*j+1))) n) := by
  induction n with
  | zero => decide
  | succ n ih => exact ih.mul ⟨n,rfl⟩

theorem product_contains {n j : ℕ} (hj : j < n) : 2*j+1 ∣ (Nat.rec (motive := fun _ => ℕ) 1 (fun j acc => acc*(2*j+1))) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (show j ≤ n by omega) with rfl | lt
    · exact dvd_mul_left _ _
    · exact (ih lt).trans (dvd_mul_right _ _)

theorem available_modulus (B : ℕ) : ∃ M : ℕ, Odd M ∧
    ∀ r : ℕ, Odd r → r ≤ B^2+1 → r ∣ M := by
  refine ⟨(Nat.rec (motive := fun _ => ℕ) 1 (fun j acc => acc*(2*j+1))) (B^2+2),product_odd _,?_⟩
  intro r ro hb
  obtain ⟨j,rfl⟩ := ro
  exact product_contains (j := j) (n := B^2+2) (by omega)

theorem join_classes {m n x y : ℕ} (co : m.Coprime n) (cx : x.Coprime m) (cy : y.Coprime n) :
    ∃ z : ℕ, z.Coprime (m*n) ∧ z ≡ x [MOD m] ∧ z ≡ y [MOD n] := by
  let z := Nat.chineseRemainder co x y
  obtain ⟨l,r⟩ := z.property
  have c1 : Nat.Coprime z.val m := l.gcd_eq.trans cx
  have c2 : Nat.Coprime z.val n := r.gcd_eq.trans cy
  exact ⟨z.val,c1.mul_right c2,l,r⟩

theorem unit_choice {m : ℕ} (hm : 0 < m) (b : Bool) : ((fun (m : ℕ) (b : Bool) => if b then m-1 else 1) m b).Coprime m := by
  cases b with
  | false => exact Nat.coprime_one_left _
  | true => exact (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)

theorem one_class_symbol {p r : ℕ} (eq : p ≡ 1 [MOD r]) : jacobiSym p r = 1 := by
  have he : (p:ℤ) ≡ 1 [ZMOD (r:ℤ)] := by exact_mod_cast eq
  exact (jacobiSym.mod_left' he).trans (jacobiSym.one_left _)

theorem minus_class_symbol {p r : ℕ} (ro : Odd r) (eq : p ≡ r-1 [MOD r]) :
    jacobiSym p r = ZMod.χ₄ r := by
  have rp := Odd.pos ro
  have plus := eq.add_right 1
  rw [show r-1+1=r by omega] at plus
  have div : r ∣ p+1 := Nat.modEq_zero_iff_dvd.mp (plus.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  obtain ⟨v,hv⟩ := div
  have ez : (p:ℤ)+1=(r:ℤ)*v := by exact_mod_cast hv
  have he : (p:ℤ) ≡ -1 [ZMOD (r:ℤ)] := Int.modEq_iff_dvd.mpr ⟨-(v:ℤ),by linarith⟩
  exact (jacobiSym.mod_left' he).trans (jacobiSym.at_neg_one ro)

theorem signed_at_three {p r : ℕ} (p4 : p%4=1) (r4 : r%4=3) (b : Bool)
    (eq : p ≡ (fun (m : ℕ) (b : Bool) => if b then m-1 else 1) r b [MOD r]) : jacobiSym r p = (fun (b : Bool) => if b then (-1:ℤ) else 1) b := by
  have ro : Odd r := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ro p4]
  cases b with
  | false => exact one_class_symbol eq
  | true => exact (minus_class_symbol ro eq).trans (ZMod.χ₄_nat_three_mod_four r4)

theorem signed_at_five {p r : ℕ} (p4 : p%4=1) (r8 : r%8=5) (b : Bool)
    (eq : p ≡ (if b then 2 else 1) [MOD r]) : jacobiSym r p = (fun (b : Bool) => if b then (-1:ℤ) else 1) b := by
  have ro : Odd r := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ro p4]
  cases b with
  | false => exact one_class_symbol eq
  | true =>
    have he : (p:ℤ) ≡ 2 [ZMOD (r:ℤ)] := by exact_mod_cast eq
    rw [jacobiSym.mod_left' he,jacobiSym.at_two ro,ZMod.χ₈_nat_mod_eight,r8]
    decide

end OMA.NonresidueParameters

namespace OMA.NonresidueParameters

theorem parameter_moduli {M : ℕ} (om : Odd M) :
    let t := 4*M-1
    let a := 2*t*M^2
    let u := a^2-1
    let v := a^2+1
    0 < t ∧ 1 < a ∧ t%4=3 ∧ u%4=3 ∧ v%8=5 ∧
    (8*M).Coprime t ∧ (8*M*t).Coprime u ∧ (8*M*t*u).Coprime v := by
  dsimp only
  let t := 4*M-1
  let a := 2*t*M^2
  change 0 < t ∧ 1 < a ∧ t%4=3 ∧ (a^2-1)%4=3 ∧ (a^2+1)%8=5 ∧
    (8*M).Coprime t ∧ (8*M*t).Coprime (a^2-1) ∧ (8*M*t*(a^2-1)).Coprime (a^2+1)
  have mpos := Odd.pos om
  have tp : 0 < t := by dsimp [t]; omega
  have t3 : t%4=3 := by dsimp [t]; omega
  have ot : Odd t := Nat.odd_iff.mpr (by omega)
  have sodd : Odd (t*M^2) := ot.mul om.pow
  obtain ⟨j,hj⟩ := sodd
  have val : a=4*j+2 := by dsimp [a]; nlinarith
  have a2 : a^2=8*(2*j^2+2*j)+4 := by rw [val]; ring
  have ou : Odd (a^2-1) := Nat.odd_iff.mpr (by omega)
  have ov : Odd (a^2+1) := Nat.odd_iff.mpr (by omega)
  have cu : (a^2-1).Coprime (a^2) :=
    (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
  have cv : (a^2+1).Coprime (a^2) := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have dm : M ∣ a^2 := ⟨4*t^2*M^3,by dsimp [a]; ring⟩
  have dt : t ∣ a^2 := ⟨4*t*M^4,by dsimp [a]; ring⟩
  have mt : M.Coprime t :=
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ 4*M)).mpr (Nat.coprime_one_left _)).symm.of_dvd_left
      (dvd_mul_left _ _)
  have near : a^2+1 ≡ 2 [MOD a^2-1] := by
    rw [show a^2+1=(a^2-1)+2 by omega]
    simp [Nat.ModEq]
  have uv : (a^2-1).Coprime (a^2+1) :=
    Nat.Coprime.symm (show Nat.Coprime (a^2+1) (a^2-1) from near.gcd_eq.trans ou.coprime_two_left)
  have mu := cu.symm.of_dvd_left dm
  have tu := cu.symm.of_dvd_left dt
  have mv := cv.symm.of_dvd_left dm
  have tv := cv.symm.of_dvd_left dt
  exact ⟨tp,by omega,t3,by omega,by omega,(ot.coprime_two_left.pow_left 3).mul_left mt,
    ((ou.coprime_two_left.pow_left 3).mul_left mu).mul_left tu,
    (((ov.coprime_two_left.pow_left 3).mul_left mv).mul_left tv).mul_left uv⟩

theorem signed_progression {M : ℕ} (om : Odd M) (b1 b2 b3 : Bool) :
    let t := 4*M-1
    let a := 2*t*M^2
    let u := a^2-1
    let v := a^2+1
    let m := 8*M*t*u*v
    ∃ z : ℕ, 0 < m ∧ z.Coprime m ∧ ∀ p : ℕ, p ≡ z [MOD m] →
      p%8=1 ∧ p ≡ 1 [MOD M] ∧ p ≡ (fun (m : ℕ) (b : Bool) => if b then m-1 else 1) t b1 [MOD t] ∧
      p ≡ (fun (m : ℕ) (b : Bool) => if b then m-1 else 1) u b2 [MOD u] ∧ p ≡ (if b3 then 2 else 1) [MOD v] := by
  dsimp only
  let t := 4*M-1
  let a := 2*t*M^2
  let u := a^2-1
  let v := a^2+1
  obtain ⟨tp,ap,t3,u3,v5,ct,cu,cv⟩ := parameter_moduli om
  change (8*M).Coprime t at ct
  change (8*M*t).Coprime u at cu
  change (8*M*t*u).Coprime v at cv
  change u%4=3 at u3
  change v%8=5 at v5
  have up : 0 < u := by omega
  have vp : 0 < v := by omega
  obtain ⟨s,cs,s8,sM⟩ := join_classes (om.coprime_two_left.pow_left 3) (by decide : Nat.Coprime 1 8) (Nat.coprime_one_left M)
  obtain ⟨r,cr,rs,rt⟩ := join_classes ct cs (unit_choice tp b1)
  obtain ⟨q,cq,qr,qu⟩ := join_classes cu cr (unit_choice up b2)
  have vv : Nat.Coprime (if b3 then 2 else 1) v := by
    cases b3
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  obtain ⟨z,cz,zq,zv⟩ := join_classes cv cq vv
  have pos := Odd.pos om
  refine ⟨z,by change 0 < 8*M*t*u*v; positivity,cz,?_⟩
  intro p pc
  have pz := (pc.of_dvd (dvd_mul_right _ _)).trans zq
  have pq := (pz.of_dvd (dvd_mul_right _ _)).trans qr
  have pr := (pq.of_dvd (dvd_mul_right _ _)).trans rs
  exact ⟨(pr.of_dvd (dvd_mul_right _ _)).trans s8,(pr.of_dvd (dvd_mul_left _ _)).trans sM,
    (pq.of_dvd (dvd_mul_left _ _)).trans rt,(pz.of_dvd (dvd_mul_left _ _)).trans qu,
    (pc.of_dvd (dvd_mul_left _ _)).trans zv⟩

end OMA.NonresidueParameters

namespace OMA.NonresidueParameters
open OMA.S_oeis_a344621

theorem two_positive {p : ℕ} (eq : p%8=1) : jacobiSym 2 p=1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_mod_eight,eq]
  decide

theorem small_inputs_positive {B p M : ℕ} (p8 : p%8=1) (hM : p ≡ 1 [MOD M])
    (allOdd : ∀ q : ℕ, Odd q → q ≤ B^2+1 → q ∣ M) :
    ∀ n : ℕ, 0 < n → n ≤ B^2+1 → jacobiSym n p=1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro np nb
    rcases Nat.even_or_odd n with ⟨j,eq⟩ | odd
    · have pos : 0 < j := by omega
      have h := ih j (by omega) pos (by omega)
      rw [show n=2*j by omega,Nat.cast_mul,Nat.cast_two,jacobiSym.mul_left,two_positive p8,h,mul_one]
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' odd (by omega : p%4=1)]
      exact one_class_symbol (hM.of_dvd (allOdd n odd nb))

theorem bounded_rationals_square {B p : ℕ} (hp : p.Prime) (p8 : p%8=1)
    (small : ∀ n : ℕ, 0 < n → n ≤ B^2+1 → jacobiSym n p=1)
    (Bp : B < p) (c : ℤ) (d : ℕ) (s : ZMod p) (hc : c.natAbs ≤ B) (hd : 0 < d) (hb : d ≤ B)
    (eq : (d:ZMod p)*s=c) : IsSquare (2*s) := by
  let : Fact p.Prime := ⟨hp⟩
  have bs : B ≤ B^2+1 := by nlinarith [sq_nonneg ((B:ℤ)-1)]
  have root (n : ℕ) (np : 0 < n) (nb : n ≤ B) : IsSquare (n:ZMod p) := by
    simpa only [Int.cast_natCast] using ZMod.isSquare_of_jacobiSym_eq_one (small n np (nb.trans bs))
  have q2 : IsSquare (2:ZMod p) := by
    simpa only [Int.cast_ofNat] using ZMod.isSquare_of_jacobiSym_eq_one (two_positive p8)
  have total : IsSquare (c:ZMod p) := by
    cases c with
    | ofNat n =>
      cases n with
      | zero => simp
      | succ n =>
        change IsSquare (((n+1:ℕ):ℤ):ZMod p)
        rw [Int.cast_natCast]
        exact root (n+1) (Nat.succ_pos _) hc
    | negSucc n =>
      have nq : IsSquare (-1:ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
      have ab := root (n+1) (by omega) hc
      simpa only [Int.cast_negSucc,Nat.cast_add,Nat.cast_one,neg_one_mul] using nq.mul ab
  have dn : (d:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hd (hb.trans_lt Bp)
  have ident : 2*s=2*(c:ZMod p)/(d:ZMod p) := by rw [← eq]; field_simp
  rw [ident]
  exact (q2.mul total).div (root d hd hb)

theorem all_signs_at_one_parameter (B : ℕ) :
    ∃ a : ℕ, 1 < a ∧ ∀ b1 b2 b3 : Bool, ∃ m z : ℕ, 0 < m ∧ z.Coprime m ∧
      ∀ p : ℕ, p.Prime → max 3120 (max B (a^2+1)) < p → p ≡ z [MOD m] →
        jacobiSym (2*a : ℕ) p=(fun (b : Bool) => if b then (-1:ℤ) else 1) b1 ∧ jacobiSym (a^2-1 : ℕ) p=(fun (b : Bool) => if b then (-1:ℤ) else 1) b2 ∧
        jacobiSym (a^2+1 : ℕ) p=(fun (b : Bool) => if b then (-1:ℤ) else 1) b3 ∧
        ∀ c : ℤ, ∀ d : ℕ, ∀ s : ZMod p, c.natAbs ≤ B → 0 < d → d ≤ B →
        (d:ZMod p)*s=c → IsSquare (2*s) := by
  obtain ⟨M,om,covers⟩ := available_modulus B
  let t := 4*M-1
  let a := 2*t*M^2
  obtain ⟨tp,ap,t3,u3,v5,_,_,_⟩ := parameter_moduli om
  refine ⟨a,ap,?_⟩
  intro b1 b2 b3
  obtain ⟨z,mp,cz,prop⟩ := signed_progression om b1 b2 b3
  refine ⟨_,z,mp,cz,?_⟩
  intro p hp high congr
  obtain ⟨p8,pM,pt,pu,pv⟩ := prop p congr
  have p4 : p%4=1 := by omega
  have l := signed_at_three p4 t3 b1 pt
  have mid := signed_at_three p4 u3 b2 pu
  have hyp := signed_at_five p4 v5 b3 pv
  have mpos := Odd.pos om
  have Mle : M < p := by
    have m2 : M ≤ M^2 := Nat.le_self_pow (by decide) M
    have aM : M ≤ a := by dsimp [a]; nlinarith [Nat.le_mul_of_pos_left (M^2) (show 0 < 2*t by positivity)]
    have aa : a ≤ a^2 := Nat.le_self_pow (by decide) a
    exact lt_of_le_of_lt (aM.trans aa) (by omega)
  have co : M.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mpos Mle)).symm
  have one := jacobiSym.eq_one_or_neg_one (show (M:ℤ).gcd p=1 by simpa using co)
  have linear : jacobiSym (2*a : ℕ) p=(fun (b : Bool) => if b then (-1:ℤ) else 1) b1 := by
    rw [show 2*a=2^2*(t*M^2) by dsimp [a]; ring,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.pow_left,
      jacobiSym.pow_left,two_positive p8]
    change jacobiSym t p=(fun (b : Bool) => if b then (-1:ℤ) else 1) b1 at l
    rcases one with h | h <;> norm_num [h,l]
  exact ⟨linear,mid,hyp,bounded_rationals_square hp p8 (small_inputs_positive p8 pM covers) (by omega)⟩

end OMA.NonresidueParameters

namespace OMA.NonresidueParameters
open OMA.S_oeis_a344621

theorem nonresidue_of_symbol {p r : ℕ} (hp : p.Prime) (rp : 0 < r) (rb : r < p)
    (h : jacobiSym r p = -1) : IsSmallNonresidue p r := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  exact ⟨rp,rb,(legendreSym.eq_neg_one_iff' p).mp h⟩

private theorem periodic_symbol {m x y r : ℕ} (ox : Odd x) (oy : Odd y)
    (h : x ≡ y [MOD m]) (d : 4*r ∣ m) : jacobiSym r x = jacobiSym r y := by
  rw [jacobiSym.mod_right' r ox,jacobiSym.mod_right' r oy]
  exact congrArg (jacobiSym r) (h.of_dvd d)

private theorem extend_signs {M x : ℕ} (om : Odd M) (cx : x.Coprime (16*M)) (x4 : x%4=1)
    (b : Fin 3 → Bool) :
    let t := 4*M-1
    let a := 2*t*M^2
    let u := a^2-1
    let v := a^2+1
    let N := M^2*t*u*v
    ∃ z : ℕ, z.Coprime (16*N) ∧ z ≡ x [MOD 16*M] ∧ z%4=1 ∧
      ∀ j : Fin 3, jacobiSym (![2*a,u,v] j : ℕ) z = (fun (b : Bool) => if b then (-1:ℤ) else 1) (b j) := by
  let t := 4*M-1
  let a := 2*t*M^2
  let u := a^2-1
  let v := a^2+1
  change ∃ z : ℕ, z.Coprime (16*(M^2*t*u*v)) ∧ z ≡ x [MOD 16*M] ∧ z%4=1 ∧ _
  obtain ⟨tp,ap,t3,u3,v5,ct,cu,cv⟩ := parameter_moduli om
  change (8*M).Coprime t at ct
  change (8*M*t).Coprime u at cu
  change (8*M*t*u).Coprime v at cv
  change u%4=3 at u3
  change v%8=5 at v5
  have ou : Odd u := Nat.odd_iff.mpr (by omega)
  have ov : Odd v := Nat.odd_iff.mpr (by omega)
  have ot : Odd t := Nat.odd_iff.mpr (by omega)
  have extend {q : ℕ} (oq : Odd q) (co : M.Coprime q) : (16*M^2).Coprime q :=
    (oq.coprime_two_left.pow_left 4).mul_left (co.pow_left 2)
  obtain ⟨z0,_,cz0,h0⟩ := signed_progression om (b 0) (b 1) (b 2)
  obtain ⟨_,_,rt,ru,rv⟩ := h0 z0 .rfl
  have cop : (16*M^2).Coprime (t*u*v) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
    exact ⟨⟨extend ot (ct.of_dvd_left (dvd_mul_left _ _)),
      extend ou (cu.of_dvd_left ⟨8*t,by ring⟩)⟩,extend ov (cv.of_dvd_left ⟨8*t*u,by ring⟩)⟩
  have old := (Nat.coprime_mul_iff_right.mp cx)
  obtain ⟨z,cz,zx,zr⟩ := join_classes cop (old.1.mul_right (old.2.pow_right 2))
    (cz0.of_dvd_right (show t*u*v ∣ 8*M*t*u*v from ⟨8*M,by ring⟩))
  have dx : 16*M ∣ 16*M^2 := ⟨M,by ring⟩
  have zx' := zx.of_dvd dx
  have z4 : z%4=1 := Eq.trans (zx'.of_dvd (show 4 ∣ 16*M from ⟨4*M,by ring⟩)) x4
  have zt := (zr.of_dvd (show t ∣ t*u*v from ⟨u*v,by ring⟩)).trans rt
  have zu := (zr.of_dvd (show u ∣ t*u*v from ⟨t*v,by ring⟩)).trans ru
  have zv := (zr.of_dvd (dvd_mul_left _ _)).trans rv
  have ht := signed_at_three z4 t3 (b 0) zt
  have hu := signed_at_three z4 u3 (b 1) zu
  have hv := signed_at_five z4 v5 (b 2) zv
  have zm : M.Coprime z := (cz.of_dvd_right (show M ∣ 16*M^2*(t*u*v) from ⟨16*M*(t*u*v),by ring⟩)).symm
  have z2 : Nat.Coprime 2 z := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have hlin : jacobiSym (2*a : ℕ) z = (fun (b : Bool) => if b then (-1:ℤ) else 1) (b 0) := by
    rw [show 2*a=2^2*(t*M^2) by dsimp [a]; ring,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.mul_left,
      jacobiSym.sq_one' (by exact z2 : (2:ℤ).gcd z=1),
      jacobiSym.sq_one' (by simpa using zm : (M:ℤ).gcd z=1)]
    simpa using ht
  refine ⟨z,by convert cz using 1; ring,zx',z4,?_⟩
  intro j
  fin_cases j
  · exact hlin
  · exact hu
  · exact hv

/-- Arbitrarily many fixed parameters with jointly independent signs in a single modulus. -/
theorem independent_parameters (k : ℕ) :
    ∃ (M : ℕ) (A : Fin k → ℕ), Odd M ∧ 16*M ≤ 16^(15^k) ∧
      (∀ i, 1 < A i ∧ ∀ j : Fin 3, 4*(![2*A i,(A i)^2-1,(A i)^2+1] j) ∣ 16*M) ∧
      ∀ b : Fin k → Fin 3 → Bool, ∃ x : ℕ, x.Coprime (16*M) ∧ x%4=1 ∧
        ∀ i j, jacobiSym (![2*A i,(A i)^2-1,(A i)^2+1] j : ℕ) x = (fun (b : Bool) => if b then (-1:ℤ) else 1) (b i j) := by
  induction k with
  | zero => exact ⟨1,Fin.elim0,by decide,by decide,fun i => i.elim0,fun _ => ⟨1,by decide,by decide,fun i => i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨M,A,om,grow,coord,signs⟩ := ih
    let t := 4*M-1
    let a := 2*t*M^2
    let u := a^2-1
    let v := a^2+1
    let N := M^2*t*u*v
    obtain ⟨_,ap,t3,u3,v5,_,_,_⟩ := parameter_moduli om
    change 1 < a at ap
    change t%4=3 at t3
    change u%4=3 at u3
    change v%8=5 at v5
    have ot : Odd t := Nat.odd_iff.mpr (by omega)
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have ov : Odd v := Nat.odd_iff.mpr (by omega)
    have div : 16*M ∣ 16*N := ⟨M*t*u*v,by dsimp [N];ring⟩
    have tbound : t ≤ 4*M := Nat.sub_le _ _
    have abound : a ≤ 8*M^3 := by dsimp [a];nlinarith [Nat.mul_le_mul_right (2*M^2) tbound]
    have am : 1 ≤ a^2 := by have := Nat.pow_le_pow_left (by omega : 1 ≤ a) 2;simpa using this
    have vbound : u*v ≤ a^4 := by dsimp [u,v];zify [am];nlinarith [sq_nonneg (a:ℤ)]
    have step : 16*N ≤ (16*M)^15 := calc
      16*N = 16*M^2*t*(u*v) := by dsimp [N];ring
      _ ≤ 16*M^2*(4*M)*((8*M^3)^4) := by gcongr;exact vbound.trans (Nat.pow_le_pow_left abound 4)
      _ ≤ (16*M)^15 := by ring_nf;omega
    have size : 16*N ≤ 16^(15^(k+1)) := calc
      16*N ≤ (16*M)^15 := step
      _ ≤ (16^(15^k))^15 := Nat.pow_le_pow_left grow 15
      _ = _ := by rw [← pow_mul,pow_succ 15 k]
    refine ⟨N,Fin.cons a A,(((om.pow.mul ot).mul ou).mul ov),size,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun h => ?_) i
      · change 1 < a ∧ ∀ j : Fin 3, 4*(![2*a,u,v] j) ∣ 16*N
        refine ⟨ap,?_⟩
        intro j
        fin_cases j
        · change 4*(2*a) ∣ 16*N
          exact ⟨u*v,by dsimp [N,a];ring⟩
        · change 4*u ∣ 16*N
          exact ⟨4*M^2*t*v,by dsimp [N];ring⟩
        · change 4*v ∣ 16*N
          exact ⟨4*M^2*t*u,by dsimp [N];ring⟩
      · exact ⟨(coord h).1,fun j => ((coord h).2 j).trans div⟩
    · intro b
      obtain ⟨x,cx,x4,hx⟩ := signs (fun i => b i.succ)
      obtain ⟨z,cz,zx,z4,hz⟩ := extend_signs om cx x4 (b 0)
      refine ⟨z,cz,z4,?_⟩
      intro i
      refine Fin.cases hz (fun h j => ?_) i
      exact (periodic_symbol (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
        zx ((coord h).2 j)).trans (hx h j)

private theorem coordinate_character {M r : ℕ} (om : Odd M) (dr : 4*r ∣ 16*M) :
    ∃ f : (ZMod (16*M))ˣ →* ℤˣ, ∀ (x : ℕ) (cx : x.Coprime (16*M)),
      ((f (ZMod.unitOfCoprime x cx) : ℤˣ) : ℤ) = jacobiSym r x := by
  classical
  let m := 16*M
  have mp := om.pos
  have : NeZero m := ⟨by dsimp [m];omega⟩
  have dm : 2 ∣ m := ⟨8*M,by dsimp [m];ring⟩
  have odd {x : ℕ} (cx : x.Coprime m) : Odd x :=
    Nat.coprime_two_right.mp (cx.of_dvd_right dm)
  let val (x : (ZMod m)ˣ) := (x : ZMod m).val
  have cop (x : (ZMod m)ˣ) : (val x).Coprime m := ZMod.val_coe_unit_coprime x
  have unit (x : (ZMod m)ˣ) : IsUnit (jacobiSym r (val x)) := by
    apply Int.isUnit_iff.mpr
    apply jacobiSym.eq_one_or_neg_one
    simpa using (cop x).symm.of_dvd_left ((dvd_mul_left r 4).trans dr)
  let f : (ZMod m)ˣ →* ℤˣ := {
    toFun := fun x => (unit x).unit
    map_one' := by
      apply Units.ext
      rw [IsUnit.unit_spec]
      have h : val 1 ≡ 1 [MOD m] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simp [val]
      exact (periodic_symbol (odd (cop 1)) (by decide) h dr).trans (jacobiSym.one_right r)
    map_mul' := by
      intro x y
      apply Units.ext
      simp only [Units.val_mul,IsUnit.unit_spec]
      have h : val (x*y) ≡ val x*val y [MOD m] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simp [val]
      exact (periodic_symbol (odd (cop _)) ((odd (cop x)).mul (odd (cop y))) h dr).trans
        (jacobiSym.mul_right' r (odd (cop x)).pos.ne' (odd (cop y)).pos.ne') }
  refine ⟨f,?_⟩
  intro x cx
  change ((unit (ZMod.unitOfCoprime x cx)).unit : ℤ) = _
  rw [IsUnit.unit_spec]
  apply periodic_symbol (odd (cop _)) (odd cx) _ dr
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [val,ZMod.coe_unitOfCoprime]

/-- The simultaneous sign map on all reduced residue classes is a surjective group
homomorphism. Its fibers therefore have the same size, including outside 1 modulo 4. -/
theorem uniform_sign_characters (k : ℕ) :
    ∃ (M : ℕ) (A : Fin k → ℕ) (Φ : (ZMod (16*M))ˣ →* (Fin k → Fin 3 → ℤˣ)),
      Odd M ∧ 16*M ≤ 16^(15^k) ∧ (∀ i, 1 < A i ∧ (A i)^2+1 ≤ 16*M) ∧ Function.Surjective Φ ∧
      ∀ (x : ℕ) (cx : x.Coprime (16*M)) i j,
        ((Φ (ZMod.unitOfCoprime x cx) i j : ℤˣ) : ℤ) =
          jacobiSym (![2*A i,(A i)^2-1,(A i)^2+1] j : ℕ) x := by
  classical
  obtain ⟨M,A,om,grow,coord,patterns⟩ := independent_parameters k
  choose f hf using fun i j => coordinate_character om ((coord i).2 j)
  let Φ : (ZMod (16*M))ˣ →* (Fin k → Fin 3 → ℤˣ) := {
    toFun := fun x i j => f i j x
    map_one' := by funext i j; exact map_one _
    map_mul' := by intro x y;funext i j;exact map_mul _ _ _ }
  refine ⟨M,A,Φ,om,grow,fun i => ⟨(coord i).1,?_⟩,?_,fun x cx i j => hf i j x cx⟩
  · have d : 4*((A i)^2+1) ∣ 16*M := (coord i).2 2
    have ub := Nat.le_of_dvd (show 0 < 16*M by have := om.pos;omega) d
    omega
  intro s
  obtain ⟨x,cx,_,hx⟩ := patterns (fun i j => decide (s i j = -1))
  refine ⟨ZMod.unitOfCoprime x cx,?_⟩
  funext i j
  apply Units.ext
  change ((f i j (ZMod.unitOfCoprime x cx) : ℤˣ) : ℤ) = _
  rw [hf,hx]
  rcases Int.units_eq_one_or (s i j) with e|e <;> simp [e]

private theorem preimage_size {G H : Type*} [Group G] [Group H]
    (f : G →* H) (onto : Function.Surjective f) (P : H → Prop) :
    Nat.card {x : G // P (f x)} = Nat.card {y : H // P y} * Nat.card f.ker := by
  let e := Equiv.sigmaSubtypeFiberEquivSubtype f (p := fun x => P (f x)) (q := P) (fun _ => Iff.rfl)
  let e' : (Σ y : Subtype P, {x : G // f x = y.val}) ≃ (Subtype P × f.ker) :=
    (Equiv.sigmaCongrRight fun y : Subtype P => MonoidHom.fiberEquivKerOfSurjective onto y.val).trans
      (Equiv.sigmaEquivProd _ _)
  exact (Nat.card_congr (e.symm.trans e')).trans (Nat.card_prod _ _)

/-- At most seven of the eight sign vectors can fail at any parameter. -/
private theorem bad_class_count {G : Type*} [Group G] (k : ℕ)
    (f : G →* (Fin k → Fin 3 → ℤˣ)) (onto : Function.Surjective f) :
    8^k * Nat.card {x : G // ∀ i, f x i ≠ fun _ => (-1 : ℤˣ)} = 7^k * Nat.card G := by
  classical
  let T := Fin 3 → ℤˣ
  let v : T := fun _ => -1
  have size : Fintype.card T = 8 := by simp [T,Fintype.card_units_int]
  have seven : Fintype.card {t : T // t ≠ v} = 7 := by
    rw [Fintype.card_subtype_compl (· = v),size,Fintype.card_subtype_eq]
  have small : Nat.card {s : Fin k → T // ∀ i, s i ≠ v} = 7^k := by
    rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun (_ : Fin k) (t : T) => t ≠ v)),
      Nat.card_fun,Nat.card_eq_fintype_card (α := {t : T // t ≠ v}),seven,Nat.card_fin]
  have all : Nat.card (Fin k → T) = 8^k := by rw [Nat.card_fun,Nat.card_eq_fintype_card (α := T),size,Nat.card_fin]
  have tot : Nat.card G = Nat.card (Fin k → T)*Nat.card f.ker := by
    have h := preimage_size f onto (fun _ => True)
    change Nat.card {x : G // True} = Nat.card {s : Fin k → T // True} * Nat.card f.ker at h
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun (_ : G) => trivial)),
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun (_ : Fin k → T) => trivial))] at h
    exact h
  rw [preimage_size f onto (fun s => ∀ i, s i ≠ v),small,tot,all]
  ring

/-- For each k, the exceptional primes, above a fixed bound, occupy at most the fraction
(7/8)^k of the reduced residue classes of one fixed modulus. -/
theorem exceptional_class_sieve (k : ℕ) :
    ∃ M B : ℕ, ∃ E : Set (ZMod (16*M))ˣ, Odd M ∧
      B = 16*M ∧ 16*M ≤ 16^(15^k) ∧ 8^k * Nat.card E = 7^k * Nat.card (ZMod (16*M))ˣ ∧
      ∀ p : ℕ, p.Prime → B < p → ∃ cp : p.Coprime (16*M),
        ZMod.unitOfCoprime p cp ∈ E ∨ ∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p (2*a) ∧
          IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1) := by
  classical
  obtain ⟨M,A,f,om,grow,apos,onto,realize⟩ := uniform_sign_characters k
  let E : Set (ZMod (16*M))ˣ := {x | ∀ i, f x i ≠ fun _ => -1}
  refine ⟨M,16*M,E,om,rfl,grow,bad_class_count k f onto,?_⟩
  intro p hp above
  have cp : p.Coprime (16*M) := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by have := om.pos;omega) above)
  refine ⟨cp,?_⟩
  by_cases bad : ZMod.unitOfCoprime p cp ∈ E
  · exact Or.inl bad
  · right
    change ¬∀ i, f (ZMod.unitOfCoprime p cp) i ≠ fun _ => -1 at bad
    push Not at bad
    obtain ⟨i,hi⟩ := bad
    let a := A i
    have ap : 1 < a := (apos i).1
    have aa : a^2+1 < p := (apos i).2.trans_lt above
    have sq := Nat.pow_le_pow_left (by omega : 2 ≤ a) 2
    have lin : 2*a ≤ a^2+1 := by nlinarith [sq_nonneg ((a:ℤ)-1)]
    have neg (j : Fin 3) : jacobiSym (![2*a,a^2-1,a^2+1] j : ℕ) p = -1 := by
      rw [← realize p cp i j,hi];rfl
    exact ⟨a,by omega,nonresidue_of_symbol hp (by omega) (by omega) (neg 0),
      nonresidue_of_symbol hp (by omega) (by omega) (neg 1),
      nonresidue_of_symbol hp (by omega) aa (neg 2)⟩

private theorem count_exception_cover {m : ℕ} [NeZero m] (B N : ℕ)
    (Bad : ℕ → Prop) (E : Set (ZMod m)ˣ) [Fintype E]
    (cover : ∀ p : ℕ, p.Prime → B < p → Bad p → ∃ u : E, (p : ZMod m) = (u.val : ZMod m)) :
    Nat.card {p : Fin N // p.val.Prime ∧ Bad p.val} ≤ B+1+
      ∑ u : E, Nat.card {p : Fin N // p.val.Prime ∧ (p.val : ZMod m) = (u.val : ZMod m)} := by
  classical
  let S := {p : Fin N // p.val.Prime ∧ Bad p.val}
  let P (u : E) := {p : Fin N // p.val.Prime ∧ (p.val : ZMod m) = (u.val : ZMod m)}
  let idx (x : S) : Fin (B+1) ⊕ Sigma P :=
    if h : x.val.val ≤ B then Sum.inl ⟨x.val.val,by omega⟩
    else
      let eu := cover x.val.val x.property.1 (by omega) x.property.2
      Sum.inr ⟨eu.choose,⟨x.val, x.property.1, eu.choose_spec⟩⟩
  let proj : Fin (B+1) ⊕ Sigma P → ℕ := Sum.elim Fin.val (fun y => y.2.val.val)
  have get (x : S) : proj (idx x) = x.val.val := by dsimp only [idx];split <;> rfl
  have inj : Function.Injective idx := by
    intro x y e
    exact Subtype.ext (Fin.ext <| (get x).symm.trans ((congrArg proj e).trans (get y)))
  simpa only [Nat.card_sum,Nat.card_sigma,Nat.card_fin] using Nat.card_le_card_of_injective idx inj

open Filter Topology in
/-- The only analytic input is the ordinary prime number theorem for a *single* reduced
residue class with a fixed modulus. All set counting, limits and sieve steps are proved here. -/
theorem exceptional_primes_density_zero
    (prime_AP : ∀ (m : ℕ) (_ : 0 < m) (u : (ZMod m)ˣ),
      Tendsto (fun N => (Nat.card {p : Fin N // p.val.Prime ∧ (p.val : ZMod m) = (u : ZMod m)} : ℝ) /
        Nat.primeCounting' N) atTop (𝓝 (1 / (Nat.card (ZMod m)ˣ : ℝ)))) :
    Tendsto (fun N => (Nat.card {p : Fin N // p.val.Prime ∧
      ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p.val (2*a) ∧ IsSmallNonresidue p.val (a^2-1) ∧
        IsSmallNonresidue p.val (a^2+1)} : ℝ) / Nat.primeCounting' N) atTop (𝓝 0) := by
  classical
  let Bad (p : ℕ) := ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p (2*a) ∧
    IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Eventually.of_forall fun N => lt_of_lt_of_le hl (by positivity)
  · intro ε hε
    have powlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (7/8:ℝ))
      (by norm_num : (7/8:ℝ) < 1)
    obtain ⟨k,hk⟩ := (powlim.eventually_lt_const hε).exists
    obtain ⟨M,B,E,om,_,_,sz,has⟩ := exceptional_class_sieve k
    let m := 16*M
    have mp : 0 < m := by have := om.pos;dsimp [m];omega
    have : NeZero m := ⟨mp.ne'⟩
    let _ : Fintype E := Fintype.ofFinite E
    have cover (p : ℕ) (hp : p.Prime) (above : B < p) (ex : Bad p) :
        ∃ u : E, (p : ZMod m) = (u.val : ZMod m) := by
      obtain ⟨cp,h⟩ := has p hp above
      exact ⟨⟨ZMod.unitOfCoprime p cp,h.resolve_right ex⟩,(ZMod.coe_unitOfCoprime p cp).symm⟩
    let denom (N : ℕ) : ℝ := Nat.primeCounting' N
    have divlim : Tendsto denom atTop atTop := tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting'
    let mass (N : ℕ) (u : E) : ℝ :=
      Nat.card {p : Fin N // p.val.Prime ∧ (p.val : ZMod m) = (u.val : ZMod m)}
    have sumlim : Tendsto (fun N => ∑ u : E, mass N u / denom N) atTop
        (𝓝 (∑ _u : E, 1 / (Nat.card (ZMod m)ˣ : ℝ))) :=
      tendsto_finsetSum _ (fun u _ => prime_AP m mp u.val)
    have first : Tendsto (fun N => ((B:ℝ)+1)/denom N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop divlim
    have lim := first.add sumlim
    have pos : 0 < (Nat.card (ZMod m)ˣ : ℝ) := by exact_mod_cast Nat.card_pos
    have sz' : (8:ℝ)^k * (Nat.card E : ℝ) = 7^k * (Nat.card (ZMod m)ˣ : ℝ) := by exact_mod_cast sz
    have frac : (Nat.card E : ℝ) / (Nat.card (ZMod m)ˣ : ℝ) = (7/8:ℝ)^k := by
      rw [div_pow];field_simp;linarith
    have small : 0 + (∑ _u : E, 1 / (Nat.card (ZMod m)ˣ : ℝ)) < ε := by
      simpa [← Nat.card_eq_fintype_card,nsmul_eq_mul,div_eq_mul_inv] using
        (show (Nat.card E : ℝ) / (Nat.card (ZMod m)ˣ : ℝ) < ε from frac.trans_lt hk)
    filter_upwards [lim.eventually_lt_const small] with N hN
    apply lt_of_le_of_lt _ hN
    change (Nat.card {p : Fin N // p.val.Prime ∧ Bad p.val} : ℝ) / denom N ≤
      ((B:ℝ)+1)/denom N + ∑ u : E, mass N u / denom N
    rw [← Finset.sum_div,← add_div]
    apply div_le_div_of_nonneg_right _ (by dsimp [denom];positivity)
    dsimp only [mass]
    exact_mod_cast count_exception_cover B N Bad E cover

private theorem choose_sieve_depth {X : ℕ} (large : 256 ≤ X) :
    ∃ k : ℕ, 256^(15^k) ≤ X ∧ (7/8:ℝ)^k ≤ (15*Real.log 256 / Real.log X)^((21:ℝ)⁻¹) := by
  let L := Nat.log 256 X
  let k := Nat.log 15 L
  have Lp : 0 < L := Nat.log_pos (by decide) large
  have below : 15^k ≤ L := Nat.pow_log_le_self 15 Lp.ne'
  have above : L+1 ≤ 15^(k+1) := Nat.lt_pow_succ_log_self (by decide) L
  refine ⟨k,(Nat.pow_le_pow_right (by decide : 0 < 256) below).trans
    (Nat.pow_log_le_self _ (by omega)),?_⟩
  have cap : X ≤ 256^(15^(k+1)) := (Nat.lt_pow_succ_log_self (by decide : 1 < 256) X).le.trans
    (Nat.pow_le_pow_right (by decide) above)
  have xp : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have logpos := Real.log_pos xp
  have lp : 0 < Real.log 256 := Real.log_pos (by norm_num)
  have cap' : (X:ℝ) ≤ 256^(15^(k+1)) := by exact_mod_cast cap
  have lg := Real.log_le_log (by linarith : 0 < (X:ℝ)) cap'
  rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ] at lg
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num : (0:ℝ) < 21)).mpr
  rw [show (21:ℝ) = (21:ℕ) by norm_num,Real.rpow_natCast,le_div_iff₀ logpos]
  have h21 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (7/8)^21*15)
    (by norm_num : (7/8:ℝ)^21*15 ≤ 1) k
  rw [mul_pow,one_pow] at h21
  calc
    ((7/8:ℝ)^k)^21 * Real.log X ≤ ((7/8:ℝ)^k)^21 * ((15:ℝ)^k*15*Real.log 256) := by gcongr
    _ = (((7/8:ℝ)^21)^k*15^k)*(15*Real.log 256) := by rw [← pow_mul,← pow_mul,mul_comm k 21];ring
    _ ≤ 1*(15*Real.log 256) := by gcongr
    _ = _ := one_mul _

/-- The square-root-modulus form of Brun–Titchmarsh gives an explicit logarithmic saving
in the number of exceptions. The input is the upper bound for one reduced class. -/
theorem quantitative_exception_bound
    (BT : ∀ (X m : ℕ), 256 ≤ X → 0 < m → m^2 ≤ X → ∀ u : (ZMod m)ˣ,
      (Nat.card {p : Fin X // p.val.Prime ∧ (p.val : ZMod m) = (u : ZMod m)} : ℝ) ≤
        4*X / ((Nat.card (ZMod m)ˣ : ℝ)*Real.log X))
    (X : ℕ) (large : 256 ≤ X) :
    (Nat.card {p : Fin X // p.val.Prime ∧ ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p.val (2*a) ∧
      IsSmallNonresidue p.val (a^2-1) ∧ IsSmallNonresidue p.val (a^2+1)} : ℝ) ≤
      Real.sqrt X + 1 + (15*Real.log 256 / Real.log X)^((21:ℝ)⁻¹)*(4*X/Real.log X) := by
  classical
  obtain ⟨k,low,rate⟩ := choose_sieve_depth large
  obtain ⟨M,B,E,om,rfl,cap,sz,has⟩ := exceptional_class_sieve k
  let m := 16*M
  have mp : 0 < m := by have := om.pos;dsimp [m];omega
  have : NeZero m := ⟨mp.ne'⟩
  let _ : Fintype E := Fintype.ofFinite E
  have square : m^2 ≤ X := calc
    m^2 ≤ (16^(15^k))^2 := Nat.pow_le_pow_left cap 2
    _ = 256^(15^k) := by rw [← pow_mul,mul_comm, pow_mul];norm_num
    _ ≤ X := low
  let Bad (p : ℕ) := ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p (2*a) ∧
    IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1)
  have cover (p : ℕ) (hp : p.Prime) (above : m < p) (ex : Bad p) :
      ∃ u : E, (p : ZMod m) = (u.val : ZMod m) := by
    obtain ⟨cp,h⟩ := has p hp above
    exact ⟨⟨ZMod.unitOfCoprime p cp,h.resolve_right ex⟩,(ZMod.coe_unitOfCoprime p cp).symm⟩
  let mass (u : E) : ℕ := Nat.card {p : Fin X // p.val.Prime ∧ (p.val : ZMod m) = (u.val : ZMod m)}
  have base : (Nat.card {p : Fin X // p.val.Prime ∧ Bad p.val} : ℝ) ≤
      (m:ℝ) + 1 + ∑ u : E, (mass u : ℝ) := by exact_mod_cast count_exception_cover m X Bad E cover
  have phi : 0 < (Nat.card (ZMod m)ˣ : ℝ) := by exact_mod_cast Nat.card_pos
  have lp : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have frac : (Nat.card E : ℝ) / (Nat.card (ZMod m)ˣ : ℝ) = (7/8:ℝ)^k := by
    have sz' : (8:ℝ)^k * (Nat.card E : ℝ) = 7^k * (Nat.card (ZMod m)ˣ : ℝ) := by exact_mod_cast sz
    rw [div_pow];field_simp;linarith
  have first : (m:ℝ) ≤ Real.sqrt X := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (by exact_mod_cast square)
  have total : (∑ u : E, (mass u : ℝ)) ≤ (7/8:ℝ)^k*(4*X/Real.log X) := calc
    _ ≤ ∑ _u : E, 4*(X:ℝ)/((Nat.card (ZMod m)ˣ : ℝ)*Real.log X) :=
      Finset.sum_le_sum fun u _ => BT X m large mp square u.val
    _ = _ := by rw [← frac];simp [← Nat.card_eq_fintype_card,nsmul_eq_mul];ring
  exact base.trans (add_le_add (by linarith) (total.trans (mul_le_mul_of_nonneg_right rate (by positivity))))


theorem nonresidues_require_large_rational_parameters (B : ℕ) :
    ∃ a : ℕ, B < a ∧ ∀ L : ℕ, ∃ p > max 3120 L, p.Prime ∧ 0 < a ∧
      IsSmallNonresidue p (2*a) ∧ IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1) ∧
      ∀ c : ℤ, ∀ d : ℕ, ∀ s : ZMod p, c.natAbs ≤ B → 0 < d → d ≤ B →
        (d:ZMod p)*s=c → IsSquare (2*s) := by
  obtain ⟨a,ap,all⟩ := all_signs_at_one_parameter B
  obtain ⟨m,z,mp,cz,progress⟩ := all true true true
  let U := max 3120 (max B (a^2+1))
  have get (L : ℕ) : ∃ p > max 3120 L, p.Prime ∧ 0 < a ∧ IsSmallNonresidue p (2*a) ∧
      IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1) ∧
      ∀ c : ℤ, ∀ d : ℕ, ∀ s : ZMod p, c.natAbs ≤ B → 0 < d → d ≤ B →
        (d:ZMod p)*s=c → IsSquare (2*s) := by
    obtain ⟨p,large,hp,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (max U (max 3120 L)) mp.ne' cz
    have mainBound : U < p := (le_max_left _ _).trans_lt large
    obtain ⟨l,mid,hyp,small⟩ := progress p hp mainBound cong
    have aa : a^2+1 < p := (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt mainBound
    have lin : 2*a ≤ a^2+1 := by nlinarith [sq_nonneg ((a:ℤ)-1)]
    have sq := Nat.pow_le_pow_left (show 2 ≤ a by omega) 2
    refine ⟨p,(le_max_right _ _).trans_lt large,hp,by omega,
      nonresidue_of_symbol hp (by omega) (by omega) l,
      nonresidue_of_symbol hp (by omega) (by omega) mid,
      nonresidue_of_symbol hp (by omega) aa hyp,small⟩
  refine ⟨a,?_,get⟩
  by_contra! le
  obtain ⟨p,_,_,_,nong,_,_,small⟩ := get 0
  have test := small (a:ℤ) 1 (a:ZMod p) (by simpa using le) (by decide) (by omega) (by simp)
  exact nong.2.2 (by simpa using test)

end OMA.NonresidueParameters

namespace OMA.R_oeis_a344621_R1
open OMA.NonresidueParameters OMA.S_oeis_a344621

/-- A nondegenerate solution over the whole finite field. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 3120 < p → ∃ s : ZMod p,
  ¬IsSquare (2*s) ∧ ¬IsSquare (s^2-1) ∧ ¬IsSquare (s^2+1)

/-- The least positive modular solution large enough to be nondegenerate is in the short interval. -/
def H2 : Prop := ∀ p a : ℕ, p.Prime → 3120 < p →
  IsLeast {b : ℕ | 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧
    ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)} a → a^2+1 < p

theorem field_to_natural {p : ℕ} (hp : p.Prime) {s : ZMod p}
    (l : ¬IsSquare (2*s)) (m : ¬IsSquare (s^2-1)) (h : ¬IsSquare (s^2+1)) :
    (fun (p b : ℕ) => 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧ ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)) p s.val := by
  let : Fact p.Prime := ⟨hp⟩
  have cast : (s.val:ZMod p)=s := ZMod.natCast_zmod_val s
  have large : 2 ≤ s.val := by
    by_contra! lt
    interval_cases e : s.val
    · rw [Nat.cast_zero] at cast
      exact l (by simp [← cast])
    · rw [Nat.cast_one] at cast
      exact m (by simp [← cast])
  have sq := Nat.pow_le_pow_left large 2
  refine ⟨large,?_,?_,?_⟩
  · simpa only [Nat.cast_mul,Nat.cast_ofNat,cast] using l
  · rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_one,cast]; exact m
  · simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,cast] using h

theorem necessary (given : type_of% @OMA.S_oeis_a344621.main) : H1 ∧ H2 := by
  have give (p : ℕ) (hp : p.Prime) (pp : 3120 < p) : ∃ a : ℕ, (fun (p b : ℕ) => 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧ ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)) p a ∧ a^2+1 < p := by
    obtain ⟨a,ap,l,m,h⟩ := given p hp pp
    have two : 2 ≤ a := by
      by_contra! lt
      have e : a=1 := by omega
      have pos := m.1
      simp [e] at pos
    exact ⟨a,⟨two,l.2.2,m.2.2,h.2.2⟩,h.2.1⟩
  constructor
  · intro p hp pp
    obtain ⟨a,⟨ap,l,m,h⟩,_⟩ := give p hp pp
    have sq := Nat.pow_le_pow_left ap 2
    exact ⟨a,by simpa using l,by simpa [Nat.cast_sub (show 1 ≤ a^2 by omega)] using m,by simpa using h⟩
  · intro p a hp pp least
    obtain ⟨b,ok,high⟩ := give p hp pp
    have lt := Nat.pow_le_pow_left (least.2 ok) 2
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344621.main := by
  classical
  intro field bound p hp pp
  obtain ⟨s,l,m,h⟩ := field p hp pp
  have ex : ∃ b : ℕ, (fun (p b : ℕ) => 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧ ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)) p b := ⟨s.val,field_to_natural hp l m h⟩
  let a := Nat.find ex
  have good : (fun (p b : ℕ) => 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧ ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)) p a := Nat.find_spec ex
  have minimum : IsLeast {b : ℕ | (fun (p b : ℕ) => 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧ ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)) p b} a := ⟨good,fun _ hb => Nat.find_min' ex hb⟩
  have aa := bound p a hp pp minimum
  obtain ⟨two,al,am,ah⟩ := good
  have sq := Nat.pow_le_pow_left two 2
  have lin : 2*a ≤ a^2+1 := by nlinarith [sq_nonneg ((a:ℤ)-1)]
  exact ⟨a,by omega,⟨by omega,by omega,al⟩,⟨by omega,by omega,am⟩,⟨by omega,aa,ah⟩⟩

end OMA.R_oeis_a344621_R1

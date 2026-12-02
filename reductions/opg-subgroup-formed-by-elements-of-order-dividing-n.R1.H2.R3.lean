import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1
import Mathlib
/-! Elementary lower bounds for roots of x^(pq) when subgroups of order pq are absent. -/
open scoped Pointwise
namespace SemiprimeRoots

variable {G : Type*} [Group G] [Finite G]
omit [Finite G] in
theorem normalized_product {P Q : Subgroup G} (hn : Q ≤ Subgroup.normalizer P)
    (hd : Disjoint Q P) : Nat.card (Q ⊔ P : Subgroup G) = Nat.card Q * Nat.card P := by
  let f (t : Q × P) : (Q ⊔ P : Subgroup G) :=
    ⟨t.1.val * t.2.val, (Q ⊔ P : Subgroup G).mul_mem
      (show t.1.val ∈ Q ⊔ P from (le_sup_left : Q ≤ Q ⊔ P) t.1.2) (show t.2.val ∈ Q ⊔ P from (le_sup_right : P ≤ Q ⊔ P) t.2.2)⟩
  have inj : Function.Injective f := fun _ _ h =>
    Subgroup.mul_injective_of_disjoint hd (congrArg Subtype.val h)
  have sur : Function.Surjective f := by
    intro x
    have hx := x.2
    change x.val ∈ (↑(Q ⊔ P : Subgroup G) : Set G) at hx
    rw [Subgroup.coe_mul_of_left_le_normalizer_right Q P hn] at hx
    obtain ⟨q,hq,p,hp,e⟩ := hx
    exact ⟨(⟨q,hq⟩,⟨p,hp⟩),Subtype.ext e⟩
  exact (Nat.card_eq_of_bijective f ⟨inj,sur⟩).symm.trans (Nat.card_prod Q P)

theorem conj_normalizes {p : ℕ} (hp : p.Prime) {P : Subgroup G} (hP : Nat.card P = p)
    {x y : P} (hx : x ≠ 1) {g : G} (hxy : MulAut.conj g x.val = y.val) :
    g ∈ Subgroup.normalizer P := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_prime_card hP hx (g' := (⟨z,hz⟩ : P)))
    have hzk : x.val ^ k = z := congrArg Subtype.val hk
    change MulAut.conj g z ∈ P
    rw [← hzk, map_zpow,hxy]
    exact P.zpow_mem y.2 k
  · let f : G →* G := (MulAut.conj g).toMonoidHom
    have e : P ≃* P.map f := P.equivMapOfInjective f (MulAut.conj g).injective
    exact (Nat.card_congr e.toEquiv).le

omit [Finite G] in
theorem normalizer_trivial {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {P Q : Subgroup G} (hP : Nat.card P = p) (hQ : Nat.card Q = q)
    (none : ¬∃ L : Subgroup G, Nat.card L = p*q) {g : Q}
    (hg : g.val ∈ Subgroup.normalizer P) : g = 1 := by
  by_contra hh
  let : Fact q.Prime := ⟨hq⟩
  have hin : Q ≤ Subgroup.normalizer P := by
    intro x hx
    obtain ⟨j,e⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_prime_card hQ hh (g' := (⟨x,hx⟩ : Q)))
    have hj : g.val ^ j = x := congrArg Subtype.val e
    rw [← hj]
    exact (Subgroup.normalizer (P : Set G)).zpow_mem hg j
  have cop := (Nat.coprime_primes hq hp).mpr hpq.symm
  apply none
  refine ⟨Q ⊔ P, ?_⟩
  rw [normalized_product hin (Subgroup.disjoint_of_coprime_natCard (by rwa [hQ,hP])),hQ,hP,Nat.mul_comm]


theorem many_elements {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {P Q : Subgroup G} (hP : Nat.card P = p) (hQ : Nat.card Q = q)
    (none : ¬∃ L : Subgroup G, Nat.card L = p*q) :
    q*(p-1) ≤ {g : G | orderOf g = p}.ncard := by
  classical
  let f (v : Q × {x : P // x ≠ 1}) : {g : G | orderOf g = p} :=
    ⟨MulAut.conj v.1.val v.2.val.val, by
      change orderOf (MulAut.conj v.1.val v.2.val.val) = p
      rw [MulEquiv.orderOf_eq, Subgroup.orderOf_coe]
      have dv := orderOf_dvd_natCard v.2.val
      rw [hP] at dv
      exact ((Nat.dvd_prime hp).mp dv).resolve_left (fun h => v.2.2 (orderOf_eq_one_iff.mp h))⟩
  have inject : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have eqn : MulAut.conj a.val x.val.val = MulAut.conj b.val y.val.val := congrArg Subtype.val h
    have hxy : MulAut.conj (b⁻¹*a : Q).val x.val.val = y.val.val := by
      simpa [MulAut.conj_apply,mul_assoc] using congrArg (MulAut.conj b.val⁻¹) eqn
    have hnorm := conj_normalizes hp hP x.2 hxy
    have eqab := normalizer_trivial hp hq hpq hP hQ none hnorm
    have hab : a = b := (inv_mul_eq_one.mp eqab).symm
    subst b
    have hval := (MulAut.conj a.val).injective eqn
    exact Prod.ext rfl (Subtype.ext (Subtype.ext hval))
  have bound := Nat.card_le_card_of_injective f inject
  have cut : Nat.card {x : P // x ≠ 1} = Nat.card P - 1 := by
    let := Fintype.ofFinite P
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  simpa only [Nat.card_prod,cut,hQ,hP,Nat.card_coe_set_eq] using bound


theorem gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (dv : p*q ∣ Nat.card G) (none : ¬ ∃ L : Subgroup G, Nat.card L = p*q) :
    1 + q*(p-1) + p*(q-1) ≤ {g : G | g^(p*q) = 1}.ncard := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨P,hP⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := 1)
    (by simpa using (dvd_mul_right p q).trans dv)
  obtain ⟨Q,hQ⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) q (n := 1)
    (by simpa using (dvd_mul_left q p).trans dv)
  simp only [pow_one] at hP hQ
  have lp := many_elements hp hq hpq hP hQ none
  have lq := many_elements hq hp hpq.symm hQ hP (by simpa [Nat.mul_comm] using none)
  let X : Set G := {g | orderOf g = p}
  let Y : Set G := {g | orderOf g = q}
  have dis : Disjoint X Y := Set.disjoint_left.mpr (fun _ hx hy => hpq (hx.symm.trans hy))
  have hn : (1 : G) ∉ X ∪ Y := by simp [X,Y, Ne.symm hp.ne_one, Ne.symm hq.ne_one]
  have incl : insert 1 (X ∪ Y) ⊆ {g : G | g^(p*q)=1} := by
    intro g hg
    rcases hg with rfl | h
    · simp
    · apply orderOf_dvd_iff_pow_eq_one.mp
      rcases h with hx | hy
      · rw [show orderOf g = p from hx]; exact dvd_mul_right _ _
      · rw [show orderOf g = q from hy]; exact dvd_mul_left _ _
  have card := Set.ncard_le_ncard incl
  rw [Set.ncard_insert_of_notMem hn, Set.ncard_union_eq dis] at card
  change q*(p-1) ≤ X.ncard at lp
  change p*(q-1) ≤ Y.ncard at lq
  omega

/-- Frobenius's extremal root-set conjecture for the product of two distinct primes. -/
theorem frobenius_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (dv : p*q ∣ Nat.card G) (hc : {g : G | g^(p*q)=1}.ncard = p*q) :
    ∃ H : Subgroup G, ∀ g : G, g ∈ H ↔ g^(p*q)=1 := by
  classical
  have existsH : ∃ H : Subgroup G, Nat.card H = p*q := by
    by_contra none
    have h := gap hp hq hpq dv none
    rw [hc] at h
    have a := hp.two_le
    have b := hq.two_le
    have hp1 : p - 1 + 1 = p := by omega
    have hq1 : q - 1 + 1 = q := by omega
    nlinarith [Nat.mul_le_mul (show 1 ≤ p-1 by omega) (show 1 ≤ q-1 by omega),
      congrArg (fun t => q*t) hp1, congrArg (fun t => p*t) hq1]
  obtain ⟨H,hH⟩ := existsH
  have sub : (H : Set G) ⊆ {g : G | g^(p*q)=1} := by
    intro g hg
    exact orderOf_dvd_iff_pow_eq_one.mp (hH ▸ H.orderOf_dvd_natCard hg)
  have eqn := Set.eq_of_subset_of_ncard_le sub
    (show {g : G | g^(p*q)=1}.ncard ≤ (H : Set G).ncard by
      rw [hc,← Nat.card_coe_set_eq]; exact hH.symm.le)
  exact ⟨H,fun g => Set.ext_iff.mp eqn g⟩

end SemiprimeRoots
/-! Count the roots by generators of their cyclic subgroups. -/
namespace SemiprimeRoots

variable {G : Type*} [Group G] [Fintype G]

theorem generators_card (H : Subgroup G) [IsCyclic H] :
    ({x : G | Subgroup.zpowers x = H} : Set G).ncard = (Nat.card H).totient := by
  classical
  let e : {x : G | Subgroup.zpowers x = H} ≃ {x : H | orderOf x = Nat.card H} :=
    { toFun := fun x => ⟨⟨x.val, (congrArg (fun U : Subgroup G => x.val ∈ U) x.2).mp (Subgroup.mem_zpowers _)⟩, by
        change orderOf (⟨x.val, _⟩ : H) = Nat.card H
        rw [← Subgroup.orderOf_coe]; change orderOf x.val = Nat.card H
        rw [← Nat.card_zpowers, show Subgroup.zpowers x.val = H from x.2]⟩
      invFun := fun y => ⟨y.val.val, by
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem y.val.2)
        rw [Nat.card_zpowers, Subgroup.orderOf_coe, show orderOf y.val = Nat.card H from y.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e]
  let := Fintype.ofFinite H
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient (dvd_refl _)

theorem totient_count (n : ℕ) :
    {g : G | g^n=1}.ncard =
      ∑ᶠ H : {H : Subgroup G // IsCyclic H ∧ Nat.card H ∣ n}, (Nat.card H.val).totient := by
  classical
  let good : Finset (Subgroup G) := {H : Subgroup G | IsCyclic H ∧ Nat.card H ∣ n}.toFinite.toFinset
  have mem (H : Subgroup G) : H ∈ good ↔ IsCyclic H ∧ Nat.card H ∣ n := by simp [good]
  have he (x : G) : Subgroup.zpowers x ∈ good ↔ x^n=1 := by
    rw [mem,Nat.card_zpowers,and_iff_right (inferInstance : IsCyclic (Subgroup.zpowers x)),
      orderOf_dvd_iff_pow_eq_one]
  have eqn := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset G) good Subgroup.zpowers
  simp_rw [he] at eqn
  rw [Set.ncard_eq_toFinset_card']
  have sets : ({g : G | g^n=1} : Set G).toFinset = Finset.univ.filter (fun x : G => x^n=1) := by ext; simp
  rw [sets]
  rw [← eqn, finsum_eq_sum_of_fintype]
  let e : good ≃ {H : Subgroup G // IsCyclic H ∧ Nat.card H ∣ n} :=
    Equiv.subtypeEquivRight (fun H => mem H)
  rw [← Equiv.sum_comp e]
  change _ = ∑ H ∈ good.attach, (Nat.card (H.val : Subgroup G)).totient
  rw [Finset.sum_attach good (fun H : Subgroup G => (Nat.card H).totient)]
  apply Finset.sum_congr rfl
  intro H hH
  let := ((mem H).mp hH).1
  have hh := generators_card H (G := G)
  simpa [Set.ncard_eq_toFinset_card'] using hh

end SemiprimeRoots


namespace FrobeniusHall
open Subgroup
variable {G : Type} [Group G] [Finite G]

/-- Pull back a subgroup through a quotient, or split its preimage if
the kernel order is coprime to the order of the chosen subgroup. -/
theorem lift_order (N : Subgroup G) [N.Normal] (H : Subgroup (G ⧸ N)) :
    (∃ L : Subgroup G, Nat.card L=Nat.card H*Nat.card N) ∧
    ((Nat.card N).Coprime (Nat.card H) → ∃ L : Subgroup G, Nat.card L=Nat.card H) := by
  let f := QuotientGroup.mk' N
  let L := H.comap f
  have incl : N≤L := by
    intro x hx
    change f x∈H
    rw [show f x=1 from (QuotientGroup.eq_one_iff x).2 hx]
    exact H.one_mem
  let K := N.subgroupOf L
  let proj : L →* H := (f.comp L.subtype).codRestrict H (fun x => x.2)
  have onto : Function.Surjective proj := by
    intro x
    obtain ⟨v,hv⟩ := QuotientGroup.mk_surjective x.val
    have val : f v=x.val := hv
    exact ⟨⟨v,by change f v∈H;rw [val];exact x.2⟩,Subtype.ext val⟩
  have ker : proj.ker=K := by
    ext x
    change proj x=1 ↔ x.val∈N
    rw [←Subtype.val_inj]
    exact QuotientGroup.eq_one_iff x.val
  have kc : Nat.card K=Nat.card N := Nat.card_congr (subgroupOfEquivOfLe incl).toEquiv
  have idx : K.index=Nat.card H := by
    rw [←ker,Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective proj onto).toEquiv
  constructor
  · exact ⟨L,by rw [←idx,←kc,Subgroup.index_mul_card]⟩
  · intro cop
    have kk : K.Normal := by rw [←ker];infer_instance
    obtain ⟨D,comp⟩ := Subgroup.exists_right_complement'_of_coprime (N:=K) (kc.symm ▸ idx.symm ▸ cop)
    refine ⟨D.map L.subtype,?_⟩
    exact (Nat.card_congr (D.equivMapOfInjective _ L.subtype_injective).toEquiv).symm.trans
      (comp.symm.index_eq_card.symm.trans idx)

/-- The last nontrivial derived subgroup contains a nontrivial normal
subgroup of prime-power order. -/
theorem normal_prime_power [Group.IsSolvable G] [Nontrivial G] :
    ∃ (K : Subgroup G) (p e : ℕ), K.Normal ∧ p.Prime ∧ 1<Nat.card K ∧ Nat.card K=p^e ∧ ∀ x : K,x^p=1 := by
  classical
  have ex := Group.IsSolvable.solvable (G:=G)
  let k := Nat.find ex
  have finish : derivedSeries G k=⊥ := Nat.find_spec ex
  have pos : 0<k := by
    by_contra! h
    have := (show k=0 by omega) ▸ finish
    exact top_ne_bot (by simpa only [derivedSeries_zero] using this)
  let A := derivedSeries G (k-1)
  have non : A≠⊥ := Nat.find_min ex (show k-1<k by omega)
  have aa : ⁅A,A⁆=⊥ := by
    change derivedSeries G ((k-1)+1)=⊥
    rwa [Nat.sub_add_cancel pos]
  have comm := Subgroup.commutator_self_eq_bot_iff.mp aa
  let p := (Nat.card A).minFac
  have ca : 1<Nat.card A := (Subgroup.one_lt_card_iff_ne_bot A).2 non
  have hp : p.Prime := Nat.minFac_prime (by omega)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G:=A) p (Nat.minFac_dvd _)
  let K : Subgroup G := {
    carrier := {x | x∈A ∧ x^p=1}
    one_mem' := ⟨A.one_mem,one_pow _⟩
    mul_mem' := fun {x y} hx hy => ⟨A.mul_mem hx.1 hy.1,by
      have c : Commute x y := congrArg Subtype.val (mul_comm' (⟨x,hx.1⟩:A) (⟨y,hy.1⟩:A))
      rw [c.mul_pow,hx.2,hy.2,one_mul]⟩
    inv_mem' := fun {x} hx => ⟨A.inv_mem hx.1,by rw [inv_pow,hx.2,inv_one]⟩ }
  have normal : K.Normal := ⟨fun x hx g => ⟨(derivedSeries_normal G _).conj_mem x hx.1 g,by
    change (MulAut.conj g x)^p=1
    rw [←map_pow,hx.2,map_one]⟩⟩
  have pg : IsPGroup p K := isPGroup_iff_pow_pow_eq_one.mpr (fun x =>
    ⟨1,by rw [pow_one];exact Subtype.ext x.2.2⟩)
  have kn : K≠⊥ := by
    intro h
    have mem : a.val∈K := ⟨a.2,by rw [←ha,←Subgroup.coe_pow,pow_orderOf_eq_one,Subgroup.coe_one]⟩
    rw [h,Subgroup.mem_bot] at mem
    have ao : a=1 := Subtype.ext mem
    exact hp.ne_one (ha.symm.trans (by rw [ao,orderOf_one]))
  obtain ⟨e,he⟩ := pg.exists_card_eq
  exact ⟨K,p,e,normal,hp,(Subgroup.one_lt_card_iff_ne_bot K).2 kn,he,fun x => Subtype.ext x.2.2⟩

/-- Hall's existence theorem for finite solvable groups, for each coprime
factorization of their order. -/
theorem hall_of_solvable (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (m n : ℕ) (size : Nat.card G=m*n) (cop : m.Coprime n) :
    ∃ H : Subgroup G, Nat.card H=n := by
  classical
  by_cases one : Nat.card G=1
  · have div : n ∣ Nat.card G := size.symm ▸ dvd_mul_left n m
    exact ⟨⊥,by simp [Nat.dvd_one.mp (one ▸ div)]⟩
  letI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by have := Nat.card_pos (α:=G);omega)
  obtain ⟨K,p,e,normal,prime,large,order,_⟩ := normal_prime_power (G:=G)
  letI := normal
  let q := Nat.card (G ⧸ K)
  let r := Nat.card K
  change r=p^e at order
  have sizeQ : Nat.card G=q*r := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have smaller : q<Nat.card G := by
    have qp : 0<q := Nat.card_pos
    change 1<r at large
    rw [sizeQ];nlinarith
  have dv : r ∣ m*n := size ▸ K.card_subgroup_dvd_card
  have cancel {a b : ℕ} (h : q*r=(a*b)*r) : q=a*b := Nat.eq_of_mul_eq_mul_right (by exact Nat.card_pos) h
  by_cases pn : p∣n
  · have pm : ¬p∣m := fun pm => prime.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pm pn)
    have rm : r.Coprime m := order.symm ▸ (prime.coprime_iff_not_dvd.mpr pm).pow_left e
    obtain ⟨j,nj⟩ := rm.dvd_of_dvd_mul_left dv
    have sz : q=m*j := cancel (by rw [←sizeQ,size,nj];ac_rfl)
    obtain ⟨H,eq⟩ := hall_of_solvable (G ⧸ K) m j sz (cop.coprime_dvd_right (nj ▸ dvd_mul_left j r))
    obtain ⟨L,hl⟩ := (lift_order K H).1
    exact ⟨L,by rw [hl,eq,nj];exact mul_comm ..⟩
  · have rn : r.Coprime n := order.symm ▸ (prime.coprime_iff_not_dvd.mpr pn).pow_left e
    obtain ⟨j,mj⟩ := rn.dvd_of_dvd_mul_right dv
    have sz : q=j*n := cancel (by rw [←sizeQ,size,mj];ac_rfl)
    obtain ⟨H,eq⟩ := hall_of_solvable (G ⧸ K) j n sz (cop.coprime_dvd_left (mj ▸ dvd_mul_left j r))
    obtain ⟨L,hl⟩ := (lift_order K H).2 (eq.symm ▸ rn)
    exact ⟨L,hl.trans eq⟩
termination_by Nat.card G

private abbrev roots (G : Type) [Group G] (n : ℕ) : Set G := {x | x^n=1}

private theorem all_lifts (K : Subgroup G) [K.Normal] {s : ℕ}
    (exp : ∀ x : K,x^s=1) (t : ℕ) :
    Nat.card K*(roots (G ⧸ K) t).ncard ≤ (roots G (t*s)).ncard := by
  let S := roots (G ⧸ K) t
  have sub : QuotientGroup.mk ⁻¹' S ⊆ roots G (t*s) := by
    intro x hx
    have ker : x^t∈K := (QuotientGroup.eq_one_iff (x^t)).1 (by
      change (QuotientGroup.mk' K) (x^t)=1
      rw [map_pow];exact hx)
    change x^(t*s)=1
    rw [pow_mul]
    exact congrArg Subtype.val (exp (⟨x^t,ker⟩:K))
  have count := Set.ncard_le_ncard sub
  rwa [←Nat.card_coe_set_eq,QuotientGroup.card_preimage_mk,Nat.card_coe_set_eq] at count

private theorem coprime_lifts (K : Subgroup G) [K.Normal] (n : ℕ) (cop : (Nat.card K).Coprime n) :
    (roots (G ⧸ K) n).ncard ≤ (roots G n).ncard := by
  let f := QuotientGroup.mk' K
  let F : roots G n → roots (G ⧸ K) n := fun x => ⟨f x,by change (f x.val)^n=1;rw [←map_pow,x.2,map_one]⟩
  apply Nat.card_le_card_of_surjective F
  intro y
  obtain ⟨x,hx⟩ := QuotientGroup.mk_surjective y.val
  have xy : f x=y.val := hx
  obtain ⟨k,zero,one⟩ := Nat.chineseRemainder cop 0 1
  have ker : x^n∈K := (QuotientGroup.eq_one_iff (x^n)).1 (by
    change f (x^n)=1
    rw [map_pow,xy];exact y.2)
  have hpow : (x^n)^(Nat.card K)=1 := congrArg Subtype.val (pow_card_eq_one' (x:=(⟨x^n,ker⟩ : K)))
  have exp : (x^k)^n=1 := by
    rw [←pow_mul,mul_comm,pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hpow).trans (Nat.modEq_zero_iff_dvd.mp zero))
  refine ⟨⟨x^k,exp⟩,Subtype.ext ?_⟩
  change f (x^k)=y.val
  rw [map_pow,xy]
  exact (pow_eq_pow_iff_modEq.mpr (Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one y.2) one)).trans (pow_one _)

private theorem cancel_gcd {n r q : ℕ} (nr : n ∣ q*r) (rp : 0<r) :
    n/(n.gcd r) ∣ q := by
  let s := n.gcd r
  have sp : 0<s := Nat.gcd_pos_of_pos_right n rp
  have cn : n/s*s=n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have cr : r/s*s=r := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have co : (n/s).Coprime (r/s) := Nat.coprime_div_gcd_div_gcd sp
  apply co.dvd_of_dvd_mul_right
  apply (Nat.mul_dvd_mul_iff_right sp).mp
  rwa [cn,mul_assoc,cr]

/-- At least n elements of a finite solvable group solve x^n=1 for
every n dividing the order. Equality forces a subgroup of order n. -/
theorem solvable_roots (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (n : ℕ) (div : n ∣ Nat.card G) : n≤(roots G n).ncard ∧
    ((roots G n).ncard=n → ∃ H : Subgroup G, Nat.card H=n) := by
  classical
  by_cases one : Nat.card G=1
  · have hn := Nat.dvd_one.mp (one ▸ div)
    subst n
    have eq : roots G 1={1} := by ext x;simp [roots]
    simp [eq]
  letI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by have := Nat.card_pos (α:=G);omega)
  obtain ⟨K,p,e,normal,prime,large,order,exp⟩ := normal_prime_power (G:=G)
  letI := normal
  let q := Nat.card (G ⧸ K)
  let r := Nat.card K
  change r=p^e at order
  have size : Nat.card G=q*r := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have smaller : q<Nat.card G := by
    have A : 0<q := Nat.card_pos
    change 1<r at large
    rw [size];nlinarith
  have np := Nat.pos_of_dvd_of_pos div (Nat.card_pos (α:=G))
  rw [size] at div
  by_cases pn : p∣n
  · let s := n.gcd r
    let t := n/s
    have sp : 0<s := Nat.gcd_pos_of_pos_left r np
    have ts : t*s=n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    have tp : 0<t := by by_contra! no;rw [Nat.eq_zero_of_le_zero no,zero_mul] at ts;omega
    have sr : s≤r := Nat.le_of_dvd Nat.card_pos (Nat.gcd_dvd_right ..)
    have pr : p∣r := by
      rw [order]
      apply dvd_pow_self
      intro zero
      change 1<r at large
      rw [order,zero,pow_zero] at large;omega
    have ps : p∣s := Nat.dvd_gcd pn pr
    have powS (x : K) : x^s=1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (exp x)).trans ps)
    obtain ⟨qlow,qlift⟩ := solvable_roots (G ⧸ K) t (cancel_gcd div Nat.card_pos)
    have bound := all_lifts K powS t
    rw [ts] at bound
    change r*_≤_ at bound
    constructor
    · calc n = s*t := ts.symm.trans (mul_comm ..)
           _ ≤ _ := (Nat.mul_le_mul sr qlow).trans bound
    · intro eq
      have exacts : s=r := by
        by_contra h
        have hi := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne sr h) tp
        have other := (Nat.mul_le_mul_left r qlow).trans bound
        rw [eq,←ts,mul_comm t s] at other;omega
      have qeq : (roots (G ⧸ K) t).ncard=t := by
        apply le_antisymm _ qlow
        apply Nat.le_of_mul_le_mul_left (c:=r) _ (by exact Nat.card_pos)
        calc _ ≤ _ := bound
             _ = n := eq
             _ = r*t := by rw [←exacts,mul_comm s t,ts]
      obtain ⟨H,h⟩ := qlift qeq
      obtain ⟨L,hl⟩ := (lift_order K H).1
      exact ⟨L,by rw [hl,h];change t*r=n;rw [←exacts,ts]⟩
  · have cop : r.Coprime n := order.symm ▸ (prime.coprime_iff_not_dvd.mpr pn).pow_left e
    obtain ⟨low,lift⟩ := solvable_roots (G ⧸ K) n (cop.symm.dvd_of_dvd_mul_right div)
    have bound := coprime_lifts K n cop
    refine ⟨low.trans bound,fun eq => ?_⟩
    obtain ⟨H,h⟩ := lift (le_antisymm (bound.trans_eq eq) low)
    obtain ⟨L,hl⟩ := (lift_order K H).2 (h.symm ▸ cop)
    exact ⟨L,hl.trans h⟩
termination_by Nat.card G

/-- A solvable subgroup whose order is divisible by n suffices, even
when the ambient group is nonsolvable. -/
theorem solvable_subgroup {n : ℕ} (L : Subgroup G) [Group.IsSolvable L]
    (dv : n ∣ Nat.card L) (total : {x : G | x^n=1}.ncard=n) :
    ∃ H : Subgroup G, Nat.card H=n := by
  let emb : roots L n → roots G n := fun x =>
    ⟨x.val.val,congrArg Subtype.val x.2⟩
  have inj : Function.Injective emb := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : roots G n => z.val) h))
  have leq : (roots L n).ncard≤(roots G n).ncard := Nat.card_le_card_of_injective emb inj
  obtain ⟨low,lift⟩ := solvable_roots L n dv
  obtain ⟨H,eq⟩ := lift (le_antisymm (leq.trans_eq total) low)
  exact ⟨H.map L.subtype,(Subgroup.card_map_of_injective L.subtype_injective).trans eq⟩

end FrobeniusHall

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3

/-- A squarefree exponent with at least three prime factors. Each cyclic subgroup
contributes its number of generators. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), Squarefree n →
    3 ≤ n.primeFactors.card → n ∣ Nat.card G →
    (∀ L : Subgroup G, n ∣ Nat.card L → ¬Group.IsSolvable L) →
    (¬ ∃ H : Subgroup G, Nat.card H = n) →
    n < ∑ᶠ H : {H : Subgroup G // IsCyclic H ∧ Nat.card H ∣ n}, (Nat.card H.val).totient

/-- For nonsquarefree exponents only the mixed-prime case remains. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), 1 < n → ¬ Squarefree n →
    ¬ IsPrimePow n → n ∣ Nat.card G →
    (∀ L : Subgroup G, n ∣ Nat.card L → ¬Group.IsSolvable L) →
    (¬ ∃ H : Subgroup G, Nat.card H = n) →
    n < ∑ᶠ H : {H : Subgroup G // IsCyclic H ∧ Nat.card H ∣ n}, (Nat.card H.val).totient

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1.H2 := by
  intro squareCase mixedCase G _ _ n hn hd _ count
  classical
  have dv : n ∣ Nat.card G := by simpa [Nat.card_eq_fintype_card] using hd
  by_cases existsH : ∃ H : Subgroup G, Nat.card H = n
  · obtain ⟨H,hH⟩ := existsH
    have sub : (H : Set G) ⊆ {g : G | g^n=1} := fun _ hg =>
      orderOf_dvd_iff_pow_eq_one.mp (hH ▸ H.orderOf_dvd_natCard hg)
    have eqn := Set.eq_of_subset_of_ncard_le sub
      (show {g : G | g^n=1}.ncard ≤ (H : Set G).ncard by
        rw [count,← Nat.card_coe_set_eq]; exact hH.symm.le)
    exact ⟨H,fun g => Set.ext_iff.mp eqn g⟩
  have residual (L : Subgroup G) (h : n ∣ Nat.card L) (sol : Group.IsSolvable L) : False :=
    existsH (FrobeniusHall.solvable_subgroup L h count)
  by_cases one : n = 1
  · subst n
    exact ⟨⊥,by simp⟩
  have two : 2 ≤ n := by omega
  by_cases pp : IsPrimePow n
  · obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff n).mp pp
    let : Fact p.Prime := ⟨hp⟩
    exact (existsH (Sylow.exists_subgroup_card_pow_prime p dv)).elim
  have total := (SemiprimeRoots.totient_count (G := G) n).symm.trans count
  by_cases square : Squarefree n
  · have atLeastTwo := Finset.one_lt_card_iff_nontrivial.mpr
        ((Nat.not_isPrimePow_iff_nontrivial_of_two_le two).mp pp)
    by_cases card : n.primeFactors.card = 2
    · obtain ⟨p,q,hpq,hset⟩ := Finset.card_eq_two.mp card
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors by simp [hset])
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (show q ∈ n.primeFactors by simp [hset])
      have hnprod := Nat.prod_primeFactors_of_squarefree square
      rw [hset] at hnprod
      have pq : p*q = n := by simpa [hpq] using hnprod
      rw [← pq] at dv count ⊢
      exact SemiprimeRoots.frobenius_semiprime (G := G) hp hq hpq dv count
    · have lt := squareCase G n square (by omega) dv residual existsH
      rw [total] at lt
      exact (Nat.lt_irrefl _ lt).elim
  · have lt := mixedCase G n two square pp dv residual existsH
    rw [total] at lt
    exact (Nat.lt_irrefl _ lt).elim

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3

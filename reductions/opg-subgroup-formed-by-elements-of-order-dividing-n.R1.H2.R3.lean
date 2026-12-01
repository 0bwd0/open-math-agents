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

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3

/-- A squarefree exponent with at least three prime factors. Each cyclic subgroup
contributes its number of generators. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), Squarefree n →
    3 ≤ n.primeFactors.card → n ∣ Nat.card G →
    (¬ ∃ H : Subgroup G, Nat.card H = n) →
    n < ∑ᶠ H : {H : Subgroup G // IsCyclic H ∧ Nat.card H ∣ n}, (Nat.card H.val).totient

/-- For nonsquarefree exponents only the mixed-prime case remains. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), 1 < n → ¬ Squarefree n →
    ¬ IsPrimePow n → n ∣ Nat.card G →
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
    · have lt := squareCase G n square (by omega) dv existsH
      rw [total] at lt
      exact (Nat.lt_irrefl _ lt).elim
  · have lt := mixedCase G n two square pp dv existsH
    rw [total] at lt
    exact (Nat.lt_irrefl _ lt).elim

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3

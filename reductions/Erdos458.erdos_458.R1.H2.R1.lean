import OMAReductions.R_Erdos458_erdos_458_R1
import Mathlib.NumberTheory.Bertrand

/-!
# Prime squares and crowded gaps in Erdős 458

In a prime gap the exponential of its von Mangoldt mass is an integer:
multiply the least prime factors of all the prime powers in the gap.
Two distinct prime squares already give a product exceeding the lower
endpoint. This separates a necessary weak form of Brocard's conjecture.
Bertrand's postulate and exact finite arithmetic eliminate every remaining
gap containing at most two prime powers.
-/

namespace OMA.R_Erdos458_erdos_458_R1_H2_R1

open Finset ArithmeticFunction

/-- The weak prime-between-prime-squares assertion. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q →
  ∃ z : ℕ, z.Prime ∧ p^2 < z ∧ z < q^2

/-- The remaining integer inequality only concerns crowded gaps with at most one prime square. -/
def H2 : Prop := ∀ a b : ℕ, a.Prime → (b+1).Prime → 32 ≤ a → a ≤ b →
  (∀ n ∈ Ioc a b, ¬ n.Prime) →
  (∀ p q : ℕ, p.Prime → q.Prime → p^2 ∈ Ioc a b → q^2 ∈ Ioc a b → p = q) →
  let S := (Ioc a b).filter IsPrimePow
  3 ≤ S.card → (∏ n ∈ S, n.minFac) < a

theorem log_base_product (a b : ℕ) :
    (∑ n ∈ Ioc a b, vonMangoldt n) =
      Real.log ((∏ n ∈ (Ioc a b).filter IsPrimePow, n.minFac : ℕ) : ℝ) := by
  push_cast
  rw [Real.log_prod (fun n _ => by exact_mod_cast (Nat.minFac_pos n).ne')]
  simp only [sum_filter, vonMangoldt_apply]

theorem square_obstruction {a b p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpIn : p^2 ∈ Ioc a b) (hqIn : q^2 ∈ Ioc a b) :
    a < ∏ n ∈ (Ioc a b).filter IsPrimePow, n.minFac := by
  have hd : p^2 ≠ q^2 := by nlinarith
  have hs : ({p^2,q^2} : Finset ℕ) ⊆ (Ioc a b).filter IsPrimePow := by
    intro n hn
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with rfl|rfl
    · exact mem_filter.mpr ⟨hpIn, (isPrimePow_nat_iff _).mpr ⟨p,2,hp,by decide,rfl⟩⟩
    · exact mem_filter.mpr ⟨hqIn, (isPrimePow_nat_iff _).mpr ⟨q,2,hq,by decide,rfl⟩⟩
  have hprod := Finset.prod_le_prod_of_subset_of_one_le' (f := Nat.minFac) hs (fun n _ _ => Nat.minFac_pos n)
  rw [Finset.prod_pair hd] at hprod
  simp only [Nat.pow_minFac (by decide : 2 ≠ 0),hp.minFac_eq,hq.minFac_eq] at hprod
  have h := (mem_Ioc.mp hpIn).1
  nlinarith [Nat.mul_le_mul_left p hpq.le]

/-- The prime-square hypothesis is necessary: all prime-gap product bounds together imply it. -/
theorem prime_between_squares_of_gap_budgets
    (budget : ∀ k : ℕ, let a := Nat.nth Nat.Prime k
      let b := Nat.nth Nat.Prime (k+1) - 1
      (∏ n ∈ (Ioc a b).filter IsPrimePow, n.minFac) < a) : H1 := by
  intro p q hp hq hpq
  let m := Nat.count Nat.Prime (p^2)
  let k := m-1
  let z := Nat.nth Nat.Prime m
  have hi := Nat.infinite_setOfPred_prime
  have h₂ : 2 < p^2 := by nlinarith [hp.two_le]
  have hm : 0 < m := (Nat.lt_nth_iff_count_lt hi).2 (by simpa using h₂)
  have hk : k+1 = m := by dsimp [k]; omega
  have hlow : Nat.nth Nat.Prime k < p^2 :=
    (Nat.lt_nth_iff_count_lt hi).1 (show k < m by dsimp [k]; omega)
  have hz : z.Prime := Nat.nth_mem_of_infinite hi _
  have leZ : p^2 ≤ z := Nat.le_nth_count hi _
  have hlt : p^2 < z := lt_of_le_of_ne leZ (fun e =>
    Nat.Prime.not_prime_pow (x := p) (by decide : 2 ≤ 2) (e ▸ hz))
  refine ⟨z,hz,hlt,?_⟩
  by_contra! h
  have qlt : q^2 < z := lt_of_le_of_ne h (fun e =>
    Nat.Prime.not_prime_pow (x := q) (by decide : 2 ≤ 2) (e ▸ hz))
  have hqlo : Nat.nth Nat.Prime k < q^2 := hlow.trans (by nlinarith)
  have obs := square_obstruction hp hq hpq
    (mem_Ioc.mpr ⟨hlow,Nat.le_sub_one_of_lt hlt⟩)
    (mem_Ioc.mpr ⟨hqlo,Nat.le_sub_one_of_lt qlt⟩)
  have B := budget k
  dsimp only at B
  rw [hk] at B
  exact (not_lt_of_ge obs.le) B

private theorem square_unique (h : H1) {a b : ℕ} (hn : ∀ n ∈ Ioc a b, ¬ n.Prime)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h₁ : p^2 ∈ Ioc a b) (h₂ : q^2 ∈ Ioc a b) :
    p = q := by
  have step {i j : ℕ} (hi : i.Prime) (hj : j.Prime) (hij : i < j)
      (hlo : i^2 ∈ Ioc a b) (hhi : j^2 ∈ Ioc a b) : False := by
    obtain ⟨z,hz,l,r⟩ := h i j hi hj hij
    exact hn z (mem_Ioc.mpr ⟨(mem_Ioc.mp hlo).1.trans l, r.le.trans (mem_Ioc.mp hhi).2⟩) hz
  rcases lt_trichotomy p q with l|e|r
  · exact False.elim (step hp hq l h₁ h₂)
  · exact e
  · exact False.elim (step hq hp r h₂ h₁)

private theorem small_gaps (a b : ℕ) (ha : a.Prime) (ha32 : a < 32) (hb : b < 2*a)
    (hn : ∀ n ∈ Ioc a b, ¬ n.Prime) :
    (∏ n ∈ (Ioc a b).filter IsPrimePow, n.minFac) < a := by
  have cert : ∀ a : Fin 32, ∀ b : Fin 64, a.val.Prime → b.val < 2*a.val →
      ((Ioc a.val b.val).filter Nat.Prime).card = 0 →
      (∏ n ∈ (Ioc a.val b.val).filter IsPrimePow, n.minFac) < a.val := by
    decide +kernel
  apply cert ⟨a,ha32⟩ ⟨b,by omega⟩ ha hb
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  exact hn

private theorem sparse_cover {a b : ℕ} (ha : 32 ≤ a) (hb : b < 2*a)
    (hn : ∀ n ∈ Ioc a b, ¬ n.Prime)
    (hsq : ∀ p q : ℕ, p.Prime → q.Prime → p^2 ∈ Ioc a b → q^2 ∈ Ioc a b → p = q)
    (hc : ((Ioc a b).filter IsPrimePow).card ≤ 2) :
    ∃ r s u v : ℕ, r.Prime ∧ s.Prime ∧ 2 ≤ u ∧ 3 ≤ v ∧
      r^u < 2*a ∧ s^v < 2*a ∧
      ∀ n ∈ Ioc a b, IsPrimePow n → n = r^u ∨ n = s^v := by
  let S := (Ioc a b).filter IsPrimePow
  have rep (n : ℕ) (h : n ∈ S) : ∃ r u : ℕ, r.Prime ∧ 2 ≤ u ∧ n = r^u := by
    obtain ⟨hi,hp⟩ := mem_filter.mp h
    obtain ⟨r,u,hr,hu,rfl⟩ := (isPrimePow_nat_iff n).mp hp
    refine ⟨r,u,hr,?_,rfl⟩
    by_contra! h
    have eu : u = 1 := by omega
    subst u
    exact hn _ hi (by simpa)
  have top {n : ℕ} (h : n ∈ S) : n < 2*a := (mem_Ioc.mp (mem_filter.mp h).1).2.trans_lt hb
  have cover {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hS : S = {x,y}) :
      ∃ r s u v : ℕ, r.Prime ∧ s.Prime ∧ 2 ≤ u ∧ 3 ≤ v ∧
        r^u < 2*a ∧ s^v < 2*a ∧ ∀ n ∈ Ioc a b, IsPrimePow n → n = r^u ∨ n = s^v := by
    obtain ⟨r,u,hr,hu,rfl⟩ := rep _ hx
    obtain ⟨s,v,hs,hv,rfl⟩ := rep _ hy
    have hcases (n : ℕ) (hn : n ∈ Ioc a b) (hp : IsPrimePow n) : n = r^u ∨ n = s^v := by
      have hm : n ∈ S := mem_filter.mpr ⟨hn,hp⟩
      simpa only [hS,mem_insert,mem_singleton] using hm
    by_cases h3 : 3 ≤ v
    · exact ⟨r,s,u,v,hr,hs,hu,h3,top hx,top hy,hcases⟩
    have hu3 : 3 ≤ u := by
      by_contra! he
      have eu : u = 2 := by omega
      have ev : v = 2 := by omega
      subst u; subst v
      exact hxy (congrArg (fun t : ℕ => t^2) (hsq r s hr hs (mem_filter.mp hx).1 (mem_filter.mp hy).1))
    exact ⟨s,r,v,u,hs,hr,hv,hu3,top hy,top hx,fun n hi hp => (hcases n hi hp).symm⟩
  by_cases htwo : S.card = 2
  · obtain ⟨x,y,hxy,hS⟩ := card_eq_two.mp htwo
    exact cover (by simp [hS]) (by simp [hS]) hxy hS
  by_cases hne : S.Nonempty
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨r,u,hr,hu,he⟩ := rep x hx
    have hc' : S.card ≤ 1 := by change S.card ≤ 2 at hc; omega
    refine ⟨r,2,u,3,hr,Nat.prime_two,hu,le_rfl,he ▸ top hx,by omega,?_⟩
    intro n hi hp
    exact Or.inl ((Finset.card_le_one.mp hc' _ (mem_filter.mpr ⟨hi,hp⟩) _ hx).trans he)
  · exact ⟨2,2,2,3,Nat.prime_two,Nat.prime_two,le_rfl,le_rfl,by omega,by omega,
      fun n hi hp => False.elim (hne ⟨n,mem_filter.mpr ⟨hi,hp⟩⟩)⟩

theorem main : H1 → H2 → OMA.R_Erdos458_erdos_458_R1.H2 := by
  intro squares crowded k
  let A := Nat.nth (_root_.Prime : ℕ → Prop)
  let a := A k
  let b := A (k+1) - 1
  have hset : Set.ofPred (_root_.Prime : ℕ → Prop) = Set.ofPred Nat.Prime := by
    ext n; exact Nat.prime_iff.symm
  have hi : (Set.ofPred (_root_.Prime : ℕ → Prop)).Infinite := hset ▸ Nat.infinite_setOfPred_prime
  have mono : StrictMono A := Nat.nth_strictMono hi
  have prime (j : ℕ) : (A j).Prime := Nat.prime_iff.mpr (Nat.nth_mem_of_infinite hi j)
  have hab' : A k < A (k+1) := mono (Nat.lt_succ_self _)
  have hab : a ≤ b := Nat.le_sub_one_of_lt hab'
  have hnext : b+1 = A (k+1) := by dsimp [b]; omega
  have gap : ∀ n ∈ Ioc a b, ¬ n.Prime := by
    intro n hn hp
    obtain ⟨j,hj⟩ := Nat.subset_range_nth (p := (_root_.Prime : ℕ → Prop)) (Nat.prime_iff.mp hp)
    change A j = n at hj
    have hl : A k < A j := hj.symm ▸ (mem_Ioc.mp hn).1
    have hu : A j < A (k+1) := by rw [hj, ← hnext]; exact Nat.lt_succ_of_le (mem_Ioc.mp hn).2
    have := mono.lt_iff_lt.mp hl
    have := mono.lt_iff_lt.mp hu
    omega
  obtain ⟨z,hz,haz,hza⟩ := Nat.exists_prime_lt_and_le_two_mul a (prime k).ne_zero
  have hb : b < 2*a := by
    by_contra! H
    exact gap z (mem_Ioc.mpr ⟨haz,hza.trans H⟩) hz
  dsimp only
  intro hard
  change (∑ n ∈ Ioc a b, vonMangoldt n) < Real.log (a : ℝ)
  rw [log_base_product]
  apply Real.log_lt_log (by exact_mod_cast Finset.prod_pos (fun n _ => Nat.minFac_pos n))
  apply Nat.cast_lt.mpr
  by_cases large : 32 ≤ a
  · have uniq := square_unique squares gap
    apply crowded a b (prime k) (hnext ▸ prime (k+1)) large hab gap uniq
    by_contra! hs
    have hc : ((Ioc a b).filter IsPrimePow).card ≤ 2 := by omega
    exact hard ⟨large,sparse_cover large hb gap uniq hc⟩
  · exact small_gaps a b (prime k) (by omega) hb gap

end OMA.R_Erdos458_erdos_458_R1_H2_R1

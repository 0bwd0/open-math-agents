import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1

/-! # Reduction to carry tests at large primes occurring to the first power

Only primes p with p^(2r+2)>T that divide a window term exactly once require a positive-density estimate. All other cofactor failures together occupy a vanishing fraction of multipliers. -/
-- Credit: @Aranduil
open Finset Filter
open scoped Classical
namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1_H3_R2

private lemma base_large {k : ℕ} (hk : 6<k) : k+2≤(k+1).factorial^(k+1) := by
  have f := Nat.self_le_factorial (k+1)
  have p := Nat.pow_le_pow_left f 2
  have q : (k+1).factorial^2≤(k+1).factorial^(k+1) :=
    Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega)
  nlinarith only [p,q,hk]

private lemma single_test {p x i : ℕ} (pp : p.Prime) (odd : Odd p) (xpos : 0<x)
    (div : p∣x) (sq : ¬p^2∣x) (hit : 2*i<p → ∃ j : ℕ, 0<j ∧ p^j≤2*((x/p)%p^j)) :
    let e := padicValNat p x
    let u := Nat.divMaxPow x p
    let c := 2*i/p^e
    (2*i<p → p^e<2*u) ∧ (p≤2*i ∨ p^e+p≤2*u →
      e≤(if p≤2*i then 1 else 0)+((Icc 1 (Nat.log p (2*u+c))).filter (fun j => p^j≤2*(u%p^j)+c)).card) := by
  intro e u c
  have ep : 0<e := by simpa only [e,←Nat.factorization_def _ pp] using pp.factorization_pos_of_dvd xpos.ne' div
  have one : e=1 := by
    by_contra no
    apply sq
    exact (pow_dvd_pow p (by omega : 2≤e)).trans (pow_padicValNat_dvd : p^e∣x)
  have f : p*u=x := by simpa only [one,pow_one] using (show p^e*u=x from Nat.pow_padicValNat_mul_divMaxPow p x)
  have uq : x/p=u := by rw [←f,Nat.mul_comm p u,Nat.mul_div_cancel _ pp.pos]
  by_cases low : 2*i<p
  · obtain ⟨j,jp,carry⟩ := hit low
    rw [uq] at carry
    have cap : p^j≤2*u := carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
    have lead := (Nat.le_self_pow jp.ne' p).trans cap
    obtain ⟨v,hv⟩ := odd
    have strict : p<2*u := by omega
    have z : c=0 := by simp only [c,one,pow_one,Nat.div_eq_of_lt low]
    have member : j∈(Icc 1 (Nat.log p (2*u+c))).filter (fun l => p^l≤2*(u%p^l)+c) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨jp,(Nat.le_log_iff_pow_le pp.one_lt (by omega)).mpr (by omega)⟩,by omega⟩
    have pos := Finset.card_pos.mpr ⟨j,member⟩
    simp only [one,pow_one,if_neg (by omega : ¬p≤2*i),zero_add]
    exact ⟨fun _ => strict,fun _ => pos⟩
  · simp only [one,pow_one,if_pos (by omega : p≤2*i)]
    exact ⟨fun h => False.elim (low h),fun _ => by omega⟩

/-- Exceptional multipliers from all small primes and all repeated large prime factors. -/
def H1 : Prop := ∀ k m : ℕ, 6<k → 0 < m → ∀ᶠ r : ℕ in atTop, ∀ T : ℕ, 2^(17*r^2)≤T →
    let M := (k+1).factorial^(k+1)
    let N := fun t : ℕ => (t+1)*M-1
    let ok := fun t i p : ℕ =>
      let e := padicValNat p (N t-i)
      let u := Nat.divMaxPow (N t-i) p
      let c := 2*i/p^e
      (2*i<p → p^e<2*u) ∧ (p≤2*i ∨ p^e+p≤2*u →
        e≤(if p≤2*i then 1 else 0)+((Icc 1 (Nat.log p (2*u+c))).filter
          (fun j => p^j≤2*(u%p^j)+c)).card)
    m*((range T).filter (fun t => ∃ i∈range (k+1), ∃ p∈Ioc (k+1) (M*T),
      p.Prime ∧ p∣N t-i ∧ (p^(2*(r+1))≤T ∨ p^2∣N t-i) ∧ ¬ok t i p)).card<T

/-- A positive fraction of multipliers pass a single-carry test at the remaining primes. -/
def H2 : Prop := ∀ k : ℕ, 6<k → ∃ m : ℕ, 0 < m ∧ ∀ R : ℕ, ∃ r≥R, ∃ T : ℕ, 2^(17*r^2)≤T ∧
    let M := (k+1).factorial^(k+1)
    let N := fun t : ℕ => (t+1)*M-1
    T ≤ m * ((range T).filter (fun t => ∀ i≤k, ∀ p : ℕ, p.Prime → k+1<p →
      T<p^(2*(r+1)) → p∣N t-i → ¬p^2∣N t-i → 2*i<p →
      ∃ j : ℕ, 0<j ∧ p^j≤2*(((N t-i)/p)%p^j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1.H3 := by
  classical
  intro small tail k hk
  obtain ⟨m,mp,dense⟩ := tail k hk
  obtain ⟨R,localRare⟩ := Filter.eventually_atTop.mp (small k m hk mp)
  obtain ⟨r,rr,T,fit,large⟩ := dense R
  let M := (k+1).factorial^(k+1)
  let N := fun t : ℕ => (t+1)*M-1
  let ok := fun t i p : ℕ =>
      let e := padicValNat p (N t-i)
      let u := Nat.divMaxPow (N t-i) p
      let c := 2*i/p^e
      (2*i<p → p^e<2*u) ∧ (p≤2*i ∨ p^e+p≤2*u →
        e≤(if p≤2*i then 1 else 0)+((Icc 1 (Nat.log p (2*u+c))).filter
          (fun j => p^j≤2*(u%p^j)+c)).card)
  let B := (range T).filter (fun t => ∃ i∈range (k+1), ∃ p∈Ioc (k+1) (M*T),
    p.Prime ∧ p∣N t-i ∧ (p^(2*(r+1))≤T ∨ p^2∣N t-i) ∧ ¬ok t i p)
  let A := (range T).filter (fun t => ∀ i≤k, ∀ p : ℕ, p.Prime → k+1<p →
    T<p^(2*(r+1)) → p∣N t-i → ¬p^2∣N t-i → 2*i<p →
    ∃ j : ℕ, 0<j ∧ p^j≤2*(((N t-i)/p)%p^j))
  have rare : m*B.card<T := localRare r rr T fit
  change T ≤ m * A.card at large
  have exist : ∃ t∈A,t∉B := by
    by_contra! h
    have le := Nat.mul_le_mul_left m (Finset.card_le_card (show A⊆B from h))
    omega
  obtain ⟨t,ta,tb⟩ := exist
  have lower : k<N t := by
    have bigger : M≤(t+1)*M := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have b : k+2≤M := base_large hk
    change k < (t+1)*M-1
    omega
  obtain ⟨lim,remaining⟩ := Finset.mem_filter.mp ta
  refine ⟨t+1,Nat.succ_pos _,lower,?_⟩
  intro i hi p pp lp dv
  change ok t i p
  have ni : 0<N t-i := by omega
  have tv := Finset.mem_range.mp lim
  have upper : N t-i≤M*T := calc
    _ ≤ (t+1)*M := by dsimp [N]; omega
    _ = M*(t+1) := Nat.mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_left _ tv
  by_cases other : p^(2*(r+1))≤T ∨ p^2∣N t-i
  · by_contra fail
    apply tb
    simp only [B,Finset.mem_filter]
    exact ⟨lim,i,Finset.mem_range.mpr (by omega),p,Finset.mem_Ioc.mpr ⟨lp,(Nat.le_of_dvd ni dv).trans upper⟩,pp,dv,other,fail⟩
  · push Not at other
    exact single_test pp (pp.odd_of_ne_two (by omega)) ni dv other.2 (remaining i hi p pp lp other.1 dv other.2)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1_H3_R2

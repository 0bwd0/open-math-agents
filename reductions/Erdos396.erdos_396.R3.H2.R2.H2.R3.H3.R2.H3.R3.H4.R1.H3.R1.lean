import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1

/-! # A growing prime cutoff for the factorial-progression carry problem

At length T>=2^(17r²) every cofactor failure belonging to primes at most 2^r
has a vanishing combined proportion. A positive proportion passing the remaining
tests along an unbounded sequence of r therefore gives a simultaneous witness. -/
-- Credit: @Aranduil
open Finset Filter
open scoped Classical
namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1_H3_R1

private lemma base_large {k : ℕ} (hk : 6<k) : k+2≤(k+1).factorial^(k+1) := by
  have f := Nat.self_le_factorial (k+1)
  have p := Nat.pow_le_pow_left f 2
  have q : (k+1).factorial^2≤(k+1).factorial^(k+1) :=
    Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega)
  nlinarith only [p,q,hk]

/-- Vanishing proportion of bad multipliers for all small primes and offsets together. -/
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
    m*((range T).filter (fun t => ∃ i∈range (k+1), ∃ p∈Ioc (k+1) (2^r),
      p.Prime ∧ p∣N t-i ∧ ¬ok t i p)).card<T

/-- Sufficient large-prime estimate. Along arbitrarily large r, a fixed positive
fraction of multipliers must pass the tests only at primes above the growing cutoff. -/
def H2 : Prop := ∀ k : ℕ, 6<k → ∃ m : ℕ, 0 < m ∧ ∀ R : ℕ, ∃ r≥R, ∃ T : ℕ, 2^(17*r^2)≤T ∧
    let M := (k+1).factorial^(k+1)
    let N := fun t : ℕ => (t+1)*M-1
    let ok := fun t i p : ℕ =>
      let e := padicValNat p (N t-i)
      let u := Nat.divMaxPow (N t-i) p
      let c := 2*i/p^e
      (2*i<p → p^e<2*u) ∧ (p≤2*i ∨ p^e+p≤2*u →
        e≤(if p≤2*i then 1 else 0)+((Icc 1 (Nat.log p (2*u+c))).filter
          (fun j => p^j≤2*(u%p^j)+c)).card)
    T ≤ m * ((range T).filter (fun t => ∀ i≤k, ∀ p : ℕ, p.Prime → k+1<p →
      2^r<p → p∣N t-i → ok t i p)).card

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
  let B := (range T).filter (fun t => ∃ i∈range (k+1), ∃ p∈Ioc (k+1) (2^r),
    p.Prime ∧ p∣N t-i ∧ ¬ok t i p)
  let A := (range T).filter (fun t => ∀ i≤k, ∀ p : ℕ, p.Prime → k+1<p →
    2^r<p → p∣N t-i → ok t i p)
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
  by_cases smallP : p≤2^r
  · by_contra fail
    apply tb
    simp only [B,Finset.mem_filter]
    exact ⟨lim,i,Finset.mem_range.mpr (by omega),p,Finset.mem_Ioc.mpr ⟨lp,smallP⟩,pp,dv,fail⟩
  · exact remaining i hi p pp lp (by omega) dv

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1_H3_R1

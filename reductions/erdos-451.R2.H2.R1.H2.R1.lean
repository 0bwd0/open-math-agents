import OMAReductions.R_erdos_451_R2_H2_R1

/-! # Long separations suffice for the short-block correlation estimate

At L=u⁴, the diagonal and all separations through u² have a negligible total
contribution once the reciprocal box density is at most u. An explicit dyadic
choice of u gives windows on arbitrarily small exponential scales. -/
-- Credit: @Aranduil
open Finset Filter
namespace OMA.R_erdos_451_R2_H2_R1_H2_R1

private lemma scale {m : ℕ} (hm : 0 < m) :
    ∀ᶠ k : ℕ in atTop,
      let u := 2^(k/(8*m))
      8≤u ∧ (2*u^4+3*k+2)^m<2^k := by
  filter_upwards [Filter.eventually_ge_atTop ((8*m)*(8*m))] with k hk
  let q := k/(8*m)
  let u := 2^q
  have pos : 0<8*m := by omega
  have lower : 8*m≤q := (Nat.le_div_iff_mul_le pos).mpr hk
  have qpos : 0<q := by omega
  have us : q+1≤u := Nat.lt_two_pow_self
  have big : 8≤u := by omega
  have kup : k<(q+1)*(8*m) := by
    have := Nat.mod_add_div k (8*m)
    have := Nat.mod_lt k pos
    dsimp [q]
    rw [Nat.add_mul,one_mul,Nat.mul_comm (k/(8*m)) (8*m)]
    omega
  have ksq : k≤u^2 := by
    calc k ≤ (q+1)*(8*m) := kup.le
         _ ≤ u*u := Nat.mul_le_mul us (by omega)
         _ = _ := by ring
  have uord : u^2≤u^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have Lpos : 1≤u^4 := Nat.one_le_pow _ _ (by omega)
  have c : 2*u^4+3*k+2≤u^5 := by
    calc 2*u^4+3*k+2 ≤ 7*u^4 := by omega
         _ ≤ u*u^4 := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring
  have qk : 8*m*q≤k := by simpa only [q,Nat.mul_comm] using Nat.div_mul_le_self k (8*m)
  have expSmall : q*5*m<k := by
    have p : 0 < m*q := Nat.mul_pos hm qpos
    nlinarith only [p,qk]
  refine ⟨big,(Nat.pow_le_pow_left c m).trans_lt ?_⟩
  change (((2^q)^5)^m:ℕ)<2^k
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by simpa only [Nat.mul_assoc] using expSmall)

private lemma discard_near (u P B : ℕ) (K : ℕ → ℕ) (big : 8≤u) (bp : 0<B)
    (density : P≤u*B) (cap : ∀ t,K t≤B)
    (far : 4*P*(∑ d ∈ Ico (u^2) (u^4),(u^4-d)*K (d+1)) ≤ 3*((u^4+1)*B)^2) :
    P*((u^4+1)*B+2*(∑ d ∈ range (u^4),(u^4-d)*K (d+1))) < 2*((u^4+1)*B)^2 := by
  let L := u^4
  let N := u^2
  let f := fun d : ℕ => (L-d)*K (d+1)
  have pos : 0<u := by omega
  have order : N≤L := Nat.pow_le_pow_right pos (by decide)
  have near : (∑ d ∈ range N,f d) ≤ N*((L+1)*B) := by
    calc _ ≤ ∑ d ∈ range N,((L+1)*B) := Finset.sum_le_sum (fun d _ => Nat.mul_le_mul (by dsimp [L]; omega) (cap (d+1)))
         _ = _ := by simp
  have poly : 2*u*(1+2*N) < L+1 := by
    have le : 1≤u^2 := Nat.one_le_pow _ _ (by omega)
    have small := Nat.mul_le_mul_right u le
    have large := Nat.mul_le_mul_right (u^3) (show 6≤u by omega)
    dsimp [L,N]
    nlinarith only [small,large]
  have nearAll : 2*(P*((L+1)*B+2*(∑ d ∈ range N,f d))) < ((L+1)*B)^2 := by
    calc _ ≤ 2*((u*B)*((L+1)*B+2*(N*((L+1)*B)))) :=
           Nat.mul_le_mul_left _ (Nat.mul_le_mul density (Nat.add_le_add_left (Nat.mul_le_mul_left _ near) _))
         _ = (2*u*(1+2*N))*((L+1)*B^2) := by ring
         _ < (L+1)*((L+1)*B^2) := Nat.mul_lt_mul_of_pos_right poly (by positivity)
         _ = _ := by ring
  have sum := Finset.sum_range_add_sum_Ico f order
  change P*((L+1)*B+2*(∑ d ∈ range L,f d)) < 2*((L+1)*B)^2
  change 4*P*(∑ d ∈ Ico N L,f d) ≤ 3*((L+1)*B)^2 at far
  rw [← sum]
  nlinarith only [nearAll,far]

/-- At each positive dyadic rate, the reciprocal density is eventually smaller than u. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop,
    let S := (Ioo k (2*k)).filter Nat.Prime
    (∏ p ∈ S,p) ≤ 2^(k/(8*m))*(∏ p ∈ S,((p-k-1)/2+1))

/-- Only distant pairs of positions remain. Here L=u⁴, and the sum starts at distance u²+1. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop,
    let u := 2^(k/(8*m))
    let S := (Ioo k (2*k)).filter Nat.Prime
    let P := ∏ p ∈ S,p
    let K := fun t : ℕ => ∏ p ∈ S,
      (let w := (p-k-1)/2+1
       let r := t%p
       (w-r)+(w-(p-r)))
    4*P*(∑ d ∈ Ico (u^2) (u^4),(u^4-d)*K (d+1)) ≤ 3*((u^4+1)*K 0)^2

theorem main : H1 → H2 → OMA.R_erdos_451_R2_H2_R1.H2 := by
  intro density distant m hm
  filter_upwards [density m hm,distant m hm,scale hm] with k den far size
  let u := 2^(k/(8*m))
  let S := (Ioo k (2*k)).filter Nat.Prime
  let P := ∏ p ∈ S,p
  let w := fun p : ℕ => (p-k-1)/2+1
  let B := ∏ p ∈ S,w p
  let K := fun t : ℕ => ∏ p ∈ S,((w p-t%p)+(w p-(p-t%p)))
  have width (p : ℕ) (hp : p∈S) : w p≤p := by
    have := (Finset.mem_filter.mp hp).2.pos
    dsimp [w]; omega
  have zero : K 0=B := by
    apply Finset.prod_congr rfl
    intro p hp
    simp only [Nat.zero_mod,Nat.sub_zero,Nat.sub_eq_zero_of_le (width p hp),add_zero]
  have cap (t : ℕ) : K t≤B := by
    apply Finset.prod_le_prod' (s:=S)
    intro p hp
    have := width p hp
    have := Nat.mod_lt t (Finset.mem_filter.mp hp).2.pos
    omega
  have bp : 0<B := Finset.prod_pos fun p _ => Nat.succ_pos _
  change 4*P*(∑ d ∈ Ico (u^2) (u^4),(u^4-d)*K (d+1)) ≤ 3*((u^4+1)*K 0)^2 at far
  rw [zero] at far
  refine ⟨u^4,size.2,?_⟩
  change P*((u^4+1)*K 0+2*(∑ d ∈ range (u^4),(u^4-d)*K (d+1))) < 2*((u^4+1)*K 0)^2
  rw [zero]
  exact discard_near u P B K size.1 bp den cap far

end OMA.R_erdos_451_R2_H2_R1_H2_R1

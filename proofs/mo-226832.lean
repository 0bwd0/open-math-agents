import OMAStatements.S_mo_226832
import Mathlib

namespace OMA.S_mo_226832
private theorem paired (n k : ℕ) (hn : Odd n) (hk : Even k) :
    n.choose (k+1) % 2 = n.choose k % 2 := by
  by_cases h : k ≤ n
  · have e := congrArg (fun m : ℕ => m % 2) (Nat.choose_succ_right_eq n k)
    have h₁ : (k+1)%2 = 1 := by rcases hk with ⟨s,hs⟩; omega
    have h₂ : (n-k)%2 = 1 := by rcases hn with ⟨t,ht⟩; rcases hk with ⟨s,hs⟩; omega
    simpa only [Nat.mul_mod _ (k+1), Nat.mul_mod _ (n-k), h₁, h₂, Nat.mul_one, Nat.mod_mod] using e
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1), Nat.choose_eq_zero_of_lt (by omega : n < k)]

private theorem reduceScalarAt {A : Type*} [AddCommGroup A] (n : ℕ) (y : A)
    (h : 2 • y = 0) : n • y = (n%2) • y := by
  conv_lhs => rw [← Nat.mod_add_div n 2]
  rw [add_nsmul, mul_nsmul, h, nsmul_zero, add_zero]
end OMA.S_mo_226832

open OMA.S_mo_226832 in
theorem OMA.solution : type_of% @OMA.S_mo_226832.main := by
  intro I M _ _ β ρ S two ex red adem a b ha hb hab x
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  unfold intSq
  rw [red b ⟨v,hv⟩, adem (a-1) b (by omega), map_sum, Finset.sum_filter]
  rw [show (a-1)/2 = a/2 by omega]
  apply Finset.sum_congr rfl
  intro c hc
  have hc' := Finset.mem_range.mp hc
  by_cases h : Odd c
  · rw [if_pos h, red c h]
    have ht : a-1+b-c = a+b-c-1 := by omega
    rw [ht, ← β.map_nsmul]
    apply congrArg β
    rw [reduceScalarAt (coeff (a-1) b c) _ (two _), reduceScalarAt (coeff a b c) _ (two _)]
    congr 1
    unfold coeff
    obtain ⟨w,hw⟩ := h
    have hn : Odd (b-c-1) := ⟨(b-c-1)/2, by omega⟩
    have hk : Even (a-1-2*c) := ⟨(a-1-2*c)/2, by omega⟩
    rw [show a-2*c = (a-1-2*c)+1 by omega]
    exact (paired _ _ hn hk).symm
  · rw [if_neg h, β.map_nsmul]
    have he : c%2 = 0 := by
      by_contra hn
      exact h ⟨c/2, by omega⟩
    have ho : Odd (a-1+b-c) := ⟨(a-1+b-c)/2, by omega⟩
    rw [← red _ ho, ex, nsmul_zero]

import OMAStatements.S_mo_420634
import Mathlib
open Polynomial OMA.S_mo_420634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420634.main) := by
  rintro ⟨n,a,hc,havoid,v,x,y,_,hne⟩
  cases n with
  | zero =>
    apply hne
    simpa [form] using hc v
  | succ m =>
    let n := m+1
    let b : ℕ → ℂ := fun i => ((a i).eval (C 1)).eval 0
    have hb : b n ≠ 0 := by
      have h := havoid 1 one_ne_zero 1 0 (Or.inl one_ne_zero)
      have htop : form n a 0 1 1 0 = b n := by
        unfold form
        rw [Finset.sum_eq_single n]
        · simp [b]
        · intro j hj hjn
          have hjlt : j < n := by have := Finset.mem_range.mp hj; omega
          simp [zero_pow (Nat.sub_ne_zero_of_lt hjlt)]
        · simp
      exact htop ▸ h
    let p : Polynomial ℂ := ∑ i ∈ Finset.range (n+1), C (b i) * X^i
    have hrootless (z : ℂ) : p.eval z ≠ 0 := by
      simpa [p, eval_finsetSum, form, b, n] using havoid 1 one_ne_zero z 1 (Or.inr one_ne_zero)
    have hd : p.degree = 0 := by
      by_contra hn
      obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p hn
      exact hrootless z hz
    have he := eq_C_of_natDegree_eq_zero (p := p) (by simp [natDegree, hd])
    have hc' := congrArg (fun q : Polynomial ℂ => q.coeff n) he
    apply hb
    simpa [p, finset_sum_coeff, coeff_C_mul_X_pow, coeff_C, n] using hc'

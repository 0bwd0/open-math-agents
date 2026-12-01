import OMAReductions.R_erdos_451_R2_H2_R1_H2_R1

-- Credit: @Aranduil
open Finset Filter

namespace Erdos451Density

/-- Among distinct integers above k, the smallest gaps are worst for the density.
This binomial estimate applies to any finite set, without primality assumptions. -/
theorem density_binomial (k : ℕ) (S : Finset ℕ) (above : ∀ p∈S, k<p) :
    (∏ p ∈ S,p) ≤ 2^S.card * (k+S.card).choose S.card * ∏ p ∈ S,((p-k-1)/2+1) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S maximal ih =>
    have fresh : p∉S := fun hp => (Nat.lt_irrefl p) (maximal p hp)
    let r := S.card
    let B := ∏ q ∈ S,((q-k-1)/2+1)
    let w := (p-k-1)/2+1
    have low := above p (Finset.mem_insert_self _ _)
    have incl : insert p S ⊆ Ioc k p := by
      intro q hq
      refine Finset.mem_Ioc.mpr ⟨above q hq,?_⟩
      rcases Finset.mem_insert.mp hq with rfl | mem
      · exact le_rfl
      · exact (maximal q mem).le
    have sep : r+1≤p-k := by
      simpa only [Finset.card_insert_of_notMem fresh,Nat.card_Ioc,r] using Finset.card_le_card incl
    have ratio : (r+1)*p≤2*w*(k+r+1) := by
      have h := Nat.mul_le_mul_right k sep
      have ww : p-k≤2*w := by dsimp [w]; omega
      have z := Nat.mul_le_mul_right (k+r+1) ww
      have idp : k+(p-k)=p := by omega
      calc (r+1)*p = (r+1)*k+(r+1)*(p-k) := by rw [← Nat.mul_add,idp]
           _ ≤ (p-k)*k+(r+1)*(p-k) := by omega
           _ = (p-k)*(k+r+1) := by ring
           _ ≤ _ := z
    have prev : (∏ q ∈ S,q)≤2^r*(k+r).choose r*B :=
      ih (fun q hq => above q (Finset.mem_insert_of_mem hq))
    simp only [Finset.prod_insert fresh, Finset.card_insert_of_notMem fresh]
    change p*(∏ q ∈ S,q) ≤ 2^(r+1)*(k+(r+1)).choose (r+1)*(w*B)
    apply Nat.le_of_mul_le_mul_left (c:=r+1) _ (by omega)
    calc
      (r+1)*(p*(∏ q ∈ S,q)) ≤ (r+1)*p*(2^r*(k+r).choose r*B) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ prev
      _ ≤ (2*w*(k+r+1))*(2^r*(k+r).choose r*B) := Nat.mul_le_mul_right _ ratio
      _ = ((k+r+1)*(k+r).choose r)*(2^r*2*w*B) := by ring
      _ = (r+1)*(2^(r+1)*(k+(r+1)).choose (r+1)*(w*B)) := by
        rw [Nat.add_one_mul_choose_eq,pow_succ,← Nat.add_assoc]
        ring

end Erdos451Density


namespace Erdos451Density
open Finset Filter

/-- Primes in the band have arbitrarily small linear density. -/
theorem sparse_band (c : ℝ) (hc : 0<c) :
    ∀ᶠ k : ℕ in atTop, ((((Ioo k (2*k)).filter Nat.Prime).card:ℕ):ℝ) ≤ c*k := by
  let C := Real.log 4 + 1
  have t : Tendsto (fun k : ℕ => ((2*k:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k : ℕ => by omega : ∀ k : ℕ,k≤2*k) tendsto_id)
  have sch := t.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  have large := (Real.tendsto_log_atTop.comp t).eventually_ge_atTop (2*C/c)
  filter_upwards [sch,large,Filter.eventually_ge_atTop (2:ℕ)] with k cheb logbound hk
  let S := (Ioo k (2*k)).filter Nat.Prime
  have incl : S⊆Nat.primesLE (2*k) := by
    intro p hp
    obtain ⟨hl,pr⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioo.mp hl).2.le,pr⟩
  have card := Finset.card_le_card incl
  rw [Nat.primesLE_card_eq_primeCounting] at card
  simp only [Nat.floor_natCast] at cheb
  have lp : 0<Real.log ((2*k:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1<2*k by omega))
  calc (S.card:ℝ) ≤ ((2*k).primeCounting:ℝ) := by exact_mod_cast card
       _ ≤ C*((2*k:ℕ):ℝ)/Real.log ((2*k:ℕ):ℝ) := cheb
       _ ≤ c*k := by
         apply (div_le_iff₀ lp).mpr
         have q := (div_le_iff₀ hc).mp logbound
         push_cast
         have q' : 2*C ≤ Real.log (2*(k:ℝ))*c := by push_cast at q; exact q
         nlinarith only [mul_le_mul_of_nonneg_right q' (Nat.cast_nonneg k)]

/-- A single term of the binomial theorem gives an exponential bound with a tunable parameter. -/
theorem binomial_exp (k r : ℕ) {x : ℝ} (hx : 0<x) :
    (2:ℝ)^r*((k+r).choose r:ℝ) ≤ Real.exp (x*(k+r)+(2/x)*r) := by
  have term : x^r*((k+r).choose r:ℝ)≤(x+1)^(k+r) := by
    rw [add_pow]
    simpa only [one_pow,mul_one] using (Finset.single_le_sum (f:=fun i => x^i*1^(k+r-i)*((k+r).choose i:ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (show r<k+r+1 by omega)))
  have mult := mul_le_mul_of_nonneg_left term (pow_nonneg (by positivity : 0≤2/x) r)
  calc (2:ℝ)^r*((k+r).choose r:ℝ) = (2/x)^r*(x^r*((k+r).choose r:ℝ)) := by
         rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ (ne_of_gt hx)]
       _ ≤ (2/x)^r*(x+1)^(k+r) := mult
       _ ≤ (Real.exp (2/x))^r*(Real.exp x)^(k+r) := by
         apply mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (by positivity)
         · linarith [Real.add_one_le_exp (2/x)]
         · exact Real.add_one_le_exp x
       _ = _ := by
         rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
         congr 1
         push_cast
         ring

end Erdos451Density


namespace Erdos451Density
open Finset Filter

/-- The reciprocal density of the low-residue CRT box grows subexponentially.
Thus even at arbitrarily small fixed exponential scales the diagonal contribution
to the normalized second moment tends to zero. -/
theorem reciprocal_subexponential (ε : ℝ) (pos : 0<ε) :
    ∀ᶠ k : ℕ in atTop,
      let S := (Ioo k (2*k)).filter Nat.Prime
      ((∏ p ∈ S,p : ℕ):ℝ) ≤ Real.exp (ε*k)*((∏ p ∈ S,((p-k-1)/2+1) : ℕ):ℝ) := by
  let x := ε/4
  have xp : 0<x := by dsimp [x]; positivity
  let c := ε*x/4
  have cp : 0<c := by dsimp [c]; positivity
  filter_upwards [sparse_band c cp] with k sparse
  intro S
  let r := S.card
  let B := ∏ p ∈ S,((p-k-1)/2+1)
  have above : ∀ p∈S,k<p := fun p hp => (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).1
  have incl : S⊆Ioc k (2*k) := by
    intro p hp
    obtain ⟨hl,hu⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Ioc.mpr ⟨hl,hu.le⟩
  have rcap : r≤k := by
    have := Finset.card_le_card incl
    rw [Nat.card_Ioc] at this
    dsimp [r]
    omega
  have rreal : (r:ℝ)≤k := by exact_mod_cast rcap
  have one : x*((k:ℝ)+r)≤(ε/2)*k := by
    have q := mul_le_mul_of_nonneg_left rreal xp.le
    dsimp [x] at q ⊢
    linarith
  have two : (2/x)*(r:ℝ) ≤ (ε/2)*k := by
    rw [div_mul_eq_mul_div,div_le_iff₀ xp]
    change (r:ℝ)≤c*k at sparse
    dsimp [c] at sparse
    linarith
  have base : ((∏ p ∈ S,p : ℕ):ℝ)≤(2:ℝ)^r*((k+r).choose r:ℝ)*(B:ℝ) := by
    exact_mod_cast density_binomial k S above
  refine base.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg B))
  exact (binomial_exp k r xp).trans (Real.exp_le_exp.mpr (by linarith))

end Erdos451Density


namespace Erdos451Density
open Finset Filter

/-- At the specific exponential scale used below, the inverse density is eventually at most u. -/
theorem dyadic_density (m : ℕ) (hm : 0 < m) :
    ∀ᶠ k : ℕ in atTop,
      let S := (Ioo k (2*k)).filter Nat.Prime
      (∏ p ∈ S,p) ≤ 2^(k/(8*m))*(∏ p ∈ S,((p-k-1)/2+1)) := by
  let ε := Real.log 2/(16*(m:ℝ))
  have lm : 0<Real.log 2 := Real.log_pos (by norm_num)
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have ep : 0<ε := by dsimp [ε]; positivity
  filter_upwards [reciprocal_subexponential ε ep,Filter.eventually_ge_atTop (8*m)] with k den hk
  let q := k/(8*m)
  have pos : 0<8*m := by omega
  have qp : 1≤q := (Nat.le_div_iff_mul_le pos).mpr (by simpa using hk)
  have upper : k<(q+1)*(8*m) := by
    have := Nat.mod_add_div k (8*m)
    have := Nat.mod_lt k pos
    dsimp [q]
    rw [Nat.add_mul,one_mul,Nat.mul_comm (k/(8*m)) (8*m)]
    omega
  have bd : k≤16*m*q := by
    calc k ≤ (q+1)*(8*m) := upper.le
         _ ≤ (2*q)*(8*m) := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring
  have b : (k:ℝ)≤16*(m:ℝ)*(q:ℝ) := by exact_mod_cast bd
  have exponent : ε*k ≤ q*Real.log 2 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left b lm.le]
  have scale := Real.exp_le_exp.mpr exponent
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at scale
  intro S
  let B := ∏ p ∈ S,((p-k-1)/2+1)
  have val : ((∏ p ∈ S,p:ℕ):ℝ)≤(2:ℝ)^q*(B:ℝ) :=
    den.trans (mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg B))
  exact_mod_cast val

end Erdos451Density

theorem OMA.solution : OMA.R_erdos_451_R2_H2_R1_H2_R1.H1 := Erdos451Density.dyadic_density

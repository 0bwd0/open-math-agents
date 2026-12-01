import OMAStatements.S_oeis_a021007
import Mathlib

open OMA.S_oeis_a021007 Filter MeasureTheory
private abbrev P (p : ℕ) := p.Prime ∧ (p+2).Prime
private noncomputable abbrev f := Nat.nth P

private lemma lowerAux (t : ℕ) (ht : 2 ≤ t) : ((t:ℝ)^12-2)/(144*(t:ℝ)^2) ≤ liTwo (t^12) := by
  have htR : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hx : (4:ℝ) ≤ (t:ℝ)^12 := by nlinarith [show (2:ℝ)^12 ≤ (t:ℝ)^12 from pow_le_pow_left₀ (by norm_num) htR 12]
  unfold liTwo
  push_cast
  rw [max_eq_right (by linarith)]
  have hi : ContinuousOn (fun x : ℝ => 1 / Real.log x ^ 2) (Set.uIcc 2 ((t:ℝ)^12)) := by
    rw [Set.uIcc_of_le (by linarith)]
    have hv : Set.Icc 2 ((t:ℝ)^12) ⊆ {0}ᶜ := by intro x hx; exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hx.1)
    apply continuousOn_const.div ((Real.continuousOn_log.mono hv).pow 2)
    intro x hx; exact pow_ne_zero _ (ne_of_gt (Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ)<2) hx.1)))
  have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : (2:ℝ) ≤ (t:ℝ)^12) (f := fun _ => 1/(144*(t:ℝ)^2)) intervalIntegrable_const hi.intervalIntegrable (by
    intro x hxm
    have hx2 := hxm.1
    apply one_div_le_one_div_of_le (sq_pos_of_pos (Real.log_pos (by linarith)))
    have hu := Real.log_le_log (by linarith) hxm.2
    rw [Real.log_pow] at hu
    norm_num at hu
    have hl := Real.log_le_sub_one_of_pos (by linarith : 0 < (t:ℝ))
    have hs : Real.log x ≤ 12*(t:ℝ) := by linarith
    nlinarith [mul_self_le_mul_self (Real.log_nonneg (by linarith)) hs])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  convert hm using 1 <;> ring

private lemma density (h : HardyLittlewoodTwin) : ∀ᶠ t : ℕ in atTop, 2*t^9 < twinPairCount (t^12) := by
  unfold HardyLittlewoodTwin at h
  obtain ⟨c,hc,H⟩ := h.isBigO_symm.exists_pos
  have hn : twinPrimeConstant ≠ 0 := by
    intro hz
    obtain ⟨d,hd,D⟩ := h.isBigO.exists_pos
    obtain ⟨N,hN⟩ := eventually_atTop.1 D.bound
    specialize hN (N+5) (by omega)
    have hzero : twinPairCount (N+5) = 0 := by simpa [hz] using hN
    have hm : 3 ∈ ((Finset.range (N+5+1)).filter fun p => p.Prime ∧ (p+2).Prime) := by simp [Nat.prime_three, show Nat.Prime (3+2) by decide]
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨3,hm⟩)) hzero
  obtain ⟨N,hN⟩ := eventually_atTop.1 H.bound
  obtain ⟨K,hK⟩ := exists_nat_gt (576*c / |2*twinPrimeConstant|)
  filter_upwards [eventually_ge_atTop (max (max N K) 2)] with t ht
  have ht2 : 2 ≤ t := by omega
  have htp : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have htN : N ≤ t^12 := le_trans (by omega : N ≤ t) (Nat.le_self_pow (by decide) t)
  have htR : (2:ℝ) ≤ t := by exact_mod_cast ht2
  have hx : (4:ℝ) ≤ (t:ℝ)^12 := by nlinarith [show (2:ℝ)^12 ≤ (t:ℝ)^12 from pow_le_pow_left₀ (by norm_num) htR 12]
  have hb := hN (t^12) htN
  change ‖(2*twinPrimeConstant)*liTwo (t^12)‖ ≤ c*‖(twinPairCount (t^12):ℝ)‖ at hb
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, norm_natCast] at hb
  have ha : 0 < |2*twinPrimeConstant| := abs_pos.mpr (mul_ne_zero (by norm_num) hn)
  have hkt : 576*c < (t:ℝ)*|2*twinPrimeConstant| := (div_lt_iff₀ ha).mp (lt_of_lt_of_le hK (by exact_mod_cast (show K ≤ t by omega)))
  have hl := (div_le_iff₀ (by positivity : 0 < 144*(t:ℝ)^2)).mp (lowerAux t ht2)
  have hb' := le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) ha.le) hb
  by_contra! he
  have he' : (twinPairCount (t^12):ℝ) ≤ 2*(t:ℝ)^9 := by exact_mod_cast he
  have H1 := mul_le_mul_of_nonneg_right (hb'.trans (mul_le_mul_of_nonneg_left he' hc.le)) (by positivity : 0 ≤ 144*(t:ℝ)^2)
  have H2 := mul_le_mul_of_nonneg_left hl ha.le
  have H3 := mul_lt_mul_of_pos_right hkt (show 0 < (t:ℝ)^11 by positivity)
  nlinarith only [H1,H2,H3,mul_le_mul_of_nonneg_left hx ha.le]

private lemma step {a b r d : ℕ} (hb : b=a+d) (ha : d^2 ≤ a)
    (h : (b*(b+2))^2 > a*(a+2)*(r*(r+2))) : r ≤ b+d := by
  by_contra! hr
  have h1 : b^2 ≤ a*r := by nlinarith [Nat.mul_le_mul_left a (show b+d+1 ≤ r by omega)]
  have h2 : (b+2)^2 ≤ (a+2)*(r+2) := by nlinarith [Nat.mul_le_mul_left (a+2) (show b+d+3 ≤ r+2 by omega)]
  nlinarith [Nat.mul_le_mul h1 h2]

private lemma noBoundedGaps (k : ℕ) (g : ℕ → ℕ) (mono : StrictMono g) (D : ℕ) (mem : ∀ i, Nat.Prime (g i)) (persist : ∀ j, g (k+j+1) ≤ g (k+j)+D) : False := by
  let m := (g k+D+3).factorial
  have hm : g k < m := lt_of_lt_of_le (by omega : g k < g k+D+3) (Nat.self_le_factorial _)
  have hex : ∃ j, m+2 ≤ g (k+j) := ⟨m+2, le_trans (by omega : m+2 ≤ k+(m+2)) (mono.id_le _)⟩
  let j := Nat.find hex
  have hj' : m+2 ≤ g (k+j) := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro e
    have he : m+2 ≤ g k := by simpa only [e,Nat.add_zero] using hj'
    omega
  have prev : ¬m+2 ≤ g (k+(j-1)) := Nat.find_min hex (by omega : j-1 < j)
  have hh := persist (j-1)
  rw [show k+(j-1)+1=k+j by omega] at hh
  let a := g (k+j)-m
  have ha : 2 ≤ a := by dsimp [a]; omega
  have ha' : a ≤ g k+D+3 := by dsimp [a]; omega
  have hd := Nat.dvd_factorial (by omega : 0<a) ha'
  have hd' : a ∣ g (k+j) := by
    have eqn : g (k+j)=m+a := by dsimp [a]; omega
    rw [eqn]; exact dvd_add hd (dvd_refl _)
  rcases (Nat.dvd_prime (mem (k+j))).mp hd' with e|e
  · omega
  · dsimp [a] at e; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a021007.main := by
  intro h
  by_contra hfin
  obtain ⟨B,hB⟩ := Set.Finite.bddAbove (Set.not_infinite.mp hfin)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (density h)
  have hinf : (Set.ofPred P).Infinite := by
    intro hf
    let t := T + hf.toFinset.card + 2
    have H := hT t (by dsimp [t]; omega)
    have : twinPairCount (t^12) ≤ hf.toFinset.card := Finset.card_le_card (by intro x hx; exact hf.mem_toFinset.mpr (Finset.mem_filter.mp hx).2)
    have : t ≤ t^9 := Nat.le_self_pow (by decide) t
    dsimp [t] at *; omega
  have mono : StrictMono f := Nat.nth_strictMono hinf
  have mem : ∀ i, P (f i) := Nat.nth_mem_of_infinite hinf
  have idx (i : ℕ) : twinIndex (f i) = i := by
    change ((Finset.range _).filter P).card = _
    rw [← Nat.count_eq_card_filter_range]; exact Nat.count_nth (fun hf => (hinf hf).elim)
  let t := B+T+3
  have ht0 : 0<t := by dsimp [t]; omega
  have H := hT t (by dsimp [t]; omega)
  have Hf : f (2*t^9) ≤ t^12 := by
    apply Nat.le_of_lt_succ
    apply Nat.nth_lt_of_lt_count
    simpa [Nat.count_eq_card_filter_range,twinPairCount,P] using H
  have ht : t ≤ t^9 := Nat.le_self_pow (by decide) t
  have gap : ∃ k, t^9 ≤ k ∧ f (k+1) ≤ f k + t^3 := by
    by_contra! hg
    have aux (j : ℕ) : f (t^9) + j*t^3 ≤ f (t^9+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hg' := hg (t^9+j) (by omega)
        rw [Nat.succ_mul,Nat.add_succ]
        exact le_trans (by omega : f (t^9)+(j*t^3+t^3) ≤ f (t^9+j)+t^3) hg'.le
    have hh := aux (t^9)
    rw [← pow_add] at hh
    have hi : t^9 ≤ f (t^9) := mono.id_le _
    rw [show t^9+t^9 = 2*t^9 by omega] at hh
    change f (t^9) + t^12 ≤ f (2*t^9) at hh
    omega
  obtain ⟨k,hk,hg⟩ := gap
  apply noBoundedGaps k f mono (t^3) (fun i => (mem i).1)
  intro j
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    let u := k+j
    have hm := mem (u+1)
    have good : IsA021007 (f (u+1)+2) := by
      by_contra hh
      have hh' : f (u+1) ≤ B := hB (show f (u+1) ∈ {p : ℕ | p.Prime ∧ (p+2).Prime ∧ ¬IsA021007 (p+2)} from ⟨hm.1,hm.2,hh⟩)
      have hi : u+1 ≤ f (u+1) := mono.id_le _
      have hu : t ≤ u := by dsimp [u]; omega
      have htB : B<t := by dsimp [t]; omega
      omega
    obtain ⟨p,_,_,hp,hh⟩ := good
    have hp' : p = f (u+1) := by omega
    subst p
    obtain ⟨l,r,hl,hl',il,hr,hr',ir,ineq⟩ := hh 1 (by decide) (by rw [idx]; omega)
    rw [idx] at il ir
    have inv (x : ℕ) (hx : P x) : f (twinIndex x) = x := by
      change Nat.nth P ((Finset.range x).filter P).card = x
      rw [← Nat.count_eq_card_filter_range]; exact Nat.nth_count hx
    have il' := inv l ⟨hl,hl'⟩; rw [il,Nat.add_sub_cancel] at il'
    have ir' := inv r ⟨hr,hr'⟩; rw [ir] at ir'
    rw [← il', ← ir'] at ineq
    let d := f (u+1)-f u
    have hd : f (u+1) = f u+d := by
      have hv : f u ≤ f (u+1) := mono.monotone (Nat.le_succ u)
      dsimp only [d]; omega
    have hd' : d ≤ t^3 := by change f (u+1) ≤ f u + t^3 at ih; omega
    have hs : d^2 ≤ f u := calc
      d^2 ≤ (t^3)^2 := Nat.pow_le_pow_left hd' _
      _ = t^6 := by ring
      _ ≤ t^9 := Nat.pow_le_pow_right ht0 (by decide)
      _ ≤ f u := le_trans (by dsimp [u]; omega : t^9 ≤ u) (mono.id_le u)
    have hh' := step hd hs ineq
    change f (u+1+1) ≤ f (u+1)+t^3
    omega

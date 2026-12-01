import OMAStatements.S_mo_508309
import Mathlib
open OMA.S_mo_508309 Finset
private lemma recC {k m r t : ℕ} (ht : t < r) (hk : r < k) :
    coeff k m (r+1) (t+1) * (k-(r-t-1)) = coeff k m (r+1) t * m * (r-t) := by
  have h := Nat.choose_succ_right_eq k (r-t-1)
  rw [show r-t-1+1 = r-t by omega] at h
  simp only [coeff, Nat.add_sub_cancel, show r-(t+1) = r-t-1 by omega, ← Nat.add_assoc, pow_succ]
  nlinarith only [congrArg (fun x => x * m^(k-r+t) * m) h]
private lemma bigC {k m r : ℕ} (hk : r+1 < k) (hm : 0 < m) :
    (m*r)^2 ≤ coeff k m (r+1) 0 * (k-r+1) := by
  have hc := Nat.choose_le_choose r (show r+2 ≤ k by omega)
  rw [← Nat.choose_symm (show r ≤ r+2 by omega), show r+2-r = 2 by omega, Nat.choose_two_right] at hc
  have he : 2 ∣ (r+2)*(r+2-1) := by
    rcases Nat.mod_two_eq_zero_or_one r with h|h
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  have hh := Nat.div_mul_cancel he
  rw [show r+2-1=r+1 by omega] at hc hh
  have hx : r^2 ≤ k.choose r * (k-r+1) := by
    nlinarith [Nat.mul_le_mul_left (k.choose r) (show 2 ≤ k-r+1 by omega)]
  have hp : m^2 ≤ m^(k-r) := Nat.pow_le_pow_right hm (by omega)
  simp only [coeff, Nat.add_sub_cancel, Nat.add_zero]
  calc
    (m*r)^2 = m^2 * r^2 := by ring
    _ ≤ m^2 * (k.choose r * (k-r+1)) := Nat.mul_le_mul_left _ hx
    _ ≤ m^(k-r) * (k.choose r * (k-r+1)) := Nat.mul_le_mul_right _ hp
    _ = k.choose r * m^(k-r) * (k-r+1) := by ring
theorem OMA.solution : type_of% @OMA.S_mo_508309.main := by
  intro n k m j hn hm hj hk
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let C := coeff k m (r+1)
  let d := k-r+1
  change (∑ t ∈ range (r+1), (C t : ℚ)/(n:ℚ)^(t+1)) < 1 ↔ ∃ a : ℕ, 0 < a ∧ C 0 + a ≤ n ∧ m*r ≤ a*d
  have hd : 0 < d := by dsimp [d]; omega
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  constructor
  · intro hw
    let F := fun t : ℕ => (C t : ℚ)/(n:ℚ)^(t+1)
    change ∑ t ∈ range (r+1), F t < 1 at hw
    have h0 := lt_of_le_of_lt (single_le_sum (f:=F) (fun i _ => by dsimp [F]; positivity) (mem_range.mpr (by omega : 0 < r+1))) hw
    dsimp [F] at h0
    rw [pow_one, div_lt_one hnq] at h0
    have hh : C 0 < n := by exact_mod_cast h0
    let a := n-C 0
    have ha : C 0 + a = n := by dsimp [a]; omega
    refine ⟨a, by omega, ha.le, ?_⟩
    by_contra! hbad
    have hr : 0 < r := by
      by_contra! h
      simp [show r=0 by omega] at hbad
    have hsum := sum_le_sum_of_subset_of_nonneg (f:=F) (range_mono (show 2 ≤ r+1 by omega)) (fun i _ _ => by dsimp [F]; positivity)
    have htwo := lt_of_le_of_lt hsum hw
    simp [sum_range_succ,F] at htwo
    have htwo' : (C 0 : ℚ)*n + C 1 < (n:ℚ)^2 := by
      field_simp at htwo
      nlinarith
    have hN : C 0 * n + C 1 < n^2 := by exact_mod_cast htwo'
    have hsmall : C 1 < a*n := by nlinarith [congrArg (fun x => x*n) ha]
    have hrec : C 1*d = C 0 * m*r := by simpa [C,d, Nat.sub_sub, show k-(r-1)=k-r+1 by omega] using recC (m:=m) hr (show r<k by omega)
    have hbig : (m*r)^2 ≤ C 0*d := bigC hk hm
    have hsq := Nat.pow_le_pow_left hbad.le 2
    have hprod : a^2*d*d ≤ C 0*d := by
      calc
        a^2*d*d = (a*d)^2 := by ring
        _ ≤ (m*r)^2 := hsq
        _ ≤ C 0*d := hbig
    have hbd : a^2*d ≤ C 0 := Nat.le_of_mul_le_mul_right hprod hd
    have hgap := Nat.mul_le_mul_left (C 0) (show a*d+1 ≤ m*r by omega)
    nlinarith only [hgap,hrec,hbd,Nat.mul_lt_mul_of_pos_right hsmall hd,congrArg (fun x => a*x*d) ha]
  · rintro ⟨a,ha,han,had⟩
    have hb : ∀ t ≤ r, C t ≤ C 0 * a^t := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        intro ht
        have hr := recC (m:=m) (show t<r by omega) (show r<k by omega)
        change C (t+1) * (k-(r-t-1)) = C t * m * (r-t) at hr
        have hd' : d ≤ k-(r-t-1) := by dsimp [d]; omega
        have hstep : C (t+1)*d ≤ C t*a*d := by
          calc
            _ ≤ _ := Nat.mul_le_mul_left _ hd'
            _ = _ := hr
            _ ≤ C t*(m*r) := by rw [Nat.mul_assoc]; gcongr <;> omega
            _ ≤ _ := by rw [Nat.mul_assoc (C t) a]; exact Nat.mul_le_mul_left _ had
        have h := Nat.le_of_mul_le_mul_right hstep hd
        rw [pow_succ, ← Nat.mul_assoc]; exact h.trans (Nat.mul_le_mul_right _ (ih (by omega)))
    let q : ℚ := a/n
    have hq : 0 < q := by dsimp [q]; positivity
    have hcoef : (C 0 : ℚ)/n ≤ 1-q := by
      dsimp [q]; rw [le_sub_iff_add_le, ← add_div, div_le_one hnq]; exact_mod_cast han
    calc
      _ ≤ ∑ t ∈ range (r+1), (1-q)*q^t := by
        apply sum_le_sum; intro t ht
        have ht' : t ≤ r := by simpa using mem_range.mp ht
        calc
          _ ≤ ((C 0 : ℚ)*a^t)/(n:ℚ)^(t+1) := by gcongr; exact_mod_cast hb t ht'
          _ = ((C 0 : ℚ)/n)*q^t := by dsimp [q]; rw [div_pow,pow_succ]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hq.le _)
      _ < 1 := by
        rw [← mul_sum]; have h := geom_sum_mul q (r+1); nlinarith [pow_pos hq (r+1)]

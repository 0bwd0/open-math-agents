import OMAStatements.S_mo_283066

open OMA.S_mo_283066 Finset

namespace FactorBounds

lemma attained {n p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : p*q ≤ n) :
    HasTwoFactorPairs n (score p q) := by
  have hp' : 0 < p - 1 := by omega
  have hq' : 0 < q - 1 := by omega
  have h1 : (p - 1)*q < p*q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h2 : p*(q - 1) < p*q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  refine ⟨p*q, (p-1)*(q-1), (p-1)*q, p*(q-1), by positivity, by positivity,
    by positivity, by positivity, h, (Nat.mul_le_mul (by omega) (by omega)).trans h,
    h1.le.trans h, h2.le.trans h, ?_, ?_, ?_, ?_⟩
  · unfold score
    ring
  · unfold score
    ring
  · intro he
    exact h1.ne (congrArg Prod.fst he).symm
  · intro he
    exact h2.ne (congrArg Prod.fst he).symm

lemma boundOrdered {n p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hn : p*q ≤ n) :
    score p q ≤ largest n := by
  have hm : p ∈ Icc 2 n.sqrt := mem_Icc.mpr ⟨hp, Nat.le_sqrt.mpr
    ((Nat.mul_le_mul_left p hpq).trans hn)⟩
  have hq : q ≤ n / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hn)
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq (Nat.sub_le_sub_right hq 1))).trans
    (Finset.le_sup (f := fun x => score x (n/x)) hm)

lemma boundScore {n p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hn : p*q ≤ n) :
    score p q ≤ largest n := by
  rcases le_total p q with h | h
  · exact boundOrdered hp h hn
  · simpa only [score, mul_comm (q * (q-1))] using
      (boundOrdered hq h (by simpa [mul_comm] using hn : q*p ≤ n))

lemma pairBound {x y : ℕ} (h : x ≠ y) : x*y ≤ max x y * (max x y - 1) := by
  rw [← max_mul_min]
  exact Nat.mul_le_mul_left _ (by omega)

lemma upper {n u : ℕ} (hu : HasTwoFactorPairs n u) : u ≤ largest n := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,han,hbn,hcn,hdn,hab,hcd,h₁,h₂⟩ := hu
  obtain ⟨r,s,⟨t,ht⟩,⟨v,hv⟩,ha'⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show a ∣ c*d from ⟨b,hcd.trans hab.symm⟩)
  subst a c d
  have hb' : b = t*v := Nat.eq_of_mul_eq_mul_left ha (by
    calc r*s*b = (r*t)*(s*v) := hab.trans hcd.symm
         _ = r*s*(t*v) := by ring)
  subst b
  have hrt : r ≠ v := by
    rintro rfl
    exact h₂ (by simp [mul_comm])
  have hst : s ≠ t := by
    rintro rfl
    exact h₁ rfl
  have hn : max r v * max s t ≤ n := by
    rw [max_mul, mul_max, mul_max]
    exact max_le (max_le han hcn) (max_le (by simpa [mul_comm] using hdn)
      (by simpa [mul_comm] using hbn))
  have pos : 0 < r ∧ 0 < s ∧ 0 < t ∧ 0 < v := by
    obtain ⟨hr, hs⟩ := mul_ne_zero_iff.mp (Nat.ne_of_gt ha)
    obtain ⟨ht, hv⟩ := mul_ne_zero_iff.mp (Nat.ne_of_gt hb)
    omega
  calc
    u = (r*v)*(s*t) := hab.symm.trans (by ring)
    _ ≤ score (max r v) (max s t) := Nat.mul_le_mul (pairBound hrt) (pairBound hst)
    _ ≤ largest n := boundScore (by omega) (by omega) hn

end FactorBounds

theorem OMA.solution : type_of% @OMA.S_mo_283066.main := by
  intro n
  constructor
  · by_cases hs : (Icc 2 n.sqrt).Nonempty
    · obtain ⟨p,hp,he⟩ := exists_mem_eq_sup _ hs (fun p => score p (n/p))
      rw [largest, he]
      apply Set.mem_insert_of_mem
      obtain ⟨hp₂, hpn⟩ := mem_Icc.mp hp
      have hpq : p ≤ n/p := (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_sqrt.mp hpn)
      exact FactorBounds.attained hp₂ (hp₂.trans hpq) (Nat.mul_div_le n p)
    · simp [largest, Finset.not_nonempty_iff_eq_empty.mp hs]
  · intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | h
    · exact Nat.zero_le _
    · exact FactorBounds.upper h

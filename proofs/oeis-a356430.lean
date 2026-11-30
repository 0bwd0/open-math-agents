import OMAStatements.S_oeis_a356430

/-!
A proof of Scott R. Shannon's joint conjecture for OEIS A356430.
The formal statement is credited to Sudharsan Rajendiran. An independent earlier
proof of the permutation half is due to vidvudsc (repository maths, revision
04da99b, shannon-a356430-permutation, and Left to Solve reduction PR 106666).
The prime-frontier inequalities and the bounded, kernel-checked prefix below
establish the fixed-point classification.
-/

/- Core430 -/
namespace A430
open OMA.S_oeis_a356430

def admissible (f : ℕ → ℕ) (n v : ℕ) : Prop :=
  0 < v ∧ (∀ j < n+2, f j ≠ v) ∧ 1 < Nat.gcd v (f (n+1)).divisors.card

structure GoodSeq (f : ℕ → ℕ) : Prop where
  positive : ∀ i, 0 < f i
  injective : Function.Injective f
  step : ∀ n, IsLeast {v | admissible f n v} (f (n+2))

noncomputable def seq : ℕ → ℕ
  | 0 => 1
  | k+1 => (terms k).getD 0 0

theorem seq_next (k : ℕ) : seq (k+2) = next (terms k) := rfl

theorem terms_rev (k : ℕ) : (terms k).reverse = (List.range (k+2)).map seq := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms, List.reverse_cons, ih, show k+1+2 = (k+2)+1 by omega,
      List.range_succ (n := k+2), List.map_append]
    rfl

theorem canonical_eq (i : ℕ) : a (i+1) = seq i := by
  simp only [a, terms_rev, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

private theorem unused_iff (k v : ℕ) :
    v ∉ terms k ↔ ∀ j < k+2, seq j ≠ v := by
  rw [← List.mem_reverse, terms_rev]
  simp


private theorem canonical_step (k : ℕ) (hy : 1 < seq (k+1)) :
    IsLeast {v | admissible seq k v} (seq (k+2)) := by
  have hh : (terms k).headD 0 = seq (k+1) := by cases k <;> rfl
  let d := (seq (k+1)).divisors.card
  have hd : 1 < d := by
    apply lt_of_lt_of_le (b := ({1, seq (k+1)} : Finset ℕ).card)
    · rw [Finset.card_pair (by omega)]
      decide
    · apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors_self _ (by omega)
  let t := ((terms k).sum + 1) * d
  have ht : (terms k).sum < t := by
    have := Nat.mul_le_mul_left ((terms k).sum + 1) (show 1 ≤ d by omega)
    simpa only [Nat.mul_one] using (show (terms k).sum < ((terms k).sum + 1) * d by omega)
  have hfree : t ∉ terms k := fun h => (Nat.not_le_of_gt ht) (List.le_sum_of_mem h)
  have hgc : 1 < t.gcd d := by rwa [Nat.gcd_eq_right (by exact dvd_mul_left d _ : d ∣ t)]
  have ex : ∃ v, admissible seq k v :=
    ⟨t, by omega, (unused_iff _ _).mp hfree, hgc⟩
  change IsLeast _ (next (terms k))
  unfold next
  rw [hh]
  have he : {v | 0 < v ∧ v ∉ terms k ∧ 1 < v.gcd (seq (k+1)).divisors.card} =
      {v | admissible seq k v} := by
    ext v
    simp [admissible, unused_iff]
  rw [he]
  exact isLeast_csInf ex

private theorem initial :
    (∀ i < 2, 0 < seq i) ∧ Set.InjOn seq (Set.Iio 2) := by
  constructor
  · intro i hi
    interval_cases i <;> decide
  · intro i hi j hj hij
    change i < 2 at hi
    change j < 2 at hj
    interval_cases i <;> interval_cases j <;> first | rfl | contradiction

private theorem prefix_info (k : ℕ) :
    (∀ i < k+2, 0 < seq i) ∧ Set.InjOn seq (Set.Iio (k+2)) := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    have hy : 1 < seq (k+1) := by
      have h0 := ih.1 (k+1) (by omega)
      have h1 : seq (k+1) ≠ 1 := by
        intro he
        have := @ih.2 (k+1) (by change k+1 < k+2;omega) 0 (by change 0 < k+2;omega) he
        omega
      omega
    have hs := (canonical_step k hy).1
    constructor
    · intro i hi
      by_cases h : i < k+2
      · exact ih.1 _ h
      · obtain rfl : i = k+2 := by omega
        exact hs.1
    · intro i hi j hj hij
      change i < k+1+2 at hi
      change j < k+1+2 at hj
      by_cases hi' : i < k+2
      · by_cases hj' : j < k+2
        · exact ih.2 hi' hj' hij
        · obtain rfl : j = k+2 := by omega
          exact (hs.2.1 _ hi' hij).elim
      · obtain rfl : i = k+2 := by omega
        by_contra! hn
        exact hs.2.1 _ (by omega) hij.symm

theorem canonical_good : GoodSeq seq := by
  constructor
  · intro i
    exact (prefix_info i).1 i (by omega)
  · intro i j he
    exact (prefix_info (i+j)).2 (by change i < i+j+2;omega) (by change j < i+j+2;omega) he
  · intro k
    have hi := prefix_info k
    have h0 := hi.1 (k+1) (by omega)
    have h1 : seq (k+1) ≠ 1 := by
      intro he
      have := @hi.2 (k+1) (by change k+1 < k+2;omega) 0 (by change 0 < k+2;omega) he
      omega
    exact canonical_step k (by omega)

end A430

namespace A430

theorem goes_large {f : ℕ → ℕ} (hf : GoodSeq f) (B : ℕ) : ∃ N, ∀ n ≥ N, B < f n := by
  obtain ⟨b, hb⟩ := ((Set.finite_Iic B).preimage hf.injective.injOn).bddAbove
  refine ⟨b + 1, fun n hn => ?_⟩
  by_contra! h
  have := hb (show n ∈ f ⁻¹' Set.Iic B from h)
  omega


end A430

/- Perm430 -/
namespace A430
open OMA.S_oeis_a356430 Finset

theorem square_of_odd_count {n : ℕ} (hn : n ≠ 0) (hh : ¬ 2 ∣ n.divisors.card) :
    IsSquare n := by
  rw [Nat.card_divisors hn] at hh
  have he (p : ℕ) (hp : p ∈ n.primeFactors) : Even (n.factorization p) := by
    have h : ¬ 2 ∣ n.factorization p + 1 := fun hx =>
      hh ((Nat.prime_two.prime.dvd_finsetProd_iff _).mpr ⟨p,hp,hx⟩)
    rw [even_iff_two_dvd]
    by_contra hh
    apply h
    omega
  rw [← Nat.prod_factorization_pow_eq_self hn]
  exact Finset.isSquare_prod _ fun p hp => (he p (by simpa using hp)).isSquare_pow _

private theorem common {p x y : ℕ} (hp : p.Prime) (hpos : 0 < x) (hx : p ∣ x) (hy : p ∣ y) :
    1 < x.gcd y := hp.one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hx hy))

private theorem max_prefix {f : ℕ → ℕ} {N i : ℕ} (h : i < N) :
    f i ≤ ∑ j ∈ range N, f j := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)

private theorem missing_gate {f : ℕ → ℕ} (hf : GoodSeq f) {m : ℕ} (hm : 0 < m)
    (miss : ∀ j, f j ≠ m) :
    ∃ N, ∀ i ≥ N, ¬ 1 < m.gcd (f i).divisors.card := by
  obtain ⟨K,hK⟩ := goes_large hf m
  refine ⟨K+1, fun i hi hg => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hle := (hf.step k).2 (show admissible f k m from ⟨hm,fun j _ => miss j,hg⟩)
  exact (Nat.not_le_of_gt (hK (k+2) (by omega))) hle

private theorem prime_seen {f : ℕ → ℕ} (hf : GoodSeq f) {k p : ℕ} (hp : p.Prime)
    (hg : p ∣ (f (k+1)).divisors.card) (hy : p ∣ f (k+2)) : ∃ j, f j = p := by
  by_contra! h
  have hle := (hf.step k).2 (show admissible f k p from
    ⟨hp.pos,fun j _ => h j,common hp hp.pos (dvd_refl _) hg⟩)
  exact h _ (le_antisymm hle (Nat.le_of_dvd (hf.positive _) hy))

private theorem evens_hit {f : ℕ → ℕ} (hf : GoodSeq f) {m : ℕ} (hm : 0 < m)
    (he : 2 ∣ m) : ∃ j, f j = m := by
  by_contra! miss
  obtain ⟨N,hN⟩ := missing_gate hf hm miss
  have hs (i : ℕ) (hi : N ≤ i) : IsSquare (f i) :=
    square_of_odd_count (hf.positive _).ne' (fun h => hN i hi (common Nat.prime_two hm he h))
  let B := ∑ j ∈ range N,f j
  let u := (B+1).factorial * (B+1)
  have hu : B < u := by
    have := Nat.mul_le_mul_right (B+1) (Nat.factorial_pos (B+1))
    simpa [u] using (show B < (B+1).factorial * (B+1) by omega)
  let v := u*(u+1)
  have hv : B < v := by dsimp [v]; nlinarith
  have hns : ¬ IsSquare v := by
    rintro ⟨x,hx⟩
    change u*(u+1) = x*x at hx
    rcases le_or_gt x u with h | h
    · nlinarith [Nat.mul_self_le_mul_self h]
    · nlinarith [Nat.mul_self_le_mul_self (show u+1 ≤ x by omega)]
  have vm (i : ℕ) : f i ≠ v := by
    intro hi
    by_cases hk : i < N
    · have hb : f i ≤ B := max_prefix hk
      omega
    · exact hns (hi ▸ hs i (by omega))
  obtain ⟨K,hK⟩ := missing_gate hf (show 0 < v by omega) vm
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (show (f (K+2)).gcd (f (K+1)).divisors.card ≠ 1
    from ne_of_gt (hf.step K).1.2.2)
  have hp1 := hg.trans (Nat.gcd_dvd_left ..)
  have hp2 := hg.trans (Nat.gcd_dvd_right ..)
  obtain ⟨j,hj⟩ := prime_seen hf hp hp2 hp1
  have hjN : j < N := by
    by_contra! h
    exact hp.prime.not_isSquare (hj ▸ hs j h)
  have hpB : p ≤ B := hj ▸ max_prefix hjN
  have hdu : p ∣ u := dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos (by omega : p ≤ B+1)) _
  exact hK (K+1) (by omega) (common hp (by omega) (dvd_mul_of_dvd_left hdu _) hp2)

theorem covers {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0 = 1) (m : ℕ) (hm : 0 < m) :
    ∃ i, f i = m := by
  by_cases hh : m = 1
  · exact ⟨0,h0.trans hh.symm⟩
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hh
  by_contra! miss
  obtain ⟨N,hN⟩ := missing_gate hf hm miss
  let B := ∑ j ∈ range N, f j
  let e := (B+2)*p - 1
  have hmul := Nat.mul_le_mul_left (B+2) hp.one_lt.le
  have he : B < e := by dsimp [e]; omega
  have heq : e+1 = (B+2)*p := by dsimp [e]; omega
  have ht := evens_hit hf (m := 2^e) (by positivity)
    (dvd_pow_self 2 (by omega : e ≠ 0))
  obtain ⟨i,hi⟩ := ht
  have hiN : N ≤ i := by
    by_contra! hh
    have hb : f i ≤ B := max_prefix hh
    have := e.lt_two_pow_self
    omega
  have hcnt : (f i).divisors.card = e+1 := by simp [hi,Nat.divisors_prime_pow Nat.prime_two]
  exact hN i hiN (common hp hm hpm (by rw [hcnt,heq]; exact dvd_mul_left ..))

theorem permutation : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  constructor
  · intro n hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by change 1 ≤ n at hn;omega : n ≠ 0)
    exact (canonical_eq i).symm ▸ canonical_good.positive i
  constructor
  · intro m hm n hn he
    change 1 ≤ m at hm
    change 1 ≤ n at hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [canonical_eq,canonical_eq] at he
    exact congrArg Nat.succ (canonical_good.injective he)
  · intro m hm
    obtain ⟨i,hi⟩ := covers canonical_good rfl m hm
    exact ⟨i+1,by change 1 ≤ i+1;omega,(canonical_eq i).trans hi⟩

end A430

/- Front430 -/
namespace A430
open Finset

def seen (f : ℕ → ℕ) (t : ℕ) : Finset ℕ := (range t).image f

theorem mem_seen_iff {f : ℕ → ℕ} {t v : ℕ} :
    v ∈ seen f t ↔ ∃ i < t, f i = v := by simp [seen]

theorem seen_card {f : ℕ → ℕ} (hf : GoodSeq f) (t : ℕ) : (seen f t).card = t := by
  simp [seen,card_image_of_injective _ hf.injective]

theorem seen_mono {f : ℕ → ℕ} {t u : ℕ} (h : t ≤ u) : seen f t ⊆ seen f u :=
  image_subset_image (range_mono h)

noncomputable def front (f : ℕ → ℕ) (t p : ℕ) : ℕ :=
  sInf {v | 0 < v ∧ p ∣ v ∧ v ∉ seen f t}

theorem front_spec (f : ℕ → ℕ) (t : ℕ) {p : ℕ} (hp : 0 < p) :
    IsLeast {v | 0 < v ∧ p ∣ v ∧ v ∉ seen f t} (front f t p) := by
  apply isLeast_csInf
  let S := seen f t
  let k := S.sum id + 1
  refine ⟨p*k, Nat.mul_pos hp (Nat.succ_pos _),dvd_mul_right .., ?_⟩
  intro h
  have hle : p*k ≤ S.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h
  have := Nat.mul_le_mul_right k hp
  dsimp [k] at *
  omega

theorem earlier_multiple {f : ℕ → ℕ} {t p v : ℕ} (hp : 0 < p) (hv : 0 < v)
    (hd : p ∣ v) (hlt : v < front f t p) : v ∈ seen f t := by
  by_contra h
  exact (Nat.not_le_of_gt hlt) ((front_spec f t hp).2 ⟨hv,hd,h⟩)

theorem front_mono {f : ℕ → ℕ} {t u p : ℕ} (hp : 0 < p) (h : t ≤ u) :
    front f t p ≤ front f u p := by
  obtain ⟨hpos,hd,hnew⟩ := (front_spec f u hp).1
  exact (front_spec f t hp).2 ⟨hpos,hd,fun hs => hnew (seen_mono h hs)⟩

theorem output_le_front {f : ℕ → ℕ} (hf : GoodSeq f) {k p : ℕ}
    (hp : p.Prime) (hd : p ∣ (f (k+1)).divisors.card) :
    f (k+2) ≤ front f (k+2) p := by
  obtain ⟨hv,hm,hn⟩ := (front_spec f (k+2) hp.pos).1
  apply (hf.step k).2
  refine ⟨hv,fun j hj he => hn (mem_seen_iff.mpr ⟨j,hj,he⟩),?_⟩
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv) (Nat.dvd_gcd hm hd))

theorem output_eq_front {f : ℕ → ℕ} (hf : GoodSeq f) {k p : ℕ}
    (hp : p.Prime) (hd : p ∣ (f (k+1)).divisors.card) (hy : p ∣ f (k+2)) :
    f (k+2) = front f (k+2) p := by
  apply le_antisymm (output_le_front hf hp hd)
  apply (front_spec f (k+2) hp.pos).2
  refine ⟨hf.positive _,hy,?_⟩
  rintro hs
  obtain ⟨i,hi,he⟩ := mem_seen_iff.mp hs
  have := hf.injective he
  omega

theorem control_exists {f : ℕ → ℕ} (hf : GoodSeq f) (k : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (f (k+1)).divisors.card ∧ p ∣ f (k+2) ∧
      f (k+2) = front f (k+2) p := by
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (ne_of_gt (hf.step k).1.2.2)
  have h1 := hg.trans (Nat.gcd_dvd_right ..)
  have h2 := hg.trans (Nat.gcd_dvd_left ..)
  exact ⟨p,hp,h1,h2,output_eq_front hf hp h1 h2⟩

theorem control_passed {f : ℕ → ℕ} (hf : GoodSeq f) {t k p : ℕ} (hk : k+2 < t)
    (hp : p.Prime) (hd : p ∣ (f (k+1)).divisors.card) (hy : p ∣ f (k+2)) :
    f (k+2) < front f t p := by
  have he := output_eq_front hf hp hd hy
  have hm := front_mono (f := f) hp.pos hk.le
  apply lt_of_le_of_ne (he ▸ hm)
  intro hv
  exact (front_spec f t hp.pos).1.2.2 (mem_seen_iff.mpr ⟨k+2,hk,hv⟩)

def peak (f : ℕ → ℕ) (t : ℕ) : ℕ := (seen f t).sup id

theorem val_le_peak {f : ℕ → ℕ} {t i : ℕ} (hi : i < t) :
    f i ≤ peak f t := le_sup (f := id) (mem_seen_iff.mpr ⟨i,hi,rfl⟩)

theorem peak_attained {f : ℕ → ℕ} {t : ℕ} (ht : 0 < t) :
    ∃ i < t, f i = peak f t := by
  have hn : (seen f t).Nonempty := ⟨f 0,mem_seen_iff.mpr ⟨0,ht,rfl⟩⟩
  obtain ⟨x,hx,he⟩ := exists_mem_eq_sup (s := seen f t) hn id
  obtain ⟨i,hi,hh⟩ := mem_seen_iff.mp hx
  exact ⟨i,hi,hh.trans he.symm⟩

theorem time_le_peak {f : ℕ → ℕ} (hf : GoodSeq f) (t : ℕ) : t ≤ peak f t := by
  have h : seen f t ⊆ Icc 1 (peak f t) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_seen_iff.mp hv
    exact mem_Icc.mpr ⟨hf.positive i,val_le_peak hi⟩
  simpa [seen_card hf,Nat.card_Icc] using card_le_card h

end A430

/- Accounting430 -/
namespace A430
open Finset

theorem count_outputs_le {f : ℕ → ℕ} (hf : GoodSeq f) {t : ℕ} {U A : Finset ℕ}
    (hu : U ⊆ seen f t) (h0 : f 0 ∉ U) (h1 : f 1 ∉ U)
    (hs : ∀ k, k+2 < t → f (k+2) ∈ U → f (k+1) ∈ A) : U.card ≤ A.card := by
  let J := (range (t-2)).filter (fun k => f (k+2) ∈ U)
  have hin : U ⊆ J.image (fun k => f (k+2)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_seen_iff.mp (hu hx)
    have hh : i ≠ 0 ∧ i ≠ 1 := ⟨fun h => h0 (h ▸ hx),fun h => h1 (h ▸ hx)⟩
    refine mem_image.mpr ⟨i-2,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩ <;>
      simpa only [show i-2+2 = i by omega]
  have hout : J.image (fun k => f (k+1)) ⊆ A := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    obtain ⟨hlt,hv⟩ := mem_filter.mp hk
    exact hs k (by have := mem_range.mp hlt; omega) hv
  have inj : Function.Injective (fun k => f (k+1)) := by
    intro k j h
    have := hf.injective h
    omega
  calc
    U.card ≤ _ := card_le_card hin
    _ ≤ J.card := card_image_le
    _ = _ := (card_image_of_injective J inj).symm
    _ ≤ _ := card_le_card hout

theorem front_le_mul (f : ℕ → ℕ) (hf : GoodSeq f) (t : ℕ) {p : ℕ} (hp : 0 < p) :
    front f t p ≤ p*(t+1) := by
  by_contra! h
  let I := Icc 1 (t+1)
  have hs : I.image (p*·) ⊆ seen f t := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact earlier_multiple hp (Nat.mul_pos hp h1) (dvd_mul_right ..)
      ((Nat.mul_le_mul_left _ h2).trans_lt h)
  have hcard := card_le_card hs
  rw [card_image_of_injective _ (fun i j he => Nat.eq_of_mul_eq_mul_left hp he),
    seen_card hf] at hcard
  simp [I,Nat.card_Icc] at hcard

theorem front_le_peak_add (f : ℕ → ℕ) (t : ℕ) {p : ℕ} (hp : 0 < p) :
    front f t p ≤ peak f t + p := by
  let M := peak f t
  let x := p*(M/p+1)
  have hlo : M < x := Nat.lt_mul_div_succ _ hp
  have hhi : x ≤ M+p := by
    have := Nat.mul_div_le M p
    dsimp [x]
    rw [Nat.mul_add]
    omega
  apply (le_trans · hhi)
  apply (front_spec f t hp).2
  refine ⟨by omega,dvd_mul_right ..,?_⟩
  rintro hx
  obtain ⟨i,hi,he⟩ := mem_seen_iff.mp hx
  have hb : f i ≤ M := val_le_peak hi
  omega

def squaresUpTo (M : ℕ) : Finset ℕ := (Icc 1 M.sqrt).image (fun x => x*x)

theorem mem_squaresUpTo {x M : ℕ} (hx : 0 < x) (hm : x ≤ M) (hs : IsSquare x) :
    x ∈ squaresUpTo M := by
  obtain ⟨y,rfl⟩ := hs
  refine mem_image.mpr ⟨y,mem_Icc.mpr ⟨by by_contra! h; interval_cases y; simp at hx,?_⟩,rfl⟩
  exact (Nat.le_sqrt).mpr hm

theorem squares_count (M : ℕ) : (squaresUpTo M).card ≤ M.sqrt := by
  simpa [squaresUpTo,Nat.card_Icc] using (card_image_le (s := Icc 1 M.sqrt) (f := fun x => x*x))

theorem peak_mono {f : ℕ → ℕ} {s t : ℕ} (h : s ≤ t) : peak f s ≤ peak f t :=
  Finset.sup_mono (seen_mono h)

end A430

/- Rough430 -/
namespace A430
open Finset

def rough (P : Finset ℕ) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun x => ∀ q ∈ P, ¬ q ∣ x

def density (P : Finset ℕ) : ℚ := ∏ q ∈ P, (1 - 1 / (q : ℚ))

theorem rough_mem {P : Finset ℕ} {X x : ℕ} :
    x ∈ rough P X ↔ 0 < x ∧ x ≤ X ∧ ∀ q ∈ P, ¬ q ∣ x := by
  simp only [rough,mem_filter,mem_Icc]
  tauto

theorem rough_recur {P : Finset ℕ} {p X : ℕ} (hp : p.Prime) (hn : p ∉ P)
    (hP : ∀ q ∈ P, q.Prime) :
    (rough (insert p P) X).card + (rough P (X/p)).card = (rough P X).card := by
  let kill := (rough P (X/p)).image (p * ·)
  have mult {q k : ℕ} (hq : q ∈ P) : q ∣ p*k ↔ q ∣ k := by
    have hu : ¬ q ∣ p := by
      intro h
      have he := (Nat.dvd_prime hp).mp h
      rcases he with h | h
      · exact (hP q hq).ne_one h
      · exact hn (h ▸ hq)
    exact ⟨fun h => ((hP q hq).dvd_mul.mp h).resolve_left hu, fun h => dvd_mul_of_dvd_right h _⟩
  have hk : ∀ x, x ∈ kill ↔ x ∈ rough P X ∧ p ∣ x := by
    intro x
    simp only [kill,mem_image,rough_mem]
    constructor
    · rintro ⟨k,⟨hk,hx,hh⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hp.pos hk,(by simpa only [Nat.mul_comm p k] using (Nat.le_div_iff_mul_le hp.pos).mp hx),fun q hq h => hh _ hq ((mult hq).mp h)⟩,dvd_mul_right ..⟩
    · rintro ⟨⟨hx,hb,hh⟩,k,rfl⟩
      refine ⟨k,⟨Nat.pos_of_mul_pos_left hx, (Nat.le_div_iff_mul_le hp.pos).mpr ?_,
        fun q hq h => hh _ hq ((mult hq).mpr h)⟩,rfl⟩
      rwa [Nat.mul_comm]
  have eqs : rough (insert p P) X = rough P X \ kill := by
    ext x
    simp only [mem_sdiff,hk,rough_mem,mem_insert,forall_eq_or_imp]
    tauto
  rw [eqs]
  have hcard : kill.card = (rough P (X/p)).card :=
    card_image_of_injective _ (fun i j he => Nat.eq_of_mul_eq_mul_left hp.pos he)
  rw [←hcard]
  exact card_sdiff_add_card_eq_card (fun x hx => ((hk x).mp hx).1)

theorem density_bounds {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) :
    0 ≤ density P ∧ density P ≤ 1 := by
  have h (q : ℕ) (hq : q ∈ P) : 0 ≤ (1 - 1/(q : ℚ)) ∧ (1 - 1/(q : ℚ)) ≤ 1 := by
    have hq' : (1:ℚ) ≤ q := by exact_mod_cast (hP q hq).pos
    constructor
    · rw [sub_nonneg, div_le_iff₀ (by linarith)]
      linarith
    · have : 0 ≤ 1/(q:ℚ) := by positivity
      linarith
  exact ⟨prod_nonneg (fun q hq => (h q hq).1),prod_le_one (fun q hq => (h q hq).1) (fun q hq => (h q hq).2)⟩

theorem sieve_error (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (X : ℕ) :
    |((rough P X).card : ℚ) - X * density P| ≤ (2:ℚ)^P.card - 1 := by
  induction P using Finset.induction_on generalizing X with
  | empty => simp [rough,density,Nat.card_Icc]
  | @insert p P hp ih =>
    have hsub q (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have hprime := hP p (mem_insert_self ..)
    have ha := abs_le.mp (ih hsub X)
    have hb := abs_le.mp (ih hsub (X/p))
    have hc : ((rough (insert p P) X).card : ℚ) + (rough P (X/p)).card = (rough P X).card := by
      exact_mod_cast rough_recur hprime hp hsub
    have hd := density_bounds hsub
    have hp' : (0:ℚ) < p := by exact_mod_cast hprime.pos
    have hlow : ((X/p : ℕ) : ℚ) ≤ X/(p:ℚ) := by
      apply (le_div_iff₀ hp').mpr
      exact_mod_cast Nat.div_mul_le_self X p
    have hup : X/(p:ℚ) ≤ ((X/p : ℕ) : ℚ) + 1 := by
      apply (div_le_iff₀ hp').mpr
      exact_mod_cast (Nat.lt_mul_div_succ X hprime.pos).le.trans_eq (Nat.mul_comm ..)
    have hd' : density (insert p P) = (1 - 1/(p : ℚ))*density P := by
      simp [density,hp]
    rw [hd',card_insert_of_notMem hp,pow_succ,abs_le]
    have hdiff : X * ((1 - 1/(p : ℚ))*density P) =
        X*density P - (X/(p:ℚ))*density P := by ring
    rw [hdiff]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hlow) hd.1,
      mul_nonneg (sub_nonneg.mpr hup) hd.1]
end A430

/- High430 -/
namespace A430
open Finset

noncomputable def highGates (M b : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 M).filter fun x => ∃ p, p.Prime ∧ b ≤ p ∧ p ∣ x.divisors.card

def singleGate (M p : ℕ) : Finset ℕ :=
  (Icc 1 M).filter fun x => p ∣ x.divisors.card

theorem mem_highGates {M b x : ℕ} :
    x ∈ highGates M b ↔ (1 ≤ x ∧ x ≤ M) ∧ ∃ p, p.Prime ∧ b ≤ p ∧ p ∣ x.divisors.card := by
  classical
  simp [highGates]

/-- A prime dividing the number of divisors divides a valuation plus one. -/
theorem gate_valuation {x p : ℕ} (hx : 0 < x) (hp : p.Prime) (hd : p ∣ x.divisors.card) :
    ∃ q, q.Prime ∧ q ≤ x ∧ p ∣ x.factorization q + 1 := by
  rw [Nat.card_divisors hx.ne'] at hd
  obtain ⟨q,hq,h⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  exact ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.le_of_mem_primeFactors hq, h⟩

theorem gate_power {x p : ℕ} (hx : 0 < x) (hp : p.Prime) (hd : p ∣ x.divisors.card) :
    ∃ q, q.Prime ∧ q ≤ x ∧ q^(p-1) ∣ x := by
  obtain ⟨q,hq,hl,h⟩ := gate_valuation hx hp hd
  exact ⟨q,hq,hl,(hq.pow_dvd_iff_le_factorization hx.ne').mpr (by
    have := Nat.le_of_dvd (Nat.succ_pos _) h
    omega)⟩

def multi (M d : ℕ) := ((range (M+1)).filter fun x => x ≠ 0 ∧ d ∣ x)

@[simp] theorem mem_multi {M d x : ℕ} : x ∈ multi M d ↔ x ≤ M ∧ x ≠ 0 ∧ d ∣ x := by
  simp [multi]

theorem multi_card (M d : ℕ) : (multi M d).card = M / d := Nat.card_multiples' M d

theorem multi_bound (M d : ℕ) : ((multi M d).card : ℚ) ≤ (M:ℚ) / d := by
  rw [multi_card]
  exact Nat.cast_div_le

/-- The positive integers bounded by M which have exact q-adic valuation e when q is prime. -/
def exactMult (M q e : ℕ) := multi M (q^e) \ multi M (q^(e+1))

theorem mem_exactMult {M x q e : ℕ} (hx : 0 < x) (hM : x ≤ M) (hq : q.Prime)
    (h : x.factorization q = e) : x ∈ exactMult M q e := by
  simp only [exactMult, mem_sdiff, mem_multi, hq.pow_dvd_iff_le_factorization hx.ne', h]
  omega

theorem exactMult_bound {M q e : ℕ} (hq : 0 < q) :
    ((exactMult M q e).card : ℚ) ≤ (M : ℚ) * ((q:ℚ)-1) / q^(e+1) + 1 := by
  have hsub : multi M (q^(e+1)) ⊆ multi M (q^e) := by
    intro x hx
    obtain ⟨h1,h2,h3⟩ := mem_multi.mp hx
    exact mem_multi.mpr ⟨h1,h2,dvd_trans (pow_dvd_pow q (by omega)) h3⟩
  have hc := card_sdiff_add_card_eq_card hsub
  change (exactMult M q e).card + _ = _ at hc
  have hc' : ((exactMult M q e).card:ℚ) + (multi M (q^(e+1))).card =
      (multi M (q^e)).card := by exact_mod_cast hc
  have hn : 0 < (q:ℚ) := by exact_mod_cast hq
  have hl : (M:ℚ) / q^(e+1) < (multi M (q^(e+1))).card + 1 := by
    rw [multi_card, div_lt_iff₀ (pow_pos hn _)]
    exact_mod_cast (Nat.lt_mul_div_succ M (pow_pos hq (e+1))).trans_eq (Nat.mul_comm ..)
  have hu := multi_bound M (q^e)
  push_cast at hu
  have id : (M:ℚ) / q^e - M/q^(e+1) = M*(q-1)/q^(e+1) := by
    rw [pow_succ]
    field_simp
  linarith

def tailPowers (M A e : ℕ) := (Icc A M).biUnion fun q => multi M (q^e)

theorem mem_tailPowers {M A e x q : ℕ} (hx : 0 < x) (hM : x ≤ M) (hq : A ≤ q)
    (hqx : q ≤ x) (hd : q^e ∣ x) : x ∈ tailPowers M A e :=
  mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq,hqx.trans hM⟩, mem_multi.mpr ⟨hM,hx.ne',hd⟩⟩

theorem card_union_q (s t : Finset ℕ) : ((s ∪ t).card : ℚ) ≤ s.card + t.card := by
  exact_mod_cast card_union_le s t

end A430

namespace A430
open Finset

/-- Bernoulli’s inequality bounds a reciprocal power by a telescoping difference. -/
private theorem reciprocal_step {x : ℚ} (hx : 0 < x) {d : ℕ} (hd : 0 < d) :
    1/(x+1)^(d+1) ≤ (1/x^d - 1/(x+1)^d)/d := by
  have hd' : 0 < (d:ℚ) := by exact_mod_cast hd
  have hx' : 0 < x+1 := by linarith
  have hb := one_add_mul_le_pow (show -(2:ℚ) ≤ 1/x by linarith [show 0 ≤ 1/x by positivity]) d
  have hbase : 1+1/x = (x+1)/x := by field_simp
  rw [hbase, div_pow] at hb
  have h1 : 1 + (d:ℚ)/(x+1) ≤ (x+1)^d / x^d := by
    calc
      _ ≤ 1 + (d:ℚ)/x := by gcongr; linarith
      _ ≤ _ := by simpa [div_eq_mul_inv] using hb
  rw [pow_succ]
  field_simp [hx.ne',hx'.ne',hd'.ne'] at h1 ⊢
  linarith

private theorem reciprocal_strip (A d T : ℕ) (hA : 0 < A) (hd : 0 < d) :
    (∑ i ∈ range T, 1/((A:ℚ)+i+1)^(d+1)) ≤
      (1/(A:ℚ)^d - 1/((A:ℚ)+T)^d)/d := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have h := reciprocal_step (x := (A:ℚ)+n) (by positivity) hd
    rw [←add_assoc (A:ℚ) n 1]
    apply (add_le_add ih h).trans
    ring_nf
    exact le_rfl

theorem reciprocal_tail (A d T : ℕ) (hA : 0 < A) (hd : 0 < d) :
    (∑ i ∈ range T, 1/((A:ℚ)+i)^(d+1)) ≤ 1/(A:ℚ)^(d+1)+1/((d:ℚ)*A^d) := by
  cases T with
  | zero => simp; positivity
  | succ n =>
    rw [sum_range_succ']
    push_cast
    simp only [add_zero]
    have h := reciprocal_strip A d n hA hd
    simp_rw [← add_assoc] 
    have he : 0 ≤ (1/((A:ℚ)+n)^d)/(d:ℚ) := by positivity
    grw [h]
    linear_combination he

end A430

namespace A430
open Finset

theorem multi_scaled (M q e r : ℕ) (hq : 2 ≤ q) :
    (2:ℚ)^r * (multi M (q^(e+r))).card ≤ (M:ℚ)/q^e := by
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq
  have qpos : 0 < (q:ℚ) := by linarith
  have h := multi_bound M (q^(e+r))
  push_cast at h
  calc
    _ ≤ (q:ℚ)^r * ((M:ℚ)/q^(e+r)) := by gcongr
    _ = _ := by rw [pow_add]; field_simp

/-- Removing r factors from the denominator costs at most 2⁻ʳ for every base q ≥ 2. -/
theorem tail_scaled (M A d r : ℕ) (hA : 2 ≤ A) (hd : 0 < d) :
    (2:ℚ)^r * (tailPowers M A (d+1+r)).card ≤
    (M:ℚ) * (1/(A:ℚ)^(d+1) + 1/((d:ℚ)*A^d)) := by
  have hc : ((tailPowers M A (d+1+r)).card : ℚ) ≤
      ∑ q ∈ Icc A M, ((multi M (q^(d+1+r))).card : ℚ) := by
    exact_mod_cast (card_biUnion_le : (tailPowers M A (d+1+r)).card ≤ _)
  have hseries : (∑ q ∈ Icc A M, 1/(q:ℚ)^(d+1)) ≤
      1/(A:ℚ)^(d+1) + 1/((d:ℚ)*A^d) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simpa [Nat.cast_add, add_comm, add_left_comm, add_assoc] using
      reciprocal_tail A d (M+1-A) (by omega) hd
  calc
    _ ≤ (2:ℚ)^r * ∑ q ∈ Icc A M, ((multi M (q^(d+1+r))).card : ℚ) := by gcongr
    _ = ∑ q ∈ Icc A M, (2:ℚ)^r * (multi M (q^(d+1+r))).card := by rw [mul_sum]
    _ ≤ ∑ q ∈ Icc A M, ((M:ℚ)/q^(d+1)) := sum_le_sum fun q hq =>
        multi_scaled M q (d+1) r (hA.trans (mem_Icc.mp hq).1)
    _ = (M:ℚ)*(∑ q ∈ Icc A M, 1/(q:ℚ)^(d+1)) := by rw [mul_sum]; simp [div_eq_mul_inv]
    _ ≤ _ := by gcongr

theorem tail_bound (M A d : ℕ) (hA : 2 ≤ A) (hd : 0 < d) :
    ((tailPowers M A (d+1)).card:ℚ) ≤ (M:ℚ) * (1/(A:ℚ)^(d+1) + 1/((d:ℚ)*A^d)) := by
  simpa using tail_scaled M A d 0 hA hd

end A430

namespace A430
open Finset

/-- Isolating the base 2 gives a sharp enough bound at exponent 10. -/
theorem high11_scaled (M b : ℕ) (hb : 11 ≤ b) :
    (2:ℚ)^(b-11) * (highGates M b).card ≤ (M:ℚ)/1000 := by
  let r := b-11
  have sub : highGates M b ⊆ multi M (2^(10+r)) ∪ tailPowers M 3 (10+r) := by
    intro x hx
    obtain ⟨⟨hx,hM⟩,p,hp,hb',hpd⟩ := mem_highGates.mp hx
    obtain ⟨q,hq,hqx,h⟩ := gate_power hx hp hpd
    have hd := dvd_trans (pow_dvd_pow q (show 10+r ≤ p-1 by dsimp [r];omega)) h
    by_cases he : q = 2
    · subst q
      exact mem_union_left _ (mem_multi.mpr ⟨hM,by omega,hd⟩)
    · exact mem_union_right _ (mem_tailPowers hx hM (by have := hq.two_le;omega) hqx hd)
  have hu : ((highGates M b).card : ℚ) ≤
      (multi M (2^(10+r))).card + (tailPowers M 3 (10+r)).card :=
    (by exact_mod_cast card_le_card sub : ((highGates M b).card:ℚ) ≤ _).trans (card_union_q _ _)
  have h1 := multi_scaled M 2 10 r (by decide)
  have h2 := tail_scaled M 3 9 r (by decide) (by decide)
  norm_num at h1 h2
  change (2:ℚ)^r * (highGates M b).card ≤ _
  have h := mul_le_mul_of_nonneg_left hu (show 0 ≤ (2:ℚ)^r by positivity)
  linarith [show (0:ℚ) ≤ M by positivity]

theorem high11_bound (M : ℕ) : ((highGates M 11).card : ℚ) ≤ (M:ℚ)/1000 := by
  simpa using high11_scaled M 11 (by decide)

theorem high5_bound (M : ℕ) : ((highGates M 5).card : ℚ) ≤ 5*(M:ℚ)/48 := by
  have sub : highGates M 5 ⊆ tailPowers M 2 4 := by
    intro x hx
    obtain ⟨⟨hx,hM⟩,p,hp,hp5,hpd⟩ := mem_highGates.mp hx
    obtain ⟨q,hq,hqx,h⟩ := gate_power hx hp hpd
    exact mem_tailPowers hx hM hq.two_le hqx (dvd_trans (pow_dvd_pow q (by omega)) h)
  have h := tail_bound M 2 3 (by decide) (by decide)
  norm_num at h
  have hc : ((highGates M 5).card:ℚ) ≤ (tailPowers M 2 4).card := by exact_mod_cast card_le_card sub
  linarith

private theorem gate7_exp {p e : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hh : p ∣ e+1) :
    e = 6 ∨ 10 ≤ e := by
  have hl := Nat.le_of_dvd (Nat.succ_pos e) hh
  by_contra! hn
  have hp' : p ≤ 10 := by omega
  interval_cases p <;> norm_num at hp
  omega

private abbrev multPow (M q e : ℕ) := multi M (q^e)

/-- For the primes 2 and 3, count valuation 6 exactly and bound valuations at least 10 together. -/
theorem high7_bound (M : ℕ) : ((highGates M 7).card : ℚ) ≤ 99*(M:ℚ)/10000+2 := by
  let s0 := exactMult M 2 6
  let s1 := multPow M 2 10
  let s2 := exactMult M 3 6
  let s3 := multPow M 3 10
  let s4 := tailPowers M 5 6
  have sub : highGates M 7 ⊆ s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 := by
    intro x hx
    obtain ⟨⟨hx,hM⟩,p,hp,hp7,hpd⟩ := mem_highGates.mp hx
    obtain ⟨q,hq,hqx,hd⟩ := gate_valuation hx hp hpd
    have cut := gate7_exp hp hp7 hd
    have hd6 : q^6 ∣ x := (hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    simp only [mem_union]
    by_cases hq2 : q=2
    · subst q
      rcases cut with he|he
      · have : x ∈ s0 := mem_exactMult hx hM hq he
        exact (Or.inl (Or.inl (Or.inl (Or.inl this))))
      · have : x ∈ s1 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr he⟩
        exact (Or.inl (Or.inl (Or.inl (Or.inr this))))
    by_cases hq3 : q=3
    · subst q
      rcases cut with he|he
      · have : x ∈ s2 := mem_exactMult hx hM hq he
        exact (Or.inl (Or.inl (Or.inr this)))
      · have : x ∈ s3 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr he⟩
        exact (Or.inl (Or.inr this))
    have hq5 : 5 ≤ q := by
      by_contra! h
      interval_cases q <;> norm_num at hq <;> contradiction
    have : x ∈ s4 := mem_tailPowers hx hM hq5 hqx hd6
    exact (Or.inr this)
  have hc : ((highGates M 7).card:ℚ) ≤ (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4).card := by exact_mod_cast card_le_card sub
  have u1 := card_union_q (s0) s1
  have u2 := card_union_q (s0 ∪ s1) s2
  have u3 := card_union_q (s0 ∪ s1 ∪ s2) s3
  have u4 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3) s4
  have h0 := exactMult_bound (M := M) (q := 2) (e := 6) (by decide)
  change ((s0).card:ℚ) ≤ _ at h0
  norm_num at h0
  have h1 := multi_bound M (2^10)
  change ((s1).card:ℚ) ≤ _ at h1
  norm_num at h1
  have h2 := exactMult_bound (M := M) (q := 3) (e := 6) (by decide)
  change ((s2).card:ℚ) ≤ _ at h2
  norm_num at h2
  have h3 := multi_bound M (3^10)
  change ((s3).card:ℚ) ≤ _ at h3
  norm_num at h3
  have h4 := tail_bound M 5 5 (by decide) (by decide)
  change ((s4).card:ℚ) ≤ _ at h4
  norm_num at h4
  linarith [show (0:ℚ) ≤ M by positivity]

set_option maxHeartbeats 700000 in
/-- A predecessor offering the prime 5 has some prime valuation congruent to 4 modulo 5. -/
theorem single5_bound (M : ℕ) : ((singleGate M 5).card : ℚ) ≤ 17*(M:ℚ)/400+5 := by
  let s0 := exactMult M 2 4
  let s1 := exactMult M 2 9
  let s2 := multPow M 2 14
  let s3 := exactMult M 3 4
  let s4 := multPow M 3 9
  let s5 := exactMult M 5 4
  let s6 := multPow M 5 9
  let s7 := exactMult M 7 4
  let s8 := multPow M 7 9
  let s9 := multPow M 11 4
  let s10 := tailPowers M 13 4
  have sub : singleGate M 5 ⊆ s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7 ∪ s8 ∪ s9 ∪ s10 := by
    intro x hx
    obtain ⟨⟨hx,hM⟩,hd⟩ := (mem_filter.mp hx).imp_left mem_Icc.mp
    obtain ⟨q,hq,hqx,h⟩ := gate_valuation hx (by decide : Nat.Prime 5) hd
    have he4 : 4 ≤ x.factorization q := by omega
    have hd4 : q^4 ∣ x := (hq.pow_dvd_iff_le_factorization (by omega)).mpr he4
    simp only [mem_union]
    by_cases hq2 : q=2
    · subst q
      by_cases he4 : x.factorization 2 = 4
      · have : x ∈ s0 := mem_exactMult hx hM hq he4
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl this))))))))))
      by_cases he9 : x.factorization 2 = 9
      · have : x ∈ s1 := mem_exactMult hx hM hq he9
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this))))))))))
      have : x ∈ s2 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)⟩
      exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this)))))))))
    by_cases hq3 : q=3
    · subst q
      by_cases he4 : x.factorization 3 = 4
      · have : x ∈ s3 := mem_exactMult hx hM hq he4
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this))))))))
      have : x ∈ s4 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)⟩
      exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this)))))))
    by_cases hq5 : q=5
    · subst q
      by_cases he4 : x.factorization 5 = 4
      · have : x ∈ s5 := mem_exactMult hx hM hq he4
        exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this))))))
      have : x ∈ s6 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)⟩
      exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this)))))
    by_cases hq7 : q=7
    · subst q
      by_cases he4 : x.factorization 7 = 4
      · have : x ∈ s7 := mem_exactMult hx hM hq he4
        exact (Or.inl (Or.inl (Or.inl (Or.inr this))))
      have : x ∈ s8 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)⟩
      exact (Or.inl (Or.inl (Or.inr this)))
    by_cases hq11 : q=11
    · subst q
      have : x ∈ s9 := mem_multi.mpr ⟨hM,by omega,(hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)⟩
      exact (Or.inl (Or.inr this))
    have hq13 : 13 ≤ q := by
      by_contra! h
      interval_cases q <;> norm_num at hq <;> contradiction
    have : x ∈ s10 := mem_tailPowers hx hM hq13 hqx hd4
    exact (Or.inr this)
  have hc : ((singleGate M 5).card:ℚ) ≤ (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7 ∪ s8 ∪ s9 ∪ s10).card := by exact_mod_cast card_le_card sub
  have u1 := card_union_q (s0) s1
  have u2 := card_union_q (s0 ∪ s1) s2
  have u3 := card_union_q (s0 ∪ s1 ∪ s2) s3
  have u4 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3) s4
  have u5 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4) s5
  have u6 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5) s6
  have u7 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6) s7
  have u8 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7) s8
  have u9 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7 ∪ s8) s9
  have u10 := card_union_q (s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 ∪ s7 ∪ s8 ∪ s9) s10
  have h0 := exactMult_bound (M := M) (q := 2) (e := 4) (by decide)
  change ((s0).card:ℚ) ≤ _ at h0
  norm_num at h0
  have h1 := exactMult_bound (M := M) (q := 2) (e := 9) (by decide)
  change ((s1).card:ℚ) ≤ _ at h1
  norm_num at h1
  have h2 := multi_bound M (2^14)
  change ((s2).card:ℚ) ≤ _ at h2
  norm_num at h2
  have h3 := exactMult_bound (M := M) (q := 3) (e := 4) (by decide)
  change ((s3).card:ℚ) ≤ _ at h3
  norm_num at h3
  have h4 := multi_bound M (3^9)
  change ((s4).card:ℚ) ≤ _ at h4
  norm_num at h4
  have h5 := exactMult_bound (M := M) (q := 5) (e := 4) (by decide)
  change ((s5).card:ℚ) ≤ _ at h5
  norm_num at h5
  have h6 := multi_bound M (5^9)
  change ((s6).card:ℚ) ≤ _ at h6
  norm_num at h6
  have h7 := exactMult_bound (M := M) (q := 7) (e := 4) (by decide)
  change ((s7).card:ℚ) ≤ _ at h7
  norm_num at h7
  have h8 := multi_bound M (7^9)
  change ((s8).card:ℚ) ≤ _ at h8
  norm_num at h8
  have h9 := multi_bound M (11^4)
  change ((s9).card:ℚ) ≤ _ at h9
  norm_num at h9
  have h10 := tail_bound M 13 3 (by decide) (by decide)
  change ((s10).card:ℚ) ≤ _ at h10
  norm_num at h10
  linarith [show (0:ℚ) ≤ M by positivity]

end A430

/- Scalars430 -/
namespace A430

theorem large_prime_square (k : ℕ) (hk : 26 ≤ k) : 400*k^2 ≤ 2^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-1 = (k-1)+1 by omega, pow_succ (2:ℕ) (k-1)]
    nlinarith [Nat.mul_le_mul_right k hk]

theorem gate_size {p M : ℕ} (hM : 262144 ≤ M) (hpow : 2^(p-1) ≤ M) : 20*p ≤ M.sqrt := by
  apply Nat.le_sqrt.mpr
  by_cases hp : p ≤ 25
  · have hh : 20*p ≤ 500 := by omega
    exact (Nat.mul_self_le_mul_self hh).trans (by omega)
  · have := large_prime_square p (by omega)
    nlinarith

theorem crude_record {p M H n : ℕ} (hn : 262145 ≤ n) (hnM : n-1 ≤ M)
    (hH : H ≤ 2*n) (hp : 20*p ≤ M.sqrt) (hR : M ≤ H + 2*p*(M.sqrt+1)) :
    10*M < 23*n := by
  have hE : 512 ≤ M.sqrt := Nat.le_sqrt.mpr (by omega)
  have hEE := Nat.sqrt_le M
  have hsmall : 100*M.sqrt ≤ M := by nlinarith [Nat.mul_le_mul_right M.sqrt (show 100 ≤ M.sqrt by omega)]
  have hcalc := Nat.mul_le_mul_right (M.sqrt+1) hp
  nlinarith

theorem exp_ratio (p : ℕ) (hp : 11 ≤ p) :
    69*p*(p-1) ≤ 10000*2^(p-11) := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [show p+1-11=(p-11)+1 by omega, pow_succ]
    have hpc := Nat.sub_add_cancel (show 1 ≤ p by omega)
    have hh := Nat.mul_le_mul_left p (show 4 ≤ p by omega)
    have hpp : p+1-1=p := by omega
    rw [hpp]
    nlinarith [congrArg (p*·) hpc]

theorem half_exp_ratio (k : ℕ) (hk : 14 ≤ k) : 5*(2*k+1)*(2*k) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right k hk]

theorem large_p_exclusion {p M n A e : ℕ}
    (hprime : p.Prime) (hp : 11 ≤ p) (hn : 262145 ≤ n) (hM : 10*M < 23*n)
    (hE : 20*p ≤ M.sqrt) (hpow : 2^(p-1) ≤ M)
    (ha : 1000*2^(p-11)*A ≤ M)
    (he : e = ((Finset.range p).filter Nat.Prime).card)
    (hrough : n ≤ p*(p-1)*(A+2^e+2))
    (hehalf : e ≤ (p-1)/2) : False := by
  have hc := exp_ratio p hp
  have hca := Nat.mul_le_mul_right A hc
  have hAc : 3*(p*(p-1)*A) ≤ n := by nlinarith
  suffices hb : 3*(p*(p-1)*(2^e+2)) < 2*n by nlinarith
  by_cases hlarge : 29 ≤ p
  · obtain ⟨k,hk⟩ := hprime.odd_of_ne_two (by omega)
    have hkk : (p-1)/2 = k := by omega
    have hye := half_exp_ratio k (by omega)
    have hee := Nat.pow_le_pow_right (n := 2) (by decide) (show e ≤ k by omega)
    have hsq : (2^k)*(2^k) ≤ M := by rwa [←pow_add,show k+k = p-1 by omega]
    have hsm := Nat.mul_le_mul hye hee
    have hsqd := Nat.mul_self_le_mul_self hE
    have hb := Nat.sqrt_le M
    have hpk : p - 1 = 2*k := by omega
    rw [show 2*k+1=p by omega,←hpk] at hsm
    have kle : p*(p-1) ≤ p*p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith
  · have hp' : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
      interval_cases p <;> norm_num at *
    rcases hp' with rfl|rfl|rfl|rfl|rfl
    · have hh : ((Finset.range 11).filter Nat.Prime).card = 4 := by decide
      rw [hh] at he
      subst e
      norm_num at hpow ⊢
      omega
    · have hh : ((Finset.range 13).filter Nat.Prime).card = 5 := by decide
      rw [hh] at he
      subst e
      norm_num at hpow ⊢
      omega
    · have hh : ((Finset.range 17).filter Nat.Prime).card = 6 := by decide
      rw [hh] at he
      subst e
      norm_num at hpow ⊢
      omega
    · have hh : ((Finset.range 19).filter Nat.Prime).card = 7 := by decide
      rw [hh] at he
      subst e
      norm_num at hpow ⊢
      omega
    · have hh : ((Finset.range 23).filter Nat.Prime).card = 8 := by decide
      rw [hh] at he
      subst e
      norm_num at hpow ⊢
      omega

end A430

/- Record430 -/
namespace A430
open Finset

theorem large_outputs {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0 = 1) (h1 : f 1 = 2) (t : ℕ) :
    ((seen f t).filter fun x => front f t 2 < x).card ≤ (peak f t).sqrt := by
  let H := front f t 2
  have hd : 2 ≤ H := Nat.le_of_dvd (front_spec f t (p := 2) (by decide)).1.1
    (front_spec f t (p := 2) (by decide)).1.2.1
  apply (le_trans · (squares_count (peak f t)))
  apply count_outputs_le hf (filter_subset ..)
  · intro hh
    have : H < f 0 := (mem_filter.mp hh).2
    omega
  · intro hh
    have : H < f 1 := (mem_filter.mp hh).2
    omega
  · intro k hk hv
    apply mem_squaresUpTo (hf.positive _) (val_le_peak (by omega : k+1 < t))
    apply square_of_odd_count (hf.positive _).ne'
    intro hc
    have hle := output_le_front hf Nat.prime_two hc
    exact (not_lt_of_ge (hle.trans (front_mono (by decide : 0<2) hk.le))) (mem_filter.mp hv).2

theorem record_control {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0 = 1) (h1 : f 1 = 2)
    {t : ℕ} (ht : 3 ≤ t) :
    ∃ p : ℕ, p.Prime ∧ 2^(p-1) ≤ peak f t ∧ peak f t < front f t p ∧
      peak f t ≤ front f t 2 + 2*p*((peak f t).sqrt+1) := by
  let M := peak f t
  let H := front f t 2
  have htM : t ≤ M := time_le_peak hf t
  obtain ⟨i,hi,hr⟩ := peak_attained (f := f) (by omega : 0 < t)
  have h2 : 2 ≤ i := by
    by_contra! hh
    interval_cases i <;> simp_all [M] <;> omega
  obtain ⟨k,hk⟩ : ∃ k, i = k+2 := ⟨i-2,by omega⟩
  subst i
  obtain ⟨p,hp,hd,hy,_⟩ := control_exists hf k
  obtain ⟨q,hq,hqv,hqd⟩ := gate_power (hf.positive _) hp hd
  have hpow : 2^(p-1) ≤ M := (Nat.pow_le_pow_left hq.two_le _).trans
    ((Nat.le_of_dvd (hf.positive _) hqd).trans (val_le_peak (by omega : k+1 < t)))
  have hpass : M < front f t p := by
    simpa only [hr,M] using control_passed hf hi hp hd hy
  refine ⟨p,hp,hpow,hpass,?_⟩
  by_cases hMH : M ≤ H
  · change M ≤ H + _
    omega
  let d := 2*p
  have hdp : 0 < d := Nat.mul_pos (by decide) hp.pos
  have sub : multi H d ⊆ multi M d := by
    intro x hx
    obtain ⟨h,hn,hh⟩ := mem_multi.mp hx
    exact mem_multi.mpr ⟨by omega,hn,hh⟩
  have ins : multi M d \ multi H d ⊆ (seen f t).filter fun x => H < x := by
    intro x hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hv,hz,hdv⟩ := mem_multi.mp hm
    have hgt : H < x := by
      by_contra! hb
      exact hn (mem_multi.mpr ⟨hb,hz,hdv⟩)
    exact mem_filter.mpr ⟨earlier_multiple hp.pos (by omega) ((dvd_mul_left p 2).trans hdv)
      (hv.trans_lt hpass),hgt⟩
  have hc := (card_le_card ins).trans (large_outputs hf h0 h1 t)
  rw [card_sdiff_of_subset sub,multi_card,multi_card] at hc
  change M/d-H/d ≤ M.sqrt at hc
  have hb : M/d ≤ H/d + M.sqrt := by omega
  have h1' := Nat.mul_le_mul_left d hb
  rw [Nat.mul_add] at h1'
  have h2' := Nat.mul_div_le H d
  have h3' := Nat.lt_mul_div_succ M hdp
  change M ≤ H + d*(M.sqrt+1)
  rw [Nat.mul_add,Nat.mul_one] at h3' ⊢
  omega

end A430

/- Wheel430 -/
namespace A430
open Finset

def belowPrimes (p : ℕ) := (range p).filter Nat.Prime

theorem below_mem {p q : ℕ} : q ∈ belowPrimes p ↔ q < p ∧ q.Prime := by
  simp [belowPrimes]

theorem below_density (p : ℕ) (hp : 2 ≤ p) :
    1 ≤ ((p:ℚ)-1)*density (belowPrimes p) := by
  induction p, hp using Nat.le_induction with
  | base => rw [show belowPrimes 2 = ∅ by decide]; norm_num [density]
  | succ k hk ih =>
    have hkq : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
    have hd := (density_bounds (P := belowPrimes k) (fun _ h => (below_mem.mp h).2)).1
    by_cases h : k.Prime
    · have he : belowPrimes (k+1) = insert k (belowPrimes k) := by
        simp [belowPrimes,range_add_one,filter_insert,h]
      have hn : k ∉ belowPrimes k := fun hh => (lt_irrefl k) (below_mem.mp hh).1
      have he2 : density (belowPrimes (k+1)) = (1-1/(k:ℚ))*density (belowPrimes k) := by
        simp [he,density,hn]
      rw [he2]
      push_cast
      have hmul : (k:ℚ)*(1-1/(k:ℚ)) = k-1 := by field_simp
      nlinarith
    · have he : belowPrimes (k+1) = belowPrimes k := by
        simp [belowPrimes,range_add_one,filter_insert,h]
      rw [he]
      push_cast
      linarith

theorem below_card (p : ℕ) (hp : p.Prime) (hbig : 3 ≤ p) :
    (belowPrimes p).card ≤ (p-1)/2 := by
  let code := fun q : ℕ => if q=2 then 0 else q/2
  have hi : Set.InjOn code (belowPrimes p : Set ℕ) := by
    intro a ha b hb h
    have ha' := (below_mem.mp ha).2
    have hb' := (below_mem.mp hb).2
    by_cases h₂ : a = 2 <;> by_cases h₃ : b = 2
    · omega
    · obtain ⟨j,hj⟩ := hb'.odd_of_ne_two h₃
      simp [code,h₂,h₃] at h
      have := hb'.two_le
      omega
    · obtain ⟨i,hi⟩ := ha'.odd_of_ne_two h₂
      simp [code,h₂,h₃] at h
      have := ha'.two_le
      omega
    · obtain ⟨i,hi⟩ := ha'.odd_of_ne_two h₂
      obtain ⟨j,hj⟩ := hb'.odd_of_ne_two h₃
      simp [code,h₂,h₃] at h
      omega
  have hs : (belowPrimes p).image code ⊆ range ((p-1)/2) := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    obtain ⟨hqp,hprime⟩ := below_mem.mp hq
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    apply mem_range.mpr
    by_cases h : q=2
    · simp [h,code];omega
    · obtain ⟨j,hj⟩ := hprime.odd_of_ne_two h
      simp [h,code];omega
  simpa only [card_image_of_injOn hi,card_range] using card_le_card hs

def wheel (p v : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (rough P ((v-1)/p)).image (p*·)

theorem wheel_card (p v : ℕ) (hp : 0 < p) (P : Finset ℕ) :
    (wheel p v P).card = (rough P ((v-1)/p)).card :=
  card_image_of_injective _ (fun i j h => Nat.eq_of_mul_eq_mul_left hp h)

theorem wheel_mem {p v x : ℕ} {P : Finset ℕ} (hp : 0 < p) (hv : 0 < v) :
    x ∈ wheel p v P ↔ ∃ k, 0 < k ∧ p*k=x ∧ x < v ∧ ∀ q ∈ P, ¬ q ∣ k := by
  simp only [wheel,mem_image,rough_mem]
  constructor
  · rintro ⟨k,⟨hk,hb,hw⟩,rfl⟩
    have hle := (Nat.le_div_iff_mul_le hp).mp hb
    rw [Nat.mul_comm] at hle
    exact ⟨k,hk,rfl,by omega,hw⟩
  · rintro ⟨k,hk,rfl,hlt,hw⟩
    refine ⟨k,⟨hk,(Nat.le_div_iff_mul_le hp).mpr ?_,hw⟩,rfl⟩
    rw [Nat.mul_comm]
    omega

theorem wheel_estimate (p v : ℕ) (P : Finset ℕ) (hp : 0 < p) (hv : 0 < v)
    (hP : ∀ q ∈ P, q.Prime) :
    |((wheel p v P).card : ℚ) - v/(p:ℚ)*density P| ≤ (2:ℚ)^P.card := by
  let k := (v-1)/p
  have e := abs_le.mp (sieve_error P hP k)
  have hD := density_bounds hP
  have hk : k*p < v := by have := Nat.div_mul_le_self (v-1) p;dsimp [k];omega
  have hvk : v ≤ (k+1)*p := by
    have := Nat.lt_mul_div_succ (v-1) hp
    rw [Nat.mul_comm p] at this
    dsimp [k]
    omega
  have hpq : (0:ℚ) < p := by exact_mod_cast hp
  have hka : (k:ℚ) ≤ v/(p:ℚ) := (le_div_iff₀ hpq).mpr (by exact_mod_cast hk.le)
  have hkb : v/(p:ℚ) ≤ (k:ℚ)+1 := (div_le_iff₀ hpq).mpr (by exact_mod_cast hvk)
  rw [wheel_card _ _ hp,abs_le]
  change -_ ≤ ((rough P k).card:ℚ) - _ ∧ _
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hka) hD.1,
    mul_nonneg (sub_nonneg.mpr hkb) hD.1]

theorem wheel_seen {f : ℕ → ℕ} {t p v : ℕ} {P : Finset ℕ} (hp : 0 < p)
    (hv : 0 < v) (hF : v ≤ front f t p) : wheel p v P ⊆ seen f t := by
  intro x hx
  obtain ⟨k,hk,rfl,hlt,_⟩ := (wheel_mem hp hv).mp hx
  exact earlier_multiple hp (Nat.mul_pos hp hk) (dvd_mul_right ..) (hlt.trans_le hF)

theorem wheel_high {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    (t : ℕ) {p v b : ℕ} (hp : p.Prime) (hb : 3 ≤ b) (hbp : b ≤ p) (hv : 0 < v)
    (hF : v ≤ front f t p) :
    (wheel p v (belowPrimes b)).card ≤ (highGates (peak f t) b).card := by
  have low (x : ℕ) (hx : x ∈ wheel p v (belowPrimes b)) : p ≤ x := by
    obtain ⟨k,hk,rfl,_⟩ := (wheel_mem hp.pos hv).mp hx
    exact Nat.le_mul_of_pos_right _ hk
  apply count_outputs_le hf (wheel_seen hp.pos hv hF)
    (fun hx => by have := low _ hx;omega) (fun hx => by have := low _ hx;omega)
  intro j hj hx
  obtain ⟨k,hk,he,_,hr⟩ := (wheel_mem hp.pos hv).mp hx
  obtain ⟨q,hq,hg,hd,_⟩ := control_exists hf j
  apply mem_highGates.mpr
  refine ⟨⟨hf.positive _,val_le_peak (by omega : j+1 < t)⟩,q,hq,?_,hg⟩
  by_contra! hsmall
  rw [←he] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · have := (Nat.dvd_prime hp).mp h
    rcases this with h|h
    · exact hq.ne_one h
    · omega
  · exact hr q (below_mem.mpr ⟨hsmall,hq⟩) h

end A430

/- PrimeFront430 -/
namespace A430
open Finset

theorem large_front_lt {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    {n t p : ℕ} (hn : 262145 ≤ n) (hM : 10*peak f t < 23*n) (hMmin : 262144 ≤ peak f t)
    (hp : p.Prime) (hb : 11 ≤ p) (hpow : 2^(p-1) ≤ peak f t) : front f t p < n := by
  by_contra! hF
  let M := peak f t
  let P := belowPrimes p
  let A := (highGates M p).card
  let e := P.card
  have hfit := wheel_high hf h0 h1 t hp (by omega : 3 ≤ p) le_rfl (by omega : 0 < n) hF
  have hcount : ((wheel p n P).card : ℚ) ≤ A := by exact_mod_cast hfit
  have hcard := abs_le.mp (wheel_estimate p n P hp.pos (by omega)
    (fun q h => (below_mem.mp h).2))
  have hd := below_density p hp.two_le
  have hpq : (0:ℚ) < p := by exact_mod_cast hp.pos
  have hdq : density P * ((p:ℚ)-1) ≥ 1 := by simpa [P,mul_comm] using hd
  have h1p : (1:ℚ) ≤ p := by exact_mod_cast hp.pos
  have hv : (n:ℚ)/(p:ℚ)*density P ≤ A + (2:ℚ)^e := by
    dsimp only [e]
    linarith [hcard.1]
  have hv2 : (n:ℚ)*density P ≤ (p:ℚ)*(A+(2:ℚ)^e) := by
    have := mul_le_mul_of_nonneg_right hv hpq.le
    field_simp at this
    linarith
  have vv := mul_le_mul_of_nonneg_right hv2 (sub_nonneg.mpr h1p)
  have vv' := mul_le_mul_of_nonneg_left hdq (show 0 ≤ (n:ℚ) by positivity)
  have hrough : n ≤ p*(p-1)*(A+2^e+2) := by
    have he' : (n:ℚ) ≤ (p:ℚ)*((p:ℚ)-1)*(A+(2:ℚ)^e) := by nlinarith
    have hc : (n:ℚ) ≤ (p:ℚ)*((p-1:ℕ):ℚ)*(A+(2:ℚ)^e) := by
      rw [Nat.cast_sub hp.pos,Nat.cast_one]
      exact he'
    have ha : n ≤ p*(p-1)*(A+2^e) := by exact_mod_cast hc
    exact ha.trans (Nat.mul_le_mul_left _ (by omega))
  have hgate := high11_scaled M p hb
  have hga : 1000*2^(p-11)*A ≤ M := by
    have h : (1000:ℚ) * 2^(p-11)*(A:ℚ) ≤ M := by dsimp [A];linarith [hgate]
    exact_mod_cast h
  exact large_p_exclusion hp hb hn hM (gate_size hMmin hpow) hpow hga rfl hrough
    (below_card p hp (by omega))

theorem sevenBound {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2) (t : ℕ) :
    100*front f t 7 ≤ 26*peak f t + 30000 := by
  let v := front f t 7
  have hv : 0 < v := (front_spec f t (p := 7) (by decide)).1.1
  have hv' := wheel_high hf h0 h1 t (by decide : Nat.Prime 7) (by decide : 3≤7) le_rfl hv le_rfl
  have hw : ((wheel 7 v (belowPrimes 7)).card : ℚ) ≤ (highGates (peak f t) 7).card := by
    exact_mod_cast hv'
  have hse := (abs_le.mp (wheel_estimate 7 v (belowPrimes 7) (by decide) hv
    (fun q h => (below_mem.mp h).2))).1
  have hP : belowPrimes 7 = {2,3,5} := by decide
  rw [hP] at hse hw
  norm_num [density] at hse
  have hgate := high7_bound (peak f t)
  have he : (100:ℚ)*v ≤ 26*(peak f t:ℚ)+30000 := by linarith
  exact_mod_cast he

theorem front_record_bounds {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    {n : ℕ} (hn : 262145 ≤ n) :
    let t := n-1
    10*peak f t < 23*n ∧
    peak f t ≤ front f t 2 + 10*((peak f t).sqrt+1) ∧ front f t 7 < n := by
  let t := n-1
  let M := peak f t
  let H := front f t 2
  have hmin : n-1 ≤ M := time_le_peak hf t
  obtain ⟨p,hp,hpow,hpass,hpeak⟩ := record_control hf h0 h1 (by dsimp [t];omega : 3 ≤ t)
  have hs := gate_size (by omega : 262144 ≤ M) hpow
  have hfront : H ≤ 2*n := by
    simpa only [t,show n-1+1=n by omega] using (front_le_mul f hf t (p := 2) (by decide))
  have hM := crude_record hn hmin hfront hs hpeak
  have hseven := sevenBound hf h0 h1 t
  have h7 : front f t 7 < n := by change 100*front f t 7 ≤ 26*M+30000 at hseven;omega
  have hsp : p ≤ 5 := by
    by_contra! h
    by_cases hh : 11 ≤ p
    · have := large_front_lt hf h0 h1 hn hM (by omega) hp hh hpow
      change M < front f t p at hpass
      omega
    · have : p=7 := by interval_cases p <;> norm_num at *
      subst p
      change M < front f t 7 at hpass
      omega
  exact ⟨hM,hpeak.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (show 2*p ≤ 10 by omega)) _),h7⟩

end A430

/- Center430 -/
namespace A430
open Finset
open scoped BigOperators

def residueBlock (L U d r : ℕ) : Finset ℕ :=
  (Ico L U).filter (fun x => Nat.ModEq d x r)

theorem residueBlock_bounds (L U d r : ℕ) (hd : 0 < d) (hLU : L ≤ U) :
    ((U : ℚ) - L) / d - 1 ≤ (residueBlock L U d r).card ∧
    ((residueBlock L U d r).card : ℚ) ≤ ((U : ℚ) - L) / d + 1 := by
  have hc := Nat.Ico_filter_modEq_card L U hd r
  change (((residueBlock L U d r).card : ℕ) : ℤ) = _ at hc
  have hm : ((L : ℚ) - r) / d ≤ ((U : ℚ) - r) / d := by gcongr
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono hm))] at hc
  have hq : ((residueBlock L U d r).card : ℚ) =
      (⌈((U : ℚ) - r) / d⌉ : ℤ) - (⌈((L : ℚ) - r) / d⌉ : ℤ) := by exact_mod_cast hc
  have hdiff : ((U : ℚ)-r)/d - ((L : ℚ)-r)/d = ((U : ℚ)-L)/d := by ring
  obtain h1 := Int.le_ceil (((L : ℚ) - r) / d)
  obtain h2 := Int.le_ceil (((U : ℚ) - r) / d)
  obtain h3 := Int.ceil_lt_add_one (((L : ℚ) - r) / d)
  obtain h4 := Int.ceil_lt_add_one (((U : ℚ) - r) / d)
  constructor <;> linarith

def fourthExceptions (L U : ℕ) : Finset ℕ :=
  (Icc 7 U.sqrt.sqrt).biUnion fun q => residueBlock L U (q^4) 0

private theorem quartic_tail_aux (T : ℕ) :
    (∑ i ∈ range T, 1 / ((i : ℚ) + 7)^4) ≤
      (1 / 6 - 1 / ((T : ℚ) + 6))/49 := by
  induction T with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have h : 1 / ((n : ℚ) + 7)^4 ≤
      (1 / ((n : ℚ) + 6) - 1 / ((n : ℚ) + 7))/49 := by
      have h6 : 0 < (n : ℚ) + 6 := by positivity
      have h7 : 0 < (n : ℚ) + 7 := by positivity
      field_simp
      nlinarith [sq_nonneg (n : ℚ), show 0 ≤ (n : ℚ)^3 by positivity]
    have he : (n : ℚ) + 1 + 6 = n + 7 := by ring
    rw [he]
    linarith

theorem quartic_tail (T : ℕ) :
    (∑ q ∈ Icc 7 T, 1 / (q : ℚ)^4) ≤ 1/294 := by
  rw [← Ico_add_one_right_eq_Icc]
  by_cases h : 7 ≤ T+1
  · rw [sum_Ico_eq_sum_range]
    have H := quartic_tail_aux (T+1-7)
    simp only [Nat.cast_add, Nat.cast_ofNat] at *
    have hn : 0 ≤ 1/(((T+1-7 : ℕ) : ℚ)+6) := by positivity
    simpa only [add_comm (7 : ℚ), add_comm (7 : ℕ)] using H.trans (by linarith)
  · rw [Ico_eq_empty (by omega : ¬7 < T+1)]
    norm_num
    
theorem fourthExceptions_bound (L U : ℕ) (hLU : L ≤ U) :
    ((fourthExceptions L U).card : ℚ) ≤ ((U : ℚ) - L)/294 + U.sqrt.sqrt := by
  have h := @card_biUnion_le _ _ _ (Icc 7 U.sqrt.sqrt) (fun q => residueBlock L U (q^4) 0)
  have h' : ((fourthExceptions L U).card : ℚ) ≤
      ∑ q ∈ Icc 7 U.sqrt.sqrt, ((residueBlock L U (q^4) 0).card : ℚ) := by
    exact_mod_cast h
  have hu : 0 ≤ (U : ℚ) - L := by exact sub_nonneg.mpr (by exact_mod_cast hLU)
  calc
    _ ≤ _ := h'
    _ ≤ ∑ q ∈ Icc 7 U.sqrt.sqrt, (((U : ℚ)-L) * (1/(q : ℚ)^4) + 1) := by
      gcongr with q hq
      have qpos : 0 < q := by have := (mem_Icc.mp hq).1; omega
      calc
        _ ≤ ((U : ℚ)-L) / ((q^4 : ℕ) : ℚ) + 1 :=
          (residueBlock_bounds L U (q^4) 0 (by positivity) hLU).2
        _ = _ := by push_cast; ring
    _ = ((U : ℚ)-L) * (∑ q ∈ Icc 7 U.sqrt.sqrt, 1/(q : ℚ)^4) + (Icc 7 U.sqrt.sqrt).card := by
      simp [sum_add_distrib, mul_sum]
    _ ≤ _ := by
      have hcard : (Icc 7 U.sqrt.sqrt).card ≤ U.sqrt.sqrt := by simp
      have hcard' : ((Icc 7 U.sqrt.sqrt).card : ℚ) ≤ U.sqrt.sqrt := by exact_mod_cast hcard
      have ht := mul_le_mul_of_nonneg_left (quartic_tail U.sqrt.sqrt) hu
      linarith

end A430



namespace A430
open Finset
open scoped BigOperators

def safe3 (x : ℕ) : Prop :=
  2 ∣ x ∧ 3 ∣ x.divisors.card ∧ ∀ p : ℕ, p.Prime → p ∣ x.divisors.card → p = 2 ∨ p = 3

noncomputable instance safe3Decidable (x : ℕ) : Decidable (safe3 x) := Classical.propDecidable _

abbrev ValTriple := ℕ × ℕ × ℕ

def cleanTriples : Finset ValTriple :=
  (({1,2,3,5} : Finset ℕ).product
    (({0,1,2,3} : Finset ℕ).product {0,1,2,3})).filter
      (fun t => t.1 = 2 ∨ t.1 = 5 ∨ t.2.1 = 2 ∨ t.2.2 = 2)

def scaleOf (t : ValTriple) : ℕ := 2^t.1 * 3^t.2.1 * 5^t.2.2

def units30 : Finset ℕ := {1,7,11,13,17,19,23,29}

def scaledClass (L U : ℕ) (t : ValTriple) : Finset ℕ :=
  units30.biUnion fun r => residueBlock L U (scaleOf t * 30) (scaleOf t * r)

def cleanUnion (L U : ℕ) : Finset ℕ := cleanTriples.biUnion (scaledClass L U)

theorem units30_props : ∀ r ∈ units30, r < 30 ∧ r.Coprime 30 := by decide

theorem scales_positive (t : ValTriple) : 0 < scaleOf t := by unfold scaleOf; positivity

theorem scaledClass_quotient {L U x : ℕ} {t : ValTriple} (hx : x ∈ scaledClass L U t) :
    ∃ z, x = scaleOf t * z ∧ z.Coprime 30 := by
  obtain ⟨r, hr, h⟩ := mem_biUnion.mp hx
  obtain ⟨_, hm⟩ := mem_filter.mp h
  have hd := (hm.dvd_iff (dvd_mul_right (scaleOf t) 30)).mpr (dvd_mul_right _ _)
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, hz, ?_⟩
  rw [hz] at hm
  have hzmod := Nat.ModEq.mul_left_cancel' (scales_positive t).ne' hm
  exact hzmod.gcd_eq.trans (units30_props _ hr).2

theorem triple_values {t : ValTriple} {x : ℕ} (hc : ∃ z, x = scaleOf t * z ∧ z.Coprime 30) :
    (x.factorization 2, x.factorization 3, x.factorization 5) = t ∧ x ≠ 0 := by
  obtain ⟨z, rfl, hz⟩ := hc
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have h0 (p : ℕ) (hp : 1 < p) (hd : p ∣ 30) : z.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => Nat.not_coprime_of_dvd_of_dvd hp h hd hz)
  have h2 := h0 2 (by decide) (by decide)
  have h3 := h0 3 (by decide) (by decide)
  have h5 := h0 5 (by decide) (by decide)
  have h3p : Nat.Prime 3 := by decide
  have h5p : Nat.Prime 5 := by decide
  constructor
  · rcases t with ⟨e,f,g⟩
    simp only [scaleOf, Nat.factorization_mul (by positivity : 2^e * 3^f * 5^g ≠ 0) hz0,
      Nat.factorization_mul (by positivity : 2^e * 3^f ≠ 0) (by positivity : 5^g ≠ 0),
      Nat.factorization_mul (by positivity : 2^e ≠ 0) (by positivity : 3^f ≠ 0),
      Nat.prime_two.factorization_pow, h3p.factorization_pow, h5p.factorization_pow,
      Finsupp.add_apply, h2,h3,h5]
    simp
  · exact mul_ne_zero (scales_positive _).ne' hz0

theorem scaledClass_card_lower (L U : ℕ) (hLU : L ≤ U) (t : ValTriple) :
    ((U : ℚ) - L) * (8 / ((scaleOf t : ℚ) * 30)) - 8 ≤ (scaledClass L U t).card := by
  have hc : (scaledClass L U t).card =
      ∑ r ∈ units30, (residueBlock L U (scaleOf t * 30) (scaleOf t * r)).card := by
    refine card_biUnion ?_
    intro r hr s hs hne
    refine disjoint_left.mpr fun x hx hy => hne ?_
    have h := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    have h' := Nat.ModEq.mul_left_cancel' (scales_positive t).ne' h
    have hr' := (units30_props r hr).1
    have hs' := (units30_props s hs).1
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt hs'] using h'
  rw [hc, Nat.cast_sum]
  have hs : ∑ r ∈ units30, (((U:ℚ)-L) / (scaleOf t * 30 : ℕ) - 1) ≤
      ∑ r ∈ units30, ((residueBlock L U (scaleOf t * 30) (scaleOf t * r)).card : ℚ) :=
    sum_le_sum fun r _ => (residueBlock_bounds L U _ _ (by have := scales_positive t; positivity) hLU).1
  have hc8 : units30.card = 8 := by decide
  simp [hc8] at hs
  have he : ((U:ℚ)-L) * (8 / ((scaleOf t : ℚ)*30)) =
      8 * (((U:ℚ)-L) / ((scaleOf t : ℚ)*30)) := by ring
  rw [he]
  linarith only [hs]

theorem cleanUnion_card_lower (L U : ℕ) (hLU : L ≤ U) :
    ((U : ℚ) - L) * (3461/20250) - 368 ≤ (cleanUnion L U).card := by
  have hc : (cleanUnion L U).card = ∑ t ∈ cleanTriples, (scaledClass L U t).card := by
    refine card_biUnion ?_
    intro t ht s hs hne
    refine disjoint_left.mpr fun x hx hy => hne ?_
    exact (triple_values (scaledClass_quotient hx)).1.symm.trans
      (triple_values (scaledClass_quotient hy)).1
  rw [hc, Nat.cast_sum]
  have hsum := sum_le_sum (s := cleanTriples) (fun t _ => scaledClass_card_lower L U hLU t)
  have hden : (∑ t ∈ cleanTriples, (8 : ℚ) / ((scaleOf t : ℚ) * 30)) = 3461/20250 := by decide +kernel
  have hcard : cleanTriples.card = 46 := by decide +kernel
  simpa [sum_sub_distrib, ← mul_sum, hden, hcard, show (46 : ℚ)*8=368 by norm_num] using hsum

end A430



namespace A430
open Finset

private theorem clean_triples_facts : ∀ t ∈ cleanTriples,
    (t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 5) ∧
    t.2.1 ≤ 3 ∧ t.2.2 ≤ 3 ∧ (t.1 = 2 ∨ t.1 = 5 ∨ t.2.1 = 2 ∨ t.2.2 = 2) := by decide +kernel

private theorem prime_of_small_exponent {p e : ℕ} (hp : Nat.Prime p)
    (he : e ≤ 3 ∨ e = 5) (hd : p ∣ e + 1) : p = 2 ∨ p = 3 := by
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
  have h5 : e ≤ 5 := by omega
  have h6 : p ≤ 6 := by omega
  interval_cases p <;> norm_num at *
  interval_cases e <;> norm_num at *

private theorem prime_below_seven {q : ℕ} (hq : q.Prime) (h : q < 7) :
    q = 2 ∨ q = 3 ∨ q = 5 := by interval_cases q <;> norm_num at *

set_option maxRecDepth 4096 in
theorem cleanUnion_sdiff_subset (L U : ℕ) :
    cleanUnion L U \ fourthExceptions L U ⊆ (Ico L U).filter safe3 := by
  intro x hx
  obtain ⟨hc, hb⟩ := (Finset.mem_sdiff (a := x) (s := cleanUnion L U) (t := fourthExceptions L U)).mp hx
  obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hc
  obtain ⟨r, hr, hxres⟩ := mem_biUnion.mp hxt
  have hI : x ∈ Ico L U := (mem_filter.mp hxres).1
  obtain ⟨hvals,hxpos⟩ := triple_values (scaledClass_quotient hxt)
  rcases t with ⟨e,f,g⟩
  simp only [Prod.mk.injEq] at hvals
  obtain ⟨h2,h3,h5⟩ := hvals
  obtain ⟨he,hf,hg,hgate⟩ := clean_triples_facts (e,f,g) ht
  change e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 5 at he
  change f ≤ 3 at hf
  change g ≤ 3 at hg
  change e = 2 ∨ e = 5 ∨ f = 2 ∨ g = 2 at hgate
  have htriple (q : ℕ) (hq : Nat.Prime q) (hval : x.factorization q = 2 ∨ x.factorization q = 5) :
      3 ∣ x.divisors.card := by
    have hqd := (hq.dvd_iff_one_le_factorization hxpos).mpr (by omega : 1 ≤ x.factorization q)
    rw [Nat.card_divisors hxpos]
    have hqmem := (Nat.mem_primeFactors_of_ne_zero hxpos).mpr ⟨hq,hqd⟩
    refine dvd_trans ?_ (dvd_prod_of_mem (fun u => x.factorization u + 1) hqmem)
    rcases hval with h|h <;> rw [h] <;> decide
  refine mem_filter.mpr ⟨hI, (Nat.prime_two.dvd_iff_one_le_factorization hxpos).mpr (by omega), ?_, ?_⟩
  · rcases hgate with h|h|h|h
    · exact htriple 2 (by decide) (Or.inl (h2.trans h))
    · exact htriple 2 (by decide) (Or.inr (h2.trans h))
    · exact htriple 3 (by decide) (Or.inl (h3.trans h))
    · exact htriple 5 (by decide) (Or.inl (h5.trans h))
  · intro p hp hpdiv
    rw [Nat.card_divisors hxpos, hp.prime.dvd_finsetProd_iff] at hpdiv
    obtain ⟨q, hqmem, hqdiv⟩ := hpdiv
    have hq := Nat.prime_of_mem_primeFactors hqmem
    refine prime_of_small_exponent hp ?_ hqdiv
    by_cases hq7 : q < 7
    · have hql := prime_below_seven hq hq7
      rcases hql with rfl|rfl|rfl <;> omega
    · left
      by_contra! hv
      have hxd := (hq.pow_dvd_iff_le_factorization hxpos).mpr hv
      have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hxpos) hxd).trans (mem_Ico.mp hI).2.le
      have hqs : q ≤ U.sqrt.sqrt := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by nlinarith only [hle]))
      exact hb (mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨by omega,hqs⟩,
        mem_filter.mpr ⟨hI,Nat.modEq_zero_iff_dvd.mpr hxd⟩⟩)

theorem safe3_count (L U : ℕ) (hLU : L ≤ U) :
    U-L ≤ 6*(((Ico L U).filter safe3).card + 368 + U.sqrt.sqrt) := by
  have hsimple := card_le_card (cleanUnion_sdiff_subset L U)
  have hu : (cleanUnion L U).card ≤ ((Ico L U).filter safe3).card + (fourthExceptions L U).card := by
    exact (card_le_card_sdiff_add_card (s := cleanUnion L U) (t := fourthExceptions L U)).trans
      (Nat.add_le_add_right hsimple _)
  have hu' : ((cleanUnion L U).card : ℚ) ≤ ((Ico L U).filter safe3).card + ((fourthExceptions L U).card : ℚ) := by exact_mod_cast hu
  have hlen : (L : ℚ) ≤ U := by exact_mod_cast hLU
  have hq := fourthExceptions_bound L U hLU
  have hlow := cleanUnion_card_lower L U hLU
  have hint : (U : ℚ)-L ≤ 6*((((Ico L U).filter safe3).card : ℚ) + 368 + U.sqrt.sqrt) := by linarith
  rw [← Nat.cast_sub hLU] at hint
  exact_mod_cast hint

end A430



namespace A430
open Finset

private theorem odd3_block_upper (L R : ℕ) (hle : L ≤ R) :
    6*(residueBlock L R 6 3).card ≤ R-L+6 := by
  have h := (residueBlock_bounds L R 6 3 (by decide) hle).2
  have h' : 6*((residueBlock L R 6 3).card : ℚ) ≤ (R:ℚ)-L+6 := by norm_num at h; linarith
  rw [← Nat.cast_sub hle] at h'
  exact_mod_cast h'

private theorem sqrt_budget {H M : ℕ} (hle : H ≤ M + 2) (hM : 262144 ≤ M) :
    370 + H.sqrt.sqrt ≤ M.sqrt := by
  have he : 512 ≤ M.sqrt := Nat.le_sqrt.mpr (by omega)
  have hm := Nat.lt_succ_sqrt M
  have hh : H.sqrt < M.sqrt+2 := Nat.sqrt_lt.mpr (by nlinarith)
  have hq := Nat.sqrt_le H.sqrt
  by_contra! h
  have hbig : 142 ≤ H.sqrt.sqrt := by omega
  nlinarith [Nat.mul_le_mul_left H.sqrt.sqrt hbig]

private theorem clean_next {f : ℕ → ℕ} (hf : GoodSeq f) (k : ℕ) (hs : safe3 (f (k+1)))
    (hcross : front f (k+2) 3 < front f (k+2) 2) :
    f (k+2) = front f (k+2) 3 ∧ f (k+2) % 6 = 3 := by
  obtain ⟨p,hp,hd,hy,hfnt⟩ := control_exists hf k
  have hpc := hs.2.2 p hp hd
  have h3p : Nat.Prime 3 := by decide
  have hft : f (k+2) = front f (k+2) 3 := by
    rcases hpc with rfl|rfl
    · have := output_le_front hf h3p hs.2.1
      omega
    · exact hfnt
  refine ⟨hft,?_⟩
  obtain ⟨hz,h3,hnew⟩ := (front_spec f (k+2) (p:=3) (by decide)).1
  have hodd : ¬2 ∣ front f (k+2) 3 := fun h =>
    (not_le_of_gt hcross) ((front_spec f (k+2) (p:=2) (by decide)).2 ⟨hz,h,hnew⟩)
  rw [hft]
  omega

theorem front_three_catchup {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    (t : ℕ) (hM : 262144 ≤ peak f t) :
    front f t 2 ≤ front f t 3 + 12*(peak f t).sqrt := by
  classical
  let H := front f t 2
  let R := front f t 3
  let E := (peak f t).sqrt
  change H ≤ R + 12*E
  by_cases hHR : H ≤ R
  · omega
  let S := (range (t+1)).filter (fun s => front f s 2 ≤ front f s 3)
  have sn : S.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    have h2 : front f 0 2 ≤ 2 := (front_spec f 0 (p:=2) (by decide)).2
      ⟨by decide,dvd_rfl,by simp [seen]⟩
    have h3s := (front_spec f 0 (p:=3) (by decide)).1
    have := Nat.le_of_dvd h3s.1 h3s.2.1
    omega
  let s := S.max' sn
  obtain ⟨hsi,hsc⟩ := mem_filter.mp (S.max'_mem sn)
  have hst : s ≤ t := by have := mem_range.mp hsi; omega
  change front f s 2 ≤ front f s 3 at hsc
  let L := front f s 2
  have hLR : L ≤ R := hsc.trans (front_mono (by decide) hst)
  have hLH : L ≤ H := front_mono (by decide) hst
  have hlpos : 0 < L := (front_spec f s (p:=2) (by decide)).1.1
  have hlast {j : ℕ} (h1j : s < j) (h2j : j ≤ t) : front f j 3 < front f j 2 := by
    by_contra! h
    have hm : j ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
    have hle : j ≤ s := S.le_max' j hm
    omega
  let G := (Ico L H).filter safe3
  let A := (seen f s).filter fun x => L < x
  let V := residueBlock L R 6 3
  let J := (range t).filter fun i => f (i+1) ∈ V
  have hcover : G ⊆ (A ∪ {f (t-1)}) ∪ J.image f := by
    intro x hx
    obtain ⟨hmem,hclean⟩ := mem_filter.mp hx
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hmem
    obtain ⟨i,hi,rfl⟩ := mem_seen_iff.mp (earlier_multiple (by decide) (hlpos.trans_le hlo) hclean.1 hhi)
    by_cases hb : i < s
    · have his : f i ∈ seen f s := mem_seen_iff.mpr ⟨i,hb,rfl⟩
      have hne : L ≠ f i := by
        intro h
        apply (front_spec f s (p:=2) (by decide)).1.2.2
        change L ∈ seen f s
        simpa only [h] using his
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨his,lt_of_le_of_ne hlo hne⟩))
    by_cases hend : i+1 = t
    · have he : i=t-1 := by omega
      exact mem_union_left _ (mem_union_right _ (by simp [he]))
    have hit : i+1 < t := by omega
    have hip : 0 < i := by
      by_contra! h
      have hI : i=0 := by omega
      have hd := hclean.1
      simp [hI,h0] at hd
    let k := i-1
    have hk : k+1=i := by dsimp [k]; omega
    have hk2 : k+2=i+1 := by omega
    have hft := clean_next hf k (hk.symm ▸ hclean) (hk2.symm ▸ hlast (by omega) hit.le)
    rw [hk2] at hft
    have h3s := (front_spec f (i+1) (p:=3) (by decide)).1
    have hpast := front_mono (f:=f) (p:=3) (by decide) (show s ≤ i + 1 by omega)
    have hu := front_mono (f:=f) (p:=3) (by decide) hit.le
    have hne : f (i+1) ≠ R := by
      intro h
      exact (front_spec f t (p:=3) (by decide)).1.2.2 (mem_seen_iff.mpr ⟨i+1,hit,h⟩)
    have hV : f (i+1) ∈ V := mem_filter.mpr ⟨mem_Ico.mpr ⟨hsc.trans (hft.1.symm ▸ hpast),
      lt_of_le_of_ne (hft.1.symm ▸ hu) hne⟩,hft.2⟩
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hV⟩,rfl⟩)
  have hA : A.card ≤ E := (large_outputs hf h0 h1 s).trans (Nat.sqrt_le_sqrt (peak_mono hst))
  have hinj : Function.Injective (fun i => f (i+1)) := fun i j h => by have := hf.injective h; omega
  have hJV : J.image (fun i => f (i+1)) ⊆ V := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2
  have hJ := card_le_card hJV
  rw [card_image_of_injective _ hinj] at hJ
  have hg : G.card ≤ A.card+1+V.card := by
    have hc := (card_le_card hcover).trans (card_union_le _ _)
    have hca := card_union_le A {f (t-1)}
    have hci := (card_image_le (s:=J) (f:=f))
    simp only [card_singleton] at hca
    omega
  have hsieve : H-L ≤ 6*(G.card+368+H.sqrt.sqrt) := safe3_count L H hLH
  have hodd : 6*V.card ≤ R-L+6 := odd3_block_upper L R hLR
  have hbudget : 370 + H.sqrt.sqrt ≤ E := sqrt_budget (front_le_peak_add f t (by decide)) hM
  omega

end A430

/- LowCounts430 -/
namespace A430
open Finset

theorem wheel_dvd {p v x : ℕ} {P : Finset ℕ} (hp : 0 < p) (hv : 0 < v)
    (h : x ∈ wheel p v P) : p ∣ x := by
  obtain ⟨k,_,rfl,_⟩ := (wheel_mem hp hv).mp h
  exact dvd_mul_right ..

theorem wheel_avoids {p v x q : ℕ} {P : Finset ℕ} (hp : 0 < p) (hv : 0 < v)
    (hq : q.Prime) (hqP : q ∈ P) (hd : ¬ q ∣ p) (h : x ∈ wheel p v P) : ¬ q ∣ x := by
  obtain ⟨k,_,rfl,_,hk⟩ := (wheel_mem hp hv).mp h
  exact fun d => hk q hqP ((hq.dvd_mul.mp d).resolve_left hd)

theorem mem_wheel_of {x p v : ℕ} {P : Finset ℕ} (hp : 0 < p) (hx : 0 < x) (hv : x < v)
    (hd : p ∣ x) (h : ∀ q ∈ P, ¬q ∣ x) : x ∈ wheel p v P := by
  obtain ⟨k,rfl⟩ := hd
  exact (wheel_mem hp (hx.trans hv)).mpr ⟨k,Nat.pos_of_mul_pos_left hx,rfl,hv,
    fun q hq hd => h q hq (dvd_mul_of_dvd_right hd _)⟩

theorem small_wheels (v : ℕ) (hv : 0 < v) :
    |((wheel 2 v (belowPrimes 2)).card : ℚ) - v/2| ≤ 1 ∧
    |((wheel 3 v (belowPrimes 3)).card : ℚ) - v/6| ≤ 2 ∧
    |((wheel 5 v (belowPrimes 5)).card : ℚ) - v/15| ≤ 4 ∧
    |((wheel 35 v (belowPrimes 5)).card : ℚ) - v/105| ≤ 4 := by
  have E (p b : ℕ) (hp : 0 < p) := wheel_estimate p v (belowPrimes b) hp hv
    (fun q h => (below_mem.mp h).2)
  have d2 : density (belowPrimes 2) = 1 := by
    rw [show belowPrimes 2 = ∅ by decide]; simp [density]
  have d3 : density (belowPrimes 3) = 1/2 := by
    rw [show belowPrimes 3 = {2} by decide]; norm_num [density]
  have d5 : density (belowPrimes 5) = 1/3 := by
    rw [show belowPrimes 5 = {2,3} by decide]; norm_num [density]
  have h2 := E 2 2 (by decide)
  have h3 := E 3 3 (by decide)
  have h5 := E 5 5 (by decide)
  have h35 := E 35 5 (by decide)
  rw [d2,show (belowPrimes 2).card=0 by decide] at h2
  rw [d3,show (belowPrimes 3).card=1 by decide] at h3
  rw [d5,show (belowPrimes 5).card=2 by decide] at h5 h35
  norm_num at h2 h3 h5 h35
  convert And.intro h2 (And.intro h3 (And.intro h5 h35)) using 1
  ring_nf

theorem total_upper {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2) (t : ℕ) :
    let H := front f t 2
    let M := peak f t
    (t:ℚ) ≤ 2*(H:ℚ)/3 + M.sqrt + 5*(M:ℚ)/48 + 5 := by
  let H := front f t 2
  let M := peak f t
  let S := seen f t
  let T := S.filter (fun x => ¬2 ∣ x ∧ ¬3 ∣ x ∧ x ≠ 1)
  let E := S.filter (fun x => H < x)
  let W2 := wheel 2 (H+1) (belowPrimes 2)
  let W3 := wheel 3 (H+1) (belowPrimes 3)
  have hT : T.card ≤ (highGates M 5).card := by
    apply count_outputs_le hf (filter_subset ..)
      (fun h => (mem_filter.mp h).2.2.2 h0)
      (fun h => (mem_filter.mp h).2.1 (by simp [h1]))
    intro k hk hv
    obtain ⟨p,hp,hd,hy,_⟩ := control_exists hf k
    have info := (mem_filter.mp hv).2
    have hpb : 5 ≤ p := by
      by_contra! hh
      interval_cases p <;> norm_num at hp
      · exact info.1 hy
      · exact info.2.1 hy
    exact mem_highGates.mpr ⟨⟨hf.positive _,val_le_peak (by omega : k+1 < t)⟩,p,hp,hpb,hd⟩
  have hs : S ⊆ W2 ∪ W3 ∪ E ∪ T ∪ {1} := by
    intro x hx
    have hxpos : 0 < x := by obtain ⟨i,_,rfl⟩ := mem_seen_iff.mp hx;exact hf.positive _
    by_cases h : x=1
    · exact mem_union_right _ (by simp [h])
    apply mem_union_left
    by_cases he : H < x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,he⟩))
    have hh : x < H+1 := by omega
    by_cases h2 : 2∣x
    · apply mem_union_left
      apply mem_union_left
      apply mem_union_left
      exact mem_wheel_of (by decide) hxpos hh h2 (by rw [show belowPrimes 2=∅ by decide]; simp)
    by_cases h3 : 3∣x
    · apply mem_union_left
      apply mem_union_left
      apply mem_union_right
      exact mem_wheel_of (by decide) hxpos hh h3 (by simpa [show belowPrimes 3={2} by decide] using h2)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,h2,h3,h⟩)
  have hb : t ≤ W2.card + W3.card + E.card + T.card + 1 := by
    calc
      t = S.card := (seen_card hf t).symm
      _ ≤ _ := card_le_card hs
      _ ≤ _ := by
        have h1 := card_union_le (W2 ∪ W3 ∪ E ∪ T) ({1}:Finset ℕ)
        have h2 := card_union_le (W2 ∪ W3 ∪ E) T
        have h3 := card_union_le (W2 ∪ W3) E
        have h4 := card_union_le W2 W3
        simp only [card_singleton] at h1
        omega
  have hbr : (t:ℚ) ≤ W2.card + (W3.card:ℚ) + E.card + T.card + 1 := by exact_mod_cast hb
  have hws := small_wheels (H+1) (by omega)
  have hw2 := (abs_le.mp hws.1).2
  have hw3 := (abs_le.mp hws.2.1).2
  have hE : (E.card:ℚ) ≤ M.sqrt := by exact_mod_cast large_outputs hf h0 h1 t
  have hTr : (T.card:ℚ) ≤ (highGates M 5).card := by exact_mod_cast hT
  have hgate := high5_bound M
  change (t:ℚ) ≤ 2*(H:ℚ)/3 + M.sqrt + 5*(M:ℚ)/48 + 5
  dsimp only [W2,W3] at hbr
  push_cast at hw2 hw3
  linarith

theorem disjoint_lower {f : ℕ → ℕ} (hf : GoodSeq f) {t n : ℕ}
    (hn : 0 < n) (hF : n ≤ front f t 5) :
    let H := front f t 2
    let R := front f t 3
    (H:ℚ)/2 + (R:ℚ)/6 + (n:ℚ)/15 ≤ t + 7 := by
  let H := front f t 2
  let R := front f t 3
  have hH : 0 < H := (front_spec f t (p := 2) (by decide)).1.1
  have hR : 0 < R := (front_spec f t (p := 3) (by decide)).1.1
  let W2 := wheel 2 H (belowPrimes 2)
  let W3 := wheel 3 R (belowPrimes 3)
  let W5 := wheel 5 n (belowPrimes 5)
  have d23 : Disjoint W2 W3 := disjoint_left.mpr (fun x ha hb =>
    wheel_avoids (by decide) hR Nat.prime_two (by decide) (by decide) hb (wheel_dvd (by decide) hH ha))
  have d25 : Disjoint W2 W5 := disjoint_left.mpr (fun x ha hb =>
    wheel_avoids (by decide) hn Nat.prime_two (by decide) (by decide) hb (wheel_dvd (by decide) hH ha))
  have d35 : Disjoint W3 W5 := disjoint_left.mpr (fun x ha hb =>
    wheel_avoids (by decide) hn Nat.prime_three (by decide) (by decide) hb (wheel_dvd (by decide) hR ha))
  have hsub : W2 ∪ W3 ∪ W5 ⊆ seen f t := union_subset
    (union_subset (wheel_seen (by decide) hH le_rfl) (wheel_seen (by decide) hR le_rfl))
    (wheel_seen (by decide) hn hF)
  have hc := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d25,d35⟩),card_union_of_disjoint d23,
    seen_card hf] at hc
  have hc' : (W2.card:ℚ) + W3.card + W5.card ≤ t := by exact_mod_cast hc
  dsimp only [W2,W3,W5] at hc'
  have h2 := (abs_le.mp (small_wheels H hH).1).1
  have h3 := (abs_le.mp (small_wheels R hR).2.1).1
  have h5 := (abs_le.mp (small_wheels n hn).2.2.1).1
  change (H:ℚ)/2 + (R:ℚ)/6 + (n:ℚ)/15 ≤ t + 7
  linarith

theorem five_gate_budget {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    {t n : ℕ} (hn : 0 < n) (hF : n ≤ front f t 5) :
    let M := peak f t
    let F7 := front f t 7
    (n:ℚ)/15 - 4 ≤ 17*(M:ℚ)/400+5 + (F7:ℚ)/105+4 + (M:ℚ)/1000 := by
  let M := peak f t
  let F7 := front f t 7
  let W := wheel 5 n (belowPrimes 5)
  let V := wheel 35 F7 (belowPrimes 5)
  have hF7 : 0 < F7 := (front_spec f t (p := 7) (by decide)).1.1
  have dv (x : ℕ) (h : x ∈ W) : 5 ∣ x := wheel_dvd (by decide) hn h
  have avoid (x : ℕ) (hx : x ∈ W) (q : ℕ) (hq : q ∈ belowPrimes 5) : ¬q ∣ x := by
    obtain ⟨hl,hp⟩ := below_mem.mp hq
    have hq5 : ¬q ∣ 5 := by
      intro hd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with he|he
      · exact hp.ne_one he
      · omega
    exact wheel_avoids (by decide) hn hp hq hq5 hx
  have hdelta : (W \ V).card ≤ (singleGate M 5 ∪ highGates M 11).card := by
    apply count_outputs_le hf (sdiff_subset.trans (wheel_seen (by decide) hn hF))
    · intro hx
      have h := dv _ (mem_sdiff.mp hx).1
      rw [h0] at h
      exact (by decide : ¬5 ∣ 1) h
    · intro hx
      have h := dv _ (mem_sdiff.mp hx).1
      rw [h1] at h
      exact (by decide : ¬5 ∣ 2) h
    · intro k hk hx
      obtain ⟨hw,hnv⟩ := mem_sdiff.mp hx
      obtain ⟨p,hp,hd,hy,_⟩ := control_exists hf k
      have hv : f (k+1) ∈ Icc 1 M := mem_Icc.mpr ⟨hf.positive _,val_le_peak (by omega : k+1 < t)⟩
      by_cases hp5 : p = 5
      · subst p
        exact mem_union_left _ (mem_filter.mpr ⟨hv,hd⟩)
      by_cases hp11 : 11 ≤ p
      · exact mem_union_right _ (mem_highGates.mpr ⟨mem_Icc.mp hv,p,hp,hp11,hd⟩)
      have hpl : 5 ≤ p := by
        by_contra! hlt
        exact avoid _ hw p (below_mem.mpr ⟨hlt,hp⟩) hy
      have hpu : p ≤ 10 := by omega
      have hp7 : p = 7 := by
        interval_cases p <;> norm_num at hp <;> first | rfl | contradiction
      subst p
      exfalso
      apply hnv
      have h35 : 35 ∣ f (k+2) :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 7) (dv _ hw) hy
      exact mem_wheel_of (by decide) (hf.positive _) (control_passed hf hk hp hd hy) h35 (avoid _ hw)
  have hc : W.card ≤ (singleGate M 5).card + (highGates M 11).card + V.card := by
    have hsplit : W.card ≤ (W \ V).card + V.card := card_le_card_sdiff_add_card
    have hu := card_union_le (singleGate M 5) (highGates M 11)
    omega
  have hq : (W.card:ℚ) ≤ (singleGate M 5).card + ((highGates M 11).card:ℚ) + V.card := by
    exact_mod_cast hc
  have hw := (abs_le.mp (small_wheels n hn).2.2.1).1
  have h35 := (abs_le.mp (small_wheels F7 hF7).2.2.2).2
  have h5 := single5_bound M
  have h11 := high11_bound M
  dsimp only [W,V] at hq
  change (n:ℚ)/15 - 4 ≤ 17*(M:ℚ)/400+5 + (F7:ℚ)/105+4 + (M:ℚ)/1000
  linarith

end A430

/- Limit430 -/
namespace A430
open OMA.S_oeis_a356430

theorem sqrt_small {n M : ℕ} (hn : 262145 ≤ n) (hM : 10*M < 23*n) :
    336*M.sqrt < n := by
  by_contra! h
  have hh := Nat.mul_self_le_mul_self h
  have hh' := Nat.sqrt_le M
  have hh'' := Nat.mul_le_mul_left n hn
  nlinarith

theorem separated_fronts {f : ℕ → ℕ} (hf : GoodSeq f) (h0 : f 0=1) (h1 : f 1=2)
    {n : ℕ} (hn : 262145 ≤ n) :
    let t := n-1
    n < front f t 2 ∧ n < front f t 3 ∧ front f t 5 < n := by
  let t := n-1
  let H := front f t 2
  let R := front f t 3
  let M := peak f t
  let E := M.sqrt
  let F := front f t 7
  have ht : t+1=n := by dsimp [t];omega
  have hmin : 262144 ≤ M := le_trans (by omega : 262144 ≤ t) (time_le_peak hf t)
  obtain ⟨hrough,hmax,_⟩ := front_record_bounds hf h0 h1 hn
  change 10*M < 23*n at hrough
  change M ≤ H+10*(E+1) at hmax
  have hE := sqrt_small hn hrough
  have hcross := front_three_catchup hf h0 h1 t hmin
  have htot := total_upper hf h0 h1 t
  change (t:ℚ) ≤ 2*(H:ℚ)/3 + E + 5*(M:ℚ)/48 + 5 at htot
  change H ≤ R+12*E at hcross
  have htq : (t:ℚ)+1=n := by exact_mod_cast ht
  have hcrossq : (H:ℚ) ≤ R+12*(E:ℚ) := by exact_mod_cast hcross
  have hEq : 336*(E:ℚ) < n := by exact_mod_cast hE
  have hroughq : 10*(M:ℚ) < 23*(n:ℚ) := by exact_mod_cast hrough
  have hnq : (262145:ℚ) ≤ n := by exact_mod_cast hn
  have hmaxq : (M:ℚ) ≤ H+10*((E:ℚ)+1) := by exact_mod_cast hmax
  have hhigh : n < H ∧ n < R := by
    by_contra! hh
    have cmp : H ≤ n+12*E := by omega
    have cmpq : (H:ℚ) ≤ n+12*(E:ℚ) := by exact_mod_cast cmp
    linarith
  refine ⟨hhigh.1,hhigh.2,?_⟩
  by_contra! hh
  have hdis := disjoint_lower hf (by omega : 0 < n) hh
  change (H:ℚ)/2 + (R:ℚ)/6 + (n:ℚ)/15 ≤ t+7 at hdis
  have hMnew : 100*(M:ℚ) < 144*(n:ℚ) := by linarith
  have hf7 := sevenBound hf h0 h1 t
  have h7q : 100*(F:ℚ) ≤ 26*(M:ℚ)+30000 := by exact_mod_cast hf7
  have hf5 := five_gate_budget hf h0 h1 (by omega : 0 < n) hh
  change (n:ℚ)/15-4 ≤ 17*(M:ℚ)/400+5+(F:ℚ)/105+4+(M:ℚ)/1000 at hf5
  linarith

theorem no_late_fixed {n : ℕ} (hn : 262145 ≤ n) : a n ≠ n := by
  let t := n-1
  let k := n-3
  let M := peak seq t
  have hk : k+2=t := by dsimp [k,t];omega
  have ht : t+1=n := by dsimp [t];omega
  have hmin : 262144 ≤ M := le_trans (by omega : 262144 ≤ t) (time_le_peak canonical_good t)
  have hcan : a n = seq (k+2) := by rw [hk,←canonical_eq,ht]
  obtain ⟨p,hp,hd,_,he⟩ := control_exists canonical_good k
  rw [hk] at he
  have hout : a n = front seq t p := hcan.trans (by simpa only [hk] using he)
  obtain ⟨h2,h3,h5⟩ := separated_fronts canonical_good rfl rfl hn
  obtain ⟨hM,_,h7⟩ := front_record_bounds canonical_good rfl rfl hn
  change 10*M < 23*n at hM
  intro hfix
  have eqF : front seq t p = n := hout.symm.trans hfix
  by_cases h : p < 11
  · have hh : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by interval_cases p <;> norm_num at *
    change n < front seq t 2 at h2
    change n < front seq t 3 at h3
    change front seq t 5 < n at h5
    change front seq t 7 < n at h7
    rcases hh with rfl|rfl|rfl|rfl <;> omega
  · obtain ⟨q,hq,_,hqv⟩ := gate_power (canonical_good.positive _) hp hd
    have hpow : 2^(p-1) ≤ M := (Nat.pow_le_pow_left hq.two_le _).trans
      ((Nat.le_of_dvd (canonical_good.positive _) hqv).trans
        (val_le_peak (by omega : k+1 < t)))
    have hh := large_front_lt canonical_good rfl rfl hn hM hmin hp (by omega) hpow
    omega

end A430

/- ReplayPrim -/
namespace A355269

structure State where
  oddRoot : Nat
  root : Nat
  normalFront : Nat
  normalBits : Nat
  thirdFront : Nat
  thirdBits : Nat
  deriving DecidableEq

def smallFactor (n : Nat) : Nat :=
  if n%2 = 0 then 2 else
  if n%3 = 0 then 3 else
  if n%5 = 0 then 5 else
  if n%7 = 0 then 7 else
  if n%11 = 0 then 11 else
  if n%13 = 0 then 13 else
  if Nat.gcd n 0xc8ce0e2635e9d6900c39bcff53a0b91a49f291aa80f6e276bddb0e9e84277e3f5af3ffe908f95f81ecf4d75019af36058a322268537db84700c666d64c51cb8df0335fe411bd2db770ad80464a5f9a703b1ee62490686cf7f2a2f331f35d61f4ccdc0188a123654a4bddd01d72689d36117cc1846393f319918e57655e61b7f476de9aff5385911db0884bff292f10092af1afa8b80c74ae9ea8b128ed3e8378ac4c607d3b3594a0c4a37bf14e091f07c5f255968e867920fbd2af551d1f57c7d182d = 1 then n else (if Nat.gcd n 0x6ab773d4e0c91d61fb5e923003e83afd08e7abe32f0bcc2d1847a55ace27cb9c9e3c253dfabf0d401773b129199dae951a788b2474e9374afc9c9dfa724a581a76e24d1dfe21a5654e4bd477f3fc64a5804fe7d2ad != 1 then (if Nat.gcd n 0x129a58002b8ff52dc25b7cd17be3dbfa268fb63f10e89a2cc06ae0df2d5b15a80df3919d141 != 1 then (if Nat.gcd n 0x404b1388841c66fce98adf253f35b355 != 1 then (if Nat.gcd n 0xe3791ca76a32b9 != 1 then (if Nat.gcd n 0x65e88f != 1 then (if Nat.gcd n 0x143 != 1 then (if Nat.gcd n 0x11 != 1 then 17 else 19) else (if Nat.gcd n 0x17 != 1 then 23 else (if Nat.gcd n 0x1d != 1 then 29 else 31))) else (if Nat.gcd n 0xfecf != 1 then (if Nat.gcd n 0x25 != 1 then 37 else (if Nat.gcd n 0x29 != 1 then 41 else 43)) else (if Nat.gcd n 0x2f != 1 then 47 else (if Nat.gcd n 0x35 != 1 then 53 else 59)))) else (if Nat.gcd n 0x63bed507 != 1 then (if Nat.gcd n 0xff7 != 1 then (if Nat.gcd n 0x3d != 1 then 61 else 67) else (if Nat.gcd n 0x47 != 1 then 71 else (if Nat.gcd n 0x49 != 1 then 73 else 79))) else (if Nat.gcd n 0xaeefb != 1 then (if Nat.gcd n 0x53 != 1 then 83 else (if Nat.gcd n 0x59 != 1 then 89 else 97)) else (if Nat.gcd n 0x65 != 1 then 101 else (if Nat.gcd n 0x67 != 1 then 103 else 107))))) else (if Nat.gcd n 0x4f748b0ee77ed05306d1 != 1 then (if Nat.gcd n 0x689538671 != 1 then (if Nat.gcd n 0x301d != 1 then (if Nat.gcd n 0x6d != 1 then 109 else 113) else (if Nat.gcd n 0x7f != 1 then 127 else (if Nat.gcd n 0x83 != 1 then 131 else 137))) else (if Nat.gcd n 0x2fb841 != 1 then (if Nat.gcd n 0x8b != 1 then 139 else (if Nat.gcd n 0x95 != 1 then 149 else 151)) else (if Nat.gcd n 0x9d != 1 then 157 else (if Nat.gcd n 0xa3 != 1 then 163 else 167)))) else (if Nat.gcd n 0x2505159dd491 != 1 then (if Nat.gcd n 0x5586a3 != 1 then (if Nat.gcd n 0xad != 1 then 173 else (if Nat.gcd n 0xb3 != 1 then 179 else 181)) else (if Nat.gcd n 0xbf != 1 then 191 else (if Nat.gcd n 0xc1 != 1 then 193 else 197))) else (if Nat.gcd n 0x8ee05b != 1 then (if Nat.gcd n 0xc7 != 1 then 199 else (if Nat.gcd n 0xd3 != 1 then 211 else 223)) else (if Nat.gcd n 0xe3 != 1 then 227 else (if Nat.gcd n 0xe5 != 1 then 229 else 233)))))) else (if Nat.gcd n 0x1c91ec2f4c26215fd0a799722aa01ec1416e67159ed9af != 1 then (if Nat.gcd n 0x17c4fc695247616a3f4e573 != 1 then (if Nat.gcd n 0xe384dd5e23 != 1 then (if Nat.gcd n 0xe0ff != 1 then (if Nat.gcd n 0xef != 1 then 239 else 241) else (if Nat.gcd n 0xfb != 1 then 251 else (if Nat.gcd n 0x101 != 1 then 257 else 263))) else (if Nat.gcd n 0x1341eff != 1 then (if Nat.gcd n 0x10d != 1 then 269 else (if Nat.gcd n 0x10f != 1 then 271 else 277)) else (if Nat.gcd n 0x119 != 1 then 281 else (if Nat.gcd n 0x11b != 1 then 283 else 293)))) else (if Nat.gcd n 0x2da147fe0d3 != 1 then (if Nat.gcd n 0x174f5 != 1 then (if Nat.gcd n 0x133 != 1 then 307 else 311) else (if Nat.gcd n 0x139 != 1 then 313 else (if Nat.gcd n 0x13d != 1 then 317 else 331))) else (if Nat.gcd n 0x26ebcbf != 1 then (if Nat.gcd n 0x151 != 1 then 337 else (if Nat.gcd n 0x15b != 1 then 347 else 349)) else (if Nat.gcd n 0x161 != 1 then 353 else (if Nat.gcd n 0x167 != 1 then 359 else 367))))) else (if Nat.gcd n 0x91df9acab83c34b6fdbbf061 != 1 then (if Nat.gcd n 0x79ad35eaf89 != 1 then (if Nat.gcd n 0x22837 != 1 then (if Nat.gcd n 0x175 != 1 then 373 else 379) else (if Nat.gcd n 0x17f != 1 then 383 else (if Nat.gcd n 0x185 != 1 then 389 else 397))) else (if Nat.gcd n 0x418949b != 1 then (if Nat.gcd n 0x191 != 1 then 401 else (if Nat.gcd n 0x199 != 1 then 409 else 419)) else (if Nat.gcd n 0x1a5 != 1 then 421 else (if Nat.gcd n 0x1af != 1 then 431 else 433)))) else (if Nat.gcd n 0x1e42a1927fce7f != 1 then (if Nat.gcd n 0x534666d != 1 then (if Nat.gcd n 0x1b7 != 1 then 439 else (if Nat.gcd n 0x1bb != 1 then 443 else 449)) else (if Nat.gcd n 0x1c9 != 1 then 457 else (if Nat.gcd n 0x1cd != 1 then 461 else 463))) else (if Nat.gcd n 0x67e44fb != 1 then (if Nat.gcd n 0x1d3 != 1 then 467 else (if Nat.gcd n 0x1df != 1 then 479 else 487)) else (if Nat.gcd n 0x1eb != 1 then 491 else (if Nat.gcd n 0x1f3 != 1 then 499 else 503))))))) else (if Nat.gcd n 0x1ceb05e4c26f8160ef14b724fde399d50a155ade121838527e585f8e38a10c7ca7753ea21e39998a8484f3372b056c4b863096f5ef != 1 then (if Nat.gcd n 0x47fd7018f9ee2b7301cdcc659b333ddd5dd68df49a247efa10b != 1 then (if Nat.gcd n 0x11e07160deb2f40062420baf87 != 1 then (if Nat.gcd n 0x255420942871 != 1 then (if Nat.gcd n 0x40be5 != 1 then (if Nat.gcd n 0x1fd != 1 then 509 else 521) else (if Nat.gcd n 0x20b != 1 then 523 else (if Nat.gcd n 0x21d != 1 then 541 else 547))) else (if Nat.gcd n 0xaa2acff != 1 then (if Nat.gcd n 0x22d != 1 then 557 else (if Nat.gcd n 0x233 != 1 then 563 else 569)) else (if Nat.gcd n 0x23b != 1 then 571 else (if Nat.gcd n 0x241 != 1 then 577 else 587)))) else (if Nat.gcd n 0x483e9d684ad5 != 1 then (if Nat.gcd n 0x56b87 != 1 then (if Nat.gcd n 0x251 != 1 then 593 else 599) else (if Nat.gcd n 0x259 != 1 then 601 else (if Nat.gcd n 0x25f != 1 then 607 else 613))) else (if Nat.gcd n 0xe5d4485 != 1 then (if Nat.gcd n 0x269 != 1 then 617 else (if Nat.gcd n 0x26b != 1 then 619 else 631)) else (if Nat.gcd n 0x281 != 1 then 641 else (if Nat.gcd n 0x283 != 1 then 643 else 647))))) else (if Nat.gcd n 0xc8901778bf857346a67c98abb7 != 1 then (if Nat.gcd n 0x75dec461f00f != 1 then (if Nat.gcd n 0x690f7 != 1 then (if Nat.gcd n 0x28d != 1 then 653 else 659) else (if Nat.gcd n 0x295 != 1 then 661 else (if Nat.gcd n 0x2a1 != 1 then 673 else 677))) else (if Nat.gcd n 0x13b8340d != 1 then (if Nat.gcd n 0x2ab != 1 then 683 else (if Nat.gcd n 0x2b3 != 1 then 691 else 701)) else (if Nat.gcd n 0x2c5 != 1 then 709 else (if Nat.gcd n 0x2cf != 1 then 719 else 727)))) else (if Nat.gcd n 0x26a9c83b1da0183 != 1 then (if Nat.gcd n 0x17fd41e1 != 1 then (if Nat.gcd n 0x2dd != 1 then 733 else (if Nat.gcd n 0x2e3 != 1 then 739 else 743)) else (if Nat.gcd n 0x2ef != 1 then 751 else (if Nat.gcd n 0x2f5 != 1 then 757 else 761))) else (if Nat.gcd n 0x1be2655f != 1 then (if Nat.gcd n 0x301 != 1 then 769 else (if Nat.gcd n 0x305 != 1 then 773 else 787)) else (if Nat.gcd n 0x31d != 1 then 797 else (if Nat.gcd n 0x329 != 1 then 809 else 811)))))) else (if Nat.gcd n 0x27de70581d76c11a6805839ff571556d355468293cba55421bf70f14b != 1 then (if Nat.gcd n 0x805f914875686d3aa08ead1974f != 1 then (if Nat.gcd n 0x1617af25e97db != 1 then (if Nat.gcd n 0xa4f63 != 1 then (if Nat.gcd n 0x335 != 1 then 821 else 823) else (if Nat.gcd n 0x33b != 1 then 827 else (if Nat.gcd n 0x33d != 1 then 829 else 839))) else (if Nat.gcd n 0x256db61f != 1 then (if Nat.gcd n 0x355 != 1 then 853 else (if Nat.gcd n 0x359 != 1 then 857 else 859)) else (if Nat.gcd n 0x35f != 1 then 863 else (if Nat.gcd n 0x36d != 1 then 877 else 881)))) else (if Nat.gcd n 0x7aaea27de49124f != 1 then (if Nat.gcd n 0x2a578f87 != 1 then (if Nat.gcd n 0x373 != 1 then 883 else (if Nat.gcd n 0x377 != 1 then 887 else 907)) else (if Nat.gcd n 0x38f != 1 then 911 else (if Nat.gcd n 0x397 != 1 then 919 else 929))) else (if Nat.gcd n 0x31c4e00f != 1 then (if Nat.gcd n 0x3a9 != 1 then 937 else (if Nat.gcd n 0x3ad != 1 then 941 else 947)) else (if Nat.gcd n 0x3b9 != 1 then 953 else (if Nat.gcd n 0x3c7 != 1 then 967 else 971))))) else (if Nat.gcd n 0x370d4a30dc7c6a96bdf65cae84ef != 1 then (if Nat.gcd n 0x366c79245c90d != 1 then (if Nat.gcd n 0xea787 != 1 then (if Nat.gcd n 0x3d1 != 1 then 977 else 983) else (if Nat.gcd n 0x3df != 1 then 991 else (if Nat.gcd n 0x3e5 != 1 then 997 else 1009))) else (if Nat.gcd n 0x3ed19b5b != 1 then (if Nat.gcd n 0x3f5 != 1 then 1013 else (if Nat.gcd n 0x3fb != 1 then 1019 else 1021)) else (if Nat.gcd n 0x407 != 1 then 1031 else (if Nat.gcd n 0x409 != 1 then 1033 else 1039)))) else (if Nat.gcd n 0x140d45bb525c35eb != 1 then (if Nat.gcd n 0x45b8fd8f != 1 then (if Nat.gcd n 0x419 != 1 then 1049 else (if Nat.gcd n 0x41b != 1 then 1051 else 1061)) else (if Nat.gcd n 0x427 != 1 then 1063 else (if Nat.gcd n 0x42d != 1 then 1069 else 1087))) else (if Nat.gcd n 0x4df88247 != 1 then (if Nat.gcd n 0x443 != 1 then 1091 else (if Nat.gcd n 0x445 != 1 then 1093 else 1097)) else (if Nat.gcd n 0x44f != 1 then 1103 else (if Nat.gcd n 0x455 != 1 then 1109 else 1117))))))))

def strip : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _ => (0,0)
  | fuel+1, n, p, v =>
    if n % p = 0 then strip fuel (n/p) p (v+1) else (n,v)

def factorGcd : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, n, acc =>
    if n=1 then acc else
    let p := smallFactor n
    if p=n then 3*acc else
    let w := strip 24 (n/p) p 1
    factorGcd fuel w.1 (acc*(2*w.2+1))

def firstAvailable (normal : Bool) (d : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, front, bits =>
    let z := if normal then (3*front-1)/2 else 3*front
    if bits % 2 = 0 && Nat.gcd d z == 1 then z
    else firstAvailable normal d fuel (front+1) (bits/2)

def insertFront (front bits newValue : Nat) : Nat × Nat :=
  let marked := bits ||| (1 <<< (newValue-front))
  let shift := Nat.log2 (marked ^^^ (marked+1))
  (front+shift, marked >>> shift)

def step (s : State) : Option State := do
  let d := factorGcd 24 s.root 1
  let normal := firstAvailable true d 600 s.normalFront s.normalBits
  if d=0 || normal=0 then none else
  let z ← if d%3=0 then some normal else do
    let third := firstAvailable false d 600 s.thirdFront s.thirdBits
    if third=0 then none else some (min normal third)
  let v := 2*z
  let t := Nat.sqrt v
  let square := t*t==v
  let u := if square then s.oddRoot else s.oddRoot+2
  let r := if square then t else u
  if z%3=0 then
    let b := insertFront s.thirdFront s.thirdBits (z/3)
    some ⟨u,r,s.normalFront,s.normalBits,b.1,b.2⟩
  else
    let b := insertFront s.normalFront s.normalBits (z-z/3)
    some ⟨u,r,b.1,b.2,s.thirdFront,s.thirdBits⟩

def run : Nat → State → Option State
  | 0, s => some s
  | k+1, s => match step s with
    | none => none
    | some t => run k t

end A355269

/- Weights -/
namespace A355269

def factorWeight (weight : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, n, acc =>
    if n=1 then acc else
    let p := smallFactor n
    if p=n then (weight+1)*acc else
    let w := strip 24 (n/p) p 1
    factorWeight weight fuel w.1 (acc*(weight*w.2+1))

theorem factorGcd_eq (k n acc : Nat) :
    factorGcd k n acc = factorWeight 2 k n acc := by
  induction k generalizing n acc with
  | zero => rfl
  | succ k ih => simp [factorGcd,factorWeight,ih]

end A355269

/- TreeBase -/
namespace A355269

inductive FactorTree
  | leaf (p : Nat)
  | pair (v : Nat) (left right : FactorTree)

def FactorTree.den : FactorTree → Nat
  | .leaf p | .pair p .. => p

def FactorTree.valid : FactorTree → Bool
  | .leaf p => decide (Nat.Prime p)
  | .pair v l r => (v == l.den*r.den) && l.valid && r.valid

def FactorTree.pick (t : FactorTree) (n : Nat) : Nat :=
  match t with
  | .leaf p => p
  | .pair _ l r => if Nat.gcd n l.den != 1 then l.pick n else r.pick n

theorem FactorTree.pick_spec (t : FactorTree) (n : Nat) (hv : t.valid = true)
    (h : ¬n.Coprime t.den) : (t.pick n).Prime ∧ t.pick n ∣ n := by
  induction t with
  | leaf p =>
    have hp : p.Prime := of_decide_eq_true hv
    exact ⟨hp, by by_contra hd; exact h (hp.coprime_iff_not_dvd.mpr hd).symm⟩
  | pair v l r il ir =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
    change ¬n.Coprime v at h
    rw [hv.1.1,Nat.coprime_mul_iff_right] at h
    simp only [pick]
    split
    next hn => exact il hv.1.2 (by simpa [Nat.coprime_iff_gcd_eq_one] using hn)
    next hn => exact ir hv.2 (fun hc => h ⟨by simpa [Nat.coprime_iff_gcd_eq_one] using hn,hc⟩)

end A355269

/- PrimeTreeData -/
namespace A355269
def trialTree : FactorTree := (.pair 0xc8ce0e2635e9d6900c39bcff53a0b91a49f291aa80f6e276bddb0e9e84277e3f5af3ffe908f95f81ecf4d75019af36058a322268537db84700c666d64c51cb8df0335fe411bd2db770ad80464a5f9a703b1ee62490686cf7f2a2f331f35d61f4ccdc0188a123654a4bddd01d72689d36117cc1846393f319918e57655e61b7f476de9aff5385911db0884bff292f10092af1afa8b80c74ae9ea8b128ed3e8378ac4c607d3b3594a0c4a37bf14e091f07c5f255968e867920fbd2af551d1f57c7d182d (.pair 0x6ab773d4e0c91d61fb5e923003e83afd08e7abe32f0bcc2d1847a55ace27cb9c9e3c253dfabf0d401773b129199dae951a788b2474e9374afc9c9dfa724a581a76e24d1dfe21a5654e4bd477f3fc64a5804fe7d2ad (.pair 0x129a58002b8ff52dc25b7cd17be3dbfa268fb63f10e89a2cc06ae0df2d5b15a80df3919d141 (.pair 0x404b1388841c66fce98adf253f35b355 (.pair 0xe3791ca76a32b9 (.pair 0x65e88f (.pair 0x143 (.leaf 17) (.leaf 19)) (.pair 0x50c5 (.leaf 23) (.pair 0x383 (.leaf 29) (.leaf 31)))) (.pair 0x23b6d0437 (.pair 0xfecf (.leaf 37) (.pair 0x6e3 (.leaf 41) (.leaf 43))) (.pair 0x23e19 (.leaf 47) (.pair 0xc37 (.leaf 53) (.leaf 59))))) (.pair 0x485b2c5de43e46e77d (.pair 0x63bed507 (.pair 0xff7 (.leaf 61) (.leaf 67)) (.pair 0x63f71 (.leaf 71) (.pair 0x1687 (.leaf 73) (.leaf 79)))) (.pair 0xb9b457e25b (.pair 0xaeefb (.leaf 83) (.pair 0x21b9 (.leaf 89) (.leaf 97))) (.pair 0x10fc21 (.leaf 101) (.pair 0x2b0d (.leaf 103) (.leaf 107)))))) (.pair 0x4a127bbc30ccd7c93308e020c1950bad110ef61be3d (.pair 0x4f748b0ee77ed05306d1 (.pair 0x689538671 (.pair 0x301d (.leaf 109) (.leaf 113)) (.pair 0x22c765 (.leaf 127) (.pair 0x461b (.leaf 131) (.leaf 137)))) (.pair 0xc27df857661 (.pair 0x2fb841 (.leaf 139) (.pair 0x57e3 (.leaf 149) (.leaf 151))) (.pair 0x413621 (.leaf 157) (.pair 0x6a55 (.leaf 163) (.leaf 167))))) (.pair 0xeea7f978100656605e2b3ad (.pair 0x2505159dd491 (.pair 0x5586a3 (.leaf 173) (.pair 0x7e8f (.leaf 179) (.leaf 181))) (.pair 0x6ecf3b (.leaf 191) (.pair 0x9485 (.leaf 193) (.leaf 197)))) (.pair 0x6725b4e64b5d (.pair 0x8ee05b (.leaf 199) (.pair 0xb7cd (.leaf 211) (.leaf 223))) (.pair 0xb8d0a7 (.leaf 227) (.pair 0xd06d (.leaf 229) (.leaf 233))))))) (.pair 0x5bc8ef210534f0333af65d67e30379b977d0929719bf4754265054647877b8356bd19434d66e3575554369f0c5413a6d (.pair 0x1c91ec2f4c26215fd0a799722aa01ec1416e67159ed9af (.pair 0x17c4fc695247616a3f4e573 (.pair 0xe384dd5e23 (.pair 0xe0ff (.leaf 239) (.leaf 241)) (.pair 0x102dedd (.leaf 251) (.pair 0x10807 (.leaf 257) (.leaf 263)))) (.pair 0x1abeb5831c871 (.pair 0x1341eff (.leaf 269) (.pair 0x1253b (.leaf 271) (.leaf 277))) (.pair 0x163888f (.leaf 281) (.pair 0x143e7 (.leaf 283) (.leaf 293))))) (.pair 0x133b3c9f5f921d0507000bd5 (.pair 0x2da147fe0d3 (.pair 0x174f5 (.leaf 307) (.leaf 311)) (.pair 0x1f521a7 (.leaf 313) (.pair 0x199df (.leaf 317) (.leaf 331)))) (.pair 0x6be50caf337b7 (.pair 0x26ebcbf (.leaf 337) (.pair 0x1d90f (.leaf 347) (.leaf 349))) (.pair 0x2c5ab09 (.leaf 353) (.pair 0x202a9 (.leaf 359) (.leaf 367)))))) (.pair 0x3366efb5eeaf4a726f7f3e8d533f82c4f01179211ab55f560a3 (.pair 0x91df9acab83c34b6fdbbf061 (.pair 0x79ad35eaf89 (.pair 0x22837 (.leaf 373) (.leaf 379)) (.pair 0x386863f (.leaf 383) (.pair 0x25b41 (.leaf 389) (.leaf 397)))) (.pair 0x132e89e9376c19 (.pair 0x418949b (.leaf 401) (.pair 0x29d6b (.leaf 409) (.leaf 419))) (.pair 0x4aedb5b (.leaf 421) (.pair 0x2d8ff (.leaf 431) (.leaf 433))))) (.pair 0x5a353827d7e49aa3c7f5011bf83 (.pair 0x1e42a1927fce7f (.pair 0x534666d (.leaf 439) (.pair 0x308fb (.leaf 443) (.leaf 449))) (.pair 0x5d0651b (.leaf 457) (.pair 0x341c3 (.leaf 461) (.leaf 463)))) (.pair 0x2fb272597f54fd (.pair 0x67e44fb (.leaf 467) (.pair 0x38f39 (.leaf 479) (.leaf 487))) (.pair 0x7587c67 (.leaf 491) (.pair 0x3d475 (.leaf 499) (.leaf 503)))))))) (.pair 0x1e1b4cac263760e279761f88bfdd9093e3620e7921f6c95019ef1d0864c0937f95fbaa1c0c585c13834bae00be5b9ca3b1c9f7ff59f27528adf0eea2db2c1a9a2bfb67291385460946a0e4ca0231681ce9617ae2614ea3c72c39fcb6d0e9bc721a19bcde58ec3c89b82b2f688b81 (.pair 0x1ceb05e4c26f8160ef14b724fde399d50a155ade121838527e585f8e38a10c7ca7753ea21e39998a8484f3372b056c4b863096f5ef (.pair 0x47fd7018f9ee2b7301cdcc659b333ddd5dd68df49a247efa10b (.pair 0x11e07160deb2f40062420baf87 (.pair 0x255420942871 (.pair 0x40be5 (.leaf 509) (.leaf 521)) (.pair 0x939999d (.leaf 523) (.pair 0x483f7 (.leaf 541) (.leaf 547)))) (.pair 0x7a994883349377 (.pair 0xaa2acff (.leaf 557) (.pair 0x4e35b (.leaf 563) (.leaf 569))) (.pair 0xb870189 (.leaf 571) (.pair 0x52b0b (.leaf 577) (.leaf 587))))) (.pair 0x406eaf02d7b8127a6cc98d7b5d (.pair 0x483e9d684ad5 (.pair 0x56b87 (.leaf 593) (.leaf 599)) (.pair 0xd5445c3 (.leaf 601) (.pair 0x5ad7b (.leaf 607) (.leaf 613)))) (.pair 0xe451352ebca269 (.pair 0xe5d4485 (.leaf 617) (.pair 0x5f5bd (.leaf 619) (.leaf 631))) (.pair 0xfe50d95 (.leaf 641) (.pair 0x65915 (.leaf 643) (.leaf 647)))))) (.pair 0x66d584dbfa932d0acc7c2a9235d025e0911769c9829f80eae5d552d (.pair 0xc8901778bf857346a67c98abb7 (.pair 0x75dec461f00f (.pair 0x690f7 (.leaf 653) (.leaf 659)) (.pair 0x11f36ba9 (.leaf 661) (.pair 0x6f3c5 (.leaf 673) (.leaf 677)))) (.pair 0x1b399405df9e1d9 (.pair 0x13b8340d (.leaf 683) (.pair 0x76427 (.leaf 691) (.leaf 701))) (.pair 0x1616f5fd (.leaf 709) (.pair 0x7f9d9 (.leaf 719) (.leaf 727))))) (.pair 0x8342192519f04a2da69675c044e3b (.pair 0x26a9c83b1da0183 (.pair 0x17fd41e1 (.leaf 733) (.pair 0x860d5 (.leaf 739) (.leaf 743))) (.pair 0x19c977e3 (.leaf 751) (.pair 0x8ca4d (.leaf 757) (.leaf 761)))) (.pair 0x36518f1ed35fae9 (.pair 0x1be2655f (.leaf 769) (.pair 0x9485f (.leaf 773) (.leaf 787))) (.pair 0x1f2afcb7 (.leaf 797) (.pair 0xa02e3 (.leaf 809) (.leaf 811))))))) (.pair 0x10a85a34d72271600d2e66862f14f42697f4569d1e66463d607df4ac3c34477f3f8371b586a24bb637c95b6bd7df423f7560e566bdb07b0858f (.pair 0x27de70581d76c11a6805839ff571556d355468293cba55421bf70f14b (.pair 0x805f914875686d3aa08ead1974f (.pair 0x1617af25e97db (.pair 0xa4f63 (.leaf 821) (.leaf 823)) (.pair 0x2248eb29 (.leaf 827) (.pair 0xa9ceb (.leaf 829) (.leaf 839)))) (.pair 0x5cf8b00af78429d (.pair 0x256db61f (.leaf 853) (.pair 0xb3ba3 (.leaf 857) (.leaf 859))) (.pair 0x27be57c3 (.leaf 863) (.pair 0xbca1d (.leaf 877) (.leaf 881))))) (.pair 0x4f8184524c2c10e41143a135300745 (.pair 0x7aaea27de49124f (.pair 0x2a578f87 (.leaf 883) (.pair 0xc469d (.leaf 887) (.leaf 907))) (.pair 0x2e5bc8f9 (.leaf 911) (.pair 0xd06f7 (.leaf 919) (.leaf 929)))) (.pair 0xa5e789be0bdcc2b (.pair 0x31c4e00f (.leaf 937) (.pair 0xd98f7 (.leaf 941) (.leaf 947))) (.pair 0x3555f625 (.leaf 953) (.pair 0xe53cd (.leaf 967) (.leaf 971)))))) (.pair 0x6af598df3aaa225a0f938180585901efd95add728543ffde043042964d (.pair 0x370d4a30dc7c6a96bdf65cae84ef (.pair 0x366c79245c90d (.pair 0xea787 (.leaf 977) (.leaf 983)) (.pair 0x3b6bc7cb (.leaf 991) (.pair 0xf5995 (.leaf 997) (.leaf 1009)))) (.pair 0x102f4743ff914eeb (.pair 0x3ed19b5b (.leaf 1013) (.pair 0xfe00f (.leaf 1019) (.leaf 1021))) (.pair 0x41f4bfb1 (.leaf 1031) (.pair 0x106087 (.leaf 1033) (.leaf 1039))))) (.pair 0x1f160b4ad00a9581484379d9bf47083 (.pair 0x140d45bb525c35eb (.pair 0x45b8fd8f (.leaf 1049) (.pair 0x1103e7 (.leaf 1051) (.leaf 1061))) (.pair 0x499fcbe5 (.leaf 1063) (.pair 0x11bb13 (.leaf 1069) (.leaf 1087)))) (.pair 0x18cdf977900c91c9 (.pair 0x4df88247 (.leaf 1091) (.pair 0x124bad (.leaf 1093) (.leaf 1097))) (.pair 0x5170c36f (.leaf 1103) (.pair 0x12e6e1 (.leaf 1109) (.leaf 1117)))))))))
private theorem good_leaf {p : Nat} (h : p.Prime) : (FactorTree.leaf p).valid=true :=
  decide_eq_true h
private theorem good_pair {p : Nat} {l r : FactorTree} (hp : p=l.den*r.den)
    (hl : l.valid=true) (hr : r.valid=true) : (FactorTree.pair p l r).valid=true := by simp [FactorTree.valid,hp,hl,hr]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trialTree_valid : trialTree.valid = true :=
  (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 17) (by norm_num)) (good_leaf (p := 19) (by norm_num))) (good_pair rfl (good_leaf (p := 23) (by norm_num)) (good_pair rfl (good_leaf (p := 29) (by norm_num)) (good_leaf (p := 31) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 37) (by norm_num)) (good_pair rfl (good_leaf (p := 41) (by norm_num)) (good_leaf (p := 43) (by norm_num)))) (good_pair rfl (good_leaf (p := 47) (by norm_num)) (good_pair rfl (good_leaf (p := 53) (by norm_num)) (good_leaf (p := 59) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 61) (by norm_num)) (good_leaf (p := 67) (by norm_num))) (good_pair rfl (good_leaf (p := 71) (by norm_num)) (good_pair rfl (good_leaf (p := 73) (by norm_num)) (good_leaf (p := 79) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 83) (by norm_num)) (good_pair rfl (good_leaf (p := 89) (by norm_num)) (good_leaf (p := 97) (by norm_num)))) (good_pair rfl (good_leaf (p := 101) (by norm_num)) (good_pair rfl (good_leaf (p := 103) (by norm_num)) (good_leaf (p := 107) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 109) (by norm_num)) (good_leaf (p := 113) (by norm_num))) (good_pair rfl (good_leaf (p := 127) (by norm_num)) (good_pair rfl (good_leaf (p := 131) (by norm_num)) (good_leaf (p := 137) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 139) (by norm_num)) (good_pair rfl (good_leaf (p := 149) (by norm_num)) (good_leaf (p := 151) (by norm_num)))) (good_pair rfl (good_leaf (p := 157) (by norm_num)) (good_pair rfl (good_leaf (p := 163) (by norm_num)) (good_leaf (p := 167) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 173) (by norm_num)) (good_pair rfl (good_leaf (p := 179) (by norm_num)) (good_leaf (p := 181) (by norm_num)))) (good_pair rfl (good_leaf (p := 191) (by norm_num)) (good_pair rfl (good_leaf (p := 193) (by norm_num)) (good_leaf (p := 197) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 199) (by norm_num)) (good_pair rfl (good_leaf (p := 211) (by norm_num)) (good_leaf (p := 223) (by norm_num)))) (good_pair rfl (good_leaf (p := 227) (by norm_num)) (good_pair rfl (good_leaf (p := 229) (by norm_num)) (good_leaf (p := 233) (by norm_num)))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 239) (by norm_num)) (good_leaf (p := 241) (by norm_num))) (good_pair rfl (good_leaf (p := 251) (by norm_num)) (good_pair rfl (good_leaf (p := 257) (by norm_num)) (good_leaf (p := 263) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 269) (by norm_num)) (good_pair rfl (good_leaf (p := 271) (by norm_num)) (good_leaf (p := 277) (by norm_num)))) (good_pair rfl (good_leaf (p := 281) (by norm_num)) (good_pair rfl (good_leaf (p := 283) (by norm_num)) (good_leaf (p := 293) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 307) (by norm_num)) (good_leaf (p := 311) (by norm_num))) (good_pair rfl (good_leaf (p := 313) (by norm_num)) (good_pair rfl (good_leaf (p := 317) (by norm_num)) (good_leaf (p := 331) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 337) (by norm_num)) (good_pair rfl (good_leaf (p := 347) (by norm_num)) (good_leaf (p := 349) (by norm_num)))) (good_pair rfl (good_leaf (p := 353) (by norm_num)) (good_pair rfl (good_leaf (p := 359) (by norm_num)) (good_leaf (p := 367) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 373) (by norm_num)) (good_leaf (p := 379) (by norm_num))) (good_pair rfl (good_leaf (p := 383) (by norm_num)) (good_pair rfl (good_leaf (p := 389) (by norm_num)) (good_leaf (p := 397) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 401) (by norm_num)) (good_pair rfl (good_leaf (p := 409) (by norm_num)) (good_leaf (p := 419) (by norm_num)))) (good_pair rfl (good_leaf (p := 421) (by norm_num)) (good_pair rfl (good_leaf (p := 431) (by norm_num)) (good_leaf (p := 433) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 439) (by norm_num)) (good_pair rfl (good_leaf (p := 443) (by norm_num)) (good_leaf (p := 449) (by norm_num)))) (good_pair rfl (good_leaf (p := 457) (by norm_num)) (good_pair rfl (good_leaf (p := 461) (by norm_num)) (good_leaf (p := 463) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 467) (by norm_num)) (good_pair rfl (good_leaf (p := 479) (by norm_num)) (good_leaf (p := 487) (by norm_num)))) (good_pair rfl (good_leaf (p := 491) (by norm_num)) (good_pair rfl (good_leaf (p := 499) (by norm_num)) (good_leaf (p := 503) (by norm_num))))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 509) (by norm_num)) (good_leaf (p := 521) (by norm_num))) (good_pair rfl (good_leaf (p := 523) (by norm_num)) (good_pair rfl (good_leaf (p := 541) (by norm_num)) (good_leaf (p := 547) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 557) (by norm_num)) (good_pair rfl (good_leaf (p := 563) (by norm_num)) (good_leaf (p := 569) (by norm_num)))) (good_pair rfl (good_leaf (p := 571) (by norm_num)) (good_pair rfl (good_leaf (p := 577) (by norm_num)) (good_leaf (p := 587) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 593) (by norm_num)) (good_leaf (p := 599) (by norm_num))) (good_pair rfl (good_leaf (p := 601) (by norm_num)) (good_pair rfl (good_leaf (p := 607) (by norm_num)) (good_leaf (p := 613) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 617) (by norm_num)) (good_pair rfl (good_leaf (p := 619) (by norm_num)) (good_leaf (p := 631) (by norm_num)))) (good_pair rfl (good_leaf (p := 641) (by norm_num)) (good_pair rfl (good_leaf (p := 643) (by norm_num)) (good_leaf (p := 647) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 653) (by norm_num)) (good_leaf (p := 659) (by norm_num))) (good_pair rfl (good_leaf (p := 661) (by norm_num)) (good_pair rfl (good_leaf (p := 673) (by norm_num)) (good_leaf (p := 677) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 683) (by norm_num)) (good_pair rfl (good_leaf (p := 691) (by norm_num)) (good_leaf (p := 701) (by norm_num)))) (good_pair rfl (good_leaf (p := 709) (by norm_num)) (good_pair rfl (good_leaf (p := 719) (by norm_num)) (good_leaf (p := 727) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 733) (by norm_num)) (good_pair rfl (good_leaf (p := 739) (by norm_num)) (good_leaf (p := 743) (by norm_num)))) (good_pair rfl (good_leaf (p := 751) (by norm_num)) (good_pair rfl (good_leaf (p := 757) (by norm_num)) (good_leaf (p := 761) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 769) (by norm_num)) (good_pair rfl (good_leaf (p := 773) (by norm_num)) (good_leaf (p := 787) (by norm_num)))) (good_pair rfl (good_leaf (p := 797) (by norm_num)) (good_pair rfl (good_leaf (p := 809) (by norm_num)) (good_leaf (p := 811) (by norm_num)))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 821) (by norm_num)) (good_leaf (p := 823) (by norm_num))) (good_pair rfl (good_leaf (p := 827) (by norm_num)) (good_pair rfl (good_leaf (p := 829) (by norm_num)) (good_leaf (p := 839) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 853) (by norm_num)) (good_pair rfl (good_leaf (p := 857) (by norm_num)) (good_leaf (p := 859) (by norm_num)))) (good_pair rfl (good_leaf (p := 863) (by norm_num)) (good_pair rfl (good_leaf (p := 877) (by norm_num)) (good_leaf (p := 881) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 883) (by norm_num)) (good_pair rfl (good_leaf (p := 887) (by norm_num)) (good_leaf (p := 907) (by norm_num)))) (good_pair rfl (good_leaf (p := 911) (by norm_num)) (good_pair rfl (good_leaf (p := 919) (by norm_num)) (good_leaf (p := 929) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 937) (by norm_num)) (good_pair rfl (good_leaf (p := 941) (by norm_num)) (good_leaf (p := 947) (by norm_num)))) (good_pair rfl (good_leaf (p := 953) (by norm_num)) (good_pair rfl (good_leaf (p := 967) (by norm_num)) (good_leaf (p := 971) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 977) (by norm_num)) (good_leaf (p := 983) (by norm_num))) (good_pair rfl (good_leaf (p := 991) (by norm_num)) (good_pair rfl (good_leaf (p := 997) (by norm_num)) (good_leaf (p := 1009) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 1013) (by norm_num)) (good_pair rfl (good_leaf (p := 1019) (by norm_num)) (good_leaf (p := 1021) (by norm_num)))) (good_pair rfl (good_leaf (p := 1031) (by norm_num)) (good_pair rfl (good_leaf (p := 1033) (by norm_num)) (good_leaf (p := 1039) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 1049) (by norm_num)) (good_pair rfl (good_leaf (p := 1051) (by norm_num)) (good_leaf (p := 1061) (by norm_num)))) (good_pair rfl (good_leaf (p := 1063) (by norm_num)) (good_pair rfl (good_leaf (p := 1069) (by norm_num)) (good_leaf (p := 1087) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 1091) (by norm_num)) (good_pair rfl (good_leaf (p := 1093) (by norm_num)) (good_leaf (p := 1097) (by norm_num)))) (good_pair rfl (good_leaf (p := 1103) (by norm_num)) (good_pair rfl (good_leaf (p := 1109) (by norm_num)) (good_leaf (p := 1117) (by norm_num))))))))))
def trialDen : Nat := 0xc8ce0e2635e9d6900c39bcff53a0b91a49f291aa80f6e276bddb0e9e84277e3f5af3ffe908f95f81ecf4d75019af36058a322268537db84700c666d64c51cb8df0335fe411bd2db770ad80464a5f9a703b1ee62490686cf7f2a2f331f35d61f4ccdc0188a123654a4bddd01d72689d36117cc1846393f319918e57655e61b7f476de9aff5385911db0884bff292f10092af1afa8b80c74ae9ea8b128ed3e8378ac4c607d3b3594a0c4a37bf14e091f07c5f255968e867920fbd2af551d1f57c7d182d
theorem trialTree_den : trialTree.den = trialDen := rfl
theorem smallFactor_eq (n : Nat) : smallFactor n = if n%2 = 0 then 2 else if n%3 = 0 then 3 else if n%5 = 0 then 5 else if n%7 = 0 then 7 else if n%11 = 0 then 11 else if n%13 = 0 then 13 else if Nat.gcd n trialDen = 1 then n else trialTree.pick n := by rfl

end A355269

/- PrimeCover -/
namespace A355269

private def covered (q : Nat) : Bool :=
  q ≤ 1 || q == 2 || q == 3 || q == 5 || q == 7 || q == 11 || q == 13 ||
    trialDen % q == 0 ||
    (List.range 35).any (fun k => 2 ≤ k && k < q && q%k == 0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem all_covered : (List.range 1122).all covered = true := by decide +kernel

theorem trial_covers : ∀ q ∈ Finset.range 1122,
    q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 11 → q ≠ 13 → q ∣ trialDen := by
  intro q hq hp h2 h3 h5 h7 h11 h13
  have h := List.all_eq_true.mp all_covered q (List.mem_range.mpr (Finset.mem_range.mp hq))
  by_contra hn
  have hnd : trialDen%q ≠ 0 := fun hh => hn (Nat.dvd_of_mod_eq_zero hh)
  simp [covered,show ¬q≤1 from not_le.mpr hp.one_lt,h2,h3,h5,h7,h11,h13,hnd] at h
  obtain ⟨k,_,⟨h1,hk⟩,hdiv⟩ := h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdiv) with e | e <;> omega
end A355269

/- PrimeSound -/
namespace A355269
theorem smallFactor_spec (n : Nat) (hl : 1 < n) (hb : n ≤ 1255520) :
    (smallFactor n).Prime ∧ smallFactor n ∣ n := by
  rw [smallFactor_eq]
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h2
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h3
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h5
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h7
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h11
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h13
  split
  next hg =>
    refine ⟨?_,dvd_refl n⟩
    by_contra np
    let q := n.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hn : q ∣ n := Nat.minFac_dvd n
    have bound := Nat.minFac_sq_le_self (by omega : 0 < n) np
    change q ^ 2 ≤ n at bound
    have qle : q < 1122 := by
      by_contra! hn
      have hsq := Nat.pow_le_pow_left hn 2
      omega
    have modq := Nat.mod_eq_zero_of_dvd hn
    have hd : q ∣ trialDen := trial_covers q (Finset.mem_range.mpr qle) hq
      (fun eq => h2 (eq ▸ modq)) (fun eq => h3 (eq ▸ modq))
      (fun eq => h5 (eq ▸ modq)) (fun eq => h7 (eq ▸ modq))
      (fun eq => h11 (eq ▸ modq)) (fun eq => h13 (eq ▸ modq))
    have hd1 := Nat.dvd_gcd hn hd
    rw [hg] at hd1
    have := Nat.dvd_one.mp hd1
    exact hq.ne_one this
  next hg =>
    apply FactorTree.pick_spec trialTree n trialTree_valid
    simpa [Nat.coprime_iff_gcd_eq_one, trialTree_den] using hg
end A355269

/- CountGeneric -/
namespace A355269

private theorem strip_sound {n p v k x w : Nat} (_hp : 1 < p)
    (he : strip k n p v = (x,w)) (hx : x ≠ 0) :
    n*p^v = x*p^w ∧ ¬p ∣ x ∧ x ≤ n := by
  induction k generalizing n v with
  | zero =>
    have bad : 0=x := congrArg Prod.fst he
    exact False.elim (hx bad.symm)
  | succ k ih =>
    simp only [strip] at he
    split at he
    next hd =>
      obtain ⟨h,hn,hx'⟩ := ih he
      have hv : n/p*p = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)
      refine ⟨?_,hn,hx'.trans (Nat.div_le_self ..)⟩
      calc
        n*p^v = (n/p*p)*p^v := by rw [hv]
        _ = (n/p)*p^(v+1) := by ring
        _ = x*p^w := h
    next hd =>
      cases he
      exact ⟨rfl,fun h => hd (Nat.mod_eq_zero_of_dvd h),le_rfl⟩

private theorem factor_zero (weight k acc : Nat) : factorWeight weight k 0 acc = 0 := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    have z : smallFactor 0 = 2 := rfl
    have str : strip 24 (0/2) 2 1 = (0,0) := by decide +kernel
    change factorWeight weight k (strip 24 (0/2) 2 1).1 _ = 0
    rw [str]
    exact ih _

private theorem prime_power_card {p : Nat} (hp : p.Prime) (k : Nat) :
    (p^k).divisors.card = k+1 := by
  simp [Nat.divisors_prime_pow hp]

theorem factorWeight_sound_of_primes (sf : ∀ n : Nat, 1 < n → n ≤ 1255520 → (smallFactor n).Prime ∧ smallFactor n ∣ n) (weight k n acc : Nat) (hp : 0 < n) (hb : n ≤ 1255520)
    (hok : factorWeight weight k n acc ≠ 0) :
    factorWeight weight k n acc = acc * (n^weight).divisors.card := by
  induction k generalizing n acc with
  | zero => exact False.elim (hok rfl)
  | succ k ih =>
    by_cases ho : n=1
    · subst n; simp [factorWeight]
    have hsf := sf n (by omega) hb
    let p := smallFactor n
    have hpp : p.Prime := hsf.1
    have hpn : p ∣ n := hsf.2
    by_cases eq : p = n
    · have pr : n.Prime := eq ▸ hpp
      have card := prime_power_card pr weight
      change smallFactor n = n at eq
      simp [factorWeight,ho,eq,card,Nat.mul_comm]
    generalize hs : strip 24 (n/p) p 1 = w
    obtain ⟨x,v⟩ := w
    have hstep : factorWeight weight (k+1) n acc = factorWeight weight k x (acc*(weight*v+1)) := by
      change smallFactor n ≠ n at eq
      simp only [factorWeight, ho, ↓reduceIte, eq]
      change factorWeight weight k (strip 24 (n/p) p 1).1 (acc*(weight*(strip 24 (n/p) p 1).2+1)) = _
      rw [hs]
    rw [hstep] at hok ⊢
    have hx : x ≠ 0 := by
      intro hh
      subst x
      exact hok (factor_zero weight k _)
    obtain ⟨hval,hcop,hx'⟩ := strip_sound hpp.one_lt hs hx
    have fac : n = x*p^v := by simpa [Nat.div_mul_cancel hpn] using hval
    rw [ih x _ (by omega) ((hx'.trans (Nat.div_le_self ..)).trans hb) hok]
    have cop := (hpp.coprime_iff_not_dvd.mpr hcop).symm
    have cp : (x^weight).Coprime (p^(v*weight)) := (cop.pow_left weight).pow_right _
    rw [fac, mul_pow, ← pow_mul, cp.card_divisors_mul, prime_power_card hpp]
    ring
end A355269

/- CountSound -/
namespace A355269
theorem factorWeight_sound (weight k n acc : Nat) (hp : 0 < n) (hb : n ≤ 1255520)
    (hok : factorWeight weight k n acc ≠ 0) :
    factorWeight weight k n acc = acc * (n^weight).divisors.card :=
  factorWeight_sound_of_primes smallFactor_spec weight k n acc hp hb hok
end A355269

/- Recur -/
namespace A430.Check

structure Caps where
  c2 : Nat
  c3 : Nat
  c5 : Nat
  c7 : Nat
  c11 : Nat
  c13 : Nat
  c17 : Nat
  c19 : Nat
  deriving DecidableEq

structure State where
  ix : Nat
  last : Nat
  caps : Caps
  deriving DecidableEq

def primes : List Nat := [2,3,5,7,11,13,17,19]

def cap (c : Caps) : Nat → Nat
  | 2 => c.c2 | 3 => c.c3 | 5 => c.c5 | 7 => c.c7
  | 11 => c.c11 | 13 => c.c13 | 17 => c.c17 | 19 => c.c19
  | _ => 0

def replace (c : Caps) (k : Nat) : Nat → Caps
  | 2 => {c with c2 := k} | 3 => {c with c3 := k} | 5 => {c with c5 := k}
  | 7 => {c with c7 := k} | 11 => {c with c11 := k} | 13 => {c with c13 := k}
  | 17 => {c with c17 := k} | 19 => {c with c19 := k} | _ => c

def used (c : Caps) (z : Nat) : Bool :=
  z==1 || primes.any (fun p => z%p==0 && z ≤ p*cap c p)

def seek (c : Caps) (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, k => if used c (p*k) then seek c p fuel (k+1) else p*k

def choose (c : Caps) (d : Nat) : List Nat → Option (Nat × Nat)
  | [] => some (0,0)
  | p::ps => do
    let b ← choose c d ps
    if d%p != 0 then some b else
      let z := seek c p 20 (cap c p+1)
      if z=0 then none else if b.1=0 || z ≤ b.1 then some (z,p) else some b

def special (i : Nat) : Bool := i==1 || i==2 || i==9

def step (s : State) : Option State := do
  if s.last=0 || s.last>1255520 then none else
  let d := A355269.factorWeight 1 24 s.last 1
  if d=0 || 9699690^12 % d != 0 then none else
  let (z,p) ← choose s.caps d primes
  if z=0 || (z==s.ix+1) != special (s.ix+1) then none else
    some ⟨s.ix+1,z,replace s.caps (z/p) p⟩

def run : Nat → State → Option State
  | 0, s => some s
  | k+1, s => match step s with
    | none => none
    | some t => run k t

end A430.Check

/- Front430 -/
namespace A430.Check

theorem used_iff (c : Caps) (z : Nat) : used c z=true ↔
    z=1 ∨ ∃ p∈primes, p∣z ∧ z ≤ p*cap c p := by
  simp [used,Nat.dvd_iff_mod_eq_zero]

theorem prime_ok {p : Nat} (hp : p∈primes) : p.Prime := by
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem prime_coverage {q d : Nat} (qp : q.Prime) (qd : q∣d) (bd : d∣9699690^12) : q∈primes := by
  have div := qp.dvd_of_dvd_pow (qd.trans bd)
  have hprod : (9699690 : Nat) = 2*3*5*7*11*13*17*19 := by decide
  rw [hprod] at div
  simp only [qp.dvd_mul] at div
  have pd {r : Nat} (rp : r.Prime) (h : q∣r) : q=r := ((Nat.dvd_prime rp).mp h).resolve_left qp.ne_one
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false]
  rcases div with (((((((v|v)|v)|v)|v)|v)|v)|v) <;> first
    | exact Or.inl (pd (by decide) v)
    | exact Or.inr (Or.inl (pd (by decide) v))
    | exact Or.inr (Or.inr (Or.inl (pd (by decide) v)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (pd (by decide) v))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pd (by decide) v)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pd (by decide) v))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pd (by decide) v)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pd (by decide) v)))))))

theorem seek_bounds (c : Caps) (p fuel k : Nat) (ok : seek c p fuel k ≠ 0) :
    ∃ i, k ≤ i ∧ seek c p fuel k=p*i ∧ used c (p*i)=false ∧ ∀ j, k ≤ j → j < i → used c (p*j)=true := by
  induction fuel generalizing k with
  | zero => exact False.elim (ok rfl)
  | succ fuel ih =>
    cases h : used c (p*k)
    · exact ⟨k,le_rfl,by simp [seek,h],h,by omega⟩
    · simp only [seek,h,↓reduceIte] at ok ⊢
      obtain ⟨i,lo,eq,un,all⟩ := ih (k+1) ok
      refine ⟨i,by omega,eq,un,fun j lj hj => ?_⟩
      by_cases e : j=k
      · simpa [e] using h
      · exact all j (by omega) hj

theorem least_multiple (c : Caps) {p : Nat} (hp : p∈primes)
    (ok : seek c p 20 (cap c p+1) ≠ 0) : IsLeast {z : Nat | 0 < z ∧ used c z=false ∧ p∣z}
      (seek c p 20 (cap c p+1)) := by
  obtain ⟨i,lo,eq,un,all⟩ := seek_bounds c p 20 (cap c p+1) ok
  have pp := (prime_ok hp).pos
  rw [eq]
  refine ⟨⟨Nat.mul_pos pp (by omega),un,dvd_mul_right ..⟩,?_⟩
  rintro w ⟨_,fresh,⟨j,rfl⟩⟩
  apply Nat.mul_le_mul_left
  by_contra! hi
  by_cases low : j ≤ cap c p
  · have u := (used_iff c (p*j)).mpr (Or.inr ⟨p,hp,dvd_mul_right ..,Nat.mul_le_mul_left p low⟩)
    simp [u] at fresh
  · have u := all j (by omega) hi
    simp [u] at fresh

theorem cap_replace (c : Caps) {p q : Nat} (hp : p∈primes) (hq : q∈primes) (k : Nat) :
    cap (replace c k p) q = if q=p then k else cap c q := by
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp hq
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
end A430.Check

/- Wide -/
namespace A430.Check

def usedF (c : Caps) (z : Nat) : Bool :=
  z==1 || ((z%2 == 0) && (z≤2*c.c2)) || ((z%3 == 0) && (z≤3*c.c3)) || ((z%5 == 0) && (z≤5*c.c5)) || ((z%7 == 0) && (z≤7*c.c7)) || ((z%11 == 0) && (z≤11*c.c11)) || ((z%13 == 0) && (z≤13*c.c13)) || ((z%17 == 0) && (z≤17*c.c17)) || ((z%19 == 0) && (z≤19*c.c19))

def seekF (c : Caps) (p : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | fuel+1,k => if usedF c (p*k) then seekF c p fuel (k+1) else p*k

def covers (c : Caps) (p k : Nat) : Nat → Bool
  | 0 => true
  | n+1 => usedF c (p*(k+n+1)) && covers c p k n

def clearP (c : Caps) (d z p k : Nat) : Bool :=
  d%p != 0 || z ≤ p*(k+1) || covers c p k ((z-1)/p-k)

def clearAll (c : Caps) (d z : Nat) : Bool :=
  clearP c d z 2 c.c2 && clearP c d z 3 c.c3 && clearP c d z 5 c.c5 && clearP c d z 7 c.c7 && clearP c d z 11 c.c11 && clearP c d z 13 c.c13 && clearP c d z 17 c.c17 && clearP c d z 19 c.c19

def pivot : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | _ => 19

def stepW (s : State) (idx : Nat) : Option State := do
  if s.last=0 || s.last>1255520 then none else
  let d := A355269.factorWeight 1 24 s.last 1
  let p := pivot idx
  let z := seekF s.caps p 20 (cap s.caps p+1)
  if d=0 || 9699690^12%d != 0 || d%p != 0 || z=0 ||
      (z==s.ix+1) != special (s.ix+1) || !clearAll s.caps d z then none else
    some ⟨s.ix+1,z,replace s.caps (z/p) p⟩

def runW : Nat → Nat → State → Option State
  | 0,_,s => some s
  | k+1,pack,s => match stepW s (pack%8) with
    | none => none
    | some t => runW k (pack/8) t

end A430.Check

/- Pack -/
namespace A430.Check

def runV : Nat → Nat → State → Option State
  | 0, _, s => some s
  | k+1, pack, s =>
    let i := Nat.log2 (pack ^^^ (pack+1))
    match stepW s i with
    | none => none
    | some t => runV k (pack >>> (i+1)) t

def Reach (s t : State) : Prop :=
  ∀ (P : State → Prop), (∀ s i t, stepW s i = some t → P s → P t) → P s → P t

theorem reach_run {k code : Nat} {s t : State} (h : runV k code s=some t) :
    Reach s t := by
  induction k generalizing code s with
  | zero =>
    simp [runV] at h
    subst t
    exact fun _ _ h => h
  | succ k ih =>
    simp only [runV] at h
    split at h
    · contradiction
    rename_i x he
    exact fun P ps hs => ih h P ps (ps _ _ _ he hs)

theorem Reach.trans {s t u : State} (h : Reach s t) (h' : Reach t u) : Reach s u :=
  fun P ps hs => h' P ps (h P ps hs)

end A430.Check

/- CertSound -/
namespace A430.Check

theorem usedF_eq (c : Caps) (z : ℕ) : usedF c z = used c z := by
  simp [usedF,used,primes,cap,Bool.or_assoc]

theorem seekF_eq (c : Caps) (p k fuel : ℕ) :
    seekF c p fuel k = seek c p fuel k := by
  induction fuel generalizing k with
  | zero => rfl
  | succ f ih => simp [seekF,seek,usedF_eq,ih]

theorem covers_sound (c : Caps) (p k n : ℕ) (h : covers c p k n=true) :
    ∀ j, k < j → j ≤ k+n → used c (p*j)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [covers, Bool.and_eq_true, usedF_eq] at h
    intro j lo hi
    by_cases v : j=k+n+1
    · simpa [v] using h.1
    · exact ih h.2 j lo (by omega)

theorem clearP_sound {c : Caps} {d z p : ℕ} (hp : p∈primes)
    (h : clearP c d z p (cap c p)=true) (hd : p∣d) {w : ℕ}
    (hw : p∣w) (hlt : w < z) : used c w=true := by
  obtain ⟨k,rfl⟩ := hw
  by_cases hk : k ≤ cap c p
  · exact (used_iff ..).mpr (Or.inr ⟨p,hp,dvd_mul_right ..,Nat.mul_le_mul_left p hk⟩)
  · have lower : p * (cap c p + 1) ≤ p*k := Nat.mul_le_mul_left _ (by omega)
    have small : ¬z ≤ p*(cap c p+1) := by omega
    simp [clearP,Nat.mod_eq_zero_of_dvd hd,small] at h
    apply covers_sound c p (cap c p) _ h _ (by omega)
    have pos := (prime_ok hp).pos
    have ub : k ≤ (z-1)/p := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm];omega)
    omega

theorem clearAll_sound {c : Caps} {d z p : ℕ} (hp : p∈primes)
    (h : clearAll c d z=true) : clearP c d z p (cap c p)=true := by
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp
  simp only [clearAll,Bool.and_eq_true] at h
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [cap] <;> tauto

theorem pivot_mem (i : ℕ) : pivot i∈primes := by
  cases i with | zero => decide | succ i =>
   cases i with | zero => decide | succ i =>
    cases i with | zero => decide | succ i =>
     cases i with | zero => decide | succ i =>
      cases i with | zero => decide | succ i =>
       cases i with | zero => decide | succ i =>
        cases i with | zero => decide | succ i => change 19 ∈ primes; decide

theorem used_replace {c : Caps} {d z p : ℕ} (hp : p∈primes) (hd : p∣d)
    (divz : p∣z) (fresh : used c z=false)
    (clr : clearAll c d z=true) (w : ℕ) :
    used (replace c (z/p) p) w=true ↔ used c w=true ∨ w=z := by
  have mul : p*(z/p)=z := Nat.mul_div_cancel' divz
  have lt : p*cap c p < z := by
    by_contra! hh
    have := (used_iff c z).mpr (Or.inr ⟨p,hp,divz,hh⟩)
    simp [this] at fresh
  rw [used_iff,used_iff]
  constructor
  · rintro (eq | ⟨q,hq,qw,bd⟩)
    · exact Or.inl (Or.inl eq)
    rw [cap_replace c hp hq] at bd
    by_cases h : q=p
    · subst q
      simp [mul] at bd
      by_cases eq : w=z
      · exact Or.inr eq
      · exact Or.inl ((used_iff c w).mp (clearP_sound hp (clearAll_sound hp clr) hd qw (by omega)))
    · exact Or.inl (Or.inr ⟨q,hq,qw,by simpa [h] using bd⟩)
  · rintro ((eq|⟨q,hq,qw,bd⟩)|eq)
    · exact Or.inl eq
    · refine Or.inr ⟨q,hq,qw,?_⟩
      rw [cap_replace c hp hq]
      by_cases he : q=p
      · subst q
        simp [mul]
        omega
      · simpa [he] using bd
    · subst w
      exact Or.inr ⟨p,hp,divz,by rw [cap_replace c hp hp,if_pos rfl,mul]⟩

end A430.Check

/- Matches430 -/
namespace A430.Check
open OMA.S_oeis_a356430

structure Matches (s : State) : Prop where
  large : 2 ≤ s.ix
  last : s.last=seq (s.ix-1)
  seen : ∀ z, 0 < z → (used s.caps z=true ↔ ∃ j < s.ix, seq j=z)
  fixed : ∀ j < s.ix, seq j=j+1 ↔ special (j+1)=true

theorem checked_progress {s t : State} {i : ℕ} (sm : Matches s)
    (trans : stepW s i=some t) : Matches t := by
  let d := A355269.factorWeight 1 24 s.last 1
  let p := pivot i
  let z := seekF s.caps p 20 (cap s.caps p+1)
  have support := pivot_mem i
  change p∈primes at support
  unfold stepW at trans
  split at trans <;> try contradiction
  rename_i first
  dsimp only at trans
  split at trans <;> try contradiction
  rename_i second
  change ¬(_ || _ : Bool) = true at first
  change ¬(d=0 || 9699690^12 % d != 0 || d%p != 0 || z=0 ||
      (z==s.ix+1) != special (s.ix+1) || !clearAll s.caps d z) = true at second
  simp at first second
  have hp := (prime_ok support).pos
  have hpr := prime_ok support
  have delta : d=s.last.divisors.card := by
    simpa [d] using A355269.factorWeight_sound 1 24 s.last 1 (Nat.pos_of_ne_zero first.1) first.2 second.1.1.1.1.1
  have hdd : d ∣ 9699690^12 := Nat.dvd_of_mod_eq_zero second.1.1.1.1.2
  have hpd : p∣d := Nat.dvd_of_mod_eq_zero second.1.1.1.2
  have zne : z≠0 := second.1.1.2
  have fix : (z==s.ix+1)=special (s.ix+1) := second.1.2
  have clear : clearAll s.caps d z=true := second.2
  have z_eq : z=seek s.caps p 20 (cap s.caps p+1) := seekF_eq .. 
  have zmin := least_multiple s.caps support (z_eq ▸ zne)
  rw [←z_eq] at zmin
  obtain ⟨⟨zp,zfresh,zdiv⟩,_⟩ := zmin
  have gx : 1 < Nat.gcd z d :=
    lt_of_lt_of_le hpr.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left d zp) (Nat.dvd_gcd zdiv hpd))
  have fresh {v : ℕ} (vp : 0 < v) : used s.caps v=false ↔ ∀ j < s.ix, seq j≠v := by
    rw [←Bool.not_eq_true,sm.seen v vp]
    simp
  have ob := sm.large
  have l1 : s.ix-2+1=s.ix-1 := by omega
  have l2 : s.ix-2+2=s.ix := by omega
  have formula (w : ℕ) : admissible seq (s.ix-2) w ↔
      0 < w ∧ used s.caps w=false ∧ 1 < w.gcd d := by
    rw [admissible,l1,l2,←sm.last,←delta]
    exact and_congr_right (fun h => and_congr_left (fun _ => (fresh h).symm))
  have zm : IsLeast {v | admissible seq (s.ix-2) v} z := by
    refine ⟨(formula z).mpr ⟨zp,zfresh,gx⟩,?_⟩
    intro w hw
    obtain ⟨_,wf,wg⟩ := (formula w).mp hw
    by_contra! hz
    obtain ⟨q,qp,qdv⟩ := Nat.exists_prime_and_dvd (show w.gcd d ≠ 1 by omega)
    have qw : q∣w := qdv.trans (Nat.gcd_dvd_left ..)
    have qd : q∣d := qdv.trans (Nat.gcd_dvd_right ..)
    have qm := prime_coverage qp qd hdd
    have u := clearP_sound qm (clearAll_sound qm clear) qd qw hz
    simp [u] at wf
  have actual := zm.unique (canonical_good.step (s.ix-2))
  rw [l2] at actual
  change some (⟨s.ix+1,z,replace s.caps (z/p) p⟩ : State) = some t at trans
  rw [Option.some.injEq] at trans
  subst t
  refine ⟨by dsimp;omega,?_,?_,?_⟩
  · dsimp; exact actual
  · intro w wp
    dsimp only
    rw [used_replace support hpd zdiv zfresh clear,sm.seen w wp,actual]
    constructor
    · rintro (⟨j,hj,h⟩|eq)
      · exact ⟨j,by omega,h⟩
      · exact ⟨s.ix,by omega,eq.symm⟩
    · rintro ⟨j,hj,h⟩
      by_cases old : j < s.ix
      · exact Or.inl ⟨j,old,h⟩
      · have eq : j=s.ix := by omega
        exact Or.inr (eq ▸ h.symm)
  · intro j hj
    dsimp only at hj
    by_cases old : j < s.ix
    · exact sm.fixed j old
    · obtain rfl : j=s.ix := by omega
      rw [←actual,←fix,beq_iff_eq]

def startState : State := ⟨2,2,⟨1,0,0,0,0,0,0,0⟩⟩

theorem initial_match : Matches startState := by
  refine ⟨by decide,rfl,?_,?_⟩
  · intro z hz
    have base : used startState.caps z=true ↔ z=1 ∨ z=2 := by
      simp [used_iff,primes,cap,startState] <;> omega
    rw [base]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
    · rintro ⟨j,hj,eq⟩
      change j<2 at hj
      interval_cases j <;> subst z <;> decide
  · intro j hj
    change j<2 at hj
    interval_cases j <;> decide
end A430.Check

/- Packed2To262144 -/
namespace A430.Check
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st2 : State := ⟨2,2,⟨1,0,0,0,0,0,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st514 : State := ⟨514,717,⟨358,239,85,19,0,0,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st1026 : State := ⟨1026,1430,⟨715,475,175,43,1,0,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st1538 : State := ⟨1538,2142,⟨1071,713,265,71,1,0,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st2050 : State := ⟨2050,2858,⟨1429,951,355,89,1,0,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st2562 : State := ⟨2562,3561,⟨1786,1187,443,113,11,0,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st3074 : State := ⟨3074,4281,⟨2142,1427,529,137,11,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st3586 : State := ⟨3586,4998,⟨2499,1665,619,161,11,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st4098 : State := ⟨4098,5709,⟨2854,1903,709,187,13,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st4610 : State := ⟨4610,6424,⟨3212,2141,797,209,13,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st5122 : State := ⟨5122,7140,⟨3570,2379,883,229,13,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st5634 : State := ⟨5634,7852,⟨3926,2617,973,253,17,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st6146 : State := ⟨6146,8566,⟨4283,2853,1061,283,17,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st6658 : State := ⟨6658,2149,⟨4640,3091,1147,307,19,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st7170 : State := ⟨7170,9994,⟨4997,3329,1237,329,19,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st7682 : State := ⟨7682,10708,⟨5354,3565,1327,353,19,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st8194 : State := ⟨8194,11420,⟨5710,3803,1421,373,23,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st8706 : State := ⟨8706,12134,⟨6067,4043,1505,401,23,1,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st9218 : State := ⟨9218,12848,⟨6424,4281,1591,421,23,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st9730 : State := ⟨9730,13558,⟨6779,4519,1685,443,29,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st10242 : State := ⟨10242,14271,⟨7136,4757,1771,469,29,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st10754 : State := ⟨10754,14985,⟨7494,4995,1859,493,29,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st11266 : State := ⟨11266,15702,⟨7851,5231,1949,517,31,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st11778 : State := ⟨11778,16413,⟨8206,5471,2041,539,31,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st12290 : State := ⟨12290,17126,⟨8563,5707,2131,563,31,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st12802 : State := ⟨12802,11105,⟨8920,5945,2221,583,37,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st13314 : State := ⟨13314,18554,⟨9277,6183,2309,611,37,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st13826 : State := ⟨13826,19263,⟨9633,6421,2399,637,37,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st14338 : State := ⟨14338,19980,⟨9990,6657,2491,653,41,13,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st14850 : State := ⟨14850,12925,⟨10344,6895,2585,679,41,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st15362 : State := ⟨15362,21402,⟨10701,7133,2675,703,41,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st15874 : State := ⟨15874,22116,⟨11058,7371,2761,727,43,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st16386 : State := ⟨16386,22832,⟨11416,7609,2849,749,43,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st16898 : State := ⟨16898,23542,⟨11771,7847,2941,773,43,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st17410 : State := ⟨17410,24256,⟨12128,8083,3035,793,47,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st17922 : State := ⟨17922,24970,⟨12485,8321,3119,823,47,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st18434 : State := ⟨18434,25677,⟨12840,8559,3205,853,53,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st18946 : State := ⟨18946,26398,⟨13199,8797,3293,871,53,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st19458 : State := ⟨19458,27114,⟨13557,9035,3377,899,53,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st19970 : State := ⟨19970,17345,⟨13912,9273,3469,919,59,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st20482 : State := ⟨20482,28540,⟨14270,9511,3557,943,59,17,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st20994 : State := ⟨20994,6797,⟨14624,9747,3653,971,59,19,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st21506 : State := ⟨21506,29961,⟨14982,9987,3733,991,61,19,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st22018 : State := ⟨22018,30678,⟨15339,10225,3823,1013,61,19,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st22530 : State := ⟨22530,31390,⟨15695,10463,3913,1039,61,19,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st23042 : State := ⟨23042,32104,⟨16052,10699,4001,1067,67,19,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st23554 : State := ⟨23554,32820,⟨16410,10937,4091,1087,67,19,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st24066 : State := ⟨24066,33534,⟨16767,11177,4177,1109,67,19,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st24578 : State := ⟨24578,34248,⟨17124,11413,4265,1133,71,19,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st25090 : State := ⟨25090,34959,⟨17480,11653,4355,1157,71,19,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st25602 : State := ⟨25602,35674,⟨17837,11889,4447,1181,71,19,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st26114 : State := ⟨26114,36386,⟨18193,12127,4537,1201,73,19,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st26626 : State := ⟨26626,37095,⟨18550,12365,4621,1229,73,23,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st27138 : State := ⟨27138,37818,⟨18909,12603,4709,1247,73,23,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st27650 : State := ⟨27650,38530,⟨19265,12841,4795,1273,79,23,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st28162 : State := ⟨28162,39244,⟨19622,13079,4883,1301,79,23,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st28674 : State := ⟨28674,39954,⟨19977,13317,4979,1319,83,23,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st29186 : State := ⟨29186,40670,⟨20335,13555,5063,1343,83,23,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st29698 : State := ⟨29698,41384,⟨20692,13793,5149,1369,83,23,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st30210 : State := ⟨30210,42100,⟨21050,14029,5237,1393,89,23,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st30722 : State := ⟨30722,42807,⟨21406,14269,5327,1417,89,23,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st31234 : State := ⟨31234,43522,⟨21761,14505,5423,1441,89,23,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st31746 : State := ⟨31746,44236,⟨22118,14743,5509,1463,97,23,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st32258 : State := ⟨32258,44949,⟨22474,14983,5599,1487,97,23,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st32770 : State := ⟨32770,45662,⟨22831,15219,5687,1513,97,29,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st33282 : State := ⟨33282,46378,⟨23189,15457,5773,1531,101,29,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st33794 : State := ⟨33794,47090,⟨23545,15695,5863,1559,101,29,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st34306 : State := ⟨34306,47802,⟨23901,15933,5957,1579,101,29,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st34818 : State := ⟨34818,48520,⟨24260,16171,6037,1603,103,29,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st35330 : State := ⟨35330,49227,⟨24614,16409,6133,1631,103,29,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st35842 : State := ⟨35842,49942,⟨24971,16647,6223,1651,103,29,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st36354 : State := ⟨36354,50658,⟨25329,16885,6307,1673,107,29,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st36866 : State := ⟨36866,51369,⟨25686,17123,6397,1697,107,29,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st37378 : State := ⟨37378,32435,⟨26042,17361,6487,1723,107,29,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st37890 : State := ⟨37890,52800,⟨26400,17599,6575,1741,109,29,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st38402 : State := ⟨38402,53514,⟨26757,17835,6661,1769,109,31,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st38914 : State := ⟨38914,33775,⟨27112,18073,6755,1793,109,31,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st39426 : State := ⟨39426,54938,⟨27469,18311,6845,1813,113,31,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st39938 : State := ⟨39938,55652,⟨27826,18549,6931,1841,113,31,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st40450 : State := ⟨40450,56368,⟨28184,18787,7015,1861,121,31,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st40962 : State := ⟨40962,57084,⟨28542,19025,7103,1883,121,31,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st41474 : State := ⟨41474,57794,⟨28897,19261,7195,1913,121,31,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st41986 : State := ⟨41986,58503,⟨29253,19501,7283,1937,127,31,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st42498 : State := ⟨42498,59216,⟨29608,19737,7379,1961,131,31,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st43010 : State := ⟨43010,59932,⟨29966,19975,7465,1981,131,31,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st43522 : State := ⟨43522,60644,⟨30322,20213,7553,2009,137,31,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st44034 : State := ⟨44034,61360,⟨30680,20451,7643,2027,137,31,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st44546 : State := ⟨44546,62067,⟨31034,20689,7735,2053,137,37,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st45058 : State := ⟨45058,62782,⟨31391,20925,7823,2081,139,37,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st45570 : State := ⟨45570,63500,⟨31750,21163,7907,2101,139,37,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st46082 : State := ⟨46082,64212,⟨32106,21401,7997,2129,139,37,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st46594 : State := ⟨46594,64923,⟨32462,21641,8083,2149,143,37,0,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st47106 : State := ⟨47106,65637,⟨32818,21879,8173,2173,143,37,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st47618 : State := ⟨47618,66351,⟨33175,22117,8263,2197,143,37,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st48130 : State := ⟨48130,67066,⟨33533,22353,8351,2219,149,37,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st48642 : State := ⟨48642,67778,⟨33889,22591,8441,2243,149,37,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st49154 : State := ⟨49154,68494,⟨34247,22831,8527,2263,149,37,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st49666 : State := ⟨49666,69208,⟨34604,23067,8615,2291,151,37,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st50178 : State := ⟨50178,69921,⟨34960,23307,8701,2311,151,41,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st50690 : State := ⟨50690,70635,⟨35318,23545,8789,2333,151,41,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st51202 : State := ⟨51202,71349,⟨35674,23783,8879,2357,157,41,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st51714 : State := ⟨51714,72064,⟨36032,24019,8965,2383,157,41,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st52226 : State := ⟨52226,72776,⟨36388,24257,9055,2407,163,41,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st52738 : State := ⟨52738,45755,⟨36744,24493,9151,2429,163,41,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st53250 : State := ⟨53250,74200,⟨37100,24731,9239,2459,163,41,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st53762 : State := ⟨53762,74916,⟨37458,24971,9323,2477,167,41,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st54274 : State := ⟨54274,75630,⟨37815,25209,9409,2503,167,41,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st54786 : State := ⟨54786,76342,⟨38171,25447,9503,2527,167,41,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st55298 : State := ⟨55298,77055,⟨38528,25685,9589,2549,169,41,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st55810 : State := ⟨55810,77768,⟨38884,25921,9683,2573,169,41,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st56322 : State := ⟨56322,48865,⟨39240,26159,9773,2597,169,43,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st56834 : State := ⟨56834,79196,⟨39598,26395,9859,2621,173,43,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st57346 : State := ⟨57346,79906,⟨39953,26635,9953,2641,173,43,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st57858 : State := ⟨57858,80620,⟨40310,26871,10043,2669,173,43,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st58370 : State := ⟨58370,81336,⟨40668,27107,10133,2687,179,43,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st58882 : State := ⟨58882,82048,⟨41024,27347,10219,2713,179,43,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st59394 : State := ⟨59394,82760,⟨41380,27585,10309,2741,179,43,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st59906 : State := ⟨59906,83474,⟨41737,27823,10399,2759,181,43,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st60418 : State := ⟨60418,84188,⟨42094,28061,10487,2783,181,43,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st60930 : State := ⟨60930,84906,⟨42453,28299,10571,2807,181,43,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st61442 : State := ⟨61442,85618,⟨42809,28537,10661,2831,187,43,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st61954 : State := ⟨61954,86330,⟨43165,28775,10751,2851,187,47,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st62466 : State := ⟨62466,87044,⟨43522,29011,10837,2879,191,47,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st62978 : State := ⟨62978,87758,⟨43879,29251,10925,2899,191,47,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st63490 : State := ⟨63490,88472,⟨44236,29489,11015,2923,191,47,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st64002 : State := ⟨64002,89182,⟨44591,29727,11105,2951,193,47,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st64514 : State := ⟨64514,89900,⟨44950,29963,11195,2969,193,47,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st65026 : State := ⟨65026,90612,⟨45306,30201,11281,2999,193,47,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st65538 : State := ⟨65538,91322,⟨45661,30437,11377,3019,197,47,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st66050 : State := ⟨66050,92036,⟨46018,30677,11465,3043,197,47,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st66562 : State := ⟨66562,57775,⟨46374,30915,11555,3071,197,47,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st67074 : State := ⟨67074,93464,⟨46732,31153,11639,3091,199,47,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st67586 : State := ⟨67586,94176,⟨47088,31391,11729,3119,199,47,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st68098 : State := ⟨68098,94887,⟨47446,31629,11813,3139,199,53,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st68610 : State := ⟨68610,95604,⟨47802,31865,11903,3167,209,53,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st69122 : State := ⟨69122,96316,⟨48158,32103,11999,3187,209,53,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st69634 : State := ⟨69634,97029,⟨48514,32343,12085,3211,209,53,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st70146 : State := ⟨70146,97737,⟨48870,32579,12175,3239,211,53,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st70658 : State := ⟨70658,98454,⟨49227,32817,12269,3257,211,53,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st71170 : State := ⟨71170,99168,⟨49584,33055,12355,3283,211,53,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st71682 : State := ⟨71682,99879,⟨49941,33293,12443,3307,221,53,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st72194 : State := ⟨72194,100598,⟨50299,33531,12529,3329,221,53,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st72706 : State := ⟨72706,101314,⟨50657,33769,12617,3349,221,53,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st73218 : State := ⟨73218,102026,⟨51013,34007,12707,3373,223,53,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st73730 : State := ⟨73730,102740,⟨51370,34243,12793,3401,223,59,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st74242 : State := ⟨74242,103452,⟨51726,34483,12883,3419,227,59,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st74754 : State := ⟨74754,104166,⟨52083,34721,12971,3443,227,59,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st75266 : State := ⟨75266,104877,⟨52441,34959,13057,3467,227,59,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st75778 : State := ⟨75778,105596,⟨52798,35195,13147,3491,229,59,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st76290 : State := ⟨76290,106308,⟨53154,35433,13237,3517,229,59,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st76802 : State := ⟨76802,107020,⟨53510,35671,13327,3541,229,59,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st77314 : State := ⟨77314,107732,⟨53866,35909,13417,3563,233,59,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st77826 : State := ⟨77826,108448,⟨54224,36147,13505,3587,233,59,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st78338 : State := ⟨78338,109160,⟨54580,36385,13595,3613,233,59,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st78850 : State := ⟨78850,109874,⟨54937,36623,13685,3631,239,59,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st79362 : State := ⟨79362,110583,⟨55294,36861,13771,3659,239,59,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st79874 : State := ⟨79874,111298,⟨55649,37097,13865,3683,239,61,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st80386 : State := ⟨80386,112014,⟨56007,37337,13949,3703,241,61,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st80898 : State := ⟨80898,112728,⟨56364,37573,14039,3731,241,61,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st81410 : State := ⟨81410,113439,⟨56720,37813,14129,3751,241,61,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st81922 : State := ⟨81922,114154,⟨57077,38049,14219,3773,247,61,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st82434 : State := ⟨82434,114864,⟨57432,38287,14315,3797,247,61,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st82946 : State := ⟨82946,115575,⟨57789,38525,14401,3823,247,61,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st83458 : State := ⟨83458,116292,⟨58146,38761,14491,3847,251,61,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st83970 : State := ⟨83970,117008,⟨58504,39001,14575,3869,251,61,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st84482 : State := ⟨84482,117711,⟨58858,39237,14675,3893,251,61,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st84994 : State := ⟨84994,118430,⟨59215,39475,14761,3913,257,61,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st85506 : State := ⟨85506,119146,⟨59573,39713,14843,3941,257,67,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st86018 : State := ⟨86018,119858,⟨59929,39951,14933,3961,263,67,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st86530 : State := ⟨86530,120567,⟨60286,40189,15023,3983,263,67,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st87042 : State := ⟨87042,121286,⟨60643,40427,15109,4009,263,67,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st87554 : State := ⟨87554,121998,⟨60999,40665,15199,4033,269,67,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st88066 : State := ⟨88066,122709,⟨61354,40903,15295,4057,269,67,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st88578 : State := ⟨88578,123423,⟨61712,41141,15379,4081,269,67,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st89090 : State := ⟨89090,124138,⟨62069,41377,15467,4109,271,67,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st89602 : State := ⟨89602,124852,⟨62426,41617,15557,4127,271,67,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st90114 : State := ⟨90114,125559,⟨62782,41853,15647,4157,271,67,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st90626 : State := ⟨90626,126278,⟨63139,42091,15731,4183,277,67,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st91138 : State := ⟨91138,79105,⟨63496,42329,15821,4201,277,71,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st91650 : State := ⟨91650,127702,⟨63851,42567,15913,4229,277,71,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st92162 : State := ⟨92162,128420,⟨64210,42805,15995,4249,281,71,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st92674 : State := ⟨92674,129134,⟨64567,43043,16085,4273,281,71,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st93186 : State := ⟨93186,129846,⟨64923,43281,16177,4297,281,71,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st93698 : State := ⟨93698,81305,⟨65280,43519,16261,4321,283,71,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st94210 : State := ⟨94210,131278,⟨65639,43759,16343,4343,283,71,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st94722 : State := ⟨94722,131990,⟨65995,43995,16439,4367,283,71,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st95234 : State := ⟨95234,132699,⟨66350,44233,16529,4393,289,71,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st95746 : State := ⟨95746,133418,⟨66709,44471,16615,4411,289,71,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st96258 : State := ⟨96258,134130,⟨67065,44709,16709,4433,289,71,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st96770 : State := ⟨96770,134841,⟨67422,44947,16795,4457,293,71,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st97282 : State := ⟨97282,135556,⟨67778,45183,16885,4483,293,73,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st97794 : State := ⟨97794,136263,⟨68134,45421,16975,4507,299,73,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st98306 : State := ⟨98306,136980,⟨68490,45657,17071,4529,299,73,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st98818 : State := ⟨98818,137694,⟨68847,45897,17155,4553,299,73,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st99330 : State := ⟨99330,138408,⟨69204,46135,17245,4573,307,73,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st99842 : State := ⟨99842,139119,⟨69560,46373,17335,4601,307,73,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st100354 : State := ⟨100354,139832,⟨69916,46609,17429,4627,307,73,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st100866 : State := ⟨100866,140546,⟨70273,46847,17515,4649,311,73,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st101378 : State := ⟨101378,141260,⟨70630,47083,17603,4679,311,73,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st101890 : State := ⟨101890,141974,⟨70987,47323,17689,4699,311,73,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st102402 : State := ⟨102402,142688,⟨71344,47561,17777,4723,313,73,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st102914 : State := ⟨102914,143402,⟨71701,47799,17863,4747,313,79,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st103426 : State := ⟨103426,89795,⟨72056,48035,17959,4771,313,79,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st103938 : State := ⟨103938,144828,⟨72414,48273,18047,4789,317,79,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st104450 : State := ⟨104450,145540,⟨72770,48511,18137,4817,317,79,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st104962 : State := ⟨104962,146247,⟨73126,48749,18227,4843,317,79,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st105474 : State := ⟨105474,146966,⟨73483,48987,18317,4861,319,79,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st105986 : State := ⟨105986,147678,⟨73839,49225,18407,4889,319,79,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st106498 : State := ⟨106498,92485,⟨74196,49463,18497,4909,319,79,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st107010 : State := ⟨107010,149106,⟨74553,49699,18587,4933,323,79,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st107522 : State := ⟨107522,149817,⟨74910,49939,18673,4957,323,79,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st108034 : State := ⟨108034,150534,⟨75267,50177,18757,4981,331,79,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st108546 : State := ⟨108546,151250,⟨75625,50413,18847,5003,331,79,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st109058 : State := ⟨109058,151962,⟨75981,50651,18937,5027,331,83,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st109570 : State := ⟨109570,152673,⟨76336,50891,19025,5053,337,83,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st110082 : State := ⟨110082,153390,⟨76695,51129,19111,5071,337,83,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st110594 : State := ⟨110594,154102,⟨77051,51367,19201,5099,337,83,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st111106 : State := ⟨111106,154818,⟨77409,51603,19285,5123,341,83,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st111618 : State := ⟨111618,155529,⟨77766,51843,19375,5143,341,83,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st112130 : State := ⟨112130,156242,⟨78121,52079,19469,5173,341,83,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st112642 : State := ⟨112642,156958,⟨78479,52319,19549,5197,347,83,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st113154 : State := ⟨113154,157670,⟨78835,52555,19645,5219,347,83,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st113666 : State := ⟨113666,98675,⟨79192,52793,19735,5239,347,83,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st114178 : State := ⟨114178,159098,⟨79549,53027,19825,5267,349,83,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st114690 : State := ⟨114690,159812,⟨79906,53267,19909,5291,349,89,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st115202 : State := ⟨115202,160521,⟨80262,53507,19999,5311,349,89,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st115714 : State := ⟨115714,161238,⟨80619,53745,20083,5339,353,89,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st116226 : State := ⟨116226,161952,⟨80976,53983,20177,5357,353,89,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st116738 : State := ⟨116738,162668,⟨81334,54221,20261,5383,353,89,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st117250 : State := ⟨117250,163380,⟨81690,54457,20353,5407,359,89,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st117762 : State := ⟨117762,164091,⟨82046,54697,20443,5429,359,89,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st118274 : State := ⟨118274,164808,⟨82404,54935,20527,5453,359,89,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st118786 : State := ⟨118786,103105,⟨82760,55171,20621,5477,361,89,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st119298 : State := ⟨119298,166236,⟨83118,55409,20707,5501,361,89,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st119810 : State := ⟨119810,166946,⟨83473,55647,20801,5521,367,89,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st120322 : State := ⟨120322,167658,⟨83829,55883,20897,5543,367,89,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st120834 : State := ⟨120834,168372,⟨84186,56121,20983,5567,367,97,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st121346 : State := ⟨121346,169086,⟨84543,56359,21071,5591,373,97,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st121858 : State := ⟨121858,169798,⟨84899,56599,21157,5617,373,97,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st122370 : State := ⟨122370,106235,⟨85256,56837,21247,5639,373,97,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st122882 : State := ⟨122882,171225,⟨85614,57075,21331,5659,377,97,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st123394 : State := ⟨123394,171939,⟨85970,57313,21425,5683,377,97,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st123906 : State := ⟨123906,172653,⟨86326,57551,21511,5713,377,97,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st124418 : State := ⟨124418,173368,⟨86684,57787,21601,5731,379,97,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st124930 : State := ⟨124930,174078,⟨87039,58025,21695,5759,379,97,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st125442 : State := ⟨125442,174792,⟨87396,58263,21781,5783,379,97,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st125954 : State := ⟨125954,175503,⟨87754,58501,21869,5803,383,97,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st126466 : State := ⟨126466,176216,⟨88108,58737,21961,5833,383,101,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st126978 : State := ⟨126978,176930,⟨88465,58975,22051,5857,383,101,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st127490 : State := ⟨127490,177645,⟨88822,59215,22135,5879,389,101,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st128002 : State := ⟨128002,178358,⟨89179,59451,22229,5899,389,101,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st128514 : State := ⟨128514,179070,⟨89535,59689,22319,5927,389,101,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st129026 : State := ⟨129026,179782,⟨89891,59927,22409,5951,391,101,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st129538 : State := ⟨129538,112505,⟨90248,60163,22501,5971,391,101,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st130050 : State := ⟨130050,181210,⟨90605,60401,22589,5999,391,101,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st130562 : State := ⟨130562,181923,⟨90962,60641,22675,6017,397,101,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st131074 : State := ⟨131074,182638,⟨91319,60877,22765,6043,397,101,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st131586 : State := ⟨131586,183350,⟨91675,61115,22855,6067,401,101,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st132098 : State := ⟨132098,184064,⟨92032,61353,22945,6089,401,101,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st132610 : State := ⟨132610,184778,⟨92389,61591,23029,6113,401,103,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st133122 : State := ⟨133122,185492,⟨92746,61827,23119,6137,403,103,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st133634 : State := ⟨133634,186206,⟨93103,62067,23207,6161,403,103,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st134146 : State := ⟨134146,186920,⟨93460,62305,23297,6181,403,103,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st134658 : State := ⟨134658,187630,⟨93815,62541,23387,6211,407,103,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st135170 : State := ⟨135170,188348,⟨94174,62779,23473,6229,407,103,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st135682 : State := ⟨135682,189058,⟨94529,63017,23563,6259,407,103,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st136194 : State := ⟨136194,189772,⟨94886,63253,23651,6287,409,103,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st136706 : State := ⟨136706,190486,⟨95243,63493,23741,6307,409,103,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st137218 : State := ⟨137218,191199,⟨95599,63733,23827,6331,409,103,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st137730 : State := ⟨137730,191914,⟨95957,63969,23915,6353,419,103,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st138242 : State := ⟨138242,120035,⟨96312,64207,24007,6377,419,107,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st138754 : State := ⟨138754,193341,⟨96670,64447,24091,6401,419,107,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st139266 : State := ⟨139266,194052,⟨97026,64683,24181,6427,421,107,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st139778 : State := ⟨139778,121345,⟨97384,64921,24269,6449,421,107,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st140290 : State := ⟨140290,195482,⟨97741,65159,24359,6469,421,107,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st140802 : State := ⟨140802,196196,⟨98098,65397,24443,6497,431,107,1,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st141314 : State := ⟨141314,196905,⟨98454,65635,24535,6517,431,107,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st141826 : State := ⟨141826,197620,⟨98810,65869,24631,6541,431,107,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st142338 : State := ⟨142338,198334,⟨99167,66109,24715,6563,433,107,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st142850 : State := ⟨142850,199050,⟨99525,66347,24803,6587,433,107,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st143362 : State := ⟨143362,199760,⟨99880,66585,24893,6613,437,107,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st143874 : State := ⟨143874,200476,⟨100238,66823,24983,6631,437,107,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st144386 : State := ⟨144386,201189,⟨100594,67063,25067,6659,437,109,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st144898 : State := ⟨144898,201904,⟨100952,67299,25157,6677,439,109,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st145410 : State := ⟨145410,202616,⟨101308,67537,25247,6703,439,109,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st145922 : State := ⟨145922,203330,⟨101665,67775,25333,6731,439,109,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st146434 : State := ⟨146434,204046,⟨102023,68013,25421,6749,443,109,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st146946 : State := ⟨146946,204758,⟨102379,68251,25511,6773,443,109,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st147458 : State := ⟨147458,205467,⟨102734,68489,25603,6799,443,109,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st147970 : State := ⟨147970,206184,⟨103092,68727,25687,6823,449,109,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st148482 : State := ⟨148482,206898,⟨103449,68963,25781,6847,449,109,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st148994 : State := ⟨148994,207612,⟨103806,69201,25867,6871,449,109,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st149506 : State := ⟨149506,208326,⟨104163,69441,25951,6893,451,109,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st150018 : State := ⟨150018,209038,⟨104519,69679,26041,6917,451,113,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st150530 : State := ⟨150530,209750,⟨104875,69915,26135,6943,451,113,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st151042 : State := ⟨151042,210465,⟨105232,70155,26221,6961,457,113,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st151554 : State := ⟨151554,211179,⟨105590,70393,26305,6989,457,113,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st152066 : State := ⟨152066,211890,⟨105945,70629,26405,7009,457,113,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st152578 : State := ⟨152578,212604,⟨106302,70867,26491,7033,461,113,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st153090 : State := ⟨153090,213318,⟨106659,71105,26579,7061,461,113,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st153602 : State := ⟨153602,214032,⟨107016,71341,26669,7081,463,113,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st154114 : State := ⟨154114,214746,⟨107373,71579,26759,7103,463,113,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st154626 : State := ⟨154626,134225,⟨107730,71819,26845,7127,463,113,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st155138 : State := ⟨155138,216171,⟨108086,72057,26933,7153,467,113,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st155650 : State := ⟨155650,216886,⟨108443,72295,27025,7171,467,113,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st156162 : State := ⟨156162,217600,⟨108800,72531,27113,7199,467,127,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st156674 : State := ⟨156674,218312,⟨109156,72767,27203,7223,473,127,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st157186 : State := ⟨157186,219026,⟨109513,73007,27289,7247,473,127,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st157698 : State := ⟨157698,219738,⟨109869,73245,27379,7273,473,127,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st158210 : State := ⟨158210,220452,⟨110226,73483,27467,7297,479,127,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st158722 : State := ⟨158722,221166,⟨110583,73721,27557,7319,479,127,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st159234 : State := ⟨159234,221878,⟨110939,73957,27649,7343,479,127,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st159746 : State := ⟨159746,222590,⟨111295,74195,27737,7369,481,127,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st160258 : State := ⟨160258,223306,⟨111653,74431,27827,7393,481,127,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st160770 : State := ⟨160770,224016,⟨112008,74671,27919,7417,481,127,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st161282 : State := ⟨161282,224727,⟨112365,74909,28003,7441,487,127,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st161794 : State := ⟨161794,225446,⟨112723,75147,28091,7459,487,131,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st162306 : State := ⟨162306,226158,⟨113079,75385,28181,7487,487,131,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st162818 : State := ⟨162818,226872,⟨113436,75623,28267,7511,491,131,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st163330 : State := ⟨163330,227586,⟨113793,75861,28357,7531,491,131,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st163842 : State := ⟨163842,228300,⟨114150,76097,28447,7559,491,131,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st164354 : State := ⟨164354,229010,⟨114505,76333,28543,7579,493,131,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st164866 : State := ⟨164866,229713,⟨114862,76571,28633,7603,493,131,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st165378 : State := ⟨165378,230438,⟨115219,76811,28717,7627,499,131,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st165890 : State := ⟨165890,231147,⟨115574,77049,28811,7651,499,131,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st166402 : State := ⟨166402,231866,⟨115933,77287,28897,7669,499,131,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st166914 : State := ⟨166914,232580,⟨116290,77523,28985,7697,503,131,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st167426 : State := ⟨167426,233294,⟨116647,77764,29071,7721,503,131,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st167938 : State := ⟨167938,234003,⟨117002,78001,29167,7739,503,137,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st168450 : State := ⟨168450,234722,⟨117361,78239,29249,7759,509,137,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st168962 : State := ⟨168962,235436,⟨117718,78475,29339,7787,509,137,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st169474 : State := ⟨169474,236148,⟨118074,78713,29429,7813,509,137,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st169986 : State := ⟨169986,236859,⟨118430,78953,29515,7831,521,137,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st170498 : State := ⟨170498,148015,⟨118786,79191,29603,7861,521,137,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st171010 : State := ⟨171010,238281,⟨119142,79427,29695,7889,521,137,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st171522 : State := ⟨171522,238998,⟨119499,79665,29785,7907,523,137,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st172034 : State := ⟨172034,239712,⟨119856,79903,29873,7933,523,137,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st172546 : State := ⟨172546,240426,⟨120213,80139,29965,7957,523,137,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st173058 : State := ⟨173058,241137,⟨120570,80379,30049,7979,527,137,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st173570 : State := ⟨173570,241851,⟨120925,80617,30143,7999,527,139,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st174082 : State := ⟨174082,242559,⟨121282,80853,30233,8027,527,139,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st174594 : State := ⟨174594,243278,⟨121639,81091,30319,8051,529,139,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st175106 : State := ⟨175106,243996,⟨121998,81329,30403,8071,529,139,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st175618 : State := ⟨175618,244708,⟨122354,81569,30491,8099,529,139,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st176130 : State := ⟨176130,245422,⟨122711,81805,30583,8117,533,139,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st176642 : State := ⟨176642,246129,⟨123066,82043,30677,8143,533,139,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st177154 : State := ⟨177154,246843,⟨123422,82281,30767,8167,541,139,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st177666 : State := ⟨177666,247560,⟨123780,82519,30853,8189,541,139,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st178178 : State := ⟨178178,248274,⟨124137,82755,30943,8213,541,139,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st178690 : State := ⟨178690,248979,⟨124494,82993,31031,8237,547,139,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st179202 : State := ⟨179202,249699,⟨124850,83233,31121,8261,547,139,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st179714 : State := ⟨179714,250414,⟨125207,83471,31205,8287,547,149,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st180226 : State := ⟨180226,251121,⟨125562,83707,31297,8311,551,149,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st180738 : State := ⟨180738,251838,⟨125919,83945,31391,8329,551,149,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st181250 : State := ⟨181250,252552,⟨126276,84183,31477,8357,551,149,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st181762 : State := ⟨181762,253263,⟨126632,84421,31565,8383,557,149,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st182274 : State := ⟨182274,253980,⟨126990,84655,31657,8407,557,149,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st182786 : State := ⟨182786,254692,⟨127346,84895,31745,8431,557,149,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st183298 : State := ⟨183298,255406,⟨127703,85135,31829,8453,559,149,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st183810 : State := ⟨183810,256120,⟨128060,85371,31921,8477,559,149,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st184322 : State := ⟨184322,256834,⟨128417,85609,32009,8503,559,149,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st184834 : State := ⟨184834,257542,⟨128771,85847,32105,8527,563,149,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st185346 : State := ⟨185346,258258,⟨129129,86083,32191,8549,563,151,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st185858 : State := ⟨185858,258972,⟨129486,86321,32281,8569,563,151,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st186370 : State := ⟨186370,259684,⟨129842,86559,32369,8597,569,151,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st186882 : State := ⟨186882,260398,⟨130199,86799,32459,8617,569,151,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st187394 : State := ⟨187394,261108,⟨130554,87035,32555,8641,569,151,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st187906 : State := ⟨187906,261819,⟨130910,87273,32645,8663,571,151,17,0⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st188418 : State := ⟨188418,262536,⟨131268,87511,32729,8687,571,151,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st188930 : State := ⟨188930,263241,⟨131625,87747,32815,8713,577,151,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st189442 : State := ⟨189442,263962,⟨131981,87985,32909,8737,577,151,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st189954 : State := ⟨189954,264676,⟨132338,88223,32999,8759,577,151,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st190466 : State := ⟨190466,265388,⟨132694,88461,33089,8779,583,151,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st190978 : State := ⟨190978,266102,⟨133051,88699,33175,8807,583,151,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st191490 : State := ⟨191490,266814,⟨133407,88937,33269,8827,583,157,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st192002 : State := ⟨192002,267528,⟨133764,89175,33355,8849,587,157,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st192514 : State := ⟨192514,167245,⟨134120,89411,33449,8873,587,157,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st193026 : State := ⟨193026,268953,⟨134478,89651,33533,8897,587,157,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st193538 : State := ⟨193538,269672,⟨134836,89889,33617,8921,589,157,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st194050 : State := ⟨194050,270384,⟨135192,90127,33707,8947,589,157,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st194562 : State := ⟨194562,271100,⟨135550,90365,33791,8971,589,157,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st195074 : State := ⟨195074,271812,⟨135906,90603,33881,8993,593,157,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st195586 : State := ⟨195586,272526,⟨136263,90841,33971,9017,593,157,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st196098 : State := ⟨196098,273238,⟨136619,91079,34061,9043,593,157,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st196610 : State := ⟨196610,273952,⟨136976,91317,34151,9061,599,157,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st197122 : State := ⟨197122,274665,⟨137334,91555,34231,9089,599,163,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st197634 : State := ⟨197634,275384,⟨137692,91793,34319,9109,599,163,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st198146 : State := ⟨198146,276094,⟨138047,92029,34411,9137,601,163,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st198658 : State := ⟨198658,276808,⟨138404,92267,34499,9163,601,163,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st199170 : State := ⟨199170,277520,⟨138760,92505,34589,9187,607,163,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st199682 : State := ⟨199682,278232,⟨139116,92743,34681,9209,607,163,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st200194 : State := ⟨200194,278946,⟨139473,92981,34771,9229,607,163,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st200706 : State := ⟨200706,279658,⟨139829,93217,34861,9257,611,163,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st201218 : State := ⟨201218,280372,⟨140186,93457,34951,9277,611,163,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st201730 : State := ⟨201730,281086,⟨140543,93695,35039,9301,611,163,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st202242 : State := ⟨202242,281799,⟨140900,93933,35119,9331,613,163,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st202754 : State := ⟨202754,282514,⟨141257,94169,35215,9349,613,163,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st203266 : State := ⟨203266,283224,⟨141612,94407,35305,9377,613,167,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st203778 : State := ⟨203778,283936,⟨141968,94643,35399,9401,617,167,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st204290 : State := ⟨204290,284649,⟨142325,94883,35485,9421,617,167,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st204802 : State := ⟨204802,177875,⟨142682,95121,35575,9443,617,167,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st205314 : State := ⟨205314,286078,⟨143039,95359,35659,9469,619,167,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st205826 : State := ⟨205826,286794,⟨143397,95595,35747,9497,619,167,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st206338 : State := ⟨206338,287506,⟨143753,95833,35839,9521,619,167,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st206850 : State := ⟨206850,288216,⟨144108,96071,35929,9547,629,167,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st207362 : State := ⟨207362,288932,⟨144466,96309,36019,9563,629,167,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st207874 : State := ⟨207874,289648,⟨144824,96547,36103,9589,629,167,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st208386 : State := ⟨208386,290360,⟨145180,96785,36193,9613,631,167,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st208898 : State := ⟨208898,291076,⟨145538,97023,36277,9637,631,169,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st209410 : State := ⟨209410,291790,⟨145895,97261,36365,9661,631,169,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st209922 : State := ⟨209922,182285,⟨146250,97499,36457,9683,641,169,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st210434 : State := ⟨210434,293216,⟨146608,97737,36545,9707,641,169,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st210946 : State := ⟨210946,293928,⟨146964,97975,36635,9731,643,169,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st211458 : State := ⟨211458,294642,⟨147321,98211,36725,9757,643,169,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st211970 : State := ⟨211970,295356,⟨147678,98449,36815,9773,647,169,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st212482 : State := ⟨212482,296068,⟨148034,98687,36901,9799,649,169,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st212994 : State := ⟨212994,296781,⟨148390,98927,36989,9827,649,169,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st213506 : State := ⟨213506,297500,⟨148750,99163,37075,9847,649,169,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st214018 : State := ⟨214018,298208,⟨149104,99401,37169,9871,653,169,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st214530 : State := ⟨214530,298922,⟨149461,99639,37259,9893,653,169,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st215042 : State := ⟨215042,299634,⟨149817,99877,37349,9917,653,173,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st215554 : State := ⟨215554,300350,⟨150175,100113,37435,9941,659,173,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st216066 : State := ⟨216066,301062,⟨150531,100353,37525,9961,659,173,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st216578 : State := ⟨216578,301774,⟨150887,100591,37615,9989,659,173,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st217090 : State := ⟨217090,302490,⟨151245,100827,37705,10007,661,173,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st217602 : State := ⟨217602,303200,⟨151600,101065,37795,10037,661,173,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st218114 : State := ⟨218114,303914,⟨151957,101303,37885,10061,661,173,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st218626 : State := ⟨218626,304630,⟨152315,101543,37967,10081,667,173,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st219138 : State := ⟨219138,70763,⟨152672,101779,38057,10109,667,173,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st219650 : State := ⟨219650,306060,⟨153030,102017,38143,10129,667,173,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st220162 : State := ⟨220162,306765,⟨153386,102255,38233,10153,671,173,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st220674 : State := ⟨220674,307486,⟨153743,102491,38323,10177,671,179,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st221186 : State := ⟨221186,308196,⟨154098,102731,38413,10201,671,179,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st221698 : State := ⟨221698,308910,⟨154455,102969,38503,10219,673,179,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st222210 : State := ⟨222210,309624,⟨154812,103207,38591,10247,673,179,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st222722 : State := ⟨222722,310338,⟨155169,103443,38677,10273,677,179,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st223234 : State := ⟨223234,311054,⟨155527,103683,38765,10291,677,179,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st223746 : State := ⟨223746,311763,⟨155882,103921,38857,10319,677,179,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st224258 : State := ⟨224258,312478,⟨156239,104157,38947,10339,683,179,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st224770 : State := ⟨224770,313192,⟨156596,104395,39037,10363,683,179,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st225282 : State := ⟨225282,313904,⟨156952,104633,39131,10387,683,179,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st225794 : State := ⟨225794,314618,⟨157309,104869,39217,10411,689,179,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st226306 : State := ⟨226306,315332,⟨157666,105109,39305,10433,689,179,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st226818 : State := ⟨226818,316046,⟨158023,105347,39391,10457,689,181,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st227330 : State := ⟨227330,316758,⟨158379,105585,39479,10483,691,181,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st227842 : State := ⟨227842,317469,⟨158736,105823,39571,10501,691,181,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st228354 : State := ⟨228354,318186,⟨159093,106059,39661,10529,691,181,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st228866 : State := ⟨228866,318898,⟨159449,106299,39749,10549,697,181,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st229378 : State := ⟨229378,319614,⟨159807,106537,39833,10577,697,181,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st229890 : State := ⟨229890,320328,⟨160164,106775,39919,10603,697,181,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st230402 : State := ⟨230402,200065,⟨160520,107011,40013,10627,701,181,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st230914 : State := ⟨230914,321752,⟨160876,107249,40105,10649,701,181,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st231426 : State := ⟨231426,322468,⟨161234,107487,40193,10669,701,181,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st231938 : State := ⟨231938,323180,⟨161590,107723,40283,10697,703,181,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st232450 : State := ⟨232450,323892,⟨161946,107963,40373,10717,703,191,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st232962 : State := ⟨232962,324602,⟨162301,108199,40469,10741,703,191,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st233474 : State := ⟨233474,325316,⟨162658,108437,40553,10769,709,191,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st233986 : State := ⟨233986,203195,⟨163016,108675,40639,10789,709,191,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st234498 : State := ⟨234498,326744,⟨163372,108913,40729,10813,713,191,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st235010 : State := ⟨235010,327458,⟨163729,109151,40819,10837,713,191,17,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st235522 : State := ⟨235522,328167,⟨164086,109389,40903,10861,713,191,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st236034 : State := ⟨236034,328881,⟨164441,109627,40997,10883,719,191,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st236546 : State := ⟨236546,329598,⟨164799,109863,41083,10909,719,191,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st237058 : State := ⟨237058,330312,⟨165156,110103,41171,10933,719,191,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st237570 : State := ⟨237570,331028,⟨165514,110339,41257,10957,727,191,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st238082 : State := ⟨238082,331740,⟨165870,110577,41347,10981,727,191,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st238594 : State := ⟨238594,332452,⟨166226,110817,41437,10999,727,193,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st239106 : State := ⟨239106,333166,⟨166583,111055,41521,11027,731,193,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st239618 : State := ⟨239618,333882,⟨166941,111291,41615,11047,731,193,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st240130 : State := ⟨240130,334593,⟨167296,111531,41705,11071,731,193,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st240642 : State := ⟨240642,335306,⟨167653,111767,41795,11093,733,193,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st241154 : State := ⟨241154,336018,⟨168009,112005,41885,11119,733,193,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st241666 : State := ⟨241666,336730,⟨168365,112243,41975,11147,733,193,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st242178 : State := ⟨242178,337448,⟨168724,112481,42059,11167,737,193,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st242690 : State := ⟨242690,338162,⟨169081,112719,42145,11191,737,193,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st243202 : State := ⟨243202,338871,⟨169438,112957,42235,11213,737,193,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st243714 : State := ⟨243714,339585,⟨169794,113195,42325,11237,739,193,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st244226 : State := ⟨244226,340299,⟨170150,113433,42413,11263,739,197,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st244738 : State := ⟨244738,341014,⟨170507,113669,42503,11287,743,197,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st245250 : State := ⟨245250,341728,⟨170864,113909,42589,11309,743,197,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st245762 : State := ⟨245762,342441,⟨171222,114147,42677,11329,743,197,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st246274 : State := ⟨246274,343152,⟨171576,114383,42773,11357,751,197,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st246786 : State := ⟨246786,343863,⟨171934,114621,42859,11381,751,197,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st247298 : State := ⟨247298,344580,⟨172290,114857,42953,11407,751,197,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st247810 : State := ⟨247810,345292,⟨172646,115095,43039,11431,757,197,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st248322 : State := ⟨248322,346008,⟨173004,115333,43129,11449,757,197,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st248834 : State := ⟨248834,346720,⟨173360,115571,43219,11477,757,197,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st249346 : State := ⟨249346,347433,⟨173718,115811,43301,11501,761,197,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st249858 : State := ⟨249858,348141,⟨174074,116047,43397,11521,761,197,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st250370 : State := ⟨250370,348862,⟨174431,116287,43481,11543,761,199,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st250882 : State := ⟨250882,349578,⟨174789,116523,43565,11569,767,199,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st251394 : State := ⟨251394,350290,⟨175145,116761,43657,11593,767,199,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st251906 : State := ⟨251906,351002,⟨175501,116999,43751,11617,767,199,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st252418 : State := ⟨252418,351714,⟨175857,117237,43837,11641,769,199,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st252930 : State := ⟨252930,352432,⟨176216,117475,43921,11663,769,199,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st253442 : State := ⟨253442,353139,⟨176570,117713,44015,11693,769,199,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st253954 : State := ⟨253954,353853,⟨176926,117951,44105,11717,773,199,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st254466 : State := ⟨254466,354570,⟨177285,118187,44191,11741,773,199,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st254978 : State := ⟨254978,221425,⟨177640,118425,44285,11767,773,199,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st255490 : State := ⟨255490,355992,⟨177996,118663,44375,11789,779,199,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st256002 : State := ⟨256002,356709,⟨178354,118903,44455,11809,779,211,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st256514 : State := ⟨256514,357424,⟨178712,119139,44543,11833,781,211,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st257026 : State := ⟨257026,358131,⟨179066,119377,44639,11861,781,211,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st257538 : State := ⟨257538,83167,⟨179424,119615,44725,11881,781,211,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st258050 : State := ⟨258050,359564,⟨179782,119853,44809,11903,787,211,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st258562 : State := ⟨258562,360276,⟨180138,120089,44903,11929,787,211,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st259074 : State := ⟨259074,360992,⟨180496,120329,44989,11951,787,211,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st259586 : State := ⟨259586,361706,⟨180853,120567,45073,11977,793,211,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st260098 : State := ⟨260098,362418,⟨181209,120803,45169,11999,793,211,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st260610 : State := ⟨260610,363129,⟨181566,121043,45257,12019,793,211,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st261122 : State := ⟨261122,363846,⟨181923,121281,45341,12047,797,211,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st261634 : State := ⟨261634,227135,⟨182280,121519,45427,12071,797,221,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def st262144 : State := ⟨262144,365270,⟨182635,121755,45521,12091,797,221,19,1⟩⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck514 : Reach st2 st514 := reach_run (k:=512) (code:=0x1411c41162082423098a0848c404444620938d046208882312118828c2111016208e282314045a08c14410462084829310638822c41050462088813120a20a30445c4118826442462082823109090d18828e202c4111046282) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck1026 : Reach st514 st1026 := reach_run (k:=512) (code:=0x23141011189034414608a3882310444118a022423102c88231051c2146202208b1041411990444118828e20a31021a428d8823c411620220a304471085882220a31041a09310414099208e28231302208b104441188223a04c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck1538 : Reach st1026 st1538 := reach_run (k:=512) (code:=0x41162823898462088828c4044126341050462823880b110441462042823104441a310d238508c4104846208886462088822c411c50462084424c40841162088a0c6209388231404411920d1890562088848c411c904e610888) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck2050 : Reach st1538 st2050 := reach_run (k:=512) (code:=0x4421a3120441462082828c41338824c4045046208240b10442146208e20930a2314119208c4118a0222346214c71016208881314105046208240b104724119a40450460888823141118231211c4146208222310484118842) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck2562 : Reach st2050 st2562 := reach_run (k:=512) (code:=0x118c10484620a38828c4046824c410484620888231111c44462121085882234118a0228231047105188c444246202208b10414118508e208c481104588645e208c21090462823934118822208c424104588388822c111c50462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck3074 : Reach st2562 st3074 := reach_run (k:=512) (code:=0x8231404444608a084c620888231411c411620824131051f1091880882664822e204c4111046243410464822208c412710462809208c2111046208d045188238824c4320a08cc848204c48110458813ae208c2111211880b290) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck3586 : Reach st3074 st3586 := reach_run (k:=512) (code:=0x41211882221346202b882310444118822202c441105188299c4058d0414118a0820a310444c231111c411890220931046212310444118848e231462088828c414104634045046204e240b10444118822208b104110593411c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck4098 : Reach st3586 st4098 := reach_run (k:=512) (code:=0x48471051886444098824c681314044126208e4823104441458830412620828230851c41a312044119208880b10444146208e2823084121a3105041462022093084714118821282310478823ac1104816208e44231404c822c46) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck4610 : Reach st4098 st4610 := reach_run (k:=512) (code:=0x12310468828c4044119208e280b1044411890220a3084688231045c44462025208c608242310444146208e208b10214119208208c4b02122310472411882234118a022223104121188e28e208c4411051882234058822208c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck5122 : Reach st4610 st5122 := reach_run (k:=512) (code:=0x1118a310471211b10444118908282308412058828e2189884220931041411883444116204e208b10444058824088c44110458234712118822208c444624266208280b1045c411884510518828202c411104628238824c4104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck5634 : Reach st5122 st5634 := reach_run (k:=512) (code:=0x42220a310410498820a08c411c9045880882d18222c4118822208c5047328231041051882120a3101084652c11c411882231098902208c84444118d049c4118a02482314104e05882220a3104710498d06828231411e204c48) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck6146 : Reach st5634 st6146 := reach_run (k:=512) (code:=0x2310444118824e208c50110918810908c462211231051c411882134118508208c48110518828e208c41110462223883458820848c42471051883110498820a04c41110746240b8822c4111046209910458808a08c411c4868c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck6658 : Reach st6146 st6658 := reach_run (k:=512) (code:=0x710918808822b10478823104441189035c4146208242310484118a022423104711118822204c50108458820a08cca08e208c4811049884d04118822208c50171411990412058828c4146202341262847141188220a23130822) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck7170 : Reach st6658 st7170 := reach_run (k:=512) (code:=0x10504620848231405c9046108898162220428c40441260d11c5046208882312118822c41110518823881316808a08c2860908c41110c8c904710498810a08c41d104462408888c411c4458c21110462120a08c41a0908c414) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck7682 : Reach st7170 st7682 := reach_run (k:=512) (code:=0xc411c21262042423141041a311044146208e2123104ca208c404411920824131051c411882220931046280b10445046208dc4468c411104620888231404e4116208e24231044411ac41041192048823141271823120441462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck8194 : Reach st7682 st8194 := reach_run (k:=512) (code:=0x2c44410462208848b18238908c41110462123c6a0998820a08c411710462408823241410162088d046c502714118420905623111046210a208c11171046208882312104146218910162093882314049a08c5046208c411105) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck8706 : Reach st8194 st8706 := reach_run (k:=512) (code:=0x1104588238a08c41a2204b1011111882888318824e208c50114118820908c41110262423884998820882c4119208c481a20a31051c4118822208e2810848c41110162234710462208822c41050466411104624238428c4111) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck9218 : Reach st8706 st9218 := reach_run (k:=512) (code:=0x20884231411994118820908c41471046b10111118822208c211104624238828c1111046341110462808428c40971308c41090518820824c74105016208e4823120a23146208be204c41108458d04714118220908c414044624) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck9730 : Reach st9218 st9730 := reach_run (k:=512) (code:=0x1192082d04628238823120441190990502620882231411c504620888231111e208c9062209310471405882220d1890820a310424118834a71046c4045046208240d62088828c411c4126208c42462220a08c4044146208b880b) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck10242 : Reach st9730 st10242 := reach_run (k:=512) (code:=0x1710462809208c4084416208d104621238824c4105046208882312044146208e690462088828c41050458c10484620a38828c4043a126208c48462088812c4c23846458822208c4120d08c501104988238848c411104628088) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck10754 : Reach st10242 st10754 := reach_run (k:=512) (code:=0x208280b10444118908e2311620822231049882314044119088e240b08444328c41041262082823268238508c404411608a220e310444118848e208b046824231050409888220a998864710462088823120441462088823104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck11266 : Reach st10754 st11266 := reach_run (k:=512) (code:=0x2310471045881090d1882220a3101104988238a08c4111411880888d18820908c4127104622098a118823c42462088848c411c444620888231410582312044146208e240b1a0828231404904620824230845c4146202231163) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck11778 : Reach st11266 st11778 := reach_run (k:=512) (code:=0x504648231046498110518828e208c41110462820a6118820842c4628e088c4811045882234118822208c4417104988720a08c4121046210883464a08e208c4111051920c6209308214118a08e088c48110518848202c413288) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck12290 : Reach st11778 st12290 := reach_run (k:=512) (code:=0x8a08c41b4712118822112310410498822208c50470846240d10458828c4118d0441098a08e48230844411882e810a3101104988238908cc822208c4828828c4106888c414710262108822c410484620888231109c6822c410) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck12802 : Reach st12290 st12802 := reach_run (k:=512) (code:=0x18a088c11888820a310444058424e208c5012411821226098822208b101710498d0414058848208c484460a31091c411842288231a08f10458820908c412710c8b10110498820a08c411109188238828c410a418c410904628) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck13314 : Reach st12802 st13314 := reach_run (k:=512) (code:=0x3458822202c424708458808824c4104446208823462423882324104251882984118808a08c411c487462088228c4044126208c502648238822c4044468c40a101620888231409c504620824231046444d1880a208c411c484) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck13826 : Reach st13314 st13826 := reach_run (k:=512) (code:=0x4e208c481104588c444118821208c9047141193041211b1048411882234116208e2823104441189c48c444620488231049c6823140450462042423118888231411c904620828231044411890210a310ca3880b10424118a082) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck14338 : Reach st13826 st14338 := reach_run (k:=512) (code:=0x2312118822208b104710462820a08c4d08282310111118828e20c58822208c5011049883412118824e21231014413310414118821208c4868e208c90444118824f08462809208c14471046208d10518820824c21050466c82) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck14850 : Reach st14338 st14850 := reach_run (k:=512) (code:=0x31085c41461082834610902231404c508c411c4846208884d18813e208b1024411948238e04c48110458821208c6822208c50471111882226058822088c441104988238848c411104621204c51882220531051c4118d046208b1) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck15362 : Reach st14850 st15362 := reach_run (k:=512) (code:=0x44610a082310851046208e2d0462088823120c8828c4312208c4127101622088748c50410462088822c90638424c410504628231068c48110458428e208c41110462420822c4104868c414710462208824c4118a08c411104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck15874 : Reach st15362 st15874 := reach_run (k:=512) (code:=0x8828c21471046208882310919208c4105046208e690518808824c410501610844231211c4146088d1046208a208c404a4118c11c48462088414c4044116341050464823822324c08888c41478823104468231205c50462082) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck16386 : Reach st15874 st16386 := reach_run (k:=512) (code:=0x82220a310110458d0414118822e208c481118a310410918822208c4744710518820848c41110c8c4862209304471409843445046202208c90444118824e208c5011045883411118822208c48471113310444118828208c48) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck16898 : Reach st16386 st16898 := reach_run (k:=512) (code:=0x8c904441188259c41262021423104121a310444146208e209310471205882228231011046b104712118822208c5043208c90411058828e208c501104584231091b104458231111c414620888231a09081314044116204e2413) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck17410 : Reach st16898 st17410 := reach_run (k:=512) (code:=0x822c4046823211050162088848c4c238888c4111046209310262808822c4c238908c4622208c9041045822234118a08e208c48110498820888c411102628647168231044409888820a310622093102714118822208c484788) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck17922 : Reach st17410 st17922 := reach_run (k:=512) (code:=0x41098b10424118a08e282310682113104442462022429cc411c4058822208c4868208b10244118424e208c50110918a08e208c411105188238824c4105016641208462408822c4268e34118821482310114118820908c4147) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck18434 : Reach st17922 st18434 := reach_run (k:=512) (code:=0x16208e2093104441194823c608c48110464814e208cba0888231110904610826446208b8228c40441263410504620888231051c4146208880b1054104634044116208e242310444328c4118824c410484628238823b110421462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck18946 : Reach st18434 st18946 := reach_run (k:=512) (code:=0x208c2110846280883458a08e208c4110451898410498820888c41471068c42110518848c411882651046204e208b084121188282053101104588238a08c4109411880848d18822208c412710462808822c41048162088223) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck19458 : Reach st18946 st19458 := reach_run (k:=512) (code:=0x2209310471411988444118908208b104744118822e20a3101141163041211882220a310471a09310414119208208c48108464828e208c4110d08c50110518220908c46239212310144118820a02c411102624238828c4322) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck19970 : Reach st19458 st19970 := reach_run (k:=512) (code:=0x3104444463410504620821231051c43916202209310278a08c41a2282310471111882120c98a090828c6022823104712118822208c441104b310410898a08e208c481a20a310504118820a08c504724118821208c2168c41462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck20482 : Reach st19970 st20482 := reach_run (k:=512) (code:=0x24c4118a08c904714118808822c411104620888231411cca08c408484620a084d1880a208c50471046208882312118822c41110163412708462208824c5041308c41110462823882324104816208882312044628c111c424) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck20994 : Reach st20482 st20994 := reach_run (k:=512) (code:=0x71a08c50114118823121188e2121231017104588223411b1410211890220a310c8b882310444118a02208c90444058888e205310622092c6082823104441a3324238422c21110462093e208c48114118223888698822208c4241) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck21506 : Reach st20994 st21506 := reach_run (k:=512) (code:=0x41090462088823120e9c414620824231048411888220a30491c405882344146208f10498820a02c504704462408828c4168208c411441188238a08b1820908c21110518808824c411c5046208882312c20848c4132202c412) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck22018 : Reach st21506 st22018 := reach_run (k:=512) (code:=0x2628238908c21110462220822c40441263411c5016208882312044624c41110518823882314044119208240b104443231211c412610828232682305118808888c411c50162088823108841160868481620a38248c405104cc) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck22530 : Reach st22018 st22530 := reach_run (k:=512) (code:=0x5046208883a3120a20a31091c40588262904e6202c4126208240d620a38823240441262082223620884231091c411ac411104620882231084c8232411c484620888231408411620888232904718231204411920888231a0884) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck23042 : Reach st22530 st23042 := reach_run (k:=512) (code:=0x8a8231c11c48262088822c4046824c410421628238a08c4c08888c41a8202c2111046280b882324104446231478822c404425188238d0462088823121041462082823104724118a024d04620888231044211890c5c4126088) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck23554 : Reach st23042 st23554 := reach_run (k:=512) (code:=0x620848131410411620a220c6209388231404504610d048162088248c411c412620822231044416312068822c409c424620888231410904620848231051c4146202209310262823320888231111c214620834251882082324) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck24066 : Reach st23554 st24066 := reach_run (k:=512) (code:=0x282310410518828e208c6902208b084111188228c118848e20a304444118824c4118a0248231045c4c0b1044414620420931a0828231411c411890210a31024405882288231a08e208b104121188282194620220931047141) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck24578 : Reach st24066 st24578 := reach_run (k:=512) (code:=0x238823120421462194101620884231211c4348c41110462088828c4044126208e280b104241a3121041162082228c41338908c4044126088f1211882221916208e20931046280b10504098842208cd20a3882310444118a027) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck25090 : Reach st24578 st25090 := reach_run (k:=512) (code:=0x162120823104688231111c41262042823320844231084414620a38823104510462082888c608240b1051c411882234126208212310444118908e22231044405882434118a02208b1047121188c44412620a310462088e82314) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck25602 : Reach st25090 st25602 := reach_run (k:=512) (code:=0x231209c4628c6822202c21110918d01141188238908c41110518820424c41050162344710498808822c414624318822208c50170a118820908c4111046280882664828e202c4111026240d10518422208c41270588c501104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck26114 : Reach st25602 st26114 := reach_run (k:=512) (code:=0x1206b10464828c4044126208e282310445308c410414608888231049c4118a02650462082423104420b4c411c4168c411104620848231204411608a388231a0888231211e208b044132231051c2146202208c5d04141188222) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck26626 : Reach st26114 st26626 := reach_run (k:=512) (code:=0x981111188238902c4111a08c50110518820844c41471091880a208c411f1681308444118908e208b10c8882310484118a02282310471411842220a31062209310414118423920d1884220a3109041188272882310471411882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck27138 : Reach st26626 st27138 := reach_run (k:=512) (code:=0x8c4111045882088998822208c504710462408824c411104620888231409c41190844823109a082314044126108e282310441118908c4146208348518828e208c40450458c10444620884231411c4126208212310445046c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck27650 : Reach st27138 st27650 := reach_run (k:=512) (code:=0x411620888231a093881311049046208c484620888232411c411934105016282042312044628c411c4416208882310845046108240b1051c4328c40441161441411843445046208e2223104441718824f10462808422c41a389) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck28162 : Reach st27650 st28162 := reach_run (k:=512) (code:=0x4471046223110498820a08c211104624238828c411101610a610462808822c411c4834c41110518808424c410424620938828c4044168c4105046208990462123990918820908c411084e9880a208c4447101628223046242) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck28674 : Reach st28162 st28674 := reach_run (k:=512) (code:=0xc909a3c4118822208c484714118420908c41404458808d04588238a08c4109046264111118812208c411710462208828c4104846231110462128e208c4104342c5046208c441111a310c8e212310424118a044d046208880b1) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck29186 : Reach st28674 st29186 := reach_run (k:=512) (code:=0x21918908e209310411118828208c42110458828e20c58822208c50162823106820a31045c1118902209304444118822208c4868e20a310424058822208c50110918a08e208c411d10262820824c4105046650471046240882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck29698 : Reach st29186 st29698 := reach_run (k:=512) (code:=0x444118824208c501141188238908c213220b462028823620828231411c98231204414620a082310442118a08e208b10444c231111c411620220931a04e282310444098908238a310444146208e20a31a0220a310412058821) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck30210 : Reach st29698 st30210 := reach_run (k:=512) (code:=0x62028823102712118822208c48478828c4320888c41270446280934118420908c411104622238824c4105046208883462408828c42471016209911118808a08c4104846208b8828c4044126208c50461088a08c411c4168c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck30722 : Reach st30210 st30722 := reach_run (k:=512) (code:=0x208c41110462809208c111104620b4710518808424c11050166411104624238828c4144504620c6208c5011412630938908c41110518820d0464820a08c9047141189c08888c21090162088342628238822c41048162314109) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck31234 : Reach st30722 st31234 := reach_run (k:=512) (code:=0x18824c41050462823842312044628c12410162088848c68238822c41048462088828c411104cc411c504620da2208c9041068b104510631049c4118902208c907412118822208c4247104cc90444118a08208c481a208b0851c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck31746 : Reach st31234 st31746 := reach_run (k:=512) (code:=0x22e208c4211051882084d1882220a310471045882314098908f10458808828c4147104620882346282194118820902c2147109a310108458822208c411104624238428c4111046341210462808422c411c5308c4109051882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck32258 : Reach st31746 st32258 := reach_run (k:=512) (code:=0x1262082823104428462611c4126208880b1044681314045046208e24231044424620a0823084468231111c1118902208b10ca3101620884231405c9d046204880b1110409890c44126208e2823104441a31104411620888231) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck32770 : Reach st32258 st32770 := reach_run (k:=512) (code:=0x8131411c504620684846209310464808826588238848c41110462420828c4104446208e282310849046208880b10468828c411c4116208282339410211890220a3109a3882310441446208f8508b1820908c4628e20a310108) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck33282 : Reach st32770 st33282 := reach_run (k:=512) (code:=0x88813141118231204411620a388230d61110462808888c410484621238828c40441263411e280b10444118908e23146208282310424118a02282310471211882211946202208b044141188691c4118902222310504118821) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck33794 : Reach st33282 st33794 := reach_run (k:=512) (code:=0x314049a08c284710162088828c4260822c4105026282388231204741462048823104ca208c405c5046208240d620a0812c4044126208e242310444118888c4468c4104216209388231404c822c41048262088828c411c50462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck34306 : Reach st33794 st34306 := reach_run (k:=512) (code:=0x111990444118908208c904688231411c2118902208b1046240b10444146208e34126108282325820a08c4c08422c111710462088e823140442462082223118a38822c40441162088d046c4111046240b882324091046208822) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck34818 : Reach st34306 st34818 := reach_run (k:=512) (code:=0x8282310412058822e21946202209310410918821282310470911882288318824208c50110458234712118821208b10478848c411104614238813120688a318828208c4105046280b8824c4111016208882312044126208e2) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck35330 : Reach st34818 st35330 := reach_run (k:=512) (code:=0x41171051880888d1b1046482310444118888e282310412118828204c688220a31047109188222c11884220a310444058e824e208c50124118a082611990424146208e208b1a0828230845882312044146212388231044414634) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck35842 : Reach st35330 st35842 := reach_run (k:=512) (code:=0x458220908c4622108b104712118820908c44404462408828c43239208c411104628231068b10444118488e208c507110464820a08c4111034c484710518422208c4132088b101111188238908c41110264820824c4118a02c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck36354 : Reach st35842 st36354 := reach_run (k:=512) (code:=0x421189035c4146088882310484118a0248231411c4118823440a62022093084141199411c211890220a310904058822882310472904630411058828f10462108d04588238a02c41110462410822c111104620938d04628088) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck36866 : Reach st36354 st36866 := reach_run (k:=512) (code:=0x82098858888208c44110498823884598822208c481118a310444119208e208c5a0228231041089842121c8b101710498820a08c41a220a310111118822e20c58822208c50414118820908c41471091880a20a66208c411842) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck37378 : Reach st36866 st37378 := reach_run (k:=512) (code:=0x68c481104988238848c4111046280882324104868c414710518808824c2098a02c41105118823888e8c4111016209310462809941188138908c411109a310504118820902c504710462408822c41048263411104622239208c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck37890 : Reach st37378 st37890 := reach_run (k:=512) (code:=0x1211882220a31046208b10214119208e2823130220931041091882234118848e28231021218b10444246202208ca411c68231044411890820a310c888231045c4118a02208b08478a08c41110a4620c710464820a08c41090) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck38402 : Reach st37890 st38402 := reach_run (k:=512) (code:=0x111118422208c212710462808828c41a090562088828c4147104cc21110162823e208c481d1051b104711118821204c50424118822208c2468e10a310108458820a08c411104624238822c4106a0a310410498809486463047) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck38914 : Reach st38402 st38914 := reach_run (k:=512) (code:=0x18828e08a310144118822202c5044608c484710518812208c6822208c5011046482392708c41110518820822c6820908c5047044622088c51882310b2310444118888e208b10412098828219188422093104714118834441162) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck39426 : Reach st38914 st39426 := reach_run (k:=512) (code:=0x22c410904620888231409c41a8c4111046208c90462231104988238a02c41110462420428c41110162226712118808848c4104868c411045188238822c41050262088848c680882334822e208c41110462823cca08c410481) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck39938 : Reach st39426 st39938 := reach_run (k:=512) (code:=0x44146202e208b08414119904241189022093109a3882310442118888108b1c4412118428e20a31011a0931041405882228231308e222310444058824208c501141182238848c4622208c48144118222346231049c41188422) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck40450 : Reach st39938 st40450 := reach_run (k:=512) (code:=0x208480b1411e20a31a02208b10471211882221918888208c50410918ba08e28231011045841088c98822208c50171411883410918828208b101104a6208e208c21110462434620a310212098824e108c50124118a08202c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck40962 : Reach st40450 st40962 := reach_run (k:=512) (code:=0x28c4042119208e28231044504620821346208880b1049c411884220930446242310444118d414710462088823290418231204414610a3882310441118a02482310244c231111c414620220931a04282310444118904e20a3) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck41474 : Reach st40962 st41474 := reach_run (k:=512) (code:=0x3880b10446823141028462082423118a38824c4051188c4111d04620888231211c414621911908c41210462408434588238888c4111046210b8822c41050462823883462408828c4241046209910458813882324130882c4111) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck41986 : Reach st41474 st41986 := reach_run (k:=512) (code:=0x42820998422204c50471046220d10458423c501620888138a08e48231044411882d04146202208c90471411990441118d204411620888231049c41462022822c608242310424146208e341262082823104584231204444608a) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck42498 : Reach st41986 st42498 := reach_run (k:=512) (code:=0x1b41270446280882324111308c411105188238824c1e88280b1410411890223116212388231044412634118848c408484620a38828c40441262086501620d1104648238888c4104862c41110462208822c50638848c41110462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck43010 : Reach st42498 st43010 := reach_run (k:=512) (code:=0x22c4118a08c4111034c481710498820888c413890458808a08c411c481ac41110518808824c4118a08c9047105188088232414101620848231405cc422c4104846208882d18808848c41471046208842312104116208880b) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck43522 : Reach st43010 st43522 := reach_run (k:=512) (code:=0x44146208e2888c6082423105041188223a09310471405882228231308f11118822208c411c9a08c50110498820908c411109188238822c1111a08c41110462408828c4328e208c21110262820a08c5046208c4447104648311) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck44034 : Reach st43522 st44034 := reach_run (k:=512) (code:=0x41050464d0414118808888c414ce208d8822208c5010a11883412118822e21231014413310412118822208c484710458820848c4126208c501241188238904c411a20a310110498820888c424710462408824c4106842c21) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck44546 : Reach st44034 st44546 := reach_run (k:=512) (code:=0x231404c824c411c4146208882e8c4119208c41110162a08e3068c48108464828208c6822208c504724118820908c41110458808824c34238a08c411104624208c46422220a3104710462808a08c211f1205882209946208e108b) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck45058 : Reach st44546 st45058 := reach_run (k:=512) (code:=0x68231044411890220a310e410918824e108c5011682305104118822208b106538824c41c14118a08f1026240898518448e208c4132208c9041045882090d18828e20a310108498820884c4111046210b882d18822208c41210) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck45570 : Reach st45058 st45570 := reach_run (k:=512) (code:=0x2222310412118824e208c44110498220842cc822208c48471045882344118822208c421141188238908c41110518820d0498820a08c4847104626210911882324118822208c444714118820902c4621212310110546208e) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck46082 : Reach st45570 st46082 := reach_run (k:=512) (code:=0x188239208c48111c518824202c41110258d04710498820908c414611918a02208c904714118822088c4241045842228318824e088c501104588668242310444246208e209310224118a08204c481a208b104711118822208c5) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck46594 : Reach st46082 st46594 := reach_run (k:=512) (code:=0x5046208243a3104410a6208e34126208c50161088a08c4044468c41471046208882312105046208220b1051c4118d0842116208bc4118a088c118904e20a310444118824208c50110458a08e26118822208b10110498d04141) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck47106 : Reach st46594 st47106 := reach_run (k:=512) (code:=0x22208c484710464820908c4127e34098a0228231047110584c444118a08222310410918848e208c4811051886444118822204c5047168231041411882120a3101104984238a08c4110868c414620a305888823241338848c404) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck47618 : Reach st47106 st47618 := reach_run (k:=512) (code:=0x8874121188222123101104cb0c88b88231044111890d0414620888231049c4118a0220931049882310468828c411c411620428233282082312044146208e24231044411888220a2c60824231045c411884234126208281310) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck48130 : Reach st47618 st48130 := reach_run (k:=512) (code:=0x2311042146208b880b1a088823109041162088984622238828c4044126208282310444118902e231262088828c4104118b4042846208e242310442146208f10498820a08c5a08e208c421104988208a318822208c50471046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck48642 : Reach st48130 st48642 := reach_run (k:=512) (code:=0x38a08c4111046213110498820a08c41271068c48110518820a08c410a411881394823182082d18828108c501104582238a08c41110462808828c4111046208e48231104d94118820908c41110463484712118822208ca4118e) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck49154 : Reach st48642 st49154 := reach_run (k:=512) (code:=0x4241051881344146208e282310114116304121188222053101710498820a08c50410462641105188238848c4111a08c5046208b10412098828e212310144118820b4118822208c48471045886444118422208c4411111882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck49666 : Reach st49154 st49666 := reach_run (k:=512) (code:=0xb1051c4328c4044116208c504620d1141188238422c411104620888231204424620d1c48462084448c405104cc41110462823882312044119208220b10442118a08e48230844405884d1e08a3101104988238a08ce4111046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck50178 : Reach st49666 st50178 := reach_run (k:=512) (code:=0x888d18822202c41108462823994118220908c4141051880a20a310471046282230262423e208b10444118d049c4118a02282310412118422208c481710458d0411118823441188422314621238823084510463a08282310412) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck50690 : Reach st50178 st50690 := reach_run (k:=512) (code:=0x231110462223882324104348c50410462408822c411c9026208882314049a08c411101622238828c4188824c410424620888231211c4146208220b1093310462808a08c411c4268c41110298820824c4105046208e4812c40) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck51202 : Reach st50690 st51202 := reach_run (k:=512) (code:=0xa36208212310414118a02209992823882310444118a02c411920828233142388231204414611341016208a208c411c504608824231044211884234116204e2823104450462610444620888231049c74118a02208b04478904c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck51714 : Reach st51202 st51714 := reach_run (k:=512) (code:=0x204b1013208b1a08e24231044411888220a310444056208e208c4d02108b1041111882221946208e209310414118822088c44110458852388318822208c5041411883412118828e2123101121398820a08c4109046240d710) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck52226 : Reach st51714 st52226 := reach_run (k:=512) (code:=0x28e202c4132882310478a08c4104846108b882312044126208c504620888231111c45a318820a08c41110462108a08c411c484620848231a128208c411101628238c8462408828c1146208c4111046280b8828c4111308c444) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck52738 : Reach st52226 st52738 := reach_run (k:=512) (code:=0x62023411610828231047211189022223102841188220d11b1411c50462082423118a31091880a208c411c504620d110462420822c4320908c21271026280883518810848c41108518a0e38824c4105026142083462408828c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck53250 : Reach st52738 st53250 := reach_run (k:=512) (code:=0x3161093882310845046208242310444246205388266208220b104441188834411620a3882310444118a082423104440988269c414620221926208e2823320888231211c4126208e882310424118a0228232608e240b1044414) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck53762 : Reach st53250 st53762 := reach_run (k:=512) (code:=0x144118820888c411104624238828c4104846341278823140490462823898162088428c410411908828131045c4118905118a31024411882220931a08e208b10412118821088c901104988238848c41a228231016222310411) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck54274 : Reach st53762 st54274 := reach_run (k:=512) (code:=0x822208c504714118820a08c41110518831104588238908c4111068c44410464810848c4129c4118808a08c11189035882220a310471045882314118a08208c901111d18828e208c2111046280990458820908c4147109a310) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck54786 : Reach st54274 st54786 := reach_run (k:=512) (code:=0x12620828231111882312044c28c411ae208c41144118820a1231820908c414710518808824c4105046208882312c238823241110462090d0462808a08c211c484623888248c40510461048d0462123882312044146098a1046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck55298 : Reach st54786 st55298 := reach_run (k:=512) (code:=0x2108c501141188238902c41110ca310210498820a08c35a11c4126202c4446208bc4118822208c50471091843412118828088c481104b3104711118822208c42108518822208c412704462808822c5041046208d1045882388) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck55810 : Reach st55298 st55810 := reach_run (k:=512) (code:=0x238a08c4111049882082698820904c41171026280994118820908c41110458828e2c118822208c2844608c48108518828e202c6822208d8908c904620889c231091c409888220931a08280b10424118848e231162088823104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck56322 : Reach st55810 st56322 := reach_run (k:=512) (code:=0x18a082093104121188c51c4246202208c90462d04620848231211c4146208882310481118a0221a4620a388231044214620c44126204280b1411c11d1890220a31042411882644246208e2823104121a31051f10462208822c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck56834 : Reach st56322 st56834 := reach_run (k:=512) (code:=0x98a08e208c481a20a310444118822208c484724118822208c41410462108824c411c5046641110462413c4146208d101622238a08c404ca08b1820908c21110518823868498820a08c4111045898110918828e208c411104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck57346 : Reach st56834 st57346 := reach_run (k:=512) (code:=0x2482310424c2308444146208e20931a08220b1410411890220a310471211882288231a0220a310412118823921918822208b1041091883a2108c42471045822888318824c4118a022823106d1c48262088848c41a0824c2091) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck57858 : Reach st57346 st57858 := reach_run (k:=512) (code:=0x2208d18908e20a31044414620a61046202282308271211882208a310162093044621231411c50462022234620a080b10444118888e720a310410858822208c684288231049c40988222c118902c414620888231049c4118a0) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck58370 : Reach st57858 st58370 := reach_run (k:=512) (code:=0x231820908c41410518808684628238a02c41110462408888c411101620938d0462808448c410484623111091880b8822c41044462823c4118902209310ca3882310444118a084d04620888231051c4116202208c8841406b1) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck58882 : Reach st58370 st58882 := reach_run (k:=512) (code:=0x8231204444620a8e20c6208482311058822c410484620a384231085104cc11110462088823121a38828c411104620888138a06490460a23880b1046881324044126208242332823841312044116208c444620888231091ca4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck59394 : Reach st58882 st59394 := reach_run (k:=512) (code:=0x11c4816208824d1880a208c4104246208b88231104414620821231a08a20a310639208c1111304c4446204b10110498e8238a08c411104624208c51822220a3104710462d0111118820902c411105188238824c410504620d2) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck59906 : Reach st59394 st59906 := reach_run (k:=512) (code:=0xc484610a310c888231049c4118a0221231050411b104442918831c41262082823104441a312044119208e282310451046208208b0841086b104724146202209310478a08c411141188238828c409104620904231404ca08c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck60418 : Reach st59906 st60418 := reach_run (k:=512) (code:=0x246208d710518808824c410504620888131205c4116208d102620888231084a4118c11c4846208882312107411620422231051c411899308888c41110462088d04628138a08c41048161084848c4044446208e2d046208882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck60930 : Reach st60418 st60930 := reach_run (k:=512) (code:=0x446232124101620888231405c5046204240b10444328c4044118a08e282308688a08c4104116208488e31049c4118a0228231068c48461088848c4147104cc4105016208482312044146208e220b10444118a0222230441) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck61442 : Reach st60930 st61442 := reach_run (k:=512) (code:=0x620888231411c4119088282312118822c4044468c2147102620882231410c82324104816208b8828c4051046208880b141118231211c414610848231a09082314044116208e2423104441188b05e20931a0821231045c41189) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck61954 : Reach st61442 st61954 := reach_run (k:=512) (code:=0x88c4111046208882314c08a08c411c4416231110462121208c2111a08c411710462408822c43947c4118822208c50470b4231041091888820a310621093104714118822208c48110518822208c505338d0462022093104121a) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck62466 : Reach st61954 st62466 := reach_run (k:=512) (code:=0x3c4246202208ac411c4118822208c486820a310424098822e208c50124118820a08c411d104624238822c4105046650408462208828c111c6a08c4111046212314118820908c4147102988311a09310412118822208c9304e2) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck62978 : Reach st62466 st62978 := reach_run (k:=512) (code:=0x20a3882310424118a08482310212c231111c414620220931a08c424620884231211c41460882428c41011188d044119204e212310444328c4044119208280b1411c504620222231050416310444118a08e282310682423085) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck63490 : Reach st62978 st63490 := reach_run (k:=512) (code:=0x22c408411620828231411c41a3110441461088823084c8a08c411c5046208240eb10504146202209310471a82310441446202209a620888231049c4118a02208c90412118822208d620a3882308c888231044622312044116) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck64002 : Reach st63490 st64002 := reach_run (k:=512) (code:=0x280b10472484620228231608f12118822105310171a09310411119208208c5381111188238848c4111a04c50110464820908c4622e21233202282310414058822208c48471051886411118824c41188424d0462823882310444) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck64514 : Reach st64002 st64514 := reach_run (k:=512) (code:=0x2208b1041205883444118888e20a30451106310484118a022823104712098822208b10462099620488231411c111890344146205082308444118a08e208b1044411882368822c4044126208e28233208882312104146208) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck65026 : Reach st64514 st65026 := reach_run (k:=512) (code:=0x310441118a08e64246208242308504268c40441298823882314111c118902208c90424118d049c4118a02109308904c2310441146208e209310414118828e208c4811188c9049c411882288231a08282310412118428e20a31) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck65538 : Reach st65026 st65538 := reach_run (k:=512) (code:=0x8d882234118a08205989184414621947104620888231411e20e8b10444118888e208c486220931041411882220d18848e20a308444118822208b1011411882389035882220a31040849882314119208e282310108518822c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck66050 : Reach st65538 st66050 := reach_run (k:=512) (code:=0x4208c501241188238888c411a20a31011045883414118508e204c4828828c4106a08c411104621238a08c9820908c4116208c901104642238a08c4109045898411118822202c41270d08c48114118220908c41110462228e2) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck66562 : Reach st66050 st66562 := reach_run (k:=512) (code:=0xd04714118822208c4816231461088828c411c44463a022823104121188224a198c405c411620428231069250462022223104724118822208c5041045883412118828e108c4411053310410918822088c484710518820a04c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck67074 : Reach st66562 st67074 := reach_run (k:=512) (code:=0x2312044116208221a620a3882310844126208e282310445046208e20b4620888231049e208c5013209310471211882220a310212118822208c28471608c48110518822208c6822208c501710498820908c41110462408824c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck67586 : Reach st67074 st67586 := reach_run (k:=512) (code:=0x14098848e0a231302222308444118822208c504710458820908c462120a3101441182238b4118822108c48410518220908c412710e4628093411882311118822204b1a0c5c212620821231410411890220a31091c405882644) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck68098 : Reach st67586 st68098 := reach_run (k:=512) (code:=0x1011411881a12118822208c4447104e64820a08c4116208c481a208b104712118821208c44410518420848c414710462808822c11050166411104624238822c411a208c90504118808a08c411c484620888231091f1a093102) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck68610 : Reach st68098 st68610 := reach_run (k:=512) (code:=0xc4244608c484710518822204c741050462808422c411c4b08c41110462420824c6820a08c411710462408828c41178823104441163411c4119208240b10484328c4044126088e282310445188c404412620a220c6208b88231) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck69122 : Reach st68610 st69122 := reach_run (k:=512) (code:=0x1a2c4104246208898518808824c111c5046208883462420828c411104610967104988c114118820888c4111046210b8824c4118a08c4121046240882d188238888c4111046281314118820908c41471046342144118d04441) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck69634 : Reach st69122 st69634 := reach_run (k:=512) (code:=0x22208c481105188238e848c41112118820a0a31820904c414704462808d049882314118422208c481711118822208c2121a08c501104588238908c4622204c90144118820a08c411c90462408828c4328208d8821208c48471) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck70146 : Reach st69634 st70146 := reach_run (k:=512) (code:=0x208e24230844438a62082093104141188d11c4118a02208c90410963104464231405c5046108242310501246202882662123882362088823121a3c411620888231049c4118a0220a310424058821a4146208e208b1041209990) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck70658 : Reach st70146 st70658 := reach_run (k:=512) (code:=0x24c4104168c4104446209388231404ca08c4104246208882d18828e208c410441620a08231084414620a388231a088823140490462082584622238828c4044116208282310444118902e1314620888231111882311a08a08c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck71170 : Reach st70658 st71170 := reach_run (k:=512) (code:=0x4816238a38848c40510462088d04610884231211c411621891046209082314045046209388231044429188318824c4105046208e59068c48110458221208c411085188238a08c1104868c41110518808824c411c484620888) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck71682 : Reach st71170 st71682 := reach_run (k:=512) (code:=0x2074414610a3104620882231411c9046208880b10434228c4044126204e280b1044411890220a310434823105471046202208b1604242310441118888e209a620821232411e2823130222230851c411882234118a022823044) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck72194 : Reach st71682 st72194 := reach_run (k:=512) (code:=0x118822208c424710498d0414118a08208c4811188c9091c4058822208c42114118820908c414710ca310110498820a02c41a22823104710918822208c41110462808424c41a38908c4110846282082664222208c411710462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck72706 : Reach st72194 st72706 := reach_run (k:=512) (code:=0x1c41462088828c4130824c4044116208e2434620848231044411620822232411c21192022234620a082310444118a08e64126208240b105188131205105188238823141118231110411620828231a09388231084904620822) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck73218 : Reach st72706 st73218 := reach_run (k:=512) (code:=0x1208518808d04988238a08c411104589846108b084121188239208c44110518820908c2622212310171045882234098822108c48110518828e208c4111046282134118822208c2147104588311049b10478a08c41110746242) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck73730 : Reach st73218 st73730 := reach_run (k:=512) (code:=0x62148e20c62088823140428462068484610a38848c4044116208882314188823121a38822c41110461093e208c50110464a08e208c41110518820824c41050466504704462408828c111a208c41110458823948231c0848462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck74242 : Reach st73730 st74242 := reach_run (k:=512) (code:=0x1134620a3c411b0442411948238c11884220a310504118822208c50472411882226118822208c90110498d04711058822204c41410518820848c4147104621a1141188231211882221916204e2093104140992082823101111) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck74754 : Reach st74242 st74754 := reach_run (k:=512) (code:=0x821231049c41188822d046282081310444116208e209308414118822c41a312044146088b880b084ca208c4104446208212310ca38828c4044126208c50462088822c411c4468c410441620842231404e5046208e240b1044) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck75266 : Reach st74754 st75266 := reach_run (k:=512) (code:=0x26202208b1041411990444098908e10a310444118822209310111118c8471211842208a31041a09310414058a08e208c48111118810908c4111a08c504710498820902c4628208c90110458822e3a08c41090462208823243) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck75778 : Reach st75266 st75778 := reach_run (k:=512) (code:=0x462088823134238a08c110481620a3c41188822093104711118834441188482223104441631045c4118a02208b10412118822212310272413310424118a08208c481a10a31051c41188c444118a08c42462088823111a3881) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck76290 : Reach st75778 st76290 := reach_run (k:=512) (code:=0x1c4126208c50461084288c404411620a3882310444118a086504610824231045c411ac4051046208c501620848131211c411620888231a090423140490460893898462088423240441193a0828231045c412632044628c4111) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck76802 : Reach st76290 st76802 := reach_run (k:=512) (code:=0x931a08c50114118823890562088848c4106a08c1091a08c504704462408822c4320848c411104628238828c4104816208882311188824c411c42462084834624238828c4111016209cae208c4045046208243462088828c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck77314 : Reach st76802 st77314 := reach_run (k:=512) (code:=0x658822e208c21110462408822c411104620938423140490462823c412630468822c411c212620828236222082312044146213471046208a208c40441163210481620a38823140441191082823084441462611c444610888231) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck77826 : Reach st77314 st77826 := reach_run (k:=512) (code:=0x82314049046208242310472411620220931a04282310444118908e23146088880b10444118a02282310471205882221934c4118824c41050462d04710464808888c4104871620888231211c411920d044462088823140441) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck78338 : Reach st77826 st78338 := reach_run (k:=512) (code:=0x1050162823882312044146208c4816209890518823882324104268c414104620888232411c50262088822c4044468c4111046641271046280990458420884c211109d188238888c1091046208a30462408824c414710463411) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck78850 : Reach st78338 st78850 := reach_run (k:=512) (code:=0xb1010a118820908c411105188238d0498820a08c90414118981104988238902c41110462823c4119208240b118a38848c40448461088d04620882236220b8828c41110262088823140441a8c411c4846208885231060824c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck79362 : Reach st78850 st79362 := reach_run (k:=512) (code:=0x10462088822c411c411620a220c6209081332808a08c41a38902c41110464808824c41110162823882312068828c410444620888231085c9046208480b111d1882310844116208e28233208882312104146208d10518823882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck79874 : Reach st79362 st79874 := reach_run (k:=512) (code:=0xe208b1041213310424168c4051051882388231411182312118822c41110461093842314049046208898462088228c411c4119341050462088823120447146208e2823104441163410504620824231045c2314c4068824c109f1) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck80386 : Reach st79874 st80386 := reach_run (k:=512) (code:=0x282082312044119219171046208882310849a08c211104622238228c40441262082823104441a31211c414620488231094cf1046202282308938902c41110518820824c4118908c41171046220888d18820848c4110446282) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck80898 : Reach st80386 st80898 := reach_run (k:=512) (code:=0x8c411c4216208d10462408822c41044466414710462108822c414104620888231405c41158c104246208882311046824c411c50462088822c4e08444620822131049c682314044246208c4846231110918823882324105046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck81410 : Reach st80898 st81410 := reach_run (k:=512) (code:=0x11046c481118a308444118422e20a31a02282304412058822208c904710498820a02c41a325046202222310a47106310442118a082123103a12118828e208b1014413310444118822204c4868e20a310424058824208c50114) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck81922 : Reach st81410 st81922 := reach_run (k:=512) (code:=0x8240d620a3710518808824c4098a08c411141188238822c410904620888131404ca08c211c484620888231a220824c41110c2c504710462408828c4147880b1a0888231411c41192088984620a0828c4042116208e2823084) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck82434 : Reach st81922 st82434 := reach_run (k:=512) (code:=0x264111118820a08c4111a08c424714118820902c41462123101084648238b4118822208c4841051886444118824e108c501107498822208c41110462d118e208c90414058a0820d1890220a310993882310444446208c28462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck82946 : Reach st82434 st82946 := reach_run (k:=512) (code:=0x2118821208b1047104b310444118822108c48110518228e208c41110262820422c41110462234708458808824c4118882ce411104624238828c411a202c4141046240882325823893118822208c42110498510504648238823) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck83458 : Reach st82946 st83458 := reach_run (k:=512) (code:=0x1c41462088981634126208c441104988138848c41110462820822c6820904c5047104624088c518822208c410904648238a08c410484610a086518808824c411c504620d108518823c444620888231049c1118a02282310682) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck83970 : Reach st83458 st83970 := reach_run (k:=512) (code:=0x41110518831104988238a04c41110462420824c41110462096710462808a08c4104868c211105188238824c211c50462090288c4044468c4147104610888231404ca08c408484620a38814c4051046208482310911823121) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck84482 : Reach st83970 st84482 := reach_run (k:=512) (code:=0x8c409c6848c41110258820888c410484620a3882324046822c410a602d8822208c4b02e2223104111188241d08c421109188238908c4622208b1046112310411a231411c411890220a31188212310444118a08e168462088823) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck84994 : Reach st84482 st84994 := reach_run (k:=512) (code:=0x21918882208b10414098822e2823101104648523106310444118a08e22231068242310504268c405104f31211c4118822208c481a208b104121184239208c50110458848208c4108851880b8824c1105046641178823108441) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck85506 : Reach st84994 st85506 := reach_run (k:=512) (code:=0x412118822e208c50111118420828c411109a31051c4118822208ca410608c48108518814e208c741108462823e222310412c231111c411620220931a08240b10444118888e20a31041091882288231a021093104712058822) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck86018 : Reach st85506 st86018 := reach_run (k:=512) (code:=0x6240a208c411e222310444118908e20a310c8880b1048411890220d16282388231044411888e2209310414118a08e20d18842108b10424118826ca208c411c4246208241308518828c4044126208e280b10444118a02208cd2) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck86530 : Reach st86018 st86530 := reach_run (k:=512) (code:=0x82310444118a02e48231041111882682146202208b10471411990421118888c41462088814c411c424620228231888242310444146208e3411620828231044413312044446208e212310446823141050462082423118a3882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck87042 : Reach st86530 st87042 := reach_run (k:=512) (code:=0x8e2093104c24230a10411890223116208e482310444118b404504620824231051c4391888220931041091883444116202e20a31044418b10444118a022823104710918822208b104104b3104120584239208c481a20a31042) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck87554 : Reach st87042 st87554 := reach_run (k:=512) (code:=0x41210462108a08c411c4468c41110462823c2116208c424622238a08c40444746208482310444118a08e64126208241310444118d40441194823880b1044411890820a308444118d049c1118a0248236208c9302c411105188) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck88066 : Reach st87554 st88066 := reach_run (k:=512) (code:=0x8b04471411882214231302222304444118824e34118888a208c418240b104441a4c414710462048d046282310462408828c4328e202c41110462820a08c4084446208b882310988824c41050162088834624138822c4084846) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck88578 : Reach st88066 st88578 := reach_run (k:=512) (code:=0x44118888c424610d04216208b8822c405104cc41110162088823121d1c4126108882310444118902208b1411c405842344146202208c90414118848e088c4811051882d1c41188228823104714118b0212118828208c44110) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck89090 : Reach st88578 st89090 := reach_run (k:=512) (code:=0x111046208b8b04624088232414101634111046281388232411138462223c414620220930d08e28231044111890823146219110158823822314044119204242310444328c411c2126208280b26820a08c4044116208e2423104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck89602 : Reach st89090 st89602 := reach_run (k:=512) (code:=0x1314049a08c41110462088814b10638824c4105016208882312044146208e2223104c8823109050462082434620a38828c4044116208c504610888231211c4468c411104620908231104ca08c411c48462088228c40441262) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck90114 : Reach st89602 st90114 := reach_run (k:=512) (code:=0x10466411104624238828c411a202c4846209310110a4638238908c41090518820d0498820a08c90471045898111118820a02c410884628238a08c410484623140491880a20a311c471a08c41110462408822c21110462093883) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck90626 : Reach st90114 st90626 := reach_run (k:=512) (code:=0x238a08c4c20908c41104ca3101104588238a08c41d114118810488c40a4418c412710262808822c41a3c484610888232411c41262082423111041188834414620a3882310444118a02282310444098828e3414620220931041) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck91138 : Reach st90626 st91138 := reach_run (k:=512) (code:=0x31051f1046210882d18828e208c41110462810a08c410444620a3884d18809208c41048462088b046240b8428c4104446209082310844246208e262262088828c4118822c6820a08c50471046240882324241026208a208c68) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck91650 : Reach st91138 st91650 := reach_run (k:=512) (code:=0x119108e242311888822c41410462088e82310472411890220a3191946208c411142362823934118222202c44410518808824c411c5046208883462408828c41110158826704464808822c408484620888231205c4116208c504) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck92162 : Reach st91650 st92162 := reach_run (k:=512) (code:=0x8823121a0828c4109016208b88238a0220a31044405882344118888e2093104109199410211884220a31051c405882220931047948231820908c414710518808d0458820a08c211044624238822c41110462088d04628088) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck92674 : Reach st92162 st92674 := reach_run (k:=512) (code:=0x4104b08c444710462408424c110504620884231211c4628c4105046208482310d08824c411c4846208882310844126611050464d04710464808888c2290418c411044628238822c410484620a310918809209988138888c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck93186 : Reach st92674 st93186 := reach_run (k:=512) (code:=0x1a3120441460888823104e41118a02e2823104121a310504314c4044126208e280b10444119208c41161088823104724098902642462082223104688231a128e208c4111016208882312044146208e48231a08882314109046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck93698 : Reach st93186 st93698 := reach_run (k:=512) (code:=0x6212310444116208e3a093104140988482823130222231051c411882234118a02282310412118824e21231011045882234118822204c48471051886444118823c90462808822c411c5046208485231060824c4105046282384) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck94210 : Reach st93698 st94210 := reach_run (k:=512) (code:=0x28238824c410424620882231404411908d1c48462088848c404284cc2111016282388231204414620a082308444118a02e482310244118823441462022093104714058822208c44408518820d2118908e208c44110518b04) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck94722 : Reach st94210 st94722 := reach_run (k:=512) (code:=0x2310504119d2022828c411c4098a088c11890220a310211118d049c682314044119208242310444116204e20931a0828231411882312044628d8848e208c41108462820508c410484620a3886518808822c410444620d11046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck95234 : Reach st94722 st95234 := reach_run (k:=512) (code:=0x414621ca3882308444118888c41a2c411104621238828c418a20c98820a02c411104624238828c4104246109890462808a08c411c4268c41108518820822c1105046208e4848c4044468c1097882310444098a08e6504620824) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck95746 : Reach st95234 st95746 := reach_run (k:=512) (code:=0x88222c4044126208282332823882312044146213410162088848c411c5046208240b10688828c4046824c411c4846208882312c20428c41042462093882314044119208241311888848c411c42462088d01628208231204) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck96258 : Reach st95746 st96258 := reach_run (k:=512) (code:=0x16208880ac41471046340450462082423104443232411c4116208282310445046202122310527106310444118a082864620d0481620a3882311044126208c50462088823108d3882324111046209082362809208c211710462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck96770 : Reach st96258 st96770 := reach_run (k:=512) (code:=0x208b101104984231411882128231047111a310444098824c2118a02208b0447121188220934620a082310444118a08e3109890220a310444118821208c5047141188222611888820a310110498d04711058422204c424788e2) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck97282 : Reach st96770 st97282 := reach_run (k:=512) (code:=0x90162088d04628238a08c4104846231110462208822c411c424610888231210411921911046208b882314049a08c5047c4118822208b104710498820a08c2841068c421118a31091c411882644116202208b104121d18824dc) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck97794 : Reach st97282 st97794 := reach_run (k:=512) (code:=0x82389893310444058888f1046240d105188238902c41110462820824c41044162234710462808823241042466411104624238828c21042518820888c40441458c11c44262088828c4118d0498810a02c411714118808888c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck98306 : Reach st97794 st98306 := reach_run (k:=512) (code:=0x18d0424118a0248230845c4c231a088d0298820422c11050462823882312042628c4246208c41110462684714118820882c41410462108824c411c501620d110462408888c4111118c412710462808822c41d048462088828c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck98818 : Reach st98306 st98818 := reach_run (k:=512) (code:=0x2116208e2813104441a3120441462084823104a71046202208b104121a361088828c411c4126208c50462120828c4044126088b880b10444118a02641162082423104724268c40441192088823104472118908e20a3104121) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck99330 : Reach st98818 st99330 := reach_run (k:=512) (code:=0x4441188882823260424231051c4118842209310278a08c41104462621711118821202c4121a08c501141188138908c4111091880a208c4105a08c504710462408822c4320908c41110462223883518822208c4116208b1062) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck99842 : Reach st99330 st99842 := reach_run (k:=512) (code:=0x58820a08c9a08e208c48111118822208c411104621238822c41a0908c4141025880a20a66208e202c411104624233208b10444118824e208c48112118822208c411a20a3104708498820a08ce41110462408822c4268e208c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck100354 : Reach st99842 st100354 := reach_run (k:=512) (code:=0x231404c888c4118908c4111051880ae208c41110162090b0262408828c211c5016341090462808828c4104846208e4428c4044126c1a20a08c4111026240b88c51881220a310470c88c4741141188238902c41104c8c904104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck100866 : Reach st100354 st100866 := reach_run (k:=512) (code:=0x5a08c411104624238828c40850262090823140441a2c111c90462088814c4163c411920828231411c411888220a31041091882644116208e28231041206b08444146208c4126208e282310445046208208d620888230849c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck101378 : Reach st100866 st101378 := reach_run (k:=512) (code:=0x4ce48231021411882820a3101104588238a08cc822208c48108518221a4118822b882310110498820908c411105188238d0458820908c9046208c530222231047111184223a08c5041411842090e8c4628e09231014411882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck101890 : Reach st101378 st101890 := reach_run (k:=512) (code:=0xb1042411890220a31091c411882224231a08c4119088240b1045c4328c4044126208282310444126202e21230844416310444118a02208b0468e240b1044411890a0827310410918a08e208c421a20a310444118822208c5) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck102402 : Reach st101890 st102402 := reach_run (k:=512) (code:=0xa08c411c4846208882311044126208c424624238a08c418888d18828204c411104628238508c110484620a3c4168c4042446208b8823104464231210414620888231049c4118a02482310412c2310444146208e208b1a0828) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck102914 : Reach st102402 st102914 := reach_run (k:=512) (code:=0x888231211f10918822208c41271a08c50114118820902c4622208c484710464820a08c41110462208828c2322e208c411104621205a118822208c4447105188388824c4098a02c4109068c482710464822202c50530823101) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck103426 : Reach st102914 st103426 := reach_run (k:=512) (code:=0x31041214628238c1262022099620821231044211890d1c412620888231049822312049046208e22231046882310904126208280b3208e482312044146208e882310444126208e28231608241310504146c4043424c411c50462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck103938 : Reach st103426 st103938 := reach_run (k:=512) (code:=0x462408828c41410463411102628239208c4104c88c21110518808824c411c4246208882312104628c41048162094e208c6808822c411e2684620848231085c41162082823106888231104414608a38831620848231404414) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck104450 : Reach st103938 st104450 := reach_run (k:=512) (code:=0x48462088852310638824c2085016208823462408822c411c4246208a208c41050462082434620a38828c4044118a08c50262088422c411c411d6208242310484118a304c828c411c4216208884d1880ac4118822204c50471) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck104962 : Reach st104450 st104962 := reach_run (k:=512) (code:=0x984708518220d1118822088c4212904630471205882208a310210498820a08c411714118981111188496208c4111a08c50470a118820908c47121091880a208c411c9a08c41110462408824c4322202c412710462808823241) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck105474 : Reach st104962 st105474 := reach_run (k:=512) (code:=0x8c414621946202208c90271411883444116208222310414118824e208c501104988341205882211231047104b304444058828208c48110464828e208c4111026280bc9046261110162234710264808822c210504620888231) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck105986 : Reach st105474 st105986 := reach_run (k:=512) (code:=0x223462053882310444118a086504620824231051c41458c051046208c484628223046220b8822c1104246341210462808888c5047138462088828c4044126341050462823882312042628c410424610888231411c444620824) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck106498 : Reach st105986 st106498 := reach_run (k:=512) (code:=0xc424246208108b1044680b1411c409890220a310444118822208c501710d231041a2231110411920c44126208e2823084421d18908c41192082228c4133882312044246108240d620882231111c4116208282310442118842) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck107010 : Reach st106498 st107010 := reach_run (k:=512) (code:=0x310444118824e108c50124118a08c405882220a3104710458820a08cca086409888220a3109a3880b104510466404411620824231045c2118902341262082223104411189889c411920888231049e208c501141188238908c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck107522 : Reach st107010 st107522 := reach_run (k:=512) (code:=0x411884220931a08280b10444118844e20a31044405920a08231a02282310471211882221946202208b104141189d08e28236202222310a4106310444118a04e28231068240b104442462022093104712058821208c486820a) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck108034 : Reach st107522 st108034 := reach_run (k:=512) (code:=0x28f10462099441188238824c41048161088828c4044119208e2823104441188822234620888231049c1118a027282304411058822208c6a08e2223102109194823182312044146208e482310444118a08482310444c131045c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck108546 : Reach st108034 st108546 := reach_run (k:=512) (code:=0x310471a08c90414119208208c48111118828e208c4111a08c48462823084120588c51c4118842208b10414118822208c48271051886444118822208c501168231045c411882220a310408498810a02c411c9068c481105188) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck109058 : Reach st108546 st109058 := reach_run (k:=512) (code:=0x31620908231404504620d1c48461084848c404244cc41110262823882312068828c414104620888238a04e208b10414118823e690518808824c411c50466c822108c48110498222202b10471091880948231820908c4111053) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck109570 : Reach st109058 st109570 := reach_run (k:=512) (code:=0x288231211c4098822088c48478822c411104634129c418c4412411881098858822208c424710498e820842c411104624088c518848e208c4110846234210458820848c411710462088822c4118a04c41a2208c9047111182222) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck110082 : Reach st109570 st110082 := reach_run (k:=512) (code:=0x208842310845046208880b1111c114620c441162082823104440d31211c41162082428c411882310842846208e243462088828c4104116208c501648238a08c4044126208280b10444118888e65046208242310424268c40) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck110594 : Reach st110082 st110594 := reach_run (k:=512) (code:=0x24c41050462093882312044146208350462084a08c411c45118c1048462088428c40474126088e240b10444322c4c20888c411104620938d0262808828c410484620848232411c41162088d0462820813120441462189c4416) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck111106 : Reach st110594 st111106 := reach_run (k:=512) (code:=0x3882314045046208212310444328c411c412620824231068bc411888220a30447109c58822208c5041411881a1214c41471091880882658822208c411104624238828c41110462090823140444462823882308468828c40588) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck111618 : Reach st111106 st111618 := reach_run (k:=512) (code:=0x208280b10441446208e12346208880b10444118a0264116204e242310444246208208b10424058a0a38c118902208c904648131a0888231405c9046108240b11104628c40441263411c4846208822312044628c4084451882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck112130 : Reach st111618 st112130 := reach_run (k:=512) (code:=0x31405c41160882423118a310458808824c411c4d02c41110262420828c4391101620938823140441a32411104620888231118b8822c210444620a08231204411621238823104ca208c409c50460d10421ac414710518808824c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck112642 : Reach st112130 st112642 := reach_run (k:=512) (code:=0x2123104441189034414620a3881310444118a0248231044411888e8e20a310110498813c50466210904624238828c110d202c424105188084232411c4816208882312046824c4105046208e4822c4c08848c4104846208882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck113154 : Reach st112642 st113154 := reach_run (k:=512) (code:=0x8822c28471308c41110462820823268228828d88238c118902231461088823104444463411c504620824231050132312044126208e280b10444118888c4126208282c6208b88231404411620d048462088822c405c4126208) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck113666 : Reach st113154 st113666 := reach_run (k:=512) (code:=0xc4111068c48410518822202c41339482310110458823111d18822208c424710498823141192081423101111a3084724058822088c50114118810908c4147109a310108918822202c4111888c484710458822208c411102628) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck114178 : Reach st113666 st114178 := reach_run (k:=512) (code:=0x231820908c214710518808d0498820a08c411104589c238888c4111046109034462808a08c411c48462311321231051e208c410504621238423120441160994104620888231411c21a324111016209910298808824c411c501) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck114690 : Reach st114178 st114690 := reach_run (k:=512) (code:=0x1c1119202208c90a47c418c411104628238822c408484620a0848c404412cc211c4446208882312068828c41042462093882311044146208212310468828c411c412620828133282310462414411620a388231045104620852) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck115202 : Reach st114690 st115202 := reach_run (k:=512) (code:=0x1041211882221346204e482308444118a0a0e08c48110518228e208c6821208c5046482310444c231045c40a6202208b10414118422208c48471188b1024414620a3104634042119208e242310444146204209308414059341) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck115714 : Reach st115202 st115714 := reach_run (k:=512) (code:=0x231211c4146219050462084823140447446208b880b1044214620c4411920828231045c41a312044116208220b10444126208e208b104121a31051e20a3101104988238a08c4111046242082324104446209388231084ca08c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck116226 : Reach st115714 st116226 := reach_run (k:=512) (code:=0x2411888d041189022093104712058822208c4211051882344118a0a388231012904630411098822208c412710458820a08c4111411b130222231051c411842234118848222310412058828e20a310144118422c6823104c88) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck116738 : Reach st116226 st116738 := reach_run (k:=512) (code:=0x2042628c41171016208a208c74044246208240b1051c4328c4044126208281310688824c411c41192088823104988231404284620d1c481620882232414104cc41110162823882312044146204880b10444118908e4823104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck117250 : Reach st116738 st117250 := reach_run (k:=512) (code:=0x61088828c4118822c411c5046482c71045880888d18822208c4111026282399068b10412118822208c48110456208e208c4112608c42410518422208c6824e204c50124118823c48462088428c411c41263410444628202231) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck117762 : Reach st117250 st117762 := reach_run (k:=512) (code:=0x11118822204c411c50462808822c41048462311089188238848c4111a08c28408462408828c4147104621911046282083458822208c41271051883110498220848c2109046c484710518822208c212c242310114118223890d) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck118274 : Reach st117762 st118274 := reach_run (k:=512) (code:=0x1171046280a209cc40848462088823121a38828c2111046208422314049046208e482310444146208208b102141199411c411890220a31046348462085208c411c4446208220b1050411888234116208e2123104441162604) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck118786 : Reach st118274 st118786 := reach_run (k:=512) (code:=0x18828208c7411104624239208c4104c82c4146208c42108498d04714118822208c48410458822208c411710518d0114118420908c41110ca3104708498220a08c4588282310110918828e20b18822208c50178824c41a0902c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck119298 : Reach st118786 st119298 := reach_run (k:=512) (code:=0x28c411c41162082823104441a31204214621238823104ca208c4105046208242310472414620210931046280b10442846208e22346088882308484118a0221231047120588344409ac4051046208880b2904718231204412) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck119810 : Reach st119298 st119810 := reach_run (k:=512) (code:=0x1d10518823c41192026a4118c09c48162088828c4106824c41050262823882312044446208240b084468231105c41162082123118a082310851046208e281310444118902c414621911046208e482314044688c504104626111) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck120322 : Reach st119810 st120322 := reach_run (k:=512) (code:=0x2209310471411883445046208208b10511418d8c12708462208508c4118908c41110918823882598822208c5041046240d105188238848c411104628088232411104620b4710298808824c20b0a08cc422208c48471051882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck120834 : Reach st120322 st120834 := reach_run (k:=512) (code:=0x18821208c5043282310412118428e208d6202482304424118822208c484710518822208c6824204c50114118a08e26058822208c9047c412620828231049c411890223146208220b104510463405c411620824231042439462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck121346 : Reach st120834 st121346 := reach_run (k:=512) (code:=0x10462082681628238823110441462191e212310414118a08e28231041089882820a31062208b04471411882220d1890220a310210898422b88231011111882090d18822208b10471049882314058824c504620222231051c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck121858 : Reach st121346 st121858 := reach_run (k:=512) (code:=0x12710462808822c1111046208d104621238824c2105046208882312044119213471046c4111411880b10458c8412118828e08a310110498420908c41110462584711118821208c4111a08c501141188238908c471110918828) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck122370 : Reach st121858 st122370 := reach_run (k:=512) (code:=0xc9a08c504620888131211c4628c4104446282082314045046208e240b1044432314044126208220b106a388231084411920a082310444118a04e208c906824231044424620220959882388231044211890e810a3084441188) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck122882 : Reach st122370 st122882 := reach_run (k:=512) (code:=0x8231091c50462082434620a082312044126208e281308445046204f1046b10444118824e208c501328231041211882220a3104710518820a08c5044608c48110518814e208c6822108c5068109304410918888e20a3101104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck123394 : Reach st122882 st123394 := reach_run (k:=512) (code:=0x20a08c9041411898110458428e202c41104262808a08c41048462314704498808822c4091a08c4110846240b8428c4109046209310462809341188238902c411104622321045886410918888e20e8c44110518820a09988264) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck123906 : Reach st123394 st123906 := reach_run (k:=512) (code:=0x902208b1068e220b10444118844c4129882220c62823882310868828c414104620848231411c9046208882310444146202208b1047141199044411890820a31046880ac411c444620220931c84712118822208c50171a08c90) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck124418 : Reach st123906 st124418 := reach_run (k:=512) (code:=0x1310911823120441462082223104724118a02482310414c2310424146208e20931a08280b1411e108c481105188238a08c21110918d0414118820902c4622e21896202209310414118822282310471046482888318824208c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck124930 : Reach st124418 st124930 := reach_run (k:=512) (code:=0x86918812202c444710264808424c41050462088834620a38828c4104846209910462208822c411c42c8c41110518820824c4118884c41171046280882d18828d882310444118888e728231041211842821346202208ac411c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck125442 : Reach st124930 st125442 := reach_run (k:=512) (code:=0x51c4118902108c90504118822282310471484630412118828c411890234126108e282310444098908209304444118889a7104634044119208242311888848c411c41162088e82314101118902208c90c4b882310444118a02) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck125954 : Reach st125442 st125954 := reach_run (k:=512) (code:=0x46208240b10442146202e2093044141188344424620212231051c416310444118a02208b04412118828e208c9011094cc411e208c41110462434710518820888c41210462109208c411c4246208d10518808824c110504664) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck126466 : Reach st125954 st126466 := reach_run (k:=512) (code:=0x231111c4146088210b1049f1046240994118823712098822208c688a0823104441188239208c42110518820a08c3422208c50471111882226058888208b10110498eb04714118822208c48462314620828231047290476340450) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck126978 : Reach st126466 st126978 := reach_run (k:=512) (code:=0x1211882211231011045882388d118822088c4241051886444118824e208c50110458508c40588220948c418e209310414118a0820698902208b1049c4118827288231011045882090d18828e20a31011049882314c0b10444) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck127490 : Reach st126978 st127490 := reach_run (k:=512) (code:=0x1204411608a3882310444118a082823141118231046b882310844126208222308444118848e208b10468823104a10462022828c608e240b10444146208f10498820888c411c9411898109118828208c4111a08c50471045882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck128002 : Reach st127490 st128002 := reach_run (k:=512) (code:=0x8c41110462820824c6820848c5047104624088c518422202c411104628238a08c4104816209086462208824c411c502620d094118808888c414441c6208b84231404411608d04846208882314147104cc411104615846204c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck128514 : Reach st128002 st128514 := reach_run (k:=512) (code:=0x20a30844405620a67104620220a3104121a310444146208e208b102109192082093101104669051cc82310444118a08cc822c410484620a388231d1044116208210b141118231211c414620824131a08882314049046208e24) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck129026 : Reach st128514 st129026 := reach_run (k:=512) (code:=0x49c411920234126208c50462088822c4c138824c4111016209082311045046c411c484623111051880842324111a08c444710462408828c410484620888231411c9a08c21110462223c4118a0c44119088e282308444118888) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck129538 : Reach st129026 st129538 := reach_run (k:=512) (code:=0x1882220c58822208c50171411883412118821212310110458824e208c4111046240d620a304444118824e208c50124118a08208c6823a204b101708498823140599044411890220a3109a3882310444118908208b044111188) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck130050 : Reach st129538 st130050 := reach_run (k:=512) (code:=0x135880ae208c4109026520830462408828c411c48462088823140441462082621622238814c40441263410502620848231211c47146208880ac411882311a08a08c411c4846108886462120824c410504621238822c404444) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck130562 : Reach st130050 st130562 := reach_run (k:=512) (code:=0x88823104441a3140421a8c504710462088828c405882324105046208b883462408824c4141046209908462823882364820908c41104462088822c211c50462088248c4104468c41110462093882314044116104f121188222) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck131074 : Reach st130562 st131074 := reach_run (k:=512) (code:=0x101104582238a08cc822208c4811051884c44058b045c412620228231888242308444119208e341262082823104450462702208b104711118822341188482823104121188c51c4246202882310414058822088c48471051886) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck131586 : Reach st131074 st131586 := reach_run (k:=512) (code:=0x161088828c6823c504620824231051c214620210931041405883445046208e22231044446308442118a022823107471091882220a3104104cb10444118424e208c481a20a31046281310444118a08e21231044411848d01146) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck132098 : Reach st131586 st132098 := reach_run (k:=512) (code:=0x208c504628232411c4118a02208c88504118822208c50173282308412118822c1268c405105188647104620888231210411620488231a093882314044116204498462088828c411c412620821231410411888223146208e21) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck132610 : Reach st132098 st132610 := reach_run (k:=512) (code:=0x1271a08c5010a118820908c411104621238822c4104688c41110462108828c4328e208c411104628113a08c4111046208e4822c4188824c411f1411882220d18902e20a310444098824282310110464823890d1882220a3101) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck133122 : Reach st132610 st133122 := reach_run (k:=512) (code:=0x3310444118422208c441710498820a02c41278823108490462823880b10468823111041262082823390472411890220a31046882310444846208e2822c631048462088828c4044119208e21231044409626118822c41110462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck133634 : Reach st133122 st133634 := reach_run (k:=512) (code:=0x88c444724118820908c41110298808822c68138a08c411104624208c518821202c5051c4118808a08c4118902c41110c8c444710458820a02c9a08208c90110518828e204c4111a08c5011411883412058822e208c481141) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck134146 : Reach st133634 st134146 := reach_run (k:=512) (code:=0x10a08c4246208c48110518222e202c413288231041045882090d18824e20a3101084988238a08c41110918823882d18822208c41090462809904988138908c411105188088232411104628238c8462408828c2c21208c6822) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck134658 : Reach st134146 st134658 := reach_run (k:=512) (code:=0x808a08c411c48462084828c4106d0498b820a04c90470845898111118222f10462088e8231411c504620824233231210918808822b10471a08c41110462408828c41110461093842312045a08c4104246208882310a638824c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck135170 : Reach st134658 st135170 := reach_run (k:=512) (code:=0x462088822c4104446104882c6209388231104411620d042462088848c414710462084813104841189034414620a3882310441118a08c904620824230851c414620220931041111990444118888e20a30841a12310451046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck135682 : Reach st135170 st135682 := reach_run (k:=512) (code:=0x212620824231051c411ac4044246208c481620a2304624238823241110463a08882314044446641171308c41110458808824c3420a08c504704462408828c110484620888131680b8a08c408481620a3886518808824c411c5) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck136194 : Reach st135682 st136194 := reach_run (k:=512) (code:=0x8e208c4811051886444118822204c50471069310444118888208c9071104988238a08c4111068c48478428c410444620b4ce208c42114118820908c41110518823882314118a08c4111411880888d188238a02c4111046282) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck136706 : Reach st136194 st136706 := reach_run (k:=512) (code:=0x118820844c411a208c901710498820a08cca08208c48110518828e208c41110462408888c5820904c414710462208d0498820a04c4111046240b8888c4104226208c9a08c501141188238902c4622112310284118220a08c5) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck137218 : Reach st136706 st137218 := reach_run (k:=512) (code:=0x24118908e231192088828c410411634045046108e2423104423946208c2126208240b268238288c404411620a420c620888231411c504620824231044411888220966208e24231044409888d0414620821231049c4118a0248) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck137730 : Reach st137218 st137730 := reach_run (k:=512) (code:=0x1088d18828208c411104588238888c2111411880882e8c4111046209388231404c822c4104846208882363424710518822208c2847882312042146208e48231a088823141042462042624622238828c404412cc4105046208) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck138242 : Reach st137730 st138242 := reach_run (k:=512) (code:=0x62581111188238908c4111a08c5047c5062c410444620938848c405104620821a4620848231209c411609911046208882314045046088e28131044414620b0412620828231411c40d3120441462123104620888232411c50462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck138754 : Reach st138242 st138754 := reach_run (k:=512) (code:=0x121188222123101104b304444058a08e108c481d10518821208c41a2208c501724118820902c4168c41188422093102710918822208c48410458423440a620a38823101141163041211882220a3104710498820a08c484044) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck139266 : Reach st138754 st139266 := reach_run (k:=512) (code:=0x1310518822208c6824e208c50110918a082708c411105188238422c6820a08c411104624088c498822e208c41110462420824c410484620a3886c8c50110464823c501620d1044628238888c208424620902231404411910d1c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck139778 : Reach st139266 st139778 := reach_run (k:=512) (code:=0x31111c411884c44126208282310442118908e20a3044441188264424620228231047121a3104440a6202209310411119208e208c9011046b10444118822208c50173282308411118828208c42144118908e208c4111608c48) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck140290 : Reach st139778 st140290 := reach_run (k:=512) (code:=0x1462083484620888231111ca4118e082123104440a620234116208e2823104450462604444620888231045c4118a0228231046242309888824c411c4622c4111a08c42404462408828c41471046208882314044d08c408504) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck140802 : Reach st140290 st140802 := reach_run (k:=512) (code:=0x110ca3104710498820a08c41d2628231011049822a388318822108c5041046481a121188239212310110498422208c4110446241a710518822202c412084628088232412710462088228c411e2093104140599411c41189022) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck141314 : Reach st140802 st141314 := reach_run (k:=512) (code:=0x104440b310444098a0265046208dc484620888231a420a08c41110165208e30462408828c405f8888c411104621239208c4104c88c24410518808824c68238a08c41108462408828c41110462123882310d0856118820902c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck141826 : Reach st141314 st141826 := reach_run (k:=512) (code:=0x62022828d88238e823104450462420c146219090461093882314044688c41110162088828c411c41262082423141041a312044146088e2223104c482314058822c2104246208e4428c4044126208c50462088822c411c4468c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck142338 : Reach st141826 st142338 := reach_run (k:=512) (code:=0x80b1044411c50410464822208c411ae08a3101104988231405990444118908e208b0824414620a082310110464c4471211882220a31011a09310410919208e208c44110518828202c4111a04c504714118810904c4628f109) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck142850 : Reach st142338 st142850 := reach_run (k:=512) (code:=0x410498820a08c4117104621088c518820888c41110458d0270a118820908c41410518809904988238a08c41a214231010845882888318824e208c50110518820908c41110918828e20998222208c4111046240d10464828e) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck143362 : Reach st142850 st143362 := reach_run (k:=512) (code:=0x24139c414620228231047890d1882220a310471049b1046282310424118882208b104714118822108c4213209304412118828e20b46202282310414058822208c482710518822208c682324118a02208b1411c4c23084441189) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck143874 : Reach st143362 st143874 := reach_run (k:=512) (code:=0x1262042813104428462611c444620848231048682314045046208e240b10444118888c414620821a1621238823120441162194102620888131411c284620824231044414620c44126204e2823084441a310504146208880b) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck144386 : Reach st143874 st144386 := reach_run (k:=512) (code:=0x11104628238888c41a0848c4141045880890a66208e202c41110262408828c411104620938823140441262820823104688231405c4126208280b1411f10462408828c211ae20d1842122231041091630412118828e208b1011d) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck144898 : Reach st144386 st144898 := reach_run (k:=512) (code:=0x10822231410642312044126088e210b1a0888231411e108b10412118888e204c44110498d0414098822208c4817118a310444118822208c441141188238888c41110c8c42110498820a08c41a8e2823103222231051882308) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck145410 : Reach st144898 st145410 := reach_run (k:=512) (code:=0x11888220d46208e21231044411884c4412620828131411c411890220a31090411882651046208e2823104105a310518822c4044126208e282310444146208208d620821231049c4118a0265046208240b10424274620a38823) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck145922 : Reach st145410 st145922 := reach_run (k:=512) (code:=0xe280b3208882312118828c411a202c411710462808823240848462088828c411c6824c21050162088a08c4c088232414710462088823140850462042423118a38848c40441161088d04620888231211c414609c8242310484) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck146434 : Reach st145922 st146434 := reach_run (k:=512) (code:=0x34045046208240b1051c432324044116208282310444118908e2223104444631049e208c42c22823106d1c48462088848c408412620888231411c411890342116204882310444118a08e108b1044411882120a31011049882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck146946 : Reach st146434 st146946 := reach_run (k:=512) (code:=0x232411c412620220b4620a082308444118a02e222310412118822208cd20288230851c41188248c11890820a310416823104724118842482314118984620882231111c41260d08501628202231084471462123882310444126) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck147458 : Reach st146946 st147458 := reach_run (k:=512) (code:=0x10498420908c4622088b104710518820a08c4119208c48110518864714118820a08c4241068c90424118888e208c50108458820888c4110468c4988e20a33208210b104b0822c4045046208e241d310444116208e2093104628) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck147970 : Reach st147458 st147970 := reach_run (k:=512) (code:=0x22208c4268e20a310444118822208c50124118a08e208c411a20a310408498820a08cc508e208c48108498828f101620888231111ca4118c10484620a0822c4046822c411c504620888231404411920888231049c68231404) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck148482 : Reach st147970 st148482 := reach_run (k:=512) (code:=0xc4109308c41110518808824c411c5016208882312104628c410484648238908c6808822c110444620888231405c4116208286464d0410498808422c41471062c411104628231045883a0904c41471046240a20998820888c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck148994 : Reach st148482 st148994 := reach_run (k:=512) (code:=0x1a312044146208e4823104441164c1050461082434620a3882311044126088c42462088a08c411c4146208880b10484118a0262846208e24231044411ac405104620488230a11c5c11890220a310444118d0444118a08e482) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck149506 : Reach st148994 st149506 := reach_run (k:=512) (code:=0x8e242310444146208108b10414118822e2823130221231041a22310441a231411c4126208240b10504118a02208ca411c682310444118842f0851846414118822e088c50110458a08208c41110518831710464810a08c4111) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck150018 : Reach st149506 st150018 := reach_run (k:=512) (code:=0x908222310444118824e208c441141188347c4d08c41110262123882658822202c5041046648110518828e208c41110262409208c41044462234704462108824c4105046720888231209c4146108d1051882304462408a08c58) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck150530 : Reach st150018 st150530 := reach_run (k:=512) (code:=0x1620a38228c4051046c41110262822304624238828c4104446341210462808908c411c48461088812c4118824c6820a08c4247102624088c518848202c411104621d0b8822c4104846208486518808824c411c504620d10846) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck151042 : Reach st150530 st151042 := reach_run (k:=512) (code:=0x8824c4146202c41104462823883464822208c44410518831104584238a08c41104462408822c41110518826710918808828c1084868c410904588238824c41050462823c411890222346208e2423104421188886414620824) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck151554 : Reach st151042 st151554 := reach_run (k:=512) (code:=0x411104648238824c4105016641410462408828c4268e202c41108462108a08c4104846208b8828c4046824c1105046208482312c238822c41110462088e82314042116208e242311888823241041192088d04622238823120) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck152066 : Reach st151554 st152066 := reach_run (k:=512) (code:=0xb106888231210411634044446204e24231044432312044126c410504620938a08c4044116208520c620844231411c411620d04846208b0891880a209cc111c48162088823121a0828c4111188c4127104cc50124118820848c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck152578 : Reach st152066 st152578 := reach_run (k:=512) (code:=0x8a3101104982238a02c41114118823111a310244118824e208c50110464820908c4111046b1051c4118222208c2844608c441105184238848c41090462821208c1111304c444710518808824c6823c5046c41110462423882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck153090 : Reach st152578 st153090 := reach_run (k:=512) (code:=0xa3882310426823140441162082413118a3882311049046208280b10444118908e10a310c888231046482314042348c41171046208885231070412620828231411c41a3120441162088823104ca208c411c4126108240b1050) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck153602 : Reach st153090 st153602 := reach_run (k:=512) (code:=0x1047882658820a08c411c9046220d10518828208c411084628238822c1111046208d10c8c481104988238848cc822204c44410464820ea02b104710462108a08c582312118822208c41171a09310411119208208c421111188) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck154114 : Reach st153602 st154114 := reach_run (k:=512) (code:=0x118d049c4118a02482310424c2310444118888e209310410858a08c211890223146208e2813104444463404504620824231051c411620220931041411883444146202e22231044486310484098a0228231047121188222123) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck154626 : Reach st154114 st154626 := reach_run (k:=512) (code:=0x6210931041411882220d18908e20a310444118422882310114118823890358822208c5011046481314058848e2823101111d18422202c4111188c504732223104121188242134620288231049c4118822208c481105188222) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck155138 : Reach st154626 st155138 := reach_run (k:=512) (code:=0x10444246208e282319088984620a3c40a6202208b104711118822208c4b08222310410918822e0d118902208c884111188e22208b1015c411882234058a08208c481105188645c4118422208c5046208b10444118888e20a310) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck155650 : Reach st155138 st155650 := reach_run (k:=512) (code:=0x498420a04c41a2282310111118828e208c41110462820822c41a0902c21471045880882665208c4058822208c4868e20a310244118824208c50110458a08e208c410d20a310110464820a08c50471308c4828828c1268202c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck156162 : Reach st155650 st156162 := reach_run (k:=512) (code:=0x4118a0264119208e242310511828c410411610888231411c62231204414620821230d0888231405c412620889c231110411620220931a08e280b10444118908f88c46482090a3104710462808824c410421620888651882384) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck156674 : Reach st156162 st156674 := reach_run (k:=512) (code:=0x8e34118822208c42410518820888c412710462108b4118822f10462088828c418b8424c4104846282083a31204414621238813104ca208c40428462082434620a38828c4044126208282310444118888e109b4c4111046208b) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck157186 : Reach st156674 st157186 := reach_run (k:=512) (code:=0x31408904620888231051c414620220931041411990444118908e208b1041a8232414390462022823104712118822108c901634126088280b1045c42462604444620a082310444098908e2823104120588c444118882208ac4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck157698 : Reach st157186 st157698 := reach_run (k:=512) (code:=0x2231045c411890220a3102622231046a208c68238822c410484620a086462108824c411c484620e8482311044168c4085098c411710462808a08c41a0908c411089188238824c4111016208821312068822c411c4216108882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck158210 : Reach st157698 st158210 := reach_run (k:=512) (code:=0x8822c41048262088228c411c4126208c50464820a08c4044168c411c482620888231411e7212310412118828e21346202209310444118508b18231211c4119208882310444118a024823084712c0b10441146208208b1a082) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck158722 : Reach st158210 st158722 := reach_run (k:=512) (code:=0x410904624138888c4111046209068462108a08c411c484623111051880a20a31044608c504710262408828c4320908c411104628238b4118420888c4446208c481104988238848c4111068c4241051882220a3104ce208c90) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck159234 : Reach st158722 st159234 := reach_run (k:=512) (code:=0x4620820a31050411888220999208b880b1044411890da310518220844c4127104714049046208282310468822c411c412608828233108882312044119208e480b104441462085208c6082423105338828c4046824c409c5046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck159746 : Reach st159234 st159746 := reach_run (k:=512) (code:=0x823120441462054e20d1883110462808824c4104b08c411c9046220842327410504620888231211c4622c41110518823c1118b4044246208e2423104441462082093102141188351c2118a0220931042418b10442118a08e22) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck160258 : Reach st159746 st160258 := reach_run (k:=512) (code:=0xd1c4118822208c4262208b10414118a08e20d1890220d46088240b10444118888e28231041206b104441188422093104714118822282310210518822208c4127104628099091882312118822208d6208e242310444118888) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck160770 : Reach st160258 st160770 := reach_run (k:=512) (code:=0x12044146208d104648238908c40450462c10484610882231211c74116208282310b23104625810911b1051c411882234118a08282310412118823920931014411882234118822108c48470851826444058824208c50114118a) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck161282 : Reach st160770 st161282 := reach_run (k:=512) (code:=0x4230845c432310444116108282310688222c411c44462084838b10444118a0228231034e24231044411620a08266208480b1045c411888220a30451e208c411104622238828c4104246208690518808824c411c50262088823) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck161794 : Reach st161282 st161794 := reach_run (k:=512) (code:=0x1111a310411058822208c42473282310410918828f88231085105188238823141118231210411620888131a093882314044846208242310444116208e208b1a08282314104118902231261123880b10444118a04c50462082) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck162306 : Reach st161794 st162306 := reach_run (k:=512) (code:=0x2311104624238822c4111a08c41110462408828c4389c5046208482314109a08c409104622238422c418882321118888c411104624238828c411320a3104c204b10110518823890358422208c44110498820908c9047104621) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck162818 : Reach st162306 st162818 := reach_run (k:=512) (code:=0xa310244058824c4118a02208b1025c4118823a20a310410498820908cca08e208c44110458820d09188228823104710464820904c41410518808d04988238a08c4111045898478828c21110161612710462808888c1104846) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck163330 : Reach st162818 st163330 := reach_run (k:=512) (code:=0x44146202208b1a08e28231608821312082146208882311147104634044246208242310444328c411c4116208282310444118a02208c90527106310444118a02208b086824231051c4116202209310414118822208c4868e34) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck163842 : Reach st163330 st163842 := reach_run (k:=512) (code:=0x48e208c4132209310410464220903ac414704518808824c4118a08c41110264823882358422208c41210462808822c411c484620888231a428c4118820888c41471608c4811051b08414118822208c4227241188222611882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck164354 : Reach st163842 st164354 := reach_run (k:=512) (code:=0x31041a09310410859208e2823138110518428c40988211a118a08e282310412119918a082324044126208e280b0844211888220a310c888231045c1118a024d04628c410462088822c411c412620828231047920d1890220a31) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck164866 : Reach st164354 st164866 := reach_run (k:=512) (code:=0x8318824e208d8a02109310412118822204c5047104cc90444118821208c481a10a30851c4058422088c50424118822202c4468e20a310110458820a08cc822208c48471045b10424118822208b1012904630471211882220a) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck165378 : Reach st164866 st165378 := reach_run (k:=512) (code:=0x2208b10479202c504470462413882324111016341210462809208c411c4c88c41110462108822c41044462823882312044628c4104246208a208c680b8a08c4104846208b10518808424c411c501620d114118820824c1144) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck165890 : Reach st165378 st165890 := reach_run (k:=512) (code:=0x10444118842e4e8231044405842220a31062208b08471411882220d18908c41460888823104a7104620228231041206b10444116202e208c9046282310442846203441160853882310444118a0865046208c484620a38826988) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck166402 : Reach st165890 st166402 := reach_run (k:=512) (code:=0x9308414058a08088c4810849882d1c411882221231011444630212118828e20a310110458820a02c21110462584711118820908c4111a08c441104988238848c41110458828208c4111a04c414710462408828c4322208c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck166914 : Reach st166402 st166914 := reach_run (k:=512) (code:=0x81310e8450462823890c6208886462213c4126208282326823882310844116208882310444118a08e208b1068242310444246202212998823882310444118902209310444058822e208c48110464a08c411882344119208e2) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck167426 : Reach st166914 st167426 := reach_run (k:=512) (code:=0x288e282310444118a0220b462082823104724118a026504620824231044211620a3882310444118a08b18131084414620a388231a0888131410411620824231111c1119202108b1a08282310444118908e231462082223105) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck167938 : Reach st167426 st167938 := reach_run (k:=512) (code:=0x2314058822c41048462314710462208a08c4104d08c411084621238828c41042c8c4111046c501268231411c409882220a310622093104108588239108c44110518848f880b084ca208c411c42462082434620a0428c4044126) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck168450 : Reach st167938 st168450 := reach_run (k:=512) (code:=0x42462823882312068428c414101620888231411c424620888131049e20a3101104988238a08cc822208c484104648234411920a3882310114118820902c411045188238d0458420a08c4841411898111118814e208c41090) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck168962 : Reach st168450 st168962 := reach_run (k:=512) (code:=0x9208c1104b08c411105188238824c68270a08c41110462408822c42471046208882316820a08c4104846208b886462408824c41188b118822208c42471111882124318824208c50114118834711118822208c501104b9882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck169474 : Reach st168962 st169474 := reach_run (k:=512) (code:=0x1882220d18908e2093104440a620a66208c4044116208e242310424146208208c904628231211c504620222346208882310444118a08e28230841211882420b4620288230427141188224c11890220a3104110587424e108c5) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck169986 : Reach st169474 st169986 := reach_run (k:=512) (code:=0x824b1820908c41110462808d04988238a08c41110462408888c21110462093834462808a08c411e242311888848c411c2146204280b1410409890220a310c8e482310444118a0221a462088984622238823111e22093104109) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck170498 : Reach st169986 st170498 := reach_run (k:=512) (code:=0xd1710464808888c4291c418c41110462420822c410444620a388231084412cc41110462088823121a38828c4111046209082310849046208e28231046882310918424c41050466504710462408828c227410462088a08c409c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck171010 : Reach st170498 st171010 := reach_run (k:=512) (code:=0x82371211882121346208222310444118848e088c690220a31051880b1a0888231411c9046208298462084228c4044116208e2823104421189022314608828231414710463404504620d0481620888714c411c4119208280b10) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck171522 : Reach st171010 st171522 := reach_run (k:=512) (code:=0x8c4241051886444118824e208c50114118812202c2111045883171049882194118a0810d18902208b104712118822208c44478822c4104268c414710518808824c4118a04c411141188238888c409104620888231404c824c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck172034 : Reach st171522 st172034 := reach_run (k:=512) (code:=0x44462234710518808424c410484620888231205c4116208344518820823140428463111c48462088828c404412610828231045c50462604444620a080b104468231411c411920820a311c518248c404411624238d04620888) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck172546 : Reach st172034 st172546 := reach_run (k:=512) (code:=0x88c458422204c410904628238824c1104846208446458808824c111c501620d11091880b1111884c44118824e204c5011045881a6240b10444118a02e28266208882310424118903a208c904711058822208c5042411b104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck173058 : Reach st172546 st173058 := reach_run (k:=512) (code:=0x11882220a3104710498820908c4121045880882d188238848c4111046280994118820904c414710298808848c41110462088b04624238828c41110161a127882314044119282388231044411920820931a0828231049c41189) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck173570 : Reach st173058 st173570 := reach_run (k:=512) (code:=0x428c4111046209082310845046208e242311b1110918823e2093104168231411c4118842208c90504118822208c50471068b0844411882208a31062209310471411882220e8c484085188264411882567104620214231046243) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck174082 : Reach st173570 st174082 := reach_run (k:=512) (code:=0x20822c4051052620c71046208881312068822c41110462093881312044116282082308444146208e2093104111199051882310844146213471046208a208c40850518e0822231051c411890234126208280b104441a3132238) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck174594 : Reach st174082 st174594 := reach_run (k:=512) (code:=0x1051c4118822208c4846482310444c0b1049c414620220931a08282308444118908e208c9041111882120a31a02282310471211882221916208209310414118888e108c42111118822f1058c4110446280b8a08c11a0902c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck175106 : Reach st174594 st175106 := reach_run (k:=512) (code:=0x8c50110464820a04c41171068c48110518448202c41322223104714118820908c41110264808824c409c50162088824c410411ac4109046209388231404e5046208242310444118d111c4116208210b0a24181312044146) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck175618 : Reach st175106 st175618 := reach_run (k:=512) (code:=0x12208c411710462408508b1820888c411104621238d0498820a08c41110462408888c414710462088d0462820a08c4104816231471091880a20a310463a08c411102624238828c4320848c4109046280883498a08e208c4111) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck176130 : Reach st175618 st176130 := reach_run (k:=512) (code:=0x10110498820a08c41a220a310471046482220c58824c4118a0220a3104712118821108c904104cb08444118828e108c481a20a31188882310444118a02e482310c8880b111a0814c4044116208e2823320888231211e20a304) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck176642 : Reach st176130 st176642 := reach_run (k:=512) (code:=0x118822208c5047328231021205882221346202208b104724118822208c48408518820908c6824e208c4411045882314c0b10424146208e20931d041409882134118902231162123882310444118b4044126088240b0851c40a6) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck177154 : Reach st176642 st177154 := reach_run (k:=512) (code:=0x888c4104348c504788231204411621947104620888231210284620888231091c411888c441262082813104421a31091c4126208880b104e51046202208c9047121a310444146208c411626118a02c904705118808828c41410) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck177666 : Reach st177154 st177666 := reach_run (k:=512) (code:=0x8482314112414630471016208d08518820822c11044462823822312044146208d6208c41110458823948231820882c41410464808824c411c50461088824c4c08888c411101620938d0462108a08c410484620888232409c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck178178 : Reach st177666 st178178 := reach_run (k:=512) (code:=0x18d04714118422208c444118a310410918888e208c50110458820904c41110c8c504710498820902c41a4208b1011045885238838c21110462808888c41a0848c21171051b1011053310444058821208c484710518820a08c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck178690 : Reach st178178 st178690 := reach_run (k:=512) (code:=0x208c41042460882234620a3882314044116208f10918822208c4447111a33208882310484118a0264146108e210b10441274620288231041091948238c11890220a310284058d0444118a08e208b10412118888c4146202209) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck179202 : Reach st178690 st179202 := reach_run (k:=512) (code:=0x1044464823881313208828c411104620888231411c50462082423118a082312051046204e23416208d1046212310518822208c41271046280934118811208c4111046284c710498820a02c41110462408428c411c484620994) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck179714 : Reach st179202 st179714 := reach_run (k:=512) (code:=0x501104588346240b10444246208e209310244118a08208c481a20931045c4118822208c44124118822202c413a71051880882392042823320848231205c4146208d10158823e2423101141182238842c41110518820d04988c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck180226 : Reach st179714 st180226 := reach_run (k:=512) (code:=0x8c4111608c484710518422202c41050462808a08c21171308c41110518823c412634085046208b88231204471162082423104444463411c50462082423104423231104212620d1c42462088a08c410444620888362c41271046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck180738 : Reach st180226 st180738 := reach_run (k:=512) (code:=0x20d26204220b1050414620220936208e2823104441a3120441462088828c4133882324045046208242310444118882e108c904628231111822312044268c4147104620888231110412cc410484620a388231a108823241090) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck181250 : Reach st180738 st181250 := reach_run (k:=512) (code:=0x4841189088a0c620a3882310444116208c42918c104846208e4828c4046822c4105046208882312e11c4116088880b1044342314044116208e242311888212c4141046088280b0a11c4118902209310c8222310444118908e) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck181762 : Reach st181250 st181762 := reach_run (k:=512) (code:=0x16208e242310444146202208b084141188345c504620222231050486310444118a08e20a3107410918428f1091880a209988239204c4110446240d10458822202c412710462808a08c4111016108d105188238822c210504664) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck182274 : Reach st181762 st182274 := reach_run (k:=512) (code:=0x8c405c411620848231049c4118a0262119208242310444268c411c432364820908c41110462408822c411c444634111046282082324104c48c444710458808824c2118a02c4110446242388c518822205310504118d01104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck182786 : Reach st182274 st182786 := reach_run (k:=512) (code:=0x240b1051c2118902222304411a2310444118908e2093131911046208b102628093a08c14471016208882324260824c41050462823883462408822c410444620888231091c50462042434620a0828c4044126208e282310425) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck183298 : Reach st182786 st183298 := reach_run (k:=512) (code:=0x88220a310410918822208c504712118822208c411a20a3101104988238902ce41110462420828c411a208c28471051880948c4630278908c411105188238824c4105026209082314c08888c411c50462088d0462808823241) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck183810 : Reach st183298 st183810 := reach_run (k:=512) (code:=0x4620888231211c4116341050462088823110446232411c50462088822c6820508c210481620a3826298808824c410504620d1141188138822c409104610908231404411620d1c48462088248c411920998820902c50471046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck184322 : Reach st183810 st184322 := reach_run (k:=512) (code:=0xe20a31044405882641146202208b1047121a310444118908208b104711118822e208c421111a30451882310444098a04e65046208240b105041462024823044710858a088c11890210a310444118d049c4118a02212310412) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck184834 : Reach st184322 st184834 := reach_run (k:=512) (code:=0x458828c4046b04988238a08c2111046298411118820a08c41271d0462808a08c41048462310909188138908c4111a08c41090462408828c41471016208468462223c5a08c411104622238828c4188824c410504634110826242) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck185346 : Reach st184834 st185346 := reach_run (k:=512) (code:=0x18823884c58822088c5041411823412118828e20a310110518824f880b1044411890d1c41162084823104841188424823104712118822208c44110498810902cc822e208d890220a3109a081308451046208e1423104121188) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck185858 : Reach st185346 st185858 := reach_run (k:=512) (code:=0x8c6842882310444118a08e3211890220a310244118e822208c50473282310444c0b0910414620210931a08e282310444118908c41462088828c411c4118b4044126208242310444328c411c4119208222310444116202222) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck186370 : Reach st185858 st186370 := reach_run (k:=512) (code:=0x44098824e208c50110693104628231042414620e2e20931041405882810d18902208c8491c4118826442462025208c60824231051c411620220930846280b10444119208e2234608888231049e208c481141188238902c4111) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck186882 : Reach st186370 st186882 := reach_run (k:=512) (code:=0x11044126108280b320888231205c41462088828c410411888220a31608e2123104441188223412620828132411c4118908c444620a0823104468131405c4446208240b09888822c4044246208e28231044411890820a36219) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck187394 : Reach st186882 st187394 := reach_run (k:=512) (code:=0xb10444118b411c21162082423105043918a022093044714118834450462022093105110631049c4118902282310412118822208c424710933084c2434628230446210d10518828e208c41110462820848c409104620b471046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck187906 : Reach st187394 st187906 := reach_run (k:=512) (code:=0x822c1118848c4109045880888e8c4117104620888131411990458810902c41470846690110458822208c411044624238828c4104446341110462108823250471308c4110846222610498820a08c5047102624088c518823c90) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck188418 : Reach st187906 st188418 := reach_run (k:=512) (code:=0x121a08c501141188238904c41110918808888c4111a08c284704462408828c4328202c411104628238888c41110462123f882312188824c111c5046208883462420822c4105046208e5208c40441162082434620884231211c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck188930 : Reach st188418 st188930 := reach_run (k:=512) (code:=0xb3104710462088823121d1e208c90412118824e208c50110464420882c411a208c501710498820848c41110462408828c4134e208c41104458820822c9820902c414710518808824c4118908c41110462644710458420848c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck189442 : Reach st188930 st189442 := reach_run (k:=512) (code:=0x462808822c2111384622238823120441260d104446208882310b0b88c45b10444146208c4118a0228231047121188222191620820966104280b268238a08c4042126208882310444118a08e21231068241310444146202209) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck189954 : Reach st189442 st189954 := reach_run (k:=512) (code:=0xa08c284710462408828c42410462099105188238448c4104868c41110518808824c411c5a08c4109411882082698822208c41271046280994118220908c4111025880ae208cc822208c5210604c48110518828e202c34222) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck190466 : Reach st189954 st190466 := reach_run (k:=512) (code:=0x208a0a31c10481620888231091c6824c4105046108bc504626044116208e482310444118a04208b104121188c51c42462304411920821a1620888231211c4146208881310484118a024d046282388231044414620c58424c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck190978 : Reach st190466 st190978 := reach_run (k:=512) (code:=0x8c41d1104588138888c4111098c41110462108a08c41a38908c41104498820422c41110462223882312068828c4146208c411084628238824c4111046208481314044119208e28233208882312044146108d1015882382231) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck191490 : Reach st190978 st191490 := reach_run (k:=512) (code:=0x5046208240b1051884d1880a208c411c48462088c8462420828c11110462093882314049068c4111308c410882624238824c6820a08c50410462208822c411710462088908c69847c504620822231051c43231084412620828) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck192002 : Reach st191490 st192002 := reach_run (k:=512) (code:=0x88822c6408828c43238904c4111026222083458820848c444710518808824c411e2823104441a31211c4146208212324130822c4045046208e242308444116202208b104628231045c41192022234620a082310444118a08e) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck192514 : Reach st192002 st192514 := reach_run (k:=512) (code:=0xc50471016208d10518820824c1106a08cca08e208c48110498821208c411104628238a08c9820908c41410518808d04984238902c4110446242310458820888c41271a08c50114118810848c4621208b1051c41188213a08c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck193026 : Reach st192514 st193026 := reach_run (k:=512) (code:=0x104624208c518822208c411710262d011046482312118822208c904710498820a08c41a8208c48111118423888c58822208c42114118220908c41471091880882658822208c41108462434710458822208c41110471404904) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck193538 : Reach st193026 st193538 := reach_run (k:=512) (code:=0x2090698828e20a310110498823141188222823104708458822208c21210462809891184138828c411109a310278488c4111046282388231204414620828231a0848231411c9046208264162088228c4044126208e280b1044) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck194050 : Reach st193538 st194050 := reach_run (k:=512) (code:=0x24c088232414710461088d04628238a08c410484620a022312051046208b8d046208882311044119218850162093882310845046204480b104442918831c412620824231091883462208822c42471046c413910518808a08c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck194562 : Reach st194050 st194562 := reach_run (k:=512) (code:=0x2118422208c4847104b310412118828208c42110518828e208c4110446281310458822204c4168e20a310110498820a02c4111046240b8428c411a208c41110498808a12318238908c41090518820e822c410504648238823) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck195074 : Reach st194562 st195074 := reach_run (k:=512) (code:=0x2e20a31041091b0d09082314044116208e24231044411620220931a08282310472411890223146212082310442118a08e212304412118824f10ca3101104988238a04c41a220a66208208b104441188239208c501141188341) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck195586 : Reach st195074 st195586 := reach_run (k:=512) (code:=0x44410a6310622093102711118822208c48110518821208c5053388231011411882090358822208c442710498820844c4111411880848d18828e204c4111046222190458820908c4147109d18808822c5046208c2114608c48) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck196098 : Reach st195586 st196098 := reach_run (k:=512) (code:=0x28c1134e202c41144118808a08c410481620a38828c4043424c41050462088a08c4c0b8848c4091046209310462808824c411c4846231110462820822c4109a02c504710462408828c2391101620882231411c9a08c4104846) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck196610 : Reach st196098 st196610 := reach_run (k:=512) (code:=0x84ca31016209310414118a08e108b101111182520831882221918a08e2099620d04846208881310844129882388231044411890d0411920888231049c4118902482310478884c411104621238824c21050466504104624088) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck197122 : Reach st196610 st197122 := reach_run (k:=512) (code:=0x20824231049c4118882208b10410918822213462053882310411098a0a3e30462408828c411710462088823141041462088984622238828c40441263410424620888231091c27146208880b1048411886844146208e240b104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck197634 : Reach st197122 st197634 := reach_run (k:=512) (code:=0x12310108458820a08c411102624238822c4322208c4111046280883464822e208c41110462220824c210504620a3823462408828c4246202c4132208c48471045881090e8c41410462208824c411c5016208882310844119a) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck198146 : Reach st197634 st198146 := reach_run (k:=512) (code:=0x4118822204c504710458822208c4468c411920220931047141199042411888810a31041111d882a38823101290463041211882210a310171a08b1a08280b241011189904444620a38823104468231411e1423104121188c51c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck198658 : Reach st198146 st198658 := reach_run (k:=512) (code:=0x4710498820a02c411104624088c518848e208c21110458d0411118820908c414708464808822c410504620d1141188238888c4111062c41090162808a08c41d1c4846208858918808a0998222208c50471026240d08458828) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck199170 : Reach st198658 st199170 := reach_run (k:=512) (code:=0x2093c6422c4045046108e243462088228c4104126208c501648238a08c4044146208240b10444118a08e65046088242310504118d4044116208e212314111c118908c414620821231a093882314049046208498162088828c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck199682 : Reach st199170 st199682 := reach_run (k:=512) (code:=0x8c904711118821208c4c48222310444118824e3411890228230826242310444126208e208b044468231410411890210a310c8e22236208882314049046208880b1051c414620c441262042823104441a31085c41192082423) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck200194 : Reach st199682 st200194 := reach_run (k:=512) (code:=0x44118a082823086824231049c42462022426620228231044c8231211c4116204882310482118a0221230511c41188234411920a31062c410504672823881312044116208d104620888231411c50464c104846208881324044) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck200706 : Reach st200194 st200706 := reach_run (k:=512) (code:=0x24411948238c11890220a310479208c6822208c444724118820908c4441046210882698d04710918822208c481118a310444118822b88231d0110458820908c41110c8b104710498820a08c2348c412620222231045c411882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck201218 : Reach st200706 st201218 := reach_run (k:=512) (code:=0x13140441a2c21110462088228c41638824c410504612208231204414609238823104c8822c4118824c4104868c414708262808823241050162088a08c411c411ac211104620882231404ca08c111c48462088828c41041162) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck201730 : Reach st201218 st201730 := reach_run (k:=512) (code:=0xa08cc822088c4847105188234411882421231011068b10471211882210531011a09310414118824e282313022223105041188223a08c484710518820888c4622208c42110456208e34118821208c48210518822202c412708) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck202242 : Reach st201730 st202242 := reach_run (k:=512) (code:=0x82e20a310410918828219462022093104714058822282310478888c4111064c412710462808823241a0908c211109188238825cc4111046208882312068828c41471046209c8823141090462082823084724146202208b1046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck202754 : Reach st202242 st202754 := reach_run (k:=512) (code:=0x5920c1091880882698828e208c4111046280882324084846208e422358809208c41042462088c44624238828c4109046208b10462809208c409c4b08c41090518820824c6820a08c284710462408822c41044162088823623) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck203266 : Reach st202754 st203266 := reach_run (k:=512) (code:=0x22c411c48462311104648231068b10414058822e208c4811051886504118822208c42471068c9041209882220a31071104588238a08c4111068c4811051842220a3104ce208c50108458823e242310444118888e20931046282) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck203778 : Reach st203266 st203778 := reach_run (k:=512) (code:=0x41189034414620824230845c4118a0221231410411886c8d105188238822c410504664127882311044146208e3a823104244462081422c60824231051c211620234126088212310444118908e21646208880b1048682314044) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck204290 : Reach st203778 st204290 := reach_run (k:=512) (code:=0x42096118888e08a310110498820a08c4111046242388c458212208c41110462d01104588238908c41110462420822c408504620d1710462208828c4118a1318822208c424714118820904c4141091880882656208e208c411) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck204802 : Reach st204290 st204802 := reach_run (k:=512) (code:=0xd1884220a310904118821222310171411882090358828c4118822208b1047141188221423104091d18822208c4624e088c501321231041211882220b46208e209310444118822208c48110518428e208c6822208c50124118) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck205314 : Reach st204802 st205314 := reach_run (k:=512) (code:=0x240b10444146208e209310414118821208c4b0222231051c41184221a118a082823044121184e28e208b10144146208f1a02c411102624238828c2c6444118824088c50114118a08e208c4111046243110498820888c504710) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck205826 : Reach st205314 st205826 := reach_run (k:=512) (code:=0x11c41262088823104724118a0228231068e24230844411888820a6620821231411c411890220a310410898822208c504710458422208c4468208b101104648238a04c4c22208c484620a3104688231094710462022822c608) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck206338 : Reach st205826 st206338 := reach_run (k:=512) (code:=0x1882220a310112146208e208c4114608c48410518222202c6824e204c50110518848c4e118822208c502710464d0414118a08208c481118a30849c4118822208c50110498820908c411710c8b1011a09310214058834441462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck206850 : Reach st206338 st206850 := reach_run (k:=512) (code:=0x14608a3882310444118a08231a2c4111046208b8814c4188824c4105046208883a31211c41462088828c413082312044126208e22368c41110518823c212620828231045c5046202208cd20a082310444118a08e65046208242) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck207362 : Reach st206850 st207362 := reach_run (k:=512) (code:=0x441188882093104140999049c4118902208b10468823320888231405c504620824230850414620234126208e2823104441462604411620888231049c41188422823104105188c424246208e108b104468231045882312042) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck207874 : Reach st207362 st207874 := reach_run (k:=512) (code:=0x10444146208e208c4d02208c9041209882221916208e209308411118ba08089310111118828e24318822088c50462823106824231051c4118842209310424118822208c4868e208b10412118822208c441105188238848c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck208386 : Reach st207874 st208386 := reach_run (k:=512) (code:=0x2310844126208c50162088a08c411c4119a410444620908231084e5046208e240b10444268c404411620888231411c98231204414620a082310444118a08e242310414c2362223c214620220931a08e280b104411189042093) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck208898 : Reach st208386 st208898 := reach_run (k:=512) (code:=0x4411842234118908e2823084108588c5041462028828c411c4118822208c4847c4146219050462093882314045a08c41044462088414c411c41260882823084441a31204411621238823104c8814c410504620824231051c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck209410 : Reach st208898 st209410 := reach_run (k:=512) (code:=0x823882598812208c5041046220d10518814e208c4110847140490462084823111a38822c40441262082423320888231111c4146088212310546208c40450462c11c444cc41110458808d0498820848c904710462408888c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck209922 : Reach st209410 st209922 := reach_run (k:=512) (code:=0x316341210462808822c50471308c4110829882310464e820a08c5047104624088c518820a02c41114118d04710464220908c41090518808824c111c501620d11046282082324144418c411710262808a08c111e242310441246) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck210434 : Reach st209922 st210434 := reach_run (k:=512) (code:=0x822c411c5046208483462408828c411104611238448c4045046208240d62088822c411c4c24c4118a08c411104988088a318828e208c4111046282190458820908c41471046348144118820888c411104621238822c41110) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck210946 : Reach st210434 st210946 := reach_run (k:=512) (code:=0x22208c9047948231b0412118828e208c4411d0498820848c4110a118984710458822204c4110688c501141188238908c21110462120a08c4111a08c284710462408828c1312c4118822208c501711118822208c44410518831) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck211458 : Reach st210946 st211458 := reach_run (k:=512) (code:=0x18820a08c4688e208c5011091882820e4c411084628238822c41a0908c411609231a02209994823882310444118902208b10444118824e088c50110458822208c411a204b101710498810a08c50410462408828c411cd208c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck211970 : Reach st211458 st211970 := reach_run (k:=512) (code:=0x231404cd0458810908c21110463d114710462082823111118231204411620a388231a088823121050462082324620a38823108441263410501620888231214e23116208882310444118a0220a310471211882121946202109) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck212482 : Reach st211970 st212482 := reach_run (k:=512) (code:=0x1341310444118848e20a310e411118822f10462809341188238848c2111051620c10498820a02c424710462408828c41110462099441188238a08c4104868c41090518808822c411c50462088508c411888d18222208c411c9) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck212994 : Reach st212482 st212994 := reach_run (k:=512) (code:=0x28239208c1111016208e8828c4044126108e28233208822312104146208d104620938a08c4044116204c48461088828c411c6824c41050462820822c4c08824c411c9308c41110462208828c41042462314710918808822c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck213506 : Reach st212994 st213506 := reach_run (k:=512) (code:=0x231411822312044146108e2223104441188690411620824131051c4322c4044126208282310441446208e22231051106310484118a0214231068e240b10444246202209310444118a08e208c481a209308504058822208c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck214018 : Reach st213506 st214018 := reach_run (k:=512) (code:=0x4446108e240eb10511068c4104126208c5046208b882314044168c111e282310424118a08e208c904121188281134620248231111c40988222c1189088c11620888230849c4098a02242310412c2310444119208e208b1a08a3) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck214530 : Reach st214018 st214530 := reach_run (k:=512) (code:=0x11141189c20822c409104610938d0262808a08c410c908c462221231051c4118820908c41410462208828c43238848c411104628231682310410898488e088b10110498820a08c4111068c441710518820a08c4132208c421) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck215042 : Reach st214530 st215042 := reach_run (k:=512) (code:=0xc90412058824e21231012414cc41188231044411890d1c214620821231042411884211231051c4118823421162022093104140999411c2118902208c904120588228823104714118c8412118828f8828c4046822c411c50462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck215554 : Reach st215042 st215554 := reach_run (k:=512) (code:=0xe08c48110518822208c6822208c5047241182222605888820a3101104988238a02c41110262423c4628c41050462423882326808822c41048462088823624238824c410444620d114118808888c41171062c4111046281082) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck216066 : Reach st215554 st216066 := reach_run (k:=512) (code:=0x822231044411884c5c41262082123105041a3120441162123881310451046202208b104121a31051c414620220931046222308444118a08e20a310410918822c4118a0265046204dc444620888231a228208c411102628239) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck216578 : Reach st216066 st216578 := reach_run (k:=512) (code:=0x240b84232411a20a310504118808a09318238908c4111046282310464420902c90470445898111118228208c4110688c504710458820908c41110462408822c412ce34118822208c4841051886424058822e208c5011074988) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck217090 : Reach st216578 st217090 := reach_run (k:=512) (code:=0x58828218a6202209310471411883444119202108b10410858822e204c5011111883411118822208c42471093310444118a08f10462408828c414710462088823141041262088823111a3883458808424d8420a08c4111046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck217602 : Reach st217090 st217602 := reach_run (k:=512) (code:=0x82d18828e208c41110462423994118820908c21171046220a208c11050462088b04621238828c4104446341110462809208c411c48162088828c4084126341050462823841312044628c1118a08c41110458e8238823250609) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck218114 : Reach st217602 st218114 := reach_run (k:=512) (code:=0x622212310110918420b4058a08e088c4811051886504118821208c50471682310224118888c414620c44126208e280b1044409890820a3104121462099c41188822823104109a310444119202e208b1047141188881423101) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck218626 : Reach st218114 st218626 := reach_run (k:=512) (code:=0x28c41044462093882310844846282080b10444146204e1093104140599044411890220a31046b882310445046208282310412118824e20a31011a09310478a08c41094118984710498822208c412104628084232411c48462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck219138 : Reach st218626 st219138 := reach_run (k:=512) (code:=0x38823140441263410504620888231211c414620828230842411634045046208e241310442328c41041260b10504628238848c404411620a220c620888131211c504620d0484620a0822c404504e6208b88230844411890d188) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck219650 : Reach st219138 st219650 := reach_run (k:=512) (code:=0x24208c41328823101710458820848c41110518808822c409c4846208882311104468c40910462093882314044116208c48262088d09a3104724118822208ca410608c481105188238908c3a1110462808822c4104c88c424) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck220162 : Reach st219650 st220162 := reach_run (k:=512) (code:=0x8c411c6824c4105046482310462408422c411c42462088d0462120848c410484623147104588088232410504620888231211c411921904446209082314045a08c284710162088228c405e209304414058a08e20d1890220a31) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck220674 : Reach st220162 st220674 := reach_run (k:=512) (code:=0x418c41a2108c501141182238908c41110458828c413310444118822e208c481a208b1051f104620888231411c90462082423105a082312042126208e282332088823108441462083a2231045c41188822128c6082423104441) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck221186 : Reach st220674 st221186 := reach_run (k:=512) (code:=0x220a3104710918822208c48410458412204c68238a08c5012411882226118822208c904710498820a08d8508208c4811188b1091c4058822208c4688c504620824231049c4391884220931041411883425046208e2223188a2) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck221698 : Reach st221186 st221698 := reach_run (k:=512) (code:=0x422208c50410498822208c411c904628311046590462823104441a31211c4146108882310481096202282310471206b104411462022093102628232411c4246202208b10424058822208c42473282310412118828f1026344) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck222210 : Reach st221698 st222210 := reach_run (k:=512) (code:=0x498220a08c5047104624088232411a208c41110462413948231820882c41410462108824c411c44162088848c4c088232411104620938d0462808a08c410484623888448c411c4846108234462084823120441460991c5046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck222722 : Reach st222210 st222722 := reach_run (k:=512) (code:=0x710462808a08c411e242310444322c411c4116208242310d20a08c404444620a3882310444118a0220930868210b1047222462022099620888231044211890e8e208b04444058824c411890349046282388231046881314104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck223234 : Reach st222722 st223234 := reach_run (k:=512) (code:=0x21050162088a08c411c211ac211104620908231404ca08c109c4846208482314056208c41110462222e30462408828c41048463410904622238828c40842162088822c40441260d11c5026208882312044624c4109046482) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck223746 : Reach st223234 st223746 := reach_run (k:=512) (code:=0x118a08e108b104121188c5041162022228c411c68231044411890220a310444118822e208c501134231410405882220a31058e209310414118824c41d189022096621238823104c88231408411920824346208b8828c4044126) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck224258 : Reach st223746 st224258 := reach_run (k:=512) (code:=0x208c4121046210d105188238a02c41090462123c444620888231051c4146202209304414119904441189099c4119208d10462088824c404a4118e08e242310444119204341262082823648238a08c4c08888c4118888c41110) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck224770 : Reach st224258 st224770 := reach_run (k:=512) (code:=0x9208c411c4b08c41a220a310110498d0412118a08e208c48110518820848c41110262684714118820902c4146219462022093104714118822208c9040911882092318424e204c5011111883412118821208c484710498822) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck225282 : Reach st224770 st225282 := reach_run (k:=512) (code:=0x8222069b12118428c411101622299c4118808a1918820908c4111046480b8822c4118a08c4111046280882334828e208c41110462821ca08c210484620a382233480a208c41110162088c846210b8828c4111046209022314) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck225794 : Reach st225282 st225794 := reach_run (k:=512) (code:=0x118c4412118828e208c4211a09310414098822204c481711118822208c41278d0462808508c411c4846231110462820824c4104744620a38823108441462191101610888231409c41a2c41110262220828c4044126208e2823) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck226306 : Reach st225794 st226306 := reach_run (k:=512) (code:=0x39208b1011111881420c58822204c444714118820908c4111091880a209988239208c2111046221a118a310444118822e208c501241188231091882342146208e20930441105994104118905105188238848c41108918808a) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck226818 : Reach st226306 st226818 := reach_run (k:=512) (code:=0x208242310444118d411c41192088823104588231204411910a388231a0882231410904620825846208b8822c40441161d04282310444118908e23116208482314104118b4045046208e242310444118888f8824c410424620d) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck227330 : Reach st226818 st227330 := reach_run (k:=512) (code:=0x8c44471051886244118822208c481141188238888c4111046212c10498820a08c50471068c48108518848f1046209ca208c405c44462082434620a0828c4044c22c411c444620888231084414620888231049c4118a0264116) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck227842 : Reach st227330 st227842 := reach_run (k:=512) (code:=0x44118423441192022093104714118822208c4841051882344119208e208c4812904630412058821208c441710498820a02c9040846262111118828e202c4109a08c5058c504620824231a0a38813110510460882d04620888) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck228354 : Reach st227842 st228354 := reach_run (k:=512) (code:=0x1118a31091c4058822208c50414118410908c414708c8b1011049882314118836882231211c4446208890e31048411888220a31068e240b1044111620220996208880b1411c411888220a310504118822208c5045c9823104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck228866 : Reach st228354 st228866 := reach_run (k:=512) (code:=0x35882220a310210458820a08c21171411880882334820908c41110462823988458820908c414109d18808848c414710462088b0462223c211620888231a093882314044119208242310444146208e20931a082123104211189) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck229378 : Reach st228866 st229378 := reach_run (k:=512) (code:=0x2223104121188239208c501141188238888c4622108c50171049822086858a08208c48110518828e208c4111046280883464821202c44471046483110498820a08c411104624238828c411104620a66208c42114118823890) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck229890 : Reach st229378 st229890 := reach_run (k:=512) (code:=0x51c4246202209304444118822208c4468e208b10410918824208c50110458a08e204c411d1046212310498810a08cd9411c411890220a31046882308451046208e22231041211882220a31011a08b102714118822204c4b08) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck230402 : Reach st229890 st230402 := reach_run (k:=512) (code:=0x18828c4118822208c5047109188222605888820a310110498d04714118822208c48111c49882220a31051c4118d011045842090d1882209946202e208c90414118a08f14118808888c40a71062c41104462820a08c41a0908c4) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck230914 : Reach st230402 st230914 := reach_run (k:=512) (code:=0x8b10c8e209310414118a082069890220931049c405882644119202282310410518828e208c4811049882311118822088c42471046b10444118422208c503228231046e240b10444268c410211920888232904718231204214) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck231426 : Reach st230914 st231426 := reach_run (k:=512) (code:=0x8814c41410462025208c608e2423104440a62023411620828232411c4116270222231050411882234118a02e2123104121188c498848c4044116208e28231042211890820a310c888231049c21188822d046088282310444) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck231938 : Reach st231426 st231938 := reach_run (k:=512) (code:=0x88232411c444620d0941188231111842220b18822e208c5011045883a0908c41090918828e20998812208c4111046210d10518828e202c41108462811208c41048462234704462208424c411e212332088813128638822c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck232450 : Reach st231938 st232450 := reach_run (k:=512) (code:=0x2620888231204ca08c4104446208b88235886110518822202c411104624138828c411104634127c4118a02208b1411c4c2308444118902108b10414118822e208c481118a310444118822208c5a08e282310412118822208c5) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck232962 : Reach st232450 st232962 := reach_run (k:=512) (code:=0x1118820b4118848e208c4811051886444118822208c504710745882234118821208b1062209310471111882220d1890820a304411058824e208c9a02208b10462134620888131091c4116208c5016282082324044146c414710) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck233474 : Reach st232962 st233474 := reach_run (k:=512) (code:=0x171046280882324111046208d105188238824c41050167282310462408828c211c6908c41110462220828c6220848c414710462088824c41050262088813131238888c41110462090d0462808a08c409c48461088824c411e2) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck233986 : Reach st233474 st233986 := reach_run (k:=512) (code:=0x31a08282310444118908e231176208880b10444118882108b044712118822219462082093104141193411c4116202209310410918822208c504710464834121188282093101441331211c4058822088c48110518820a02c41) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck234498 : Reach st233986 st234498 := reach_run (k:=512) (code:=0x22c411c50462082434620a3c2118902208b044714118422208c45882234620828231049c209884265046208240b10444118882e2823104441194828304626044146088e22231a08842310919208c408481622238828c404412) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck235010 : Reach st234498 st235010 := reach_run (k:=512) (code:=0x1111b1044211899044446208e210b10441d118a082823104120588c51c41192028828c4118d01620888231211c4146208242308484098a024d046282388231042411890c44126208280b10472411890220a31041405882644) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck235522 : Reach st235010 st235522 := reach_run (k:=512) (code:=0x1011091883471d2118822208b10410498822208c42471046240d10464822208c411104628239208c21110462090222c4044126208e2823320888231211f8828c409a208c411c92118808a08c41048162092282318238d049882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck236034 : Reach st235522 st236034 := reach_run (k:=512) (code:=0x26142230262420828c41042163a093882332808a08c50478984620888231211c41263410444620a082310844146208e4823104441163404504620824230845c4322c4044118a08282310445046208e222310444163084988231) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck236546 : Reach st236034 st236546 := reach_run (k:=512) (code:=0x682310444118888e20a3107110498820a08c2111068c484710518812204c424c20a3101141188238902c411105188231045882314118823920a3101111a310504118822108c504714118820908c411105a310144118823888) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck237058 : Reach st236546 st237058 := reach_run (k:=512) (code:=0x11710462408828c4116204c411111188238824b1820908c41410518808d04988138848c41110462408828c4089046c41271a08c50114118820848c4622208c444710458420a08c41110462408822c1322e204c41110462809) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck237570 : Reach st237058 st237570 := reach_run (k:=512) (code:=0x6208240b104443918844e2093104108593410504620222231051c906310444118a08f14118820908c41471091880842598820882c41104462434708518822208c41110462808824c504710462086905188208232410484664) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck238082 : Reach st237570 st238082 := reach_run (k:=512) (code:=0x2988238823ac411104620908231404ca08c411c484620848233480a208c4111046208b84231204414608a08231a08842314c239208c4091308c4446204c441104988238908c411102621208c518822208c414710462681141) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck238594 : Reach st238082 st238594 := reach_run (k:=512) (code:=0x212118822208b10144118823934118821208c484620a308c848231045c4118882108b1041091882208a31058e20931041409882208d1890210a31091c411b10444246208282310682434610a38828c4044126208f8a08c4111) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck239106 : Reach st238594 st239106 := reach_run (k:=512) (code:=0x240e8828c414710462088823140448462082823111a38822c4044126204282308444118908e20930846880b1111e208c50129046304712118822208c48410498420a02c90470511898110458822208c4111a4318a08e282310) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck239618 : Reach st239106 st239618 := reach_run (k:=512) (code:=0x162088428c40441260d10504628238864624088c518820908c411102628238a08c4104446208886462808824c409c424620d110462420888c4104416209388231084504620d18904c41110918828e20998822208c5041046) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck240130 : Reach st239618 st240130 := reach_run (k:=512) (code:=0x8822c40842462096710458808a08c2104834c411105188238824c110504648230511880882334428e208c4111046282189118820908c414710518808822b1062208c4111608c484710518820a08c6821208c50124118823927) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck240642 : Reach st240130 st240642 := reach_run (k:=512) (code:=0x14710458808684985105016208882314c13882324105046208882314044246108e240b118888c45882082324111a08c504710462408824c40a7882310444118a02e4d04620888231042414620c44119208e2423104441a3110) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck241154 : Reach st240642 st241154 := reach_run (k:=512) (code:=0x2c4290418c411104622238a08c41a0888c414710462108824c211c44462088223121a0824c411101620938823108441263411104620888231411c4126208282332820823120421162134710462088908c4118a1231c1048162) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck241666 : Reach st241154 st241666 := reach_run (k:=512) (code:=0x22358828e208c4111016108a30462408828c414710462088823109050462082584620938814c404411634118a08c4109046240b8828c4111051882058464d01104582238908c41110c8c48110498820a08c9d0471026240882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck242178 : Reach st241666 st242178 := reach_run (k:=512) (code:=0xc8880b1049822314049a08c424710462088828c410411620828231049c41a3120441462084823104c8824c411c4146208242310424116202108c904710918822208b1017882d18822202c412710462808a08c41048462088) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck242690 : Reach st242178 st242690 := reach_run (k:=512) (code:=0xc421104988238a08cc822208c482105188222053620a3882310114118b041211882220a310470d09304414118888208c48110458822e202c4111a08c50110498820908c2628e208c501104648223a08c410904624238828c2) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck243202 : Reach st242690 st243202 := reach_run (k:=512) (code:=0x80b10444118b410504620424231051cc82310444116208282310688422c411c2446088920c620848231a808a08c411c48162088824c414620998820908c41471046240d10518820888c41110471411c411620822231046882) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck243714 : Reach st243202 st243714 := reach_run (k:=512) (code:=0x82093084628231091c144620220a31046242310444118888e64119a410424620a08235880884a31047104620888231204414610888231a0938823140490460a20984610888231091c412620828231091e208c481118a31091c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck244226 : Reach st243714 st244226 := reach_run (k:=512) (code:=0x208b8d0462808a08c41044462088448c411c42462082d046282082312044116219471046109310462823e108c90444118888e208b106220930841405882208d18902e20a3104441188272208c48114118813890d1882220a310) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck244738 : Reach st244226 st244738 := reach_run (k:=512) (code:=0x2998823c4098822208cc908e20a310444058824204c50124118a08e208c411a208c48110498820a08c504710462208828c4106888c411104621238a08b1820902c414620a31010e84988238a08c4111046498210458822202c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck245250 : Reach st244738 st245250 := reach_run (k:=512) (code:=0x24118888e482310412098888208b10110498d04714118822108c48162314620821231211c1118a0222231041211882221946208e209310414058834c8822c4044446208e282310424098a08208b106824231045c209620288) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck245762 : Reach st245250 st245762 := reach_run (k:=512) (code:=0x208282310442118902208c9091c4118826510462022823084121a31051c1146202209310414118822282310171046b04244118822208d8a0265046208e242310444274620a082310412118a08e2c11888220a310444058d04) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck246274 : Reach st245762 st246274 := reach_run (k:=512) (code:=0x120223446208e242310424118908f1a08b10414058828e208c4c42208b10210918822208c502714118820908c46222123101441463045c680b0844411890810a310e444118824e208c50110d231045882311188822c418b8822c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck246786 : Reach st246274 st246786 := reach_run (k:=512) (code:=0x208c21114118808888c1111418c4392710462808a08c41a0882c411049188238824c4105046208c9046240d10458814e208c41108462820822c111104622238828c40441262082823320888231211c4116208d10518820823) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck247298 : Reach st246786 st247298 := reach_run (k:=512) (code:=0x311118820908c41471046344110918812202c4244608c484710464821208c41110462808824c41471308c41110462220822c6820848c4147104624088e2324246204c41144118d0471411b1041211882821918902209308471) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck247810 : Reach st247298 st247810 := reach_run (k:=512) (code:=0x11710462108828c4328208c41110462823934118822208c211e482312042126208e28231188883462408828c411101588299c4118808822c4104874610888231411c4126208c50464820a08c4042168c214710162088223141) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck248322 : Reach st247810 st248322 := reach_run (k:=512) (code:=0x46208282310434828c405c4126208280b320884131204211608a38823104510462085208c60824231051c409920234126208c504620888232411c444620888231048682312045046208e220b118888231084411620828231) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck248834 : Reach st248322 st248834 := reach_run (k:=512) (code:=0x1046242388c518820908c4126208c468220a310471085882220a310410498820a04c9a08e28231011111882888318822208c50471046483a0908c4c28108c901111331045c4118822088c481a20a310444058824e208c50124) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck249346 : Reach st248834 st249346 := reach_run (k:=512) (code:=0x4104834c41110258808824c411c504620888131090414620888231049c4118a0264119208f1205882220b4620a3882308444058a420e08c48110518828e208c6822208c5012411881096098848e20a310110498820a08c411) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck249858 : Reach st249346 st249858 := reach_run (k:=512) (code:=0x462604444620a388131044681314105046c410484620a38823240450462088d04610888231211c411621904446209082312044119208e222310444118a0c98824c41042462823883462408822c41044518c11104622238508c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck250370 : Reach st249858 st250370 := reach_run (k:=512) (code:=0x120988222123101104cc904441199045c411890220a31051882308444118a08e22230844405884d04116202208b104714059c822208c4811051882344118823948231011411630412118822208c904710498210a08c9047c42) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck250882 : Reach st250370 st250882 := reach_run (k:=512) (code:=0x8208c90444118d049c1118a0228230441211882208a3104708498d0414118a08208c48288c518848e208c41110918e823c504620424231045c132314044126208240b10684a08c411c4116208212310444118a0228231068e) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck251394 : Reach st250882 st251394 := reach_run (k:=512) (code:=0x18888e208b1062209310410858821088c42471045882220a3104c208c4411411b1047121a310444118842209310414119208e2823101091a310504118822208c50273282310412058828c21462022094c411c4118a088c1189) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck251906 : Reach st251394 st251906 := reach_run (k:=512) (code:=0x5188234405882210a3104714118820902c41084518808d04988238a08c411104629816222310444118824e1d08c501a2823044121188c444132c405c41161082d04620888131204414620a3882310444118a084d046208282) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck252418 : Reach st251906 st252418 := reach_run (k:=512) (code:=0x88645880b8824c40850461084a08c4044446208e4832620888231404504620d0481620a38823110446272c410424620888231206b8828c410444cc412788231404411928238823104240962082093104141198a11c41189022) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck252930 : Reach st252418 st252930 := reach_run (k:=512) (code:=0x208222310484118a02208b104710918822208d620a3882310444118a2238c11890220a310504098822208c50471049882226118822208c50110464d04714058822208c48410498422202b104711118d01141188231211842) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck253442 : Reach st252930 st253442 := reach_run (k:=512) (code:=0x8b101441188238848c41108462408824c4322208c412710746280934118824202c4111029882e38824c410504628231068c481105188239208c4132208c48414118820884c414710462108824c4118a431882228231017111a3) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck253954 : Reach st253442 st253954 := reach_run (k:=512) (code:=0x902c41110462223104588222191888d1c414620220931041409990444118908e20a31041d2058822882310114119304712118422208b1041a08b10414118848e208c44110458828f10462088d04628238424c1104846231090) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck254466 : Reach st253954 st254466 := reach_run (k:=512) (code:=0x8824c40850462123881312044624c4109046208a208c680b8823241048161088828c4044126208e280b10688222c410444620a220c62093882314042116204242310444246c4147104cc4109046282082312068828c411c) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck254978 : Reach st254466 st254978 := reach_run (k:=512) (code:=0x18822e084c4211111882090d18822208c90471049882314118822208c481104758822e23118822208c4243282310410918828e208c69022128c411882310444118888e208b10414118d0484118a0224231411c4c23104441162) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck255490 : Reach st254978 st255490 := reach_run (k:=512) (code:=0x2324105046108882312c238828c4111046108c9a08c501111188238902c471110518828208c4105a08c412708462408828c4320884c410844628238822c21110462220428c4188824c111c504620888698c48478828c411101) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck256002 : Reach st255490 st256002 := reach_run (k:=512) (code:=0x888231411c504610d0481620882231105104cc412710162088823121041262048823084714118a0248231047c9046208d105188238822c4104816208882311044146088e3424620888231404a4118c10482620a38828c4044) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck256514 : Reach st256002 st256514 := reach_run (k:=512) (code:=0x41044462822f18231084414620a388231a0888131410411620889c231111c411620220931a08222310444118908e13146208210ac4104118a02212310471205882221946208c412620828132682388231404444620a082310) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck257026 : Reach st256514 st257026 := reach_run (k:=512) (code:=0x8c6a024d046208e28231044429188304126108280b1047241d1890220a304458823104c8908c405c50460882134620a0822c4044126208e28231044412620220b4621244118824e208c421328231041642310444118902e108b) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck257538 : Reach st257026 st257538 := reach_run (k:=512) (code:=0x38a04cc822208c484105188234c8231045c4096202212310412118822108c44471a09310410918a082823130222231051c4098822208c50110498820882c4628e2123101441182209a118822208c484710464822208c41110) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck258050 : Reach st257538 st258050 := reach_run (k:=512) (code:=0x68114118820908c414710c8c50108458823c424620e888231091c411620a220c620848231404504620d1c484620888231404411920822231411c41189034414610a082310444118a08e482310412058822c41188422093102) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck258562 : Reach st258050 st258562 := reach_run (k:=512) (code:=0x32411c144620222346088880b104443231411ce50462082423620a08269880a208c4117104620923026240b10518822208c412710462409208c4104c88c411104648238824c1a20a08c41110462408828c4247101620888231) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck259074 : Reach st258562 st259074 := reach_run (k:=512) (code:=0x20a31046212311888848c411c5046208281314104118902208b08ca3882310444118a024d04620888230851c411620220931041411882120d18908e20a31044414620a610462022823104712058821105310410498823109) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck259586 : Reach st259074 st259586 := reach_run (k:=512) (code:=0x888231206b8824c410901620888238a02208c9411c411882344146208f10498420a08cc822e088c48110518820882c211084588239482318261211882220a31011a093104714118422208c48411118220908c41271a08c441) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck260098 : Reach st259586 st260098 := reach_run (k:=512) (code:=0x310412c231110411920220931d02714058822208c4811188b10411118828e208c4342208b1041211882220a36204e209304414118b4118508c4044446208e290c6208883462820508c4104446208e48231405104cc41042462) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck260610 : Reach st260098 st260610 := reach_run (k:=512) (code:=0x41a312044126208b882308444116208c44460882434620a38828c4044119208c50462088a08c411c4116208282310444118a0265046108e241310442268c414104608888231411c411890220a310444118d0444098a08e482) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck261122 : Reach st260610 st261122 := reach_run (k:=512) (code:=0x238908c41104518808e822c4320a08c90471046264111118814208c4111a08c504714118820902c41478848c4044846208e2684620888231110414621904246209388231404424620824230844414620b1c412620828231410) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck261634 : Reach st261122 st261634 := reach_run (k:=512) (code:=0x6210be2223105110718824e208c5011045883412118822208c90172413310444118822208c48110518828e204c41110462220448c41050462234710462108824c4118902c4111046242388232411a20a310504118808a08c64) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ck262144 : Reach st261634 st262144 := reach_run (k:=510) (code:=0xb104724246202208b104120988224c118902e20a310444118d0498423140441460b09c484620888c462220824c6820a08c5047102624088c518422202c4111046282388232410481620a086262408824c409c444620d1104) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem replay : Reach st2 st262144 := (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck514 ck1026) (Reach.trans ck1538 ck2050)) (Reach.trans (Reach.trans ck2562 ck3074) (Reach.trans ck3586 ck4098))) (Reach.trans (Reach.trans (Reach.trans ck4610 ck5122) (Reach.trans ck5634 ck6146)) (Reach.trans (Reach.trans ck6658 ck7170) (Reach.trans ck7682 ck8194)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck8706 ck9218) (Reach.trans ck9730 ck10242)) (Reach.trans (Reach.trans ck10754 ck11266) (Reach.trans ck11778 ck12290))) (Reach.trans (Reach.trans (Reach.trans ck12802 ck13314) (Reach.trans ck13826 ck14338)) (Reach.trans (Reach.trans ck14850 ck15362) (Reach.trans ck15874 ck16386))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck16898 ck17410) (Reach.trans ck17922 ck18434)) (Reach.trans (Reach.trans ck18946 ck19458) (Reach.trans ck19970 ck20482))) (Reach.trans (Reach.trans (Reach.trans ck20994 ck21506) (Reach.trans ck22018 ck22530)) (Reach.trans (Reach.trans ck23042 ck23554) (Reach.trans ck24066 ck24578)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck25090 ck25602) (Reach.trans ck26114 ck26626)) (Reach.trans (Reach.trans ck27138 ck27650) (Reach.trans ck28162 ck28674))) (Reach.trans (Reach.trans (Reach.trans ck29186 ck29698) (Reach.trans ck30210 ck30722)) (Reach.trans (Reach.trans ck31234 ck31746) (Reach.trans ck32258 ck32770)))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck33282 ck33794) (Reach.trans ck34306 ck34818)) (Reach.trans (Reach.trans ck35330 ck35842) (Reach.trans ck36354 ck36866))) (Reach.trans (Reach.trans (Reach.trans ck37378 ck37890) (Reach.trans ck38402 ck38914)) (Reach.trans (Reach.trans ck39426 ck39938) (Reach.trans ck40450 ck40962)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck41474 ck41986) (Reach.trans ck42498 ck43010)) (Reach.trans (Reach.trans ck43522 ck44034) (Reach.trans ck44546 ck45058))) (Reach.trans (Reach.trans (Reach.trans ck45570 ck46082) (Reach.trans ck46594 ck47106)) (Reach.trans (Reach.trans ck47618 ck48130) (Reach.trans ck48642 ck49154))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck49666 ck50178) (Reach.trans ck50690 ck51202)) (Reach.trans (Reach.trans ck51714 ck52226) (Reach.trans ck52738 ck53250))) (Reach.trans (Reach.trans (Reach.trans ck53762 ck54274) (Reach.trans ck54786 ck55298)) (Reach.trans (Reach.trans ck55810 ck56322) (Reach.trans ck56834 ck57346)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck57858 ck58370) (Reach.trans ck58882 ck59394)) (Reach.trans (Reach.trans ck59906 ck60418) (Reach.trans ck60930 ck61442))) (Reach.trans (Reach.trans (Reach.trans ck61954 ck62466) (Reach.trans ck62978 ck63490)) (Reach.trans (Reach.trans ck64002 ck64514) (Reach.trans ck65026 ck65538))))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck66050 ck66562) (Reach.trans ck67074 ck67586)) (Reach.trans (Reach.trans ck68098 ck68610) (Reach.trans ck69122 ck69634))) (Reach.trans (Reach.trans (Reach.trans ck70146 ck70658) (Reach.trans ck71170 ck71682)) (Reach.trans (Reach.trans ck72194 ck72706) (Reach.trans ck73218 ck73730)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck74242 ck74754) (Reach.trans ck75266 ck75778)) (Reach.trans (Reach.trans ck76290 ck76802) (Reach.trans ck77314 ck77826))) (Reach.trans (Reach.trans (Reach.trans ck78338 ck78850) (Reach.trans ck79362 ck79874)) (Reach.trans (Reach.trans ck80386 ck80898) (Reach.trans ck81410 ck81922))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck82434 ck82946) (Reach.trans ck83458 ck83970)) (Reach.trans (Reach.trans ck84482 ck84994) (Reach.trans ck85506 ck86018))) (Reach.trans (Reach.trans (Reach.trans ck86530 ck87042) (Reach.trans ck87554 ck88066)) (Reach.trans (Reach.trans ck88578 ck89090) (Reach.trans ck89602 ck90114)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck90626 ck91138) (Reach.trans ck91650 ck92162)) (Reach.trans (Reach.trans ck92674 ck93186) (Reach.trans ck93698 ck94210))) (Reach.trans (Reach.trans (Reach.trans ck94722 ck95234) (Reach.trans ck95746 ck96258)) (Reach.trans (Reach.trans ck96770 ck97282) (Reach.trans ck97794 ck98306)))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck98818 ck99330) (Reach.trans ck99842 ck100354)) (Reach.trans (Reach.trans ck100866 ck101378) (Reach.trans ck101890 ck102402))) (Reach.trans (Reach.trans (Reach.trans ck102914 ck103426) (Reach.trans ck103938 ck104450)) (Reach.trans (Reach.trans ck104962 ck105474) (Reach.trans ck105986 ck106498)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck107010 ck107522) (Reach.trans ck108034 ck108546)) (Reach.trans (Reach.trans ck109058 ck109570) (Reach.trans ck110082 ck110594))) (Reach.trans (Reach.trans (Reach.trans ck111106 ck111618) (Reach.trans ck112130 ck112642)) (Reach.trans (Reach.trans ck113154 ck113666) (Reach.trans ck114178 ck114690))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck115202 ck115714) (Reach.trans ck116226 ck116738)) (Reach.trans (Reach.trans ck117250 ck117762) (Reach.trans ck118274 ck118786))) (Reach.trans (Reach.trans (Reach.trans ck119298 ck119810) (Reach.trans ck120322 ck120834)) (Reach.trans (Reach.trans ck121346 ck121858) (Reach.trans ck122370 ck122882)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck123394 ck123906) (Reach.trans ck124418 ck124930)) (Reach.trans (Reach.trans ck125442 ck125954) (Reach.trans ck126466 ck126978))) (Reach.trans (Reach.trans (Reach.trans ck127490 ck128002) (Reach.trans ck128514 ck129026)) (Reach.trans (Reach.trans ck129538 ck130050) (Reach.trans ck130562 ck131074)))))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck131586 ck132098) (Reach.trans ck132610 ck133122)) (Reach.trans (Reach.trans ck133634 ck134146) (Reach.trans ck134658 ck135170))) (Reach.trans (Reach.trans (Reach.trans ck135682 ck136194) (Reach.trans ck136706 ck137218)) (Reach.trans (Reach.trans ck137730 ck138242) (Reach.trans ck138754 ck139266)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck139778 ck140290) (Reach.trans ck140802 ck141314)) (Reach.trans (Reach.trans ck141826 ck142338) (Reach.trans ck142850 ck143362))) (Reach.trans (Reach.trans (Reach.trans ck143874 ck144386) (Reach.trans ck144898 ck145410)) (Reach.trans (Reach.trans ck145922 ck146434) (Reach.trans ck146946 ck147458))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck147970 ck148482) (Reach.trans ck148994 ck149506)) (Reach.trans (Reach.trans ck150018 ck150530) (Reach.trans ck151042 ck151554))) (Reach.trans (Reach.trans (Reach.trans ck152066 ck152578) (Reach.trans ck153090 ck153602)) (Reach.trans (Reach.trans ck154114 ck154626) (Reach.trans ck155138 ck155650)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck156162 ck156674) (Reach.trans ck157186 ck157698)) (Reach.trans (Reach.trans ck158210 ck158722) (Reach.trans ck159234 ck159746))) (Reach.trans (Reach.trans (Reach.trans ck160258 ck160770) (Reach.trans ck161282 ck161794)) (Reach.trans (Reach.trans ck162306 ck162818) (Reach.trans ck163330 ck163842)))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck164354 ck164866) (Reach.trans ck165378 ck165890)) (Reach.trans (Reach.trans ck166402 ck166914) (Reach.trans ck167426 ck167938))) (Reach.trans (Reach.trans (Reach.trans ck168450 ck168962) (Reach.trans ck169474 ck169986)) (Reach.trans (Reach.trans ck170498 ck171010) (Reach.trans ck171522 ck172034)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck172546 ck173058) (Reach.trans ck173570 ck174082)) (Reach.trans (Reach.trans ck174594 ck175106) (Reach.trans ck175618 ck176130))) (Reach.trans (Reach.trans (Reach.trans ck176642 ck177154) (Reach.trans ck177666 ck178178)) (Reach.trans (Reach.trans ck178690 ck179202) (Reach.trans ck179714 ck180226))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck180738 ck181250) (Reach.trans ck181762 ck182274)) (Reach.trans (Reach.trans ck182786 ck183298) (Reach.trans ck183810 ck184322))) (Reach.trans (Reach.trans (Reach.trans ck184834 ck185346) (Reach.trans ck185858 ck186370)) (Reach.trans (Reach.trans ck186882 ck187394) (Reach.trans ck187906 ck188418)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck188930 ck189442) (Reach.trans ck189954 ck190466)) (Reach.trans (Reach.trans ck190978 ck191490) (Reach.trans ck192002 ck192514))) (Reach.trans (Reach.trans (Reach.trans ck193026 ck193538) (Reach.trans ck194050 ck194562)) (Reach.trans (Reach.trans ck195074 ck195586) (Reach.trans ck196098 ck196610))))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck197122 ck197634) (Reach.trans ck198146 ck198658)) (Reach.trans (Reach.trans ck199170 ck199682) (Reach.trans ck200194 ck200706))) (Reach.trans (Reach.trans (Reach.trans ck201218 ck201730) (Reach.trans ck202242 ck202754)) (Reach.trans (Reach.trans ck203266 ck203778) (Reach.trans ck204290 ck204802)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck205314 ck205826) (Reach.trans ck206338 ck206850)) (Reach.trans (Reach.trans ck207362 ck207874) (Reach.trans ck208386 ck208898))) (Reach.trans (Reach.trans (Reach.trans ck209410 ck209922) (Reach.trans ck210434 ck210946)) (Reach.trans (Reach.trans ck211458 ck211970) (Reach.trans ck212482 ck212994))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck213506 ck214018) (Reach.trans ck214530 ck215042)) (Reach.trans (Reach.trans ck215554 ck216066) (Reach.trans ck216578 ck217090))) (Reach.trans (Reach.trans (Reach.trans ck217602 ck218114) (Reach.trans ck218626 ck219138)) (Reach.trans (Reach.trans ck219650 ck220162) (Reach.trans ck220674 ck221186)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck221698 ck222210) (Reach.trans ck222722 ck223234)) (Reach.trans (Reach.trans ck223746 ck224258) (Reach.trans ck224770 ck225282))) (Reach.trans (Reach.trans (Reach.trans ck225794 ck226306) (Reach.trans ck226818 ck227330)) (Reach.trans (Reach.trans ck227842 ck228354) (Reach.trans ck228866 ck229378)))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck229890 ck230402) (Reach.trans ck230914 ck231426)) (Reach.trans (Reach.trans ck231938 ck232450) (Reach.trans ck232962 ck233474))) (Reach.trans (Reach.trans (Reach.trans ck233986 ck234498) (Reach.trans ck235010 ck235522)) (Reach.trans (Reach.trans ck236034 ck236546) (Reach.trans ck237058 ck237570)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck238082 ck238594) (Reach.trans ck239106 ck239618)) (Reach.trans (Reach.trans ck240130 ck240642) (Reach.trans ck241154 ck241666))) (Reach.trans (Reach.trans (Reach.trans ck242178 ck242690) (Reach.trans ck243202 ck243714)) (Reach.trans (Reach.trans ck244226 ck244738) (Reach.trans ck245250 ck245762))))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck246274 ck246786) (Reach.trans ck247298 ck247810)) (Reach.trans (Reach.trans ck248322 ck248834) (Reach.trans ck249346 ck249858))) (Reach.trans (Reach.trans (Reach.trans ck250370 ck250882) (Reach.trans ck251394 ck251906)) (Reach.trans (Reach.trans ck252418 ck252930) (Reach.trans ck253442 ck253954)))) (Reach.trans (Reach.trans (Reach.trans (Reach.trans ck254466 ck254978) (Reach.trans ck255490 ck256002)) (Reach.trans (Reach.trans ck256514 ck257026) (Reach.trans ck257538 ck258050))) (Reach.trans (Reach.trans (Reach.trans ck258562 ck259074) (Reach.trans ck259586 ck260098)) (Reach.trans (Reach.trans ck260610 ck261122) (Reach.trans ck261634 ck262144)))))))))
end A430.Check

/- Fixed430 -/
namespace A430
open OMA.S_oeis_a356430 Check

theorem fixed_prefix {n : ℕ} (hn : 1 ≤ n) (hb : n≤262144) :
    a n=n ↔ n=1 ∨ n=2 ∨ n=9 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [canonical_eq]
  have final : Matches st262144 :=
    replay Matches (fun _ _ _ h hm => checked_progress hm h) initial_match
  have hi : i < st262144.ix := by change i<262144;omega
  rw [final.fixed i hi]
  simp [special,or_assoc]

end A430

/- Solve430 -/
open OMA.S_oeis_a356430

theorem OMA.solution : type_of% @OMA.S_oeis_a356430.main := by
  refine ⟨A430.permutation,?_⟩
  ext n
  change (1 ≤ n ∧ a n = n) ↔ _
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  by_cases hn : 1 ≤ n
  · by_cases hb : n ≤ 262144
    · simp only [hn,true_and]
      exact A430.fixed_prefix hn hb
    · have he := A430.no_late_fixed (n := n) (by omega)
      omega
  · omega

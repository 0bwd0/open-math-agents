import OMAStatements.S_oeis_a212814
import Mathlib

namespace OMA.A212814Aux
open OMA.S_oeis_a212814

theorem nil_of_sum_zero (l : List ℕ) (hp : ∀ p ∈ l, p.Prime) (hs : l.sum = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons p t =>
    have h2 := (hp p (by simp)).two_le
    simp at hs
    omega

theorem mem_primeLists : ∀ (fuel w low : ℕ) (l : List ℕ), w ≤ fuel →
    (l ∈ primeLists fuel w low ↔
      l.Pairwise (· ≤ ·) ∧ (∀ p ∈ l, p.Prime ∧ low ≤ p) ∧ l.sum = w)
  | 0, w, low, l, hw => by
    have hw0 : w = 0 := by omega
    subst hw0
    simp only [primeLists, if_true, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨-, hp, hs⟩
      exact nil_of_sum_zero l (fun p hp' => (hp p hp').1) hs
  | fuel + 1, w, low, l, hw => by
    by_cases hw0 : w = 0
    · subst hw0
      simp only [primeLists, if_true, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨-, hp, hs⟩
        exact nil_of_sum_zero l (fun p hp' => (hp p hp').1) hs
    · simp only [primeLists, if_neg hw0, List.mem_flatMap, List.mem_range]
      constructor
      · rintro ⟨p, hpw, hmem⟩
        split_ifs at hmem with hc
        · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hmem
          have h2 := hc.2.two_le
          obtain ⟨hs, hpr, hsum⟩ := (mem_primeLists fuel (w - p) p l' (by omega)).mp hl'
          refine ⟨List.pairwise_cons.mpr ⟨fun x hx => (hpr x hx).2, hs⟩, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hc.2, hc.1⟩
            · exact ⟨(hpr x hx).1, le_trans hc.1 (hpr x hx).2⟩
          · simp only [List.sum_cons, hsum]; omega
        · simp at hmem
      · rintro ⟨hs, hpr, hsum⟩
        cases l with
        | nil => simp at hsum; omega
        | cons p l' =>
          simp only [List.sum_cons] at hsum
          have hpp := hpr p (by simp)
          have h2 := hpp.1.two_le
          refine ⟨p, by omega, ?_⟩
          rw [if_pos ⟨hpp.2, hpp.1⟩]
          refine List.mem_map.mpr ⟨l', ?_, rfl⟩
          have hs' := List.pairwise_cons.mp hs
          refine (mem_primeLists fuel (w - p) p l' (by omega)).mpr ⟨hs'.2, ?_, by omega⟩
          intro x hx
          exact ⟨(hpr x (by simp [hx])).1, hs'.1 x hx⟩

theorem head_of_mem (fuel w low p : ℕ) (x : List ℕ)
    (h : x ∈ (if low ≤ p ∧ Nat.Prime p then
      (primeLists fuel (w - p) p).map (List.cons p) else [])) : x.head? = some p := by
  split_ifs at h
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
    rfl
  · simp at h

theorem nodup_primeLists : ∀ (fuel w low : ℕ), (primeLists fuel w low).Nodup
  | 0, w, low => by
    simp only [primeLists]
    split_ifs <;> simp
  | fuel + 1, w, low => by
    simp only [primeLists]
    split_ifs
    · simp
    · rw [List.nodup_flatMap]
      constructor
      · intro p _
        split_ifs
        · exact (nodup_primeLists fuel _ _).map List.cons_injective
        · simp
      · refine List.Pairwise.imp ?_ List.nodup_range
        intro a b hab x hxa hxb
        have h1 := head_of_mem fuel w low a x hxa
        have h2 := head_of_mem fuel w low b x hxb
        rw [h1] at h2
        exact hab (Option.some.inj h2)

theorem card_pp (w : ℕ) : (primePartitions w).card = (primeLists w w 2).length :=
  List.toFinset_card_of_nodup (nodup_primeLists w w 2)

theorem mem_pp (w : ℕ) (l : List ℕ) : l ∈ primePartitions w ↔
    l.Pairwise (· ≤ ·) ∧ (∀ p ∈ l, p.Prime) ∧ l.sum = w := by
  simp only [primePartitions, List.mem_toFinset]
  rw [mem_primeLists w w 2 l le_rfl]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, fun p hp => (b p hp).1, c⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, fun p hp => ⟨b p hp, (b p hp).two_le⟩, c⟩

theorem pf_of_sorted (l : List ℕ) (hs : l.Pairwise (· ≤ ·)) (hp : ∀ p ∈ l, p.Prime) :
    Nat.primeFactorsList l.prod = l := by
  have hperm := Nat.primeFactorsList_unique (n := l.prod) rfl hp
  exact (List.Perm.eq_of_pairwise' hs (Nat.primeFactorsList_sorted _).pairwise hperm).symm

theorem cube_le (p : ℕ) : p ^ 3 ≤ 3 ^ p := by
  rcases Nat.lt_or_ge p 3 with h | h
  · interval_cases p <;> norm_num
  · induction p, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : 3 * (k * k) ≤ k * (k * k) := Nat.mul_le_mul_right _ hk
      have h2 : 3 * k ≤ k * k := Nat.mul_le_mul_right _ hk
      have h3 : (k + 1) ^ 3 ≤ 3 * k ^ 3 := by
        have e1 : (k + 1) ^ 3 = k * (k * k) + 3 * (k * k) + 3 * k + 1 := by ring
        have e2 : k ^ 3 = k * (k * k) := by ring
        rw [e1, e2]; omega
      rw [pow_succ 3 k]
      calc (k + 1) ^ 3 ≤ 3 * k ^ 3 := h3
        _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_left _ ih
        _ = 3 ^ k * 3 := by ring

theorem list_cube (l : List ℕ) : l.prod ^ 3 ≤ 3 ^ l.sum := by
  induction l with
  | nil => simp
  | cons p t ih =>
    simp only [List.prod_cons, List.sum_cons, mul_pow, pow_add]
    exact Nat.mul_le_mul (cube_le p) ih

theorem bound (n : ℕ) (hn : n ≠ 0) : n ^ 3 ≤ 3 ^ (advance n - 1) := by
  have := list_cube (Nat.primeFactorsList n)
  rw [Nat.prod_primeFactorsList hn] at this
  simpa [advance] using this

theorem step1 (n : ℕ) : firstArrival 1 n ↔ n ∈ oneStep := by
  simp only [firstArrival]
  constructor
  · rintro ⟨h7, h8, ha⟩
    have hb := bound n (by omega)
    rw [ha] at hb
    have : n ≤ 12 := by
      by_contra hc
      have : 13 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at hb this
      omega
    interval_cases n <;> simp_all [advance, oneStep]
  · intro h
    simp only [oneStep, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp [advance]

theorem step2 (n : ℕ) : firstArrival 2 n ↔ n ∈ twoSteps := by
  have e : firstArrival 2 n ↔ 7 ≤ n ∧ n ≠ 8 ∧ firstArrival 1 (advance n) := Iff.rfl
  rw [e, step1]
  constructor
  · rintro ⟨h7, h8, ha⟩
    have hb := bound n (by omega)
    have hle : advance n ≤ 12 := by
      simp only [oneStep, Finset.mem_insert, Finset.mem_singleton] at ha; omega
    have hb2 : n ^ 3 ≤ 3 ^ 11 :=
      le_trans hb (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : n ≤ 56 := by
      by_contra hc
      have : 57 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at hb2 this
      omega
    interval_cases n <;> simp_all [advance, oneStep, twoSteps]
  · intro h
    simp only [twoSteps, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [advance, oneStep]

theorem step3 (n : ℕ) : firstArrival 3 n ↔ 7 ≤ n ∧ n ≠ 8 ∧ advance n ∈ twoSteps := by
  have e : firstArrival 3 n ↔ 7 ≤ n ∧ n ≠ 8 ∧ firstArrival 2 (advance n) := Iff.rfl
  rw [e, step2]

theorem step3' (n : ℕ) : firstArrival 3 n ↔ n ≠ 0 ∧ advance n ∈ twoSteps := by
  rw [step3]
  constructor
  · rintro ⟨h7, -, h⟩; exact ⟨by omega, h⟩
  · rintro ⟨h0, h⟩
    have h7 : 7 ≤ n := by
      by_contra hc
      interval_cases n <;> simp_all [advance, twoSteps]
    refine ⟨h7, ?_, h⟩
    rintro rfl
    simp [advance, twoSteps] at h

def D : Finset (List ℕ) := twoSteps.biUnion (fun m => primePartitions (m - 1))

theorem set3 : {n : ℕ | firstArrival 3 n} = ((D.image List.prod : Finset ℕ) : Set ℕ) := by
  ext n
  simp only [Set.mem_ofPred_eq, step3', Finset.coe_image, Set.mem_image, Finset.mem_coe, D,
    Finset.mem_biUnion, mem_pp]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨Nat.primeFactorsList n, ⟨advance n, h, (Nat.primeFactorsList_sorted n).pairwise,
      fun p hp => Nat.prime_of_mem_primeFactorsList hp, by simp [advance]⟩,
      Nat.prod_primeFactorsList h0⟩
  · rintro ⟨l, ⟨m, hm, hs, hp, hsum⟩, rfl⟩
    have hpf := pf_of_sorted l hs hp
    have hm9 : 9 ≤ m := by
      simp only [twoSteps, Finset.mem_insert, Finset.mem_singleton] at hm; omega
    refine ⟨?_, ?_⟩
    · intro h0
      rw [h0] at hpf
      simp at hpf
      subst hpf
      simp at hsum
      omega
    · have : advance l.prod = m := by
        simp only [advance, hpf, hsum]; omega
      rw [this]; exact hm

theorem card3 : ({n : ℕ | firstArrival 3 n}).ncard =
    (∑ n ∈ twoSteps, (primePartitions (n - 1)).card) := by
  rw [set3, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  · unfold D
    rw [Finset.card_biUnion]
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro l hla hlb
    rw [mem_pp] at hla hlb
    have h9a : 9 ≤ a := by
      simp only [Finset.mem_coe, twoSteps, Finset.mem_insert, Finset.mem_singleton] at ha; omega
    have h9b : 9 ≤ b := by
      simp only [Finset.mem_coe, twoSteps, Finset.mem_insert, Finset.mem_singleton] at hb; omega
    apply hab
    have := hla.2.2.symm.trans hlb.2.2
    omega
  · intro x hx y hy hxy
    simp only [D, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, mem_pp] at hx hy
    obtain ⟨_, _, hxs, hxp, _⟩ := hx
    obtain ⟨_, _, hys, hyp, _⟩ := hy
    rw [← pf_of_sorted x hxs hxp, ← pf_of_sorted y hys hyp, hxy]

theorem sum2 : (∑ n ∈ twoSteps, (primePartitions (n - 1)).card) = 2632 := by
  simp only [card_pp]
  decide +kernel

theorem sum1 : (∑ n ∈ oneStep, (primePartitions (n - 1)).card) = 12 := by
  simp only [card_pp]
  decide +kernel

end OMA.A212814Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a212814.main := by
  refine ⟨?_, ?_, OMA.A212814Aux.card3, OMA.A212814Aux.sum2, OMA.A212814Aux.sum1⟩
  · ext n; exact OMA.A212814Aux.step1 n
  · ext n; exact OMA.A212814Aux.step2 n

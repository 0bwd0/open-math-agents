import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R41
import Mathlib

lemma auxE1052_fac_prod (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q =
      if q ∈ S then n.factorization q else 0 := by
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hS hp)).1
  have hne : ∀ p ∈ S, p ^ n.factorization p ≠ 0 :=
    fun p hp => pow_ne_zero _ (hprime p hp).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hterm : ∀ p ∈ S, (p ^ n.factorization p).factorization q =
      if p = q then n.factorization p else 0 := by
    intro p hp
    rw [Nat.factorization_pow, (hprime p hp).factorization]
    simp [Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm]
  by_cases hq : q ∈ S
  · rw [if_pos hq, Finset.sum_eq_single q]
    · rw [if_pos rfl]
    · intro b _ hbq
      rw [if_neg hbq]
    · intro h
      exact absurd hq h
  · rw [if_neg hq]
    apply Finset.sum_eq_zero
    intro p hp
    rw [if_neg]
    rintro rfl
    exact hq hp

lemma auxE1052_prod_ne (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.mem_primeFactors.mp (hS hp)).1.ne_zero

lemma auxE1052_prod_dvd (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (auxE1052_prod_ne n S hS) hn]
  intro q
  rw [auxE1052_fac_prod n S hS q]
  split_ifs with h
  · exact le_refl _
  · exact Nat.zero_le _

lemma auxE1052_div_ne (n d : ℕ) (hn : n ≠ 0) (hd : d ∣ n) (hd0 : d ≠ 0) : n / d ≠ 0 := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    exact hn hk
  rw [hk, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd0)]
  exact hk0

lemma auxE1052_prod_coprime (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    Nat.Coprime (∏ p ∈ S, p ^ n.factorization p)
      (n / ∏ p ∈ S, p ^ n.factorization p) := by
  set d := ∏ p ∈ S, p ^ n.factorization p with hd
  have hd0 : d ≠ 0 := auxE1052_prod_ne n S hS
  have hdvd : d ∣ n := auxE1052_prod_dvd n hn S hS
  have hdiv0 : n / d ≠ 0 := auxE1052_div_ne n d hn hdvd hd0
  show Nat.gcd d (n / d) = 1
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hd0) one_ne_zero
  intro q
  rw [Nat.factorization_gcd hd0 hdiv0, Nat.factorization_div hdvd, Nat.factorization_one]
  have h1 : (d.factorization ⊓ (n.factorization - d.factorization)) q =
      min (d.factorization q) (n.factorization q - d.factorization q) := rfl
  rw [h1, hd, auxE1052_fac_prod n S hS q]
  split_ifs with h
  · simp
  · simp

lemma auxE1052_fac_dichotomy (n d q : ℕ) (hn : n ≠ 0) (hdvd : d ∣ n)
    (hcop : Nat.Coprime d (n / d)) :
    d.factorization q = 0 ∨ d.factorization q = n.factorization q := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hdvd
    exact hn hdvd
  have hdiv0 : n / d ≠ 0 := auxE1052_div_ne n d hn hdvd hd0
  have hle : d.factorization q ≤ n.factorization q :=
    (Nat.factorization_le_iff_dvd hd0 hn).mpr hdvd q
  have hgcd : (Nat.gcd d (n / d)).factorization q = 0 := by
    rw [hcop, Nat.factorization_one]
    rfl
  rw [Nat.factorization_gcd hd0 hdiv0, Nat.factorization_div hdvd] at hgcd
  have h1 : (d.factorization ⊓ (n.factorization - d.factorization)) q =
      min (d.factorization q) (n.factorization q - d.factorization q) := rfl
  rw [h1] at hgcd
  omega

lemma auxE1052_product_eq (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hsum, hn0⟩ := hn
  have hnne : n ≠ 0 := Nat.ne_of_gt hn0
  set f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p with hf
  set U : Finset ℕ := n.divisors.filter (fun d => Nat.Coprime d (n / d)) with hU
  have hUeq : U = (n.primeFactors.powerset).image f := by
    ext d
    constructor
    · intro hd
      rw [hU, Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdvd, _⟩, hcop⟩ := hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        simp at hdvd
        exact hnne hdvd
      set S := n.primeFactors.filter (fun p => d.factorization p ≠ 0) with hSdef
      have hSsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
      rw [Finset.mem_image]
      refine ⟨S, Finset.mem_powerset.mpr hSsub, ?_⟩
      apply Nat.eq_of_factorization_eq (auxE1052_prod_ne n S hSsub) hd0
      intro q
      show (f S).factorization q = d.factorization q
      rw [hf]
      show (∏ p ∈ S, p ^ n.factorization p).factorization q = d.factorization q
      rw [auxE1052_fac_prod n S hSsub q]
      rcases auxE1052_fac_dichotomy n d q hnne hdvd hcop with h0 | h1
      · rw [if_neg, h0]
        intro hqS
        rw [hSdef, Finset.mem_filter] at hqS
        exact hqS.2 h0
      · by_cases hz : d.factorization q = 0
        · rw [if_neg, hz]
          intro hqS
          rw [hSdef, Finset.mem_filter] at hqS
          exact hqS.2 hz
        · have hqn : n.factorization q ≠ 0 := by
            rw [← h1]
            exact hz
          have hqpf : q ∈ n.primeFactors := by
            rw [← Nat.support_factorization, Finsupp.mem_support_iff]
            exact hqn
          have hqS : q ∈ S := by
            rw [hSdef, Finset.mem_filter]
            exact ⟨hqpf, hz⟩
          rw [if_pos hqS, h1]
    · intro hd
      rw [Finset.mem_image] at hd
      obtain ⟨S, hS, rfl⟩ := hd
      rw [Finset.mem_powerset] at hS
      rw [hU, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨auxE1052_prod_dvd n hnne S hS, hnne⟩, ?_⟩
      exact auxE1052_prod_coprime n hnne S hS
  have hinj : Set.InjOn f ↑(n.primeFactors.powerset) := by
    intro S hS T hT hEq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS hT
    ext q
    constructor
    · intro hqS
      by_contra hqT
      have e1 : (f S).factorization q = n.factorization q := by
        rw [hf]
        show (∏ p ∈ S, p ^ n.factorization p).factorization q = n.factorization q
        rw [auxE1052_fac_prod n S hS q, if_pos hqS]
      have e2 : (f T).factorization q = 0 := by
        rw [hf]
        show (∏ p ∈ T, p ^ n.factorization p).factorization q = 0
        rw [auxE1052_fac_prod n T hT q, if_neg hqT]
      have hqn : n.factorization q ≠ 0 := by
        have hqpf : q ∈ n.primeFactors := hS hqS
        rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hqpf
        exact hqpf
      rw [hEq] at e1
      rw [e2] at e1
      exact hqn e1.symm
    · intro hqT
      by_contra hqS
      have e1 : (f T).factorization q = n.factorization q := by
        rw [hf]
        show (∏ p ∈ T, p ^ n.factorization p).factorization q = n.factorization q
        rw [auxE1052_fac_prod n T hT q, if_pos hqT]
      have e2 : (f S).factorization q = 0 := by
        rw [hf]
        show (∏ p ∈ S, p ^ n.factorization p).factorization q = 0
        rw [auxE1052_fac_prod n S hS q, if_neg hqS]
      have hqn : n.factorization q ≠ 0 := by
        have hqpf : q ∈ n.primeFactors := hT hqT
        rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hqpf
        exact hqpf
      rw [← hEq] at e1
      rw [e2] at e1
      exact hqn e1.symm
  have hUsum : ∑ d ∈ U, d = 2 * n := by
    have hUins : U = insert n (Erdos1052.properUnitaryDivisors n) := by
      ext d
      rw [hU, Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert]
      show (d ∣ n ∧ n ≠ 0) ∧ Nat.Coprime d (n / d) ↔
        d = n ∨ d ∈ Erdos1052.properUnitaryDivisors n
      rw [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hcop⟩
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn0
        have hdle : d ≤ n := Nat.le_of_dvd hn0 hdvd
        by_cases hdn : d = n
        · exact Or.inl hdn
        · exact Or.inr ⟨⟨hdpos, by omega⟩, hdvd, hcop⟩
      · rintro (rfl | ⟨⟨_, _⟩, hdvd, hcop⟩)
        · refine ⟨⟨dvd_refl d, hnne⟩, ?_⟩
          rw [Nat.div_self hn0]
          exact Nat.coprime_one_right d
        · exact ⟨⟨hdvd, hnne⟩, hcop⟩
    have hnmem : n ∉ Erdos1052.properUnitaryDivisors n := by
      rw [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
      rintro ⟨⟨_, hlt⟩, _⟩
      exact Nat.lt_irrefl n hlt
    rw [hUins, Finset.sum_insert hnmem, hsum]
    omega
  have hprodsum : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      ∑ S ∈ n.primeFactors.powerset, f S := by
    have step1 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
      Finset.prod_congr rfl (fun p _ => add_comm _ _)
    rw [step1, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro S _
    simp [hf]
  rw [hprodsum, ← hUsum, hUeq, Finset.sum_image hinj]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hprod := auxE1052_product_eq n hn
  have hPprime : P.Prime := (Nat.mem_primeFactors.mp hP).1
  have hPdvd : P ∣ n := (Nat.mem_primeFactors.mp hP).2.1
  have hPprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact Dvd.dvd.mul_left hPdvd 2
  obtain ⟨r, hr, hPr⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hPprod
  have hrprime : r.Prime := (Nat.mem_primeFactors.mp hr).1
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two] at hPr
    rwa [add_comm] at hPr
  · right
    have hre : 0 < n.factorization r := by
      have h : r ∈ n.factorization.support := by
        rw [Nat.support_factorization]
        exact hr
      rw [Finsupp.mem_support_iff] at h
      exact Nat.pos_of_ne_zero h
    by_cases he : 2 ≤ n.factorization r
    · exact ⟨r, hr, hr2, he, hPr⟩
    · exfalso
      have he1 : n.factorization r = 1 := by omega
      rw [he1, pow_one] at hPr
      have hrle : r ≤ P := hmax r hr
      have hr3 : 3 ≤ r := by
        have h2 := hrprime.two_le
        omega
      have hP3 : 3 ≤ P := by omega
      have hrodd : Odd r := hrprime.odd_of_ne_two hr2
      obtain ⟨k, hk⟩ := hrodd
      have hcop2 : Nat.Coprime P 2 := by
        rw [hPprime.coprime_iff_not_dvd]
        intro h
        have hle := Nat.le_of_dvd (by norm_num) h
        omega
      have h1r : 1 + r = 2 * (k + 1) := by omega
      rw [h1r] at hPr
      have hPk : P ∣ k + 1 := hcop2.dvd_of_dvd_mul_left hPr
      have hle2 : P ≤ k + 1 := Nat.le_of_dvd (by omega) hPk
      omega

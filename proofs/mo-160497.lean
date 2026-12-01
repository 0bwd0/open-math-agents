import OMAStatements.S_mo_160497

open OMA.S_mo_160497

private lemma card_range_dvd_card {G H : Type*} [AddGroup G] [AddGroup H] [Finite G]
    (f : G →+ H) : Nat.card f.range ∣ Nat.card G := by
  have h1 : f.ker.index = Nat.card f.range := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [← h1]
  exact f.ker.index_dvd_card

private lemma exists_hom_ker_of_index_two {G : Type*} [AddGroup G] [Finite G]
    (H : AddSubgroup G) (hidx : H.index = 2) :
    ∃ χ : G →+ ZMod 2, ∀ g, χ g = 0 ↔ g ∈ H := by
  classical
  have htwo : ∀ a b : G, a ∉ H → b ∉ H → a + b ∈ H := by
    intro a b ha hb
    have hcard : Nat.card (G ⧸ H) = 2 := by simpa [AddSubgroup.index_eq_card] using hidx
    haveI : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
    let q0 : G ⧸ H := QuotientAddGroup.mk 0
    let q1 : G ⧸ H := QuotientAddGroup.mk (-a)
    let q2 : G ⧸ H := QuotientAddGroup.mk b
    have hq1 : q1 ≠ q0 := by
      intro heq
      have hrel := QuotientAddGroup.eq.mp heq
      rw [neg_neg, add_zero] at hrel
      exact ha hrel
    have hq2 : q2 ≠ q0 := by
      intro heq
      have hrel := QuotientAddGroup.eq.mp heq
      rw [add_zero] at hrel
      exact hb (H.neg_mem_iff.mp hrel)
    have hq12 : q1 = q2 := by
      by_contra hne
      have hinj : Function.Injective ![q0, q1, q2] := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
      have hle := Nat.card_le_card_of_injective _ hinj
      rw [Nat.card_fin, hcard] at hle
      omega
    have heq := QuotientAddGroup.eq.mp hq12
    simpa [QuotientAddGroup.leftRel_apply] using heq
  refine ⟨{
    toFun := fun g => if g ∈ H then (0 : ZMod 2) else 1
    map_zero' := by simp [H.zero_mem]
    map_add' := fun a b => by
      by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
      · simp [ha, hb, H.add_mem ha hb]
      · have hab : a + b ∉ H := fun h => hb (by simpa using H.add_mem (H.neg_mem ha) h)
        simp [ha, hb, hab]
      · have hab : a + b ∉ H := fun h => ha (by simpa using H.add_mem h (H.neg_mem hb))
        simp [ha, hb, hab]
      · simp [ha, hb, htwo a b ha hb]; decide }, ?_⟩
  intro g
  by_cases hg : g ∈ H <;> simp [hg]

private lemma orbit_period {G : Type} [AddGroup G] [Finite G] (φ : AddAut G) (h : G) :
    ∃ p : ℕ, 0 < p ∧ (p • φ) h = h ∧
      (∀ i j : ℕ, i < p → j < p → (i • φ) h = (j • φ) h → i = j) ∧
      Nat.card (orbit φ h) = p := by
  classical
  have hadd_apply : ∀ (a b : ℕ) (x : G), ((a + b) • φ) x = (a • φ) ((b • φ) x) := by
    intro a b x
    rw [add_nsmul]
    rfl
  have hex : ∃ k : ℕ, 0 < k ∧ (k • φ) h = h := by
    obtain ⟨i, j, hij, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (n • φ) h)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      have h1 : (i • φ) (((j - i) • φ) h) = (i • φ) h := by
        rw [← hadd_apply, Nat.add_sub_of_le hlt.le]
        exact heq.symm
      exact (i • φ).injective h1
    · refine ⟨i - j, Nat.sub_pos_of_lt hlt, ?_⟩
      have h1 : (j • φ) (((i - j) • φ) h) = (j • φ) h := by
        rw [← hadd_apply, Nat.add_sub_of_le hlt.le]
        exact heq
      exact (j • φ).injective h1
  let p := Nat.find hex
  have hp_pos : 0 < p := (Nat.find_spec hex).1
  have hp_eq : (p • φ) h = h := (Nat.find_spec hex).2
  have hmod : ∀ n : ℕ, (n • φ) h = ((n % p) • φ) h := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < p
      · rw [Nat.mod_eq_of_lt hn]
      · have hle : p ≤ n := not_lt.mp hn
        have hstep : (n • φ) h = ((n - p) • φ) ((p • φ) h) := by
          rw [← hadd_apply, Nat.sub_add_cancel hle]
        rw [hstep, hp_eq, ih (n - p) (Nat.sub_lt_self hp_pos hle), Nat.mod_eq_sub_mod hle]
  have hinj : ∀ i j : ℕ, i < p → j < p → (i • φ) h = (j • φ) h → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hij
    · have hsub : ((j - i) • φ) h = h := by
        apply (i • φ).injective
        rw [← hadd_apply, Nat.add_sub_of_le hij.le]
        exact heq.symm
      exact Nat.find_min hex (show j - i < p by omega) ⟨Nat.sub_pos_of_lt hij, hsub⟩
    · have hsub : ((i - j) • φ) h = h := by
        apply (j • φ).injective
        rw [← hadd_apply, Nat.add_sub_of_le hij.le]
        exact heq
      exact Nat.find_min hex (show i - j < p by omega) ⟨Nat.sub_pos_of_lt hij, hsub⟩
  refine ⟨p, hp_pos, hp_eq, hinj, ?_⟩
  have heqv : Fin p ≃ orbit φ h :=
    Equiv.ofBijective
      (fun r => ⟨(r.1 • φ) h, ⟨r.1, rfl⟩⟩)
      ⟨fun r s hrs => Fin.ext (hinj r.1 s.1 r.2 s.2 (congrArg Subtype.val hrs)),
       by
         rintro ⟨x, n, rfl⟩
         refine ⟨⟨n % p, Nat.mod_lt n hp_pos⟩, Subtype.ext (hmod n).symm⟩⟩
  rw [← Nat.card_congr heqv, Nat.card_fin]

private lemma upper_bound_mo_160497 {a d : ℕ} (ha : 0 < a ∧ 2 ∣ a) (hd : attainable a d) :
    d ≤ 2 * (a.factorization 2 / 2) + 1 := by
  classical
  rcases hd with ⟨G, _, hfin, hcard, H, φ, h, hidx, hhH, hdle, horb⟩
  obtain ⟨p, hp_pos, hp_eq, hinj, hcard_orb⟩ := orbit_period φ h
  haveI : NeZero p := ⟨hp_pos.ne'⟩
  have hdp : d ≤ p := hcard_orb ▸ hdle
  obtain ⟨χ, hχ⟩ := exists_hom_ker_of_index_two H hidx
  let Φ : G →+ (Fin p → ZMod 2) :=
    { toFun := fun g i => χ ((i.1 • φ) g)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hadd_apply : ∀ (m n : ℕ) (x : G), ((m + n) • φ) x = (m • φ) ((n • φ) x) := by
    intro m n x; rw [add_nsmul]; rfl
  have hΦ_orb : ∀ k i : Fin p, Φ ((k.1 • φ) h) i = if i + k = 0 then 0 else 1 := by
    intro k i
    change χ ((i.1 • φ) ((k.1 • φ) h)) = _
    rw [← hadd_apply]
    have hmemH : ((i.1 + k.1) • φ) h ∈ H ↔ i + k = 0 := by
      constructor
      · intro hH
        have hmem : ((i.1 + k.1) • φ) h ∈ orbit φ h ∩ (H : Set G) := ⟨⟨i.1 + k.1, rfl⟩, hH⟩
        rw [horb, Set.mem_singleton_iff] at hmem
        have hper : ∀ m : ℕ, ((p * m + (i.1 + k.1) % p) • φ) h = (((i.1 + k.1) % p) • φ) h := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Nat.mul_succ, add_assoc, add_comm p, ← add_assoc, hadd_apply, hp_eq, ih]
        have hdiv := hper ((i.1 + k.1) / p)
        rw [Nat.div_add_mod, hmem] at hdiv
        have hz := hinj 0 ((i.1 + k.1) % p) hp_pos (Nat.mod_lt _ hp_pos) (by simpa using hdiv)
        ext
        exact hz.symm
      · intro hik
        have hdvd : p ∣ i.1 + k.1 := by
          have : (i + k).1 = 0 := by rw [hik]; rfl
          rw [Fin.val_add] at this
          exact Nat.dvd_of_mod_eq_zero this
        rcases hdvd with ⟨m, hm⟩
        have hper : ∀ m : ℕ, ((p * m) • φ) h = h := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Nat.mul_succ, hadd_apply, hp_eq, ih]
        rw [hm, hper m]
        exact hhH
    by_cases hik : i + k = 0
    · simp [hik, (hχ _).mpr (hmemH.mpr hik)]
    · have hnmem : ((i.1 + k.1) • φ) h ∉ H := fun hH => hik (hmemH.mp hH)
      have hne0 : χ (((i.1 + k.1) • φ) h) ≠ 0 := by rwa [ne_eq, hχ]
      have hz2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      simp [hik, hz2 _ hne0]
  have hdvdG : Nat.card Φ.range ∣ a := by
    rw [← hcard]
    exact card_range_dvd_card Φ
  have hdvd_pow : Nat.card Φ.range ∣ 2 ^ p := by
    have htop := AddSubgroup.card_dvd_of_le (le_top : Φ.range ≤ ⊤)
    simpa [Nat.card_pi, Nat.card_zmod] using htop
  by_cases hpeven : p % 2 = 0
  · have hall : (fun _ : Fin p => (1 : ZMod 2)) ∈ Φ.range := by
      let Ssum := ∑ j : Fin p, Φ ((j.1 • φ) h)
      have hSmem : Ssum ∈ Φ.range := Φ.range.sum_mem (fun j _ => ⟨_, rfl⟩)
      have hSeq : Ssum = fun _ => 1 := by
        ext i
        simp only [Ssum, Finset.sum_apply, hΦ_orb]
        have hsplit : ∑ j : Fin p, (if i + j = 0 then (0 : ZMod 2) else 1) =
            ∑ _j : Fin p, (1 : ZMod 2) - ∑ j : Fin p, (if i + j = 0 then (1 : ZMod 2) else 0) := by
          rw [← Finset.sum_sub_distrib]
          congr 1 with j
          split_ifs <;> simp
        rw [hsplit]
        have h1 : (∑ _j : Fin p, (1 : ZMod 2)) = (p : ZMod 2) := by simp
        have h2 : (∑ j : Fin p, if i + j = 0 then (1 : ZMod 2) else 0) = 1 := by
          rw [Finset.sum_eq_single (-i)]
          · simp
          · intro j _ hj
            have hne : i + j ≠ 0 := fun h0 => hj (eq_neg_of_add_eq_zero_right h0)
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        have hpz : (p : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff p 2).mpr (Nat.dvd_of_mod_eq_zero hpeven)
        rw [h1, h2, hpz, zero_sub]
        decide
      rwa [← hSeq]
    have hsing : ∀ i : Fin p, Pi.single i (1 : ZMod 2) ∈ Φ.range := by
      intro i
      have heq : Pi.single i (1 : ZMod 2) =
          (fun _ => 1) - Φ ((((-i).1) • φ) h) := by
        ext j
        rw [Pi.sub_apply, hΦ_orb, Pi.single_apply]
        by_cases hji : j = i
        · subst hji; simp
        · have hne : j + (-i) ≠ 0 := fun h0 => hji (add_neg_eq_zero.mp h0)
          simp [hji, hne]
      rw [heq]
      exact Φ.range.sub_mem hall ⟨_, rfl⟩
    have htop : Φ.range = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ i : Fin p, if v i = 0 then (0 : Fin p → ZMod 2) else Pi.single i (1 : ZMod 2) := by
        ext j
        simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          rcases hz2 (v j) with h | h <;> simp [h]
        · intro i _ hij
          split_ifs <;> simp [hij.symm]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      rw [hv]
      exact Φ.range.sum_mem (fun i _ => by split_ifs; exact Φ.range.zero_mem; exact hsing i)
    have hcard_range : Nat.card Φ.range = 2 ^ p := by
      rw [htop]
      simp
    rw [hcard_range] at hdvdG
    have hle : p ≤ a.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha.1.ne').mp hdvdG
    omega
  · have hpinj : ∃ ψ : (Fin (p - 1) → ZMod 2) → Φ.range, Function.Injective ψ := by
      let w₀ : Fin (p - 1) → (Fin p → ZMod 2) := fun k =>
        Φ (((k.1 + 1) • φ) h) - Φ ((0 • φ) h)
      have hw₀ : ∀ k, w₀ k ∈ Φ.range := fun k => Φ.range.sub_mem ⟨_, rfl⟩ ⟨_, rfl⟩
      let ψ₀ : (Fin (p - 1) → ZMod 2) → (Fin p → ZMod 2) := fun c =>
        ∑ k : Fin (p - 1), (c k).val • w₀ k
      have hψ₀_mem : ∀ c, ψ₀ c ∈ Φ.range := fun c =>
        Φ.range.sum_mem (fun k _ => nsmul_mem (hw₀ k) _)
      refine ⟨fun c => ⟨ψ₀ c, hψ₀_mem c⟩, ?_⟩
      intro c₁ c₂ heq
      have heq' : ψ₀ c₁ = ψ₀ c₂ := congrArg Subtype.val heq
      ext k
      have hk_lt : k.1 + 1 < p := by omega
      let k' : Fin p := ⟨k.1 + 1, hk_lt⟩
      have hcoord : ∀ c : Fin (p - 1) → ZMod 2, ψ₀ c (-k') = c k := by
        intro c
        simp only [ψ₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hwval : ∀ j : Fin (p - 1), w₀ j (-k') = if j = k then 1 else 0 := by
          intro j
          let j' : Fin p := ⟨j.1 + 1, by omega⟩
          change Φ ((j'.1 • φ) h) (-k') - Φ (((0 : Fin p).1 • φ) h) (-k') = _
          rw [hΦ_orb, hΦ_orb]
          have h0 : (-k') + (0 : Fin p) ≠ 0 := by
            intro h0
            have hkz : k' = 0 := neg_eq_zero.mp (by simpa using h0)
            have : k'.1 = 0 := by rw [hkz]; rfl
            simp [k'] at this
          have hk0 : k' ≠ 0 := fun hkz => by
            have : k'.1 = 0 := by rw [hkz]; rfl
            simp [k'] at this
          have hjk : (-k') + j' = 0 ↔ j = k := by
            rw [neg_add_eq_zero, Fin.ext_iff, Fin.ext_iff]
            simp [j', k', eq_comm]
          by_cases hjk' : j = k
          · simp [hjk', hjk.mpr hjk', hk0]
          · simp [hjk', show (-k') + j' ≠ 0 from fun h => hjk' (hjk.mp h), hk0]
        simp_rw [hwval]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj; simp [hj]
        · intro hkmem; exact False.elim (hkmem (Finset.mem_univ k))
      rw [← hcoord c₁, ← hcoord c₂, heq']
    rcases hpinj with ⟨ψ, hψ⟩
    have hle_card : 2 ^ (p - 1) ≤ Nat.card Φ.range := by
      have h1 := Nat.card_le_card_of_injective ψ hψ
      simpa [Nat.card_pi, Nat.card_zmod] using h1
    have hdvd_pow' : 2 ^ (p - 1) ∣ Nat.card Φ.range := by
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_pow with ⟨r, hr, hcard_r⟩
      rw [hcard_r] at hle_card ⊢
      exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle_card)
    have h2dvd : 2 ^ (p - 1) ∣ a := hdvd_pow'.trans hdvdG
    have hle : p - 1 ≤ a.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha.1.ne').mp h2dvd
    omega

private lemma lower_bound_mo_160497 {a : ℕ} (ha : 0 < a ∧ 2 ∣ a) :
    attainable a (2 * (a.factorization 2 / 2) + 1) := by
  classical
  set k := a.factorization 2 / 2
  by_cases hk : k = 0
  · rw [hk, mul_zero, zero_add]
    haveI : NeZero a := ⟨ha.1.ne'⟩
    let σ : ZMod a →+ ZMod 2 := ZMod.castHom ha.2 (ZMod 2)
    have hsurj : Function.Surjective σ := by
      intro z
      fin_cases z
      · exact ⟨0, map_zero σ⟩
      · exact ⟨1, map_one (ZMod.castHom ha.2 (ZMod 2))⟩
    let H : AddSubgroup (ZMod a) := σ.ker
    have hidx : H.index = 2 := by
      rw [AddSubgroup.index_eq_card]
      have heqv := QuotientAddGroup.quotientKerEquivOfSurjective σ hsurj
      simpa [Nat.card_zmod] using Nat.card_congr heqv.toEquiv
    refine ⟨ZMod a, inferInstance, inferInstance, Nat.card_zmod a, H, 0, 0, hidx, H.zero_mem, ?_, ?_⟩
    · have horb : orbit (0 : AddAut (ZMod a)) 0 = {0} := by
        ext x
        simp only [orbit, Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨j, rfl⟩; simp
        · rintro rfl; exact ⟨0, by simp⟩
      simp [horb]
    · ext x
      simp only [orbit, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨⟨j, rfl⟩, _⟩; simp
      · rintro rfl; exact ⟨⟨0, by simp⟩, H.zero_mem⟩
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have h2k_le : 2 * k ≤ a.factorization 2 := Nat.mul_div_le (a.factorization 2) 2
    have hpow_dvd : 2 ^ (2 * k) ∣ a :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha.1.ne').mpr h2k_le
    set b := a / 2 ^ (2 * k)
    have hb_mul : 2 ^ (2 * k) * b = a := Nat.mul_div_cancel' hpow_dvd
    have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd ha.1 hpow_dvd) (by positivity)
    haveI : NeZero b := ⟨hb_pos.ne'⟩
    let m := 2 * k + 1
    haveI : NeZero m := ⟨by dsimp [m]; omega⟩
    let sumHom : (Fin m → ZMod 2) →+ ZMod 2 :=
      { toFun := fun v => ∑ i : Fin m, v i
        map_zero' := by simp
        map_add' := fun u v => by simp [Finset.sum_add_distrib] }
    let S : AddSubgroup (Fin m → ZMod 2) := sumHom.ker
    have hsum_surj : Function.Surjective sumHom := by
      intro z
      fin_cases z
      · exact ⟨0, map_zero sumHom⟩
      · refine ⟨Pi.single 0 1, ?_⟩
        change ∑ i : Fin m, Pi.single 0 (1 : ZMod 2) i = 1
        simp
    have hS_idx : S.index = 2 := by
      rw [AddSubgroup.index_eq_card]
      have heqv := QuotientAddGroup.quotientKerEquivOfSurjective sumHom hsum_surj
      simpa [Nat.card_zmod] using Nat.card_congr heqv.toEquiv
    have hS_card : Nat.card S = 2 ^ (2 * k) := by
      have hmul := S.card_mul_index
      rw [hS_idx] at hmul
      have htot : Nat.card (Fin m → ZMod 2) = 2 ^ m := by
        simp
      have hpow : 2 ^ m = 2 ^ (2 * k) * 2 := by
        dsimp [m]; ring
      rw [htot, hpow] at hmul
      omega
    let G := S × ZMod b
    have hG_card : Nat.card G = a := by
      rw [Nat.card_prod, hS_card, Nat.card_zmod, hb_mul]
    let eval0 : G →+ ZMod 2 :=
      { toFun := fun g => g.1.1 0
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have heval0_surj : Function.Surjective eval0 := by
      intro z
      fin_cases z
      · exact ⟨0, rfl⟩
      · let v : Fin m → ZMod 2 := Pi.single 0 1 + Pi.single 1 1
        have hvS : v ∈ S := by
          change ∑ i : Fin m, v i = 0
          simp only [v, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
          simp [CharTwo.add_self_eq_zero]
        have h01 : (0 : Fin m) ≠ 1 := by
          intro h01
          have hv := congrArg Fin.val h01
          change 0 = 1 % m at hv
          have hm1 : 1 < m := by dsimp [m]; omega
          rw [Nat.mod_eq_of_lt hm1] at hv
          omega
        refine ⟨(⟨v, hvS⟩, 0), ?_⟩
        simp [eval0, v, h01.symm]; rfl
    let H : AddSubgroup G := eval0.ker
    have hH_idx : H.index = 2 := by
      rw [AddSubgroup.index_eq_card]
      have heqv := QuotientAddGroup.quotientKerEquivOfSurjective eval0 heval0_surj
      simpa [Nat.card_zmod] using Nat.card_congr heqv.toEquiv
    let φS : AddAut S :=
      { toFun := fun v => ⟨fun i => v.1 (i - 1), by
          change ∑ i : Fin m, v.1 (i - 1) = 0
          rw [Fintype.sum_equiv (Equiv.subRight (1 : Fin m)) (fun i => v.1 (i - 1))
            (fun i => v.1 i) (fun _ => rfl)]
          exact v.2⟩
        invFun := fun v => ⟨fun i => v.1 (i + 1), by
          change ∑ i : Fin m, v.1 (i + 1) = 0
          rw [Fintype.sum_equiv (Equiv.addRight (1 : Fin m)) (fun i => v.1 (i + 1))
            (fun i => v.1 i) (fun _ => rfl)]
          exact v.2⟩
        left_inv := fun v => by ext i; simp
        right_inv := fun v => by ext i; simp
        map_add' := fun _ _ => rfl }
    let φ : AddAut G :=
      { toFun := fun g => (φS g.1, g.2)
        invFun := fun g => (φS.symm g.1, g.2)
        left_inv := fun g => by ext <;> simp
        right_inv := fun g => by ext <;> simp
        map_add' := fun _ _ => rfl }
    let h0_vec : Fin m → ZMod 2 := fun i => if i = 0 then 0 else 1
    have hh0S : h0_vec ∈ S := by
      change ∑ i : Fin m, h0_vec i = 0
      dsimp [m]
      rw [Fin.sum_univ_succ]
      have h0 : h0_vec 0 = 0 := by simp [h0_vec]
      have hrest : ∀ i : Fin (2 * k), h0_vec i.succ = 1 := fun i => by
        simp [h0_vec, Fin.succ_ne_zero]
      simp_rw [h0, hrest]
      simp [CharTwo.two_eq_zero]
    let h : G := (⟨h0_vec, hh0S⟩, 0)
    have hhH : h ∈ H := by simp [H, eval0, h, h0_vec]
    have horb_val : ∀ (j : ℕ) (i : Fin m), ((j • φ) h).1.1 i = if i = Fin.ofNat m j then 0 else 1 := by
      intro j
      induction j with
      | zero =>
        intro i
        simp [h, h0_vec]
      | succ j ih =>
        intro i
        have hstep : ((j + 1) • φ) h = φ ((j • φ) h) := by
          rw [add_comm j 1, add_nsmul, one_nsmul]; rfl
        rw [hstep]
        change ((j • φ) h).1.1 (i - 1) = _
        rw [ih (i - 1)]
        have hj1 : Fin.ofNat m (j + 1) = Fin.ofNat m j + 1 := by
          ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
        simp only [hj1, sub_eq_iff_eq_add, add_comm (Fin.ofNat m j) 1]
    have horb_snd : ∀ j : ℕ, ((j • φ) h).2 = 0 := by
      intro j
      induction j with
      | zero => simp [h]
      | succ j ih =>
        have hstep : ((j + 1) • φ) h = φ ((j • φ) h) := by
          rw [add_comm j 1, add_nsmul, one_nsmul]; rfl
        rw [hstep]
        exact ih
    have horb_card : m ≤ Nat.card (orbit φ h) := by
      let f : Fin m → orbit φ h := fun r => ⟨(r.1 • φ) h, ⟨r.1, rfl⟩⟩
      have hinj : Function.Injective f := by
        intro r s hrs
        have hval : ((r.1 • φ) h).1.1 r = ((s.1 • φ) h).1.1 r :=
          congrArg (fun x : orbit φ h => x.1.1.1 r) hrs
        rw [horb_val r.1 r, horb_val s.1 r] at hval
        have hr_of : Fin.ofNat m r.1 = r := Fin.ext (Nat.mod_eq_of_lt r.2)
        have hs_of : Fin.ofNat m s.1 = s := Fin.ext (Nat.mod_eq_of_lt s.2)
        rw [hr_of, hs_of] at hval
        by_contra hne
        simp only [↓reduceIte, hne] at hval
        revert hval; decide
      have hle := Nat.card_le_card_of_injective f hinj
      simpa [Nat.card_fin] using hle
    have horb_inter : orbit φ h ∩ (H : Set G) = {h} := by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨⟨j, rfl⟩, hjH⟩
        have hz : ((j • φ) h).1.1 0 = 0 := hjH
        rw [horb_val] at hz
        have hj0 : Fin.ofNat m j = 0 := by
          by_contra hne
          have h0ne : (0 : Fin m) ≠ Fin.ofNat m j := Ne.symm hne
          simp only [h0ne, ↓reduceIte] at hz
          revert hz; decide
        change (j • φ) h = h
        refine Prod.ext (Subtype.ext (funext fun i => ?_)) (horb_snd j)
        rw [horb_val, hj0]
      · rintro rfl
        exact ⟨⟨0, by simp⟩, hhH⟩
    exact ⟨G, inferInstance, inferInstance, hG_card, H, φ, h, hH_idx, hhH, horb_card, horb_inter⟩

theorem OMA.solution : type_of% @OMA.S_mo_160497.main := by
  intro a
  split_ifs with ha
  · exact ⟨lower_bound_mo_160497 ha, fun _ hd => upper_bound_mo_160497 ha hd⟩
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨G, _, hfin, hcard, H, _, _, hidx, _⟩
    apply ha
    refine ⟨?_, ?_⟩
    · rw [← hcard]
      exact Nat.card_pos
    · rw [← hcard, ← hidx]
      exact H.index_dvd_card

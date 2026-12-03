import OMAStatements.S_arxiv_2210_12821
import Mathlib

open OMA.S_arxiv_2210_12821

private lemma part3 {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (β : K) (hβ : 1 + 4 * β ^ 3 = 0) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} = {-β, 2 * β} ∧ -β ≠ 2 * β := by
  have h4 : 4 * β ^ 3 = -1 := eq_neg_of_add_eq_zero_right hβ
  have hfac : ∀ t : K, t ^ 3 - 3 * β * t ^ 2 - 1 = (t + β) * (t - 2 * β) ^ 2 := by
    intro t
    calc t ^ 3 - 3 * β * t ^ 2 - 1
        = t ^ 3 - 3 * β * t ^ 2 + 4 * β ^ 3 := by rw [h4]; ring
      _ = (t + β) * (t - 2 * β) ^ 2 := by ring
  constructor
  · ext t
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [hfac t, mul_eq_zero, sq_eq_zero_iff]
    constructor
    · rintro (h | h)
      · left; exact eq_neg_of_add_eq_zero_left h
      · right; exact sub_eq_zero.mp h
    · rintro (rfl | rfl)
      · left; ring
      · right; ring
  · intro heq
    have h3β : (3 : K) * β = 0 := by
      have : 2 * β - (-β) = 0 := by rw [← heq, sub_self]
      have h' : (3 : K) * β = 2 * β - (-β) := by ring
      rw [h', this]
    have hβ0 : β = 0 := (mul_eq_zero.mp h3β).resolve_left h3
    rw [hβ0] at hβ
    norm_num at hβ

private lemma disc_zero_of_two_roots {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (β : K) (hcard : {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2) :
    1 + 4 * β ^ 3 = 0 := by
  have hne : {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨r₁, hr₁⟩ := hne
  have hne2 : ({t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} \ {r₁}).Nonempty := by
    have hfin : {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.Finite :=
      Set.finite_of_ncard_ne_zero (by omega)
    have h1 : ({t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} \ {r₁}).ncard = 1 := by
      rw [Set.ncard_diff (Set.singleton_subset_iff.mpr hr₁) hfin, Set.ncard_singleton, hcard]
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨r₂, hr₂, hne12⟩ := hne2
  have hr12 : r₂ ≠ r₁ := hne12
  let r₃ : K := 3 * β - r₁ - r₂
  have h1 : r₁ ^ 3 - 3 * β * r₁ ^ 2 - 1 = 0 := hr₁
  have h2_eq : r₂ ^ 3 - 3 * β * r₂ ^ 2 - 1 = 0 := hr₂
  have hdiff : (r₂ - r₁) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2 - 3 * β * (r₂ + r₁)) = 0 := by
    have : (r₂ - r₁) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2 - 3 * β * (r₂ + r₁)) =
        (r₂ ^ 3 - 3 * β * r₂ ^ 2 - 1) - (r₁ ^ 3 - 3 * β * r₁ ^ 2 - 1) := by ring
    rw [this, h1, h2_eq, sub_self]
  have hquad : r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2 - 3 * β * (r₂ + r₁) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hr12)
  have hprod : r₁ * r₂ * r₃ = 1 := by
    have hmul : r₁ * r₂ * (3 * β - r₁ - r₂) =
        -(r₁ ^ 3 - 3 * β * r₁ ^ 2 - 1) + (r₁ - 3 * β) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2 - 3 * β * (r₂ + r₁)) +
        (r₁ ^ 3 - 3 * β * r₁ ^ 2 - 1) * 0 + 1 := by
      -- verify directly:
      have hr1_cub : r₁ ^ 3 - 3 * β * r₁ ^ 2 = 1 := sub_eq_zero.mp h1
      have hq : 3 * β * (r₁ + r₂) = r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 := by
        have := sub_eq_zero.mp hquad; linear_combination -this
      calc r₁ * r₂ * (3 * β - r₁ - r₂)
          = r₁ * (3 * β * r₂ - r₁ * r₂ - r₂ ^ 2) := by ring
        _ = r₁ * (r₁ ^ 2 - 3 * β * r₁) * (-1) := by linear_combination r₁ * hq
        _ = r₁ ^ 3 - 3 * β * r₁ ^ 2 := by ring
        _ = 1 := hr1_cub
    have hr1_cub : r₁ ^ 3 - 3 * β * r₁ ^ 2 = 1 := sub_eq_zero.mp h1
    have hq : 3 * β * (r₁ + r₂) = r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 := by
      have := sub_eq_zero.mp hquad; linear_combination -this
    change r₁ * r₂ * (3 * β - r₁ - r₂) = 1
    calc r₁ * r₂ * (3 * β - r₁ - r₂)
        = r₁ ^ 3 - 3 * β * r₁ ^ 2 + r₁ * (3 * β * (r₁ + r₂) - (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) := by ring
      _ = 1 + r₁ * 0 := by rw [hr1_cub, hq, sub_self]
      _ = 1 := by ring
  have hr₃ : r₃ ^ 3 - 3 * β * r₃ ^ 2 - 1 = 0 := by
    have hfac_all : ∀ t : K, t ^ 3 - 3 * β * t ^ 2 - 1 = (t - r₁) * (t - r₂) * (t - r₃) := by
      intro t
      have hq : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = 0 := by
        dsimp only [r₃]
        linear_combination -hquad
      calc t ^ 3 - 3 * β * t ^ 2 - 1
          = t ^ 3 - (r₁ + r₂ + r₃) * t ^ 2 + (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * t - r₁ * r₂ * r₃ := by
            rw [hq, hprod]
            dsimp only [r₃]
            ring
        _ = (t - r₁) * (t - r₂) * (t - r₃) := by ring
    rw [hfac_all r₃]
    ring
  have hr₃_eq : r₃ = r₁ ∨ r₃ = r₂ := by
    by_contra hne3
    push Not at hne3
    have hsub : ({r₁, r₂, r₃} : Set K) ⊆ {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} := by
      rintro x (rfl | rfl | rfl)
      · exact hr₁
      · exact hr₂
      · exact hr₃
    have hfin : {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.Finite :=
      Set.finite_of_ncard_ne_zero (by omega)
    have hle := Set.ncard_le_ncard hsub hfin
    have h3card : ({r₁, r₂, r₃} : Set K).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hr12.symm, hne3.1.symm]),
        Set.ncard_insert_of_notMem (by simp [hne3.2.symm]), Set.ncard_singleton]
    omega
  have hdouble : ∀ a : K, a ^ 3 - 3 * β * a ^ 2 - 1 = 0 →
      (∃ b : K, 3 * β = 2 * a + b ∧ a ^ 2 + 2 * a * b = 0) → 1 + 4 * β ^ 3 = 0 := by
    intro a ha ⟨b, hsum, hq2⟩
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0] at ha; norm_num at ha
    have hsum_q : a * (a + 2 * b) = 0 := by linear_combination hq2
    have hb_eq : a + 2 * b = 0 := (mul_eq_zero.mp hsum_q).resolve_left ha0
    have h3a : 3 * a = 6 * β := by linear_combination -2 * hsum + hb_eq
    have ha2β : a = 2 * β := by
      have : (3 : K) * (a - 2 * β) = 0 := by linear_combination h3a
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h3)
    rw [ha2β] at ha
    linear_combination -ha
  rcases hr₃_eq with hr31 | hr32
  · refine hdouble r₁ hr₁ ⟨r₂, ?_, ?_⟩
    · dsimp only [r₃] at hr31; linear_combination -hr31
    · dsimp only [r₃] at hr31; linear_combination hquad + (r₁ - r₂) * hr31 - (r₁ - r₂) * 0
  · refine hdouble r₂ hr₂ ⟨r₁, ?_, ?_⟩
    · dsimp only [r₃] at hr32; linear_combination -hr32
    · dsimp only [r₃] at hr32; linear_combination hquad + (r₂ - r₁) * hr32

private lemma three_ne_zero_of_card_mod {K : Type} [Field K] [Fintype K]
    (hmod : Fintype.card K % 3 ≠ 0) : (3 : K) ≠ 0 := by
  intro h3
  have hchar : CharP K 3 := by
    have hp := charP_iff_prime_eq_zero Nat.prime_three
    exact hp.mpr (by exact_mod_cast h3)
  have hdvd : 3 ∣ Fintype.card K := by
    obtain ⟨n, hn, hcard⟩ := FiniteField.card K 3
    rw [hcard]
    exact dvd_pow_self 3 hn.ne'
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_12821.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ h2 hmod
    have h3 : (3 : K) ≠ 0 := three_ne_zero_of_card_mod (by omega)
    have hset : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} =
        {β : K | 1 + 4 * β ^ 3 = 0} := by
      ext β
      simp only [Set.mem_setOf_eq]
      constructor
      · exact disc_zero_of_two_roots h2 h3 β
      · intro hβ
        obtain ⟨heq, hne⟩ := part3 h3 β hβ
        rw [heq, Set.ncard_pair hne]
    rw [hset]
    have hcop : Nat.Coprime (Fintype.card Kˣ) 3 := by
      rw [Fintype.card_units]
      have hcard_pos : 1 ≤ Fintype.card K := Fintype.card_pos
      have hrem : (Fintype.card K - 1) % 3 = 1 := by omega
      have hndvd : ¬ 3 ∣ Fintype.card K - 1 := by omega
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hndvd |>.symm
    have hbij : Function.Bijective (fun x : Kˣ => x ^ 3) := by
      have hpow : (fun x : Kˣ => x ^ 3) = (powMonoidHom 3 : Kˣ →* Kˣ) := rfl
      have hsurj : Function.Surjective (fun x : Kˣ => x ^ 3) := by
        intro y
        have hbez := Nat.gcd_eq_gcd_ab (Fintype.card Kˣ) 3
        rw [hcop.gcd_eq_one] at hbez
        let d : ℕ := (Nat.gcdB (Fintype.card Kˣ) 3 % (Fintype.card Kˣ : ℤ)).toNat
        have h3d : (3 * d) % Fintype.card Kˣ = 1 % Fintype.card Kˣ := by
          have hpos : (0 : ℤ) < (Fintype.card Kˣ : ℤ) := by exact_mod_cast Fintype.card_pos
          have hd_nn : 0 ≤ Nat.gcdB (Fintype.card Kˣ) 3 % (Fintype.card Kˣ : ℤ) :=
            Int.emod_nonneg _ hpos.ne'
          have hd_eq : (d : ℤ) = Nat.gcdB (Fintype.card Kˣ) 3 % (Fintype.card Kˣ : ℤ) :=
            Int.toNat_of_nonneg hd_nn
          zify
          rw [hd_eq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
          have hcongr : (3 * Nat.gcdB (Fintype.card Kˣ) 3 : ℤ) ≡ 1 [ZMOD (Fintype.card Kˣ : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            exact ⟨Nat.gcdA (Fintype.card Kˣ) 3, by linarith⟩
          exact hcongr
        refine ⟨y ^ d, ?_⟩
        rw [← pow_mul, mul_comm d 3, ← pow_mod_card_eq_pow (G := Kˣ), h3d,
          pow_mod_card_eq_pow (G := Kˣ), pow_one]
      exact (Finite.injective_iff_surjective.mpr hsurj) |> fun hinj => ⟨hinj, hsurj⟩
    have h4ne : (4 : K) ≠ 0 := by
      have : (4 : K) = (2 : K) * (2 : K) := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have htarget_ne : (-(4 : K)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h4ne)
    obtain ⟨u, hu⟩ := hbij.2 (Units.mk0 (-(4 : K)⁻¹) htarget_ne)
    have huniq : {β : K | 1 + 4 * β ^ 3 = 0} = {(u : K)} := by
      ext β
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hβ
        have hβ0 : β ≠ 0 := by intro h0; rw [h0] at hβ; norm_num at hβ
        have hpow : (Units.mk0 β hβ0) ^ 3 = Units.mk0 (-(4 : K)⁻¹) htarget_ne := by
          apply Units.ext
          simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
          have : 4 * β ^ 3 = -1 := eq_neg_of_add_eq_zero_right hβ
          field_simp [h4ne]
          linear_combination this
        have heq := hbij.1 (hpow.trans hu.symm)
        exact congrArg Units.val heq
      · rintro rfl
        have hu' : (u : K) ^ 3 = -(4 : K)⁻¹ := by
          have := congrArg Units.val hu
          simpa using this
        rw [hu']
        field_simp [h4ne]
        ring
    rw [huniq, Set.ncard_singleton]
  · intro K _ _ h2 hmod hnocube
    have h3 : (3 : K) ≠ 0 := three_ne_zero_of_card_mod (by omega)
    have hempty : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} = ∅ := by
      ext β
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hcard
      have hβ := disc_zero_of_two_roots h2 h3 β hcard
      refine hnocube ⟨-2 * β, ?_⟩
      have h4 : 4 * β ^ 3 = -1 := eq_neg_of_add_eq_zero_right hβ
      calc (-2 * β) ^ 3 = -2 * (4 * β ^ 3) := by ring
        _ = -2 * (-1) := by rw [h4]
        _ = 2 := by ring
    rw [hempty, Set.ncard_empty]
  · intro K _ h3 β hβ
    exact part3 h3 β hβ

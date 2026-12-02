import OMAStatements.S_mo_136247
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_136247.main := by
  intro n hn ζ hζ x
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hnsq : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hinv : ζ⁻¹ = (starRingEnd ℂ) ζ := by
    rw [Complex.inv_def, hnsq]; simp
  have hinvpow : ζ⁻¹ = ζ ^ (n - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hn, hζ.pow_eq_one]
  have him : ∀ y ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ), y.im = 0 := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      rw [hy, hinv]; simp
    | algebraMap r => simp
    | add y z _ _ ihy ihz => simp [ihy, ihz]
    | mul y z _ _ ihy ihz => simp [Complex.mul_im, ihy, ihz]
  have ht : ζ + ζ⁻¹ ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ) :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have hsq : ζ * ζ = (ζ + ζ⁻¹) * ζ - 1 := by
    field_simp
    ring
  constructor
  · rintro ⟨hx, hxim⟩
    have hdec : ∀ y ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ),
        ∃ a ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ),
        ∃ b ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ), y = a + b * ζ := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        rw [Set.mem_singleton_iff] at hy
        exact ⟨0, zero_mem _, 1, one_mem _, by rw [hy]; ring⟩
      | algebraMap r =>
        exact ⟨_, Subalgebra.algebraMap_mem _ r, 0, zero_mem _, by ring⟩
      | add y z _ _ ihy ihz =>
        obtain ⟨a, ha, b, hb, rfl⟩ := ihy
        obtain ⟨c, hc, d, hd, rfl⟩ := ihz
        exact ⟨a + c, add_mem ha hc, b + d, add_mem hb hd, by ring⟩
      | mul y z _ _ ihy ihz =>
        obtain ⟨a, ha, b, hb, rfl⟩ := ihy
        obtain ⟨c, hc, d, hd, rfl⟩ := ihz
        refine ⟨a * c - b * d, sub_mem (mul_mem ha hc) (mul_mem hb hd),
          a * d + b * c + b * d * (ζ + ζ⁻¹),
          add_mem (add_mem (mul_mem ha hd) (mul_mem hb hc)) (mul_mem (mul_mem hb hd) ht), ?_⟩
        have : (a + b * ζ) * (c + d * ζ) = a * c + (a * d + b * c) * ζ + b * d * (ζ * ζ) := by
          ring
        rw [this, hsq]
        ring
    obtain ⟨a, ha, b, hb, rfl⟩ := hdec x hx
    have ha0 := him a ha
    have hb0 := him b hb
    have hprod : b.re * ζ.im = 0 := by
      simpa [Complex.add_im, Complex.mul_im, ha0, hb0] using hxim
    rcases mul_eq_zero.mp hprod with hbre | hzim
    · have hbz : b = 0 := Complex.ext hbre hb0
      rw [hbz]
      simpa using ha
    · have hre : ζ.re * ζ.re = 1 := by
        have := hnsq
        rw [Complex.normSq_apply, hzim] at this
        linarith
      have hpm : ζ.re = 1 ∨ ζ.re = -1 := by
        have : (ζ.re - 1) * (ζ.re + 1) = 0 := by ring_nf; linarith
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases hpm with h | h
      · have : ζ = 1 := Complex.ext (by simpa using h) (by simpa using hzim)
        have h1 : (1 : ℂ) ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ) := one_mem _
        rw [← this] at h1
        exact add_mem ha (mul_mem hb h1)
      · have : ζ = -1 := Complex.ext (by simpa using h) (by simpa using hzim)
        have h1 : (-1 : ℂ) ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ) := neg_mem (one_mem _)
        rw [← this] at h1
        exact add_mem ha (mul_mem hb h1)
  · intro hx
    refine ⟨?_, him x hx⟩
    have hle : Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set ℂ) ≤ Algebra.adjoin ℤ ({ζ} : Set ℂ) := by
      apply Algebra.adjoin_le
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy, hinvpow]
      have hz : ζ ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) := Algebra.subset_adjoin (Set.mem_singleton _)
      exact add_mem hz (pow_mem hz _)
    exact hle hx

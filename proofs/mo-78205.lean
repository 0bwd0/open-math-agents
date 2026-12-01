import OMAStatements.S_mo_78205
import Mathlib

open OMA.S_mo_78205

private lemma quad_diff_p_q {n : ℕ} (E : AxisAlignedEllipsoid n) (p q u : Fin n → ℝ)
    (lam : ℝ)
    (hEp : PassesThrough E p) (hEq : PassesThrough E q)
    (hNu : ∀ i : Fin n, E.coeff i * (p i - E.center i) = lam * u i) :
    2 * lam * dot (p - q) u = ∑ i : Fin n, E.coeff i * (p i - q i) ^ 2 := by
  have hterm : ∀ i : Fin n,
      E.coeff i * (q i - E.center i) ^ 2 =
        E.coeff i * (p i - E.center i) ^ 2 -
          2 * lam * ((p i - q i) * u i) +
          E.coeff i * (p i - q i) ^ 2 := by
    intro i
    have h1 := hNu i
    have h2 : E.coeff i * (q i - E.center i) ^ 2 =
        E.coeff i * (p i - E.center i) ^ 2 -
          2 * (E.coeff i * (p i - E.center i)) * (p i - q i) +
          E.coeff i * (p i - q i) ^ 2 := by ring
    rw [h2, h1]
    ring
  have hsum : ∑ i : Fin n, E.coeff i * (q i - E.center i) ^ 2 =
      (∑ i : Fin n, E.coeff i * (p i - E.center i) ^ 2) -
        2 * lam * (∑ i : Fin n, (p i - q i) * u i) +
        ∑ i : Fin n, E.coeff i * (p i - q i) ^ 2 := by
    calc ∑ i : Fin n, E.coeff i * (q i - E.center i) ^ 2
        = ∑ i : Fin n, (E.coeff i * (p i - E.center i) ^ 2 -
            2 * lam * ((p i - q i) * u i) +
            E.coeff i * (p i - q i) ^ 2) := Finset.sum_congr rfl (fun i _ => hterm i)
      _ = (∑ i : Fin n, E.coeff i * (p i - E.center i) ^ 2) -
            (∑ i : Fin n, 2 * lam * ((p i - q i) * u i)) +
            ∑ i : Fin n, E.coeff i * (p i - q i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i : Fin n, E.coeff i * (p i - E.center i) ^ 2) -
            2 * lam * (∑ i : Fin n, (p i - q i) * u i) +
            ∑ i : Fin n, E.coeff i * (p i - q i) ^ 2 := by
            rw [← Finset.mul_sum]
  have hdot : dot (p - q) u = ∑ i : Fin n, (p i - q i) * u i := by
    rfl
  rw [PassesThrough] at hEp hEq
  rw [hEp, hEq] at hsum
  rw [hdot]
  linarith

private lemma quad_diff_q_p {n : ℕ} (E : AxisAlignedEllipsoid n) (p q v : Fin n → ℝ)
    (mu : ℝ)
    (hEp : PassesThrough E p) (hEq : PassesThrough E q)
    (hNv : ∀ i : Fin n, E.coeff i * (q i - E.center i) = mu * v i) :
    2 * mu * (-dot (p - q) v) = ∑ i : Fin n, E.coeff i * (p i - q i) ^ 2 := by
  have h := quad_diff_p_q E q p v mu hEq hEp hNv
  have hdot : dot (q - p) v = -dot (p - q) v := by
    simp only [dot, Pi.sub_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hsq : ∑ i : Fin n, E.coeff i * (q i - p i) ^ 2 =
      ∑ i : Fin n, E.coeff i * (p i - q i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hdot, hsq] at h
  exact h

private lemma exists_index_of_unit {n : ℕ} (u : Fin n → ℝ) (hu : ∑ i : Fin n, u i ^ 2 = 1) :
    ∃ i : Fin n, u i ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : ∑ i : Fin n, u i ^ 2 = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [h i]; ring)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_78205.main := by
  intro n p q u v hpq hu hv
  set β : ℝ := dot (p - q) u
  set α : ℝ := -dot (p - q) v
  constructor
  · rintro ⟨E, ⟨hEp, hEq, ⟨_, lam, hlam, hNu⟩, ⟨_, mu, hmu, hNv⟩⟩, _⟩
    have hq1 : 2 * lam * β = ∑ i : Fin n, E.coeff i * (p i - q i) ^ 2 :=
      quad_diff_p_q E p q u lam hEp hEq hNu
    have hq2 : 2 * mu * α = ∑ i : Fin n, E.coeff i * (p i - q i) ^ 2 :=
      quad_diff_q_p E p q v mu hEp hEq hNv
    obtain ⟨i₀, _⟩ := exists_index_of_unit u hu
    have hsum_pos : 0 < ∑ i : Fin n, E.coeff i * (p i - q i) ^ 2 := by
      refine Finset.sum_pos (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀⟩
      exact mul_pos (E.coeff_pos i) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hpq i)))
    have hβ : 0 < β := by nlinarith
    have hα : 0 < α := by nlinarith
    have hrel : lam * β = mu * α := by linarith
    refine ⟨hβ, by linarith, fun i => ?_⟩
    have hdiff : E.coeff i * (p i - q i) = lam * u i - mu * v i := by
      have h1 := hNu i
      have h2 := hNv i
      linarith
    have hkey : β * (E.coeff i * (p i - q i) ^ 2) =
        mu * ((p i - q i) * (α * u i - β * v i)) := by
      calc β * (E.coeff i * (p i - q i) ^ 2)
          = β * (E.coeff i * (p i - q i)) * (p i - q i) := by ring
        _ = β * (lam * u i - mu * v i) * (p i - q i) := by rw [hdiff]
        _ = (p i - q i) * ((lam * β) * u i - mu * β * v i) := by ring
        _ = (p i - q i) * ((mu * α) * u i - mu * β * v i) := by rw [hrel]
        _ = mu * ((p i - q i) * (α * u i - β * v i)) := by ring
    have hlhs_pos : 0 < β * (E.coeff i * (p i - q i) ^ 2) :=
      mul_pos hβ (mul_pos (E.coeff_pos i) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hpq i))))
    nlinarith
  · rintro ⟨hβ, hα_neg, hpos⟩
    have hα : 0 < α := by linarith
    let b : Fin n → ℝ := fun i => (α * u i - β * v i) / (p i - q i)
    have hb_pos : ∀ i : Fin n, 0 < b i := by
      intro i
      have hpqi : p i - q i ≠ 0 := sub_ne_zero.mpr (hpq i)
      have heq : b i = ((p i - q i) * (α * u i - β * v i)) / (p i - q i) ^ 2 := by
        simp only [b]
        field_simp
      rw [heq]
      exact div_pos (hpos i) (sq_pos_of_ne_zero hpqi)
    have hb_mul : ∀ i : Fin n, b i * (p i - q i) = α * u i - β * v i := by
      intro i
      have hpqi : p i - q i ≠ 0 := sub_ne_zero.mpr (hpq i)
      simp only [b]
      field_simp
    let S : ℝ := ∑ i : Fin n, α ^ 2 * u i ^ 2 / b i
    have hS_pos : 0 < S := by
      obtain ⟨i₀, hi₀⟩ := exists_index_of_unit u hu
      have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ α ^ 2 * u i ^ 2 / b i := fun i _ =>
        div_nonneg (mul_nonneg (sq_nonneg α) (sq_nonneg (u i))) (le_of_lt (hb_pos i))
      have hterm_pos : 0 < α ^ 2 * u i₀ ^ 2 / b i₀ :=
        div_pos (mul_pos (sq_pos_of_pos hα) (sq_pos_of_ne_zero hi₀)) (hb_pos i₀)
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum hterm_nonneg (Finset.mem_univ i₀))
    let t : ℝ := S⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hS_pos
    let E₀ : AxisAlignedEllipsoid n := {
      center := fun i => p i - α * u i / b i
      coeff := fun i => t * b i
      coeff_pos := fun i => mul_pos ht_pos (hb_pos i)
    }
    have hNu₀ : ∀ i : Fin n, E₀.coeff i * (p i - E₀.center i) = (t * α) * u i := by
      intro i
      have hbi : b i ≠ 0 := ne_of_gt (hb_pos i)
      simp only [E₀]
      field_simp
      ring
    have hNv₀ : ∀ i : Fin n, E₀.coeff i * (q i - E₀.center i) = (t * β) * v i := by
      intro i
      have hbi : b i ≠ 0 := ne_of_gt (hb_pos i)
      have hbm := hb_mul i
      simp only [E₀]
      calc t * b i * (q i - (p i - α * u i / b i))
          = t * (α * u i - b i * (p i - q i)) := by field_simp; ring
        _ = t * (α * u i - (α * u i - β * v i)) := by rw [hbm]
        _ = t * β * v i := by ring
    have hEp₀ : PassesThrough E₀ p := by
      rw [PassesThrough]
      have hterm : ∀ i : Fin n,
          E₀.coeff i * (p i - E₀.center i) ^ 2 = t * (α ^ 2 * u i ^ 2 / b i) := by
        intro i
        have hbi : b i ≠ 0 := ne_of_gt (hb_pos i)
        simp only [E₀]
        field_simp
        ring
      calc ∑ i : Fin n, E₀.coeff i * (p i - E₀.center i) ^ 2
          = ∑ i : Fin n, t * (α ^ 2 * u i ^ 2 / b i) :=
              Finset.sum_congr rfl (fun i _ => hterm i)
        _ = t * S := by rw [← Finset.mul_sum]
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hS_pos)
    have hEq₀ : PassesThrough E₀ q := by
      rw [PassesThrough]
      have hdiff_term : ∀ i : Fin n,
          E₀.coeff i * (q i - E₀.center i) ^ 2 - E₀.coeff i * (p i - E₀.center i) ^ 2 =
            -t * (α * ((p i - q i) * u i) + β * ((p i - q i) * v i)) := by
        intro i
        have hbi : b i ≠ 0 := ne_of_gt (hb_pos i)
        have hti : t ≠ 0 := ne_of_gt ht_pos
        have h1 := hNu₀ i
        have h2 := hNv₀ i
        have hbm := hb_mul i
        have hsq1 : E₀.coeff i * (p i - E₀.center i) ^ 2 = (t * α * u i) ^ 2 / (t * b i) := by
          have hci : E₀.coeff i ≠ 0 := ne_of_gt (E₀.coeff_pos i)
          have : E₀.coeff i * (p i - E₀.center i) ^ 2 =
              (E₀.coeff i * (p i - E₀.center i)) ^ 2 / E₀.coeff i := by field_simp
          rw [this, h1]
        have hsq2 : E₀.coeff i * (q i - E₀.center i) ^ 2 = (t * β * v i) ^ 2 / (t * b i) := by
          have hci : E₀.coeff i ≠ 0 := ne_of_gt (E₀.coeff_pos i)
          have : E₀.coeff i * (q i - E₀.center i) ^ 2 =
              (E₀.coeff i * (q i - E₀.center i)) ^ 2 / E₀.coeff i := by field_simp
          rw [this, h2]
        rw [hsq1, hsq2]
        have hnum : (t * β * v i) ^ 2 - (t * α * u i) ^ 2 =
            -(t ^ 2 * (α * u i - β * v i) * (α * u i + β * v i)) := by ring
        calc (t * β * v i) ^ 2 / (t * b i) - (t * α * u i) ^ 2 / (t * b i)
            = ((t * β * v i) ^ 2 - (t * α * u i) ^ 2) / (t * b i) := by rw [sub_div]
          _ = -(t ^ 2 * (α * u i - β * v i) * (α * u i + β * v i)) / (t * b i) := by rw [hnum]
          _ = -(t ^ 2 * (b i * (p i - q i)) * (α * u i + β * v i)) / (t * b i) := by rw [hbm]
          _ = -t * (α * ((p i - q i) * u i) + β * ((p i - q i) * v i)) := by field_simp
      have hdiff_sum :
          (∑ i : Fin n, E₀.coeff i * (q i - E₀.center i) ^ 2) -
            (∑ i : Fin n, E₀.coeff i * (p i - E₀.center i) ^ 2) = 0 := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ i : Fin n, (E₀.coeff i * (q i - E₀.center i) ^ 2 -
              E₀.coeff i * (p i - E₀.center i) ^ 2)
            = ∑ i : Fin n, (-t * (α * ((p i - q i) * u i) + β * ((p i - q i) * v i))) :=
                Finset.sum_congr rfl (fun i _ => hdiff_term i)
          _ = -t * ∑ i : Fin n, (α * ((p i - q i) * u i) + β * ((p i - q i) * v i)) := by
                rw [← Finset.mul_sum]
          _ = -t * (α * (∑ i : Fin n, (p i - q i) * u i) +
                β * (∑ i : Fin n, (p i - q i) * v i)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = -t * (α * β + β * (-α)) := by
                have h1 : ∑ i : Fin n, (p i - q i) * u i = β := rfl
                have h2 : ∑ i : Fin n, (p i - q i) * v i = -α := by
                  show dot (p - q) v = -(-dot (p - q) v)
                  ring
                rw [h1, h2]
          _ = 0 := by ring
      rw [PassesThrough] at hEp₀
      linarith
    refine ⟨E₀, ⟨hEp₀, hEq₀, ⟨hu, t * α, mul_pos ht_pos hα, hNu₀⟩,
      ⟨hv, t * β, mul_pos ht_pos hβ, hNv₀⟩⟩, ?_⟩
    rintro E ⟨hEp, hEq, ⟨_, lam, hlam, hNu⟩, ⟨_, mu, hmu, hNv⟩⟩
    have hq1 : 2 * lam * β = ∑ i : Fin n, E.coeff i * (p i - q i) ^ 2 :=
      quad_diff_p_q E p q u lam hEp hEq hNu
    have hq2 : 2 * mu * α = ∑ i : Fin n, E.coeff i * (p i - q i) ^ 2 :=
      quad_diff_q_p E p q v mu hEp hEq hNv
    have hrel : lam * β = mu * α := by linarith
    let t' : ℝ := lam / α
    have ht'_pos : 0 < t' := div_pos hlam hα
    have hlam_eq : lam = t' * α := by
      simp only [t']
      field_simp [ne_of_gt hα]
    have hmu_eq : mu = t' * β := by
      have hαne : α ≠ 0 := ne_of_gt hα
      have : mu * α = t' * β * α := by
        calc mu * α = lam * β := hrel.symm
          _ = t' * α * β := by rw [hlam_eq]
          _ = t' * β * α := by ring
      exact mul_right_cancel₀ hαne this
    have hcoeff_t' : ∀ i : Fin n, E.coeff i = t' * b i := by
      intro i
      have hpqi : p i - q i ≠ 0 := sub_ne_zero.mpr (hpq i)
      have h1 := hNu i
      have h2 := hNv i
      have hbm := hb_mul i
      have hmul : E.coeff i * (p i - q i) = (t' * b i) * (p i - q i) := by
        calc E.coeff i * (p i - q i)
            = E.coeff i * (p i - E.center i) - E.coeff i * (q i - E.center i) := by ring
          _ = lam * u i - mu * v i := by rw [h1, h2]
          _ = (t' * α) * u i - (t' * β) * v i := by rw [hlam_eq, hmu_eq]
          _ = t' * (α * u i - β * v i) := by ring
          _ = t' * (b i * (p i - q i)) := by rw [hbm]
          _ = (t' * b i) * (p i - q i) := by ring
      exact mul_right_cancel₀ hpqi hmul
    have ht'_eq : t' = t := by
      have hterm : ∀ i : Fin n,
          E.coeff i * (p i - E.center i) ^ 2 = t' * (α ^ 2 * u i ^ 2 / b i) := by
        intro i
        have hci : E.coeff i ≠ 0 := ne_of_gt (E.coeff_pos i)
        have hbi : b i ≠ 0 := ne_of_gt (hb_pos i)
        have ht'ne : t' ≠ 0 := ne_of_gt ht'_pos
        have h1 := hNu i
        have hc := hcoeff_t' i
        have : E.coeff i * (p i - E.center i) ^ 2 =
            (E.coeff i * (p i - E.center i)) ^ 2 / E.coeff i := by field_simp
        rw [this, h1, hlam_eq, hc]
        field_simp
      have hS1 : t' * S = 1 := by
        calc t' * S
            = ∑ i : Fin n, t' * (α ^ 2 * u i ^ 2 / b i) := by rw [Finset.mul_sum]
          _ = ∑ i : Fin n, E.coeff i * (p i - E.center i) ^ 2 :=
                Finset.sum_congr rfl (fun i _ => (hterm i).symm)
          _ = 1 := hEp
      have hSne : S ≠ 0 := ne_of_gt hS_pos
      calc t' = (t' * S) * S⁻¹ := by field_simp
        _ = 1 * S⁻¹ := by rw [hS1]
        _ = t := by simp [t]
    have hcoeff_eq : E.coeff = E₀.coeff := by
      funext i
      rw [hcoeff_t' i, ht'_eq]
    have hcenter_eq : E.center = E₀.center := by
      funext i
      have hci : E.coeff i ≠ 0 := ne_of_gt (E.coeff_pos i)
      have h1 := hNu i
      have h2 := hNu₀ i
      have hc : E.coeff i = E₀.coeff i := congrFun hcoeff_eq i
      rw [hlam_eq, ht'_eq] at h1
      rw [hc] at h1
      have hsub : E₀.coeff i * (p i - E.center i) = E₀.coeff i * (p i - E₀.center i) := by
        rw [h1, h2]
      have hpeq : p i - E.center i = p i - E₀.center i :=
        mul_left_cancel₀ (ne_of_gt (E₀.coeff_pos i)) hsub
      linarith
    cases E
    simp only [E₀, AxisAlignedEllipsoid.mk.injEq] at hcenter_eq hcoeff_eq ⊢
    exact ⟨hcenter_eq, hcoeff_eq⟩

import OMAStatements.S_mo_263405
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace OMA.S_mo_263405

private lemma spectrum_contains_neg_one {A : Type} [CStarAlgebra A] [Nontrivial A]
    (u : unitary A)
    (hc : ∀ z : ℂ, ‖z‖ = 1 → ∃ v : unitary A,
      (v : A) * (u : A) * star (v : A) = z • (u : A)) :
    (-1 : ℂ) ∈ spectrum ℂ (u : A) := by
  obtain ⟨lam, hlam⟩ := spectrum.nonempty (u : A)
  have hlamnorm : ‖lam‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hlam
  have hlamne : lam ≠ 0 := by
    intro h
    simp [h] at hlamnorm
  let z : ℂ := -lam⁻¹
  have hznorm : ‖z‖ = 1 := by simp [z, hlamnorm]
  have hzne : z ≠ 0 := by simp [z, hlamne]
  obtain ⟨v, hv⟩ := hc z hznorm
  have hspec : spectrum ℂ (z • (u : A)) = spectrum ℂ (u : A) := by
    rw [← hv]
    exact spectrum.units_conjugate (u := Unitary.toUnits v)
  have hh := (spectrum.smul_mem_smul_iff (r := Units.mk0 z hzne)).mpr hlam
  change z * lam ∈ spectrum ℂ (z • (u : A)) at hh
  have hprod : z * lam = -1 := by simp [z, hlamne]
  rw [hprod, hspec] at hh
  exact hh

private lemma weighted_distance {X A : Type} [AddCommGroup X] [CStarAlgebra A] [Nontrivial A]
    {W : X → unitary A} (hW : IsWeylFamily W)
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) {x y : X} (hxy : x ≠ y) :
    ‖weighted W f x - weighted W f y‖ = f x + f y := by
  let u : unitary A := star (W y) * W x
  have hmul : ∃ q : ℂ, (u : A) = q • (W (-y+x) : A) := by
    obtain ⟨q, _, hq⟩ := hW.2.1 (-y) x
    exact ⟨q, by simpa [u, hW.1] using hq⟩
  have hn : -y+x ≠ 0 := by
    intro h
    apply hxy
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h)
  have hc (z : ℂ) (hz : ‖z‖ = 1) : ∃ v : unitary A,
      (v : A) * (u : A) * star (v : A) = z • (u : A) := by
    obtain ⟨q, hq⟩ := hmul
    obtain ⟨v, hv⟩ := hW.2.2 (-y+x) hn z hz
    refine ⟨v, ?_⟩
    rw [hq, mul_smul_comm, smul_mul_assoc, hv, smul_smul, smul_smul, mul_comm q z]
  have hneg := spectrum_contains_neg_one u hc
  have heq :
      ‖weighted W f x - weighted W f y‖ =
        ‖(f x : ℂ) • (u : A) - (f y : ℂ) • (1 : A)‖ := by
    rw [← CStarRing.norm_coe_unitary_mul (star (W y))]
    have hy : (↑(star (W y)) : A) * (W y : A) = 1 := Unitary.coe_star_mul_self (W y)
    simp only [weighted, mul_sub, mul_smul_comm, u, Submonoid.coe_mul, hy]
  rw [heq]
  have hp (v : unitary A) (t : X) : ‖(f t : ℂ) • (v : A)‖ = f t := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf t)]
  have hone : ‖(f y : ℂ) • (1 : A)‖ = f y := by
    simpa using hp 1 y
  apply le_antisymm
  · calc
      _ ≤ ‖(f x : ℂ) • (u : A)‖ + ‖(f y : ℂ) • (1 : A)‖ := norm_sub_le _ _
      _ = _ := by rw [hp, hone]
  · by_cases hx : f x = 0
    · rw [hx, Complex.ofReal_zero, zero_smul, zero_sub, norm_neg, hone, zero_add]
    · have hx' : (f x : ℂ) ≠ 0 := by exact_mod_cast hx
      have hspec := (spectrum.smul_mem_smul_iff (r := Units.mk0 (f x : ℂ) hx')).mpr hneg
      change (f x : ℂ) * (-1) ∈ spectrum ℂ ((f x : ℂ) • (u : A)) at hspec
      have hs : (-(f x : ℂ)) ∈ spectrum ℂ ((f x : ℂ) • (u : A)) := by simpa using hspec
      have hs' : (-(f x : ℂ)) - (f y : ℂ) ∈
          spectrum ℂ ((f x : ℂ) • (u : A) - (f y : ℂ) • (1 : A)) := by
        rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.sub_singleton_eq]
        exact Set.sub_mem_sub hs (Set.mem_singleton _)
      have hlow := spectrum.norm_le_norm_of_mem hs'
      have hre : (-(f x : ℂ)) - (f y : ℂ) = -((f x+f y : ℝ) : ℂ) := by push_cast; ring
      rw [hre, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (hf x) (hf y))] at hlow
      exact hlow

private lemma measurable_iff_zero {X A : Type} [AddCommGroup X] [MeasurableSpace X]
    [CStarAlgebra A] [Nontrivial A] {W : X → unitary A} (hW : IsWeylFamily W)
    (μ : Measure X) [NullSingletonClass μ] {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    AEStronglyMeasurable (weighted W f) μ ↔ ∀ᵐ x ∂μ, f x = 0 := by
  constructor
  · intro hM
    obtain ⟨S, ⟨D, hDcount, hSD⟩, hS⟩ := hM.isSeparable_ae_range
    let E : Set X := {x | weighted W f x ∈ S ∧ f x ≠ 0}
    have hchoice (x : E) : ∃ d : D, dist (weighted W f x.val) d.val < f x.val := by
      have hpos : 0 < f x.val := lt_of_le_of_ne (hf _) x.property.2.symm
      obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.mp (hSD x.property.1) _ hpos
      exact ⟨⟨d, hd⟩, hdist⟩
    choose c hc using hchoice
    have hcinj : Function.Injective c := by
      intro x y hxy
      apply Subtype.ext
      by_contra hne
      have hsep : dist (weighted W f x.val) (weighted W f y.val) = f x.val + f y.val := by
        rw [dist_eq_norm, weighted_distance hW hf hne]
      have ht := dist_triangle (weighted W f x.val) (c y).val (weighted W f y.val)
      rw [hsep, dist_comm (c y).val (weighted W f y.val)] at ht
      have h1 := hc x
      rw [hxy] at h1
      have h2 := hc y
      exact (not_lt_of_ge ht) (add_lt_add h1 h2)
    let _ : Countable D := hDcount
    have hEcount : E.Countable := hcinj.countable
    have hAvoid : ∀ᵐ x ∂μ, x ∉ E := by
      rw [ae_iff]
      simpa using hEcount.measure_zero μ
    filter_upwards [hS, hAvoid] with x hx hx'
    by_contra hne
    exact hx' ⟨hx, hne⟩
  · intro h
    apply (aestronglyMeasurable_const (b := (0 : A))).congr
    filter_upwards [h] with x hx
    simp [weighted, hx]

end OMA.S_mo_263405

open OMA.S_mo_263405 in
theorem OMA.solution : type_of% @OMA.S_mo_263405.main := by
  intro X A _ _ _ _ W hW μ _ f hf
  have hm := measurable_iff_zero hW μ hf
  refine ⟨fun _ _ hxy => weighted_distance hW hf hxy, hm, ?_⟩
  constructor
  · exact fun h => hm.mp h.aestronglyMeasurable
  · intro h
    apply (integrable_zero X A μ).congr
    filter_upwards [h] with x hx
    simp [weighted, hx]

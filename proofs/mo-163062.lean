import OMAStatements.S_mo_163062
import Mathlib
open OMA.S_mo_163062
private theorem scaled (a s : ℝ) (hs : 0 ≤ s) (b y : V) (Q : M) :
    a + lin b (s • y) + quad Q (s • y) - radius (s • y) =
    a - s*(radius y - lin b y) + s^2 * quad Q y := by
  have hr : radius (s • y) = s * radius y := by
    unfold radius
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (s*y 0)^2+(s*y 1)^2 = s^2*(y 0^2+y 1^2) by ring, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
  rw [hr]
  simp [lin, quad, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.smul_apply]
  ring
private theorem test (a d q : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ q) :
  (∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ a-s*d+s^2*q) ↔
  d ≤ a+q ∧ (0 < d → d < 2*q → d^2 ≤ 4*q*a) := by
  constructor
  · intro h
    refine ⟨by have := h 1 ⟨by norm_num, le_rfl⟩; linarith, ?_⟩
    intro hd h2
    have hp : 0 < 2*q := by linarith
    have hm := h (d/(2*q)) ⟨div_nonneg hd.le hp.le, (div_le_one hp).2 h2.le⟩
    field_simp [show q ≠ 0 by linarith] at hm
    rw [le_div_iff₀ (show 0 < q by linarith)] at hm
    nlinarith
  · rintro ⟨he,hc⟩ s ⟨hs,hs'⟩
    by_cases hd : 0 < d
    · by_cases hl : d < 2*q
      · have h := hc hd hl
        by_contra! hn
        have := mul_neg_of_neg_of_pos hn (show 0 < 4*q by linarith)
        nlinarith [sq_nonneg (2*q*s-d)]
      · have h1 : 0 ≤ (1-s)*(d-2*q) := mul_nonneg (by linarith) (by linarith)
        nlinarith [mul_nonneg (sq_nonneg (1-s)) hq]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_gt hd), mul_nonneg (sq_nonneg s) hq]
theorem OMA.solution : type_of% @OMA.S_mo_163062.main := by
  intro n u v hn _ _ a b Q hQ
  have hq (x : V) : 0 ≤ quad Q x := by simpa [quad] using hQ.dotProduct_mulVec_nonneg x
  constructor
  · intro h
    let i₀ : Fin n := ⟨0, by omega⟩
    have z := h ((0:ℝ) • edge (u i₀) (v i₀) 0) ⟨i₀,0,⟨le_rfl,by norm_num⟩,0,⟨le_rfl,by norm_num⟩,rfl⟩
    rw [scaled _ _ le_rfl] at z
    simp at z
    refine ⟨z, ?_⟩
    intro i t ht
    apply (test _ _ _ z (hq _)).1
    intro s hs
    rw [← scaled _ _ hs.1]
    exact h _ ⟨i,t,ht,s,hs,rfl⟩
  · rintro ⟨ha,h⟩ _ ⟨i,t,ht,s,hs,rfl⟩
    rw [scaled _ _ hs.1]
    exact (test _ _ _ ha (hq _)).2 (h i t ht) s hs

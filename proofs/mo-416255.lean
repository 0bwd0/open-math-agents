import OMAStatements.S_mo_416255
import Mathlib

namespace OMA.P416255

open OMA.S_mo_416255

lemma u_ne {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {m : ℕ} (hm : 1 ≤ m) : 1 - q ^ m ≠ 0 := by
  have : q ^ m < 1 := pow_lt_one₀ h0.le h1 (by omega)
  linarith

lemma qfact_succ (q : ℝ) (m : ℕ) : qfact q (m + 1) = qfact q m * ((1 - q ^ (m + 1)) / (1 - q)) := by
  unfold qfact
  rw [Finset.prod_Icc_succ_top (by omega)]
  rfl

lemma qfact_ne {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (m : ℕ) : qfact q m ≠ 0 := by
  unfold qfact
  rw [Finset.prod_ne_zero_iff]
  intro l hl
  unfold qint
  have := u_ne h0 h1 (Finset.mem_Icc.mp hl).1
  have h2 : (1 : ℝ) - q ≠ 0 := by linarith
  exact div_ne_zero this h2

lemma phi_succ (q : ℝ) (n : ℕ) : phi q (n + 1) = phi q n * qfact q n := by
  unfold phi; rw [Finset.prod_range_succ]

lemma phi_ne {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (n : ℕ) : phi q n ≠ 0 := by
  unfold phi
  rw [Finset.prod_ne_zero_iff]
  intro m _; exact qfact_ne h0 h1 m

lemma inner {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (i t : ℕ) (hi : 1 ≤ i) (s : ℕ) :
    ∏ j ∈ Finset.Icc 1 s, (1 - q ^ (i + j + (t + 1) - 1)) / (1 - q ^ (i + j + (t + 1) - 2)) =
      (1 - q ^ (i + s + t)) / (1 - q ^ (i + t)) := by
  induction s with
  | zero => simp [div_self (u_ne h0 h1 (show 1 ≤ i + t by omega))]
  | succ s ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih,
      show i + (s + 1) + (t + 1) - 1 = i + (s + 1) + t by omega,
      show i + (s + 1) + (t + 1) - 2 = i + s + t by omega]
    have a1 := u_ne h0 h1 (show 1 ≤ i + s + t by omega)
    have a2 := u_ne h0 h1 (show 1 ≤ i + t by omega)
    field_simp

lemma outer {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (s t : ℕ) (r : ℕ) :
    (∏ i ∈ Finset.Icc 1 r, (1 - q ^ (i + s + t)) / (1 - q ^ (i + t))) * qfact q (r + t) * qfact q (s + t) =
      qfact q (r + s + t) * qfact q t := by
  induction r with
  | zero => simp; ring
  | succ r ih =>
    rw [Finset.prod_Icc_succ_top (by omega), show r + 1 + t = (r + t) + 1 by ring,
      show r + 1 + s + t = (r + s + t) + 1 by ring, qfact_succ, qfact_succ]
    have a1 := u_ne h0 h1 (show 1 ≤ r + 1 + t by omega)
    have a2 : (1 : ℝ) - q ≠ 0 := by linarith
    rw [show (r + s + t + 1) = r + 1 + s + t by ring, show r + t + 1 = r + 1 + t by ring]
    rw [mul_right_comm (qfact q (r + s + t)), ← ih]
    field_simp

lemma box_succ (q : ℝ) (r s t : ℕ) : box q r s (t + 1) = box q r s t *
    ∏ i ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s,
      (1 - q ^ (i + j + (t + 1) - 1)) / (1 - q ^ (i + j + (t + 1) - 2)) := by
  unfold box
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Finset.prod_Icc_succ_top (by omega)]

lemma key {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (r s t : ℕ) :
    box q r s t * (phi q (r + s) * phi q (r + t) * phi q (s + t)) =
      phi q (r + s + t) * phi q r * phi q s * phi q t := by
  induction t with
  | zero =>
    simp [box, phi]
  | succ t ih =>
    rw [box_succ]
    have hR : (∏ i ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s,
      (1 - q ^ (i + j + (t + 1) - 1)) / (1 - q ^ (i + j + (t + 1) - 2))) =
        ∏ i ∈ Finset.Icc 1 r, (1 - q ^ (i + s + t)) / (1 - q ^ (i + t)) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      exact inner h0 h1 i t (Finset.mem_Icc.mp hi).1 s
    rw [hR, show r + (t + 1) = (r + t) + 1 by ring, show s + (t + 1) = (s + t) + 1 by ring,
      show r + s + (t + 1) = (r + s + t) + 1 by ring, phi_succ, phi_succ, phi_succ, phi_succ]
    have ho := outer h0 h1 s t r
    calc box q r s t * (∏ i ∈ Finset.Icc 1 r, (1 - q ^ (i + s + t)) / (1 - q ^ (i + t))) *
          (phi q (r + s) * (phi q (r + t) * qfact q (r + t)) * (phi q (s + t) * qfact q (s + t)))
        = (box q r s t * (phi q (r + s) * phi q (r + t) * phi q (s + t))) *
          ((∏ i ∈ Finset.Icc 1 r, (1 - q ^ (i + s + t)) / (1 - q ^ (i + t))) * qfact q (r + t) * qfact q (s + t)) := by ring
      _ = _ := by rw [ih, ho]; ring

end OMA.P416255

theorem OMA.solution : type_of% @OMA.S_mo_416255.main := by
  intro q h0 h1 r s t
  have hk := OMA.P416255.key h0 h1 r s t
  have hne : OMA.S_mo_416255.phi q (r + s) * OMA.S_mo_416255.phi q (r + t) * OMA.S_mo_416255.phi q (s + t) ≠ 0 := by
    have := OMA.P416255.phi_ne h0 h1
    exact mul_ne_zero (mul_ne_zero (this _) (this _)) (this _)
  rw [eq_div_iff hne, hk]

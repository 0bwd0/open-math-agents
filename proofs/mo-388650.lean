import OMAStatements.S_mo_388650

noncomputable section

namespace OMA.Durfee

open Filter Real OMA.S_mo_388650
open scoped Topology

def prodInf (q : ℝ) := ∏' j : ℕ, (1 - q ^ (j+1))

theorem poch_succ (q : ℝ) (n : ℕ) : poch q (n+1) = poch q n * (1-q^(n+1)) := by
  simp [poch, Finset.prod_range_succ]

theorem posFac {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) (n : ℕ) : 0 < 1-q^(n+1) :=
  sub_pos.mpr (pow_lt_one₀ h₀.le h₁ (by omega))

theorem poch_pos {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) (n : ℕ) : 0 < poch q n :=
  Finset.prod_pos fun i _ => posFac h₀ h₁ i

theorem geometricTail {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) :
    Summable (fun n : ℕ => ‖-(q^(n+1))‖) := by
  simpa [Real.norm_eq_abs,abs_of_pos h₀] using
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h₀.le h₁)

theorem factors {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) :
    HasProd (fun n : ℕ => 1-q^(n+1)) (prodInf q) := by
  apply Multipliable.hasProd
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable (geometricTail h₀ h₁)

theorem inf_pos {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) : 0 < prodInf q := by
  have hl : Tendsto (poch q) atTop (𝓝 (prodInf q)) := (factors h₀ h₁).tendsto_prod_nat
  apply lt_of_le_of_ne (le_of_tendsto_of_tendsto' tendsto_const_nhds hl
    (fun n => (poch_pos h₀ h₁ n).le))
  symm
  simpa only [prodInf,sub_eq_add_neg] using
    tprod_one_add_ne_zero_of_summable (fun n => (show 0 < 1 + -(q^(n+1)) by simpa only [← sub_eq_add_neg] using posFac h₀ h₁ n).ne')
      (geometricTail h₀ h₁)

theorem lower {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) (n : ℕ) : prodInf q ≤ poch q n := by
  apply Antitone.le_of_tendsto _ (factors h₀ h₁).tendsto_prod_nat n
  apply antitone_nat_of_succ_le
  intro k
  change poch q (k+1) ≤ poch q k
  rw [poch_succ]
  nlinarith [mul_nonneg (poch_pos h₀ h₁ k).le (pow_nonneg h₀.le (k+1))]

def term (q : ℝ) (r k : ℕ) := q^(k*(k+r)) / (poch q k * poch q (k+r))

theorem term_nn {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) (r k : ℕ) : 0 ≤ term q r k :=
  div_nonneg (pow_nonneg h₀.le _) (mul_nonneg (poch_pos h₀ h₁ _).le (poch_pos h₀ h₁ _).le)

theorem bound {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) (r k : ℕ) :
    term q r k ≤ q^k / (prodInf q)^2 := by
  apply div_le_div₀ (pow_nonneg h₀.le _) _ (sq_pos_of_pos (inf_pos h₀ h₁)) _
  · apply pow_le_pow_of_le_one h₀.le h₁.le
    cases k with
    | zero => simp
    | succ k => nlinarith
  · rw [sq]
    exact mul_le_mul (lower h₀ h₁ _) (lower h₀ h₁ _) (inf_pos h₀ h₁).le (poch_pos h₀ h₁ _).le

theorem sumTerm {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) (r : ℕ) : Summable (term q r) :=
  Summable.of_nonneg_of_le (term_nn h₀ h₁ r) (bound h₀ h₁ r)
    ((summable_geometric_of_lt_one h₀.le h₁).div_const _)

def diff (q : ℝ) (r k : ℕ) := term q r k * (1-q^k)

theorem telescope {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) (r k : ℕ) :
    term q r k - term q (r+1) k = diff q r k - diff q r (k+1) := by
  simp only [diff,term,show k+(r+1) = k+r+1 by omega,
    show k+1+r = k+r+1 by omega, poch_succ,
    show k*(k+r+1) = k*(k+r)+k by ring,
    show (k+1)*(k+r+1) = k*(k+r)+k+(k+r+1) by ring,
    pow_add q (k*(k+r)+k) (k+r+1), pow_add q (k*(k+r)) k]
  field_simp [ (poch_pos h₀ h₁ k).ne', (poch_pos h₀ h₁ (k+r)).ne',
      (posFac h₀ h₁ k).ne', (posFac h₀ h₁ (k+r)).ne']
  ring

theorem sameSum {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) (r : ℕ) :
    ∑' k, term q r k = ∑' k, term q 0 k := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← ih]
    have hs : Summable (diff q r) := by
      apply Summable.of_nonneg_of_le (f := term q r) _ _ (sumTerm h₀ h₁ r)
      · intro k
        exact mul_nonneg (term_nn h₀ h₁ r k) (sub_nonneg.mpr (pow_le_one₀ h₀.le h₁.le))
      · intro k
        exact mul_le_of_le_one_right (term_nn h₀ h₁ r k) (by linarith [pow_nonneg h₀.le k])
    have hz : (∑' k, diff q r k) = ∑' k, diff q r (k+1) := by
      simpa [diff] using hs.tsum_eq_zero_add
    have he : (∑' k, (term q r k - term q (r+1) k)) = ∑' k, (diff q r k - diff q r (k+1)) :=
      tsum_congr (telescope h₀ h₁ r)
    rw [Summable.tsum_sub (sumTerm h₀ h₁ r) (sumTerm h₀ h₁ (r+1)), hs.tsum_sub
        ((summable_nat_add_iff 1).mpr hs), hz, sub_self] at he
    exact (sub_eq_zero.mp he).symm

theorem series_eq {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) : series q = (prodInf q)⁻¹ - 1 := by
  have hP := (factors h₀ h₁).tendsto_prod_nat
  change Tendsto (poch q) atTop (𝓝 (prodInf q)) at hP
  have hb (k : ℕ) : Tendsto (fun r => term q r k) atTop
      (𝓝 (if k = 0 then (prodInf q)⁻¹ else 0)) := by
    cases k with
    | zero => simpa [term, poch, one_div] using hP.inv₀ (inf_pos h₀ h₁).ne'
    | succ k =>
      have hn : Tendsto (fun r : ℕ => (k+1)*((k+1)+r)) atTop atTop :=
        tendsto_atTop_mono (fun r => by nlinarith : ∀ r : ℕ, r ≤ (k+1)*((k+1)+r)) tendsto_id
      have hd : Tendsto (fun r : ℕ => poch q ((k+1)+r)) atTop (𝓝 (prodInf q)) :=
        hP.comp (tendsto_atTop_mono (fun r => by omega : ∀ r : ℕ, r ≤ k+1+r) tendsto_id)
      simpa only [Nat.succ_ne_zero,if_false,zero_div,term,Function.comp_def,Pi.div_def] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁).comp hn).div
          (tendsto_const_nhds.mul hd) (mul_ne_zero (poch_pos h₀ h₁ (k+1)).ne' (inf_pos h₀ h₁).ne')
  have hh := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one h₀.le h₁).div_const ((prodInf q)^2)) hb
    (.of_forall (fun r k => by simpa [Real.norm_eq_abs,abs_of_nonneg (term_nn h₀ h₁ r k)] using bound h₀ h₁ r k))
  have he : ∑' k, term q 0 k = (prodInf q)⁻¹ := by
    simpa only [sameSum h₀ h₁,tsum_ite_eq,tendsto_const_nhds_iff] using hh
  rw [(sumTerm h₀ h₁ 0).tsum_eq_zero_add] at he
  change (∑' k : ℕ, q^((k+1)^2) / (poch q (k+1))^2) = _
  simp only [term,Nat.add_zero,poch,Finset.range_zero,Finset.prod_empty,zero_mul,pow_zero,
    mul_one,div_one] at he
  simpa [term,poch,pow_two] using (eq_sub_of_add_eq' he)

end OMA.Durfee
namespace OMA.Durfee

open Filter Real OMA.S_mo_388650
open scoped Topology

def nome (s : ℝ) := Real.exp (-2 * π * s)

def pref (s : ℝ) := Real.exp (-π*s/12)

theorem nome_lt {s : ℝ} (hs : 0 < s) : nome s < 1 :=
  Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos,mul_pos Real.pi_pos hs])

theorem nome_pos (s : ℝ) : 0 < nome s := Real.exp_pos _

theorem castProd {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) :
    (∏' n : ℕ, (1 - (q : ℂ)^(n+1))) = (prodInf q : ℂ) := by
  have h := ((factors h₀ h₁).map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  simpa [Function.comp_def] using h

theorem qParam_axis (s h : ℝ) :
    Function.Periodic.qParam h ((s : ℂ)*Complex.I) = (Real.exp (-2*π*s/h) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  push_cast
  rw [show 2*(π : ℂ)*Complex.I*(s*Complex.I) = 2*π*s*(Complex.I*Complex.I) by ring,
    Complex.I_mul_I]
  ring

theorem eta_axis {s : ℝ} (hs : 0 < s) :
    ‖ModularForm.eta ((s : ℂ)*Complex.I)‖ = pref s * prodInf (nome s) := by
  have hq : Function.Periodic.qParam 1 ((s : ℂ)*Complex.I) = (nome s : ℂ) := by
    simpa [nome] using qParam_axis s 1
  simp only [ModularForm.eta,ModularForm.eta_q,hq, qParam_axis s 24,
    castProd (nome_pos s) (nome_lt hs),norm_mul, Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),abs_of_pos (inf_pos (nome_pos s) (nome_lt hs))]
  congr 1
  unfold pref
  congr 1
  ring

theorem csqrt_norm (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  rw [Real.sqrt_eq_rpow]
  simpa only [Complex.sqrt,Complex.ofReal_inv,Complex.ofReal_ofNat, one_div] using Complex.norm_cpow_real z (2⁻¹ : ℝ)

theorem inversion {s : ℝ} (hs : 0 < s) :
    pref s⁻¹ * prodInf (nome s⁻¹) = Real.sqrt s * (pref s * prodInf (nome s)) := by
  have hm : (s : ℂ)*Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simpa [UpperHalfPlane.upperHalfPlaneSet] using hs
  have he : ModularForm.eta (-1/((s : ℂ)*Complex.I)) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt ((s : ℂ)*Complex.I) *
      ModularForm.eta ((s : ℂ)*Complex.I)) := ModularForm.eta_comp_eq_csqrt_I_inv hm
  have hz : -1/((s : ℂ)*Complex.I) = (↑(s⁻¹) : ℂ)*Complex.I := by
    push_cast
    field_simp [hs.ne', Complex.I_ne_zero]
    simp [mul_assoc,Complex.I_mul_I]
  rw [hz] at he
  simpa only [eta_axis (inv_pos.mpr hs), norm_mul, norm_inv,csqrt_norm,Complex.norm_I,
    Real.sqrt_one,inv_one,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
    mul_one,eta_axis hs] using congrArg (fun z : ℂ => ‖z‖) he

theorem prodSmall : Tendsto (fun s => prodInf (nome s)) atTop (𝓝 1) := by
  have hq : Tendsto nome atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos] : -2*π < 0))
  have hcont := (ModularForm.differentiableOn_tprod_one_sub_pow.differentiableAt
    (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).continuousAt
  have hl := hcont.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.comp hq)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hl
  have hone : (∏' n : ℕ, (1-(0:ℂ)^(n+1))) = 1 := by simp
  rw [hone] at hre
  apply hre.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  change (∏' n : ℕ, (1-(nome s : ℂ)^(n+1))).re = _
  rw [castProd (nome_pos s) (nome_lt hs)]
  rfl

theorem asymptotic : Tendsto
    (fun s : ℝ => series (Real.exp (-2*π/s)) / (Real.exp (π*s/12) / Real.sqrt s))
    atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ => pref s⁻¹) atTop (𝓝 1) := by
    simpa [pref,Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul tendsto_inv_atTop_zero).div_const 12 :
        Tendsto (fun s : ℝ => -π * s⁻¹ / 12) atTop (𝓝 ((-π)*0/12)))
  have h2 : Tendsto (fun s : ℝ => Real.sqrt s * pref s) atTop (𝓝 0) := by
    have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2 : ℝ) (π/12) (by positivity)
    apply H.congr
    intro s
    rw [Real.sqrt_eq_rpow]
    simp only [pref]
    ring_nf
  have hl := (h1.div prodSmall one_ne_zero).sub h2
  simp only [div_one,sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hq := nome_lt (inv_pos.mpr hs)
  have hN := inf_pos (nome_pos s) (nome_lt hs)
  have hNi := inf_pos (nome_pos s⁻¹) hq
  have hr := inversion hs
  have hS := Real.sqrt_pos.2 hs
  have hE : 0 < pref s := Real.exp_pos _
  rw [show Real.exp (-2*π/s) = nome s⁻¹ by rw [nome,div_eq_mul_inv],
    series_eq (nome_pos s⁻¹) hq,
    show Real.exp (π*s/12) = (pref s)⁻¹ by rw [pref,← Real.exp_neg]; congr 1 <;> ring]
  change pref s⁻¹ / prodInf (nome s) - Real.sqrt s * pref s = _
  field_simp [hN.ne',hNi.ne',hS.ne',hE.ne']
  simp only [one_div]
  linear_combination hr

theorem leading : Tendsto (fun q : ℝ => series q /
    (Real.sqrt ((-Real.log q) / (2*π)) * Real.exp (π^2 / (6*(-Real.log q)))))
    (𝓝[<] 1) (𝓝 1) := by
  have hi : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q ∧ q < 1 :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  have ht : Tendsto (fun q : ℝ => -Real.log q) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hi.mono (fun q h => neg_pos.mpr (Real.log_neg h.1 h.2))⟩
    simpa using (Real.continuousAt_log one_ne_zero).continuousWithinAt.tendsto.neg
  have hs : Tendsto (fun q : ℝ => 2*π / (-Real.log q)) (𝓝[<] 1) atTop := by
    simpa [div_eq_mul_inv,Function.comp_def] using
      (tendsto_inv_nhdsGT_zero.comp ht).const_mul_atTop (by positivity : 0 < 2*π)
  apply (asymptotic.comp hs).congr'
  filter_upwards [hi] with q hq
  have hlog := (Real.log_neg hq.1 hq.2).ne
  simp only [Function.comp_apply]
  rw [show -2*π/(2*π/(-Real.log q)) = Real.log q by field_simp [Real.pi_ne_zero,hlog] <;> ring,
    Real.exp_log hq.1,show π*(2*π/(-Real.log q))/12 = π^2/(6*(-Real.log q)) by ring]
  rw [show (-Real.log q)/(2*π) = (2*π/(-Real.log q))⁻¹ by rw [inv_div], Real.sqrt_inv]
  ring

end OMA.Durfee

end

theorem OMA.solution : type_of% @OMA.S_mo_388650.main := by
  exact OMA.Durfee.leading

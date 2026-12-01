import OMAStatements.S_mo_449548
import Mathlib
open OMA.S_mo_449548
private theorem column {s : Spin} {v : Point} (h : Lifts s v) :
    ∃ c : ℂ, c ≠ 0 ∧ chart v = (c*s.1,c*s.2) := by
  obtain ⟨ha,hb,hc⟩ := h
  by_cases hz : v.z = -1
  · simp [hz] at ha hc
    have hs : s.1 = 0 := by simpa using ha
    refine ⟨2 * starRingEnd ℂ s.2, ?_, ?_⟩
    · intro hh
      have he : 2*s.2*starRingEnd ℂ s.2 = 0 := by linear_combination s.2 * hh
      rw [he] at hc
      norm_num at hc
    · apply Prod.ext
      · simp [chart,hz,hs]
      · simp only [chart,if_pos hz]; linear_combination -hc
  · have hn : 1+(v.z : ℂ) ≠ 0 := by
      intro he
      apply hz
      have hr := congrArg Complex.re he
      simp at hr
      linarith
    refine ⟨2*starRingEnd ℂ s.1, ?_, ?_⟩
    · intro hh
      apply hn
      linear_combination -ha + s.1 * hh
    · apply Prod.ext
      · simp only [chart,if_neg hz]; linear_combination -ha
      · simp only [chart,if_neg hz]; linear_combination -hb
private theorem scalePair {m : ℕ} (s t : Fin m → Spin) (c d : Fin m → ℂ) :
    pairing (fun i => (c i*(s i).1,c i*(s i).2)) (fun i => (d i*(t i).1,d i*(t i).2)) =
    ((∏ i, starRingEnd ℂ (c i)) * ∏ i, d i) * pairing s t := by
  classical
  unfold pairing
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  calc
    _ = ∏ i, ((starRingEnd ℂ (c (σ i)) * d i) * ip (s (σ i)) (t i)) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [ip,map_mul]; ring
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp σ (fun i => starRingEnd ℂ (c i))]
private theorem expand {n : ℕ} (u v : Fin (n+1) → Point) :
    pairing (chart ∘ u) (chart ∘ v) =
      coeff u (fun i => v i.succ) Prod.fst * (chart (v 0)).1 +
      coeff u (fun i => v i.succ) Prod.snd * (chart (v 0)).2 := by
  classical
  unfold pairing coeff
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_succ]
  simp only [Function.comp_apply,ip]
  ring
theorem OMA.solution : type_of% @OMA.S_mo_449548.main := by
  intro n u v s t hs ht
  classical
  choose c hc hcs using fun i => column (hs i)
  choose d hd hdt using fun i => column (ht i)
  have H := scalePair s t c d
  have hu : chart ∘ u = _ := funext hcs
  have hv : chart ∘ v = _ := funext hdt
  rw [← hu, ← hv, expand] at H
  let A := coeff u (fun i => v i.succ) Prod.fst
  let B := coeff u (fun i => v i.succ) Prod.snd
  change ‖pairing s t‖^2 = 0 ↔ (A = 0 ∧ B = 0) ∨ _
  have hn : (∏ i, starRingEnd ℂ (c i)) * (∏ i, d i) ≠ 0 := by simp [hc, hd, Finset.prod_ne_zero_iff]
  have he : ‖pairing s t‖^2 = 0 ↔ A*(chart (v 0)).1+B*(chart (v 0)).2 = 0 := by
    rw [H]; simp [hn]
  rw [he]
  change _ ↔ (A = 0 ∧ B = 0) ∨ (B = 0 ∧ (v 0).z = -1) ∨ (B ≠ 0 ∧ (v 0).z ≠ -1 ∧ _ = -A/B)
  by_cases hz : (v 0).z = -1
  · simp [chart,hz]
  · have hz' : 1+((v 0).z : ℂ) ≠ 0 := by
      intro hh
      have hr := congrArg Complex.re hh
      simp at hr
      apply hz; linarith
    by_cases hb : B = 0
    · simp [chart,hz,hb,hz']
    · have eqv : A*(1+((v 0).z : ℂ))+B*xy (v 0) = 0 ↔ xy (v 0)/(1+((v 0).z : ℂ)) = -A/B := by
        rw [div_eq_div_iff hz' hb]
        constructor <;> intro h <;> linear_combination h
      simpa [chart,hz,hb] using eqv

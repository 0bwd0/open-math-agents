import OMAStatements.S_mo_375073
import Mathlib

namespace OMA.W285C

lemma const_on {a : ℝ} (f : ℝ → ℂ) (h : ∀ s ∈ Set.Ioo (-a) a, HasDerivAt f 0 s) {x y : ℝ}
    (hx : x ∈ Set.Ioo (-a) a) (hy : y ∈ Set.Ioo (-a) a) : f x = f y :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (h s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (h s hs).deriv) hx hy

lemma comp_lemma (T T2 : ℂ) (N : (starRingEnd ℂ) T * T = 1)
    (E : (starRingEnd ℂ) T2 * T + (starRingEnd ℂ) T * T2 = 0) :
    T2 = Complex.I * (((starRingEnd ℂ) T * T2).im : ℂ) * T := by
  have N' := congrArg Complex.re N
  have E1 := congrArg Complex.re E
  have E2 := congrArg Complex.im E
  simp at N' E1 E2
  apply Complex.ext <;> simp
  · linear_combination (T.re / 2) * E1 - T2.re * N'
  · linear_combination (T.im / 2) * E1 - T2.im * N'

end OMA.W285C

open OMA.W285C in
theorem OMA.solution : type_of% @OMA.S_mo_375073.main := by
  intro a ha α h1 h2 h3
  set S := Set.Ioo (-a) a with hS
  set T := deriv α with hTdef
  set T2 := deriv (deriv α) with hT2def
  have h0 : (0 : ℝ) ∈ S := ⟨by linarith, ha⟩
  have hneg : ∀ s ∈ S, -s ∈ S := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hα : ∀ s ∈ S, HasDerivAt α (T s) s := fun s hs => (h1 s hs).1.hasDerivAt
  have hT : ∀ s ∈ S, HasDerivAt T (T2 s) s := fun s hs => (h1 s hs).2.hasDerivAt
  have hN : ∀ s ∈ S, (starRingEnd ℂ) (T s) * T s = 1 := by
    intro s hs
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h2 s hs]
    simp
  -- Frenet equation
  have hF : ∀ s ∈ S, T2 s = Complex.I * (OMA.S_mo_375073.signedCurvature α s : ℂ) * T s := by
    intro s hs
    have hd : HasDerivAt (fun u => (starRingEnd ℂ) (T u) * T u)
        ((starRingEnd ℂ) (T2 s) * T s + (starRingEnd ℂ) (T s) * T2 s) s := by
      exact ((hT s hs).star).mul (hT s hs)
    have hev : (fun u => (starRingEnd ℂ) (T u) * T u) =ᶠ[nhds s] fun _ => (1 : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu using hN u hu
    have hd0 : HasDerivAt (fun u => (starRingEnd ℂ) (T u) * T u) 0 s :=
      (hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq hev
    have E := hd.unique hd0
    have := comp_lemma (T s) (T2 s) (hN s hs) E
    rw [this]
    simp [OMA.S_mo_375073.signedCurvature, hTdef, hT2def]
  set d := T 0 with hd
  have hd1 : (starRingEnd ℂ) d * d = 1 := hN 0 h0
  -- reflected curve
  set β : ℝ → ℂ := fun s => α 0 - d ^ 2 * (starRingEnd ℂ) (α (-s) - α 0) with hβ
  set U : ℝ → ℂ := fun s => d ^ 2 * (starRingEnd ℂ) (T (-s)) with hU
  have hβd : ∀ s ∈ S, HasDerivAt β (U s) s := by
    intro s hs
    have h := (hα (-s) (hneg s hs)).scomp s (hasDerivAt_neg s)
    have h' := (((h.sub_const (α 0)).star).const_mul (d ^ 2)).const_sub (α 0)
    have e : U s = -(d ^ 2 * star ((-1 : ℝ) • T (-s))) := by simp [hU]
    rw [e]
    exact h'
  have hUd : ∀ s ∈ S, HasDerivAt U (-(d ^ 2 * (starRingEnd ℂ) (T2 (-s)))) s := by
    intro s hs
    have h := (hT (-s) (hneg s hs)).scomp s (hasDerivAt_neg s)
    have h' := (h.star).const_mul (d ^ 2)
    have e : -(d ^ 2 * (starRingEnd ℂ) (T2 (-s))) = d ^ 2 * star ((-1 : ℝ) • T2 (-s)) := by simp
    rw [e]
    exact h'
  have hW : ∀ s ∈ S, HasDerivAt (fun u => (starRingEnd ℂ) (T u) * U u) 0 s := by
    intro s hs
    have h := ((hT s hs).star).mul (hUd s hs)
    have e : (0 : ℂ) = star (T2 s) * U s + star (T s) * -(d ^ 2 * (starRingEnd ℂ) (T2 (-s))) := by
      simp only [Complex.star_def]
      rw [hF s hs, hF (-s) (hneg s hs), h3 s hs]
      simp [hU, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [e]
    exact h
  have hWc : ∀ s ∈ S, (starRingEnd ℂ) (T s) * U s = 1 := by
    intro s hs
    rw [const_on _ hW hs h0]
    simp only [hU, neg_zero]
    rw [← hd]
    linear_combination ((starRingEnd ℂ) d * d + 1) * hd1
  have hUT : ∀ s ∈ S, U s = T s := by
    intro s hs
    have := hWc s hs
    have hn := hN s hs
    linear_combination (T s) * this - U s * hn
  have hV : ∀ s ∈ S, HasDerivAt (fun u => β u - α u) 0 s := by
    intro s hs
    have := (hβd s hs).sub (hα s hs)
    rwa [hUT s hs, sub_self] at this
  have hβα : ∀ s ∈ S, β s = α s := by
    intro s hs
    have := const_on _ hV hs h0
    have e0 : β 0 - α 0 = 0 := by simp [hβ]
    rw [e0] at this
    exact sub_eq_zero.mp this
  have hR : ∀ t ∈ S, OMA.S_mo_375073.normalReflection α (α t) = α (-t) := by
    intro t hs
    rw [← hβα (-t) (hneg t hs)]
    simp [OMA.S_mo_375073.normalReflection, hβ, hTdef, hd]
  ext z
  constructor
  · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨-t, hneg t ht, (hR t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨α (-t), ⟨-t, hneg t ht, rfl⟩, ?_⟩
    rw [hR (-t) (hneg t ht), neg_neg]

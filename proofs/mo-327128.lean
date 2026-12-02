import OMAStatements.S_mo_327128
import Mathlib

namespace OMA.W265B

abbrev V := Fin 2 → ℂ

noncomputable def om : V →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y : V => x 0 * y 1 - x 1 * y 0)
    (fun a b c => by simp only [Pi.add_apply]; ring)
    (fun r a b => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun a b c => by simp only [Pi.add_apply]; ring)
    (fun r a b => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma om_apply (x y : V) : om x y = x 0 * y 1 - x 1 * y 0 := rfl

noncomputable def L : Submodule ℂ V := LinearMap.ker (LinearMap.proj 1 : V →ₗ[ℂ] ℂ)

lemma mem_L (v : V) : v ∈ L ↔ v 1 = 0 := Iff.rfl

noncomputable def Fl (i : ℤ) : Submodule ℂ V :=
  if i ≤ -1 then ⊤ else if i = 0 then L else ⊥

lemma nondeg (v : V) (h : ∀ w : V, om w v = 0) : v = 0 := by
  have h1 := h (Pi.single 0 1)
  have h2 := h (Pi.single 1 1)
  simp [om_apply] at h1 h2
  funext k
  fin_cases k
  · simpa using h2
  · simpa using h1

lemma e0_mem : (Pi.single 0 1 : V) ∈ L := by
  rw [mem_L]; simp

lemma e0_ne : (Pi.single 0 1 : V) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

end OMA.W265B

open OMA.W265B in
theorem OMA.solution : type_of% @OMA.S_mo_327128.main := by
  intro h
  have key := h V om 1 0 0 1 Fl
    (fun x y => by simp only [om_apply]; ring)
    (fun x hx => nondeg x (fun w => by
      have := hx w
      rw [om_apply] at this ⊢
      linear_combination -this))
    (fun g x y => by simp)
    (fun v l => ⟨MvPolynomial.C (l v), fun g => by simp⟩)
    (fun v l => by
      simp only [MonoidHom.one_apply, LinearEquiv.coe_one, id_eq, LinearMap.zero_apply,
        map_zero]
      exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩)
    (by simp [Fl])
    (by simp [Fl])
    (fun i hi1 hi2 => by
      simp only [Nat.cast_one] at hi1 hi2
      have : i = -1 ∨ i = 0 := by omega
      rcases this with rfl | rfl
      · simp [Fl]
      · simp [Fl])
    (fun i hi1 hi2 v => by
      simp only [Nat.cast_one] at hi1 hi2
      have : i = -1 ∨ i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [Fl, neg_neg, show ¬ ((1:ℤ) ≤ -1) by norm_num, show ¬ ((1:ℤ) = 0) by norm_num,
          le_refl, if_true, if_false, Submodule.mem_bot, Submodule.mem_top, true_imp_iff]
        exact ⟨fun hv w => by rw [hv]; simp, fun hv => nondeg v hv⟩
      · simp only [Fl, neg_zero, show ¬ ((0:ℤ) ≤ -1) by norm_num, if_true, if_false]
        constructor
        · intro hv w hw
          rw [mem_L] at hv hw
          rw [om_apply, hv, hw]; ring
        · intro hv
          have := hv _ e0_mem
          rw [om_apply] at this
          rw [mem_L]
          simpa using this
      · simp only [Fl, show ((-1:ℤ) ≤ -1) by norm_num, show ¬ ((1:ℤ) ≤ -1) by norm_num,
          show ¬ ((1:ℤ) = 0) by norm_num, if_true, if_false, Submodule.mem_bot,
          Submodule.mem_top, true_iff]
        intro w hw; rw [hw]; simp)
    (fun i _ _ v _ => by simp)
    (fun i _ _ v _ => by simp)
    (-1) (by simp) (by simp)
  have hinj := key.1
  have hm1 : Fl (-1) = ⊤ := by simp [Fl]
  have hm0 : Fl (-(-1) - 1) = L := by simp [Fl]
  have hm0' : Fl (-1 + 1) = L := by simp [Fl]
  have hz : (Pi.single 0 1 : V) ∈ Fl (-1) ⊓ (Fl (-(-1) - 1)).map
      ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ →* (V ≃ₗ[ℂ] V))
        OMA.S_mo_327128.reflection).toLinearMap := by
    refine ⟨by rw [hm1]; trivial, ?_⟩
    rw [hm0]
    exact ⟨_, e0_mem, by simp⟩
  have := @hinj ⟨_, hz⟩ 0 (by
    refine (Submodule.Quotient.eq _).2 ?_
    show (Pi.single 0 1 : V) - 0 ∈ Fl (-1 + 1)
    rw [sub_zero, hm0']
    exact e0_mem)
  exact e0_ne (congrArg Subtype.val this)

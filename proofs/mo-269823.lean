import OMAStatements.S_mo_269823
import Mathlib
open NumberField IsDedekindDomain OMA.S_mo_269823
open scoped NumberField

theorem OMA.solution : type_of% @OMA.S_mo_269823.main := by
  classical
  intro K _ _ φ χ hφ _ t _ _ b
  constructor
  · intro hb
    constructor
    · intro v
      by_contra hn
      obtain ⟨z,hz⟩ := hφ v
      let h : A K := (Pi.single v (z / b.1 v), 0)
      have h0 (w : V K) : h.2 w = 0 := rfl
      have he := hb h (fun w => ⟨0, (O K w).zero_mem, by simp [h0]⟩)
      have hh : (∏ w, φ w (b.1 w * h.1 w)) = φ v z := by
        rw [Finset.prod_eq_single v]
        · simp [h, mul_div_cancel₀, hn]
        · intro w _ hw
          simp [h, Pi.single_eq_of_ne hw]
        · simp
      apply hz
      simpa [pairing, hh, h0] using he
    · intro v u hu
      let h : A K := (0, RestrictedProduct.single (O K) v (t v*u))
      have hs (w : V K) : h.2 w = Pi.single v (t v*u) w := rfl
      have hi (w : InfinitePlace K) : h.1 w = 0 := rfl
      have he := hb h (by
        intro w
        by_cases hw : w = v
        · subst w
          exact ⟨u, hu, by simp [hs]⟩
        · exact ⟨0, (O K w).zero_mem, by simp [hs, Pi.single_eq_of_ne hw]⟩)
      have hh : (∏ᶠ w : V K, χ w (b.2 w * h.2 w)) = χ v (b.2 v * (t v*u)) := by
        rw [finprod_eq_single _ v]
        · simp [hs]
        · intro w hw
          simp [hs, Pi.single_eq_of_ne hw]
      simpa [pairing, hh, hi, mul_assoc] using he
  · rintro ⟨hi,hf⟩ h hmem
    have he (v : V K) : χ v (b.2 v * h.2 v) = 1 := by
      obtain ⟨u,hu,eq⟩ := hmem v
      simpa [eq, ← mul_assoc] using hf v u hu
    simp [pairing, hi, he]

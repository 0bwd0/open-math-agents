import OMAStatements.S_mo_298478
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_298478.main := by
  classical
  intro K _ _ A hA f L hf
  by_cases h : A.Nonempty
  · letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
    let g (x : C(K, ℝ)) (t : K) (a : A) : ℝ := (f a : C(K, ℝ)) t + (L : ℝ) * dist x (a : C(K, ℝ))
    have hc (x : C(K, ℝ)) : Continuous (Function.uncurry (g x)) := by
      change Continuous (fun p : K × A => ((f p.2 : C(K, ℝ)) p.1) + (L : ℝ) * dist x (p.2 : C(K, ℝ)))
      exact ((continuous_subtype_val.comp (hf.continuous.comp continuous_snd)).eval continuous_fst).add (continuous_const.mul (continuous_const.dist (continuous_subtype_val.comp continuous_snd)))
    let F (x : C(K, ℝ)) : C(K, ℝ) := ⟨fun t => sInf (g x t '' univ), isCompact_univ.continuous_sInf (hc x)⟩
    have hn : (univ : Set A).Nonempty := ⟨⟨h.choose, h.choose_spec⟩, mem_univ _⟩
    have c (x : C(K, ℝ)) (t : K) : Continuous (g x t) := (hc x).comp (continuous_const.prodMk continuous_id)
    have low (x : C(K, ℝ)) (t : K) (a : A) : F x t ≤ g x t a :=
      csInf_le ((isCompact_univ.image (c x t)).bddBelow) ⟨a, mem_univ _, rfl⟩
    have lower (x : C(K, ℝ)) (t : K) (r : ℝ) (hr : ∀ a, r ≤ g x t a) : r ≤ F x t := by
      apply le_csInf (hn.image (g x t))
      rintro _ ⟨a, _, rfl⟩
      exact hr a
    have step (x y : C(K, ℝ)) (t : K) : F x t - (L : ℝ) * dist x y ≤ F y t := by
      apply lower
      intro a
      have ht := mul_le_mul_of_nonneg_left (dist_triangle x y (a : C(K, ℝ))) L.coe_nonneg
      have hh := low x t a
      dsimp [g] at hh ⊢
      linarith
    refine ⟨F, LipschitzWith.of_dist_le_mul (fun x y => (ContinuousMap.dist_le (mul_nonneg L.coe_nonneg dist_nonneg)).2 (fun t => ?_)), ?_⟩
    · rw [Real.dist_eq, abs_le]
      have h₁ := step x y t
      have h₂ := step y x t
      rw [dist_comm y x] at h₂
      constructor <;> linarith
    · intro a
      ext t
      apply le_antisymm
      · simpa [g] using low a t a
      · apply lower
        intro b
        have hh := (ContinuousMap.dist_apply_le_dist (f := (f a : C(K, ℝ))) (g := (f b : C(K, ℝ))) t).trans (hf.dist_le_mul a b)
        rw [Real.dist_eq] at hh
        have ht := (abs_le.mp hh).2
        change (f a : C(K, ℝ)) t ≤ (f b : C(K, ℝ)) t + (L : ℝ) * dist (a : C(K, ℝ)) (b : C(K, ℝ))
        change (f a : C(K, ℝ)) t - (f b : C(K, ℝ)) t ≤ (L : ℝ) * dist (a : C(K, ℝ)) (b : C(K, ℝ)) at ht
        linarith
  · refine ⟨fun _ => 0, LipschitzWith.of_dist_le_mul (fun x y => ?_), fun a => (h ⟨a, a.property⟩).elim⟩
    simpa using mul_nonneg L.coe_nonneg (dist_nonneg (x := x) (y := y))

import OMAStatements.S_mo_250387
import Mathlib
open OMA.S_mo_250387

theorem OMA.solution : type_of% @OMA.S_mo_250387.main := by
  intro K _ G
  constructor
  · rintro ⟨Γ, inst, v, hv⟩
    have hu (x : K) : U G x ↔ v x = 1 := by
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (hv a).mp ha
      · intro hx
        have hn : x ≠ 0 := by rintro rfl; simp at hx
        exact ⟨Units.mk0 x hn, (hv _).mpr hx, rfl⟩
    have hb (x : K) : B G x ↔ v x ≤ 1 := by
      unfold B
      rw [hu, hu]
      rcases lt_trichotomy (v x) 1 with h | h | h
      · have e := v.map_add_eq_of_lt_left (x := 1) (y := x) (by simpa using h)
        simp [e, h.le]
      · simp [h]
      · have e := v.map_add_eq_of_lt_right (x := 1) (y := x) (by simpa using h)
        simp [e, h.ne', not_le.mpr h]
    simp only [hb]
    refine ⟨fun x y hx hy => (v.map_add x y).trans (max_le hx hy), ?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      rw [map_mul]
      exact mul_le_one' hx hy
    · intro x hx _
      simpa using hx
    · intro x
      rcases le_total (v x) 1 with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
    · intro a h hi
      apply (hv a).mpr
      apply le_antisymm h
      rw [map_inv₀] at hi
      exact (inv_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr a.ne_zero))).mp hi
  · rintro ⟨ha, hm, hn, ht, hg⟩
    have h1 : U G (1 : K) := ⟨1, G.one_mem, rfl⟩
    let R : ValuationSubring K := {
      carrier := B G
      one_mem' := Or.inl h1
      zero_mem' := Or.inr (by simpa using h1)
      add_mem' := fun {x y} => ha x y
      mul_mem' := fun {x y} => hm x y
      neg_mem' := fun {x} h => hn x h h
      mem_or_inv_mem' := ht }
    have hb (x : K) : R.valuation x ≤ 1 ↔ B G x := by
      change x ∈ R.valuation.valuationSubring ↔ x ∈ R
      rw [R.valuationSubring_valuation]
    refine ⟨R.ValueGroup, inferInstance, R.valuation, fun a => ⟨?_, ?_⟩⟩
    · intro h
      apply le_antisymm ((hb _).mpr (Or.inl ⟨a, h, rfl⟩))
      have hi := (hb _).mpr (Or.inl ⟨a⁻¹, G.inv_mem h, rfl⟩)
      rw [Units.val_inv_eq_inv_val, map_inv₀] at hi
      exact (inv_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero R.valuation).mpr a.ne_zero))).mp hi
    · intro h
      apply hg a ((hb _).mp h.le)
      apply (hb _).mp
      simp [h]

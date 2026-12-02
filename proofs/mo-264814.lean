import OMAStatements.S_mo_264814

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  have himg : ((Finset.range (n+1)).product (Finset.range (n+1))).image
      (fun ij : ℕ × ℕ => (a + d * ij.1) + (a + d * ij.2)) =
      (Finset.range (2 * n + 1)).image (fun k : ℕ => 2 * a + d * (k : ℤ)) := by
    ext x
    simp only [Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      exact ⟨i + j, by omega, by push_cast; ring⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases hkn : k ≤ n
      · exact ⟨k, 0, ⟨by omega, by omega⟩, by push_cast; ring⟩
      · refine ⟨n, k - n, ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.cast_sub (by omega)]
        ring
  rw [himg, Finset.card_image_of_injective, Finset.card_range]
  intro k l h
  simp only at h
  have h2 : d * (k : ℤ) = d * (l : ℤ) := by linarith
  exact_mod_cast mul_left_cancel₀ (ne_of_gt hd) h2

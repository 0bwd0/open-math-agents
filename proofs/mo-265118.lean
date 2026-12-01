import OMAStatements.S_mo_265118
-- Credit: @Oceanswave

/-!
If a nonempty coordinatewise product of codewords in `C` equals `Pi.single i 1`, then every
factor must have `1` in coordinate `i` (else the product at `i` is `0`), while for each
`j ≠ i` some factor must have `0` in coordinate `j` and thus differs from its `i`-th
coordinate. Conversely, given `c₀ ∈ C` with `c₀ i = 1` and for each `j ≠ i` a codeword `c`
with `c i ≠ c j`, either `c₀`, `c`, or `c₀ + c` belongs to `C` and has `1` at `i` and `0`
at `j`; taking the finite set of all such codewords (together with `c₀`) yields a nonempty
product equal to `Pi.single i 1`.
-/

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

theorem OMA.solution : type_of% @OMA.S_mo_265118.main := by
  intro n C i
  constructor
  · rintro ⟨T, hTne, hT⟩
    have hTi : ∀ c ∈ T, c.val i = 1 := by
      intro c hc
      have hprod : ∏ d ∈ T, d.val i = 1 := by
        have := congr_fun hT i
        simpa only [Pi.single_eq_same] using this
      have hne : c.val i ≠ 0 := by
        intro h0
        rw [Finset.prod_eq_zero hc h0] at hprod
        exact zero_ne_one hprod
      exact zmod2_eq_one_of_ne_zero hne
    refine ⟨?_, ?_⟩
    · obtain ⟨c₀, hc₀⟩ := hTne
      exact ⟨c₀, hTi c₀ hc₀⟩
    · intro j hj
      have hprod : ∏ c ∈ T, c.val j = 0 := by
        have := congr_fun hT j
        simpa only [Pi.single_eq_of_ne hj] using this
      obtain ⟨c, hcT, hcj⟩ := Finset.prod_eq_zero_iff.mp hprod
      exact ⟨c, by rw [hTi c hcT, hcj]; exact one_ne_zero⟩
  · rintro ⟨⟨c₀, hc₀⟩, hsep⟩
    classical
    have hex : ∀ j : Fin n, j ≠ i → ∃ d : C, d.val i = 1 ∧ d.val j = 0 := by
      intro j hj
      by_cases hc₀j : c₀.val j = 0
      · exact ⟨c₀, hc₀, hc₀j⟩
      · have hc₀j1 : c₀.val j = 1 := zmod2_eq_one_of_ne_zero hc₀j
        obtain ⟨c, hcij⟩ := hsep j hj
        by_cases hci : c.val i = 0
        · have hcj1 : c.val j = 1 :=
            zmod2_eq_one_of_ne_zero (by rw [hci] at hcij; exact hcij.symm)
          refine ⟨c₀ + c, ?_, ?_⟩
          · change c₀.val i + c.val i = 1
            rw [hc₀, hci, add_zero]
          · change c₀.val j + c.val j = 0
            rw [hc₀j1, hcj1]
            decide
        · have hci1 : c.val i = 1 := zmod2_eq_one_of_ne_zero hci
          have hcj0 : c.val j = 0 := by
            by_contra hne
            exact hcij (hci1.trans (zmod2_eq_one_of_ne_zero hne).symm)
          exact ⟨c, hci1, hcj0⟩
    let d : Fin n → C := fun j => if hj : j ≠ i then (hex j hj).choose else c₀
    let T : Finset C := insert c₀ (Finset.univ.image d)
    refine ⟨T, Finset.insert_nonempty _ _, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji
      rw [Pi.single_eq_same]
      apply Finset.prod_eq_one
      intro c hc
      simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hc
      rcases hc with rfl | ⟨k, rfl⟩
      · exact hc₀
      · dsimp only [d]
        split_ifs with hk
        · exact (hex k hk).choose_spec.1
        · exact hc₀
    · rw [Pi.single_eq_of_ne hji]
      have hdT : d j ∈ T :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_univ j))
      have hdj : (d j).val j = 0 := by
        dsimp only [d]
        rw [dif_pos hji]
        exact (hex j hji).choose_spec.2
      exact Finset.prod_eq_zero hdT hdj

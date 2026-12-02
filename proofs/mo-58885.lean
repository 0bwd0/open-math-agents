import OMAStatements.S_mo_58885
import Mathlib

open Set in
theorem OMA.segVar (f : ℝ → ℂ) (a b : ℂ) (x : ℝ)
    (h : EqOn f (fun t => AffineMap.lineMap a b (t - x)) (Icc x (x + 1))) :
    eVariationOn f (Icc x (x + 1)) = edist b a := by
  rw [eVariationOn.eq_of_eqOn h]
  apply le_antisymm
  · have hL := (lipschitzWith_lineMap (𝕜 := ℝ) a b).lipschitzOnWith (s := univ)
    have h1 := hL.comp_eVariationOn_le (g := fun t : ℝ => t - x) (s := Icc x (x + 1))
      (mapsTo_univ _ _)
    have hm : eVariationOn (fun t : ℝ => t - x) (Icc x (x + 1)) = ENNReal.ofReal 1 := by
      have h2 := ((show Monotone (fun t : ℝ => t - x) from fun _ _ hab => sub_le_sub_right hab x).monotoneOn univ).eVariationOn_eq
        (mem_univ x) (mem_univ (x + 1))
      rw [univ_inter] at h2
      rw [h2]
      congr 1
      simp
    calc eVariationOn (fun t => AffineMap.lineMap a b (t - x)) (Icc x (x + 1))
        = eVariationOn (AffineMap.lineMap a b ∘ fun t : ℝ => t - x) (Icc x (x + 1)) := rfl
      _ ≤ _ := h1
      _ = edist b a := by rw [hm, ENNReal.ofReal_one, mul_one, edist_comm, edist_nndist]
  · have h3 := eVariationOn.edist_le (fun t => AffineMap.lineMap a b (t - x) : ℝ → ℂ)
      (left_mem_Icc.2 (by linarith : x ≤ x + 1)) (right_mem_Icc.2 (by linarith : x ≤ x + 1))
    simpa [edist_comm] using h3

noncomputable def OMA.poly (q : ℕ → ℂ) (m : ℕ) (t : ℝ) : ℂ :=
  q 0 + ∑ j ∈ Finset.range m, (max 0 (min 1 (t - j)) : ℝ) • (q (j + 1) - q j)

theorem OMA.poly_cont (q : ℕ → ℂ) (m : ℕ) : Continuous (OMA.poly q m) := by
  unfold OMA.poly
  refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
  exact (continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))).smul
    continuous_const

open Set in
theorem OMA.polyEq (q : ℕ → ℂ) (m i : ℕ) (hi : i < m) :
    EqOn (OMA.poly q m) (fun t => AffineMap.lineMap (q i) (q (i + 1)) (t - i))
      (Icc (i : ℝ) ((i : ℝ) + 1)) := by
  intro t ht
  obtain ⟨ht1, ht2⟩ := ht
  simp only [OMA.poly]
  have hc : ∀ j ∈ Finset.range m, (max 0 (min 1 (t - j)) : ℝ) • (q (j + 1) - q j) =
      (if j < i then q (j + 1) - q j else 0) +
        (if i = j then (t - i) • (q (i + 1) - q i) else 0) := by
    intro j _
    rcases lt_trichotomy j i with h | rfl | h
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [if_pos h, if_neg (by omega), min_eq_left (by linarith), max_eq_right (by norm_num),
        one_smul, add_zero]
    · rw [if_neg (lt_irrefl _), if_pos rfl, min_eq_right (by linarith), max_eq_right (by linarith),
        zero_add]
    · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [if_neg (by omega), if_neg (by omega), min_eq_right (by linarith),
        max_eq_left (by linarith), zero_smul, add_zero]
  rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_range.2 hi), ← Finset.sum_filter]
  have hf : Finset.filter (fun j => j < i) (Finset.range m) = Finset.range i := by
    ext j; simp; omega
  rw [hf, Finset.sum_range_sub, AffineMap.lineMap_apply_module]
  simp only [sub_smul, smul_sub, one_smul]
  abel

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_58885.main := by
  intro n start finish w
  classical
  obtain ⟨σ, -, hσ⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) => ∑ i ∈ Finset.range (n + 1),
      edist (OMA.S_mo_58885.orderedValues start finish w σ (i + 1))
        (OMA.S_mo_58885.orderedValues start finish w σ i))
    Finset.univ_nonempty
  refine ⟨σ, OMA.poly (OMA.S_mo_58885.orderedValues start finish w σ) (n + 1), ?_⟩
  intro p
  have hseg : ∀ i < n + 1, EqOn (OMA.poly p (n + 1))
      (fun t => AffineMap.lineMap (p i) (p (i + 1)) (t - i)) (Icc (i : ℝ) ((i : ℝ) + 1)) :=
    fun i hi => OMA.polyEq _ _ _ hi
  have hvar : eVariationOn (OMA.poly p (n + 1)) (Icc 0 ((n + 1 : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range (n + 1), edist (p (i + 1)) (p i) := by
    have h := eVariationOn.sum' (OMA.poly p (n + 1)) (I := fun i : ℕ => (i : ℝ))
      Nat.mono_cast (n := n + 1)
    simp only [Nat.cast_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i hi => ?_
    push_cast
    exact OMA.segVar _ _ _ _ (hseg i (Finset.mem_range.mp hi))
  refine ⟨(OMA.poly_cont _ _).continuousOn, hseg, hvar, ?_⟩
  intro curve a b hab _ ha hb hw
  rw [hvar]
  choose τ hτ hτc using hw
  have hmono := Tuple.monotone_sort τ
  set s := Tuple.sort τ
  let u := OMA.S_mo_58885.orderedValues a b τ s
  have hu : Monotone u := by
    refine monotone_nat_of_le_succ fun i => ?_
    simp only [u, OMA.S_mo_58885.orderedValues]
    rcases i with _ | i
    · simp only [↓reduceIte, Nat.zero_add, Nat.one_ne_zero, Nat.sub_self]
      split_ifs
      · exact (hτ _).1
      · exact hab
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with h1 h2 h2
      · exact hmono (show (⟨i, h1⟩ : Fin n) ≤ ⟨i + 1, h2⟩ from Nat.le_succ i)
      · exact (hτ _).2
      · omega
      · exact le_rfl
  have hus : ∀ i, u i ∈ Icc a b := by
    intro i
    simp only [u, OMA.S_mo_58885.orderedValues]
    split_ifs
    · exact left_mem_Icc.2 hab
    · exact hτ _
    · exact right_mem_Icc.2 hab
  have hcomp : ∀ i, curve (u i) = OMA.S_mo_58885.orderedValues start finish w s i := by
    intro i
    simp only [u, OMA.S_mo_58885.orderedValues]
    split_ifs
    · exact ha
    · exact hτc _
    · exact hb
  calc ∑ i ∈ Finset.range (n + 1), edist (p (i + 1)) (p i)
      ≤ ∑ i ∈ Finset.range (n + 1), edist (OMA.S_mo_58885.orderedValues start finish w s (i + 1))
        (OMA.S_mo_58885.orderedValues start finish w s i) := hσ s (Finset.mem_univ _)
    _ = ∑ i ∈ Finset.range (n + 1), edist (curve (u (i + 1))) (curve (u i)) := by
      simp only [hcomp]
    _ ≤ eVariationOn curve (Icc a b) := eVariationOn.sum_le hu hus

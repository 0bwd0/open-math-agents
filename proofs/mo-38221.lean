import OMAStatements.S_mo_38221
import Mathlib

open OMA.S_mo_38221

private noncomputable def f4 (j : ℕ) : ℝ :=
  match j with
  | 1 => 1
  | 2 => 3 / 2
  | 3 => 7 / 4
  | _ => 2

private lemma f4_spec (j : ℕ) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    0 < f4 j ∧ f4 j ≤ (j : ℝ) := by
  rcases j with _ | _ | _ | _ | _ | j
  · omega
  · simp [f4]
  · simp [f4]; norm_num
  · simp [f4]; norm_num
  · simp [f4]; norm_num
  · omega

private lemma prefixHamming_mono {n : ℕ} (x y : Fin n → Bool) {i j : ℕ} (hij : i ≤ j) :
    prefixHamming x y i ≤ prefixHamming x y j := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨lt_of_lt_of_le hk.1 hij, hk.2⟩

private lemma prefixHamming_xor (x₀ x y : Fin 4 → Bool) (j : ℕ) :
    prefixHamming (fun i => xor (x₀ i) (x i)) (fun i => xor (x₀ i) (y i)) j =
      prefixHamming x y j := by
  unfold prefixHamming
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  cases x₀ i <;> cases x i <;> cases y i <;> simp

private lemma weightedDist_xor (f : ℕ → ℝ) (x₀ x y : Fin 4 → Bool) :
    weightedDist 4 f (fun i => xor (x₀ i) (x i)) (fun i => xor (x₀ i) (y i)) =
      weightedDist 4 f x y := by
  unfold weightedDist
  simp only [dif_pos (by decide : 0 < 4)]
  congr 1
  ext j
  rw [prefixHamming_xor]

private def xorEquiv (x₀ : Fin 4 → Bool) : (Fin 4 → Bool) ≃ (Fin 4 → Bool) where
  toFun x := fun i => xor (x₀ i) (x i)
  invFun x := fun i => xor (x₀ i) (x i)
  left_inv x := by ext i; dsimp; cases x₀ i <;> cases x i <;> rfl
  right_inv x := by ext i; dsimp; cases x₀ i <;> cases x i <;> rfl

private lemma closedBall_xor (f : ℕ → ℝ) (x₀ : Fin 4 → Bool) (p : ℝ) :
    closedBall 4 f x₀ p = (closedBall 4 f (fun _ => false) p).map (xorEquiv x₀).toEmbedding := by
  classical
  ext x
  simp only [closedBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply]
  constructor
  · intro hx
    refine ⟨xorEquiv x₀ x, ?_, ?_⟩
    · have h := weightedDist_xor f x₀ (xorEquiv x₀ x) (fun _ => false)
      have hx1 : (fun i => xor (x₀ i) (xorEquiv x₀ x i)) = x := (xorEquiv x₀).right_inv x
      have hx2 : (fun i => xor (x₀ i) false) = x₀ := by
        ext i; cases x₀ i <;> rfl
      rw [hx1, hx2] at h
      rw [← h]
      exact hx
    · exact (xorEquiv x₀).right_inv x
  · rintro ⟨y, hy, rfl⟩
    have h := weightedDist_xor f x₀ y (fun _ => false)
    have hx2 : (fun i => xor (x₀ i) false) = x₀ := by
      ext i; cases x₀ i <;> rfl
    rw [hx2] at h
    dsimp [xorEquiv]
    rw [h]
    exact hy

private lemma rBoundary_map_xor (f : ℕ → ℝ) (r : ℝ) (x₀ : Fin 4 → Bool)
    (S : Finset (Fin 4 → Bool)) :
    rBoundary 4 f r (S.map (xorEquiv x₀).toEmbedding) =
      (rBoundary 4 f r S).map (xorEquiv x₀).toEmbedding := by
  classical
  ext x
  simp only [rBoundary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨hxS, y, hyS, hxy⟩
    obtain ⟨y', hy', rfl⟩ := hyS
    refine ⟨xorEquiv x₀ x, ⟨?_, y', hy', ?_⟩, (xorEquiv x₀).right_inv x⟩
    · intro hmem
      apply hxS
      exact ⟨xorEquiv x₀ x, hmem, (xorEquiv x₀).right_inv x⟩
    · have h := weightedDist_xor f x₀ (xorEquiv x₀ x) y'
      have hx1 : (fun i => xor (x₀ i) (xorEquiv x₀ x i)) = x := (xorEquiv x₀).right_inv x
      rw [hx1] at h
      rw [← h]
      exact hxy
  · rintro ⟨x', ⟨hx', y, hy, hxy⟩, rfl⟩
    refine ⟨?_, xorEquiv x₀ y, ⟨y, hy, rfl⟩, ?_⟩
    · rintro ⟨z, hz, heq⟩
      apply hx'
      have := (xorEquiv x₀).injective heq
      rwa [← this]
    · have h := weightedDist_xor f x₀ x' y
      dsimp [xorEquiv]
      rw [h]
      exact hxy

private lemma weightedDist_f4_le_iff (x y : Fin 4 → Bool) (r : ℝ) :
    weightedDist 4 f4 x y ≤ r ↔
      (prefixHamming x y 1 : ℝ) ≤ r ∧
      (prefixHamming x y 2 : ℝ) ≤ (3 / 2 : ℝ) * r ∧
      (prefixHamming x y 3 : ℝ) ≤ (7 / 4 : ℝ) * r ∧
      (prefixHamming x y 4 : ℝ) ≤ 2 * r := by
  simp only [weightedDist, dif_pos (by decide : 0 < 4)]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := le_trans (Finset.le_sup' (fun j => (prefixHamming x y j : ℝ) / f4 j)
        (by decide : 1 ∈ Finset.Icc 1 4)) h
      simpa [f4] using this
    · have := le_trans (Finset.le_sup' (fun j => (prefixHamming x y j : ℝ) / f4 j)
        (by decide : 2 ∈ Finset.Icc 1 4)) h
      simp only [f4] at this; linarith
    · have := le_trans (Finset.le_sup' (fun j => (prefixHamming x y j : ℝ) / f4 j)
        (by decide : 3 ∈ Finset.Icc 1 4)) h
      simp only [f4] at this; linarith
    · have := le_trans (Finset.le_sup' (fun j => (prefixHamming x y j : ℝ) / f4 j)
        (by decide : 4 ∈ Finset.Icc 1 4)) h
      simp only [f4] at this; linarith
  · rintro ⟨h1, h2, h3, h4⟩
    apply Finset.sup'_le
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj4 : j ≤ 4 := (Finset.mem_Icc.mp hj).2
    interval_cases j <;> simp only [f4]
    · simpa using h1
    · linarith
    · linarith
    · linarith

private lemma weightedDist_f4_le_one_iff (x y : Fin 4 → Bool) :
    weightedDist 4 f4 x y ≤ 1 ↔
      prefixHamming x y 3 ≤ 1 ∧ prefixHamming x y 4 ≤ 2 := by
  rw [weightedDist_f4_le_iff]
  constructor
  · rintro ⟨_, _, h3, h4⟩
    have h3' : (prefixHamming x y 3 : ℝ) < 2 := by linarith
    have h4' : (prefixHamming x y 4 : ℝ) ≤ 2 := by linarith
    exact ⟨by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h3'), by exact_mod_cast h4'⟩
  · rintro ⟨h3, h4⟩
    have h1 : prefixHamming x y 1 ≤ 1 := le_trans (prefixHamming_mono x y (by decide)) h3
    have h2 : prefixHamming x y 2 ≤ 1 := le_trans (prefixHamming_mono x y (by decide)) h3
    refine ⟨by exact_mod_cast h1, ?_, ?_, ?_⟩
    · have : (prefixHamming x y 2 : ℝ) ≤ 1 := by exact_mod_cast h2
      linarith
    · have : (prefixHamming x y 3 : ℝ) ≤ 1 := by exact_mod_cast h3
      linarith
    · have : (prefixHamming x y 4 : ℝ) ≤ 2 := by exact_mod_cast h4
      linarith

private lemma weightedDist_f4_lt_one_iff (x y : Fin 4 → Bool) :
    weightedDist 4 f4 x y < 1 ↔
      prefixHamming x y 1 = 0 ∧ prefixHamming x y 4 ≤ 1 := by
  simp only [weightedDist, dif_pos (by decide : 0 < 4)]
  constructor
  · intro h
    have h1 := lt_of_le_of_lt (Finset.le_sup' (fun j => (prefixHamming x y j : ℝ) / f4 j)
      (by decide : 1 ∈ Finset.Icc 1 4)) h
    have h4 := lt_of_le_of_lt (Finset.le_sup' (fun j => (prefixHamming x y j : ℝ) / f4 j)
      (by decide : 4 ∈ Finset.Icc 1 4)) h
    simp only [f4, div_one] at h1
    simp only [f4] at h4
    have h1' : prefixHamming x y 1 < 1 := by exact_mod_cast h1
    have h4' : (prefixHamming x y 4 : ℝ) < 2 := by linarith
    have h4'' : prefixHamming x y 4 < 2 := by exact_mod_cast h4'
    exact ⟨Nat.lt_one_iff.mp h1', Nat.lt_succ_iff.mp h4''⟩
  · rintro ⟨h1, h4⟩
    refine (Finset.sup'_lt_iff (by decide : (Finset.Icc 1 4).Nonempty)).mpr ?_
    intro j hj
    have h1' : prefixHamming x y 1 = 0 := h1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj4 : j ≤ 4 := (Finset.mem_Icc.mp hj).2
    interval_cases j <;> simp only [f4]
    · simp [h1']
    · have h2 : prefixHamming x y 2 ≤ 1 := le_trans (prefixHamming_mono x y (by decide)) h4
      have : (prefixHamming x y 2 : ℝ) ≤ 1 := by exact_mod_cast h2
      linarith
    · have h3 : prefixHamming x y 3 ≤ 1 := le_trans (prefixHamming_mono x y (by decide)) h4
      have : (prefixHamming x y 3 : ℝ) ≤ 1 := by exact_mod_cast h3
      linarith
    · have : (prefixHamming x y 4 : ℝ) ≤ 1 := by exact_mod_cast h4
      linarith

private def B3 : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun x => prefixHamming x (fun _ => false) 2 = 0 ∧ prefixHamming x (fun _ => false) 4 ≤ 1)

private def B4 : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun x => prefixHamming x (fun _ => false) 1 = 0 ∧ prefixHamming x (fun _ => false) 4 ≤ 1)

private def B8 : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun x => prefixHamming x (fun _ => false) 3 ≤ 1 ∧ prefixHamming x (fun _ => false) 4 ≤ 2)

private def rBound1 (S : Finset (Fin 4 → Bool)) : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun x => x ∉ S ∧ ∃ y ∈ S, prefixHamming x y 3 ≤ 1 ∧ prefixHamming x y 4 ≤ 2)

private lemma rBoundary_eq_rBound1 (S : Finset (Fin 4 → Bool)) :
    rBoundary 4 f4 1 S = rBound1 S := by
  classical
  ext x
  simp only [rBoundary, rBound1, Finset.mem_filter, Finset.mem_univ, true_and,
    weightedDist_f4_le_one_iff]

private def A_good : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun x => x 0 = false ∧ x 1 = false)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_38221.main) := by
  intro hmain
  have h4 := hmain 4 (by decide) f4 f4_spec 4 (by decide) (by decide) 1 (by norm_num)
  have hex : ∃ x₀ p, (closedBall 4 f4 x₀ p).card = 4 := by
    refine ⟨fun _ => false, 2 / 3, ?_⟩
    have heq : closedBall 4 f4 (fun _ => false) (2 / 3) = B4 := by
      classical
      ext x
      simp only [closedBall, B4, Finset.mem_filter, Finset.mem_univ, true_and,
        weightedDist_f4_le_iff]
      constructor
      · rintro ⟨h1, _, _, h4'⟩
        have h1n : (prefixHamming x (fun _ => false) 1 : ℝ) < 1 := by linarith
        have h4n : (prefixHamming x (fun _ => false) 4 : ℝ) < 2 := by linarith
        exact ⟨Nat.lt_one_iff.mp (by exact_mod_cast h1n),
          Nat.lt_succ_iff.mp (by exact_mod_cast h4n)⟩
      · rintro ⟨h1, h4'⟩
        have h2 : prefixHamming x (fun _ => false) 2 ≤ 1 :=
          le_trans (prefixHamming_mono x _ (by decide)) h4'
        have h3 : prefixHamming x (fun _ => false) 3 ≤ 1 :=
          le_trans (prefixHamming_mono x _ (by decide)) h4'
        refine ⟨by simp [h1]; norm_num, ?_, ?_, ?_⟩
        · have : (prefixHamming x (fun _ => false) 2 : ℝ) ≤ 1 := by exact_mod_cast h2
          linarith
        · have : (prefixHamming x (fun _ => false) 3 : ℝ) ≤ 1 := by exact_mod_cast h3
          linarith
        · have : (prefixHamming x (fun _ => false) 4 : ℝ) ≤ 1 := by exact_mod_cast h4'
          linarith
    rw [heq]
    decide
  obtain ⟨x₀, p, hcard, hmin⟩ := h4 hex
  have hball_eq : closedBall 4 f4 (fun _ => false) p = B4 := by
    have hcard0 : (closedBall 4 f4 (fun _ => false) p).card = 4 := by
      rw [closedBall_xor, Finset.card_map] at hcard
      exact hcard
    by_cases hp1 : p < 2 / 3
    · have hsub : closedBall 4 f4 (fun _ => false) p ⊆ B3 := by
        classical
        intro x hx
        simp only [closedBall, Finset.mem_filter, Finset.mem_univ, true_and,
          weightedDist_f4_le_iff] at hx
        simp only [B3, Finset.mem_filter, Finset.mem_univ, true_and]
        have h2 : (prefixHamming x (fun _ => false) 2 : ℝ) < 1 := by linarith
        have h4' : (prefixHamming x (fun _ => false) 4 : ℝ) < 2 := by linarith
        exact ⟨Nat.lt_one_iff.mp (by exact_mod_cast h2),
          Nat.lt_succ_iff.mp (by exact_mod_cast h4')⟩
      have hle := Finset.card_le_card hsub
      have hb3 : B3.card = 3 := by decide
      omega
    · push Not at hp1
      by_cases hp2 : p < 1
      · classical
        ext x
        simp only [closedBall, B4, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          exact (weightedDist_f4_lt_one_iff x (fun _ => false)).mp (lt_of_le_of_lt hx hp2)
        · rintro ⟨h1, h4'⟩
          rw [weightedDist_f4_le_iff]
          have h2 : prefixHamming x (fun _ => false) 2 ≤ 1 :=
            le_trans (prefixHamming_mono x _ (by decide)) h4'
          have h3 : prefixHamming x (fun _ => false) 3 ≤ 1 :=
            le_trans (prefixHamming_mono x _ (by decide)) h4'
          refine ⟨by simp [h1]; linarith, ?_, ?_, ?_⟩
          · have : (prefixHamming x (fun _ => false) 2 : ℝ) ≤ 1 := by exact_mod_cast h2
            linarith
          · have : (prefixHamming x (fun _ => false) 3 : ℝ) ≤ 1 := by exact_mod_cast h3
            linarith
          · have : (prefixHamming x (fun _ => false) 4 : ℝ) ≤ 1 := by exact_mod_cast h4'
            linarith
      · push Not at hp2
        have hsub : B8 ⊆ closedBall 4 f4 (fun _ => false) p := by
          classical
          intro x hx
          simp only [B8, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [closedBall, Finset.mem_filter, Finset.mem_univ, true_and]
          exact le_trans ((weightedDist_f4_le_one_iff x (fun _ => false)).mpr hx) hp2
        have hle := Finset.card_le_card hsub
        have hb8 : B8.card = 8 := by decide
        omega
  have hbound_ball : (rBoundary 4 f4 1 (closedBall 4 f4 x₀ p)).card = 10 := by
    rw [closedBall_xor, rBoundary_map_xor, Finset.card_map, hball_eq, rBoundary_eq_rBound1]
    decide
  have hA_card : A_good.card = 4 := by decide
  have hbound_A : (rBoundary 4 f4 1 A_good).card = 8 := by
    rw [rBoundary_eq_rBound1]
    decide
  have hle := hmin A_good hA_card
  omega

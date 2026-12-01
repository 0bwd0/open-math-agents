import OMAReductions.R_Erdos951_erdos_951_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R2_H2_R1.H1 := by
  intro a P F hmono hrat
  obtain ⟨Y0, hY0⟩ := Filter.eventually_atTop.mp hrat
  refine Filter.eventually_atTop.mpr ⟨max (Y0 : ℝ) 0, ?_⟩
  intro x hx hEx
  have hx0 : (0 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hxY : (Y0 : ℝ) ≤ x := (le_max_left _ _).trans hx
  by_cases hexj : ∃ j, x < a j
  · set j := Nat.find hexj with hjdef
    have hj : x < a j := Nat.find_spec hexj
    have hmin : ∀ i, i < j → a i ≤ x :=
      fun i hi => le_of_not_gt (Nat.find_min hexj hi)
    have hlt : x < min (a j) ((⌊x⌋₊ : ℝ) + 1) :=
      lt_min hj (Nat.lt_floor_add_one x)
    obtain ⟨y, hxy, hym⟩ := exists_rat_btwn hlt
    have hyaj : (y : ℝ) < a j := hym.trans_le (min_le_left _ _)
    have hyfloor1 : (y : ℝ) < (⌊x⌋₊ : ℝ) + 1 := hym.trans_le (min_le_right _ _)
    have hy0 : (0 : ℝ) ≤ (y : ℝ) := hx0.trans hxy.le
    have hfloor : ⌊(y : ℝ)⌋₊ = ⌊x⌋₊ :=
      (Nat.floor_eq_iff hy0).mpr ⟨(Nat.floor_le hx0).trans hxy.le, hyfloor1⟩
    have hyY : Y0 ≤ y := by
      have hcast : (Y0 : ℝ) < (y : ℝ) := hxY.trans_lt hxy
      exact_mod_cast hcast.le
    have hset : {i : ℕ | a i ≤ x} = {i : ℕ | a i ≤ (y : ℝ)} := by
      ext i
      show a i ≤ x ↔ a i ≤ (y : ℝ)
      constructor
      · intro hi
        exact hi.trans hxy.le
      · intro hi
        by_cases hij : i < j
        · exact hmin i hij
        · have hji : j ≤ i := by omega
          have hle : a j ≤ a i := hmono.monotone hji
          exfalso
          linarith
    have hExy : ∃ i, a i ≤ (y : ℝ) ∧ P ⌊(y : ℝ)⌋₊ i := by
      obtain ⟨i, hi, hPi⟩ := hEx
      refine ⟨i, hi.trans hxy.le, ?_⟩
      rw [hfloor]
      exact hPi
    have hres := hY0 y hyY hExy
    rw [hset, ← hfloor]
    exact hres
  · have hall : ∀ j, a j ≤ x :=
      fun j => le_of_not_gt (fun h => hexj ⟨j, h⟩)
    have hset : {i : ℕ | a i ≤ x} = Set.univ := by
      ext i
      simp [hall i]
    rw [hset, Set.Infinite.ncard Set.infinite_univ]
    exact Nat.zero_le _

import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R1
-- Credit: @Oceanswave

/-!
For each `z : X`, set `U z = {e ∈ W | ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z}`.
Injectivity of `(e.1, e.2.2)` on `W` implies that each `x : X` sees exactly `d x` values of `z`,
where `d x` is the fiber size of `e.1 = x`. Double counting yields
`∑ z : X, (U z).card = ∑ x : X, d x ^ 2`, and Cauchy-Schwarz plus averaging over `z : X`
produces `z` with `W.card ^ 2 ≤ (U z).card * (Fintype.card X) ^ 2`.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R1.H2 := by
  classical
  intro X _ _ W hinj
  let U : X → Finset (X × X × X) := fun z =>
    W.filter (fun e => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z)
  let Wx : X → Finset (X × X × X) := fun x => W.filter (fun e => e.1 = x)
  let d : X → ℕ := fun x => (Wx x).card
  have hsum_d : ∑ x : X, d x = W.card :=
    (Finset.card_eq_sum_card_fiberwise (f := fun e : X × X × X => e.1) (s := W)
      (t := (Finset.univ : Finset X)) (fun _ _ => Finset.mem_univ _)).symm
  have hcount : ∀ x : X,
      ((Finset.univ : Finset X).filter (fun z => ∃ p ∈ W, p.1 = x ∧ p.2.2 = z)).card = d x := by
    intro x
    have heq : (Finset.univ : Finset X).filter (fun z => ∃ p ∈ W, p.1 = x ∧ p.2.2 = z) =
        (Wx x).image (fun p => p.2.2) := by
      ext z
      simp only [Wx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨p, hpW, hp1, hp2⟩
        exact ⟨p, ⟨hpW, hp1⟩, hp2⟩
      · rintro ⟨p, ⟨hpW, hp1⟩, hp2⟩
        exact ⟨p, hpW, hp1, hp2⟩
    have hinj_x : Set.InjOn (fun p : X × X × X => p.2.2) (Wx x : Set (X × X × X)) := by
      intro p₁ hp₁ p₂ hp₂ h22
      have h1 := Finset.mem_filter.mp hp₁
      have h2 := Finset.mem_filter.mp hp₂
      exact hinj h1.1 h2.1 (Prod.ext (h1.2.trans h2.2.symm) h22)
    rw [heq, Finset.card_image_of_injOn hinj_x]
  have hdouble : ∑ z : X, (U z).card = ∑ x : X, d x ^ 2 := by
    calc
      ∑ z : X, (U z).card
        = ∑ z : X, ∑ e ∈ W, if (∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z) then 1 else 0 := by
            simp_rw [U, Finset.card_filter]
      _ = ∑ e ∈ W, ∑ z : X, if (∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z) then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ e ∈ W,
            ((Finset.univ : Finset X).filter (fun z => ∃ p ∈ W, p.1 = e.1 ∧ p.2.2 = z)).card :=
            Finset.sum_congr rfl (fun e _ => (Finset.card_filter _ _).symm)
      _ = ∑ e ∈ W, d e.1 :=
            Finset.sum_congr rfl (fun e _ => hcount e.1)
      _ = ∑ x : X, ∑ e ∈ W.filter (fun e => e.1 = x), d e.1 :=
            (Finset.sum_fiberwise_of_maps_to (s := W) (t := (Finset.univ : Finset X))
              (g := fun e : X × X × X => e.1) (fun _ _ => Finset.mem_univ _)
              (fun e => d e.1)).symm
      _ = ∑ x : X, d x ^ 2 := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            calc
              ∑ e ∈ W.filter (fun e => e.1 = x), d e.1
                = ∑ _e ∈ W.filter (fun e => e.1 = x), d x :=
                    Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2])
              _ = d x * d x := by rw [Finset.sum_const, smul_eq_mul]
              _ = d x ^ 2 := (sq (d x)).symm
  have hcs : W.card ^ 2 ≤ Fintype.card X * ∑ x : X, d x ^ 2 := by
    rw [← hsum_d, ← Finset.card_univ]
    exact sq_sum_le_card_mul_sum_sq
  obtain ⟨z, _, hzmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset X) (fun z => (U z).card) Finset.univ_nonempty
  have hsum_le : ∑ z' : X, (U z').card ≤ Fintype.card X * (U z).card := by
    calc
      ∑ z' : X, (U z').card ≤ ∑ _z' : X, (U z).card :=
        Finset.sum_le_sum (fun z' _ => hzmax z' (Finset.mem_univ z'))
      _ = Fintype.card X * (U z).card := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine ⟨z, U z, Finset.filter_subset _ _, ?_, fun e he => (Finset.mem_filter.mp he).2⟩
  calc
    W.card ^ 2 ≤ Fintype.card X * ∑ x : X, d x ^ 2 := hcs
    _ = Fintype.card X * ∑ z' : X, (U z').card := by rw [hdouble]
    _ ≤ Fintype.card X * (Fintype.card X * (U z).card) := Nat.mul_le_mul_left _ hsum_le
    _ = (U z).card * Fintype.card X ^ 2 := by ring

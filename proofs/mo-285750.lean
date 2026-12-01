import OMAStatements.S_mo_285750
import Mathlib

open OMA.S_mo_285750

private lemma top_iff_le_two (n : ℕ) :
    (∃ A B : Finset (Fin n), IsIndicatorPartition ⊤ A B) ↔ n ≤ 2 := by
  constructor
  · rintro ⟨A, B, hdisj, hunion, hsign⟩
    by_contra hgt
    have hn : 3 ≤ n := by omega
    have hcard : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    have h2 : 1 < A.card ∨ 1 < B.card := by omega
    rcases h2 with hA | hB
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hA
      have h := hsign (Equiv.swap x y) (Subgroup.mem_top _)
      have himg : A.image (Equiv.swap x y) ∩ B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [Finset.mem_inter, Finset.mem_image] at hz
        rcases hz with ⟨⟨w, hw, rfl⟩, hzB⟩
        have hw' : Equiv.swap x y w ∈ A := by
          by_cases hwx : w = x
          · subst hwx; simpa using hy
          · by_cases hwy : w = y
            · subst hwy; simpa using hx
            · rwa [Equiv.swap_apply_of_ne_of_ne hwx hwy]
        exact Finset.disjoint_left.mp hdisj hw' hzB
      rw [himg, Finset.card_empty, pow_zero, Equiv.Perm.sign_swap hxy] at h
      exact absurd h (by decide)
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hB
      have h := hsign (Equiv.swap x y) (Subgroup.mem_top _)
      have himg : A.image (Equiv.swap x y) ∩ B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [Finset.mem_inter, Finset.mem_image] at hz
        rcases hz with ⟨⟨w, hw, rfl⟩, hzB⟩
        have hwx : w ≠ x := fun h' => Finset.disjoint_left.mp hdisj (h' ▸ hw) hx
        have hwy : w ≠ y := fun h' => Finset.disjoint_left.mp hdisj (h' ▸ hw) hy
        rw [Equiv.swap_apply_of_ne_of_ne hwx hwy] at hzB
        exact Finset.disjoint_left.mp hdisj hw hzB
      rw [himg, Finset.card_empty, pow_zero, Equiv.Perm.sign_swap hxy] at h
      exact absurd h (by decide)
  · intro hn
    interval_cases n
    · refine ⟨∅, ∅, Finset.disjoint_empty_left _, ?_, ?_⟩
      · simp
      · intro σ _
        have hσ : σ = 1 := Subsingleton.elim σ 1
        simp [hσ]
    · refine ⟨∅, Finset.univ, Finset.disjoint_empty_left _, by simp, ?_⟩
      intro σ _
      have hσ : σ = 1 := Subsingleton.elim σ 1
      simp [hσ]
    · refine ⟨{0}, {1}, by decide, by decide, ?_⟩
      intro σ _
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by
        generalize σ 0 = y; fin_cases y <;> simp
      have h1 : σ 1 = 0 ∨ σ 1 = 1 := by
        generalize σ 1 = y; fin_cases y <;> simp
      rcases h0 with h0 | h0
      · have h1' : σ 1 = 1 := h1.resolve_left fun h10 =>
          absurd (σ.injective (h10.trans h0.symm)) (by decide)
        have hσ : σ = 1 := by
          ext x; fin_cases x
          · exact congrArg Fin.val h0
          · exact congrArg Fin.val h1'
        subst hσ
        decide
      · have h1' : σ 1 = 0 := h1.resolve_right fun h11 =>
          absurd (σ.injective (h11.trans h0.symm)) (by decide)
        have hσ : σ = Equiv.swap (0 : Fin 2) 1 := by
          ext x; fin_cases x
          · simpa using congrArg Fin.val h0
          · simpa using congrArg Fin.val h1'
        subst hσ
        rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
        decide

private lemma centralizer_indicator {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (τ : Equiv.Perm (Fin n)) (hτ2 : τ * τ = 1) (hτfp : ∀ x, τ x ≠ x)
    (hcomm : ∀ σ ∈ G, σ * τ = τ * σ) :
    ∃ A B : Finset (Fin n), IsIndicatorPartition G A B := by
  have hτ_inv : ∀ x, τ (τ x) = x := fun x => by
    have := Equiv.Perm.ext_iff.mp hτ2 x
    simpa [Equiv.Perm.mul_apply] using this
  let A : Finset (Fin n) := Finset.univ.filter (fun x => x < τ x)
  let B : Finset (Fin n) := Finset.univ.filter (fun x => τ x < x)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    exact lt_asymm hxA hxB
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hτfp x).symm
  have hmemB : ∀ x, x ∈ B ↔ x ∉ A := by
    intro x
    constructor
    · intro hxB hxA
      exact Finset.disjoint_left.mp hdisj hxA hxB
    · intro hxA
      have hx : x ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ x
      exact (Finset.mem_union.mp hx).resolve_left hxA
  have hτA : ∀ x, τ x ∈ A ↔ x ∉ A := by
    intro x
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hτ_inv x]
    constructor
    · intro h1 h2; exact lt_asymm h1 h2
    · intro h1
      exact (lt_or_gt_of_ne (hτfp x)).resolve_right h1
  refine ⟨A, B, hdisj, hunion, ?_⟩
  intro σ hσG
  have hσ_comm : ∀ x, σ (τ x) = τ (σ x) := fun x => by
    have := Equiv.Perm.ext_iff.mp (hcomm σ hσG) x
    simpa [Equiv.Perm.mul_apply] using this
  let P : Fin n → Prop := fun x => (σ x ∈ A ↔ x ∈ A)
  let _ : DecidablePred P := fun x => inferInstanceAs (Decidable (σ x ∈ A ↔ x ∈ A))
  have hPτ : ∀ x, P (τ x) ↔ P x := by
    intro x
    simp only [P, hσ_comm x, hτA]
    tauto
  let φ : Equiv.Perm (Fin n) :=
    { toFun := fun x => if P x then x else τ x
      invFun := fun x => if P x then x else τ x
      left_inv := fun x => by
        by_cases hx : P x
        · simp [hx]
        · have hτx : ¬ P (τ x) := mt (hPτ x).mp hx
          simp [hx, hτx, hτ_inv x]
      right_inv := fun x => by
        by_cases hx : P x
        · simp [hx]
        · have hτx : ¬ P (τ x) := mt (hPτ x).mp hx
          simp [hx, hτx, hτ_inv x] }
  have hφ2 : φ ^ 2 = 1 := by
    rw [sq]
    ext x
    exact congrArg Fin.val (φ.left_inv x)
  have hφ_fp : ∀ x, x ∈ Function.fixedPoints φ ↔ P x := by
    intro x
    simp only [Function.mem_fixedPoints_iff, φ, Equiv.coe_fn_mk]
    by_cases hx : P x
    · simp [hx]
    · simp [hx, hτfp x]
  have hφ_sign : Equiv.Perm.sign φ = (-1 : ℤˣ) ^ (A.image σ ∩ B).card := by
    rw [Equiv.Perm.sign_of_pow_two_eq_one hφ2]
    congr 1
    have hfp_card : Fintype.card (Function.fixedPoints φ) = (Finset.univ.filter P).card := by
      rw [← Set.toFinset_card]
      congr 1
      ext x
      simp [hφ_fp]
    have hcompl : Fintype.card (Fin n) - Fintype.card (Function.fixedPoints φ) =
        (Finset.univ.filter (fun x => ¬ P x)).card := by
      rw [hfp_card, ← Finset.card_univ]
      have hadd : (Finset.univ.filter P).card + (Finset.univ.filter (fun x => ¬ P x)).card =
          (Finset.univ : Finset (Fin n)).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1
        ext x
        simp [em]
      omega
    rw [hcompl]
    let S₁ : Finset (Fin n) := A.filter (fun x => σ x ∈ B)
    let S₂ : Finset (Fin n) := B.filter (fun x => σ x ∈ A)
    have hS_union : Finset.univ.filter (fun x => ¬ P x) = S₁ ∪ S₂ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂, P, hmemB]
      tauto
    have hS_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1
    have hS2_eq : S₂ = S₁.image τ := by
      ext x
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_image, hmemB]
      constructor
      · rintro ⟨hxA, hσxA⟩
        refine ⟨τ x, ⟨(hτA x).mpr hxA, ?_⟩, hτ_inv x⟩
        rw [hσ_comm x, hτA]
        exact not_not.mpr hσxA
      · rintro ⟨y, ⟨hyA, hσyA⟩, rfl⟩
        refine ⟨(hτA y).not.mpr (not_not.mpr hyA), ?_⟩
        rw [hσ_comm y, hτA]
        exact hσyA
    have hS1_eq : S₁.image σ = A.image σ ∩ B := by
      ext y
      simp only [S₁, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨x, ⟨hxA, hσxB⟩, rfl⟩
        exact ⟨⟨x, hxA, rfl⟩, hσxB⟩
      · rintro ⟨⟨x, hxA, rfl⟩, hσxB⟩
        exact ⟨x, ⟨hxA, hσxB⟩, rfl⟩
    have hcard_notP : (Finset.univ.filter (fun x => ¬ P x)).card = 2 * (A.image σ ∩ B).card := by
      rw [hS_union, Finset.card_union_of_disjoint hS_disj, hS2_eq,
        Finset.card_image_of_injective _ τ.injective, ← hS1_eq,
        Finset.card_image_of_injective _ σ.injective, two_mul]
    rw [hcard_notP]
    omega
  let ψ : Equiv.Perm (Fin n) := σ * φ
  have hφ_comm : ∀ x, φ (τ x) = τ (φ x) := by
    intro x
    simp only [φ, Equiv.coe_fn_mk]
    by_cases hx : P x
    · have hτx : P (τ x) := (hPτ x).mpr hx
      simp [hx, hτx]
    · have hτx : ¬ P (τ x) := mt (hPτ x).mp hx
      simp [hx, hτx, hτ_inv x]
  have hψ_comm : ∀ x, ψ (τ x) = τ (ψ x) := fun x => by
    simp only [ψ, Equiv.Perm.mul_apply, hφ_comm x, hσ_comm]
  have hψA : ∀ x, ψ x ∈ A ↔ x ∈ A := by
    intro x
    simp only [ψ, Equiv.Perm.mul_apply, φ, Equiv.coe_fn_mk]
    by_cases hx : P x
    · simp only [hx, ↓reduceIte]
      exact hx
    · simp only [hx, ↓reduceIte, hσ_comm x, hτA]
      simp only [P] at hx
      tauto
  have hψ_invA : ∀ x, ψ⁻¹ x ∈ A ↔ x ∈ A := by
    intro x
    have := hψA (ψ⁻¹ x)
    simpa using this.symm
  let e : {x : Fin n // x ∈ A} ⊕ {x : Fin n // x ∈ A} ≃ Fin n :=
    { toFun := fun s => match s with
        | Sum.inl a => a.1
        | Sum.inr a => τ a.1
      invFun := fun x =>
        if hx : x ∈ A then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨τ x, (hτA x).mpr hx⟩
      left_inv := fun s => by
        cases s with
        | inl a => simp [a.2]
        | inr a =>
          have hna : τ a.1 ∉ A := by
            rw [hτA]
            exact not_not.mpr a.2
          simp [hna, hτ_inv a.1]
      right_inv := fun x => by
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx, hτ_inv x] }
  let ψA : Equiv.Perm {x : Fin n // x ∈ A} :=
    { toFun := fun a => ⟨ψ a.1, (hψA a.1).mpr a.2⟩
      invFun := fun a => ⟨ψ⁻¹ a.1, (hψ_invA a.1).mpr a.2⟩
      left_inv := fun a => Subtype.ext (ψ.left_inv a.1)
      right_inv := fun a => Subtype.ext (ψ.right_inv a.1) }
  have hψ_eq : e.permCongr (Equiv.Perm.sumCongr ψA ψA) = ψ := by
    ext x
    simp only [Equiv.permCongr_apply, Equiv.Perm.sumCongr, Equiv.sumCongr_apply, e, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk]
    by_cases hx : x ∈ A
    · simp [hx, ψA]
    · simp [hx, ψA, hψ_comm x, hτ_inv (ψ x)]
  have hψ_sign : Equiv.Perm.sign ψ = 1 := by
    rw [← hψ_eq, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Int.units_mul_self]
  have hmul : Equiv.Perm.sign σ * Equiv.Perm.sign φ = 1 := by
    rw [← map_mul, hψ_sign]
  have hσ_eq : Equiv.Perm.sign σ = Equiv.Perm.sign φ := by
    calc Equiv.Perm.sign σ
        = Equiv.Perm.sign σ * (Equiv.Perm.sign φ * Equiv.Perm.sign φ) := by
            rw [Int.units_mul_self, mul_one]
      _ = (Equiv.Perm.sign σ * Equiv.Perm.sign φ) * Equiv.Perm.sign φ := by rw [mul_assoc]
      _ = Equiv.Perm.sign φ := by rw [hmul, one_mul]
  rw [hσ_eq, hφ_sign]

theorem OMA.solution : type_of% @OMA.S_mo_285750.main := by
  exact ⟨top_iff_le_two, fun _ G τ hτ2 hτfp hcomm => centralizer_indicator G τ hτ2 hτfp hcomm⟩

import OMAStatements.S_mo_291273
import Mathlib

open OMA.S_mo_291273

private lemma l2Inner_nonneg {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) (f : Fin n → ℝ) :
    0 ≤ l2Inner π f f := by
  unfold l2Inner
  apply Finset.sum_nonneg
  intro x _
  have hx := hπ x
  nlinarith [sq_nonneg (f x)]

private lemma l2Inner_pos_of_ne_zero {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i)
    {f : Fin n → ℝ} (hf : f ≠ 0) : 0 < l2Inner π f f := by
  have hne : ∃ x, f x ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  rcases hne with ⟨x₀, hx₀⟩
  unfold l2Inner
  have hterm : 0 < π x₀ * f x₀ * f x₀ := by
    have h1 : 0 < f x₀ * f x₀ := mul_self_pos.mpr hx₀
    have h2 := hπ x₀
    nlinarith
  have hle : π x₀ * f x₀ * f x₀ ≤ ∑ x : Fin n, π x * f x * f x :=
    Finset.single_le_sum (f := fun x => π x * f x * f x)
      (fun x _ => by have hx := hπ x; nlinarith [sq_nonneg (f x)])
      (Finset.mem_univ x₀)
  linarith

private lemma l2Inner_timeReversal_right {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) {π : Fin n → ℝ}
    (hπ : ∀ i, 0 < π i) (f g : Fin n → ℝ) :
    l2Inner π f ((timeReversal P π).mulVec g) = l2Inner π (P.mulVec f) g := by
  unfold l2Inner timeReversal Matrix.mulVec dotProduct
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  have hx : π x ≠ 0 := (hπ x).ne'
  field_simp [hx]

private lemma l2Inner_timeReversal_pow_right {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) {π : Fin n → ℝ}
    (hπ : ∀ i, 0 < π i) (k : ℕ) (f g : Fin n → ℝ) :
    l2Inner π f (((timeReversal P π) ^ k).mulVec g) = l2Inner π ((P ^ k).mulVec f) g := by
  induction k generalizing f g with
  | zero =>
    simp [pow_zero]
  | succ k ih =>
    rw [pow_succ', pow_succ, ← Matrix.mulVec_mulVec, l2Inner_timeReversal_right P hπ,
      ih, Matrix.mulVec_mulVec]

private lemma l2Inner_mulVec_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hP_nonneg : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i, ∑ j, P i j = 1)
    (hπ : ∀ i, 0 < π i) (hstat : ∀ j, ∑ i, π i * P i j = π j) (f : Fin n → ℝ) :
    l2Inner π (P.mulVec f) (P.mulVec f) ≤ l2Inner π f f := by
  unfold l2Inner Matrix.mulVec dotProduct
  have hstep : ∀ x : Fin n,
      π x * (∑ y, P x y * f y) * (∑ y, P x y * f y) ≤
      π x * ∑ y, P x y * f y ^ 2 := by
    intro x
    have hcs : (∑ y : Fin n, P x y * f y) ^ 2 ≤
        (∑ y : Fin n, P x y) * ∑ y : Fin n, P x y * f y ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      · intro y _; exact hP_nonneg x y
      · intro y _; exact mul_nonneg (hP_nonneg x y) (sq_nonneg (f y))
      · intro y _; exact le_of_eq (by ring)
    rw [hP_row x, one_mul] at hcs
    have hπx : 0 ≤ π x := (hπ x).le
    calc
      π x * (∑ y, P x y * f y) * (∑ y, P x y * f y)
          = π x * (∑ y, P x y * f y) ^ 2 := by ring
      _ ≤ π x * ∑ y, P x y * f y ^ 2 := mul_le_mul_of_nonneg_left hcs hπx
  calc
    ∑ x : Fin n, π x * (∑ y, P x y * f y) * (∑ y, P x y * f y)
        ≤ ∑ x : Fin n, π x * ∑ y, P x y * f y ^ 2 := Finset.sum_le_sum fun x _ => hstep x
    _ = ∑ x : Fin n, ∑ y : Fin n, π x * P x y * f y ^ 2 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
    _ = ∑ y : Fin n, ∑ x : Fin n, π x * P x y * f y ^ 2 := Finset.sum_comm
    _ = ∑ y : Fin n, (∑ x : Fin n, π x * P x y) * f y ^ 2 := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_mul]
    _ = ∑ y : Fin n, π y * f y * f y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [hstat y]
        ring

private lemma l2Inner_pow_mulVec_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hP_nonneg : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i, ∑ j, P i j = 1)
    (hπ : ∀ i, 0 < π i) (hstat : ∀ j, ∑ i, π i * P i j = π j) (k : ℕ) (f : Fin n → ℝ) :
    l2Inner π ((P ^ k).mulVec f) ((P ^ k).mulVec f) ≤ l2Inner π f f := by
  induction k generalizing f with
  | zero =>
    simp [pow_zero]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (l2Inner_mulVec_le hP_nonneg hP_row hπ hstat _).trans (ih f)

private lemma exists_orth_ne_zero {n : ℕ} (hn : 2 ≤ n) {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i) :
    ∃ f : Fin n → ℝ, (∑ x, π x * f x = 0) ∧ f ≠ 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let f : Fin n → ℝ := fun x => if x = i₀ then π i₁ else if x = i₁ then -π i₀ else 0
  refine ⟨f, ?_, ?_⟩
  · have hsum : ∑ x : Fin n, π x * f x =
        ∑ x ∈ ({i₀, i₁} : Finset (Fin n)), π x * f x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [f, hx.1, hx.2]
    rw [hsum, Finset.sum_pair hne]
    simp [f, hne.symm]
    ring
  · intro hf
    have h0 := congrFun hf i₀
    simp [f] at h0
    exact (hπ i₁).ne' h0

private lemma spectralGap_mem_Icc {n : ℕ} (hn : 2 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    {π : Fin n → ℝ} (hP_nonneg : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i, ∑ j, P i j = 1)
    (hπ : ∀ i, 0 < π i) (hstat : ∀ j, ∑ i, π i * P i j = π j) (k : ℕ) :
    0 ≤ spectralGap ((timeReversal P π) ^ k * P ^ k) π ∧
    spectralGap ((timeReversal P π) ^ k * P ^ k) π ≤ 1 := by
  set Q := (timeReversal P π) ^ k * P ^ k
  set S : Set ℝ := { r : ℝ | ∃ f : Fin n → ℝ,
    (∑ x, π x * f x = 0) ∧ f ≠ 0 ∧ r = l2Inner π f (Q.mulVec f) / l2Inner π f f }
  have hmem_bounds : ∀ r ∈ S, 0 ≤ r ∧ r ≤ 1 := by
    rintro r ⟨f, _, hf, rfl⟩
    have hden : 0 < l2Inner π f f := l2Inner_pos_of_ne_zero hπ hf
    have hnum_eq : l2Inner π f (Q.mulVec f) =
        l2Inner π ((P ^ k).mulVec f) ((P ^ k).mulVec f) := by
      dsimp only [Q]
      rw [← Matrix.mulVec_mulVec, l2Inner_timeReversal_pow_right P hπ]
    rw [hnum_eq]
    constructor
    · exact div_nonneg (l2Inner_nonneg hπ _) hden.le
    · exact (div_le_one hden).mpr (l2Inner_pow_mulVec_le hP_nonneg hP_row hπ hstat k f)
  rcases exists_orth_ne_zero hn hπ with ⟨f₀, hf₀_orth, hf₀_ne⟩
  have hS_ne : S.Nonempty := ⟨l2Inner π f₀ (Q.mulVec f₀) / l2Inner π f₀ f₀, f₀, hf₀_orth, hf₀_ne, rfl⟩
  have hS_bdd : BddAbove S := ⟨1, fun r hr => (hmem_bounds r hr).2⟩
  have hsup_le : sSup S ≤ 1 := csSup_le hS_ne (fun r hr => (hmem_bounds r hr).2)
  have hsup_nonneg : 0 ≤ sSup S := by
    rcases hS_ne with ⟨r₀, hr₀⟩
    exact (hmem_bounds r₀ hr₀).1.trans (le_csSup hS_bdd hr₀)
  unfold spectralGap
  change 0 ≤ 1 - sSup S ∧ 1 - sSup S ≤ 1
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_291273.main := by
  intro n hn P π hP_nonneg hP_row hπ _hπ_sum hstat
  have hgap : ∀ k : ℕ,
      0 ≤ spectralGap ((timeReversal P π) ^ k * P ^ k) π ∧
      spectralGap ((timeReversal P π) ^ k * P ^ k) π ≤ 1 :=
    fun k => spectralGap_mem_Icc hn hP_nonneg hP_row hπ hstat k
  have hbdd : BddAbove (Set.range fun k : ℕ+ =>
      spectralGap ((timeReversal P π) ^ (k : ℕ) * P ^ (k : ℕ)) π / ((k : ℕ) : ℝ)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk1 : (1 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
    have hk_pos : (0 : ℝ) < ((k : ℕ) : ℝ) := by linarith
    exact (div_le_one hk_pos).mpr ((hgap k).2.trans hk1)
  have hbounds : ∀ K : ℕ+,
      truncatedPseudoSpectralGap P π K ≤ pseudoSpectralGap P π ∧
      pseudoSpectralGap P π ≤
        max (truncatedPseudoSpectralGap P π K) (1 / (((K : ℕ) : ℝ) + 1)) := by
    intro K
    constructor
    · unfold truncatedPseudoSpectralGap pseudoSpectralGap
      apply Finset.sup'_le
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact le_ciSup hbdd ⟨k, hk1⟩
    · unfold pseudoSpectralGap
      apply ciSup_le
      intro k
      by_cases hk : (k : ℕ) ≤ (K : ℕ)
      · have hmem : (k : ℕ) ∈ Finset.Icc (1 : ℕ) (K : ℕ) := Finset.mem_Icc.mpr ⟨k.pos, hk⟩
        have hle : spectralGap ((timeReversal P π) ^ (k : ℕ) * P ^ (k : ℕ)) π / ((k : ℕ) : ℝ) ≤
            truncatedPseudoSpectralGap P π K :=
          Finset.le_sup' (f := fun m : ℕ =>
            spectralGap ((timeReversal P π) ^ m * P ^ m) π / (m : ℝ)) hmem
        exact hle.trans (le_max_left _ _)
      · have hk_gt : (K : ℕ) + 1 ≤ (k : ℕ) := by omega
        have hk_gt_real : ((K : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hk_gt
        have hK_pos : (0 : ℝ) < ((K : ℕ) : ℝ) + 1 := by positivity
        have hk_pos : (0 : ℝ) < ((k : ℕ) : ℝ) := by positivity
        have h1 : spectralGap ((timeReversal P π) ^ (k : ℕ) * P ^ (k : ℕ)) π / ((k : ℕ) : ℝ) ≤
            1 / ((k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hgap k).2 hk_pos.le
        have h2 : 1 / ((k : ℕ) : ℝ) ≤ 1 / (((K : ℕ) : ℝ) + 1) :=
          one_div_le_one_div_of_le hK_pos hk_gt_real
        exact (h1.trans h2).trans (le_max_right _ _)
  refine ⟨hbounds, ?_⟩
  intro ε _hε K hK
  have hL_nonneg : 0 ≤ truncatedPseudoSpectralGap P π K := by
    have hmem : (1 : ℕ) ∈ Finset.Icc (1 : ℕ) (K : ℕ) := Finset.mem_Icc.mpr ⟨le_rfl, K.pos⟩
    have h1 : (0 : ℝ) ≤ spectralGap ((timeReversal P π) ^ (1 : ℕ) * P ^ (1 : ℕ)) π / ((1 : ℕ) : ℝ) := by
      simpa using (hgap 1).1
    exact h1.trans (Finset.le_sup' (f := fun m : ℕ =>
      spectralGap ((timeReversal P π) ^ m * P ^ m) π / (m : ℝ)) hmem)
  have ⟨hlow, hhigh⟩ := hbounds K
  rw [abs_of_nonneg (by linarith)]
  rcases max_cases (truncatedPseudoSpectralGap P π K) (1 / (((K : ℕ) : ℝ) + 1)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax] at hhigh
    linarith
  · rw [hmax] at hhigh
    linarith

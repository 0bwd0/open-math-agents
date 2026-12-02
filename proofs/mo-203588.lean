import OMAStatements.S_mo_203588
import Mathlib

theorem OMA.dual_rep_aux {κ : Type} [Fintype κ] [DecidableEq κ]
    (f : StrongDual ℝ ((κ → ℝ) × (κ → ℝ))) (x y : κ → ℝ) :
    f (x, y) = ∑ i, x i * f (Pi.single i 1, 0) + ∑ i, y i * f (0, Pi.single i 1) := by
  have e : (x, y) = ∑ i, x i • ((Pi.single i 1 : κ → ℝ), (0 : κ → ℝ)) +
      ∑ i, y i • ((0 : κ → ℝ), (Pi.single i 1 : κ → ℝ)) := by
    ext j
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_add, map_sum, map_sum]
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul]

theorem OMA.farkas_aux {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (g h : ι → κ) (a b : κ → ℝ) :
    (∃ w : ι → ℝ, (∀ p, w p ∈ Set.Icc 0 1) ∧ (∑ p, w p) = 1 ∧
      (∀ i, (∑ p with g p = i, w p) = a i) ∧ (∀ i, (∑ p with h p = i, w p) = b i)) ↔
    ∀ (u v : κ → ℝ) (c : ℝ), (∀ p, u (g p) + v (h p) ≤ c) →
      (∑ i, u i * a i) + (∑ i, v i * b i) ≤ c := by
  let L : (ι → ℝ) →ₗ[ℝ] ((κ → ℝ) × (κ → ℝ)) :=
    { toFun := fun w => (fun i => ∑ p with g p = i, w p, fun i => ∑ p with h p = i, w p)
      map_add' := by
        intro w w'
        ext i <;> simp [Finset.sum_add_distrib]
      map_smul' := by
        intro r w
        ext i <;> simp [Finset.mul_sum] }
  have hL : ∀ w, L w = (fun i => ∑ p with g p = i, w p, fun i => ∑ p with h p = i, w p) :=
    fun w => rfl
  constructor
  · rintro ⟨w, hw, hsum, ha, hb⟩ u v c huv
    have e1 : ∑ i, u i * a i = ∑ p, w p * u (g p) := by
      simp_rw [← ha, Finset.mul_sum]
      rw [← Finset.sum_fiberwise Finset.univ g (fun p => w p * u (g p))]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun p hp => ?_))
      rw [(Finset.mem_filter.mp hp).2, mul_comm]
    have e2 : ∑ i, v i * b i = ∑ p, w p * v (h p) := by
      simp_rw [← hb, Finset.mul_sum]
      rw [← Finset.sum_fiberwise Finset.univ h (fun p => w p * v (h p))]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun p hp => ?_))
      rw [(Finset.mem_filter.mp hp).2, mul_comm]
    rw [e1, e2, ← Finset.sum_add_distrib]
    calc ∑ p, (w p * u (g p) + w p * v (h p)) ≤ ∑ p, w p * c := by
          apply Finset.sum_le_sum
          intro p _
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (huv p) (hw p).1
      _ = c := by rw [← Finset.sum_mul, hsum, one_mul]
  · intro hdual
    by_contra hne
    have hnot : (a, b) ∉ L '' stdSimplex ℝ ι := by
      rintro ⟨w, hw, hwab⟩
      apply hne
      rw [hL] at hwab
      refine ⟨w, fun p => ⟨hw.1 p, ?_⟩, hw.2, fun i => ?_, fun i => ?_⟩
      · rw [← hw.2]
        exact Finset.single_le_sum (fun q _ => hw.1 q) (Finset.mem_univ p)
      · exact congrFun (congrArg Prod.fst hwab) i
      · exact congrFun (congrArg Prod.snd hwab) i
    have hconv : Convex ℝ (L '' stdSimplex ℝ ι) := (convex_stdSimplex ℝ ι).linear_image L
    have hclosed : IsClosed (L '' stdSimplex ℝ ι) :=
      ((isCompact_stdSimplex ℝ ι).image (LinearMap.continuous_of_finiteDimensional L)).isClosed
    obtain ⟨f, s, hfs, hK⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
    have key := hdual (fun i => -f (Pi.single i 1, 0)) (fun i => -f (0, Pi.single i 1)) (-s) (by
      intro p
      have hp : (Pi.single p 1 : ι → ℝ) ∈ stdSimplex ℝ ι := by
        refine ⟨fun q => ?_, ?_⟩
        · by_cases hq : q = p
          · subst hq; simp
          · simp [Pi.single_apply, hq]
        · simp
      have := hK _ ⟨_, hp, rfl⟩
      have hLp : L (Pi.single p 1) = (Pi.single (g p) 1, Pi.single (h p) 1) := by
        rw [hL]
        ext i
        · dsimp only
          rw [Finset.sum_filter, Finset.sum_eq_single p]
          · by_cases hi : g p = i
            · subst hi; simp
            · simp [hi, Pi.single_apply, Ne.symm hi]
          · intro q _ hq; simp [Pi.single_apply, hq]
          · simp
        · dsimp only
          rw [Finset.sum_filter, Finset.sum_eq_single p]
          · by_cases hi : h p = i
            · subst hi; simp
            · simp [hi, Pi.single_apply, Ne.symm hi]
          · intro q _ hq; simp [Pi.single_apply, hq]
          · simp
      rw [hLp, OMA.dual_rep_aux] at this
      simp [Pi.single_apply] at this
      linarith)
    rw [OMA.dual_rep_aux] at hfs
    simp only [neg_mul, Finset.sum_neg_distrib] at key
    simp only [mul_comm (a _), mul_comm (b _)] at hfs
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_203588.main := by
  intro n a b
  exact OMA.farkas_aux _ _ a b


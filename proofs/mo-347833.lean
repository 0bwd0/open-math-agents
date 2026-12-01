import OMAStatements.S_mo_347833
import Mathlib

namespace OMA.SmallLip
private abbrev X := Set.Iic (1 : ℕ)
private def a : X := ⟨0, by decide⟩
private def b : X := ⟨1, by decide⟩
private theorem ab : a ≠ b := by decide
private theorem dab : dist a b = 1 := by change dist (0 : ℕ) 1 = 1; norm_num [Nat.dist_eq]
private def p (i x : X) : ℝ := if i = x then 1 else 0
private theorem total (x : X) : ∑ᶠ i, p i x = 1 := by simp [p, finsum_eq_sum_of_fintype]
private noncomputable def F : PartitionOfUnity X X where
  toFun i := ⟨p i, continuous_of_discreteTopology⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' := by intro i x; change 0 ≤ ite (i = x) (1 : ℝ) 0; split <;> norm_num
  sum_eq_one' := by intro x _; exact total x
  sum_le_one' := by intro x; exact (total x).le
private def U (i : X) : Set X := {i}
private theorem sub : F.IsSubordinate U := by
  intro i
  apply closure_minimal _ isClosed_singleton
  intro x hx
  change p i x ≠ 0 at hx
  by_contra h
  exact hx (if_neg (fun e => h (Set.mem_singleton_iff.mpr e.symm)))
private theorem lip (i : X) : LipschitzWith 1 (F i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have casesX (z : X) : z = a ∨ z = b := by
    have hz := z.property
    change z.val ≤ 1 at hz
    rcases (show z.val = 0 ∨ z.val = 1 by omega) with h|h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  change dist (p i x) (p i y) ≤ _
  rcases casesX i with rfl|rfl <;> rcases casesX x with rfl|rfl <;> rcases casesX y with rfl|rfl <;> norm_num [p, ab, Ne.symm ab, dab, dist_comm b a, Real.dist_eq]
end OMA.SmallLip

open OMA.SmallLip in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347833.main) := by
  intro h
  have opt : ∀ K : NNReal, LipschitzWith K (F a) → 1 ≤ K := by
    intro K hk
    have hh := hk.dist_le_mul a b
    change dist (p a a) (p a b) ≤ _ at hh
    simpa [p, ab, dab, Real.dist_eq] using hh
  have cover : (⋃ i, U i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.2 ⟨x, Set.mem_singleton x⟩
  obtain ⟨G, hs, hG⟩ := h X X U (fun _ => isOpen_discrete _) cover F 1 sub (by norm_num) lip ⟨a, opt⟩ 2 (by norm_num)
  have off (i x : X) (hne : x ≠ i) : G i x = 0 := by
    by_contra hn
    exact hne (hs i (subset_tsupport _ hn))
  have atA : G a a = 1 := by
    have s := G.sum_eq_one (Set.mem_univ a)
    rw [finsum_eq_sum_of_fintype, Finset.sum_eq_single a] at s
    · exact s
    · intro i _ hi; exact off i a hi.symm
    · simp
  have hh := (hG a).dist_le_mul a b
  norm_num [atA, off a b ab.symm, dab, Real.dist_eq] at hh

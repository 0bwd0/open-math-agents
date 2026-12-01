import OMAStatements.S_mo_462677
import Mathlib
open scoped ComplexOrder InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_462677.main := by
  classical
  intro G H _ _ _ _ _ φ
  constructor
  · intro h ι _ g v
    let S := Finset.univ.image g
    let w := fun s : G => ∑ i, if g i = s then v i else 0
    let f : G →₀ H := Finsupp.onFinset S w (by
      intro s hs
      by_contra hh
      apply hs
      apply Finset.sum_eq_zero
      intro i _
      have hn : g i ≠ s := fun he => hh (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
      simp [hn])
    have sub : f.support ⊆ S := by
      intro s hs
      by_contra hn
      have hz : f s = 0 := by
        change (∑ i, if g i = s then v i else 0) = 0
        apply Finset.sum_eq_zero
        intro i _
        have hh : g i ≠ s := fun he => hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
        simp [hh]
      exact Finsupp.mem_support_iff.mp hs hz
    let K := fun s t : G => inner ℂ (φ (star s * t) (f t)) (f s)
    have hp : 0 ≤ ∑ s ∈ S, ∑ t ∈ S, K s t := by
      calc
        0 ≤ ∑ s ∈ f.support, ∑ t ∈ f.support, K s t := h f
        _ = ∑ s ∈ f.support, ∑ t ∈ S, K s t := by
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_subset sub
          intro t _ ht
          simp [K, Finsupp.notMem_support_iff.mp ht]
        _ = _ := by
          apply Finset.sum_subset sub
          intro s _ hs
          simp [K, Finsupp.notMem_support_iff.mp hs]
    have hg (i : ι) : g i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have ex (s t : G) : K s t = ∑ i, ∑ j, if g i = s ∧ g j = t then inner ℂ (φ (star s * t) (v j)) (v i) else 0 := by
      change inner ℂ (φ _ (w t)) (w s) = _
      simp only [w, inner_sum, map_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp_all
    simp_rw [ex] at hp
    conv at hp => rhs; arg 2; ext s; rw [Finset.sum_comm (s := S)]; arg 2; ext i; rw [Finset.sum_comm (s := S)]
    rw [Finset.sum_comm (s := S)] at hp
    simpa [ite_and, Finset.sum_ite_irrel, hg] using hp
  · intro h f
    have hp := h (↥f.support) Subtype.val (fun i => f i.val)
    conv => rhs; rw [← Finset.sum_attach f.support]; arg 2; ext x; rw [← Finset.sum_attach f.support]
    simpa only [Finset.univ_eq_attach] using hp

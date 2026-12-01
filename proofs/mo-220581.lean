import OMAStatements.S_mo_220581
import Mathlib
open OMA.S_mo_220581 Finset
namespace VerProof
private def coord : Van 2 →ₗ[ℂ] (Mon 3 2 → ℂ) where
  toFun c a := c.val (redundant a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end VerProof
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_220581.main := by
  have ranks (d : ℕ) : Module.finrank ℂ (Van d) = Fintype.card (Mon 6 d) - imageCount d := by
    classical
    let S := (univ.image (@resExp d))
    let f : (Mon 6 d → ℂ) →ₗ[ℂ] (S → ℂ) := (LinearMap.funLeft ℂ ℂ Subtype.val).comp (restriction d)
    have ker : f.ker = Van d := by
      ext c
      constructor
      · intro h
        change restriction d c = 0
        funext b
        by_cases hb : b ∈ S
        · exact congrFun (LinearMap.mem_ker.mp h) ⟨b,hb⟩
        · have hh (a : Mon 6 d) : resExp a ≠ b := fun he => hb (he ▸ mem_image_of_mem _ (mem_univ a))
          simp [restriction, hh]
      · intro h
        change f c = 0
        funext b
        exact congrFun (LinearMap.mem_ker.mp h) b.val
    have sur : Function.Surjective f := by
      have pre (b : S) : ∃ a : Mon 6 d, resExp a = b.val := by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp b.property
        exact ⟨a,ha⟩
      choose g hg using pre
      let p (a : Mon 6 d) : S := ⟨resExp a,mem_image_of_mem _ (mem_univ a)⟩
      intro z
      refine ⟨fun a => if a = g (p a) then z (p a) else 0, ?_⟩
      funext b
      change (∑ a : Mon 6 d, if resExp a = b.val then (if a = g (p a) then z (p a) else 0) else 0) = z b
      rw [Finset.sum_eq_single (g b)]
      · have hp : p (g b) = b := Subtype.ext (hg b)
        simp [hg, hp]
      · intro a _ hn
        split_ifs with h h'
        · exact (hn (by simpa [show p a = b from Subtype.ext h] using h')).elim
        all_goals rfl
      · simp
    have eqn := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur, ker] at eqn
    simp [S, imageCount] at eqn ⊢
    omega
  have rank2 := ranks 2
  have n2 : Fintype.card (Mon 6 2) - imageCount 2 = 6 := by decide +kernel
  have n3 : Fintype.card (Mon 6 3) - imageCount 3 = 28 := by decide +kernel
  refine ⟨?_, (ranks 3).trans n3, ranks⟩
  have inj : Function.Injective VerProof.coord := by
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm ?_ bot_le
    intro c hc
    change c = 0
    apply Subtype.ext
    funext a
    have h (b : Mon 3 2) := congrFun (LinearMap.mem_ker.mp hc) b
    have same : ∀ a t : Mon 6 2, resExp t = resExp a → t = a ∨ (∃ b, redundant b = t) ∨ (∃ b, redundant b = a) := by decide +kernel
    by_cases ha : ∃ b, redundant b = a
    · obtain ⟨b,rfl⟩ := ha; exact h b
    · have he := congrFun (LinearMap.mem_ker.mp c.property) (resExp a)
      change (∑ t : Mon 6 2, if resExp t = resExp a then c.val t else 0) = 0 at he
      rw [Finset.sum_eq_single a] at he
      · simpa using he
      · intro t _ hta
        split_ifs with hh
        · obtain h' | ⟨b,rfl⟩ | h' := same a t hh
          · contradiction
          · exact h b
          · contradiction
        · rfl
      · simp
  have dim : Module.finrank ℂ (Van 2) = Module.finrank ℂ (Mon 3 2 → ℂ) := by
    rw [rank2,n2,Module.finrank_pi]
    decide +kernel
  exact ⟨LinearEquiv.ofBijective _ ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩,fun _ _ => rfl⟩

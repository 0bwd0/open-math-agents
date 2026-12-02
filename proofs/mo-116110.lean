import OMAStatements.S_mo_116110
import Mathlib

namespace OMA.P116110

open SimpleGraph OMA.S_mo_116110

theorem transfer {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hf : ∀ u v, u ≠ v → ¬ G.Adj u v → f u ≠ f v ∧ ¬ H.Adj (f u) (f v)) (k : ℕ) :
    (strongPower G k).indepNum ≤ (strongPower H k).indepNum := by
  classical
  obtain ⟨s, hs⟩ := (strongPower G k).exists_isNIndepSet_indepNum
  have key : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      (fun i => f (x i)) ≠ (fun i => f (y i)) ∧
        ¬ (strongPower H k).Adj (fun i => f (x i)) (fun i => f (y i)) := by
    intro x hx y hy hxy
    have hn : ¬ (strongPower G k).Adj x y := hs.isIndepSet hx hy hxy
    have : ∃ i, x i ≠ y i ∧ ¬ G.Adj (x i) (y i) := by
      by_contra hc
      push Not at hc
      apply hn
      refine ⟨hxy, fun i => ?_⟩
      by_cases h : x i = y i
      · exact Or.inl h
      · exact Or.inr (hc i h)
    obtain ⟨i, hi1, hi2⟩ := this
    obtain ⟨h1, h2⟩ := hf _ _ hi1 hi2
    refine ⟨fun he => h1 (congrFun he i), fun ha => ?_⟩
    rcases ha.2 i with h | h
    · exact h1 h
    · exact h2 h
  have hinj : Set.InjOn (fun (x : Fin k → V) (i : Fin k) => f (x i)) (s : Set (Fin k → V)) := by
    intro x hx y hy he
    by_contra hne
    exact (key x hx y hy hne).1 he
  have hind : (strongPower H k).IsIndepSet
      (s.image (fun (x : Fin k → V) (i : Fin k) => f (x i)) : Set (Fin k → W)) := by
    intro a ha b hb hab
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    have hxy : x ≠ y := fun h => hab (by rw [h])
    exact (key x hx y hy hxy).2
  have := hind.card_le_indepNum
  rw [Finset.card_image_of_injOn hinj, hs.card_eq] at this
  exact this

def hubMap : Option (Fin 5) → Fin 5
  | none => 3
  | some i => i

theorem down (r : Finset (Fin 5)) (hr : ∀ j ∈ r, j = 0 ∨ j = 1) (k : ℕ) :
    (strongPower (wheel r) k).indepNum ≤ (strongPower (cycleGraph 5) k).indepNum := by
  apply transfer _ _ hubMap
  intro u v huv hadj
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some j =>
      have hj : j ∈ r := by
        by_contra h
        exact hadj h
      rcases hr j hj with rfl | rfl <;> decide
  | some i =>
    cases v with
    | none =>
      have hi : i ∈ r := by
        by_contra h
        exact hadj h
      rcases hr i hi with rfl | rfl <;> decide
    | some j =>
      exact ⟨fun h => huv (by simp only [hubMap] at h; rw [h]), hadj⟩

theorem up (r : Finset (Fin 5)) (k : ℕ) :
    (strongPower (cycleGraph 5) k).indepNum ≤ (strongPower (wheel r) k).indepNum := by
  apply transfer _ _ some
  intro u v huv hadj
  exact ⟨fun h => huv (Option.some_injective _ h), hadj⟩

theorem cap_eq (r : Finset (Fin 5)) (hr : ∀ j ∈ r, j = 0 ∨ j = 1) :
    shannonCapacity (wheel r) = shannonCapacity (cycleGraph 5) := by
  unfold shannonCapacity
  congr 1
  funext n
  rw [le_antisymm (down r hr (n + 1)) (up r (n + 1))]

end OMA.P116110

theorem OMA.solution : type_of% @OMA.S_mo_116110.main := by
  refine ⟨OMA.P116110.cap_eq _ ?_, OMA.P116110.cap_eq _ ?_, OMA.P116110.cap_eq _ ?_⟩
  · intro j hj; simp at hj
  · intro j hj; simp at hj; exact Or.inl hj
  · intro j hj; simp at hj; exact hj

import OMAStatements.S_mo_342792
import Mathlib

namespace OMA.S_mo_342792

private lemma pushforward_map {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G) :
    IsOrbitPushforward f K (K.map f) := by
  refine ⟨le_rfl, fun Y _ u hu => ?_⟩
  let y0 : Y := u (QuotientGroup.mk 1)
  have hwell : ∀ h1 h2 : H, h1⁻¹ * h2 ∈ K.map f → h1 • y0 = h2 • y0 := by
    intro h1 h2 hmem
    rcases hmem with ⟨k, hk, hfk⟩
    have hh2 : h2 = h1 * f k := by
      calc h2 = h1 * (h1⁻¹ * h2) := by group
        _ = h1 * f k := by rw [hfk]
    rw [hh2, mul_smul]
    congr 1
    have h1 : f k • y0 = u (k • QuotientGroup.mk (1 : G)) := (hu k _).symm
    have h2 : k • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk (1 : G) := by
      change QuotientGroup.mk (k * 1) = QuotientGroup.mk 1
      rw [mul_one, QuotientGroup.eq, mul_one]
      exact inv_mem hk
    rw [h1, h2]
  let v : H ⧸ K.map f → Y := fun q =>
    Quotient.liftOn' (s₁ := QuotientGroup.leftRel (K.map f)) q (fun h => h • y0) (fun h1 h2 hrel =>
      hwell h1 h2 (QuotientGroup.leftRel_apply.mp hrel))
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro h x
    induction x using Quotient.inductionOn' with
    | h h0 =>
      change (h * h0) • y0 = h • (h0 • y0)
      exact mul_smul h h0 y0
  · intro a
    change f a • y0 = u (QuotientGroup.mk a)
    have h1 : f a • y0 = u (a • QuotientGroup.mk (1 : G)) := (hu a _).symm
    have h2 : a • (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk a := by
      change QuotientGroup.mk (a * 1) = QuotientGroup.mk a
      rw [mul_one]
    rw [h1, h2]
  · intro v' ⟨hv'_eq, hv'_u⟩
    funext x
    induction x using Quotient.inductionOn' with
    | h h =>
      have h1 : (QuotientGroup.mk h : H ⧸ K.map f) = h • QuotientGroup.mk (f 1) := by
        rw [map_one]
        change QuotientGroup.mk h = QuotientGroup.mk (h * 1)
        rw [mul_one]
      rw [h1, hv'_eq, hv'_u 1]
      rfl

theorem solution_aux : type_of% @OMA.S_mo_342792.main := by
  refine ⟨fun f K => pushforward_map f K, fun n k _ _ => ?_⟩
  have hmap : (period n).map (circleMap k) = period (k * n) := by
    simp only [period, circleMap, MonoidHom.map_zpowers]
    congr 1
    rw [zpowersHom_apply]
    change Multiplicative.ofAdd ((n : ℤ) * (k : ℤ)) = Multiplicative.ofAdd ((k * n : ℕ) : ℤ)
    congr 1
    push_cast
    ring
  rw [← hmap]
  exact pushforward_map (circleMap k) (period n)

end OMA.S_mo_342792

theorem OMA.solution : type_of% @OMA.S_mo_342792.main := OMA.S_mo_342792.solution_aux

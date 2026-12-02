import OMAStatements.S_mo_320049
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_320049.main := by
  intro R _ τ hτ hinj
  have inj2 : ∀ a b : R, a + a = b + b → a = b := fun a b h => hinj h
  have gen : ∀ a b c d : R, a * c = c * a → a * d = d * a → c * b = b * c → b * d = -(d * b) →
      (a + b) * (c + d) - (c + d) * (a + b) = b * d + b * d := by
    intro a b c d h1 h2 h3 h4
    have e : (a + b) * (c + d) - (c + d) * (a + b) - (b * d + b * d) =
        (a * c - c * a) + (a * d - d * a) - (c * b - b * c) - (b * d + d * b) := by noncomm_ring
    have h5 : b * d + d * b = 0 := by rw [h4]; abel
    rw [h1, h2, h3, h5, sub_self, sub_self, sub_self, add_zero, sub_zero, sub_zero] at e
    exact sub_eq_zero.1 e
  constructor
  · rintro ⟨h1, h2⟩ x y
    have hp : ∀ z, τ (z + τ z) = z + τ z := fun z => by rw [map_add, hτ, add_comm]
    have hm : ∀ z, τ (z - τ z) = -(z - τ z) := fun z => by rw [map_sub, hτ, neg_sub]
    have key := gen (x + τ x) (x - τ x) (y + τ y) (y - τ y)
      (h1 _ _ (hp x)) (h1 _ _ (hp x)) (h1 _ _ (hp y)) (h2 _ _ (hm x) (hm y))
    apply inj2
    rw [← key]
    noncomm_ring
  · intro h
    constructor
    · intro x y hx
      have := h x y
      rw [hx, sub_self, zero_mul] at this
      have h0 := inj2 (x * y - y * x) 0 (by rw [this, add_zero])
      exact sub_eq_zero.1 h0
    · intro x y hx hy
      have := h x y
      rw [hx, hy, sub_neg_eq_add, sub_neg_eq_add] at this
      have e : (x + x) * (y + y) = (x * y + x * y) + (x * y + x * y) := by noncomm_ring
      rw [e] at this
      have h3 := inj2 _ _ this
      calc x * y = (x * y + x * y) - x * y := by abel
        _ = (x * y - y * x) - x * y := by rw [h3]
        _ = -(y * x) := by abel

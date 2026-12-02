import OMAStatements.S_mo_94683
import Mathlib

namespace OMA.W239

variable {H K : Type} [Group H] [Group K] [Finite H] [Finite K]

lemma eq_one_of_pow {G : Type} [Group G] [Finite G] (m : ℕ)
    (hc : m.Coprime (Nat.card G)) (g : G) (hg : g ^ m = 1) : g = 1 := by
  have h1 : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hg
  have h2 : orderOf g ∣ Nat.card G := orderOf_dvd_of_pow_eq_one (pow_card_eq_one')
  have h3 : orderOf g ∣ Nat.gcd m (Nat.card G) := Nat.dvd_gcd h1 h2
  rw [hc, Nat.dvd_one, orderOf_eq_one_iff] at h3
  exact h3

lemma snd_left (hc : (Nat.card H).Coprime (Nat.card K)) (φ : MulAut (H × K)) (h : H) :
    (φ (h, 1)).2 = 1 := by
  apply eq_one_of_pow (Nat.card H) hc
  have : (φ (h, 1)) ^ Nat.card H = 1 := by
    rw [← map_pow, Prod.pow_mk, pow_card_eq_one', one_pow]
    exact map_one φ
  have := congrArg Prod.snd this
  simpa using this

lemma fst_right (hc : (Nat.card H).Coprime (Nat.card K)) (φ : MulAut (H × K)) (k : K) :
    (φ (1, k)).1 = 1 := by
  apply eq_one_of_pow (Nat.card K) hc.symm
  have : (φ (1, k)) ^ Nat.card K = 1 := by
    rw [← map_pow, Prod.pow_mk, pow_card_eq_one', one_pow]
    exact map_one φ
  have := congrArg Prod.fst this
  simpa using this

lemma left_eq (hc : (Nat.card H).Coprime (Nat.card K)) (φ : MulAut (H × K)) (h : H) :
    φ (h, 1) = ((φ (h, 1)).1, 1) := by
  ext
  · rfl
  · exact snd_left hc φ h

lemma right_eq (hc : (Nat.card H).Coprime (Nat.card K)) (φ : MulAut (H × K)) (k : K) :
    φ (1, k) = (1, (φ (1, k)).2) := by
  ext
  · exact fst_right hc φ k
  · rfl

def resL (hc : (Nat.card H).Coprime (Nat.card K)) (φ : MulAut (H × K)) : MulAut H where
  toFun h := (φ (h, 1)).1
  invFun h := (φ.symm (h, 1)).1
  left_inv h := by
    show (φ.symm ((φ (h, 1)).1, 1)).1 = h
    rw [← left_eq hc φ h, MulEquiv.symm_apply_apply]
  right_inv h := by
    show (φ ((φ.symm (h, 1)).1, 1)).1 = h
    rw [← left_eq hc φ.symm h, MulEquiv.apply_symm_apply]
  map_mul' a b := by
    show (φ (a * b, 1)).1 = (φ (a, 1)).1 * (φ (b, 1)).1
    have : ((a * b, (1 : K)) : H × K) = (a, 1) * (b, 1) := by rw [Prod.mk_mul_mk, one_mul]
    rw [this, map_mul]; rfl

def resR (hc : (Nat.card H).Coprime (Nat.card K)) (φ : MulAut (H × K)) : MulAut K where
  toFun k := (φ (1, k)).2
  invFun k := (φ.symm (1, k)).2
  left_inv k := by
    show (φ.symm (1, (φ (1, k)).2)).2 = k
    rw [← right_eq hc φ k, MulEquiv.symm_apply_apply]
  right_inv k := by
    show (φ (1, (φ.symm (1, k)).2)).2 = k
    rw [← right_eq hc φ.symm k, MulEquiv.apply_symm_apply]
  map_mul' a b := by
    show (φ (1, a * b)).2 = (φ (1, a)).2 * (φ (1, b)).2
    have : (((1 : H), a * b) : H × K) = (1, a) * (1, b) := by rw [Prod.mk_mul_mk, one_mul]
    rw [this, map_mul]; rfl

def iso (hc : (Nat.card H).Coprime (Nat.card K)) : MulAut (H × K) ≃* MulAut H × MulAut K where
  toFun φ := (resL hc φ, resR hc φ)
  invFun ab := MulEquiv.prodCongr ab.1 ab.2
  left_inv φ := by
    ext x
    · obtain ⟨h, k⟩ := x
      have e : ((h, k) : H × K) = (h, 1) * (1, k) := by rw [Prod.mk_mul_mk, mul_one, one_mul]
      show (φ (h, 1)).1 = (φ (h, k)).1
      rw [e, map_mul, Prod.fst_mul, fst_right hc φ k, mul_one]
    · obtain ⟨h, k⟩ := x
      have e : ((h, k) : H × K) = (h, 1) * (1, k) := by rw [Prod.mk_mul_mk, mul_one, one_mul]
      show (φ (1, k)).2 = (φ (h, k)).2
      rw [e, map_mul, Prod.snd_mul, snd_left hc φ h, one_mul]
  right_inv ab := by
    ext x
    · rfl
    · rfl
  map_mul' φ ψ := by
    ext x
    · show (φ (ψ (x, 1))).1 = (φ ((ψ (x, 1)).1, 1)).1
      conv_lhs => rw [left_eq hc ψ x]
    · show (φ (ψ (1, x))).2 = (φ (1, (ψ (1, x)).2)).2
      conv_lhs => rw [right_eq hc ψ x]

end OMA.W239

theorem OMA.solution : type_of% @OMA.S_mo_94683.main := by
  intro H K _ _ _ _ hc
  exact ⟨OMA.W239.iso hc⟩

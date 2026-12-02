import OMAStatements.S_mo_286517
import Mathlib

namespace W205b

lemma key {F : Type*} [Field F] [CharP F 2] (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hs : a + b + c + d = 0) (hi : a⁻¹ + b⁻¹ + c⁻¹ + d⁻¹ = 0) : False := by
  have hP : b * c * d + a * c * d + a * b * d + a * b * c = (a⁻¹ + b⁻¹ + c⁻¹ + d⁻¹) * (a * b * c * d) := by
    field_simp
  rw [hi, zero_mul] at hP
  have h3 : (a + b) * (b + c) * (c + a) = 0 := by
    linear_combination (a * b + b * c + c * a) * hs - hP
  rcases mul_eq_zero.1 h3 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact hab (CharTwo.add_eq_zero.1 h)
    · exact hbc (CharTwo.add_eq_zero.1 h)
  · exact hac (CharTwo.add_eq_zero.1 h).symm

end W205b

theorem OMA.solution : type_of% @OMA.S_mo_286517.main := by
  intro k hk
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (GaloisField 2 k) := Nat.finite_of_card_ne_zero (by rw [GaloisField.card 2 k hk]; positivity)
  let : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  refine ⟨?_, ?_⟩
  · rw [Module.finrank_prod, GaloisField.finrank 2 hk]; ring
  · refine ⟨(Finset.univ.filter (fun x : GaloisField 2 k => x ≠ 0)).image (fun x => (x, x⁻¹)), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
      rw [Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, GaloisField.card 2 k hk]
    · intro a ha b hb c hc d hd hab hac had hbc hbd hcd hsum
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc hd
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      obtain ⟨z, hz, rfl⟩ := hc
      obtain ⟨w, hw, rfl⟩ := hd
      have h1 := congrArg Prod.fst hsum
      have h2 := congrArg Prod.snd hsum
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
      exact W205b.key x y z w hx hy hz hw (fun h => hab (by rw [h])) (fun h => hbc (by rw [h]))
        (fun h => hac (by rw [h])) h1 h2
